import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 130855172161606) (lf 57349)) (node (lf 57727112241161) (lf 864774695634141208) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754491495030974873608) (lf 85222217744406) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040943787) (lf 17181032462) (lf 16040943787) (lf 16040943787))) (node (node (lf 79791760605869319544422404) (lf 1597480) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 93091568025198314593337380) (lf 13422362664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510223377) (lf 1130512370469748792) (lf 6510223377) (lf 6510223377)) (node (lf 16577880247) (lf 127553416003606) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516071190675) (lf 1008905283517022260) (lf 99516071190675) (lf 99516071190675)) (node (lf 106115288719513) (lf 117653515894824) (lf 106115288719513) (lf 106115288719513)) (node (lf 778267) (lf 792711608869699592) (lf 778267) (lf 778267)) (node (lf 3211529) (lf 1153012775078117412) (lf 3211529) (lf 3211529))) (node (node (lf 237595) (lf 13690830864) (lf 237595) (lf 237595)) (node (lf 1441187619047702560) (lf 7822338321638029361206) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1990885) (lf 747674506507845644) (lf 1990885) (lf 1990885)) (node (lf 3424585) (lf 1071964475265761348) (lf 3424585) (lf 3424585)))) (node (node (node (lf 7158066364012550996100) (lf 13086588944) (lf 8781713142954398154832) (lf 7158066364012550996100)) (node (lf 11068316684945203691532) (lf 10469310492) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249731208) (lf 107762541953056) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8523735143) (lf 90169885884436) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 13691543628) (lf 1155085) (lf 1155085)) (node (lf 6936804533563976614036) (lf 98967723868206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839167571) (lf 13288128539) (lf 5839167571) (lf 5839167571)) (node (lf 16577798329) (lf 828753594659684384) (lf 16577798329) (lf 16577798329))) (node (node (lf 7822122132367603810436) (lf 1008913531800387648) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548467) (lf 954873077803057192) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 140746615422984) (lf 1663131) (lf 1663131)) (node (lf 3195173) (lf 8560181053094384680996) (lf 3195173) (lf 3195173))) (node (node (lf 8117414155484147122316) (lf 105557411594256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 747682759421771784) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 140749300662284) (lf 7047258149) (lf 7047258149)) (node (lf 3359063) (lf 2097328) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 810737553325326360) (lf 1153052362329145452) (lf 13221601413)) (node (lf 131403519221903) (lf 900805692213231644) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939107644646129676) (lf 891802896575283236) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315726417) (lf 114359142055956) (lf 7315726417) (lf 7315726417))) (node (node (lf 9961448974183116652550) (lf 13086588968) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101717107859607) (lf 105565330604086) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 1130531063778312272) (lf 134705007206597) (lf 134705007206597)) (node (lf 208914994659388) (lf 12348489760) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 118209782145159) (lf 963886881576763476) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575925) (lf 900825483422728236) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 1044931879700856840) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 1044931881714122790) (lf 3522861) (lf 3522861))) (node (node (lf 1400995) (lf 954863182198259728) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 1130517865075179532) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1153052355886694412) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 8781587028970692018232) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 878301993364799516) (lf 10134610055) (lf 10134610055)) (node (lf 12282405043) (lf 8264961085922410414108) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 16845684774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852433461) (lf 140747554947094) (lf 7852433461) (lf 7852433461))) (node (node (lf 44532435656713) (lf 107214463729708) (lf 44532435656713) (lf 44532435656713)) (node (lf 35737953558581) (lf 123158724870216) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 1130533264412213352) (lf 118211661586583) (lf 118211661586583)) (node (lf 9408965512754617893054) (lf 15972810784) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 31337759285257) (lf 10469212176) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592303) (lf 7379517383576880857140) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600452128) (lf 129751499767816) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473723) (lf 129753513033766) (lf 3473723) (lf 3473723))) (node (node (lf 56628540153895) (lf 7379400274593406222360) (lf 56628540153895) (lf 56628540153895)) (node (lf 963880284776317062) (lf 16845488142) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 8781388847497343172622) (lf 16040911015) (lf 16040911015)) (node (lf 3309941) (lf 8560226106682844512324) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 9003056051943247773766) (lf 1204357)) (node (lf 57728185999369) (lf 864774695634173976) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 10066550806) (lf 110514274869385) (lf 110514274869385)) (node (lf 893005) (lf 1153052356020912142) (lf 893005) (lf 893005))) (node (node (lf 110511187370117) (lf 11678277678) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716973740181) (lf 15033172008) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750395921) (lf 1044936279022436408) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577781975) (lf 17181098006) (lf 16577781975) (lf 16577781975))) (node (node (lf 117110136283283) (lf 864791194952532022) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953526453) (lf 900818886352863272) (lf 12953526453) (lf 12953526453)) (node (lf 1810643) (lf 8707529810309797806088) (lf 1810643) (lf 1810643)) (node (lf 3408145) (lf 1062946280089419812) (lf 3408145) (lf 3408145))) (node (node (lf 1286173) (lf 17046683664) (lf 1286173) (lf 1286173)) (node (lf 141300197744817) (lf 7822338327135587500096) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990887) (lf 936825693675978764) (lf 1990887) (lf 1990887)) (node (lf 3440973) (lf 1062958375522631750) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630585349) (lf 107215269134352) (lf 130857453863016) (lf 4630585349)) (node (lf 11068532865973856010252) (lf 100066027552796) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13758980235) (lf 2056224) (lf 13758980235) (lf 13758980235)) (node (lf 8523735143) (lf 91269397528596) (lf 8523735143) (lf 8523735143))) (node (node (lf 42333143965709) (lf 14227767363) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857884217955877012) (lf 112161863598126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 1130531063107223622) (lf 16309215443) (lf 16309215443)) (node (lf 17248886969) (lf 1062940778772611104) (lf 17248886969) (lf 17248886969))) (node (node (lf 7822230220957885309060) (lf 918844288233209928) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 954875276826345512) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 90169080578056) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 129753378816036) (lf 3211559) (lf 3211559))) (node (node (lf 35736342732817) (lf 139646432804880) (lf 35736342732817) (lf 35736342732817)) (node (lf 1630403) (lf 9127026696) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 8560172032700990390284) (lf 7852564517) (lf 7852564517)) (node (lf 3490135) (lf 140753059053672) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1006706695) (lf 918823944382414872) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 783712100156801052) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 112713566560397) (lf 1130533259848810532) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522370640) (lf 135249863294996) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 11678113930) (lf 100066497314856) (lf 11678113930) (lf 11678113930)) (node (lf 135801968418983) (lf 117659958689846) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 15570108443) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1720444884563640414) (lf 13153894432) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7896026202252887867526) (lf 1144030862041055299) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 963880277192015916) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 101164197019656) (lf 6510338135) (lf 6510338135)) (node (lf 3522863) (lf 1107982276497424422) (lf 3522863) (lf 3522863))) (node (node (lf 88255274378863047984037892) (lf 1008911876090232848) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289221) (lf 1130533258238197772) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 96766552965134) (lf 7047274535) (lf 7047274535)) (node (lf 3260771) (lf 135252279214136) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355901063) (lf 918820090991370268) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 7822338307344378200092) (lf 16308953267) (lf 16308953267)) (node (lf 7449747471) (lf 1071947981182058534) (lf 7449747471) (lf 7449747471)) (node (lf 16443547861) (lf 1153011674626949142) (lf 16443547861) (lf 16443547861))) (node (node (lf 12013707411) (lf 109964249595948) (lf 12013707411) (lf 12013707411)) (node (lf 35737953558553) (lf 123158993305676) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553951430) (lf 1130538761970434152) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248821441) (lf 1062977062656868384) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330428900450345598984) (lf 819740897712504848) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8523341871) (lf 8265042163909842763828) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401323032608) (lf 17180983304) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3408193) (lf 1153049059096592422) (lf 3408193) (lf 3408193))) (node (node (lf 100617059360903) (lf 95667712540696) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 1071941932995690510) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1062946278613024782) (lf 1908841) (lf 1908841)) (node (lf 3277175) (lf 130855037943876) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 1204359) (lf 139651063988259) (lf 127557308317776) (lf 1204359)) (node (lf 7181017131) (lf 8264952076524132401176) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035269) (lf 1071941933532561430) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307833233612) (lf 96766955618324) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 900803497552822404) (lf 12215148598) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702859493557) (lf 12214255660) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223377) (lf 1130517868833275972) (lf 6510223377) (lf 6510223377)) (node (lf 140204310323415) (lf 828752495148040224) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516071190661) (lf 1144021519950659638) (lf 99516071190661) (lf 99516071190661)) (node (lf 516157) (lf 1144013269854748712) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 738665108095631368) (lf 1827027) (lf 1827027)) (node (lf 3408153) (lf 140749300858916) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736280084) (lf 105557411561488) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 141300197695665) (lf 8265105220901695832128) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925315) (lf 90169349013516) (lf 1925315) (lf 1925315)) (node (lf 3359055) (lf 1062963873080770640) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630683653) (lf 139648916504592) (lf 134156257230956) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 116558702215196) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162629) (lf 138004682096672) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654017663206) (lf 1062946279015677972) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112710479093893) (lf 15033172003) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772698647) (lf 139649654702126) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 1130537660177088582) (lf 64327135158341) (lf 64327135158341)) (node (lf 135256306679992) (lf 114361021104160) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 47832446984199) (lf 954875284275494988) (lf 47832446984199) (lf 47832446984199)) (node (lf 1466539) (lf 1144037459110920232) (lf 1466539) (lf 1466539)) (node (lf 761941) (lf 6789149491433807593480) (lf 761941) (lf 761941)) (node (lf 3326247) (lf 8707908128071660404772) (lf 3326247) (lf 3326247))) (node (node (lf 53328528744465) (lf 819754091852234768) (lf 53328528744465) (lf 53328528744465)) (node (lf 46734412161093) (lf 1130531058946473992) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 114358605185036) (lf 15638241477) (lf 15638241477)) (node (lf 3490139) (lf 140753461706862) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4764852231) (lf 10940022812) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 1008892084880769052) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 140754334023716) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577896691) (lf 9003074038853966594068) (lf 16577896691) (lf 16577896691))) (node (node (lf 18143082831885) (lf 112161125400616) (lf 18143082831885) (lf 18143082831885)) (node (lf 135801968320663) (lf 112163071557696) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 16846258284) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 14093884494345342271550) (lf 1071965570347876384) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 18143619768341) (lf 10200743952) (lf 18143619768341) (lf 18143619768341)) (node (lf 499757) (lf 963882476215304236) (lf 499757) (lf 499757)) (node (lf 8523604055) (lf 107761266884616) (lf 8523604055) (lf 8523604055)) (node (lf 3359031) (lf 8560118003799113007142) (lf 3359031) (lf 3359031))) (node (node (lf 98967120789636) (lf 1008918473160097808) (lf 98967120789636) (lf 98967120789636)) (node (lf 8412670170696942895236) (lf 747682759824424974) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 9529720846) (lf 7986798631) (lf 7986798631)) (node (lf 3260777) (lf 9003074058645175894072) (lf 3260777) (lf 3260777)))) (node (node (node (lf 40133852209157) (lf 954870333855924252) (lf 40133852209157) (lf 40133852209157)) (node (lf 64325255864371) (lf 8265096193911231774748) (lf 64325255864371) (lf 64325255864371)) (node (lf 1712209) (lf 138001998282822) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 11812388886) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 123158389325868) (lf 1220629) (lf 1220629)) (node (lf 31339638497305) (lf 139652204838996) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108007568553853078) (lf 1108016360619688046) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3318163) (lf 140753326932000) (lf 3318163) (lf 3318163))) (node (node (lf 101715094462601) (lf 1144000075715018768) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 9371954894725486215220) (lf 12819292335) (lf 12819292335)) (node (lf 123709958095056) (lf 1153052355618258952) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522881) (lf 936849889374634040) (lf 3522881) (lf 3522881))) (node (node (lf 1035923583015338118) (lf 109961363914776) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729796874311) (lf 1130493676355878932) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241481) (lf 107761669537806) (lf 15638241481) (lf 15638241481)) (node (lf 3219847) (lf 8707908145663846449220) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335435) (lf 1335312) (lf 135253889826896) (lf 1335435)) (node (lf 15771984011) (lf 7896107267041817853976) (lf 15771984011) (lf 15771984011)) (node (lf 1044949476249747652) (lf 11811422235) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130307833233612) (lf 1071938082556870676) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9597722763) (lf 12885450816) (lf 9597722763) (lf 9597722763)) (node (lf 103915996881045) (lf 14227767340) (lf 103915996881045) (lf 103915996881045)) (node (lf 15034097868) (lf 1130531062973005892) (lf 15034097868) (lf 15034097868)) (node (lf 16577896681) (lf 1071946878649925664) (lf 16577896681) (lf 16577896681))) (node (node (lf 117108525670533) (lf 954868685058244672) (lf 117108525670533) (lf 117108525670533)) (node (lf 516123) (lf 918839882200645672) (lf 516123) (lf 516123)) (node (lf 1728715) (lf 936823494652723208) (lf 1728715) (lf 1728715)) (node (lf 3473693) (lf 8707691955289546227748) (lf 3473693) (lf 3473693))) (node (node (lf 846763051944411276) (lf 139646432772112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231119024) (lf 1130480481410842632) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8929278100447367282850) (lf 828759097855115276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375445) (lf 15839133804) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11074084997) (lf 10201096216) (lf 17181868148) (lf 11074084997)) (node (lf 131403519221931) (lf 85764860084252) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947140) (lf 1130494776941264932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017630382) (lf 1153022669609173012) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 112160656171146) (lf 17046986878) (lf 112160656171146) (lf 112160656171146)) (node (lf 65424633159703) (lf 116560312827956) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879316) (lf 13959299099) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056435) (lf 130853695766560) (lf 2056435) (lf 2056435))) (node (node (lf 100615582834823) (lf 1008918479804039244) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056363) (lf 1008905279020367916) (lf 2056363) (lf 2056363)) (node (lf 761885) (lf 8707610875103090622472) (lf 761885) (lf 761885)) (node (lf 3391789) (lf 1153051257985663012) (lf 3391789) (lf 3391789))) (node (node (lf 319523) (lf 1008905279020367888) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1130485979237498892) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 17181016076) (lf 15906676901) (lf 15906676901)) (node (lf 3408225) (lf 108863999754296) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9597689991) (lf 107212853018652) (lf 9597689991) (lf 9597689991)) (node (lf 12886352046) (lf 7527082315773431414812) (lf 12886352046) (lf 12886352046)) (node (lf 8707854109071898132676) (lf 891803996086911014) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007157) (lf 828744798566613014) (lf 2007157) (lf 2007157))) (node (node (lf 44532435656719) (lf 123156241842216) (lf 44532435656719) (lf 44532435656719)) (node (lf 9076626847213796245654) (lf 139650862661696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672326) (lf 16846323828) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445881521099734106334) (lf 1062963868517138464) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31338296188951) (lf 864774695634010128) (lf 31338296188951) (lf 31338296188951)) (node (lf 12685058205) (lf 1144037459110920236) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 114358336749576) (lf 17114587351) (lf 17114587351)) (node (lf 3211577) (lf 8707745999584586399782) (lf 3211577) (lf 3211577))) (node (node (lf 1026919682161262724) (lf 1144037459110920208) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 6912811079) (lf 891797947900542990) (lf 6912811079) (lf 6912811079)) (node (lf 15638257863) (lf 6789140487533087719438) (lf 15638257863) (lf 15638257863)) (node (lf 3375473) (lf 108864805060676) (lf 3375473) (lf 3375473)))) (node (node (node (lf 40134926082057) (lf 1144000075715338268) (lf 40134926082057) (lf 40134926082057)) (node (lf 64325255864357) (lf 360488) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 138004548419692) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086116386390070) (lf 8707745990788493377558) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 46732801155093) (lf 864790095440904244) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511056563710483300376) (lf 98959536521256) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 761931) (lf 630578716770140168) (lf 761931) (lf 761931)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795))) (node (node (lf 101165338640532) (lf 12080021520) (lf 101165338640532) (lf 101165338640532)) (node (lf 35738222010401) (lf 8265006136212335362102) (lf 35738222010401) (lf 35738222010401)) (node (lf 140752589652176) (lf 666609712812425228) (lf 140752589652176) (lf 140752589652176)) (node (lf 3293509) (lf 1107986675215024184) (lf 3293509) (lf 3293509))) (node (node (lf 22542605918217) (lf 123155503644696) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 936833944576983060) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960235) (lf 127552879132686) (lf 16040960235) (lf 16040960235)) (node (lf 3441021) (lf 8707800060372300988486) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 134153707094086) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 900803493189976088) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101532530700077006856) (lf 747682760361295894) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 9224444023324234301610) (lf 8707908115977032499214) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79791760605869320014209030) (lf 1335340) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 93091568025198314593337364) (lf 13690830888) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 663569) (lf 936849887965347896) (lf 663569) (lf 663569)) (node (lf 17114783975) (lf 129752439291926) (lf 17114783975) (lf 17114783975))) (node (node (lf 117108257235091) (lf 1008905279020490804) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526455) (lf 123151745122344) (lf 12953526455) (lf 12953526455)) (node (lf 614427) (lf 8707502788712033533960) (lf 614427) (lf 614427)) (node (lf 3293449) (lf 828759099465728036) (lf 3293449) (lf 3293449))) (node (node (lf 1286299) (lf 14227767312) (lf 1286299) (lf 1286299)) (node (lf 1441187619047669792) (lf 8265060179407863906358) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1876163) (lf 96766418747404) (lf 1876163) (lf 1876163)) (node (lf 3457353) (lf 140750643134532) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1089541) (lf 98966985670672) (lf 1153051260938453072) (lf 1089541)) (node (lf 11068532865973856059428) (lf 10469343260) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663051) (lf 138001997414432) (lf 1663051) (lf 1663051)) (node (lf 1040495) (lf 8707601874500905631764) (lf 1040495) (lf 1040495))) (node (node (lf 15944059559947) (lf 13690830915) (lf 15944059559947) (lf 15944059559947)) (node (lf 9002857885867424759972) (lf 100067235512366) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 13288824902) (lf 14430150867) (lf 14430150867)) (node (lf 17248985321) (lf 936839987327189024) (lf 17248985321) (lf 17248985321))) (node (node (lf 7822230220957885309074) (lf 1144019869408149568) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1548459) (lf 963880277192015912) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 6125057697579801018376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3260709) (lf 8707755005684329529380) (lf 3260709) (lf 3260709))) (node (node (lf 18143888220177) (lf 112155286667280) (lf 18143888220177) (lf 18143888220177)) (node (lf 614467) (lf 138000521560072) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 101164465455116) (lf 7315693637) (lf 7315693637)) (node (lf 3408215) (lf 1062977067220303976) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 819744752580083736) (lf 1153055660864077932) (lf 11074183301)) (node (lf 131404458746023) (lf 918820090991149084) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114897932) (lf 1130512369127571492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1657385143260479568) (lf 8560226080294565445652) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 95667109314694) (lf 98966985670696) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669479) (lf 109963377180726) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 1130533262801600592) (lf 121510330671253) (lf 121510330671253)) (node (lf 208914457788476) (lf 1044936275599491104) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 819738705199775878) (lf 1008922871206674499) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4362575917) (lf 954868679756480556) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 1062946278210371592) (lf 14832803997) (lf 14832803997)) (node (lf 3359023) (lf 1062946280223637542) (lf 3359023) (lf 3359023))) (node (node (lf 1466531) (lf 1008906378532012048) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 10403020812) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449944167) (lf 82472901722126) (lf 7449944167) (lf 7449944167)) (node (lf 3539297) (lf 127555697705016) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208351879) (lf 864780749122306076) (lf 11208351879) (lf 11208351879)) (node (lf 12148170899) (lf 8265006121918684200988) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 1044926383417786406) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13724904574675183108148) (lf 792723704437309462) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035389081661512712200) (lf 100066497314860) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772813353) (lf 139651399532616) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164759) (lf 1071984265065775208) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249067233) (lf 16375513120) (lf 17249067233) (lf 17249067233))) (node (node (lf 31338296188937) (lf 85764591550480) (lf 31338296188937) (lf 31338296188937)) (node (lf 8523358271) (lf 8264961099116549947444) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348640) (lf 130851011411976) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522875) (lf 135251071254566) (lf 3522875) (lf 3522875))) (node (node (lf 88859811084653856798556166) (lf 8264843990133075312664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 1044920335231418382) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 792724803412082702) (lf 16577781959) (lf 16577781959)) (node (lf 3162487) (lf 8707800059272789360708) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 8781713137456840015942) (lf 1335429)) (node (lf 10920724715757726105608) (lf 900803493190008856) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 128107132035271) (lf 10403102742) (lf 128107132035271) (lf 128107132035271)) (node (lf 892973) (lf 6789077440436839301140) (lf 892973) (lf 892973))) (node (node (lf 83572078723204) (lf 12080930868) (lf 83572078723204) (lf 83572078723204)) (node (lf 99517816152213) (lf 17046683688) (lf 99517816152213) (lf 99517816152213)) (node (lf 5436448785) (lf 1130533261190987832) (lf 5436448785) (lf 5436448785)) (node (lf 16577781943) (lf 8707908120375079010326) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657349) (lf 954863187500105782) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416622745) (lf 918833285130780712) (lf 12416622745) (lf 12416622745)) (node (lf 1810635) (lf 9002677715489687502856) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 1071953479344177188) (lf 3457297) (lf 3457297))) (node (node (lf 18143888187405) (lf 2953117712) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171377) (lf 8265060184905422045248) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892547) (lf 1062926485121400844) (lf 1892547) (lf 1892547)) (node (lf 3457357) (lf 1071965574777389126) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483134469) (lf 112163272884240) (lf 135255500439656) (lf 2483134469)) (node (lf 1433647) (lf 105563585773596) (lf 1433647) (lf 1433647)) (node (lf 15772246155) (lf 127553751547936) (lf 15772246155) (lf 15772246155)) (node (lf 8523735087) (lf 8560036929110215540756) (lf 8523735087) (lf 8523735087))) (node (node (lf 42334217707533) (lf 14228676692) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424645268) (lf 116559910174766) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1130533262130511942) (lf 14430134419) (lf 14430134419)) (node (lf 140753999134952) (lf 1071947978161569824) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1237015) (lf 1144024264971190339) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 1008918473160097832) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 8560027915313891016712) (lf 794717) (lf 794717)) (node (lf 3227943) (lf 130852890460196) (lf 3227943) (lf 3227943))) (node (node (lf 53328528777233) (lf 918829986595848208) (lf 53328528777233) (lf 53328528777233)) (node (lf 1663171) (lf 10402988040) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 8707745985290935238668) (lf 6778560549) (lf 6778560549)) (node (lf 3359067) (lf 1071986465498316908) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1543577607) (lf 954852741401444376) (lf 1543577607) (lf 1543577607)) (node (lf 8781442908838841073806) (lf 900805692213264412) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301381) (lf 1071946881670430756) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317522337872) (lf 17181081620) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 11678113926) (lf 107214597963816) (lf 11678113926) (lf 11678113926)) (node (lf 135801968418967) (lf 123157516910646) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 15570526312) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1720444884563640382) (lf 1044942872669356064) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 963870386017198214) (lf 1008923977362178134) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094074909) (lf 1008916274136809516) (lf 4094074909) (lf 4094074909)) (node (lf 794719) (lf 8560117987306438590472) (lf 794719) (lf 794719)) (node (lf 3391797) (lf 140749300875302) (lf 3391797) (lf 3391797))) (node (node (lf 88255274414891845003001860) (lf 1144019866924613648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 1130534357749841932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986864231) (lf 828740400520101902) (lf 7986864231) (lf 7986864231)) (node (lf 3342691) (lf 17181376568) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13356032135) (lf 918841536836894748) (lf 13356032135) (lf 13356032135)) (node (lf 8929043885775664726162) (lf 7896125283639350624284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7449665551) (lf 140748629696550) (lf 7449665551) (lf 7449665551)) (node (lf 16443547829) (lf 792724803948953622) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161191059) (lf 116559171977260) (lf 14161191059) (lf 14161191059)) (node (lf 31339772715033) (lf 139651667968076) (lf 31339772715033) (lf 31339772715033)) (node (lf 999917328870719638) (lf 1130534364192292972) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304291655872) (lf 140753058463776) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10330428900450345582600) (lf 864776894657298448) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953575607) (lf 7822338320538517733428) (lf 12953575607) (lf 12953575607)) (node (lf 141302345490641) (lf 8707908112678497615880) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440961) (lf 9003074048749571244070) (lf 3440961) (lf 3440961))) (node (node (lf 127005875364007) (lf 98966247473176) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 1130534357884059662) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047028777) (lf 1071953477867782158) (lf 7047028777) (lf 7047028777)) (node (lf 3342711) (lf 134153572876356) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1335431) (lf 89620398407696) (lf 129756331606096) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 7379517368183718068248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912455598217) (lf 140747891458070) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906717924) (lf 828743699054985236) (lf 15906717924) (lf 15906717924))) (node (node (lf 109961364447366) (lf 12214362166) (lf 109961364447366) (lf 109961364447366)) (node (lf 101716973625493) (lf 12885426220) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556937) (lf 13153894427) (lf 123709085556937) (lf 123709085556937)) (node (lf 140204310192311) (lf 11006148640) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108257235077) (lf 918839888039215168) (lf 117108257235077) (lf 117108257235077)) (node (lf 499755) (lf 900819985864507432) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 747672307484590088) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 7305739405685070168100) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280076) (lf 112155286634512) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 869299194305118384) (lf 9371909869724328706120) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1925283) (lf 8707601870102859120652) (lf 1925283) (lf 1925283)) (node (lf 3408207) (lf 1071971072335528016) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630814725) (lf 139651063988240) (lf 135255768875116) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 117658213859356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 17181138976) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144045712696983726) (lf 101165002326036) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 85771370446980) (lf 15033720928) (lf 85771370446980) (lf 85771370446980)) (node (lf 65424767508519) (lf 105565196386356) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 1130538759688732742) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753999036600) (lf 1441824) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 84023517546404981246148614) (lf 963882483530252364) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466523) (lf 900818886352863276) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 7674593206973476683784) (lf 6241820701) (lf 6241820701)) (node (lf 3457321) (lf 1153049058962374692) (lf 3457321) (lf 3457321))) (node (node (lf 53330676293657) (lf 864790088797028368) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042086981) (lf 1130533257969762312) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 8560226075896518934540) (lf 15638241445) (lf 15638241445)) (node (lf 3539291) (lf 107764488110136) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (node (lf 12886352046) (lf 1144000075715149852) (lf 12886352046) (lf 12886352046)) (node (lf 121509793800333) (lf 138000521805862) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 1153051256911921172) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 112163272884264) (lf 44531361898509) (lf 44531361898509)) (node (lf 7010591510958326464662) (lf 116561118134336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 15973179502) (lf 1761367) (lf 1761367)) (node (lf 141304358953199) (lf 140750776483872) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 13745439023113) (lf 83565568262160) (lf 13745439023113) (lf 13745439023113)) (node (lf 499741) (lf 1008918473160097836) (lf 499741) (lf 499741)) (node (lf 1040479) (lf 8707745983091911983112) (lf 1040479) (lf 1040479)) (node (lf 3424567) (lf 8707691956389057855526) (lf 3424567) (lf 3424567))) (node (node (lf 125356406513826) (lf 1144026463994478608) (lf 125356406513826) (lf 125356406513826)) (node (lf 8412670172895966150788) (lf 138000521609230) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 1062927584633028622) (lf 6912794663) (lf 6912794663)) (node (lf 3309929) (lf 1153051259327840312) (lf 3309929) (lf 3309929)))) (node (node (node (lf 22541666230281) (lf 963877533110681628) (lf 22541666230281) (lf 22541666230281)) (node (lf 29140480991253) (lf 9371900838335818137628) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223437) (lf 1441947) (lf 6510223437) (lf 6510223437)) (node (lf 69826975260727) (lf 1107982275423682582) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 29139004465171) (lf 139648916504620) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953443865) (lf 123159664394326) (lf 35737953443865) (lf 35737953443865)) (node (lf 9076798001593970114710) (lf 1130538762373087342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3416479) (lf 140753461166112) (lf 3416479) (lf 3416479))) (node (node (lf 101715094446217) (lf 327696) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325175) (lf 7379562420672666271798) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668572) (lf 639588115048153100) (lf 140752589668572) (lf 140752589668572)) (node (lf 3547567) (lf 12349472824) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981061849222) (lf 112160387203096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453641) (lf 96766955577364) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 108861181181966) (lf 128108541542600) (lf 128108541542600)) (node (lf 3375485) (lf 9003074065242245660740) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597579) (lf 548880) (lf 17181573200) (lf 1597579)) (node (lf 24741897609229) (lf 8265042148516679974936) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 11812429856) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906668748) (lf 1098959680723746836) (lf 15906668748) (lf 15906668748))) (node (node (lf 13624254603) (lf 13087801408) (lf 13624254603) (lf 13624254603)) (node (lf 134702859460773) (lf 14362001452) (lf 134702859460773) (lf 134702859460773)) (node (lf 15034097864) (lf 1130533261996294212) (lf 15034097864) (lf 15034097864)) (node (lf 16577896633) (lf 1098968476816801824) (lf 16577896633) (lf 16577896633))) (node (node (lf 117110136348821) (lf 954868679756505152) (lf 117110136348821) (lf 117110136348821)) (node (lf 417835) (lf 1008911876090232872) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 9127067656) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 1153022670682914852) (lf 3490077) (lf 3490077))) (node (node (lf 990878240020267148) (lf 95660598984720) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620096901296) (lf 85221278220296) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876069) (lf 936845488912203788) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 15973351534) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 17181884534) (lf 13221568645)) (node (lf 105015240155303) (lf 810733698323644444) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344237589254090412032012) (lf 138000521789476) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449976937) (lf 107762072190996) (lf 7449976937) (lf 7449976937))) (node (node (lf 112160656171140) (lf 17046683715) (lf 112160656171140) (lf 112160656171140)) (node (lf 93696104730989123407855654) (lf 117659824472116) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470319301) (lf 13959913552) (lf 134704470319301) (lf 134704470319301)) (node (lf 2056427) (lf 134152230699040) (lf 2056427) (lf 2056427))) (node (node (lf 118207768879239) (lf 1144026463994478659) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056347) (lf 1144013269854748716) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 828759097586679816) (lf 15101305045) (lf 15101305045)) (node (lf 3440941) (lf 828759099599945766) (lf 3440941) (lf 3440941))) (node (node (lf 352291) (lf 1144013269854748688) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 85221546655756) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 8707908114877520871436) (lf 16443547845) (lf 16443547845)) (node (lf 3440993) (lf 1153030368606601272) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10134560903) (lf 89620667007004) (lf 10134560903) (lf 10134560903)) (node (lf 12886352046) (lf 8264952078723155656732) (lf 12886352046) (lf 12886352046)) (node (lf 8117504253868195217548) (lf 1130512369261789222) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679253) (lf 936831191234117654) (lf 7852679253) (lf 7852679253))) (node (node (lf 18143082815497) (lf 123158389325864) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651826838) (lf 112163608428616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617996332616565440534) (lf 16846340214) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9445881521099734106302) (lf 1071971067906097184) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 31337759301641) (lf 918817891967762448) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565801316508) (lf 8265006131814288850990) (lf 105565801316508) (lf 105565801316508)) (node (lf 139653010940118) (lf 8560226073697495678984) (lf 139653010940118) (lf 139653010940118)) (node (lf 3277113) (lf 108862791794726) (lf 3277113) (lf 3277113))) (node (node (lf 1368103) (lf 85772107743256) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 936833944174329870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 90169483231246) (lf 15638257831) (lf 15638257831)) (node (lf 3408241) (lf 8560181070686570725444) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79790579942186610048679940) (lf 1144021518205829148) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 64325255864341) (lf 12080021544) (lf 64325255864341) (lf 64325255864341)) (node (lf 663625) (lf 138004682637422) (lf 663625) (lf 663625)) (node (lf 13798700558169410289718) (lf 108861718052886) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 29139004465157) (lf 918833290969448500) (lf 29139004465157) (lf 29139004465157)) (node (lf 106115288719541) (lf 100059182366760) (lf 106115288719541) (lf 106115288719541)) (node (lf 761883) (lf 792710509358055432) (lf 761883) (lf 761883)) (node (lf 3547567) (lf 91270471270436) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 12214255632) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806208975238779568160) (lf 7527172402059630149686) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 106994141370981130044981282) (lf 81373255860236) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 140749837828152) (lf 3162439) (lf 3162439))) (node (node (lf 57727112241189) (lf 139648178307096) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 10403086356) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 129751902421006) (lf 15906726091) (lf 15906726091)) (node (lf 3473789) (lf 9002947965552190685254) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 1106053) (lf 3408255) (lf 135253218738246) (lf 1106053)) (node (lf 57728185999397) (lf 1008889885857480728) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614661) (lf 891797948437413910) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 8781713106670514438158) (lf 1941613) (lf 1941613))) (node (node (lf 79791760605869320014209028) (lf 548908) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 93091568025196665124454420) (lf 14227767336) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448841) (lf 12349300792) (lf 5436448841) (lf 5436448841)) (node (lf 17114783959) (lf 130851950936086) (lf 17114783959) (lf 17114783959))) (node (node (lf 99516339626131) (lf 1008913530995081268) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639129) (lf 139646432804904) (lf 12416639129) (lf 12416639129)) (node (lf 12765570287955020955674) (lf 6789068426640514777096) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3326217) (lf 11812503588) (lf 3326217) (lf 3326217))) (node (node (lf 1269907) (lf 14362001424) (lf 1269907) (lf 1269907)) (node (lf 1441187618913452064) (lf 8265096208204882935862) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1876131) (lf 828739301008474124) (lf 1876131) (lf 1876131)) (node (lf 3375437) (lf 13288996934) (lf 3375437) (lf 3375437)))) (node (node (node (lf 872488965) (lf 100066497314832) (lf 1153052360450097232) (lf 872488965)) (node (lf 11068532857727317475340) (lf 95667980976156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 630859) (lf 262171) (lf 630859) (lf 630859)) (node (lf 8523735087) (lf 9002749779680795328532) (lf 8523735087) (lf 8523735087))) (node (node (lf 42333143932939) (lf 13691805772) (lf 42333143932939) (lf 42333143932939)) (node (lf 9002857885867424759956) (lf 105564793733166) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 16845946950) (lf 16309199059) (lf 16309199059)) (node (lf 17248985273) (lf 11140382752) (lf 17248985273) (lf 17248985273))) (node (node (lf 7822230218758660702340) (lf 1144019866924638272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548443) (lf 1008916274136809512) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 792723703497785352) (lf 1810525) (lf 1810525)) (node (lf 3309861) (lf 114360215797796) (lf 3309861) (lf 3309861))) (node (node (lf 35736342732825) (lf 116553870049296) (lf 35736342732825) (lf 35736342732825)) (node (lf 680003) (lf 828747552714588168) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 8707691942095406694412) (lf 7315693605) (lf 7315693605)) (node (lf 3424599) (lf 1071984266475061352) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 864780748853870616) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 954848888546983964) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 11007123492) (lf 114912724082885) (lf 114912724082885)) (node (lf 202317522370664) (lf 129752305074196) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 9597698182) (lf 98960543219752) (lf 9597698182) (lf 9597698182)) (node (lf 135802102669463) (lf 112162400469046) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 1130534362313244752) (lf 134704470204565) (lf 134704470204565)) (node (lf 1711431637323710524) (lf 1062950674377408544) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 963853893275631750) (lf 1008922877850550356) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4362575901) (lf 1008911876090232876) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 1071953477465128968) (lf 14832738461) (lf 14832738461)) (node (lf 3408175) (lf 1071953479478394918) (lf 3408175) (lf 3408175))) (node (node (lf 1351717) (lf 1144014369366392848) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 16845471756) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986815079) (lf 738668406630514702) (lf 7986815079) (lf 7986815079)) (node (lf 3162467) (lf 129754720993336) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355835527) (lf 878307490923020316) (lf 13355835527) (lf 13355835527)) (node (lf 16308936883) (lf 7896107269240841109532) (lf 16308936883) (lf 16308936883)) (node (lf 7449747527) (lf 1130531060959739942) (lf 7449747527) (lf 7449747527)) (node (lf 16443662549) (lf 7305649325995941199894) (lf 16443662549) (lf 16443662549))) (node (node (lf 1543675923) (lf 105564055535660) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813337) (lf 116561923440716) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804653068487) (lf 1130534363923857512) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249067201) (lf 16509747232) (lf 17249067201) (lf 17249067201))) (node (node (lf 84626873552489231146975240) (lf 783712100156669968) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4228309039) (lf 7527136372163099492404) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600452128) (lf 134149546344456) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3350935) (lf 17181229094) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 10200875032) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466154191170060422) (lf 1130531059349127182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 828759097989333006) (lf 16577781927) (lf 16577781927)) (node (lf 3211639) (lf 127556503011396) (lf 3211639) (lf 3211639))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1153051260267364422) (lf 1597573)) (node (lf 1400875) (lf 1008889885857513496) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 16845553686) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315497005) (lf 82473304375316) (lf 7315497005) (lf 7315497005))) (node (node (lf 900803497552822404) (lf 12080144436) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 134702322573461) (lf 11677319212) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223433) (lf 1130537659237564472) (lf 6510223433) (lf 6510223433)) (node (lf 16577650871) (lf 747687700647411744) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339658901) (lf 963877534855512118) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953526425) (lf 954862082686615592) (lf 12953526425) (lf 12953526425)) (node (lf 2056413) (lf 6789077433839769534472) (lf 2056413) (lf 2056413)) (node (lf 3522833) (lf 1098975077108449316) (lf 3522833) (lf 3522833))) (node (node (lf 85835946946058649289785356) (lf 98959536488464) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 141300197728441) (lf 9371864829330008408128) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892515) (lf 1071933684510359564) (lf 1892515) (lf 1892515)) (node (lf 3490125) (lf 13960085584) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630618117) (lf 116561319460880) (lf 17181769832) (lf 4630618117)) (node (lf 25841409253391) (lf 109961632350236) (lf 25841409253391) (lf 25841409253391)) (node (lf 1053954476615417994) (lf 138004279394336) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773485231) (lf 9002758786880050085908) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 42334217805837) (lf 14362632278) (lf 42334217805837) (lf 42334217805837)) (node (lf 1499191) (lf 117659421818926) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 1071965573368102982) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153056760913526968) (lf 140748628738080) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 30238247673875) (lf 1144024269602144328) (lf 30238247673875) (lf 30238247673875)) (node (lf 1564827) (lf 1144026463994478632) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 8707601867903835865096) (lf 6510321693) (lf 6510321693)) (node (lf 3260711) (lf 135250937036836) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293661) (lf 1008901980485435408) (lf 53330676293661) (lf 53330676293661)) (node (lf 1728707) (lf 16845438984) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 108861046964236) (lf 15906709733) (lf 15906709733)) (node (lf 3391835) (lf 1099008063262589036) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2617319431) (lf 1008895936929988632) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 918820090991181852) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323589) (lf 1130537657895387172) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317388120144) (lf 9003056024455457079316) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 95667109314694) (lf 105564055535656) (lf 95667109314694) (lf 95667109314694)) (node (lf 105015642742935) (lf 139650191573046) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 16846225512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1720444884563509310) (lf 1062957271447273504) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 963870385950048390) (lf 1144031966183538774) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499765) (lf 1144024264971190316) (lf 499765) (lf 499765)) (node (lf 8523620447) (lf 8707691939896383438856) (lf 8523620447) (lf 8523620447)) (node (lf 3424565) (lf 7674674288259443916838) (lf 3424565) (lf 3424565))) (node (node (lf 88255274414894044026257412) (lf 1008916274136809488) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 698140415144149006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7449927751) (lf 891790796242812942) (lf 7449927751) (lf 7449927751)) (node (lf 3178857) (lf 8707908139066776682552) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1122313) (lf 954852741669879836) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 8265060165114212745244) (lf 1482805) (lf 1482805)) (node (lf 12322920488879407054918) (lf 140754334040102) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16443416757) (lf 91269531746326) (lf 16443416757) (lf 16443416757))) (node (node (lf 14161207443) (lf 116561319460908) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 117661971955796) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553951382) (lf 1130537662727225452) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 1071986461069115424) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 954848888546885648) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 8265060178308352278580) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474257) (lf 8781713103371979554824) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473729) (lf 1153051258119880742) (lf 3473729) (lf 3473729))) (node (node (lf 819750800901554310) (lf 100065759117336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259987013) (lf 140747891392526) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 101164599672846) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3449251) (lf 135253084520516) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 89620666875920) (lf 130855843250256) (lf 1597575)) (node (lf 11745452171) (lf 8264961083723387158552) (lf 11745452171) (lf 11745452171)) (node (lf 128106595131529) (lf 90170355646496) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307833233612) (lf 9932374036) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 109961364447364) (lf 13087719478) (lf 109961364447364) (lf 109961364447364)) (node (lf 134702591025317) (lf 13422362668) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 13154607172) (lf 123159329734856) (lf 123159329734856)) (node (lf 9372058511608756486326) (lf 1044925280483049504) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117110136316053) (lf 918839882200670272) (lf 117110136316053) (lf 117110136316053)) (node (lf 516147) (lf 918834384642424872) (lf 516147) (lf 516147)) (node (lf 2056415) (lf 96766150311944) (lf 2056415) (lf 2056415)) (node (lf 3375389) (lf 101166076067876) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663780156267462668) (lf 116553870016528) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231151800) (lf 8265096220299510841420) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990851) (lf 792724803277864972) (lf 1990851) (lf 1990851)) (node (lf 3457359) (lf 140751448440912) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9463472261) (lf 734172511369134104) (lf 17181802604) (lf 9463472261)) (node (lf 97318524510375) (lf 123155772080156) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162573) (lf 17181925408) (lf 59928820162573) (lf 59928820162573)) (node (lf 131407344877742) (lf 8707691946493453205524) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 918820095354028164) (lf 15033172035) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508503) (lf 109963242962996) (lf 65424767508503) (lf 65424767508503)) (node (lf 12544308438262509879364) (lf 140750777180230) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140753864818872) (lf 127555160834080) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 100615582834835) (lf 1008918477656555596) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056371) (lf 918833285130780716) (lf 2056371) (lf 2056371)) (node (lf 761933) (lf 91268592222216) (lf 761933) (lf 761933)) (node (lf 3244331) (lf 8781713118765142343716) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293649) (lf 900818886352863248) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412128261) (lf 140754333794312) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 127552744914956) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 1153029269094957112) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764917767) (lf 13087506460) (lf 4764917767) (lf 4764917767)) (node (lf 12886352046) (lf 7895990175650529263644) (lf 12886352046) (lf 12886352046)) (node (lf 130305886822541) (lf 828753601303609382) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577880275) (lf 1153056754470141972) (lf 16577880275) (lf 16577880275))) (node (node (lf 18143082831881) (lf 116561319460904) (lf 18143082831881) (lf 18143082831881)) (node (lf 9076653869361651925158) (lf 117660629778496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 16846274670) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304358953151) (lf 13959299104) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 31337759301653) (lf 83565836697616) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 1144026463994478636) (lf 12953559221) (lf 12953559221)) (node (lf 15101321431) (lf 108860778528776) (lf 15101321431) (lf 15101321431)) (node (lf 3506487) (lf 1153022670817132582) (lf 3506487) (lf 3506487))) (node (node (lf 125355399856260) (lf 1008922871206674448) (lf 125355399856260) (lf 125355399856260)) (node (lf 1630279) (lf 828747553117241358) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 140747018076174) (lf 16040927463) (lf 16040927463)) (node (lf 3342697) (lf 1153052358839484472) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40133852274697) (lf 1008895937198424092) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412517) (lf 8265105201110486532124) (lf 64324987412517) (lf 64324987412517)) (node (lf 663629) (lf 2056368) (lf 663629) (lf 663629)) (node (lf 69826975031351) (lf 101165136543766) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29139004497941) (lf 139651063988268) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511056563710617616424) (lf 139652339056726) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 778333) (lf 140753998405750) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 792724804888477732) (lf 3449251) (lf 3449251))) (node (node (lf 828746454143238280) (lf 360464) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114325167) (lf 7527136373262611120182) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942032) (lf 6051171644292049518604) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178821) (lf 1044936280431722552) (lf 3178821) (lf 3178821))) (node (node (lf 8486322024707295297670) (lf 116558433779736) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 1130504671472320532) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 8781541969884674048014) (lf 7315742795) (lf 7315742795)) (node (lf 3391869) (lf 114362497499206) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335443) (lf 1597456) (lf 8707908152260916215888) (lf 1335443)) (node (lf 59926403964965) (lf 9371846792941266337816) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044945627757707400) (lf 101165472088096) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 140747420729364) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 13422362691) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460757) (lf 15033172012) (lf 134702859460757) (lf 134702859460757)) (node (lf 123159329734856) (lf 1130534361507938372) (lf 123159329734856) (lf 123159329734856)) (node (lf 17249001705) (lf 140748494503968) (lf 17249001705) (lf 17249001705))) (node (node (lf 117110136283269) (lf 954870336271843392) (lf 117110136283269) (lf 117110136283269)) (node (lf 11584834534455200006170) (lf 1144019866924613672) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728667) (lf 1044909887320227848) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 8707745998485074772004) (lf 3522845) (lf 3522845))) (node (node (lf 990895282651873428) (lf 98959536521232) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1597507) (lf 137997836353544) (lf 1597507) (lf 1597507)) (node (lf 7852597349) (lf 11812306956) (lf 7852597349) (lf 7852597349)) (node (lf 3424597) (lf 16376004724) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000375941) (lf 89620398538776) (lf 1153051262549065832) (lf 10000375941)) (node (lf 97318524477583) (lf 819740897712603164) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827885064449117683724) (lf 828752501791981604) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449976913) (lf 8560172037099036901396) (lf 7449976913) (lf 7449976913))) (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 123157382692916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 16846028880) (lf 117112149942421) (lf 117112149942421)) (node (lf 208914994790492) (lf 17181311008) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 118209782161559) (lf 1144026468625399884) (lf 118209782161559) (lf 118209782161559)) (node (lf 9224227824150015983770) (lf 864791188308672556) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 936845488643768328) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 936845490657034278) (lf 3457325) (lf 3457325))) (node (node (lf 1351843) (lf 864791188308672528) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 1130494775330652172) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 8781713105571002810380) (lf 16443547813) (lf 16443547813)) (node (lf 3473761) (lf 114361557975096) (lf 3473761) (lf 3473761)))) (node (node (node (lf 11208302727) (lf 107212853051420) (lf 11208302727) (lf 11208302727)) (node (lf 1573041) (lf 9371756723147742019612) (lf 1573041) (lf 1573041)) (node (lf 8707800064226900869260) (lf 936839992360697894) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852679221) (lf 10066591766) (lf 7852679221) (lf 7852679221))) (node (node (lf 44531361882121) (lf 139651063988264) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653868811560468630) (lf 116561655005256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672278) (lf 2097307) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445881521099733975230) (lf 15570108448) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18143619751945) (lf 954846689523597328) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 9371909855430677545006) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 8707800026287440527368) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 8560226090190170095654) (lf 3359035) (lf 3359035))) (node (node (lf 30239724216359) (lf 702645107438092312) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 1130517865209397262) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577847527) (lf 8560027918612425900046) (lf 16577847527) (lf 16577847527)) (node (lf 3457393) (lf 9002902928456405270596) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760533807327459983364) (lf 1335336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 64324987297813) (lf 12214255656) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436416017) (lf 17181311003) (lf 5436416017) (lf 5436416017)) (node (lf 17114783987) (lf 114359276273686) (lf 17114783987) (lf 17114783987))) (node (node (lf 46732801187861) (lf 954862087988478004) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107974297) (lf 105557411594280) (lf 101717107974297) (lf 101717107974297)) (node (lf 778323) (lf 8707493781512778776584) (lf 778323) (lf 778323)) (node (lf 3383707) (lf 8560036937906308562980) (lf 3383707) (lf 3383707))) (node (node (lf 101165338640520) (lf 12885426192) (lf 101165338640520) (lf 101165338640520)) (node (lf 1441187619047702584) (lf 7896107283534492270646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 8707529812508821061644) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 13154779204) (lf 3227975) (lf 3227975))) (node (node (lf 31338833174537) (lf 810731499300388888) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 16845537300) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726059) (lf 130851414065166) (lf 15906726059) (lf 15906726059)) (node (lf 3506557) (lf 127556637229126) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 1138821) (lf 3441023) (lf 17181491270) (lf 1138821)) (node (lf 57727112224777) (lf 810731499300421656) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 1130512368188047382) (lf 128106595147973) (lf 128106595147973)) (node (lf 893035) (lf 1153051256509267982) (lf 893035) (lf 893035))) (node (node (lf 110511187370119) (lf 1597484) (lf 110511187370119) (lf 110511187370119)) (node (lf 93091568025198314593222676) (lf 14362001448) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223437) (lf 16845832248) (lf 6510223437) (lf 6510223437)) (node (lf 17114783927) (lf 135249997512726) (lf 17114783927) (lf 17114783927))) (node (node (lf 117108525670547) (lf 1144013272338382900) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115288703129) (lf 819754091852234792) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827037) (lf 81372987424776) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 1044931881579905060) (lf 3244303) (lf 3244303))) (node (node (lf 1269899) (lf 15033171984) (lf 1269899) (lf 1269899)) (node (lf 106115691389105) (lf 9371954895824997842998) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 882782497342226444) (lf 1925351) (lf 1925351)) (node (lf 3391821) (lf 1044943977013116998) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483101701) (lf 105564055535632) (lf 129757942218856) (lf 2483101701)) (node (lf 11068532865973856059404) (lf 98966515908636) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772262603) (lf 1269792) (lf 15772262603) (lf 15772262603)) (node (lf 909359) (lf 792724803814735892) (lf 909359) (lf 909359))) (node (node (lf 24740957921293) (lf 14228414548) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002839869819446395028) (lf 109962840309806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1044943975603830854) (lf 14295916691) (lf 14295916691)) (node (lf 16443580601) (lf 1044926379994693664) (lf 16443580601) (lf 16443580601))) (node (node (lf 7822230220957683957892) (lf 1144021520621748288) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2056381) (lf 1144024264971190312) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 6789140484234552836104) (lf 6510321749) (lf 6510321749)) (node (lf 3162407) (lf 127554355527716) (lf 3162407) (lf 3162407))) (node (node (lf 53328528777241) (lf 123151745122320) (lf 53328528777241) (lf 53328528777241)) (node (lf 1614019) (lf 1130512367248523272) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 107761535320076) (lf 7852564549) (lf 7852564549)) (node (lf 3473751) (lf 1099005864239333480) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13221798021) (lf 900809545872900120) (lf 13221798021) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 1008892084880736284) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912724082829) (lf 16845668388) (lf 114912724082829) (lf 114912724082829)) (node (lf 1657385143260479568) (lf 130851816718356) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 95667109314694) (lf 107214463729704) (lf 95667109314694) (lf 95667109314694)) (node (lf 100617327796375) (lf 116560447045686) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 1130537660848177232) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089087) (lf 140749836845088) (lf 2089087) (lf 2089087))) (node (node (lf 963870386017198226) (lf 1144030864524427348) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 532541) (lf 1144019866924613676) (lf 532541) (lf 532541)) (node (lf 1826911) (lf 140749300629512) (lf 1826911) (lf 1826911)) (node (lf 3457327) (lf 1098975077242667046) (lf 3457327) (lf 3457327))) (node (node (lf 29140078370853) (lf 954868679756480528) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377247941) (lf 1130531059214909452) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274567) (lf 747675606019473422) (lf 7047274567) (lf 7047274567)) (node (lf 3195235) (lf 130854232637496) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208417415) (lf 900827138327379996) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 8265042150715703230492) (lf 12282388627) (lf 12282388627)) (node (lf 5436399631) (lf 1130533259983028262) (lf 5436399631) (lf 5436399631)) (node (lf 16443662517) (lf 90170020102166) (lf 16443662517) (lf 16443662517))) (node (node (lf 10134659219) (lf 105557613084716) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 117661435084876) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804116066455) (lf 1130537662458789992) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358772929) (lf 2097184) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 10330320810210796666888) (lf 810733698323546128) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8523341879) (lf 8265006135112823734324) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457250336) (lf 135249057988616) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375425) (lf 8707908129171172032550) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120685952352403462) (lf 10200907800) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035945575395639430) (lf 1130533258372415502) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 11812323342) (lf 15503777959) (lf 15503777959)) (node (lf 3252619) (lf 129755526299716) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 117660831105059) (lf 1153052359779008582) (lf 1138823)) (node (lf 3154485291) (lf 8264925054926368129048) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147913) (lf 1044920335768289302) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315497005) (lf 738671705165398036) (lf 7315497005) (lf 7315497005))) (node (node (lf 109960357789828) (lf 13087703092) (lf 109960357789828) (lf 109960357789828)) (node (lf 103916265447573) (lf 12080021548) (lf 103916265447573) (lf 103916265447573)) (node (lf 5436416017) (lf 1130512371275055172) (lf 5436416017) (lf 5436416017)) (node (lf 135805995245751) (lf 96768029392928) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117108525703317) (lf 1008913531129298998) (lf 117108525703317) (lf 117108525703317)) (node (lf 864792845495992472) (lf 1008905279020367912) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810587) (lf 82472499068936) (lf 1810587) (lf 1810587)) (node (lf 3277079) (lf 1107982276363206692) (lf 3277079) (lf 3277079))) (node (node (lf 85837127537679366701088780) (lf 100059182333968) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 141300197728433) (lf 8265096213702441074752) (lf 141300197728433) (lf 141300197728433)) (node (lf 1990891) (lf 792723703766220812) (lf 1990891) (lf 1990891)) (node (lf 3539277) (lf 1044949474571255888) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2483200005) (lf 123158389325840) (lf 130857722298476) (lf 2483200005)) (node (lf 61026049777679) (lf 112160655638556) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 138004547862560) (lf 1679437) (lf 1679437)) (node (lf 140203773452463) (lf 1044931880506163220) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479093899) (lf 14362001475) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339772796967) (lf 123156980039726) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 1130534361642156102) (lf 1744981) (lf 1744981)) (node (lf 140753999134904) (lf 101166881374240) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 47832447000599) (lf 954875276826345539) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056383) (lf 1008922871206674472) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 792724803009429512) (lf 6241820749) (lf 6241820749)) (node (lf 3309863) (lf 17181212708) (lf 3309863) (lf 3309863))) (node (node (lf 35736342700049) (lf 1144009971319816208) (lf 35736342700049) (lf 35736342700049)) (node (lf 1613893) (lf 1044920334828765192) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 8707754992490189996044) (lf 16443580645) (lf 16443580645)) (node (lf 3440987) (lf 140753327489132) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4764803079) (lf 1144003925751349272) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715618958) (lf 963856087935975452) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724033677) (lf 140748495478820) (lf 114912724033677) (lf 114912724033677)) (node (lf 7986913395) (lf 9076843000750429503508) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 112155286634531) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322663) (lf 109964048269376) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 15838961772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884026638398) (lf 13288128544) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1253401) (lf 702645106632753168) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 954875276826345516) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 1153022668803866632) (lf 778327) (lf 778327)) (node (lf 3473717) (lf 101166210285606) (lf 3473717) (lf 3473717))) (node (node (lf 125906229436549) (lf 954875276826345488) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 738675560569667598) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 936826793187606542) (lf 7986798663) (lf 7986798663)) (node (lf 3211625) (lf 1153049060304551992) (lf 3211625) (lf 3211625)))) (node (node (node (lf 40133852209159) (lf 954848888547205148) (lf 40133852209159) (lf 40133852209159)) (node (lf 31339638579237) (lf 9371864809538799108124) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920488879407054862) (lf 138001058758712) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 1103514964915290292) (lf 828759098526203926) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7748434236364146507923) (lf 123156241842220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542169) (lf 123159530176596) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108003719927611542) (lf 140754334613612) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3227907) (lf 1099008059235991584) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462613) (lf 1008892084880637968) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114341567) (lf 8265096207105371308084) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942032) (lf 9003074032256896827400) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506497) (lf 1153052357631524902) (lf 3506497) (lf 3506497))) (node (node (lf 1035927981531652258) (lf 105563317338136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 137998641659924) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 1153022669206519822) (lf 15638257865) (lf 15638257865)) (node (lf 3187075) (lf 17181474884) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204363) (lf 107212852920336) (lf 134154378182736) (lf 1204363)) (node (lf 15772016811) (lf 8265006119719660945432) (lf 15772016811) (lf 15772016811)) (node (lf 128107132035209) (lf 91269867290656) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906717900) (lf 1062930883167911956) (lf 15906717900) (lf 15906717900))) (node (node (lf 1006739467) (lf 12886237248) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025301) (lf 13690830892) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027423944) (lf 16845930564) (lf 14027423944) (lf 14027423944)) (node (lf 17249001717) (lf 1062939679260966944) (lf 17249001717) (lf 17249001717))) (node (node (lf 99516339626117) (lf 918841539252813888) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 1008906378532012072) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 828737101985218568) (lf 1826971) (lf 1826971)) (node (lf 3391773) (lf 8560118002699601379364) (lf 3391773) (lf 3391773))) (node (node (lf 103914386137229) (lf 123151745089552) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151792) (lf 2056219) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990819) (lf 8707610877302113878028) (lf 1990819) (lf 1990819)) (node (lf 3539279) (lf 15570698344) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10000343173) (lf 10939990040) (lf 17181818990) (lf 10000343173)) (node (lf 97318524510351) (lf 139648446742556) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 747687708499165220) (lf 59928551661581) (lf 59928551661581)) (node (lf 139654017663150) (lf 8781478922788425629716) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 112159649513604) (lf 15033983072) (lf 112159649513604) (lf 112159649513604)) (node (lf 65424633258023) (lf 112162266251316) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544200348022960848916) (lf 140754334302278) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2089211) (lf 129754184122400) (lf 2089211) (lf 2089211))) (node (node (lf 118207768879251) (lf 1008918473160097859) (lf 118207768879251) (lf 118207768879251)) (node (lf 1400987) (lf 954862082686615596) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 8560036922513145774088) (lf 6241755165) (lf 6241755165)) (node (lf 3375405) (lf 9003074047650059616292) (lf 3375405) (lf 3375405))) (node (node (lf 303139) (lf 954862082686615568) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 1130481581190922252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 129751768203276) (lf 15906676933) (lf 15906676933)) (node (lf 3375457) (lf 7674737348549831868472) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4765048839) (lf 89620666974236) (lf 4765048839) (lf 4765048839)) (node (lf 1450158) (lf 7379508363183486566428) (lf 1450158) (lf 1450158)) (node (lf 130306960629901) (lf 1130504672680280102) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224480056519836713138) (lf 96767089836054) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898505) (lf 117660831105064) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925142) (lf 123158187999296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 16375832692) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310388927) (lf 1044949469739221024) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143619768329) (lf 810731499300257808) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559197) (lf 1008922871206674476) (lf 12953559197) (lf 12953559197)) (node (lf 17114603743) (lf 1153030365385375752) (lf 17114603743) (lf 17114603743)) (node (lf 3178809) (lf 107763280150566) (lf 3178809) (lf 3178809))) (node (node (lf 1026919682161262724) (lf 1144030862041055248) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5839069255) (lf 1130511268139532302) (lf 5839069255) (lf 5839069255)) (node (lf 16577798375) (lf 792723703900438542) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 1153055657374416952) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40134926016521) (lf 1008913529384468508) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339638464533) (lf 9371954881531346681884) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436448785) (lf 138004279984232) (lf 5436448785) (lf 5436448785)) (node (lf 13798732086116386390102) (lf 107762206408726) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 46731190542357) (lf 819754099167117364) (lf 46731190542357) (lf 46731190542357)) (node (lf 11511025036863824265240) (lf 139653010145376) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761939) (lf 140754334695542) (lf 761939) (lf 761939)) (node (lf 3482023) (lf 6789149506826970382372) (lf 3482023) (lf 3482023))) (node (node (lf 84122707067016) (lf 11677319184) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 140752589668560) (lf 8707502790911056789516) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195205) (lf 1062950678941237304) (lf 3195205) (lf 3195205))) (node (node (lf 31338833174565) (lf 117657945423896) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 1130512368053829652) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742763) (lf 114358739402766) (lf 7315742763) (lf 7315742763)) (node (lf 3416479) (lf 8560226107782356140102) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597587) (lf 10939072528) (lf 1153049061915164752) (lf 1597587)) (node (lf 59926403915789) (lf 9371954879332323426328) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747592) (lf 138001057775648) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 909419) (lf 792723704303091732) (lf 909419) (lf 909419))) (node (node (lf 7453250302387237781643) (lf 13423370312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702322458773) (lf 17046683692) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 1130517868967493702) (lf 1728595) (lf 1728595)) (node (lf 17249001657) (lf 96768163627040) (lf 17249001657) (lf 17249001657))) (node (node (lf 6641530511650192507012) (lf 963877535526600768) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564861) (lf 918844280247222312) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 1062924286098145288) (lf 2056395) (lf 2056395)) (node (lf 3178789) (lf 108862657576996) (lf 3178789) (lf 3178789))) (node (node (lf 990895282651873420) (lf 100059182366736) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 565315) (lf 738675560167014408) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1062946278478807052) (lf 7047258181) (lf 7047258181)) (node (lf 3473749) (lf 16510222454) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074117765) (lf 89620398571544) (lf 1153052362060709992) (lf 11074117765)) (node (lf 131403519221927) (lf 864776894657396764) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 1130504672546062372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449944145) (lf 108861583835156) (lf 7449944145) (lf 7449944145))) (node (node (lf 3154255887) (lf 10939105320) (lf 3154255887) (lf 3154255887)) (node (lf 101717107957911) (lf 139650057355316) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470319253) (lf 1044949473161969744) (lf 134704470319253) (lf 134704470319253)) (node (lf 208914994790460) (lf 936849882931986464) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 118209782145171) (lf 963886874261880899) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 1008906378532012076) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 11812274184) (lf 15101304989) (lf 15101304989)) (node (lf 3506477) (lf 11812519974) (lf 3506477) (lf 3506477))) (node (node (lf 1368227) (lf 900819985864507408) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 1130504670935449612) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 1153051256375050252) (lf 15369543845) (lf 15369543845)) (node (lf 3490145) (lf 8560226100085774745656) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13355786375) (lf 810737553593761820) (lf 13355786375) (lf 13355786375)) (node (lf 3691421747) (lf 7379517370382741323804) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 11141341222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852564533) (lf 1071939182068498454) (lf 7852564533) (lf 7852564533))) (node (node (lf 44532435656717) (lf 98966985670700) (lf 44532435656717) (lf 44532435656717)) (node (lf 1515577) (lf 117661166649416) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 2097403) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445881521099197104318) (lf 15838576672) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 31338296188949) (lf 1008889885857349648) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362592311) (lf 9371954891426951331886) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457348688) (lf 127552476479496) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391803) (lf 127554489745446) (lf 3391803) (lf 3391803))) (node (node (lf 30239321546759) (lf 702645107706527768) (lf 30239321546759) (lf 30239321546759)) (node (lf 1035945575462789314) (lf 10403037198) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 8707601871202370748430) (lf 16040911047) (lf 16040911047)) (node (lf 3482023) (lf 114362363281476) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760605864921497911300) (lf 548904) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93089501971846011145191444) (lf 12885426216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 794705) (lf 891813891691561016) (lf 794705) (lf 794705)) (node (lf 16577880279) (lf 8560226081394077073430) (lf 16577880279) (lf 16577880279))) (node (node (lf 86321931657363) (lf 963877534721294388) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639157) (lf 112155286667304) (lf 12416639157) (lf 12416639157)) (node (lf 778315) (lf 639585916024897544) (lf 778315) (lf 778315)) (node (lf 3178761) (lf 8707610890496253411364) (lf 3178761) (lf 3178761))) (node (node (lf 101165338624136) (lf 13422362640) (lf 101165338624136) (lf 101165338624136)) (node (lf 11806208975238779568160) (lf 9371846809433940754486) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925349) (lf 738667307118886924) (lf 1925349) (lf 1925349)) (node (lf 3408201) (lf 1062957276011003972) (lf 3408201) (lf 3408201))) (node (node (lf 57728185999399) (lf 819738698689347608) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101424440460528091144) (lf 1130537656821645332) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16040943819) (lf 135249460641806) (lf 16040943819) (lf 16040943819)) (node (lf 3539325) (lf 129755660517446) (lf 3539325) (lf 3539325)))))))
set_option maxRecDepth 524288 in
private def p30126 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6616c832905b5464e01a9160805f06dc017472b81821cac8c8c7e70e0d463e004800502854636002814487bf0ea41ef470f8fae1c3a155c06507c50a9e1558321054d42ee29d87f18aaa15c23f2c06b21751f1e0878543099519de2bd86770f8e1fc43f2518b9d82052e0b08e14828f052c00881468db71a1c36d5189a312462c74a82031d85462e10382091d21462668e8d17040a34428c3c1bd007e07428c2ce151d82055472e518381ce047a30dc017015e41ba30bc61b0afe185a8c0c53501564484307822722ff1fec39ec7df0e791d063b98740a2fb171c2f6517b8d2e132a0ecc5bf03b112f625e8522a2f3188c37ec4830df945de04c80b2a2eb188c88b51738d4a15da8b8c837035e225a8b7c62320bd45b61b882d2a2d7039c0a251698f0e1fdc3c9516793d206c4557515fa02a404431d9012a0cf419c11947d58eca1f5239cd15f0e7145962db90aa839306dc015821f0391458e0738124a2c3026405b4f939f223e4c31d8f8ea2bf1fdc402515b8dd215da2bcc3a70a7614f41e9439b8736456a2bbc5790a0e15da8aec80d0ec70c743b987628ea70af440387ed0ea5456e4fc81a3146945662a18384a2af455c8ac81b513dd45664fc9157836206bc56b419f8306067a8aac36d0c65454e8a981af0352276a8a9c9ef034628aa094c39b0251454604c80b4a29f129432b514d813203128a5c6d30c61452615981e4a28f0db41c951458742015c1ed514384c20cf28a0c045024144fe0df85e10b311bfe31b86fea27b1fc43804c8d8c6e1f325ffcc8d04ee2ffa89dc4b522731fe43cec7ed0f3944de01d83d0a26b06dc85781cc8feb0d841be46f38fea1bcc3dc8562a2670d1c35f43b7873e0eda3bdc7ef0ef544c67478eb503f63a7a897c50f0a42116a896c2b3162544ae0db81c89b37016c04640e181b603846cd4e0b82ba055c0b18e0aa2530d3435f51258d724492893c39f0b3e0fdc1db51258ca6148a017c2770b4200bc0e547578372014c15881e30e4f0bdc39387ef0ead02ee0738120817302e400380baa237446c2b151238a820ef422d50eb86c243aa890c3510c1e1b0a88fc3470a5615240da911d8aca446e1c091158f7e1f043b744438aae445221ec43d09f2110a88cc5270abd445e29a860920bd445635b86e722270dbc36f439b836206ac4ed41298252278c0d48a168253068c0d78a628247048c0048128873306f401c85bd052a075a04ac39b063e0e62049c095000a024a888c0450799443e00b8011018944362ff842c888f026c22380b6a20b01a4882510b8aca44263679107a0ae1eda389c7ed0e2544161d484e70bc60f9a881c3750dc144062d883caa1ff16cc2f950fd8b42072287cc1bf21f143ee0df85e703e143e616081f28db70dcc36d50f78976130429150f58bb607ca879c1bf0bb607c2878c66d0d6143be13082d4a1db011409250eb868e0e023acc7210eb11b8635b86e08eb71f5c3ad41ed837e07b25f5c40521b91f8625185228de31bc43f04be997d62fa429150e98e421f3a873c5bf008e0f3a872c7b50ef11c863f88720a1c7102c870c5d921b9027e0c3809e847708ec11a833ca1bf027406243e187520f8286ec3a907c543662ef85e7049141ae1d490d88f2b41ac3ca50db8bf218c286cc5e707c5435e2f281f283eb06fc0fa50d581ce050a869c4930ae1434608c81070041433e0818113004106762a1819ca19b150426450cb8bc643261d483e6a18f42d42b250c58752179c1f350b3830642ca861c1bf0bce07d2860c53d0926116a858c18321611e464018790a17f14f422d50bd8fe21dda85dc5e703e51e8640187a0a1731c5c3dc46f78dee1e5285bc7f70e7142d682d87b88f531f043d446f58dea1e923aac7a90f821d52859c54521630d5c0cf50af8ef21ed439246db8d6e1b6a856c187018942ae2fc86129003200432450a98e9a1fb43fc50a78bba18c2852c5890b1e18c2851c57d0afe18c2850c6f90ff9427e3119097213b192c400c80110061f6284dd0790c161fec32487dd8dee1f7283cc34f20f1426682b87f2a12f154c31186c8a12b0cc412850938162067a848c1c103860cf2826c6232099423e1918250a11b10a4291508b80b2023c00380c4a0db0d7c8365089a0a20dfa843c7690e2f1fdc38b5085a0a20df23a5c7f70e95420e1d583ad0a45420625084b8a0ff128426e505da0ba193283ec0f10cb2132a83dc60b044d41e629c90778c161b0a83ac1810a720642828d05b0ed11bf61a8860b0c921f643ed86fd0de61e443fa86c309ea4142839c359021a0e12838c1a912fd41be0cf819b06b20492836c25f05791f1629c86c08c7316ec1e846378fde1c9a065c6370b0e18e2064c0c9001e032a3b8c80d06fa1bee37d87708e931bec3a446ed8dda1f142bd5067a0ce1b3a835c7df101141a609c817ca0cf20243a3c7df0e8d419611987d90e87200c3a1506381ce0082830c4a30995417e32486c320bb1f6c82dc7f70fe9416602c80c4a0af200c400505586420b52829c80110121bf437b87f30f2a1b0c828c4f908dd413e1aa8392a09b0d8c2a986cf07021c6e40088030ecd1be637c871a8e131c5c3fb8708a09711fc824c54b0ac906760c1810f03390e160c1819c87070e141888382a08f06042968345035a06422b4c42708b1159e2b484f50acd411630183370a45) (ReplayFast.packedGroup 6 0x497e2d481caa4bb109c301525b84c20b5a3acc75905ed49662ec85f2a4af101c1e749ff856227fa92ac03104ee072a929c5bd03ad491601983ed248a072a928c26106e20b5a927c50709d949362be90dca49715f40ea5249826e03ba923c30b0d61491639087cf22f9490e2888570a483016c045523f84ee00bc3ac82f8a47b16cc0ea515da2ba1b2a91dc03b0826023a91cc03903a148de02e808aa46b017c207808ea35f017c8d75209821a0d642a2838488c701648a6445d88ba142c2315093848a424a733d2091ccd449e3e790bd08ee449a919c301072548c62b187350f7148be2f281f0a45b085c2cc522b86aa0a8a914c4c507a5489e2c38610a44b1a742bb52238cda131a8d0c5d52341485e28884c8a3fb1aa42bb4ddd8a8a482a6edcddb242e37728fdc22b04ad37768fe8ddd081e3c7a6eecddb1bba47ea795c39104b9378685286949bbb017c7928f2b1bba18fc9108de0a293014c8a44f2b80be3c9423490c90bbe3caa910c5df2191487e29d84c8a43b14ec291521b8a7a1162084c10901dd48662ce85eca42f119c79252158b4e0ee2909cadf025e2b0a908c31f05b9483e01d920d8b620f3a905c3570709482626b8f2ca40f099c0775181a3023c0a902c5450335480e264851908b548062898570a3ff017487e51fd9bb647d48fdcf2508ce3c7a8fcc05d011d47de2628638a3eb017c1f051f380be41b28f8c5db0be547be214809e988731046218522a3db16b42f94dc580b605126bacd751b8a034c6bf46518d6a194435951eb8b6e0f3a8f4c5d50be61b8c85151e7a14646da8f2c6e90129478e2ea90daa3bb1b8c2bb4f238c823c8a8e3c53f033535d606c80df1ae946d628884caa3631cc40f151819e0e07fc77a50fd847e424e2f081f0a0f71a8c04a506f8bce0f92836c5d907c94116296856281db420c076470387ea1c0a401c18320dd1fde2e491c68fdb01348da47e986a246023f3c6bb20891f7e1a8907a8faf0e9c8ee47cb806a022a3e4c05901151f0602b91b08f7f06dc87e414b82c6052a0c8c18103211ece2a29092839b06dc0e641cb836e072a0c9c181032506560c08194831b06040c6418f8302063a1ddc39f07751dce170906c83cf06e40f343db87420f6a0f1c1b903c51c763b9871c8e1b1dcc386475f8f821d7a3d8c7c10f7d1e363e0878c8f171f7c3c547838fbe1e0a399c7df0e651c2e3ef870a8f031fb43c0474d8fda1d3239ac7f70e691bbe3fb86ee8f0f1fdc3c3476190061d823a8c8030ea11ebe3eb87e884271f9c109457b8f9615ea3d6c7c90af514163d985048f571ebc28247618f5614123afc7b10a091cd63d68504863b1d8418e46ef8ebe0c72109c7350425000e3778002a3c3163c30951a9830646a28cdc5df07bd453e02b919a85570ea415541d9837a07622d2c6b9229d07262d281c8a21b0eac886402f840a00ba888c3a72221444e35b9112a2030e9c88050f980ce43e28efc5db21fd03be0c280ee8caf1ae432b46d98d6e1b6236ec6b70db91b7e35b86de83e306fc0f841ef837e07ba216c3ab085906660c181988337060c0cd41a1830606820ebc1bd03ad074e0de81d283ab06f40ea43cd874e0f321e9c3a707a5180e35d860287cb0ea41f2426b838609aa256c3ad095907460de81d08f8b0d4c3e243cf874e0f3a1e5c3a70795435e03390d6a37b178c8de519980ce4662879c06321e5430e03590c2a1cf0e9c87351dd889e0f3a8edc4a309d13236328869483cb17240dc8c8d03c90a36146833ca3b301740df823d03e1475e02f90c8a3ab178c86e43e787520f9a8e9c11f23a3005c05951cf80be47362ef90dc8ecb178431847318eca1cc28a4c1ff2291472e28484e8a3931564881510b8a9a442a3d2c5050f4a13728e3c1ff0266323664685eca38b022c00380c6a1af06fc16890d68c37151430d42c3837e0b0a3cdc7f70f35470e843837a81db449429180ed0959470603590c4898703ac29144bd898612f21dcc39f077145260dc85c922911f960df87e48f4b1e943f687ae8fcb0b043f251bf80ca43228a5c4b70f361fdc3dc855e8587179416147d58bf2452a2fdc5fb0a451c163ea870489bf139426f51bd875201a427383e4a377150426551b98bb20f8e1d4805f07c546de2ea85f28cc7169c2598662a36b07f4159872702651d76401875d063908e611c833ca367163c31a51b18562466a8d7c3a90bb2103c1f151ad837e1f923bcc67b0ef21cc28d5c68d05b102460b68090a1eb06fc87a44d1806e022a266c4cd0a1213428c8c68d09dd1c1e3f3870701810f461d383d08efb46443be51a98a86066a8d3c57f0c6946961988246a2930ac40f24289851e0a2419e413383724522072c0e5026543ce11e90f288a7162c2c680208893114c224852289bf137c29147ef827a05f2167c67d0b310b2616482cf06791f8e20385f28ef31d943f541f3837e07ca378c6f10ef11dde3f787e287cf1a341f3407d8eee01f28a4c5d1229102162fc86148107020c000808485870b0c0f951a3873e00a41dc51a18bf218d2369c6d3019544f610b833c8eef44f43bb519f832e049a8cec1b90ba20ae40f2519b8372174c0f251998bb643e28cbc241019144de289845889e30ea4204913689df13bc28884f0a32b01ac83547b5894613b231cc3a70c711c0e8be804f0fa6020416dc7b50e05)) (q (ReplayFast.packedGroup 6 0x148a9dbc1c1037e091a9dac52d25814ece25184c8a7630e9c1d58458a75f01cc071462b841e02fc31553ad8842106c2ec90c8a0cf14b40d593a48f4f1bdc3d3462b86d218ac83353ab8a5a06ac9d290b90ac54ea6240854b0a5a06ac9d290b90ac91c3638687c2a74f02c40d042298a32144c276422584520c4c11253a5869e029c0c953a392fa4e860d58a2aa273126c22e50818a621984362913921014e7e08682a6a73b0d0c9ad50a99a5a3cc41008efe850f42a4143539b8b6a184c2c7c58f0cdd4e6618d8284a72f0dd4127c6850ab21b72125c24f0656092a9cac10f23514dae1ac936aa24314a496a9120a6274c4c3615393821e13229c8c13b02f94e3e306847526814e362ab86e327170dd436f53898a7e41ca38dc71b0d994e1e1b786e726d94e162f281eea707083c3f453818cc20a0a9bfc4ab01dd4df61b68256a6f74d542bb853d092d4de601b808ea6ef0db41ab9375861a1ba41ca5373861a4c929b8c6e90ae54dbe28484eca6db0d541838394a6734ce43fc50538c46414a9b5c10d03314da6304848710014d762dc81d48e9308cc3a4846ea5cf03c497352ad869e4ab4330871d0ffe4d729b3c5350d8549f6107927ca6cb03ac32ac65509594d868bf86c2a6470b0403390d495b7028456d51598eba1cdc111507186120e5239dc34904be0b8c0e3827f0e7608a256ecf111f5e2ad62dc81d2954f1a1c36e4a81a6ba42840ca49f18a764aba4bfca9520e22b3c4bf8ab505be182c1a88303061a2b0c54089f104be071c56e827f0e9e1d3439e87f9154e08a256ec0f101ea03e45168add06ae4562966c43f09fe157a55ac30915692b6e0788198954f1b0c83c80a10a5628b48588ae092ff41c45678adb259a0e4c1b6836f15c62a9c4bf52cda0e22b3c54a835106ae0d545168ab520f21fcc82b932315c62a040e3936125994d8e83c935f8fe6415c9a8c36725dd4c8e8388acf15b61b9404a4adba0e22b3c56d8ae306de2a0454a9323072a0d5455a935f12fd4c8e8388acf15b64c8a992c35707292b6e5408a950c160d448388acf12fe095c1b6935f156a0d5456d86c320f21494298932514592b6e8388acf04ae0db454a8a8112fe4d7c55a8355072a2b6c51681ab26a12b6e3fd873d0fe6415c8388acf152a25fc56d87df26c30c5c977535f8c160d440e392c9145a0d5c1ca935f0ff61cf41148adb814202ac8598adaa6bf1b0c29593518dd22b82964c60b25170d4483c80a726a12a9e54a8aa7041e182c1a8862525924a2c27a86c320be1fcc06c874304654a2e31286cf1002202406c928aa6b7083c1135071952a25fc83881b5145a4d6c570535d8c1e14d4362535b8a7e4d54571935989064d5e3059340a6ab155c3718572a6a714d4890473b8e9a1cea9a8d17f04514d3e34f84eea69b1ff49a5c7b1269311fc2af534781e212da9a2c425087d4d0e2ab8572a6830d8c311933f8aa6200299ec6c3266a1fca99dc5570dc14ce63ce84b8a66f0df43b39335a0ae4bba999c1e922d94cc61b186cca65f17e42da8610a5df154c977523386d648ca8f2c30d23c94cb605f8e08a657202c3d884730abd4ca61a686610d814c9e3d484dca5a3200432484ff25a21f6a992d2bb15b94c8e3728ae2a643189488b531f82f200d498ec05b011d4c6e176837ca633144c22f531788be116c98ac5b707a14c4e3af87fca6234214360530f84be4c02986c37d2617414436153098c462002983c6c3260b4a9c21c5303884a10e2980c661257d4bfe08a84caa5fb182421c52bf869a4afc36052fb8b760f3a97cc5e103dd4bde29f8384a5eb155c2b852f3894e03ba978c1f91e814bbe31186cea5db16e40eb46bda0ba1af2975c10d05494ba625184eaa5cf196415252e5884a11ba971d20108bd4b8607882a6a5bf189440052dd861a025296dc6e925b3125c2bb52d78916445a829d0530d9d4b563fe87b10abd4b4e03490d49003200436752d18f0e10fa6f0c5dd1bc14b3e1b5830307254b36305907922fe088a965c36b06060e52964c369154d4b1e2f183dea58b1e5423652c38c561b3a960c0f503214afe8548282a57b128c26352bb82360e1295cc79d09694ade1b6824ca56b14fc90552b38cea1b32958c6e90f2d4abe2aa8572a55b0d2429780ad255703f40ca47978a7615ca3a4c7490f2d1ea63d4880aa553178c1f152a78f1a1ff2952c7fb0f1610fa388c7170e214a8e764818b1c75413e1b582fb209d4a861818094a53f010c0e8529d8606479294dccfd1b26080c6d252998b66074a858c53f21614a5e29f819ea52b01a41f0529386d60c041ca529182da45aa947c5b3251b00e40ea51f3881e47ca3acd25f04f21d627f9c5af0b623fca945c7470465418e0309062a513174c0f1528781d209aa18ec2330e8e0c72942c5570db94a0e2ea90fea42b12cc90a47c18f820ac4393509380c6424a940c2db0fa617242f6527f856229f293ec75d0e6e089a8d9c589236549ee01f81d4a4f316f40e947e38b621f8a935c5bf24d501fe16d807ea4cf010c933519f807a467a93bc5bf008e075293ac0430b7a0a7c0eb52738f461362938c041079949be2df804707a5443604d910ca4db00a4040526b808e0f42934c5b108221f5a8fbc04523ed1f5e02087d6a4af16c492b52678b66499614981d6a4bf09e492f526380d24382930c5ab076d) (ReplayFast.packedGroup 6 0x3dc4b34bcf81fa03e44a74baf800a42b25d0c405278d1bc686386c28047008c639432d85fe0c2c0a340cd807e4d72011cccf00462e84066832d05822e7c35486f0974b30540fc8c16865b2e9430e80cd26ba001419b832d215a500a5d2ccd307cf17e49eb40cd819a334c2ed90fd047e005403393e503dd03369f780cd07ce4d7401f807d0c2e44bc2058bdf08d6328a1f3c5db019a2e845d286a1175e01ac1f391ac975f148428b850f0a3a2f8a5d2d3ef019a148428b850f0a3a2e945e78baf179e102c2348f24974b145c2ed93ef019a2e8428e8203174a0ea403591ad081643249ff84ed027a4f045ea846919052e965d08203019a2e943548cb5174203341018ba50d5211ac5f64be3974a080c5e78baf88d6310a5d2cbd508d631fa5d0c2c117551f96021935c80fb011c9ae4023999e0b040118bab1996080462f4023999e2e942dc8ba1277a4d740238043004600fc16087e5019a2eac6058bdf0092332c64a8bc317f6335c9e880cf02a601f49ee4ba585822eac5d28cca8fcb061428b851d00ce435c3f24ba5840e31125d0c2c11756332c1048c8489e713cc5d78ba103fe2e925cfcbf9173e2e840fb8ba48de3313c0fc8c6a8cc71bc433144f389e62f8a5fccbf9040607f461b4bf998aa07e461e4be39912080462a44f3841207f463142c1984e0b044bf84f327de06fc02e93eb20d64fca5ecc13d02f113ce62f8c0f03ee13ca160cc0f28260b0462f81f718890b066078c270a2e143c16083a9081a4ffc2b8803701124fc40af8bfa858331cc8ff805d181e504c61382c11822304c28b850f27462f8c20b857085830b046138c732826303c8ff805d037e0c94196839517f2304c5f184170dd22f62609c187047a030a5f1cc13040a2f8c653846b19c5304e29085170a1e14746258c4297f30cb4613832505820e540c18bf901121ba41cd4bf980ba317462c861297b306140c3881d004200dc04493f102be2f645fc4c1180ba06fc0c28183030e454c60180890041303e1608c84980b05b40454c038306300a5e6c89b10aa06b445b44f3a8263112229c419011d0b0628b851d058205c45e684f3037e0b0c9f584ed17d2114c83793da88a706fc0c28183030e0224229802103e60c04613881d1807226c0d4885497d3176c5e8c30503e513ce16081710a2e14742798bd127c647ca5edc69b09d913ce5e690ad179a0b040b883370a2e0cb45e88bdb0112114c62c84f30d421aa418686dd04b618c412844f398b2114c28b851d09d60cdc1968333048e18d42794bdb8b5a0cdc1968c73236e0944186825a97a32f349df93e8979b0b040b8808700b2017402f8bcd17b62f444bf4bdb9856504c60a4bd1858205c4043805900ba017c5e6800502e6143c28e8be927e62f4498a839909952f3628b851d09d60cb419993e109e71a8416e84f318d2328c5e68cf10572135c5644bcd88d62f7a279cbcd09e63012160cc73282631141608c4100b2017402f805b179a300c60281fb181e4f84279c46b18210b066208c13218a13cc5ed82c1197d2f6e28b851d181e07ec5ed8c0289e7061428b851d0286303c0fd8c03058646b427950c5830a051460781fb180647fc60890c5180a47640f6823d281147668ff8c11180a50548ec9408a82b3014608818703d6030ca04c46b1799304e0c286a1281205143548c12a82700e49ae54098a2e1474a09940909d1504e28b851d081f103c2745407a2a62542620cc41184e31cc28b850f280e0974a08c3910ae5503e28b850f0ae150262d69258a80f00dc9f8815117f54fc60c1839b12a14f6e9f993daa7d3501c62f4c419882022a62ec185030e4fc262cc185030e16442c98020988331cc3e4940900be01749ae8337065a2f449f0940297a34fa462e8bd108ce310462c4bd197c607ec5e853e98a2e1484287851d1e4a4fa46214cbf999607ec62f4c2b982e07ec6154c5d98ba07ec65f540d8bba18d2a05c5870c255026049808b082e017462f935d280f31140fd8cca9883329c0fd8c40a80b0184856540384a2095aa00c035011d4ffe0c28187037e01ac01040cd847a03329fec29309954fde03280c4819b061c03180cca747060c9fb818327454fee29c83530d852fa69e2805f27e52f665f48bd8a7f3069441b50fb80d643ea656c73d0ed92fa6234846719592f6e16184ec97b3148428b850f0a3a2f6c5f4846517b14fde4b081ad130d4f8600980150baa4f829f2c5f90bc20cb419985ad27ca44fc34082d6a7eb1a1427453a3a74627229f9cc9519960fb465153f18b0616140104c4b989611ac5e753c58b6e00ec20993c4a77f00e49df53ef8bb647b29f6c03702f14fae0c28187074e00ec01053e988ce2f3a9f3c963132602b44c553e5837e4f829f1c6a109d94f862d683330a3a17e42cc86a70d42195a3f1c5d90fc531a66348c5908d62f429efd11520954f7690a8bfaa7b725fc61353d985fe0a929ebc5ad0c254f562ea8630a7a72eac64a83ef19454f461fd8c94933702b44cd47d58bba1f529e7c04523054f3602783daa79717e489f53c9874e0ea420e47e5858205343f284e8a78f16dc9e2c44d079d114e0c2818708a54f0e20b85f2960f0acc5835135a26a0eda9e0c2c1231d0396025815301c94efe0c2818703aa06f42c18020a74306d49d053bd852a074a9ddc5b70b6a131a9dcc6bb0bfe))) (q (q (ReplayFast.packedGroup 6 0x8c4565867103b552de312820f06a20ca41b582a31596071415b8737288152d608d9060a93351341ac9471293152be0508531278e2bbaa4cca9d155e2bdc1078d3106a2182c31294af0fe61fec3a1873d0fba08cca4c9442a9670a8c2dc9422a96302ac3078224a95f196436285310cda2bbaa56c037024152ae2dc90aaa9035204361549d8c161cdc3ec949c856f0da43a182b6a9530d8c1c054a780c2050aa52c36f0dca4db2a51d0510701528682887c4a93f150422c549d8fbe52660698648a90313d4367544b8fe6415ca2c4de5a8962cfa6ebc2051e8134de38e94809a0334046f282031bad34c61b48af69a4734c469182051a6d51a628d850d09914b4638c873d04491c2624583690c4a4b42071c70901c51c46388816aa5e314cca4c4f078f9600d4a344d259a4a3c1c9788d409a4b349410082071de9526e2998345293303dc0c8549783f63a82a4ac05900ba091aa49c1392665513ea278ad6a923351c7a581f91e21349669281fb1a5d523e2c585910c6118ce2f08632831f02a40c7548d86a630daa45c35320e95226254867f0cce0992109c2130005521e2ed86b2a90b188c779548384c20b4aa3bc0a128ed52063ff86c4a8ff022c3e5803703310abe3f9905718d108b6157822ca483463c920547d8dca0e52a3dd47b040607f4746547b9a2607dc688515d9dbe3b8431d8edc86cb0a2c19e422d86ca0acc116915ca38b01648e25479840a3a32a3bc6f9188151d67e58e8902b635a2a39c2610d0e0b52a38c36f072951be02e922ea8db01740f9546b9f363e5c31d8f98a8d3003c05a45ed87d217b2a33c0931a295196095907ea78f150c9e341eda70a430c0f6806709dd518e0398075164951861a2904ca81303c4a044a1b80e601dc50d545f85e6345aa2ec3470d81516e0498d208dc31a4c37054598aa24762a2bc66d022a0a9aa2ac5dd0d29514e3179102a89f0c2ca2754518a1213aa961c5532585513ea26944f04c2431c1ac810d054216f40ea803f153a0684991854515d1513ea26834727d60e043b4905b153a4d4c9048ae8a89b2a749488a34a8974a44530539da73a2032a24c5090a321182a0fc1c3283d511e8508c40a633141c98c42b7856e08c2a22c059011d510e3ef8a9ca883182c1078222a86b50d483a543f953a4aec51a531d82fe4c740bc543d89461f1aa1dc53120b61b0aa1cc53906a650e40c852a7a6a64a9c9de53a7822e4e9aa1cd0a10f8950de0828117004150560549414a86b421c1c053bd8a6a183c9de543380360312a18c361155d469e2be91a683b7076c877542f80ce07c2a16cef31dd618ec778433786620c8c19b922ca8570cc419182a2a85316142c183310646085415282a300860404010542784ba3acaa12c5310d8509961328656a837506c30946638cc633c2a11c2a3054a010c0ea4b538c162d4aa10c5350a7229b28e4c6852391507e1318020a83b243c17388daa83716d42d686b0a833059455e52eb8a820ef497584c6a82f07746f154158f164ed2a04c6590551500e08a92b2a7ff041401053f3808210829f1c38527c6067a916d091245a0cf29f5c35f15954fa601f923ca7cb018c0f953e3807a02da9f0c19f070a00f48b053dda10e0e0a9edc0dd1b054f460648dc9017e2aba960c04107a505960b28ad6a3af18247784a758842475c20c476b80ba07b20b2d3d10c0a0d1c16f830b05fe0e0c3b4876b20b61c4c35f86c30cb2149429c85310c2e2bbc1de92c1098e13344f18a4714c2128c078807314ea04bc0b253d98c3a1b827cac49909063e529e8c25d153a182c75b50778a6241da9e3c11b03414f061a392e6a77f18bc2cc53bd81564ed623b9344a48b183c92253a386be42229cec6fb06fd4d9e3e280f10cb21332994c4830c914c8e1a393530fd21ffc18b86fb07014c2639e939c99a70d6466952ff8c12122c82e92e6a5d7146422c52e78c124d9a96fc11509994b0608d92b2a57714e49d252b3877a1332948d0790a7242849d2528985e60e0a92ac59924aa07ac16a52618c163bc292ac6810d161662922c0ab044d48a61ac8384a42b11dc05593aea41f0da496f45ab8b56491230dc0070c35320e3368c82a3b30da49614c5d8a863172897c4a3272544ae0d393b48c57154c31550c786b24baa862c34b2581084e0dd821298d30d9c6344c4186a63102837c03324c141ae02b92889fe716b47f950458a624ca2678c0312429338e0b7932299af016c9484cd38a864aea65fd08522511ece0c187b2996b0d5c0ce4c2b8b7230aa609c5bb1825329e1d493fe9947105490741d980d641ba023c04703b1322629484870ac932162a6847f2611320e130811b27b131fe1a985390e2e416c0c892e70f8931ae29880f706a60642634c5512565318e2ab83730db9317e1a1837a986f14dc61b4c5d8236316633684ca98ab1a1c16b4bc58a9241125e1cbc51786148a15bd0570d9e1b2c28082b70eb9313e1b38ac29897158c88386cc988b141c288866d25fd310629c8192987b15140cf4c378152064a167c683059d30ae01f81d6982b009c2d08702982701149144c1180b6039c0b68148981f177c3184c0b800a4372601c3bd08412fee15881e497bf16ac5ef4bf9829a05e25f6cc0310392f7e0198bde97c700cc2d5912a97bf0edc857912a97ab06b44ed4bcf8b5649524b3cbcf12ae) (ReplayFast.packedGroup 6 0x4b44544860b038e0c3451a834d0ec614e405382250e7e1cf437c878d0ff6065495593bd0d8a03c45778ae90cb24acca6d84cca5a30e6c0b28abd07362a7454492d114691d8e3b18af6a5570d2c955446fa76a45a423752ab8a664aaaa97c257012954b60c08a34aa5716d433747638ec62b5c1b194ef1539546e2a2810b2a3554a656b81a91469549e3b88c68a59342dc3ef4763aa520c3454e952924c254ac3b192c906da4db455e52c986a2549a3b1d52b0c160254136825706da0e541ab8a89038e1d8c96482e314c154aea94836b26da2af4a94929306ae2a240e392c9146954a69308a9d2a520c0c56594f1153954a61a8839b06ae0e541b5836d2a4f2b2ca938aaea87750ec3ed55278c4a182c10782b70e6e1f649ad80df0c91549609d952380b205f2968c1c725a1548605480e3186d547e8a693d09ab707ec6ad46d186ce1b42a7bd279156a461c023929f1435498693094f6a6fb4df41ca47639fa62ad478d421b8692086c13c826f0ec5498654e8a89038e059474e8ab524c11d3e3a7820d0e7a088aa8ec68d02890a0e1a08282aa3702c40cd551986820d0c59c55178ece415ca275515868e1b0a377c20f06921bbaa89c34d0d8909d685b86ef04ea088aa71c60b06a2416ca7184fb0d85538e1078351216e1bbc137944096a718245a953b78032004c9db5075a9c641d23a4c5b90c211d1675b8eb90c763ad2061c0190026030a280c6850f690af617282bc846708cc3a487450a021bbaa88c6930f6953761a994dcaa1f00f408f550d84d20b52140c25f05014e761b1939c991b1acc64686b4aa1713242658669079d54262c685930c61541e00b800901694afe330853101f24afaa82c2e504fd1b462a886d0a9e741d43e280f129e5540e1a692e6aa0353848509044a18b0bbc8e190c488df109423b846e96bf188c3138b5e897f12fc09154ff806a02d2a7ec12f0ea553ee13382d6a9f3120c23654f782ca2af2a7ac53727691b861b986e0a3a317642cc4273807a47448cf422184e60882a79c65920c1474e01e91d2a9d30d4ca7454f186ce53be305933e8ea70d9c33a875318d11d8e3b187ff0d7d5056a0a87faa9db16cc0eb52d18c164b42a75c68d027a46ac87d84eea9d31c5c82d907504f61f129c0c0fd2701539e3348665277d53960789060a9c709f43e254e1869614cc07e8190a60314e407e9300a9bf00dc08f54dda91a428497354db8d5e1ad41e386830be54b4605392d1257552ce38b8190a92f525c5b182ed16f1525e17182e716cd520e0048011011551f633485989a6f14e41a98d3718813b0ea4b8ec2a8e70eb41d384c6a8cf035c68a544f86c64bbaa26c34304454efe31693bea87f0d0c113543ba16e089aa0cc005024137de6fb8db1019e35629ffc2a500860a8a6f2c24d0492018c8a64c35801e001405b4c33803600340594c1b806a47e250dc54108c21464267423b86b24cf20edd4bf00720a820b2cde50476076c17e81652831076e619823b03b6379450d837104c20974a3981e9289a306c0ed835928fe44f4a598d1527fe3ada619c23b289d286e57b8de503b60dc411d8ad7068e1bac61a8c3304c2286ca548a9d06b21da4305913d216e3bc4a63874294372a7456b943f06a250ea11dd46706aa379417d81db06e20e548278261289a060c89e94b3153a08eca4182d50d1a1a7434b82a50546335c8b5927700d210745448a1b0c16358211dc1830476182c61753ff8c164ffaa33c3551bca0bec130944d267b04343a3936a9bcb4cf46f2816528fa5066136825d2832519aa3ec30b1bc9317e8438c5ea877421ca54533d8612379699e947d167e2de41a893eb0c1637941c08cd30ed250ec5c2547da67a51f454e8351289a334c56b89f915de4fac174860b0a624c32a3ed44f267b076c99e837506aa51f299ed44d19a62b2c54e8af715de0d9c1a8860b0a624cf2a6cc05f011d52cea6394b2a9af1fcc3e254d586ce4cfaa69c215015e47ba1bdc35f06f5087610e86bea5c3196497054d18b6616bc15354cf8bd6123c32654cd825e2bcaa65c4a329930ef486654c78b6a184a0e7c117039e0a9aa62c06704954e769ce86cea9870d4430587df298345fc35f53b7818a4edaa5fc2a129320752a5ec5b90c251b4633a86d08ccf0984335866724a944f635d913ca67f188c241933ea977128ca5cc541077a131aa5bd3d100ce091aa31c54120c14f4612682471a2717840f947e18a821f82688cd1d1a2607ec68841db83b64f42a0cd4191436518c50254b5800e022aa58c7cb006a003c05953ff941a01cc58141db8612076a9d3c54506b24e9a9d2c717274924e6255852282cf0ad40b3461b86860e02118ccd306b2060c2a292090f66186c49c41dba84e076c372823092734ffc9144935926a24e4010549d8aa219d463484a1025e4c9a698c66d0a8652d23a3d49924f60a820edc231289a0d643758a9d155e1d1c1b58c8315ee0d441078aef0c16189429881db0fe61b0a3a3cacb1a622bdc1a8820f0c16189415b949d0fe608cc361874709ea20248ec54afa6a645fca58423184624f4612c93d0954f0dcc5535499854216f41525443a2fe1b12118d44d06b251c4118474385460cf40e2820d044508c6a268359153a52641a88aaf041e2bdc3058625296e076c39b87f3288652bc36141db9a62415c3a182b70d96)) (q (ReplayFast.packedGroup 6 0x3f5c7e98f1b06c60e7c32e86090c0e06dc98d906f0ece1dd482b86ed0c421b2a501cb1305c23ed47e98f1b0c12182c5ef41e18e361a742eb86990d4217c42d985ad0b620be4567859b05da3dec7da8fd71fa63c6c1cf865d0c12181c0db906f0eea1bb45058f5503c2280c2698a5e94174f948d693851bde3eec11f846b1fa9280e0fc85d31a9e47cc7dd49e18c421bb238dc5f10d0e1a3417c8acf0ce22b8c4bf871b15bd192e32595b31681192e136859b0ce2192c38c8a4b14060bcc509868d0d0e098450c8a1d05460d8c2a88a0b06b21b3430589e1100a416c9fd4a038ce2280c589868d0d0e09845918b2705461c6c1ac81a51481292e17382e914051c667da8fd31e36182430580332269192e15380f12ad24e7c325835f0e3225fc1a394348e3329041738fca8c97192c38c90350c16292c2959047035a2d2638b8a658f72412a52fca5f0d1a1a1c5c94a5f96fa1a145bf4719a06a182c5a5464b8ce2192c346868516fe40d43048b7b2b3211c484f464b8c962df453286870a722e4c4bf83632b2a2d22325cb4d0d0e155c52f86df0c3a192c4bf948a8c970d1c38c871d0fba1ffc32592e708e256645bd4b4d8ce225fc38d8b4d2b67182c81a471b86c6154438d94a8ab6314f495755af8a7a4d52ad6d007237a46b474482b11ec956ae29d84c6aa730d5ca9c55a98a32142c26355a78aaa4ba2ad2c5110add568eab99400ab4356846968d4d03ee34e2ad0d5a1040607f477f55a19e3207e47a9559d84063c227b6cfd31e7207dc7b653ed8d1a46b217cc2f90b6617c4350869d27da024ca0ccfcb28323cba9f6c2f90d3a16cc3508fcb1e5e07dc7b293ed2833080c6b453ed8be21a8486b93ed23f142be008941885f31a7434c86a10be216cc2d685b12b3a166c2178fef207242bc7f786611f963cbc21783770066072c39187250eb6439483782f9029e567c0498d68ab3f0fbc0ad9007237a3a22857cf2f20723f2c019925f215e0eeaaceca830c1240d2acdc3552ad20e52acbc53b2b2d566629e91370add565e26385110ae532fe1a0860b197d4eee29d90609f2b001c00280891f2917ee9dd86110d7617eaa7ec25f29f956561a3860b2616186aac9c47f0c46412c32487dd0f795646170837cab1f17641ef5339a08a198499c558d83a2074c002857d03e5063e29b818ea727150c9c94c15840e3052a10c52b28414b0e1b492c299070d64641512b869644aa989c34726251bc629586f083270d140c9558b90aa069c41d55898d1a13a2884c54d2212158aac3cd5107ee357aac2c3510d81560e09e9190ab031534545557f863e0b5aa2bc30b28ad064e8e181929e2f040478b557d8a9a152457a557b8b760f4aabcc54d131155de033916aaaeb1ee42b25573801e001405955718bce166268cc4551a3155be86b84e8aadb081c0fc8f5c84330864301556b8ed20df2aafd55d1aa2557c6af43e58afa0f92ab4c329063e0a8aab3c54d06c64472ab2c017001202da8a3c0eb0241390e1aa91469b67390c0c58db2a78f0d649e34109894e0422ab1c3fb1fbd5576aae8fe507de3ff2ab0d55d1aa2557e1f68d54aabb0fd41fd8fd8aab73dcc69f82031e0952a61a394a89e2f12ac78b5531aa6225caaacd35312e9555e2d785b3054555562d883d0aaa70d8ca515551a4de0a8aaa7c55d073625440d38960aa6306ac5104c4b8a9a312a7a0c97303622792070cf412a62038406f8cfaaa9b3c1479f81f91a7d519e09094bea86f1a94154541f86b2507c15282a3037a50da960c54508b149260548a229ea32a6c3078ae68213098c0844f1784c64922761cec31d21372e7fa901107ea35626c4cad1035a28ba5eacbd513de069c5154bd583662f5268cc5b7258133fe6e58ebf01a6361267cccff19f236240678d1899f3034c06b8cf89b9f017c6b9c039011d33fe6e78d7301ba33fa77ecdc928ce3ac277bc0ab014e28ba6a5c039288934ae2a485629a4734ac77b8d4b03f6081c6914ef79a5608240ff8d229a97349c1008ef69a5734ac6a581f70406348a6a5cf5103f2352a695cf171dfa07f469553dba7b655340fd82071a69553669482011df54f6e7938d5f03f23d7a7a0ceb127b634526a0cd411e763d041048d2e9a8355346a081ff1a75553610081fd1ee9552e9d0897d035a2582aa4c1f71d1d551e8288382a9470d1ca51945caa8b367410f8f04aa8729fc0da8972aa834e0c568553d8aba455c4a881b312f954de0088005024d51f6332947c8e734d6c39c91d8a4c3071c70f4f95a19e05fa56ec1c71e211d8e30680ad04491cfe56e876302ca455c39f92091f2a1d8c12e458f8b6a163c3084add8ec649848ab8a89157a2a740e3876304ba1cfc7888add03a2546c5a94e69827207a416c47638e7e1d8c1ab836f20e21d8c39f835706de54f4a9b953f061a093c0a394cd15122af454e81c71cd154fe8c3929f033154f61819536aa772af454e81c715111ab62d685b50d595336a668acaa25f150c89755398a86067aa9bc7630e7e51c61ab9470aa6b01840a241f580ce07d2a99c04703ae16e422c54cda99a27e2a4bd497162e2c3c1708b1aaa63038469e4d0b8cc203f468554b580b252d406254db9b0634540678dc8a5a3001c00280c485bb070c00e8013028a0b7275ed47b1d811cfe39f825d2a523af239fd2d10ec60dbc9b68abd153a) (ReplayFast.packedGroup 6 0x16c602407f80fe00b4652407f98e22f7c66a404fa7aa32ba025c40d1b9d00b61cc86bb0d6e01fc9ea807f005a31dc35b8def076500b603f83b50c66012c22c8055005a0f543208c6704022ecc027877a876b012c22c80550c8231e21d9c46717c901fe2328cd4809f00e402c8452805b012c01684590d76013c3a48c9a809f012c0168c91009e190464c404f8b66012c0168c910d761ae40de863d193a17546a78598805b012c22c807d0d761ae40de859b005a16cc1cc843107662c7a016c59b009e03c402584590a1a146c01685bd099e0ed43208cc7096601fa1daccc119ce10c42598b28805b166c2d1804f0062012c22c83a100fa1aec35c86b7037a00b4660843111a6233c59683b70c0e16643ba863d0b8218dc67286ed227e17746328ce90ce6453a016c59b0c82166c2d1804b00fa49ec5e083b50059166e025845900aa33421dad0bd0f9e2902027c50d0a362ff493a84c7009d0ece4698b40809f013c1ccc04b197901fe3048b28805b00b464f40558d761d22027cbfd0096116435d859b0862013c2d9861119a1013e219843100fa0e642e38b2107660ed402a8703178e2e640278a410fa6449c03f4703819a322c6708bb30e0630ba02ac07d012225fc02a80cd185d01565df8bc700aa2ee22e3c04b07aa106202ac05517f611942e38bbd21262f2a3bdc46717cd171e2338bb6873349d402583d500fa331414985b9073233b22cdc04b08b2234c03e8b1f07aa1aec35c81bd083216cc5a04399883235ca0f2d0d70d61012e03e83991faa3f5c3fb8c97190e336c014820903fe07945d64029990e336c5cb859d0b8e48643e787cd0fa642f431b877b05b633c40148bfd175a012c0f2cc6100ba179491786bb0d6e18c466a846b17c208f463a404b80ae45240f2859b181a0ab42698c108053171c01491a300964f341db87a58942153c212852f0f493f5e1cc8cdb19b21a5c66f4fd58732336c34f8cde9ae72c843308b08991f06c42b04399873201f45a6c97f18511fde5a68ccc8ecb0b540fe912c8cc718dc3e68a408733323c5a683d500fa1adc6668c9719aa107401c87650732336432790a3198a075c5fe826d0cc51d962cf807d0d761adc64387f70eca31823fbc0570fed18ce35d86b7047e18ca662c04324c91c0e104802902c61c0a647cb4d199a31c631d8c8f19a12d365a68c598b661aec35c81bd0bde166400681d4980f18244154b4d98e2125a5a0c5ef0b3101f6603807d1682175c2ed804704da0fa49358b4d18b2499c66d8bad18f730a46438c6102c61fb203ecb4d00fa2df2638c51f0a1a323c9f4846088b3147c286845b019a116262cc50d0a363162603cc07169a01f45bf8ca8980f01f45a68bad17bb0fd46524bd78736553c4c34bd3aa7a455c4c34b4da47235cc02c807d07d22f4c6039277169a16cc8db8bd707d62f742358cc497af2f5c2358c9c969b2d347ea4c0797a601f494685b30b7e2d346544bd387d2024c03e8bd3180e32a463d8c70980f35cc02d807d180e017462d832f066a3f5c16f81ff05620b4c53e4bd39ae6053c136805b00ba2f4c7eb8c61181a0ac40ff87269faf01f41f4850d0a362d2c643926b07324ff25e9cbd3199a31ee6b9805d00b20fa419c8327065e16cc8db825109364dd412d4bd39ae601647eb8c770baa31ec2358bd29faf35cc00a86bb0d7206f42cc85b318ed3f5664c83eb198135ce1f48d72964f329466683f1164d01f67dd8fd51fae2d042ef8cd50c7601f46684fd797be327431d8c8f19353f567dd83fb07d2373c5d64fbb999a3ed60de85b31d41012e025815b17253e7635d86b9075255c2678c3ed19e13a8635d86b9075247426f7c2410195353e35b948e993f10dc1db4c8f8d7652f25efc6bb17ab1adc6074b9387f649b25bfcccd07ea2eb25becbad194a0fbc64b4b7baa9654a44c34b6197aa27e456b81a514692d365a683f107ee323a5a6cc9f07da32425a5cca507da325a5a0c6bb0d7206f41d385bf0b312c9e66893c519792c8e935849324dd2c4e2dd93ba94bf04849b681269497121c30486f09483167c1f6917c943b0d5c0cc4a199a22081c1008e8c8b9b0d4430586f083c307842e64a1381ee069ca4590b91789282eaa18a888123016c01b80908e371c6c80344e589ca4b1a393c727229d280e1f481cd0b991c966b481611c951c6e6b483ef1fdd1b2e02c808c8c43053c04945d38d1a050a2e6c5d70be5166e2e9914485f307342eb93c2839b0eec31081cd0d3a401a0e6c69d0d423f2c34e869920721a742d982f9039a0eec2eb85f10b623fbc2cd871f0c6e3e8479780330126096c0a7822b0eb241ac156946d1ec9166e34e86990d4216cc2d881cd1fde166c79780331ef6497c7ce459b85f209721ddc5b10d3a3fbc34e8d690d3a1a842f881e11f9607342d9869900520fbc797959f20721d6415695ac839b16cc350869d28321a7434c85ad0b623fbc1cf86cb0b66166c2eb8f2f207240d40db81f7006609e430486070c163e847b281cd23fe51b438f8725206e1a3487291f30776401c32d85cd0dd91c661eb8d548d971a8434e8fca8c973a4475081f91a2d18862f891b883c30be42d885ad0b6617c42cd86a10d321a742f4864b159e1c6c0f08b090e320b9c5b041e18e361a7434c86a10be216cc2d685b105f22b3c1a3859b0ce2280c17681e11f6a)))) (q (q (q (ReplayFast.packedGroup 6 0xedc38185910b061844006801b016a17d424b841711da2074407882b11a620a2417cd4301b6367a415c0d101aa33f2414cd0301b635da407c0150036362c68f80cf018a374a381c1830a7e1c0a237cd6d01b6035423743b7917a006c1ce85f50b22162c3188829101e160c30883b7105e00544bf80c5082e188c419856b11da20ac6679082906741046b88e0901aa301a417c00d003614fc2b6882f0c4641043048929082e35c460380b501b63702417c53f0bd224f443d835325fe20ca415c62319a9203e40788298b22162c318858311a620ac30883a9105223b4810900b08ce3812415c5910b06184c43348298c4622f2408c55509d117d61ce889f123e16442c183a9001a0e9c00d8419092618442fa8829122e1824667882b0d6e1c0c417853f016a2044432482b999e16442c58631124e188c8208ceb105d20a624985910b0618442fa882910560d1c31192d7114920ae49e92a711e920a624986b7076e2fb4381882f0a7e24ca2fac8291056301c1a383b725ce333c3f99057289e20cc381853f0be9253623a894b8c124d0249ac66f0d6924ce00a801b018a003400d80b512660eda48fc81d123e16442c1861100361ba400a80c5001a0edc05b893391da36fc0688e06923f1ba42bb880f8926203a476c6091149232e5f38cab08d633aa408c0a91b7d203e1ce889e8ef70c3404545a38b463e1238cc55509d51bb615988ca8cef02fc6f545f590aa06a440e44b18a7e15ca1cec00d002a0fa404783e90b16160c1d483a7073a17ccaae439d87520e9c1ce9561126a357a1cec3a90e32290437683a91aaa35942d389331022252c4a084b111da152c1ec86c70dda252c293880f0ef611c41d383a92ac2357c5d4839d0e36280c88c86e51ace1edc3dc891f0c9e19dc3b0905b068e17d436148ed929a16442c588ec9023162c1d48d651aaa29042c883ad148a359c27485590c62358c32785cf0b4e0e7431188110c3e19da522c3a7075255845018d5e9267160c1d383a92ac2357c2c883ad13fa131c28386111ac224cc50184e894830e9c6a849358d461c6a499c60912651dd62ac87749043182c41046ed874e0ea45be86ed0ef620bc38d49319d923b3c1f78d1a91db18c43118d628ef70ea41d3877b1aa235541f58d588ef70ea41d3877b07e60fe47ec477b87520e9c7ef83ef1fe91bb61d483a727a50ede21985910b061dec1db853d0a7e1844435860908ea3b621dbc77b08660edc37687031daa16442c5863111da16442c5863107523b4423488d31b9923b62328ee091a70054a1948678a7a4ec23bdc77b076e10cc37688670a7e1c0c49685910b16234c41786312909234e3bd83b708661bb4433853f0e0624b42c8858b11d91dee21983b70dda16442c584930ef621ac29f870311a624f4476c6310c4630c23bdc433076e1bb424985910b061844304877a91a716442c587030c620ea400a801b105e3b4c779846b018a37523bdcef1185e20ba376c5910b0600341d3801b03063084433940f092602d44358611177610dc66743b78dda1dec61383b68ef70ea461183ed0ef630b21dbcee7105e0ea43bd83b6905f0eac1d6856b0ada148a416c3a711a510ce1d38ec908661dec41683ed1db920b61d48ece8ef70fa43a4c58b0b0617ca2fec77b2915116e29c930527f510ce2fe874908662514a8088ce886710cc22d8ed50ada3b9a22dc00d0312006c44f845b016a10cc41688a5015202b4410482d87560eb45e18db10ad636e23a4c749105a17f4417482d874e0eb4866876513f91dd61d483ad27e917f62198539209224c42fe86ed074e1ee438b905b0eea522c62087c527f603c405086590c0a286c416929111d924c637689310f721c5c82d8c41086e4fea498c4330a7241222fec4330a7217f42b28547126917f637683a70f721dd42fe8930926b0ea41d685650a92153449993f5127920be00f8015001a006c417893493fb1504a3948d3992e3254841445b8926116a3fbc355072d17e61b1837e88b714f422d44358c123f9a219c47108fe10cc22d853d119e54042fc8944886706242c88583001a006c30880b50fee10cc21a482fa9ba20ba467c82f02ca241221ac3a7119e10d476648cf874e361a3fbc483105517f638b905b26ce522a219c433086217f23bdd0a127f51dd638b905b291612cc3e24749874e0eb429d874909921d9632c80f128711d261d383ad2b551c0e35b855721051bb61d38ec888b70eac1d393b108b61814339c0a10bfb511c9fd45f987560e9c1d68541098e527c22d86590c0a028469b45c7806a4fca2d1cf9f09ae39c22cdc5f90bfa0932260c57d244d12ee07c80f5148912565868a3b01ee27f203dc0cf00f511666f38d3f01aa3aca229c3510c1614ac36143b79dba3b541f88ece876b3e3c1028f70876711342da83cb098212ec2fd856b092901fe01983b880fb011c336926a80ab0d4c84493fa809f10248fa404b85fe43c2016d27700fa00b47da804b08e2116435d86b700aa32ac31e804e80fb012c016807d19520ecc3208caa80fb01f4666807f07661aec5ea8cea8767012c238845900a901fe31f804a80fb3334320804b805a32f403f807d076632a40258bb087673ed49478ba680fb01fc01683b3195201f43548cb680fb00b462c807d21fe320419783350bae176c659876518b50ece03f8fba8733) (ReplayFast.packedGroup 6 0x220613c8b0890f70cbc19a867105aa44b2439c43116292176240904890770d4c0568a808777175c1dd85f2903b071c11244bb8976396468b81531c2512ee7058d0502a2343224ac4bb09291dd625d8e0f1c3609e47094749801246322c1cd8915d10eb617e9250801b00341d685828bf3135c76743b786824c6a006c3b7001a22da2cac62321390036006889a8b174d2c4054583903a21ca2adc4910acd10ce1a082ef06fd0ea62ab86d8873b0d142fc434f8c4640da17dc353032900561b5801483ab0bec87740c78a9a476200fc54d112900360068595076e22dcac58433003d00a618892ee803f00341db88b7003e1dd443d401f876e22dc006885d073a11c42c5401b869e4bc200ac2fb24b5003600d836d111e0e741db8595110e22dc3ba802911c215141ab84710b06007c00a800d070a0494184839503aa022c41d874923121a8c34e88d70ab5006e1db85950036005406388b711ea0ea441d888091573ddcace8d42911f0edc24c839c8de71bcc74e48878a86060c0149083110e0edc45b8547073a11c448748878b2a0edc41d88b691033b84235cecf08d637422adc3a9003e00540a184ef0ab521569d287b8905b460449481f71bad20866c68e99043e3bb22cac59507591d2646095810b9916561db88b710aa1d241db88b710aa32d42c185950cde221c00681d51102223c45581c70cc224843058f368e93003400d88dc8ddb0c1c9cf4591a6fa02521d5c54d241d0e9e96a8452873b16442c183ab073a0e9c4868613258118661ab9232873b16442c18615073a23b4809439d876e11fc45b4029876e22dc014850d0b22160c30993b10c3100a61ce86b7076e22dc2c88583075211c430988d30dda00a449e46ed91d224b44bf858b8a9a1732014c5910b06184c286891f0dda4f24014801504ae14341938385065e0e4c0b9947e8053234c2c186ed073a0ce428a832f0a1a23d42c583a9002a00342ca8251246e07cc8398cb5060219bc3588671102e20b466c8ca5199a321c10280288ddb23d437685910b060ea430988cb0dda1d2420b882118522f8406a8bac902f00b462346ed8a2a14344a090f3102e00b41c8869d188e0cd419782d519b631843768c8692830c9c19789410d520e4a4a0c5150a1a205a49ec8ed195623d4675846b17cd18662c885830c3211fc4768cc2926714c425080f9267124a679d81fb1ee9249e1b3910a924316442c18612923f00341d583a7003602cc230491786224b9a47ac5910b16245c318489b91ea226a486c5910b060e9c619861308b921564868854923b0d5c1c94917876e1dd445b491182c238323bac775103b20ec40e84910a96243e2e68886907720ec0d8881c8eeb0eb447a8775113624161b789048eeb1b1c2ae8bcd0dca0c343ba890d83562072482c6e526e51c4697880f70e2123fe3c587bc91eb06d440e48f1a22a0dfa470c1830a8a420a46ed209016e4daa46dc475084a4a9246bc583001a09840ea82a2899f19b496f41158a82045426748d5838e3c0a467c6611c35231e05088bd88ea4d12432c35510c910f697386090ff61e2c21e487784c20dcc62a4871868e4c42435c34d210a41120c8d0870321219613082fb054921661b582d2906711cc890436986d2442240bccdf19ba420a379cd2103f23ab21d6c6f3076e205c490852b10660e9c1d6843310ca4e4c48e90450ffa1ec48258920902f20cc13683b70b0600342ca83a7075a075c40b88db086621dc9c989450cde198474d81c711e1205e419881706de1b949b98583001a09b40eb84331d3a21640e3885c902f14ac419834d117a231c2a68433102e15943dc905b208a1b04438865913fa4b9c43548178922205a463c43310f522f62c1800d106609b40eb830d0b2a0e9c1d693930cde219e7718ec104f23a4a419c8670a9611fc76a8433076e22f44198498917b173442e4833a4121734470477590aa51c445e46f390660d1c1db86f3120a14ac3ba88ff0a92158c3dc905b0d86182c47046f38de610cc42a48a58f72218682d90448de72184439852b0eea0e9c1d69393113e235c46a85490de6411244fc2ed070521ce1db88b690c320cc1db83a7075a1da482d886110e624149c99045128921ce430876f0f621da482d88330eea0eb4295945d0cb21f1c2b185491282411447f48618ede1ec43ba8433076e21dc439852b1a5520ce3ba8433076e218443b88730a56152444f8861086621641a3883305ce0dea430c30b0eea007c00a810d114a218432c90c704c22fe2452c26d10cf0edc46748618eea0d1c295945d0ffa1ffc3d886fb10660dec1738d2b11ad20ce185883308662154130800d06b20434a5f48338eea10cc1db8583001a243c430890d0a5615242b187b920b6517432c81d5273d1dd643383a92b061dd44528833117922961a38433076e0e9c1d68877272650744a2837b0ed2416c82288ce906720cc45282e105ce231a452c54d0a560d1c1bd889f8ede1ec423f8564906715342958775068e0ddc21983b7061620cca2e8659113e0dec3b39057266219c437586ae913f0b9c440489589121592419c3a92b061dd43f987ff0df620cc43382e711ba415c1d483ad0a9a4cc433884e90a0e41cc42a48678752560c44a483386f60dfc1b18910901f441c2af47038a2e15ca376c1f70dd917d626b8e74876f0edc8ee83b72b5e)) (q (ReplayFast.packedGroup 6 0xdac5cc8858973b2e7442140b58b2616140058019085e182405480b50c2236946be827b1a6d21660df81c310b12f7e4368a81128d174e2aa8013003a4ba42e9890c97bb16340098bea85bb22b45ea834105de0dfc3b39057029e06fc45c94fd0aa251644489331111219c41b882dc857b19d415e4bd586c622e25e6c3750c692f2e822905108652f1e29d856e97872144a80888a97832104a808834977f03dc07c885e977b124c2b74bbb9cce3c7a5dcc2e305da24225dbc13d23552e7646f888b10a220dc5ce81a310312e7641b80f5003a002c46f811f173a384a5d8c40909d114062ac8500973b237c44582e5106d237e005801d038606f415182a10cda0482468c4930aed094e46f883f01ea216a069c87d04a6034c0df800b038606f400c88d1016602dc0c18545172609741b5835724160b4c848839928f6307a5c9cb971d5d23460df81bd1afe36040fb8d8484a70c0ca1340d38b2616140de80d3110602ac5ce8b7f11a20d5c129861317252e9e44188890c5622e25cec371276e220c05580d304ba2dfc1ab88d09733547416a4b939d6e087c74748d181422dfc61e88d08c970c7c16940d381a63acc441864b17260c0412e4b938156002c009808b04ba0dac1c58b9300e62e745cd9090972702845be90b31091034e0058013037a06fca3d808f014200645c9800b002606f40df947b011e00640fb82051d4e105c75180d3018a371a5cbc1bf037a552474f4b939d1a07fc74a84171e4a03146ba464b814206fc0058013037a0064761864b011e105c0628cfe96ff22fc053885696fb20d4053883e857b097c15e469388ea4b922d2c6930ab2169446b910294a702ac0548a529347182c30489a296bb11cc4c049cd82ca27325a6c00f000a02d25a5c26126652d0613082fd05492cb6958866e96531b8c3bb4b278a92247a474c017002223a2590c34726160e0258fc30b02f12c462ab86e706de1b720c8c34503220e72586c71720b653ca584c0f10e2e522a583c4cb279e131a540c363034a0d0429c90c4948b1c5c82d948b20fa1b023bbc53f26851c7e92f864f0e3e1ddc33d4a418aae032a4fec2b505623d224f0ce73056639aa4a2c089010e008204cc59f009a08049408b92801b026401e800c9283161c17f82610b1215f43e0493da4ee504c22e492d854e49dc50d49298d0e318a0c6c0f505de4f740c6407b80ca0f82024d12521ee19ba012c049004a01ea490c45d008e3c9248fc5270ac5243e250854909b524362aa91da91eb46d43cb400d801a418a476c00d1f2923a6006941e91bb0034a3e4667801a199a46bc00d277d22de00694e6846300341184895801a48b219bc00d066d0b3e00682ce90f700349e547c1801a495232dc00d219d18ce00690d08c0f003489f4599801a1662010c00d0041171686e8587085911a62ac86850db111962328dfd08ce4002232c46508d237ca1d9c4a105eb14c499c41b780760f3203fc5c50b8633ca02bc05705ea06dc45b802d064e0cd46238c870b4208141d98ca522fa1f3c390802f17fa47dc15188d71611015e17a8057036e22dc64b9195005a311c64382050b421ae465285ab22fa09b446b87cf217a1c8403f906f17c612bc33785b50c1a33421d9d19500ad0bd602b81b705ea06dc02b91950bd232945bf8b270c7633543198c7485eb46545a54057836e22dc66f82f500ae181c44a8c61190e196c5d6802d0a3e0cec19385150a1a0cd428d83fb188e336464b85bb23ee0ecc3eb82a117fa33445e18277043e2be232dcbad005a0cd4193865905460bd41fa8c47194a009c46b925f0cb61c7c8de863722923032303c1b7116e00b402b82f519be321c5d68c4718c2181c43d87c085eb00b417a88dd187d0bd6016820503fe30e20f1d2a909d5015e0db88b719be015c40b81e3005a0cd41938091054223746438c6117fa00bc13b871f0e4618dc3ad82f505661f0634b8cda85eb3184643832f066a453c65291bd05aa0bdc17a89b1035e30a20f1c81711ba1aec6438c61181a45243948721005e2ff48fb8c9717c6531c3058cd080af00b462388b7036e1f0446e85e90a1a1adc28d8c8718c2235c2e486b1237a329402b85ab192e00ec6cd816d09962ff498a802f19a21c7c31b81e30c7608ac0658cd48f8322dc0db87c100be17a48ea86b08f8322dc3e081b691bb08140fd8c568f83321c614820511ae31846528c0d02b21f020dbc8b719be333435188e1036d235e46e8c86918b51146ed41b7999a337c0db869d116e1a8c4628335005a0c9c15188170cb70cd419782d5190e318432d8cda918b00b419a83270546147c197850d0bb6306ca3693ef0be60b5c2d8809108c2235c66888818c16182459a41b7836e2eb232dc1f7160d06de6668cdf116e06da303c02d066a0c9c1518c8719b2080c44041b7805a311c35183bb036e16c42f985db190e336466d827918f506de35d860727ae06da303c203190d06de28d86a30a1a131c0168335064e0a8c6438cd9004e06dc35b82790b52497c6b98b11118a2c3438f8b7d0cb62f7c6688cd50c0e2782470c02d190e311c46ec27919b1235e01688d7187e313413d8bf091af2ffc13c827d17e9234e2ed946c91972f745a648c183d618c245bcc751e56337a44dc02d0b4216746264895975a0ff465e488f8d4a132a0c9c5390325221e313862316b9) (ReplayFast.packedGroup 6 0x38940fc8e2c870f164c2c281bf037a184442486091ed63cdc0fc8d6e8383002c009808a8187216405a80c301a6002c00e81250016004c04581c08297052c6a4815f1a0d052e0a5815d1c6507061298013003a070416ec3030285094e129815702ba3832129cd0702a2343a0e0c013003a2e640a18e0b0976056468740d3818602d437488590016004c29d92b126aa151c06988d10116164c2c286112a1207041a78830838322e445086230a6a182423740d390b2002c009808d0b1a16140df81bd0be64f6c43e40c582c6055c73a40c3816a216406183031731030e0058019016a030c1ab80b3003a216408f8013037a050c062838b230a21044098b7d1afe35e413b8d84818b004c42c80b50016006406183570166022c40c80c529b5030e05a86e910b206fc00581c1002600740e181bd00324b2c069811f0166094c28485070a1a143c19e836d0286030c23584ed0aea0e1c350913105ba207a2bad185173911ae05a81c104a6143c0e1850d067a0db4061836f0b2e16142838b2d0016006406980b30dd24b2c42c858d0026206434a86af070e0b7604594da84a7002c00c80d30166007442c811f0b26161430980b50dd2163400981bd255e4d5406290c92a1211ac70c882104a5034e05a86e90aee4b2c42c858d0016004c00e80190a7e42c43bb92af27c6113c0a488d1018a4324a84808d08d624c472f9213108d02d642c82dd016a034c29d93551246542431185930b0a2394309860b1dd9034e42288f90b0a002c00e85970cde04940698918816b02d42ba82dd10b2164c2c286130ba61dd441f45d38a7e4d541a3860b1de2174c77786bf0d4a1ffc76286fb05de52a442745d38c1606f474b834704f21dc22bac0b50a7e0d1c16e9355120d02d616e88590b0a002c00e8597023e02d433788c30aea2f0c47e45758aea03e407a886c8aeb386c33088a6816b02d442c853b26aa208c4098815150220c216ec2dd0aea1dd42e948cd8ff61ffc39e86fb287e0c5c1be4775911614fc9aa82ef06821dc65fa8bd50ee1174e2ba853f0b2616140de88f911ca184c3059355124654243118f35038e23322bac2dd10a2069444b42dd90b220da069c0f9119d02d62ba86e310b216140059171129602d42bc80d3112e0b743f8849317ba174c1e940d38aea21648b880b50dc6252c2c685850016004c1e890dd0ba60b7444b40b5912e21642ba86e322e2252c05a858d0016004c00e8bd505ba1dd429e87f1092643742e9812511f60e1419f80d312160e023bac00b003202da16ec2dd111502d62ba86e32a12004c00c80c5037e07043ba80b5252e096418f8250816b004c00c80c510b2002c8a98913016a022c67c40b590b2454c00e800b023e15d437180130ada23ec24984cd27661a940a29185108220d405a8848922721648a9801d0016047c00985750dc616340df81bd011a437447d84cd0ba61a943518145230a348c41e4775837e004c00c80c50aea1b8ca84824b174d15d60df81c1002600643ba85750aae0314a848913252e0c7c1288ba692271dd429f800b0032216495785750aae02dc2bb80130b1a432400588d1089e023448988970016004c046858d21920d1c483871b05ba211a489c71b12fd15d629f92af03062164005801d0b2e1e5c2ba8125100612b41c28327088e148a3bac85922a61dd4489894b90822114427834d2099244e3ba885922a615dc47d87972a12004c29d801d0016047c28884c913e2051447a8585230a1a9c48983cf089a50b2483c8f9209a241a489d5090b2616144688611285923ee00e88590016047c46188fb12322f7c47e48fb977e3852461c8591782212a3bac85922a61dd236ec5930b1a1b723bac85911f624a42ab87970b0a165c337801d0016047c0de883d11860c3c3ba48fb90b216342c281bf0016004c0de808b11f617cc4688577122624a418791531d79244e2388913129606bc0d4883491f721640058013011606fc0de915314311b7636e8bcd0db121665f1847110b221f40df800b002606f45fd882b0eee301c47d825d11a2023ca484c07861a0d5c2c8482b8b26161430981bd10be20ac42d81c71e712fee37186e917c611c443e858d0b0a06fc0058013037a23ec249808f0be6097469248fb922623ec45c834706c6545c98d491391f2248c4898623069a445a5facbd525de22e25f1c5770dc620645f188b909064d5c441485990b21b8c45c881910fa216437486e317ea51845fd4c058a7a4b8a5ffc6a9143328646888ea703f23a525fdc58d0b0a06fc0058013037a248ca6e89132a12120c3118edb1d563a6424981f9011e17cc6884bf590b21ba440c81a9112d216643e88190aee252c0d48858929716342c281bf037a3a7475681fb03f23bac9e18d2090b30d4c42c830d112d216644b857710fa20642c68585037e004c2cb81bd12964d542b992af0a222fd469186b50d6648ec3378695099205b442c4bf58b1a16142f485f309264bfc450494b8aee16342c285970a0e252c596817f17e34f0c35a4bed8e2e416ca7490751d212fae371937a97cf182c441482b8c16216a414c82b10512f8e8ad88969297002c00e853b0a7e049a47dc907129623ea485c7670ed2415c82d890b208a2f8a485c90b26a2251a5f2c47b26ad2f8ea27890697c314ec9aa4bdb8a76128c5ed9060973306fc009801d0386))) (q (q (ReplayFast.packedGroup 6 0xdfe12e85850b260dfc309800b00320d5c059838f071620640df81bd17ce3db45bf8dbe86ff164c2c2861306fe2f9c667437f8b0a164c309837f037e42441c3887d17ce212463381f719150e1e2c285930c260e443bd838719dd0dfe1b6836f06d616341c488b9037e224443e837f111120fe3128e088ef706fc005801318da20fc0fc877b1769237e2958b2091b7056c68d48c991ba232246cc4a30f6a4fb427548cfa4ee010c26648c98a8618cc83046f5a35a55ba36cd2f9270a1b62201c363266d0b362f5807708050b1e16682c7067907c60de8021042a492c0f844dd8dea1372461c417280122fe03591cc916716fc66248ad8812023a282c535084a1412453c6af14061ad20a4c009000a0522450c3512a8e1b0a445d0451461220e54185350c12236c3614877a146181a1dac3b51e49217e2ac885e84e7065c139466785fe199a43ac1a7178920ee29b883a90db0b94a7e485f827a54423b8c53b0ee1216e1828bb6873300dc1cc4859801223a20eac36b03a9215e29d92bc90a30bfc43b433786560cda427c6e3125121360df8f9c909710348e74849805a3122423c02d187520fe0168c5084eb0d2413a421b843e086a116c22f04591f061b887c0907b154c8294837869641d2333c3710ccd20c61a99380905f0d44922478786a2510232bd3a12a510cde19c833684d309a432b477586de1b9412746dd894e1322267d45724ee133a366c8f10ac516362c9858d06de45521cec78711790dfe31281dd1edd0a0e170825f05050a465dc88f905ce23da147c1bf037a363c6ca81f71b31084e2ab86de831b0d140c641df903206d44594191860a53aa090ca190d523af205ac1dd03be084a00ec851024206941bb80b5003a1dd446f831f0d9a06f4147824f032223cc41782f3117d064642886cd003a1dd41bb80b511be0c7c09081a503220a3e1bb80b50dc62f54423419186ee02d40de824f10924a4441841218eea20da00ec7750d9a21441bb839d0ce202d417f819110860d7c9fc8377016a0bfc16f83450016007441f837f024219641474191873a19c43ba86cd10a206941bb80b505fe0b7c005801d107e0484147865905221a94a1c81910dba20f21cec77510a24fe41ce87750d9a212c42846dd8aaa1b72425c377016a0bfc16f83450016007441f8121051e196414886a506fe33d467b835d21210a3e1bb80b5038606f4154831f0e060ddc05a82ff051d20fe1bb80b50aaa004c29d84a30cda418486a84ec8ecb4dbc2b7439d8eea1b344288377016a0bfc342869b107e0a3e16f8765051e2094479428f85be0d8c0c8839d102a0a3c3b493bb20b641e447547658a72210c1af8764907f1dd49fc8850904b551c83c4775837e1b341bb80b506162edc412885106ee02d42aa883f0eea211e0de8849108d20964128850907f1b8c34286dc8e071b8c12746cd8d9a155c42886e3154e1c0c9fc87750a7256544414765ab2a20fa381c6cd0dc6155c4288765003a004c553814d0d6e1c0c1bb80b5061616342c2857702fa05e414e8bf08e07424428787028ecb0ddc05a831f10960c2c412876490970c7c1bb80b50dc6155c005801d038606f446f884b0d360aa43cb812090971b8c2ab86dc909314e4aa994a90cb21da458482a68d9b1b3445c48478a72565447946cd90a2211c16f86cd104b06a440c46cd86c60ddc05a81bf038606f43b2831f1092196415380f129161c5438e90570ffe4fec36682d5104a31a445646cd8ce21b342a888ac909314e4aa94765838606f415187650541211e428834511720d8c441908520f1210607894b2905f0d8c1a28539105d06461b18190907b070c0de80f101ee0aa43368946906b0d7c62f92ba83230d140e181bd0a720dfca048190905f0dfc9708190905714ac82548258c16238a2e9c52b0ba5208e41b81b311650c565e58315257d208612f92be903f14aca2e437fa9420dfa40ac3452386526a409cd691d12054c725477586be22423b8c5550add1d4e1078625056d174e3b787b110b9127678482791eed07061a88a4a828707041b585d3063e070c0de83090546050c3a981bf0ee21a5c04a4143861206fc009801d037a050c24e92dc8ee31dc43ba89e11cdd1dd615c89fd1e751dc67bc89fd1ce51d4e0e085d306d6232418f81bf038606f418482a320f620b224ec6a30939174e0e0836d1112220c445836b112221f40df81bd03ba071c77a41c183820c9c1cb875303821aa42e9887c8ea7070419383928ba706fc0de8c77187607ec629457586120e4a1c6c6cf0c7a15920e0cbe703810e1e30588be838331cc84881c1070e0d5c1aa8575071a030c96e87530ba6217a3a9c753003a002c08f81bd0ee2213446c887501ea49823b8c771034e20ac42b4771837a2b7441e475390b623bc0d3883e8ba724040d388408aeb06fc0e181bd012a208c40f8575105a0b8c41285978d3a0b522bac5930b0a184c7bb449d905a21f2237cf031a7607e479d446b9c6a394413c8e22838307041c3c5930b0a184c75b41c198e642441ab800b003202cc1aa81bf037a030c0e0882f1b3e3c247a180df1f220e1c2358fa303f62dfa235c417227212721c3c013247507062c985850c25034e170825f0ea5030e42c80b50b0a165c069866f0382002c00e812501862104425883d0cc206fc0de83870a7a482c41a8d0b01fa) (ReplayFast.packedGroup 6 0xe7c6498cb9074215842028ca08ac3136c22d85270aa2134c1cf83a5074232848a58151252a302226dc45b0a4e15442b087b7184a0ffa22dc2bd08b622d426cc1b1103512d60a884b688b722ec29882bd074a0e8445a854912262c9c44687b70f42136c095812f10a2224a21cc8b5057b22e415e879510f222ec221877f16210af643c82bd073e0e9445c85510872060429983ff0f32116c25b84b50cea03c407e865911262194446443990a61e2429e88df11721544437879510f20af421c839f074a482c078889d1036136425b883912021e7a3c4c8a311be21e415e839f074a239c3c4879d10a614fc9a3920a91cf1e541cf83a325f9237e29882bc90df1ba443c479590f21ba446f44d990f20af41cf83a50742482c1ab80f1252612dc3cc87a109b219d4449477f8c3a19c43bf43ff874a0e8c2a88760857b0ffc3ca82bd124a2f8448d43ff857a0ffc45d87a78aae4ac23bfc3a507420e8c2a7846d0f4e136222dc3a50742242a1ffc2bd12920ffc43786e70aae060422d893f22b611c42b9853d125e153c47b43ff857a0ffa3aac6e70eed0ffe374877711750af643c88b907fe1dfc37483a5074222a44298cd306ae32d444692cb1072224c0978367057a1d5426d48b988b622ba3bfc45b0aa222ba1ffc45b10f20ffc2a38551256224fa1ffc3ff10f20c34374843903020e941d1889d114e14e432c894a87ff21e4454818108b610e41cf83a507420e8c37487970aee151c23888af113a20e429c88b90e6a04bc3bf889307fe0c0c0ad8fca917315443d1445b88b621e63ca889890d31ba4258445b8dd23b9c2aa845b0a7e15cc374855508b614fc2b88471139a1e5448a88e70c1a0e7c1d18535260a4d4a22dc795113227344348775127621e421c845b125521a64e688eb10d210e445c486983020c6447e88689173188c2a983a1074622e43c9846d08f625fa4e6c5550f2a226429e93708f470e941d087a292971d84a6b49478aaa1ed2029c05300320f2426449458a62244c446494180ae148a3cac81b08722fac3ca88ba92031e0c480493187be0f842be8005079d24a61e78856924701a486e4919879a0f2c002924c92270e7c1d290450cc244ea485c8b924e524061cf83a100ea0ffa47ec3a1074611d42a988fd25dd116e304839f0746121422d4897868e11d43139116902b069440a44399202124c21c881b11460d1c29a8896921319d477249019036477445d84390f2b0d8c97787951201225e1cf83a3091618249834673877a225c32c92eb2b52181433991228f4722e43d184da887310e440d4441a6a6183c3fd878b0881241e3d1879b8f3612da480c55307420e8c31194f8887310e48ad8898887311c4249890111460e7c1d083a3117614d430486230aa610e48b4846c9203226424988a3088618741b786e708e20e7c1d083a3120214dc054843b0f0a1e44236854f049e22ba480c6e70eee214a47ec623258923ee29a8609164123e629e8bbc91ef0e7c1d283a30a6a1d843c292fc91e7182498948f18a7a434a477c61d239123b61588f5a91d714e429a886891d318249fd48e58dce15ca3d5d2b90f55237e238857691bb01cc178816a91af0d548a1470d8ace1c349d7488b9116289a464c445098643b245cc3a3074a1cd245bc3530de1225e2a094390f8a03c43fe9477240521f682282f50ffa13f43d8891e90c70d1c9d1945c908b07dc09948278a9a2bc200fc529003d208e1a195668f8327345b446678cce35240fc8f148ccf07dc0fe8d288cb7010ca7646338a620b8c98745a5865242521c6c76f0f621d9c82b83630a9a14ac1c688de8b331b8c1d445978fb21f6c82b905b2901164e97784832139002e00588c8801b002c006458d801616921bfc00b12890b3e00589408523002c476428f80163a82118c00b11b9077e00586668387002c46b41bf801622da0dec00b0461050e00582ce8187002c3e040538016196a010c00b0c65007600585988033002c010401380a64672005c897003a1aa400c800b002621f40de81bf06fe022c692401d803a00641bf81bf0386030c16a81df02861632061c37f037e21f40de882d112e1a8c00c95690186077c45c8823172d077e1bf8f72803b0dfc0df887d037a20b434e889680330dfc43e88451726006400e81de80330dfc0df887d037a211441688970386006445c828f063e0d6447288f9038e3c0c2cb8290851f0dfc0df887d037a211441688b911ca164c9eb837f037e21f40de882d112e070c351860b05463ddc7848fad04f223e200cc84510fa0dfc005801902862394059882710c6029c1474845861622e444b86a911d223e444b86a511d621f41bf81bf037a3494422817111de09f434f83051dea398c78782b9121123be43e837f037e06f47868f4703f63e9a475c89710fa0dfc0df81bd02e61aa469248e9912e1aa406181bd10fa0dfc0df81df2261211643e837f037e06f470f8e2703f638ba2c6c87d0b1a24241758844912f0dfc7d048239046225a471c53f0fe122e61bf81429123384413e8eba911342a44448f6703f235aa444c20703f634e2379c60b1111048609086f2911311fc295905e803b030c9c4801c909307dc7b448439f9e3d540fd8f1a90333d9479781f91ad11dee305905e8b1b0b9c17988428b0b12442e643898a564b5482243878926456a109c3750425)) (q (ReplayFast.packedGroup 6 0x513c4c448a380be13ba443c13700311bbe29486ee904304dc07f81788f1f00641bf939085cb0b94410474185c2263a377d32b018d04960088005024919f624983bd0835088685b834106c2083c11086ee89ff19f40e14107894e041a21fc343092214a4055860d1146322427f843f0f1e1bec3a0888691470d0c3dc87c3216e1bec443d245062e186a37cc2ff24a11b7e2f28694803f06aca4690b9003d1b161aa9374857b1b7c45188870a060af445d46698b0247821e4c53d0ad6124c4a042bd8a7a0db41a9853903120af48ad830d23ca1ba49ba857309264db419083230a22144c453865924f20f24050957308a2568c0be817f01e2039c1398195029a19a4332871d01861ffc2c3925d0d8a17cc11f8d230c162c021e4c65906a614e415e8985121e0f24264846101e2181436287fd0df223f40ca43c98792131498e490fa736118431c91f7121700ec0bf48a78d5e1ad417c83ba83c31abc45381e10d6922ee36f88870312140c4c286e9117523ae3029448914723ac36f88a30a0523f60538a9a856f189410782b70fe523de12f930091d71b7c281915b08e2221c475835315ea2ab49908ae691d70af42ab938725622b9c5768abb255a2a6a45dc0b91176185c7a88dbe910f140c15e86df110e0db437493731465221e28186df110e228e29e89850dd24d5447548878a061b7c4c288a3130a032447e80cb0dd2221c70448a38eaa295447b8a6a8dbf140c36f8ad5130a2bd49ac8a9a90f30d4c29c8609282a4b9a36fc985109e2ca456a88a3146656bc0d486de8b8f171c8a8450395e6140c4c2957d0a5612441d38a9a8a0721e41bb8503130a06ac15e8905146521e65798ad5130a06d443c4907957619845764903a0f224068bf87de914302c485943ab891218241d5488da1324112281cad515e6261444688a0863b140c18e48ff808e118247ec0bf155922ee45d80ab0152293a45dcb51014e29aa45ac10d02f122768b493b48f5f02f48bc42bd93ee227445a82bd117626141a387af035e0e043b39057289e2bd245dc985035e1b8c46f884f028e3984909807528b50af645a889d057a26143d781af0dbd1ebe1b18af48f5b1ebc3d642bd857a261236fc34711760e0215ec5570dbd02d615e80b480070af4001457b857a15ea3d6c2bd0f5923de9c18a4e91771da482d92e715cd1b7e0d786e315ce0d1c29a860925ae2c8430e835d0dbd22d64fb88bb1466261445a8a9a91d7032444380cb265a2ab2473c5310cc2544a189c6250c12122c88b864906260c44832482f841e20ba46fc53d09264bd245dcad5113a22ec4c248cf86a241da45dd0b101421d5457a8a9b0c16120c311933f0c920c5c96487da8f0b182429a93b50f0a1e2c82b87fb122e4bba45cc4190bc629d23cad2712222471a37ec627017e1bf213ad05b2a2a44cc27d82748883114c3fe87b1088118a61a387948b9f18a436485cf08d922d60d19290915f01cc6a346f386a21bca454c54b0b092276579889d130a455c56a89f70a9614ac24885650f861bec1c182f3150d21e62a5887891470d7c56448238902208a44ecaf3130a2274446889d114355f443c489d836227da446c6e5111922661b786e520e1224e1308c7e911b124429588791536151c1a8860b2226221630e905e90ff03c495948798b0a2a6a437c54d26d1218ea69801890a7071c1718f1a90a30054abb81d49073182c39c481b8cc232fa3d5c30912391e8e1b195948f3f0d0c826479b86c244723ccc3532acd1bc6305835108fe1bc23bfc1d124f2233a083c10729910e361c694a88ac30c2472144398dd24b2a1d2c347222d0e8e1e093ac857b0af43bf84390a5a06041d283a30ac11e562a58a4a8f1319b4a5d477f857a10e40d5881a89b719b443244d98d1219fc00e44b7827202c605780b1003112d6170886a88f30bbc21dc60b11410e861708862873f11e42b242bd90a60af421c83a110721534295839f0746206c25b81b5113232d445484db111a48249b588a3014210ea1d0c52b0a9a0e941d184d909690af61d088bb057a22bc3ba8898857b206c21c852b057a0d1c1d283a308821f0c37d8381063215862a59230857b0af40da88b488b71ec42ad43a18742214a220c1b50ab510ee244843a874315841d0845b272a110415e852b0a6a24da22dc3a10ac21dfc29284f509f614ac839845a8eff22a4220936b12891106050839f0746221422088a288b70af44a1845b120515861d08561196a10e42a4881b11320d1c3bf45618ac222a23bfc52b074a0e8c0da92310632446a2b0d2091289136e298891288b70e7c1d283a30a6219843d543a19072214c21c85490742116c44c81b3096f0e941d1852b096b3094918445b86ae116c1c28543115110ee21d855e88b703c4454881b19a606c444684b508b6159a25ac1b10f761c4c46e887e887723fc21d445b8922206a1ffc02123510f96375873e87430af445a845b073e0ffc649845b07fe12bc26983a1096a32841f28ba90efe309225ac45b07fe0c6425a8551074212dc26d84070ac233223bfc527073e0e941d0815702ba241c48745618a4e0e7c1d2863f22121b3c0ae879b1009136e1d08ca0896f32842048ba887ff149c2a8839f074a0e8c1ff87a30f3212dc0a8923087cb017c1f284f0896b149c22d8551073e0e9426d856107fe1e8c3cc84b48ac3) (q (ReplayFast.packedGroup 6 0x1e7634285988d9b0ba4366478d825e2b12386c0a10df3182c2298629a2fe207207cd565186a051207bc0f714b203e453440f781ea03dc5b543c38a9a0d9c33a83c309ee312a2c5c58b23b10466314811917cd18a62958629023234ac3dc905b08a62a5a314c119018e2b9a1e1cc69025e0f0a306c2ff112513f61aa92ca897304bc56041a7825e19d483f4119834e0462239c54b1295069e0d986288233031c386811915aa15245568bde8233046444c80c70232069c2a484b908e6152489044b98a521be454741a791322a6c0d3860d090e4d4c3fc87fd0f3a1ec4294855f0f1a13f40508a1d2a7203c4576890709711c36618870d0a9211fc5ef4c318e1a031c56a4b49893211fc80d470d8232185c37291d68df3121c96a95028913085460842cf8682071ca26831b04fd04660638119057a2624294854909120b3c6474169825e05a22c6c12f12f50f0e33a9326802b00540ea874900ce45aca5f431986ae4b3a08cc48705d61534294811885d7031c15e42cf8f72416c4cd41198abe1edc82b8791212e4bbc31184250231069e0d38a32857f19d4743411988da0c6426a8760818f1c344f98c3103660bac38680c7059e0d1c08c8c330a562d2208cc1b3027e04645728315156d046634291c90ab2128c2a18501037e132c2748aa7098e04648e6925707861ac415f858c859f1c34575870d186206cc3cf8a96839f0d8c575413f8d1a0dc40c1835905fe0b3c13094890df2050489e801d027e077ca4c81cf00320a8c10a836498670d7c5624b498a96446a2c1cb4922550bae38682eb0aba160c3788a9698630bac3868ad085d730c43868be682d301cc1758168986330c43ba870d15d530c6386854d152e30be2c28980985b42d4229485590aa159a611d2a712b12cf69a88b3c8e1b1c344f392a712a130860e38f088e1b1c3461087752a7930862ae8c210912126430b86091db1308623f855d09323082386c5290e1a06c44c48975090e18341a8916e8e1b121c6118a9f131202ac3868a8a984b2a4c9448a78984714a430495929843185c4d18ed8983f247c4c14c1186e2450a604c961015a25d2603c4870a96157a3cdc45315251bce9a88a28818f1e6c3ba80c68ddf189c37940c78dde301c0638aa8980f1bbc5754be7930206c44f940c78a9a031c40587b10a564d22377c6ef17ce2ac25fdc977036227a25f3c6ef090e15348908a8c8ddf1bbc5f3478d8a521ec43c692cc97cf121c54f862717cd1bbe2a686ee97eb028450e4bdba54e2a7a524c0ab2491266e9a98a9e92cb259405480ab149125964cd896494a7294c4b880ad13512ede3118ab095eb069c57a4b21976e26220facb2103e90b3624782cc971315545ed431585de0c520c6c1a50319052e0a58b8886cb0a641b248b5860e22d2378c54b0de1235e1b588d691b7056446d4433836610ca44cc35511312fb602c87ca859f0dc416741bb86a62fb205ac1bb016901262dd8048961b0d4c58648cd8686233247ac53b11e912560a784948eb308143ac4bf1840a48fa5f1c36106c62ac2366c52b068e1b324adc48112b52ab62438ad08f3711fc5f18aad17e22aa4295879a97e32f8c556862897c72a945568ad10a9614a42b287bd0fba2f8c549479b8a960d1c3cd4be38c4e18343244aad97c606cc4f98aad13d12fae1a187f497cf0d4488b4be3954a189c3798a9297bf44845494bdda91219ac00e42198856086204cc3fb01312f5634f84ec979b188c493462582e228621b4c62506d12f2e5718c4f25dd2f160ad8e7c9787141c89b4bc18a12141c27546e18ab21b825dfc03b006e13225dec05b00be4ba2254c4a90d1e09a25dccf051e7e07ec7cb4bb7817e2ac25dacb9309d92ea67b98f9703fe3cfa5d3c17f182610725a8c4191092107a333c66716a2080c0fe8efa8ccf199c7a74b9d8d1207342f94b99973207fca3c4b999d2a07dc7534849807655ea421c843109207fc1028f00972f3c945cb820503ee3d725cbcfbf03f63d32392c7251f9521264248f329727498c2744b89a316346a5bfc5070a2611825bec6b116ef16045b9c5890be52da692c84ee96cb512427449359c2a3b8c2598ec88ca3194449a4b518cce34d2596c509127e4b4c274414183d205048d54b21a1f6176ca17919083eb430c34e85db03ea13ba584c4a324452c061a9911695eb247c85c8c6a95e72ddc5ba83b116e52b7605f8aa4875b106401d841e854b0984346837105fe0eb492d82a527fe02ea564d18f01752ab631383a4954f128c27480690f692a1e1b1835f15992a061828bd894d713b4274813b23992956a9b817a936326c44eb4a4f807647aa525d01f0c76408a4d8c9712a0226ea49cc185127125b601d804502ed25764b3896d12ba03d44db474193621d044c649b185da0b9c4d84a038cde1ac24fec6092a2927de20d841f0be20f4a4f0c63b1db527360a0813f0031252e3b787b119112526135858903e52516ac1919510b5250e4e390451365243e1a3835f121d24ee49d912e927f1424927493ba5f650f247fd2ed11fd10ce1b18432926f53b4023841c925f1aac14b86b286cb00b41b2492b8bde17c400e4925895213b243ec0f910f9246e0239253098d245e2e28522875b04f41d648878276221a48acb89208a2d92489c4991da9243e2a582e90d9923f63308ae48847108c050809e9177) (ReplayFast.packedGroup 6 0x14ac9d4804b06162a6424885670f721c5c82d948b078603c42598659054e49dc76443c38f8a5614511439f94923bdc54b42eba35a07cc2ed841e854b0184a62429d830e1222146d36b2412559461a814c838309749e8416b853a0a320b3cb8d18d22dd209fc16702d5012e02582eb0a9204644f981c113cd012e673804b054a334c295813f0a9633d43dc87c320b61bec2298c24827f09b43cd813f0de22a4c4878a90854b339c02593a704da1e6c295839f057a34ac3db87b90f761e8482d871308a625d41528cb702d229e2152c54906da0c241ac818304c2320c89e82a5197d0e7e295826d0f361dd4698813f073e2a7c4ba8a9109222f321cfc39f115255e21cfc4530ffa1ec42c28c1e854b077c4328c1110b2214410a80190ce25194999404b99ce0a94025854b0a5619cc54d8a93144621d450986cd0f722a64548866d05fe24b2025c39f161a012c1e1860d8de2288a1e1c6f119222a621cfc52b054a0e7c51587a314450e7e29582a5073e1ff42298a9308fe1e621cfc7b110550a9644c8ce706aa14ac1cf82a507862a6c511860d1a550f0eabe852b0ce50a961cf826106120d54136879b161a153415286f12846288c3368af515310a96346826106120d54335955721e20a921cfc52b073e55f43398a9b15220f0c54f467388a6173464a87fd08e21ec448f8d2b15da28cc3398ade873f14ac586854d0de2288c57a8a990cda1504a5d84a3148a2a543dc839e961b14ac5864cf793de279c3cf89fa99eb247c6958aec99e72a1c30d4cf1a35a51b42f284ee802b09841aa801499df15a43184ceda21e54d2674c45314f127fe0ad89fe90c708f40f4886299cf1bc44f34c1184c23044672c02d0545337e86c91be99b70fcc7fe4cc99ace343c26b8d54998f44f40ef4cc38dbe1aca4adce7d09ae3fd2395d1c10e56092a243c48712b532a67f684d71ced1cae12390a52146177c19b41e78e56079a5fdc21523dd203e2c58bfb0f3654f444c8ca913f6254429585490922203ca2c4cc1a0b632ba654d53d023206c4aa790b3195225d2659c5810afa1a52483c90712a124464888d0e8f371e6c5fd858b113214ac69587b920b60da46594cbf88a62a6265bc45315211e6e2c58bfb0a5634ac3dc87c320b61bec875879a8b17162c5fd86ef15351e260d58a3687570eac480897487574e0c1d58a9e8b171e245fd87750a9614ac2c58cb6997b0acc53e4cb98c162a6265bc6ef153d31ae9488a9e961b031c4fd8a3718d62bc42a08b0d14c931ae635871d0ffe32ce2298a9e995302844804c8b93ce06c44ba4901841e24042294c89931206c44fd478997f632a43c48c889337266c5754c898a5611fc2ae82590932185c6448f91036a268a3c4c789191532be2298a22995332a45fd4c81aaae1ac23c4d53d2412552a025c5590d0a14043c484a319022a9c27490d521c2012a656c54b195711fc2e68a92995325f454988a92a7a552c9049540994312444c14bfb954211062208c9f17f625dc9048aa9254e2a32246c52b08a6123496a4bfb944a06ac4bb4441954211045fd8899156215344bb85851519183630687b8993f1bc45464441954a25dc2208a8c993b152c9a64c99905a48e46a048eb98824fec05088ea992b12342e6492da0b61c5c1a98c4129161b0c05080f10c0a24b2648c54b15e9323e882817c991714ac644d3df21d53206336946298ff149c42e46cd8a920d7c366474b9c6209dc13d8f0924a63eb2356c6ad2155002e2ac91c90d0a18bc553800a843b097c1a48769043a1d2c14040538a82014a10ec7670ed21d7482d821c98f7510c1114c39a30e30e2143d0450cc203f414349219e4a2ad44904c7186e61a1c1828c6d826a53ea633c34d210109c629c959484df083c305827104de086c93e4c6585da2a22631c6f509d909c68ac827118bf53041114c5b9e720e4478c4c598642484262bc009000a053262acd4d1d8a057471a4c4f989e315410281f71ecd315679881ff1dfd313e7e68f1903f63d4a0fecc4f03fa07fc1048d3883fb3d9c0fe8d6a98a3314462a8203040a35aa62acd4d040e3f32628cf191e6208246964c4f9f9a35341008f52989b561c6ac4c49808a0f3a623cd61204e08047b0414580d205123d4d1b3234e19ba233d0011bfa119c80a41a7834e1ea436841498292460a61fc06702f9069e2a881a68c970c84325426784ce040c9794c3d860a1fba61dc4a3160d0046008800528cd085e10b90a69873011c55a846094130d0c50442fd85fa08ea13ac34705c209d4ab54c33838e3c2a618c3632a4d308e38e92aa97d70bb443549fd95120b9c565423b84c208ea088d29f247205fa080c101022200623d3c9f90f4e27f24f4c55510d1241e05f89e88f4f27cc3d386090dd2241a3d3cbeb18461e9c4fd4beb8dd22fac304890697d72fac611d0b101421e144a84beb94d227ec4fa88990c1225444ed852f13d602a4330951321424aaa483c6170172241c6df4b6b8c1e2dac9a94bdf855e4d4a5b5d3090ff528265b5935a93fb27cc4fe8c23141127f629a89fd0ff61e2c4f393bd12a12dae6568bea8e130d9c41e43138a6a182418980d10e1122f645e878b0ff64fea534c75513f5296629d84ca948b0d4c52249df864608549f1494b87be01ec2ef91950495241e48380ab0152277a483c94f015a2552449c6e3272d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a221c4c4870f4d0da60a7804a8233053c08c428188962322131c507165906ee2a985ce835b188c2c941ab837606ac0d68263196a0a045118a97193a23a2140c52d0a5229320ddc1ab002a2a3c0d6838906d214b4131830d14ca150438b905b148a0a040dd4389835606b41318cb507850da60d581ad04c60ddc1c64281808e23aa0d5c1ab0de109fe2a585cc835706b41318cb50c160c341c480152a6204440e381ab0eea1b9415e88531e72152437986870d5a1b6a0d5c1ad04c632d422987fb0e7a0e241a4860b2a62071c111831b0f0e005418681110ff21d341b48473052209fc37982670ede0a040d589768edf0dfc8348018850306b41318cb52a62114c3fd873d07120d2430581c704460c5c3fe80a10a56157423f86cd10462fec3d680bd107a262213fc2e305023c6413f865910fe185a379c97b275628a2307c1c71e090e2600a81ad04c632d4513852d105d098e1318a9904c625d424881ad0c1e00545478905153e15341c4460f84c600545478527035a288c4ba83c30922538438b87b9164e159454d854d0eea2a7a131c60f035a1dbc4828af10a56098c379476f8de606b43078a3127561524413877515d91bce4c1860f8c1e06b43b786f30a4e152c1d3482389323c940e3862315151e3ea8d90b3015e1e3a379c661208a182c3fc874d0de625cc0788bf50df11dbe0d689050a4e00544bc8abf04c7124413141ab835628943158a368c1f00540d6876f11aa183a40fc54b07111ff637c95308f5b06ac2488263146d1dbe4b089790cc2182c22980fd0ff21d34379c35112e6071c9cc8c5e8c1f289c9d5854d0a922afc3ba8aba891b03c46ee448183562152239c97f06d2123221fd5451f310b3e186817c835b06b454981ad059e4a9c4be43438a922b52167c1ad09022b420d6c1ad002a2a3c1a08481152e14a497388590ff906b60d6843f059e11cc44f932312e50b3e3d681ad087e15740da95590c1e1fe43fd87ff0e9a1cf437d834314161e6c17682cf12f603c4540443f802a25e40da843e88b70bb454243a185da0b8453e41ad890206b400a87ad0a562adc379898108b650f440f865910be0e84562445b8ede116c3fe481f9302208c57547ad857a152441987ad0902152461747ad89021bca3cdc35f2b211dbe9a9881f11fa2ada240c4810cf31e6c549455b8f5a19e2240c9010ce6156c3cd890f002a2a3c48081ad021e15743dc905b103e196495984cd0936011c240876f1e49243e3cd86731202243c3dc905b002a2a3c8228a98921f31fc54c490192ea1e6e37886738f3619cc54947b1889e13223cdc4530ffa1ec4295879a91ab152c23f838891532afc5788beb151521d6446944e90df189c5db48658de22d0a0d6c1ad2a9632b2417cc9d08a506b6432882f035a14b49ef81ad12ea124400a8a8f0a5a0e0c2a594e92ae9219641781ad0de1099e09a826690b31ec4603482f8a9614ac23f92d5195d20ae3cf8a228abf061c2af480f85da23523d1c0150f431bc4547479b8a964d223ccccc10f711e260e389208987049c0c284c28ef70c14734837118da00623b7ce4104fa405a3a3ca57136a419c599458b8de226822afc5410a4610a4029444194a6274a1d5c34105c230c21d3c491074d098e31186cc82f727d40d88982802b14ac0bd801504c654f2198cb3d168d098e00a817b04da0cc490486f307561d0c220858b0a921d1c3dc82630abd1d1e85b905b2ab206d44178a928e8748249b58c352aca043418581a10c1a2fe2379cad1036a2602339c1b512e90eae1989209002a15743758b4886630054aa5817a84c72d740da8aac8477098c1bf401584da08ec407836d02f60d54645954f03060c2444c839519120d4430584530fe61fec82b873d06620af463483ab002a098434b861b99ca1d0a1d5c97b036227b2198c4530ff61cf4305954f018e42cc05087df062e321211dc26d0c3604349048a1d0142226411d84410756240454b423b8c362264904810d143a41cc2838509060e0d541b681a104764cf40bf8b1f0662464c37a82510c3a19cc23f86cd86a21dea339ca9f15222a5c1b3886e8c3705ec44c8369078609b422987f320ae186c22091d913124eac51b461b82f60f0c22987f320ae182c44c830706aa0db4a9880230c3605ec33981ab13124d444bd46738de628da30dc261292644f40ef9423285230421e1ca23035625d21b4c54d0f1255e20bdc52b06d209b40bd858b0a9230b42b1436984da05ec1b4889915260d1c64f83610b16152488d4369953e05ec1b48c9e82f7012c267817a871b288c65a8a9282f719cc02583c30a560684086838d02f60af42a4861b164e32842b2461b8f721f0c82d86fb0c360d7c65b417b80960f0c08681a10ce60e341bb852b061618340bd847f19e61da43b7905b0f6215942a6899a871b012c4ba8a9109220d7c1c6911f153e183454d467380960f0c0d0852b195a24140868a1d24120c2c0bf919306b21d1c83985070a1208ec58f86f50b4a187433986170c163b7a339c97515222a7c2488926834304341ac818304c20dc46638b4082f73c5c0868359274e1514a5f81a104ba05ea11dc30b021a28749048c352aca08ec0a688b482f70ca419880af0162221ca4a817a87870f0c317c6f112e9183618594890d0a4724317862d03862f74a6886b089132a1c1c043c38c1a) (ReplayFast.packedGroup 6 0x71c14285452166546c057920b0ef603fc34e88630ede348c24d88c4850b00540e394af15d109d600a8a888443005454e4211802a0d5c4ea8997134e071c1a486610a6241143058c7b0ff21fec18d874d0e7a0a1456d82248357005439f41318442006c0148015004208ac1f281ab27d622c45658a9d04be0b84225860b10d608743b3876d04ea2bbc32c865f0cba1d443ee8211021e13343e392b3078e14442528ae10386123c88186490c9a19c42e185eb0ee60aec2bd8131236106ae00a834d27d62b2c0d58ae884430054010801b059a00a41f28c71060a1a1c73480b1240a4a7c11042cd805209fe00a8a9d254e2ba210ec34d06fa21c427d821c8443005454e825d101e2a22010c02104424e24550827f059a08849c480210c562a3a166c22116524e240108abe84ff08849c4802112f1088600a8aaf0042088400a8905036a4824014816504de0c4c574426f802a2bda119c2af0d81088600a8021044206d41ac810d070a1494904801b06c22ba400a83470c1227f4986422180420bf40dac015157906ce3058609169d06c618f93e0835714d4294408187d2020208cc3b315c90086010837704da046408781b11652471c5f180a104b206ac5588a8d0756182c5518305027e05fc2af8617006a1d2c46641ab821e471c0508b29069a06cc0da8b29069a08841d59459100a203437d87f529c606ac09f8a9084431bf454f41b5a1d6306470887670ed2415c1109459153d06ce4c489750aa220e20d8c015021e0ddc1a69431155e4e5454e82590142083c30594c3141209ec5f9826e823300840bd8b2902322ac443a8aaa8233008408c817b16520ddc12c80c90c4e032c33b41ab83565164189880529c62a5a0d5ca9f27062baa08cc02102f62ca408c417b802a50c457786610a623194438413f821e471c182813e82d321ac578413f84ce12dc0bc4021827e00845528357196a1d545558ab1208a4dd43f9835d266900860b4813f00421d541ab834d10d21ba48ad937514824a4c238835d0192189c0bd80bf107d05ee54f8acd04be08ca010c13f1652008456c4169827e25f44bb8cb50eaa04664c18119131104fe00a8ad7155e32d44828aef15ee0466a259044818f081497f404b802a2aba014c015130d008612c86c70192032c31185671bd5006e56b80158356006c00a81b3036a254200fc42508d900560d580152a9e006a00ac1ab0cf2006c7a0801f023206c48598975002a028437c8978803f006c7a08453003e42cc38683a6803f006c5f38609071214aca81881f0ff605ec3c588c72a71006e00a8021086600a400f854d0a56006c063813f09224a442b288b7166a1ee43de86050e2e416c3c1948b18821f1407880a10cb2286c1d783bd0e8e0b3457c4029818e09fa010c0c7027e00844dd836914b9006e219804b0a5a05a42a685630f721c5c3db9057018e006c9d58029166d006e4ce801b136d00a601492f0809706ac21981690a9a031c02593ab140d10ce063813f144d0da69488b3a82d3008406389bb092204fc0b48a5d09022cea063c0c70a9a0da429685630f721c5c89587fc86d3031c2a6813f0a561e642b14343905628aa063c3430a5a160c0634343827e008451b413f8ffa0da409f8433068615342c28a8e886704fc3fe836912f10d0e0108abe827f04fc3fe834300421ff409f82ef0a5610ec54f4343aa2e10ca09fc34d0ffa21f4295862f0686153401081190a8a158c3db87b90f76415c82d87130d82196423c847f057a32fc65b94bb06ce2f2c625807529ca04fa23fc4790ffa046465683430a9a14ac2b187bb0e2618bc2a2886d2416161407888dd15f511e665683430ffa0d34181852b0a9a158c3dc905b0d8219641b483572a7e219a1ffc2f11d210d0e1a1854b0b0a008454f434380421bc44d44169804214b42938a72818f00840d589fa804305a400a81ab0042031c0d989ea82d3005401087a08017472431681830d6e1f84214800a818f00840b48ab28043031c0a7802102d215745b080c708fe0d0c29580c70042412c3e186fb251228821a1c169004228aa063c02102d215743fe81ab16c100860108169035654f429580c70ffa0bbc2e98382818f254423c8974804305a433981830d6e15241a185590d0a031c25187e1154e10a401083ff089243322b3cadd12f90d0e0b48343195515260b4852b10ca162c452885c818f06ac063447f8a56160a0b4c169002a114c3d181b112f109fe23f827f1339114e0d5801513d505a60b48453029e0464aa790b30142322c37c8f4088a705a4136855d0356553c23f83571e8254fc1d386f9038e028479290b309310e9e0d589e682d31ff41d386e50eea0af422984910ace1ee43dd905b0e2633a436d8169196d114e3ba82bd0a5634ac3dc905b08a625d21d3c6e50eea0af42a4852b0dde0e9c54680c9017e3802377c9750dde25da3fec1ab19cd012e02589568f5b252419e46db86de0c0c36d868725424b2c11f90548f3726940e38994863b02fca0b41438d661ad42de8142846702fc107831d04650dee1a0837a8f0f461c94f819a8de70c84abf45cf9b5a062c71f45cd826a481a2c9c65116e619ba2afd3c1155111a63428a6b08d10b3e44382ce8a531824170930c8a031adc2ac84a30a0204dc09d84878abe014a239c2531c290a1e1a5828688970d043cd43c3835e)) (q (ReplayFast.packedGroup 6 0x843a183e481db005404f802103424e244d389c301da27645ef920913a103b604f87430041027e010813126ee027c0988b29156625e455f9359151d034e4dd93571339027e098802126ee04c4594809f01a612c42bb851108e203b40838169027e0eac0e041078a7e043c3d8939481db04c429f809f0042277c09c819d272a0c7c61a825d2a3d034e04f8131165214fc08c80ed021e06749ca833f032e1964352817902fe04ac02d80b1020e06c40d980d3035a41344bf848f03834d5c54841b382622ca404f811901da067419f93950a7e043c0cb86590d4a05e40bf805b0162129c1938183099211242a381b102562b0433a8c690466201c27b84dc83632b6456682e10439065e8dd84cd0a22113c2b840ed8262027c594813f032e03b41d59359152103b61b180ec835b267c5f289be832f04c4594809f02d304fc0b48ac118d20d9c402905b208a53bc5a14169937a0abc4a1413f95b22a1c56682e102d1046604f81310a7e008408c86a513be097409c810f033a4e54266831f186a01048b093d0827304c408c853f0f0e0b7c04f8b29027e065c1d58138832f04c4594809f03c104fe12e813f02cf2a1c454413f8c2e065c58e4139950e06ca076c21918d203b208cc131013e2ca4269813f04361e541ae8139068207040788167075606b44bf848f152204640d88ac682cf268c0b341c18382471a0b3c3ab18ce270209cc61702721fcc82b8c6902ce2bcc21a421b821e4e540e0cc35238e05e4ab2814c83630ec4055843c827f04c429f802113be027c59481c103c209741ae83630436021c09f861d050a092c0d88248850b07cc46985890afa1794501421b804205fc0be80ff06c6134c09f814d0c3a0a920f4c9c513ae26a4170835f103507860f081e9213204e20e0c19d272a0a4418f8c3522c207020f4cc690662059c95389bc83c30a144e541b390d62b1a0d6ca870682122447d876910c22e0209fc5510d9e08642a886cf101a1bec1a092d7076e0eac58a4139aa062452076c9c10e8221aa04fc1310a7e0c1404f84b10aee1444076810f027e4e54264817f186a48ea076c131013e12c428983050a7e0084076951b11a209740d6944502fe05f400681e123ee4e6c23040ed8262027c2bb830500422ca429f89df0f0e097409c80ed04ba1e1c10883631e223dec6d08c7d04360bb453c40ed859203b20cbcb47171a18246104139860a0dc461a914d1bca091c85290a30ca219bc46186af05a205f204fc02102620c6c2a8809f272a02840ce833f027e14fc4ef837103121dfc12e8de50c3a04e41b186cf101a1bec0cb4139857603b630b89a30709027e09883050a7e00842698183013e546c0d9825d035a443ca22817f02fa04e400690df262e015c07641ad860a2ca40f481ad06d20c8c94b41b38262027ca8d831b0aa20c1401083710a7e23c424983610a2654cc10a80af23de471c94b90c1263202f4190833f22ca09740d9836305a603840b682d70ce24cc4402880d20b61bec822845b06f90b4e1b1944f04332014406905b0df641141db8994836706cc8bc8a92836709744d089910c4630ca04fc31b02620c14594853f0042027c24b861713be1e1c12e81ad25a24584a2280e113460e14455898b271e264a0d6c30506e207a4123824d214a428c8f3866f0d620b440bc817d0216023a0cbc37d05da220a04fc31b0aa204c4182802106e22ca429f84d30306185c4ef8197238e4a5c08580ff06420cfc193876f29261e1c12e809f21be337c10c81ad01c205b416b867105924cc4402905b208a06cc24e9128835b15ac2918655095a194c35885e905920d8c0d64219860a02f43b7861713460e141b183890ae214441c683a7043217c435886712662201482d90450d8614d44e74219860a0dc406183d30432106c122816d05a50e9e3408268871b1a8c5a8438988e220f204fc371013e091c12685ff1181065e098853f00420c144ef8617063615441b88b2909a6060cab28c35229a1e1c12e8de5048e1cac30e90a5221a428c30384ad0cde1aec291856b032e0b241b186cf100a416c82281b31bd23adc06c8f9085932b449538a92832f00841b8825d048e185c2a884d30306268c1c283630d9e201482d8389032e0b241638bbb208a1e6a1c4c17f08d6376c13e82771fa10e1612e89911842268218dc13116520c6c09f821086370c140988b290a7e00842698183070a471c94b810b01fe0c841918327292600641ae842923de0e243c3825d288a0c6c0be80e101db15ac1e480ed0caa2df42564389860a124ca99825d06360e24545880f153d0e265a38b1d09061e221c2c131060a00841ae80af06c209741b481392a4607a21b4d51b0162023c07f817e83d30dc40f491a529250d86a8d88f10ede144407f85cc86bb04c459482108637272c4d4880f13310b3619e9287129242942d2421d950e2b3410e8a9e85770e349538ad0850b2d1c9538b8c842326245ed8aea8263005455e8285004204c41ab836d196a54fc1868905123a0844166831b0a8a42cc90580a101e20aec1a4860b0e750d2600a8b85208a182c31442bb802a0d3458b8b2f05762cc218dc0150c2e2d4c18d81c7295e316c1718b828637005458b8b3117be2caa166c015069a2cfc5ab8b59057719842988232850b00840988357196a134c30c9293060254fc108822104ea) (ReplayFast.packedGroup 6 0xfc93d857d0b7a06641cd8275017255cc059867b053a0d840f9860b06a207f411295a30e7a500c3fd942505d906660e282210142334c1a8860b044a1cf43fd86c30a62129208ac3510a9a129c112853126c100462dc835506da004408a8183143a42cc1b2820d04421fa4127411582ca49dc0e2839b0cf60d843058351295e333c414831b251a24f4a248bfb0b7a045417685310d861fec39e861b0476126a008c355038a0db411b801106ca0664340c19d0cf71a4430582208b730d543f280cd03324d7400285b90c0a00b40e294ab0d021a4433d82c88d234a2c11046818b721814a55935d000a00b4157867b80464b441b68669064a0cdc12888d703e519e682e93fa8cef122ca904673813e19564f482bc8c9b4abc4c244f39052347c6c580cf1ba50c962be940a8483244473a41dba1b633ba031ca53014e29ba030c6090c162a5a008c64d061242b4031823d0c9a0db412086730cee076c1928183066601840088b4b04ea110c659866d2845076e19283330caa00149ff81db0d3213ca33bd0ef0cee2ebc32ac7c90ca919de0c294a70cf22ebc3e4867713ca068c4b9467983062882339d4050a2e14740c393f709d5076e26881da8c9b08f403185170a1e193413a94110dd219ca33bcc1d1736305c4ff8c008ce70c942c8464d830e416428b850f0c9a0e442b980230a42060c2878bd70a9a2e6c61c8ba480c70c34856805900c60014192836d0caa4dd413a4655973e48f4279464d973e4a642794647866a00b4150416182c20e447188eb702ba350a149c2930f0d18be29484330c5614b20b0cc5502c2347c0af8d0882c305840b18e168c53097c07a95048c3306245bd802902ca54040da42a5aabe3504152460786ce06a416445fd8c1217f22fcc8410ed1174e0ce88e9049d17361a3930c8b87105c24b458b882a00ec1e845858566193c38f867b00021fac39888448b07155c2bc8570802b0054a18457b802a2d7a2b3c0150f4d159600a87c08ac70054a66455f802a525a2aec0152a59153600a8b5282cb00540b2454b802a4faa2a4c01513f114b600a8a0c8a5700544e14529802a283a293c0151391149600a89d089ff005453044fb802a2d8a27bc0151705137600a8b78896f00545c344b5802a2752253c0151729129600a8aee893b00545c74491802a2e42247c0151161120600a8aca88ff005450b4479802a2e2a235c0151671116e00a8b6c88a700544dc444b802a2842223c01516dd10f600a8b66887700545b84435802a2852219c015143d0f9600a89e2878b00544d343b3802a2d121cec01516ad0e3600a8a04871300545874385802a2c0a1b4c015162d0d9e00a8b1a86c30054528435d802a298a198c01514ed0c7600a8a668637005453642fd802a296a176c01514e10b4e00a896e8593005452342bb802a2caa157c015132d0a9600a8b24851b00544af4285802a276213fcf1504b73f0c0fd8f4e849f00545744249931228dc0d48ad883270d8c0c94233969a500210ec53f20e6059a10dc69128a508662aa88f083df0cdc12641e98d721aec00e41dd8dc61ddc0f4884f0bde17c40f081ef11be0784427861704ae268c10c897b12e607747a142198172095c4d589651b3d07a60f485f103c21b8c46f85570bd208645548aa50916182429a844309621874512864701520e743ed4219843207a442785ef0be207840f788df1652086c22187750c3a0af410e8a21150614e405480bf0a9e1a4c304889c843b032412b831c8437032412d8a7f15ba505a10cc5f103c2213c55181e911be17a4427821906de2b0210cc84f0dc6093c15e854f158a02fc31384830d261e443ec86090c8d08461088a390156290a108c0a701522bfa0f4c5f103c21b8c1bb825b1f41078637181b303830dd494241b389fe4e320d0c53f2451067600a8a3482d31c6c4bf8ee681a717e47724049813e0af40bd85550a7e1fc42388b2902ce034c024816911e225140ce404982f614fc04f82bd0fe211c4594816701a6155424b8049032206769ab81e8832330f4206958282f700540b3809f057a05ec4e8816913aa14c4a8d89a71372182ca8a87f30ffe415c37d944f089627644e1830510b631c44a286e10ede424ca69819082f700540b389a7013e0af400a8535271e225c23a86cd13b223bc4d64167813e0af4083811902d2059c2aa8b2911e22514559817b16862234198417b8232027c15e816902ce155447889451652041c56094f115b105a6087943d094606749ca94cb03420c84057816902e24dfc029869b1145059e00a8107171e14c45a2809f057a00541a883e50c161bf4241905f11de2d6a08cc2c9020f027c15e81190aaa14fc3f88471165205ec4788945150e041c0b38a99151e12d45484167a6ae059a0d8d44f15e1041e251810682f7027c15e81190a7e1fc42388b2902f62a5c4a68a9e82f74d5c1084049813e0af40c1943d033a4e5489783c5064e111c0244119813e0af40d6827f0a02005404f82bd02322a7455e8aef02f6182c2418531110a47220d6c01507c90686a8d8177240a02bc4434197802a2d145c5938316b505a62a1810f09464e545df893b104205e409d80b0827f113c9384139989a04e480883f91fc904e61fe956282630054a9d4119802a5462076c01515c1027e04f802105fa134c14688b48043005404f938901da))) (q (q (ReplayFast.packedGroup 6 0xaee15d843d068a0bf215dc34106960d72157c55f07120da415d860705920d9c1578c3686e70ecc18dc1a9144502fe05f804a85cb11e40d4831a815702ac127428781ea029c70891d31b05065e3d68250825306040548c230a0900862838527004204a42a18545032e11fc16984790a4e06b421e82e5069a0dcc14342d3a2ae05920cbc527035a0084094854502ce043430681968253195c0b282d28043149c2488129087a059401085450cad00862938491025210f40b2838f0042455a1c7c47910f20d72094c52704da04a40b3865705a70d74a6e82d30a8211e2094c47f126612742a1854106ba04a4a6e8478850f149c0d6868527b24b5a13dcdcb04f60a1c6aa438b8d4a46ea1c2ca2301ea2a3a1bdc53b242e1e5a10bc247042e092a1b2c1e911290d867d1863d1f490d26305860915fd0a9620e82a480c7018c220431d863a24a2198c1511c710c7642b8045277507ae0f58a4b0c7a18fc81e43178ba21612176d1cb0ae50b9621e849d05ca137215bc60b056e1b0a169c43d06ba540424e42afa10e0dea14ec3bd083907ce29a81f2851b17fc22f428787e2357a142cf252ada356c699427b87fa336a139c1dd236d09ae80091af2051094e129886f1dc1094e43781099f8e056474240e9982603a40849550847b1424921423b9eb63d8c26b8e6c846f3f242fa8fb8846b19044f042278f1a2b9a112c6af07761ad2104c2530411088e76088db1cb908262398d1b02a639720fec57d219107ce30488bc83d7410481f86412049074e2859200836724fc3f8419987be4b1c2ef8598828314fc04f864c822b155c472410b86ae10e207fc3550ae9037e402871710160604299875f08460652067c6e909f9031ea368c3f03e5008e011836d0dd24dd49b9915b0222031c11f823d01be033c29e88d1255e15cc085811501fe1794a4341158cd20c948f68cc2821714441918321292607ac07f939b08a2099c8f7805281ff0c8c92e82310b2616ec2d78b7f0d6609cc86b8178819f08f405c8617019e018407f811502163f4a08ace0301a236ea085c2051e7103fe74b8ec5040a3ba2067c0b90c2e170c03088292536374c0678d1e81bf456c37486af0d6a435c17c817c818f04441b6937506460c848ad86e926e6008c063853d11a24abc2b988a70a2203fc12892d101be511419291ed1a4503fe85290a323ce19bc3598d231bc22efca49808e81bf4b448bb931d23ee2dfa063c6e90c2e210c2e1805980c25682011c36d08861b9c942823f03664d5418681cd0a7a044430b8061189d0046025802904ea088402c81610022008c0b2835101fe112c305929105fa32d404f8199057a1fec3ee94cf0aca20843c7861708b6037c0638ec481ff0164011816102ca00440e38e9105c6037c07f9291033903fe2a48cb501fe05041a440df8a9a185c74b402380b205840088023021604540d5860b01be13eca6a86e50875037e30583510356074c06880df014e13fc37287090661074e3058351103a42dc39e87db0ff6533c89486c320f2082418e8659284213fc1de84cd01e21cea08ac1150ace112c21a860b2166028417181c70e76316c078861708ae482a08accb50282027c15e860b022a06643fd87dd299e25fc410878f03a504560e383490e76123408a4141814202ac8598a1d08b6129c27b80f10c65042e011805902c200440a08549196a027c07f82bd0a9a185c0fe80a101a2036c06f80ab143a116c08581c71bbe34b47928191288907f608a81c703a74a9c22d4115a95e04520a0c02302621a0207fc09f0a8a0af490580ff02822282011c05902c200440e981ab0dca07f4305945703561b94011817506a208243fd873d041a12dc27f80a7044e0c5c99f420da9aa09ba104c3510d8641e429882ec83fb10cc9f883e50c1605d49fd935f0869074e02c81ab02c200440c181750a92482483986ed013e153430b85090a0e1a8c34b82bd18c6313a0e8d1790c46154c305835101a220043248317287501660e8801102c206ac1c786e5029e0e6c13782210306182c02c817529aa120202cc221029e0e6c03981b502620bc4a578c5b1a4e093ca3f90b300b211446ec80d91e490746008816102ca06d409883fe838b1a742074199919e111a0bac36d06aa098466382a282c30e4401fc1ab005100460088391071606ac0cc836d06120f141a882af004600b40e281d103a654fc22980090b020b4c181830d04d614ac146833d0e9e18a2008c011007e06ac1c7953f02c249e40ba9239253e4a640e2860b0a9a0d8423594f7073a0a1c3308d0b01fa082472641758c160e120b0c03f0356004455a838f253e48e40b0820d156a333c91c929f253200b41c2852d03fa05d4ac68235058d0836a9f923925322ad40e2820d03fa1a44164420d956a333ca9f9239253e461c016823d2b1a08d441482c7252205d41f2403f807e066630583c4807f004422982af24f248e494f9299156a00b40fe958d046a00fc7e98e5304f6410a01fcccf071e05841638175051900460e2836d0b7200441e2860b06a2333c01f82d319a612d429886c30ff61cf41128223014208341b28a1c807f00441e285b924ee00b40e2860b199e0d449fd87f30ff6415c39e822504461d8c050820d0a4a235c22e8b7f0a5611c484d861d26a20a14372938a802316e41aa802d038a059400880a127d2) (ReplayFast.packedGroup 6 0xfe407643a387ee03b2037c06f01d90e661fa80ec87170fcc076432987e203b218fc3ef01d90c5e1f680ec862b0fac07642f187b203b2157c3fd01d905d60ba8ffc80c7294c03140e981ce03a214ac4571dc1098e0d488348333002c0cc404986ee01220bdc37702f509662ec843a84370c9c32341dd8b62162a0dfc559043506b600283a2821b14fc8e380371005041e11e94c8804316c462440158e92460a005c00b11261e7437180210d0a27c495791dd05da24fc03490e30f521aaa005c0210ab21dd43428295021a1ed4251810717a607742a0800b160e196400a810d094607742a080210d0a15643da810700162c1c0df91c8802b005418b400b83ba1dd40838bd3021a156400581ac83bb1dd40838bd304b200a401084830932077475f4107852a00a408680210eea041c280885f0576195c2a583810ed2416c2e94259852a00a408681ab09461a142ac87b500421dd435486a504b2041c280885f02de0aec32b84cd0dea0abc023862484b304342518775005206ac35286a90ab21a142748aa70f6a2f4c01481ab0946096424d8483239a437476b86e1046a15f42c390d51db20e2c3084259805252ec2418912821b0a540108775021a2f4c0da8549062a12920eec2f10acd06b601480c9017e09646e4410d852a00a40108775020e067430c84a4804307743ba810d0052098c0b292290a8a00840d781ad0acd0c5e0ce853929450a563ba801a821b07743ba8263021a0a52169c66b19010aa62108fbc85431ed42518b92852b0b4c01442739d2e3aa418b8eee84c700a432b82fc83bb156434286e3109e09cc49781dd052a15bc1e2846904c50a5634286e304e624bc0ee95b1092d09ce37195b10eea224c12a8703063e0ca4449879d109e1b8c2ac827305520a8433586a7010a1b647cc8bb9069109ce381831f06521e743718685052a526413986b2852b1b8c14a86ab03ba4a0a1c3c4a3154e1ed409b8486866706a416ec609145d0b2e33f892483bf1b9401f41759d02135c81540d381a639720a4c18b129d047e4c9899913164e3c4c840599aaa058c7dc402380460e6402c811f083a09ec2498c12823f1ba4073910500d21acc18682dc80b31ba435a830d06060c240ba8148804707741c38023023e456c20886730d321ba4acb915b21ae1a8423881df00b20d542c840598d42435c1cc80e70cb6049c01e92d10c2e01644d195a112c626644c59363131d077e1cc85e901ce4a4c1b584fd233e297c968865b0c2e01644d195a10cf2258a02cc61700b2121208fc5f10d421a640ba81df0d1a0b2c3a480e7023e0d54a1141df82ea1ba40a48147159214ec3b88411161105d64f4810b028d008e011830d06060c24353814913d211f20a4c123029214ec61d4023870e1ba4246836d264a02e43579275073207742f780e702ea456c8f2937508160c8430b82ed08fe00149688c5705aa43f401189a3073e4a6c1eb8dbc80470db49b69325004505d6374848d06da4c9423e849101760e1c374848d06da4c9423e84910246185c3fb86af0aaa49d400292d1231e0ccc0ef817521fa147428785210fcd12463b8840b12190cce2f785f103d2543487782d51256048c25f83330b4a17fc90e447d8e9211f2246c6e92a5d0bb62aa82ec88ff1ba48f2927506da4dcc9ba936d0172185c52f82bd06420c8c3cb82310a26180c8cb823f05aa11fc011c023090b185c1a482111052362a23fc9a32b4240cc4cc8675131d11f607381470216214408f43d78c46266203ac07501d90dce53486230aa6159c8ad849301da11c41b9935110121bdc32a83d708da13e436689e688e711f4076437386ae1ba496589ec85cb0b9415b81ad05cb0594239837302ca11cc95382e488e70c1c110824f2706108a214c4a90d1e4494114842913990d867c9847306c111e62bc87f088e73e4c31f86411f5511ae2f3806b0aaa4322031c06316a90e6e8a9839b12f9117e3118627135d116e1f0929502fa42ba228c17f0296159a120c4bb08a2090222bce8502ae358a138c2711d6910865e28d58827304e421080ec88a71214076445182aa056c68344479d6e3ad43208eb0888300b4873926b088a1f8221ec3d701d910ee20590fe8873068c20fc165036901e603c80ec84f7107c13d80ec886b01a49104433aabe03b21d8c3b101d906b6110920926d6043404f85030052093c050801b16d6012c30681ac86a308841a8820f005202ac0d584330fbe1b9424087370ea609ba15bc2b7009600441b687aa856f088421a848119a612941a88531056e22641374435a3f6413a219c3570866083c00892ce886706ac305835101560d5c3ef873d0ff61b0c27a92cf0dca004439c826e8157028485980aa88470044721804a881f47ec00842719d6218fc75c40ed81da09c20eac68d04c21acc0ea955723e10ffe181868d176a1aca1f2c0a929e90e76a83950e81db25fc77386e901d909c656783e515c62a544bf80ed07fe28b4138835f07390ffe59480ec87cb2a544bf879e878b1424ad243b38aaa1d921cfc39f181226021c4c58d13090d9e289857285e30d9c17982f108790d9e1b382ef07110e76561897f068e213c8268ae2873706944b0438f879e2c4c1e64375930625844bd88f712f10da64de89c712d623dc4d9435d86ea4cea1a0c08b0126017c20c42fd82ca00a2164c6e504dd)) (q (ReplayFast.packedGroup 6 0x83c481447d9a7e0c7c7be447b9f2e3df418b8f8488d31c1404044578aaa562221dc6a101a510de4ad9018884337fc6e184d71be51006354827a832728840c98a8a87fb37c46f983171bf10fe605a931e87ef36d41facda7062e36b21f9c09f057902ce10a80b287e3188c58e43ef8dc607021f2c20b008a242a1d8c43d1aa90eae23a898086ef520c6e243758aaa1f821a5c01305721de20d8c5550a7615cc25193bb099216ec352869708a22ec40d84341868204e2141d2772436033485f423380ee01d41c641b1879e47dc5df845082e714fc04f92af0579041e03c871081fb2a644c18a8502e62b4c25281b113ea0874518826301fa2bc4083882483632a144c1817315a60f0c3b39057094a08cc37181b0846705cc5698983035e053c12e8a85094a22bc1e180930ece1db482b870b0362485446f8ae483670d54183859082e732e425286e9150a05cc563810b14622a649fd87fb0e7a260c053881d09fa2ae20b9c4a50dd22a144c182ad02e62bc43aa84431622002c518868315da4fec3fd878b07ca2b9446f8077233610f48068d5723da52ac049946d061a210a0b9d4d5130505c682d93c0820f1294173884f158d03f63cf8a9881f718dc3e685ec81e713bc20681b2816b0c3402ac0fb01e601540b88305016a00ec07e83cd07a214f42c0857d26aa0f8c0f18695046503f6079805502e205cc5c491f5057a034c34f80fc816b01540b9828301e602d402a8173020e3b9a11ac93f255d041e35286e3126a28c4569946115e103ee02a80f31dce1b8c0b9817100aa02d40798375010e0c1418580fb057a01b41a582df0706041c3b39057150e1a9434f80d306ee102463484cd1151041e3b4905b09262344083869f01a6222c76e9221046a4fea1a5c30b060a25f45158ab315820d2c33b8ad111a2237c34f890915b10dfe4be8a2b10f22b421bbc97b145253745624185830e06141bf437580aa0dd420b91fc86eb03cc02a81710d521a841ba8573127e47cc11943758aaa563c119c0d30579082e76e8ecf062e3b22094c509127e4aa438c40fd8d3623d207dc0fb0aaa078c5ea840d047903ee2aa85770ae61034a2840f3816a03ec07980fd145628bc16f8535060a28a4199835f0b9903f605a896101f703ec04380f3016a01540b983fb01fa082c094853b050648ec2bb823d111d04a60508129057a1e1400582488253098c0d4812906162aca094c54f094204a2105c0f307f6082c15e837504c61284119437584160af407983fb01f6021c02a81730a760dd426584c9247645ca1bac49f0465082e05a897d068a082a1b3c555247610241bb40fd82e2015407d80fd0812021c91d823d0e320af405a80f307f60d9c182830b23ba0dd41244367815211dc6d840fd80aa05cc07e8263050714ec1f742338a6e06044be84250a9e23ca07ec23302e603f41d5830b1af625e44be84af016a03cc1fd843706ce239c3fc874d05060c144bd43ab87f203f607983fb02e606a405480fc86ef08f427540fd86162acc07e8d7a846705cc1f8420b92fa0b7c0058403049103ee079817301f6017c047803b006a082c1fd823304c60ec41f8423381f6017c047803b00aa05cc29d83ab177d082e07d805f011e0154105853b177e128c8fa420b816a03cc07d8a3100be023c01a803b12c20fd451740fb81e602d402a817102e603ec1198377036e0fcc1fb83fd146228bc1d882f903c6082c15e43fd87f6098c1d883fd0152369a1fece3b07f303f4185897887ef0fdc1fc83fb0762098e131898287f726040d48ad087f338f40c58da887ef3f9451883b1145d078e2aa81e287e703cc1bb80b5046605cc0db83f312c228bc51883f58762369c068908b1be10fce2e7831707e34a8c6d3437780aa05cc29d837707df13241d5c4cd0a221a942b9437780aa14ec07980b502e205cc01d838f1946439c8fc82bb057a14442b9830506164d5434f8bbb02ea09241ba823b03f629fc0d48a2086eb25e44bd83ab12f903ee079805502e608f407d834d80760aec1e640fb80aa08f40b9921f00aa15dc05a80fb0d4a0d3207dc30b05be0c1407d836786ce06a44bc866113050d9e5138661146103ee1b480fb14550d368019017062a3faa15dc53b2a15078e2758509269e4aba0bdc555047a078c0d941418a160d9a079c055016a05cc15d80f305be0c14185817a81e70aec07980550a7a02d40b8817305be4d54182830b069a2e240a0434da1160af48fa843d1b5a03446f942bb80aa14f405a82df12fa25841a2840326aa0922131c1a915a5082e6548fd881e7015405a817305be0c1418580f32b4605ee29e93550926041c0a0c24901f628ac513834d080503ee0d48ad3158223dc55940f386160c1405a805502e60b7c0798493020e0dd2079d5a3016b01540b88173043a471c01a809f016a050415e821929b24d3a05ac05502e6471c01a821d02e2027c61a8141057a023c9a7840d11c50156182830d003602d402a8480816b00a40bd80a3a4120b9202ac02906ee195c2ae8165057606740148165036a09d416f802900da097c1c1876d0e661da482d87170ece0d7c02a82632916310441b875d0bee03ec07980a3016a082a1f4c6a503550ee61f483b887b70fa41ed408387d2020a076c40101d901c603880ec87db17ac07643eb87f603b203bc07701d90f6623d80ec87af) (ReplayFast.packedGroup 6 0x67204ac1b50146067404a820f0441025618384228037006c01fc03f02ce1baa025d0e90bd9006e025801b094e067200dc01b012a012c0b2803f057a06d4240886d0591012e0d1819d05ca02540d1819d05ca00fc00d82bd09020b24a4e886d01fa334c0da401b829e012c0ce8bd7087205941108287014e04c40c6801a8097002c137803f0dd6088415b860b036a06ec0ad84810f5e012a0adc00b0419025618c8011815e103c04a801101261ba46b4413b834e343a057c40f0216095c1b6840f256a42c401e853f0eaa0d5c0c180af264a234425891612aca30d44ef851505120b32057c6e9081d0296065861700c221bc67540958ce6103a008c15b00220fcc2a4807304e90046008807302b609d2008c01102b601b40f982910ace37742a2836b014a247414981c68023056c0088499026201b40708c3504c100460ad83571bba02bc0b090d500d2004409d809500da08cc2a5829c812b0d5c0b080af1bba004409d90d500d2019c0ad806d0466103ca5d83bd012a1a8c1524291892214b2008c15b00210586057815b052200440b0429182b603142968491123a0db41b7862e82c302bc6ee90b302b6058411983e929760494130d14d00da1162057d0b3015e0d5c3d9806d059d056e0ad867306e5056e8ad8075092601cc29f83570692185c9f08dfb01aa3b7a062c0c51d82056c72e41f387e60c043f741bb836a04c40554167895200a4172816502ce1524005801b091e06d41a382ef07061da482d82210c161afc32e865f0376051c2b1825d1cad06ee1c1876d0fba1b1c15686871dca4ca42e5861f0ab504ee8598ddd0f6602bc0739163003204ec1f9418989561c6208ed29323f2192a074c3fb145d033e85183608183142c5d540a585fa413c172405186a64b9c3fd87dd0f161fcc3c890570c1214dc0c0842508ea188c2a981f3212e06ec961869326061d84321846d014a0c5c26a805101821df41ed406381d225ec01480cf0dd215dc2388be103122604965833f134645d4031411186061ba41aa866d04c2136c08e86b5247a0a8a031c0b90c2e018c6db40cf81d225ec06780290dd20a442b0939b134604440c480b91de2062c6df4111852200a437489a3019e15849cd865922b611c418189810a6e044493a883b0d7a3ce47e9820513150a46067818902462574088c0290dd2268c30b8e52819f033c4bd80e98aba00a4374811113e2261407483950ace0c34088855d00521ba44f8898501d20e542b3856125b215dc1488c13082605fa148c0290dd2044429d92d9256215744f8898501d20e542b382910a22246c30b89a30aee0ab41bd9597004619940be85c30d661b7c6278972872b2624436897881d300a495885110a760c240749222822303f401486e902220d54184839506da15744c0857708e2117c58041118abe0c34014915b095e0ab437489810aca268c30b81110af2262c956898c8af315d42e185ef018e56822bac651189e31442be946c8acb4b6c0144561861a00a48ad86e90d6a1abc17c817f02fa008c453455f831212bc0918967017235ec0c4839e8abb260444c855d12f24ab44ba455d81fa2f840144049a71201222acc623201d112e816958f200d0e3612e8f9685cb00a432b801105c90c4e1cd856685cb00a40b38bd2838f071c782424f887a401a0d3c8db1a91046e21e8f8481d349dc08d8355034e093c609956901d245043628028849f0a9c4248450834f49dc01481a718261ba4acd41a7a4ee19b415340cf819e00a208dc11b00521d544c4411b80524e242b38029256a046c3aa835501fa27a437492cb06120af44bd8395034e0db422f40ff81fe25f400893890ace25cc179853f068e4d54201898883bf1654a2740ff80224e242b381af15a20d6494b80a10a7e4d543c28ad8802300a41c682e5071a0bf4014824f0022455c0ef80ff04de0db41899166802300a48ab8011007e0c4c164438d85fa00a490482b722ad071e1c6844b038e14b22a6c58907bd152e354803e8a87185c4d188ab023d12f62228045097a55522a0d0131fce0c547ff41c18baa17cc8f391e9039a0702001c70700050f8e8fa83e30afa11e229acd1b1d920c7c767434b8ba20d2a299cfdf1ab20c7c7fa447d88fa3e12295c4df258d098e1318a30875315b44a041c1875207048d34527989212f4216c57d085a003c86e4525868e4132290c3bb0541147630b80612069142e65d82af19951416034916b0295140e6b0838b1ffd14061ec9340832b065429980fc89ff1bfc01241b18aaa06c44f884a302de2f5227dd0271ffe0e646b044f98aaa46b437a871889ef358427acfe707d6409a26ecd611fce0c7c7ff44cd87ae3f9a264d0e3097f1a742744107834a0bcc083442d8afe0f1c21644bba05a0abc80d44b79fde406c1eb8d68896b04f4346893e895306740148b7b094f4a44110435180221582098c22100220d44008820f033902ae11081310156182c6cf40ab814e02ac0ce4131844209b413a91870c1d012e136804b1856129a025c26d06d612a4008804b0b3652f40988f048953088430b820f21660672253c22103561b9425380110c1e09d2253c26f0c560882252cdb31dad127630589e68937279c2a4837308fe188c4a884832136276a248c0110dfa00a2107c0a7041d12362418950890f111425e447f93f61524ad78566841f)))) (q (q (q (ReplayFast.packedGroup 6 0x486c00d43c994b2006a0a0c14100350f1647c801a85db0bb400d43bd878a006a1c7c38f00350ece471801a863b0c7400d43a18766006a1ced29d00350e565e3801a8333066400d439397c2006a085c10b00350dee23c801a847b08f400d43738b06006a0e9c1d3003506860d0801a83c3078400d421d843a006a1b7c4b100350dae46f801a86bb166400d4351a3ba006a19dc94700350ce6478801a8427084c00d4335980a006a197c77100350c66427801a86272c4400d4307921a006a180c8f500350bf6520801a85df234400d42e590ae006a16ed2b500350b5e591801a85ab565c00d42d3a712006a167d37500350b363f8801a85934a5c00d42b7a162006a156d2af00350a964f8801a85471e5c00d429da3ca006a149d1c700350a468f4801a851b42ec00d4289a2b6006a143c443003509f6860801a84eb155400d426f8a76006a130c55700350936249801a848f1b8c00d42338aee006a118c573003508862b8801a843715bc00d420f8ada006a106c56b0035080e29f801a83e714f400d41db9efa0fac69f41c786ba006a0ddc01b0bc214f443d828d003906ae24d8cf6833f006c2aa87710d3a0a820c4c62308fd057691083608207006c29e85d5234215a431a40f5803614f42ea81da81871ba400d40af9022006a052c57d07a102069aa801a80ff3b7c0ae8d60805b006c28a850d0ae6147c19d851b079200b403f93e101021adc052408180360cbc28a850d0ae61aec19c86b90d6e3cac1238877049901fe00d80810a1a00b40cf85150676147c28d857307520f2435d83390d720cbc35b833527c230d4057807f04ba4f4412690a3018502be35d86b904ae24ac6378847040a31da040c01b065e145428685730a3e0cec28d83c9075200b403f825d0c2e0d2463c407f815e247201ec06312c500b607a803d0036145419d851f0a3614342b983a9016a0c140a783c90d761ae4186892b0d4a1a7c185810302de06240f9807f199a2eb40168c15102d00b6016851f0a2a143428d8c4317ee09f4658407f8d761adc60791ad175a053c666889b00fe17b43e982db102e009c040804d04ba314a0c4cccd175a081c40b41038036040c28a850d0ae61a7c19d851f0a360ea435c86bb12560c3405a8305005a2f540bb82bd031206ac6668bbb040e33220d5c01b0a2a0cec28f851b0a1a15cc1d486b90d7624ac01691ad27b5062600d85150a1a15cc19d851f0a360af41e486bb0d6e06246078c290d6e06ac66a41898d6e04ec069804507a606ac8518cd48207006c28a850d0ae61a7c352833b0a3e146c1d486b90d7624ac05a814f079200b40d884c709960af4202816f199a2eec6648c15194900f600d80f50a2a0cec28f851b0a1a15cc1d483c9005a1aec35c832f066a00f4a2b86e91256040c206841328d2131c0b6869709d60b5c15e8ccd046e06ec0f983a106fd040e00d86b90d7624ac28a850d0ae60cbc19a817d02fe040c0e38697174e08c40c480690405071e0be86b90d7624ac01694570d62435c69188e103e506265d385e7046100f600d80f50a2a0cec28f851b0a1a15cc1d483c9005a1aec35c832f066a1ba4495818902fa05fc07381c700d24414358803d05a607a4426820387ba0b540a6403d8d721aec495802d0d6e049c337803d0afa432461e92d1235a097469184850a85071e0bf817d01ce04ec5d380450546049a0c4c01b0a2a0cec28f851b0a1a15cc1d486b90d7624ac07a83c9081a104c0c481c7199a205c6528c97190e23840dd85aa83e728ec4c688791615071e00d85150a1a15cc37486b90d6e19bc8518cd5199a321c0dd8c290d6e06ae0d58a208377081440b41ab87e2069e0d489728313006c28a850d0ae61ba401683350a36086c151816d0d2e13ac15e8ccd046e034c5dd8205144225cc0d4837e81eb006c28a833b0a3e146c286857307520f24016833501ea062420681a704360a8c01b81bb017613ac15e86e90d2e06aa0ddc02d066a19b415141b585ba068c4d141a78036145419d851f0a3614342b983a90312104c07a802d066a520ca1b8297098e52b20c4cbad0036147c19d851b0a2a14342b983c90ace03d4614818917fa09b41d4881702ae058c0138c0d190e0a5c66c85a90d52333410381cb0e421f3c0d38ce318c1069e2e485ec831330a40ae8bac81eb006c0c4851f0676146c28a850d0ae60f242b381a70c2e334444082dd034603d45f741a78a2a143419d851b073a048c2fd839f00c22f220c4c01b0a3e0cec28d85150a1a15cc1e485670312069c0a586a517fa132c4ae41a786761454286851b024617ec4d18cd08313006c28a850d0ae61ba428f833b0a360f241d4840d0826069c5fe812329be131c07381890d2e0af40d5c31301a5069e078946912b9067697b801a831b06bc25c41679652006a0b2c48b1505058621b901b0d3e2e5a0adc47308a6260209dc41d08650316062813a826319f400d40bfa9221aa4014cf0508de07dc1018d2e8037006c01440bd887a39ea055cd3f07163e12053c0470cb604e2051c4a30dea236204ac005241900fe8d68a188037006c2a4803f026200fc0d586e5007e0c3405183930646025405380bd017e4adc85190ab0155029e13791790441028e01f836d019202fc065857b1bd5025620f82e5036a006c04a80a306a214a2051c095003614b40da820f056e) (ReplayFast.packedGroup 6 0x95c2c8836d211d04de06d8148825314cc1c583d71fb103ee01583d504ea07cc19c800f09462efc20f830700ae0a62025c06312c1003e01880c30062003c4a2802b07aa04dc20e84ef269e127c34e817901e204a410e804b056603ec17a89c6825304dc01583d500624d3c0bc803701e2003c277869d0416107428c817b0252002c02b8275029e130c136869d0ce2125c23882630492188c84b88090fba08b430287d50c860c5c7f4422da12e201438b847107aa5124050846307fa08b429882fb145508b6178909f062e0fb41588c1b1cee3d5c64983790e4e08b43ab41378062003c01583d5026e0a2c17b845703a615041ed808e85ef09d409b80310516002c124800f00560f5424b82f706660cf434e8b650c0a14044be4333806204dc13a849705ee002c124805b128a0d84302944909920cca1b0c50129aa2b0219ec00f066700ac1ea825d08f50bde0b683f885673f0c158c3171f6504de09b805b02da0ecc14980b1092d00c60188232851700ac1ea800f041605b40e2c6a3126a03f2007c0b5051606dc0f98275059a111402b8939007618e41e8931503ba071414c8179001e0064a92805d0016428c1589537043a097464c89910092262a158d26b2ad250ac128825528d50a6613a888709c612020e2c03b03890a2e0db825b83e609d410ac0c3046107160ee86390d6104067c58f870c763e2207dc04905c2267a025c21d05a6267402489b280630ab4017c1f3092d00ae0158031005e012c07d810103230a240e9845707b60ecc0c5c08f202504060e9845707b611d207dced508ae190476f408f93460ccc1bf404b806200bc015804b011e115c7f88fe11d96074c1ed83b3051211ac4d1408fa35e09d4018802f046608f425f404b84ea00c4017802b046608f402581c5011e106405a80fb02f2139c35885bd251903ee119845702da03cc07d86d3051209541b040fb82da03cc047923904ea0884287850d08ae08cc08082990516085419e836d0daa4a3412e80ce811f09d411084b508ae10640e983db016a023c27381d307b608f4211818b1f863c9c7af81f701f5062e80e8fbf172e3d7473f82b10c122c5207dc47908623a2c53e82b11ecd023e11e842308ae02d48088fc31e4e3d7c815902703ee0acc439404b806200bc0e9802b08ae0f6c11e83b3016a2514007808f26f2108ca7f803902f2012c27391af02b63c947df8f5d094a0ee2025c233047a09d4274869d1ff900c605a827500b6017c043805d083a25142848231006212447fe40319f723d6c25881ff14f900be05a8031011200d401c8037128a00bc7198f150526012c7dc91ad0bd23b046d1825b0316258c068908b1bd9012e7e191af1f7100be05a8031006e05e401a82930112251401c814f01f646b427391af03220bdc017804b1ebe0ee60fb8a3d056640aa13bc0c30d65012e76e818b1b6900be13b8205005e1c8c3ad804b07723a9422c8ee4877308140d38bf085ef0bdc1028e49197a38a217bce4f1c560acc0fb8a7c83230a4c6c88e211df606440c58e9283233c9c79681ff056628f207dc0391e3e00dc71f8ecf011200d44a280fb11a60bdc0c8818b1b590bde0fb8f5a832300dc01a8293144103ee05a8037006a0a4c044803900560f947fe83f51c7e3c7c0c5804b840a2882018c08f081a105c07d8ffd00563f640a780b502da3ee4047859f1c7e00c40c88f5b0b9207fc0258bcf1e3e17b43e787d1217a1d6c1dc84b32006494c13682f70566401c34b90048097167c025419182da023c09e80b51f7238fc2cf946d0b8215f49468f1f040a012c01740fb8056023c20b840d016a05e40c89275095e12ac07d8fb8895712ac04744af895e3f6c2d39008895f167c2ce8fdc81f73d6c7fe85c903fe39ec07d91488323023c2068417095e3ff420680b5095606447dc820514fa12c64768e7a895f103478f44ab832233c2015c27500560a345de923a805700ec01585bf05ae0dea015c1dd095200ec05a802b1e423c4c2558945001e023c443805d1cca3be40ff927e895712a40ee802b1e42104c22b8f231e4900ae01584a9016a3ee2015c1dd095200ec0a78ffd095638fc0b6841d1cf608f4209923b027e18e402e8dad200600ac7ad44ab895207747fe803b016a03c498e841308ae3fd43208ffe895300ec02f88ac894f2e7421c8b688933457c31f863d204d124e1a2867689231a74277400f800e003c047448f862e40b2242c9990f3e262a15dc26f057603040038916890307cc0c3908c88eb11d423cc483130111de1b1933e88e725849fd87ff0df625f4a54898888df128c20743ab875611ae23b80e8805700ac158875888b30acc17b4457859a07cc30b44538d5208ca221d029202a0ca480044398b5e073435743a39f0a3e3418a8f7c822304447ef8fd906523f92088c1111fea0c5c8084111862a0e8c7fe401b8222006a024c049003507060e0801a87c70f8c00d4433a44a006a1d4c3a90035108e27c801a836306c400d436786ce006a094c129003505ce0b9801a83c7078c00d441fab4e006a079c0f3003508d611a801a85070a0c00d441d8e32006a15dc2bb00350d361a6801a881f487c00d437586ea006a1fdc4570035045608a801a87df0fbc00d43f188d6006a011c0230035086610c801a87d327a400d410d821a006a0bdc17b00350f7685f801a87b7)) (q (ReplayFast.packedGroup 6 0x1f5c8f7414186560c8c1674115836602d413b400d853a06cc05a81cd001a4f0a068c3fd041603441fb40c980960a7400781b307e602d41438313022a52948ff884b05f207cc24b80b90c2e104c12b92390456018462782111b7636bc6d58d970cc641aa025c29d001e06cc1f980b501860a2402582870626045444c839323fe0be40f986b50ca2268c031858f0b7a313c4b1404b8512030c0d9800f07e602d4025845f06da0b3c9b6832302820bbc031862312e1012e064836d059e0c8c061936d051206cc00783f3016a0504177804a8283050424b95a30532229c84581f308c208c4334952b0b6a14445df90ab23f20942064c2290196030c00781b3130a0fcc4b8806305de032459091f5067908a600780cb018606cc4c283f312c2018c17791f504510a3e0308db683670c3406182a50366003c1474327974e1ad2152c30d064d06ce061830d053a10e40bf817d00460bc42f9403da05e13cc22f400f865203ec01583d5016a0a94061828907d2560c0078617036648e401e80610af100f605c8617069200f41088db6801f0ca400782a580560f5413a826f09460a948ed841f02da45ea007c00f06530c3419440af880a02ba194c25b02fa05fc1448023092d0c9e0bf802302f907362d781cd01861aba016c3270059025609c809504f50c761d882bc85c707cc11842cb8b12248c16542b983e60ab4061825c826704cc7ab42b180c23b7a155c24913610a3e35986b5258e0ac409d428d891e3fba138c17f00764c72112c3291d9d06de09c81b7022107763a089bd13220b8c4d941c584224f9a0dbc3d50055062e1d983f2821f021c0e9810e812311c404384d303a60244087c40921920c941ed409188e208cc11e809102da043c86681c508310246269847101a610cc45c80d3046610cc048410f882a0246061825d04e24594223408d844a08cc11e80c3011a159c0db834d149e056c087818a811b08cc11e803b03e60b341f182bd011a10cc0ee86a307920244145c3d9086d023611980c303e60b3415e803b07c60a2c1e3808d07e610f41ec8ff704f30fb40d3408d84660af4061823d0d96023417a805b18ba075c6ed843d07b210dc34f86971f6e3fec13c89ea851708cc061835107a2428c2218273845a0fcc0c4418d831a163211ac12f097228a4543881501f902de05b8292845f25c433a8968845310f42ac419f847e45b2020c041008a0a4a0a9c60b070904fe53f81af13c904de13a852081d72c8406580c3069d039606182ee812f030c1cb402184ea086a001c01d0042000c1c590128007000c00e85031ff10086001801d0a06357200ec00309f6007400184dc803b49a46b080031ffe36dc0108e45003a025c354829300fe3b7c0bf8136812f16c4018c2a3051608c200ec003003a3ffa010ccd1199e008400ec2750039008625e8020803b10f415e4007808a03ac40191468007001c00183af09ed001e0018007003a404a003c0072b1e498c2388199014a1aa40618031018a25544ac935713f500c600385d90d3a40cc3548fc52b1e1a8c1558dfb09a6465412c95a104e603546b0401d875e13346b040078062563a001c003204e0074003800301ca333cac790e1000a55541ba8445051900760018ff10bb2498c73c958f09a6025c8ca8f59000e07cc0728ccf003a137c81985f30b663fcc78e864f03f20d2a00ec2750596109c11481cd0039001e00180e5012e333c0038497099a3f8a003c93104ea04fc1c78007000a43742e2857d079643dc18e40e599c2326c2d8828e814b05f435086a90469025e0018d531ad616c42ec809718160f3a04bc5b11766333cac790e1000a0f441ba8445033d000e0018d6080e3139403785e3258e04fc86e8005071d01be0f984450a55000e1bc80a500ea01bc03882af2026000c13a8cd1199e46547b0809701ca04fe2939110812f09d426982af2026334403c8ccf03e6111429184df09c240cc741834b02a6193c72291f72061000e0ec8f610b924a54498807b23363a0c2278dfb205e36dc11780970005039603f8e44814b0abc2f49013014a076462381d91ec24a54963893100f63a0c819844f1bf6004c27f8db6814b0abc8098cd1199e09d42208f29040e029413784a30a46111421683cf000e00142e240a5923246547b0813f1b6e09d42698cd1199e07cc222852309be13848198e830572004c396872f0e1e0b6c07280251c8a37ec02280a505550de62f484f486533b741948ed486c30d149ce421786e2085a19ec43d1be9094e3548252815702ac7c641e7a03635a41c590068373193c1a5412da3321a8435483a08007000c09681e6800706e4001431f863e3eba199c15f1c8d0c7e7d4863b1f610c5e6b4902d07d63fba18acf971a7e0e647c242fb8e92366a17bc1db1f2d069e51081a714fd0aee68d8edd07d63b22060cedd1a360e6476740958182025487040c185ee24c402b84a304ea09bc0608523085a0f3c624800505750bde88083cb036e0f342be8c0b04f504a629981291aa20c546aa42f58736501a178c00d04b90ace8008fe9063e358a112c3d91da90036006830d0186176c2ea908b02910036144830d0186175c11285db0baa161c24b941b03e605fc0be814108c200340a442258512030c1868299044a0ac68fb817e853300ec05a931d23ee229a145c1f3079508b631182488293) (ReplayFast.packedGroup 6 0x344c0df822d1f35029e05a8f72814b029407d91f502360af2052c4971f19024604882bd01f602942e18f8c814b03ec23a40918122134c8f9811a8123105c7c68091082a0f62048c475014a0ce41308090814b11c40ad83a301f647ca02ac139083200341ea802b00aa47045d4404382da014a00cc01902fa05dc16f9537016609ec02181388033091c13d81390032005c0528457019e0dea052c0690299006613d80690272221c00c80e702fe0b7c021c0431a320572021c00d048e04e4023827b235a038415580ed12e5007e021805302fa007c35486a70466104416a401f801a014c0be8305057a010c1c98249045a02a440486f70aa205dc089830b01e602940538937049a0f5400f80e8814b014c02180f3001a05f418282bd0726092411680a910121bdc2a880a507aa46b406540f3801a11c460183aa81970a14236824d084a03a2054c6d1289e2b02052c0430726014c09880ca8087014c0be830506160b7c0bb800d2a6e0294054804301e609ec09d824d12da0f4c2be85b717a2023c44440f3801a0af413184a12a6e0f548d690cb2442153c1ae8249045a03b4238824d01d21094297846d0f261bdc39a88090302513c51540ed850a120c1b480e3868e100a021ccc5008607f449b40a9857a014c0bb817d0d42499c2f78bd121922eec11d81f9199102961859537057a0294350926720da2eec66481f917d208ea052c3ed001a0e3201fc0a900a605f40bb80ed01c60fb4459803f057a3b7435087e301a500fe029817d060a029401f81e281db014c0be80ed01e6043c10c81b0821f014c0be8305057a0444354810f0465044650c91ad1d26034c76e82070d3e3482079c39300a605dc089817d0616499c66292ed21464572076c05302fa0c14185817701da02940f191ad253e2862076c05302fa0c141858177057a0fcca9b80ed049a03cc0878111143249d493786ab219604ea088c2c3235a034a087c40b087503ce34f80d3219247042be8cc5024103b611980a705d62ffa071c05302fa0c2c0bb82bb0a6a1aa435380a520da05cc16a9536815302a4068c2471dcd02ce029817d04ea08f45ea40a980a605f4036c00d05be0c1453f8a8707061d9c82b92ef1515014e0298089005e091c0368417246a1a7407982bd01a610dc0658091882e074c0449235082a03d413e846308c901b6017824700a602d40bc80f1010e00340a780b30ce21a5c03680fb0672093415e83f30a22151c86588b9297202441398249034e098c36488050e2e416c054848312fa0d1c29886c30c0a182c19a80a1032a288a054d011015249dc0b040a9a8de49dc79283b5040a08fc7e0409180a601b407d82bd049a024476a406d816602d400680d101da01b410183f305a61a343c3825d19e220b2036c02f048e02d40bc80f100da003408780a9145628bc07194a9146d038e0b88768815302a4a4583530e2e1da456881cf070102a624580a901c6063a087c9810bfa2582076c0b502f203c4036800d01da0fcc08789810bfa258a087c10f1632537451f410f9506124c51040ed805e091c006868d14fe2a1c47d8a8281a300bc123800d01a2069c16980eb8232047a068c0b3005e091c05a80d10bca031c34680ca81a300bc12380d101d6032e00683f3029e11d413980ca81d700bc1238053010e0d9c23a8191041e03ac169878681d711d4006822d0197032c1bf40d1816a003412e882c8167014c07980b502f200343589275057a0fcc06880eb081a470423a80b3172e069c53e8ee51cb60ad475f40eb881a043a068c23702ea034c5dd8205034d014e02983d5005647d2059c0b505b10236006808f05a604644d1405380a6125c07d800d057a00bc0a78247011a17a434e80d304e610f4148826a811b014c24b80fb07e6003415e808d01a609e40ba408d816a05e4017824700a6125c07d820f041a11c402b8671011a02cc61384450a46121c9b240b3875e125c07d83f3001a0af4238806d049210f484b88070f0209e4076408d8ce2091c1f9800d0416092413c909e80a700bc0a780530d3a0234088405382f60a2c15e402f805e08cc029824d082e02d477380b304c20a8c0b9800d034e03a430482130c5a1ad40f0831902864cbc335857481970e9407440b382e60034029823308e2093477382490166023c9a040b38466014c1268ee7001a05cc074897d02e602e40b9800d04ba02ca029c05323ea032612782bc805f003406881f304aa08cc064802f082e185c18f40c9801a01540bc823301a209bc287850d00a60af442580c905f2032c8d3940d0dae180435a816b0ca10346040800d04aa014c0a7823105fa03441398fb081a321bc77940c9801a09542d140b394923672029c02b055a0f545e0400d801a0a22025c475001f07cc110400d801e0fcc006824d073e02e430b828e801b003424b80c900a6428c00781b323ea422c02580b310de030c146900e816706cc00680b50b76030c35a404b8192428c00781b323ea003402583f3016a568c068803b078e49ac2dd923b04e247e4a9b85a52455014e029800f036600348fa80c900960fcc08e908b01a20ff401a8c1b022a1774075836d0166094208ec1b3053a00ec8fc800d016a422c08a85dd01860522029c00d092e07cc0d9800f019202d484580c3191a08c427e81410a2219445df8267023a016c0b68053081e))) (q (q (ReplayFast.packedGroup 6 0x16941928364804f00b401d802900aa024c20c83ad246e0efc0339413004d00ee014802100aa09741c882328043010c01d802d00520154049923701161f241df824b00b6070c01082bd0b46085ca2a4043805a00a4021805508320172035c4b915a90176014809280870154023804280ab09340494047882a024a021c0470086015412588d30bb60dc40f7405597da0f74289804d8672024a023c1f30b5a2f0c22e8bed0f96017412585f10522086a021c1c301e900a60168029007209340218419009a24aa021d277005100e6014802d0072352c021813b0b6617cc23e82f1027500e601480390087011c267926a807300a40168055008600e409d85b323be17cc178824a808700b401481c1027600e601c80b500864c7202ac00d04aa015423e402980fa00a2030c1d307b900a6041823300c200b4041801f0b621a74043818b06d617bc495802900d6023404481bb2ae643d4ac1800d057a020c0308087125600a4035802d003e16c409883c106d617bc34e808d011206ec63986a923c622ac1218245066e07a4351818b0b463404a5b877b026a0b1c256833f06b6112415380f11d66092413184a10122035406c8d3c812300342a3897d289e182c06f8a22811b07d4a1785a305790226035802d003e16c42f4833724ba181422a818b001a03844be83471d6608b4124864506c6165a014c0610d52003412e8028810f01840168083003e16c42f985db04661aa4333408380c200b40418087057a093415c847c810f018412683bb005a020c04f81c105660d74006822d0a69020e12685b10be6176c333824d0b6217cc2ed86a91031019e13f8067040a07fc77d4061805a018403ec05500d7003412e40679e4e07dc7af4061801a09ec126804184ba0c52016c02d00c20104033825d06720fc45dc406781ca00b2030c02d049a0a24016804104ba01841f8833880c346bc1268453005101360f984270ad203341ee4041805a09340e98282805b010401683e107be0014925402d84b600b201ec1f3042900b60208dcf007a00b412e82f6805700ac0494041807a465402091f527b5010615c803d232a2ee201ed1952b1e46bc2ec85f30b660ae405f402d8fc612a48ca927727b5009e93d8334804307cc166401f883604a200cc35506120752001c5e9029e015400180190042007c0c58139005a49dc7828d250b42009c020804d007901064c0808312c61c0416d87210fa6168401385ed0f7e172405680b91b2900b602a85e9003e04e40c58021000600b400691ad24ee0c647828207034e3e34320816508e500f679e80d701ba378c2e38d94803f007c02a802d0032101401e8021029e3d2c04c8f82803f01540168019080a00f40108003029e007c2ef84c1008218ec7c080991e89007e00c802d001a01841f990c900d200fc00f81a680c3000c30b8019005a0834123820f0bd20154202803d0042000c0a78c7300820184270808d007d018604687452772303a020cf7f01323d0a01ed1ad00d6179c8e08bd10fdd008602a8d3e8033000c02a84970041000e639805500320104010844d000600b40cc9195089e17a401e8ba319f601bc030804700fa491a030c055001a3c14692821f13162bf4582821d068e0c6c826403d80aa00640208021089a000c0168199232a113c0068c751b3a3cfc03782011f3e00f4023954513162bf458280db0a4900f60a7826d06161fb47b940219a7e0abc7c64019843217a402a802d00320c2c126818b001a47046a081a7191e4704185826d00aa053c7578d151d3e1fb4772401980aa01041df83c10bd20934601802d007a00648d6806b0bce0fc465390c903e610a43468a02803309340c58c030042006442d80610d620b6433780690b124322030c24d03160182010c24d0316300c0f986b3004201868828a55219500f602a8041005a17a41858305235a011c692803d1f4101362e4804d08d217b2020c5e903b6093409c403d861601542f4803d05ee011c7598d3f055e3e34227844d1b3a10fc06d898a807b0c14185824d180608640c581ad003100b604480550bd20c5413d824d027600340058087041e0104016830b269e1a94023816f1e0a349453d889101d6069a016c27b005a002c13a824d027611440be8ba7008a1ac4443868909c6061c291809b013a10ac26c86310b6e092c030803c808301542f4827b062a0934020817d174e0792020c0550bd204ec18a827b049a0224ac18275014649bc7828087001600340a7934f00ce43e4689857d09820f4c0208101182a34541168d44810f01542f4813b02e602441858047010d024602a85e9062a09ec1268326811301542f4827b0276022402384cf05ad02261f980879e0a01542f4831504f6093469f8207017207146ce4055810e11c404880a500aa001404481b707c211ea052c03b00ab021c23880b500864c740c5800d00aa069c7594055810e11c40488055016a02447cb8f73040a49dc7824087816a024400680a5030a021c0448f8d00a600b40538eb31f2e02a41f980b3026a069c5d4820505a23c140f886b1058e0a6c92940b381520fcc0488eb3016a00340598ba9034d02ce0548eb300a60294043800d029e435c3b58d13038e09cc7cd40a9814e029405a80431f1a09340068bd901520b4c08c81dc815302d40218bd901223acc0528087001a069c5d481ed018e) (ReplayFast.packedGroup 6 0x9d4288840f0296104c17d4017802e00ac11980470d46009413d404784ea14441e48cd71daa11d4a5c80471a35005e00b82750e92009c05d805504660094200814a80ab00ac022402584ea0dda00bc27506ee00ac00b805504ea051c3a48059004a27dc13d827519da051c1308511046610cc351826904ba007c77e8042804b083412680252af61aac16286b480b300ac00b8055008a106a02bc27501f1015613a874905f614d4aaa80c0802f00ac0228275002e0bec0158d1b1daa011e1c58ece802f09d4288804719ae532400b4047826211d40158ed5008b083477340419d12055c6b4402b80560834020824d0a39005e13a874919ae371400b80b68057009c13a82bd046600ac16f869f0d52011421b837704f500ae013804702b200ac12e8e708057009c023815f02c6056402a8475005608ca02ac2751c82356466b8e7c808f3ef4022c045090625f2022c261035e038c4c44041800a09d415e8041087a3ee2020c005004e09d415e815900820bec05e404184ea0af421e80588077001413a84e52b1e1aca015c275028e08342888377004209ec00f86a3074d009e4f7826113f612349ab89e6804b10448804021827e25ca00ec06b044e2a1c47d400788ea0a2412e8f8c800b00740028021000e09ea010c021001a001400e8007008100860038005003a008401280050186125c0f982ad01910086002801d000e008409d8497007609d410680c8804b0bd40604007816a024a002c02b000e00740498005004a009c12e894a804f095417b4025800a00ac00e809301860c5a002c02b000e00140618303008900160cc82df003a001c013802b0126011c01281d9252a0f7c24b83e1258e15f4227800507a24f1c1878c590591011e0ec80470a9a007a023d0e727b50096049929507be466c24b83e10afa00141e88057004a01841068295041208b461384868057001c013800d07e606641ef84970b12007c0d3806c804f001c00e82df0056011c1f9800d03320f7c013807b0b12007c1ec81a712e637dc050819314fd011e00e802b0272001c023805508fe126c8cd807b00b6181422a83d91bee4d044ac405b87b2457a02ac01d005604e402a85b7000e502c1ef4055800e00ac00e92952336126414a4047803a0254015d1f5000f0074023869f00aa001c185820f08e2015c06183d50056002c13a849700b60e1c03381a70576111449c805d02ee25b40934067843a019a003c04700aa11c434f80c307aa00ac005801d05be016c00382bb027e019e4c8899926ae262a003c497041e015c06183d5005609d401d844f088a018402e827509da0cec003820880c311fc4a98a0113ba154c311813f06c1017613a84e107520974639405b84ea0b2c00f849680ab09d4007801d07aa00ac04a404787aa00ac13a801d05c6009a021c4851321009e24b8094803b1a84354801d016a011cac787e30086009a023c6a10d5200745bb82ed057a011c0b9800d0466034c24b801f034d011e35086a9003a00340b982ed16ee02d418286a702de08cc1808497003e069c62b95550a69009e1de827517260e8200ec01d057a1aa42f4843d0895007604986a9003a125c3548026808b051c012403580fe3422018c025081a08ca009c621002500be744802f02aa056470e402f86623b1a012c013005e024c009c013003b079c25b801d097635a200ed58f04ea0cbc10d81f32201004e02b8e8900620c5c01a8cdd1ad240b41cc9007008a40ec24b8445089a113c8ca801d1b723d9410080130e521cbc39082db039200947978e0105ae0dd403d40459ad20e648038cdd00ae01c201ac031062e3a2440991f7008a0c5c02b8cdd1ad240e4816839900f2401c5d0801d0c7640dc45f849723363d9403784d3037240ea018c04707aa05a401882bd006a0eec81d40318b6209d4018404d801a126a023d0072b1e3a242ec80470b5e17ca023c4d3008e2e7481d4047a072193c8ca8f650696096440c4043892e05a40f982ad2b1d00d626b8e888013002401a810c8077060c22782c905260d6424382808053187417a82870052188c016c989034628da014c62313f5008666688cb1759007e010802d0052093401d804304f6007c12e9277017d010e016803b00520084126827b003e010c12e92772ab5010e12686a1025a466415e825d0b4500a601d8021005200b402180470bd2013402d805508e2017403081c107760d7431189cb12e20d1408389d7026e0c72030c0290076011c2f4804d0042016c0e08d6280bb25640ef847e80b701e44ac847f07b2077a02ac1c107760d746b181e70d5206246a482f30c46272a026c077004200ec12e8d3e808f00b40108046808700840168043008f00ec0204043808600ec0108029005a07cc1dd8047026e0af412e804d0bb6168c23e81470e92113c2228c8311fe5532023c03b04ba0084021802d008e01362f985b108f9011e23e85db05ae5532021c03b04ba008401680aa80770394014849b00f200840618d68804f07cc1564021805200840168027238a024c02a8419077e0eb40f9822106e60bf44378466804f00a4023805500c20084014804700aa040c013802d03e62fb4110823304c21a74a4182bd1b8a10841298906804f09d4014804c804300a4a5a8021004e09740148047012601541b681d304fa0f6c01a94b10b5a0b041f3923706ae)) (q (ReplayFast.packedGroup 6 0x51c74482bd1dce04bc0d18a288023000400680c306de00241848013024600141e28567002a185c008401580020034061836f00120c240098005078a159c181895d01ee125400a8f07046608c420b85090c2e292491c8153084636ec6cb81fb1b2500560098001001a002418480c306de257400283c50ace125403981230c2e054c01a40138002002400280c3072a004c3da841f0d36101417240138002128c061839504de0024184800506de00340118b0708de1a6c05740098002030c1518008802338740da8e52801300040618011009a0dbc006800900460052004c04d0296002400692410025005685784d128e90046008849705110046000803c80130004061800d00121a3413b86af087200442b383c500320ffc15086530cdd004600080c300121a3413b843906de00340088019012617cc2ec830702461c92008c00901861a3413b8011004600541de83fb235e1c9200ac0c300121a3413b840b05d9004627783a10816129a004c001018601340088009002a0004061836f0171005600080c306de185c1cf828e80270134061802e802300341bb804d02960004006874901860dbc00a801b017500261e280128003000400880c3001240da008c01d00020034130886f06da00a4010801100010086000801d0512030c004800d04c2145c28a8507004a0084437802906da0adc1ab932520e2001412693e12aca277c61a81968043008413a8001009a00942c6800d028e002474240258002007414480c3001209d4026800d0606042c27e802902120054199804712ba38da004c0250012098485282fd04ea000400680c3004e4b2c181839d09fa08fc4b9864b003e00541bb8450804f00040618275009a0024010800d028e163401382ef007602f2013c27504c2378400080250012428c0108063134602141179032804b000417e836d04c2429428b851505ba0d5c061810b20e20e5c94382388013000417e836d001200460088357012d002617e8001001a09d413080250012030c0138de1259613f4181839d064200540cf40278002030c13a804d003a068c010800d004e051c514812f1d11009e00080c3001a09d496584fd06060054379402584ea0004026801d02a2098401681a30042003401281471bc20afc51440258002030c026801d02be0c0c7e540098002007413a804d04c2068c004820d1446009c6f0868b21b60092013c009003a000402681a3041a288c130802d0042395433a8a2906061ab4012c60b1ca5008613a82bc803b0004022828880130a24000c27500020fcc1308009145628dc1b1944f101a1bec1a3904d003a289c1db81a6803b098413a800107e6002451b89610906188c62280fd0a621b345114009801225f4130898900025184a27880520b61f1432c80511302203437d8363068a09d41f9851106fa069c173801f074e25ea004c26100122b642418623002f426c549400983520d1482681a904c231aa003c05302f9000613a85070a22005c0008009003a00140038069028a10d48b590c90dba132ca64857d0b0e1014352861503d5001e00b8001001200740108027000e08340208ee6800f00146018006804309d42838511009e009426386a5006100760048001002e09d42838511003a47d4027840d177e0d0200ec0090002005c01382750a0a09d400e86b50d6208349638c0308ea0aa200ec241098a04e410694748013000400b802704ea141c28885d9235e563c20390c9098e01a435380c48003005c0138275000200743a480370055000600480010042005c01382750066052c22d90af2192432c2f786b080670024000802105ea009c13a82bd04c20b7c19682ff046a3972010c017004e09d40d08117020a051400e80c5000a0084106824d01fe3b9a010c359059209d400b81a1020a05140138117003a0314130851104661a7c1328007003e02c4010804304ba019477e401d80be022a000c009002e0fc40138275057a098400081a1020a0a5c0a280c523ea46bc027840d00be22e40de82d908ea39f40c6801c8003002400b802704ea0bd40008749065a02ec1bb814a8003000410482970445000613683f104ea47d48d7804f081a22e453a82331dca17043528edd230a3b0414f94ad1732443c6ed85a10bda1f3c3e687210c6e072c00080330265002600b802704ea015400482f50246015c104918523ea1034352823280af015400b827500d20162004c055004e141c02d819b0012052c10480050d4a0bbc02b4009802e017c004808a80b7015400b8275024a016686485890afa19ba02ac017004e09d402c8055024a45ac864922121960f842c4857d0b0e17bc3558613041a001c00f8bc309e20a540108ed50c7e3b7202ac017004e09d42838511033a066c1908055041203bc8fa840d00be02c40034055802e09d4288814719da4a5402b83a7049a007c1bb825d0042015202cc01707e2009c13a82f5024600ac3a48ced00d2441494a90c906ee15f42f781d70d562864106825d00ab3bf44b9402b84ea144c10491f5009e103402f80070f960f7200bc02b008a015400b802b004e09d415e80590466034c34f869d230a10641d6827b0a0e022ca4190af1006346412e844680b3005c0158275057a08cc069869d0449015600b802b04ea0af402a851101a63b5411986970d3a11d4a5c8224802f00ac0228016808f) (q (ReplayFast.packedGroup 4 0x522c078817f01f647d415e843d1da2429401c8a7e8027001436386230e2a1c7482b87ff212e1f1433886590d62479c770400f801600fc0688001001e002c0048ad9002a0d1c29c8339000a004c09e80fb091217e40bf4013857a4a5421e8ece801f034451b400b800e120c0078013002a002c0404015800e28dc43c8aea80270004007847f001207cc19c8081000a2b6400380750126517c545400f801214941bf8001000e0ce400489ef00ea29fc04983ed003e2ddc68e400b9dce083c76a4007801225f400780130ace001c0248974800f2584007898127821fcc82b88bb001e26049e087f90e9a0054003897905c2097c418839301f9001e00789810026159c1858007072604ac07e800b112e25da005c00b130a0604007898107de19c43d24013801e26049e087ff0df6004c0d2928912e5004e007898100320d1c9e087f30ffe415c37d801312d20d7c174837c80270c64009401982ce2624007894d1301005618c897a8027513c4b8400f802a004c4c4800f08e24d5c4ba400f8002003a00ac1f30101004e004897c801b003410e40118c46122c304933f0622445a001c42f068e4f0497f87ff0df628841e1856704ba000a004c001002200340048303028e030c00283c50ace3a241c4800101860dbc0048303001a00141e285670022) (ReplayFast.packedGroup 3 0x38009000a00440068001049202040f9837f000e0014008800d00120004124808103e603a40d480028003000400380090022003400586c7001e0ce4009827903bd004e003800900220034311800b002e28aa008c0070016002400882f5035e080c0408a9303a22b62007c007011e092423b800e80230004004847f0ace0ce424e850113dd00160088004801f2b640078ad08023004430b82b08023001c00082030102003419c81ab000e01d400680931a35003e008800680170004238804a800b003c002800906850016000800b001e1b1c00486230a4a0dfc19c80050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30126 : (runProg 6 (evenMask 217) (s30126,get4 s30126 0) p30126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 43] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h24 h39 h44 h56 h62 h64 h72 h79 h80 h84 h86 h103 h108 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R (R Z7778 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z999,(R Z4941 u84 84),Z999,Z999⟩,⟨Z1841,(R Z6234 u80 80),Z1841,Z1841⟩,⟨(R u113 Z2720 113),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z165,(R (R (R Z4192 u15 15) u79 79) u84 84),Z165,Z165⟩,⟨Z1329,(R (R (R Z5198 u15 15) u79 79) u84 84),Z1329,Z1329⟩,⟨(R u39 Z2039 39),Z6500,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z3029 124),(R (R Z7377 u44 44) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z488,Z4450,Z488,Z488⟩,⟨Z1445,(R (R Z5321 u84 84) u86 86),Z1445,Z1445⟩,⟨(R u45 Z2305 45),(R Z6736 u24 24),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3352,(R Z7500 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4775 u15 15) u72 72) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1630 u24 24) u64 64),Z5673,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6933 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3654,(R Z7648 u24 24),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3992 u72 72) u86 86),Z7808,(R u65 Z34 65)⟩,⟨(R Z1116 u24 24),(R (R (R Z5057 u15 15) u79 79) u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1870 u108 108),(R Z6310 u80 80),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2792 56),(R (R Z7208 u44 44) u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z247,(R (R Z4218 u15 15) u79 79),Z247,Z247⟩,⟨Z1354,(R (R Z5222 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u45 Z2084 45),(R (R Z6573 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3087 124),(R Z7412 u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z507,Z4536,Z507,Z507⟩,⟨(R u93 Z1485 93),(R Z5375 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R (R Z6792 u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3489,Z7533,Z3489,Z3489⟩⟩,⟨⟨Z722,(R (R Z4802 u72 72) u86 86),Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5978,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3716,(R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R Z7845 u64 64),(R u65 Z68 65)⟩,⟨Z1184,(R Z5078 u84 84),Z1184,Z1184⟩,⟨Z1949,Z6366,Z1949,Z1949⟩,⟨(R u56 Z2852 56),(R (R Z7265 u44 44) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4256 u84 84) u86 86),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1394,(R (R Z5247 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2179,Z6608,Z2179,Z2179⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R (R Z7437 u44 44) u80 80) u108 108),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z558,Z4652,Z558,Z558⟩,⟨(R u29 Z1501 29),(R Z5454 u86 86),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R Z6823 u24 24),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3534,(R Z7572 u24 24),Z3534,Z3534⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4842 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1751,Z6072,Z1751,Z1751⟩,⟨Z2575,(R Z7033 u64 64),Z2575,Z2575⟩,⟨Z3763,Z7708,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4144,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),Z5133,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R (R Z6424 u44 44) u108 108),Z1975,Z1975⟩,⟨(R u62 Z2965 62),(R (R Z7306 u64 64) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z371,(R Z4320 u86 86),Z371,Z371⟩,⟨Z1414,(R (R Z5272 u15 15) u79 79),Z1414,Z1414⟩,⟨Z2230,Z6656,Z2230,Z2230⟩,⟨Z3263,(R (R (R Z7470 u44 44) u80 80) u108 108),Z3263,Z3263⟩⟩,⟨⟨Z579,(R (R (R Z4751 u15 15) u72 72) u79 79),Z579,Z579⟩,⟨(R u29 Z1555 29),Z5588,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2457 u44 44),(R (R Z6864 u44 44) u108 108),(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3594,(R (R Z7613 u44 44) u108 108),Z3594,Z3594⟩⟩,⟨⟨Z945,Z4911,Z945,Z945⟩,⟨(R Z1813 u103 103),(R (R Z6144 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),Z7091,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3848,Z7742,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,Z7784,(R u65 Z21 65)⟩,⟨Z1009,(R Z4955 u86 86),Z1009,Z1009⟩,⟨Z1848,(R (R Z6265 u44 44) u108 108),Z1848,Z1848⟩,⟨(R u62 (R u56 Z2748 56) 62),(R Z7169 u64 64),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z182,(R (R Z4198 u15 15) u79 79),Z182,Z182⟩,⟨Z1336,(R (R (R Z5203 u15 15) u79 79) u84 84),Z1336,Z1336⟩,⟨Z2045,Z6510,Z2045,Z2045⟩,⟨(R u124 Z3033 124),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z495,Z4470,Z495,Z495⟩,⟨(R u124 Z1452 124),(R Z5342 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2314 109),Z6759,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3393,(R Z7507 u24 24),Z3393,Z3393⟩⟩,⟨⟨Z671,(R (R (R Z4783 u15 15) u72 72) u79 79),Z671,Z671⟩,⟨Z1641,Z5718,Z1641,Z1641⟩,⟨(R u113 Z2512 113),(R Z6938 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3674,(R Z7655 u24 24),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4008 u72 72),(R (R Z7819 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R Z1121 u24 24),(R (R Z5061 u15 15) u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1906 109),(R (R (R Z6324 u44 44) u80 80) u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u39 Z2804 39),(R (R Z7220 u44 44) u108 108),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z262,(R (R Z4227 u15 15) u79 79),Z262,Z262⟩,⟨Z1358,(R (R Z5226 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u109 Z2121 109),Z6580,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3096 124),(R Z7418 u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z511,Z4556,Z511,Z511⟩,⟨(R u93 Z1489 93),(R Z5383 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R (R Z6799 u44 44) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3500,(R (R Z7547 u44 44) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z791,(R (R Z4812 u72 72) u86 86),Z791,Z791⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6001 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),Z6995,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3722,(R (R Z7677 u24 24) u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4086,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1196,(R Z5088 u86 86),Z1196,Z1196⟩,⟨Z1957,Z6384,Z1957,Z1957⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z7276 u44 44) u108 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4266 u84 84),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1401,(R (R Z5252 u15 15) u79 79),Z1401,Z1401⟩,⟨(R Z2184 u108 108),(R (R Z6629 u44 44) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7446 u44 44) u80 80) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z562,Z4671,Z562,Z562⟩,⟨(R u29 Z1505 29),(R Z5467 u86 86),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),(R (R Z6832 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3543,(R Z7576 u24 24),Z3543,Z3543⟩⟩,⟨⟨Z906,(R Z4854 u72 72),Z906,Z906⟩,⟨Z1756,Z6084,Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R (R Z7070 u24 24) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3771,(R (R Z7716 u44 44) u108 108),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4155,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),Z5158,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1987 39),Z6434,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u124 Z2986 124),(R Z7319 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4332 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1419,(R (R Z5280 u15 15) u79 79),Z1419,Z1419⟩,⟨(R Z2236 u108 108),Z6668,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3309 124),(R Z7474 u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4756 u72 72),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u29 Z1568 29),Z5612,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R (R Z6868 u44 44) u64 64) u108 108),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3615,(R Z7622 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z979,(R (R Z4923 u15 15) u79 79),Z979,Z979⟩,⟨Z1818,Z6154,Z1818,Z1818⟩,⟨Z2628,(R Z7113 u24 24),Z2628,Z2628⟩,⟨Z3855,(R (R Z7750 u44 44) u108 108),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R (R Z7797 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u29 Z1051 29),Z4986,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1856,Z6278,Z1856,Z1856⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7190 u24 24) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4206 u15 15) u79 79),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1346,(R (R (R Z5210 u15 15) u79 79) u86 86),Z1346,Z1346⟩,⟨(R u56 Z2050 56),Z6540,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3042,(R Z7400 u80 80),Z3042,Z3042⟩⟩,⟨⟨Z499,Z4512,Z499,Z499⟩,⟨(R u29 Z1468 29),(R Z5351 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R Z6779 u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3433,(R (R Z7511 u24 24) u64 64),Z3433,Z3433⟩⟩,⟨⟨Z694,(R (R Z4788 u72 72) u84 84),Z694,Z694⟩,⟨Z1650,Z5738,Z1650,Z1650⟩,⟨(R u113 Z2516 113),(R (R Z6952 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3680,(R Z7662 u24 24),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4046 u72 72),(R (R Z7824 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R Z1170 u24 24),(R (R Z5066 u15 15) u79 79),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1936,(R Z6336 u80 80),Z1936,Z1936⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7233 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z291,(R (R Z4233 u15 15) u79 79),Z291,Z291⟩,⟨Z1368,(R (R Z5234 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2144,Z6592,Z2144,Z2144⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7426 u24 24) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z532,Z4596,Z532,Z532⟩,⟨(R u93 Z1493 93),(R Z5411 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6807,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3506,Z7552,Z3506,Z3506⟩⟩,⟨⟨Z795,(R Z4826 u72 72),Z795,Z795⟩,⟨Z1723,Z6008,Z1723,Z1723⟩,⟨(R u113 Z2551 113),(R (R Z7009 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3739,(R (R Z7684 u24 24) u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4122 u15 15) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1200,(R Z5097 u86 86),Z1200,Z1200⟩,⟨Z1966,(R Z6400 u64 64),Z1966,Z1966⟩,⟨(R u113 Z2921 113),Z7284,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z355,(R Z4278 u84 84),Z355,Z355⟩,⟨Z1406,(R (R Z5259 u15 15) u79 79),Z1406,Z1406⟩,⟨(R Z2188 u108 108),(R (R Z6636 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3237 u61 61),(R Z7457 u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z566,(R (R (R Z4734 u15 15) u72 72) u79 79),Z566,Z566⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5475 u86 86),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2394 45),(R (R Z6841 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3572,Z7582,Z3572,Z3572⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z4871 u72 72),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1762,Z6118,Z1762,Z1762⟩,⟨(R u49 Z2590 49),(R (R (R Z7075 u44 44) u80 80) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3797,Z7724,Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z156,Z4164,Z156,Z156⟩,⟨Z1311,Z5173,Z1311,Z1311⟩,⟨Z2030,(R Z6460 u24 24),Z2030,Z2030⟩,⟨Z2999,(R (R (R Z7336 u24 24) u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z459,(R Z4352 u86 86),Z459,Z459⟩,⟨Z1427,(R (R Z5297 u15 15) u79 79),Z1427,Z1427⟩,⟨(R Z2240 u108 108),Z6694,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3326,(R (R Z7482 u64 64) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z599,(R Z4767 u72 72),Z599,Z599⟩,⟨(R u93 Z1590 93),Z5646,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6880 u64 64),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3619,(R Z7635 u24 24),Z3619,Z3619⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4927 u15 15) u79 79),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1824,Z6180,Z1824,Z1824⟩,⟨(R u124 Z2668 124),(R (R Z7130 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3868,Z7754,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z3982 u15 15) u72 72) u79 79),(R (R Z7801 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u93 Z1088 93),Z5015,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1865 u108 108),(R (R Z6301 u24 24) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7198 u80 80),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4211 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1350,(R (R (R Z5215 u15 15) u79 79) u86 86),Z1350,Z1350⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6548,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3080 124),(R Z7407 u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z503,Z4526,Z503,Z503⟩,⟨(R u29 Z1475 29),(R Z5364 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2322 109),(R Z6785 u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3455,Z7517,Z3455,Z3455⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4798 u72 72) u84 84),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1657 u80 80),Z5956,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2521 113),(R Z6971 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3707,(R (R (R Z7668 u24 24) u44 44) u108 108),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4055 u15 15) u79 79),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u65 Z64 65)⟩,⟨Z1178,(R (R Z5073 u84 84) u86 86),Z1178,Z1178⟩,⟨Z1945,Z6352,Z1945,Z1945⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z7247 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R Z4250 u15 15) u79 79),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1380,(R (R Z5240 u15 15) u79 79),Z1380,Z1380⟩,⟨(R Z2159 u44 44),(R (R Z6601 u44 44) u108 108),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7430 u24 24) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z546,Z4604,Z546,Z546⟩,⟨(R u93 Z1497 93),(R Z5438 u86 86),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6813,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3528,(R Z7560 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4833 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,Z6040,Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3759,(R (R Z7698 u44 44) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4128 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),Z5118,(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z1971,Z6414,Z1971,Z1971⟩,⟨Z2946,(R Z7296 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z362,(R Z4294 u84 84),Z362,Z362⟩,⟨Z1410,(R (R Z5267 u15 15) u79 79),Z1410,Z1410⟩,⟨(R Z2210 u44 44),(R (R Z6644 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3258,(R Z7463 u80 80),Z3258,Z3258⟩⟩,⟨⟨Z571,(R Z4740 u72 72),Z571,Z571⟩,⟨(R u93 Z1532 93),(R Z5502 u86 86),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),(R (R Z6856 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3582,Z7592,Z3582,Z3582⟩⟩,⟨⟨(R Z934 u86 86),(R Z4897 u72 72),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u39 Z1771 39),Z6134,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2604 113),Z7084,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3826,(R (R Z7734 u44 44) u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z161,Z4187,Z161,Z161⟩,⟨Z1322,(R (R (R (R Z5193 u15 15) u79 79) u84 84) u86 86),Z1322,Z1322⟩,⟨(R u39 Z2035 39),(R Z6476 u24 24),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R Z3021 u60 60),Z7357,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z475,Z4426,Z475,Z475⟩,⟨(R Z1439 u60 60),(R (R Z5314 u84 84) u86 86),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2299 45),(R Z6716 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3337,Z7492,Z3337,Z3337⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z4771 u15 15) u72 72) u79 79),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1618,Z5658,Z1618,Z1618⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6902 u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3639,(R Z7641 u24 24),Z3639,Z3639⟩⟩,⟨⟨Z992,(R (R Z4932 u15 15) u79 79),Z992,Z992⟩,⟨Z1831,Z6202,Z1831,Z1831⟩,⟨(R u113 Z2708 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3876,Z7771,Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R (R Z7779 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z1003,(R Z4942 u84 84),Z1003,Z1003⟩,⟨(R Z1844 u44 44),Z6242,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2731,Z7158,Z2731,Z2731⟩⟩,⟨⟨Z166,(R (R (R Z4194 u15 15) u79 79) u86 86),Z166,Z166⟩,⟨Z1330,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1330,Z1330⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6502,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u124 Z3030 124),(R (R Z7378 u44 44) u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z489,Z4451,Z489,Z489⟩,⟨(R u124 Z1446 124),(R (R Z5322 u84 84) u86 86),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2310 45),Z6743,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3357,(R Z7501 u24 24),Z3357,Z3357⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4777 u15 15) u72 72) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5675,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z6934 u24 24) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3656,(R (R Z7651 u24 24) u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z35,(R Z3998 u72 72),(R Z7811 u64 64),Z35⟩,⟨(R Z1117 u24 24),(R (R (R Z5058 u15 15) u79 79) u86 86),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1871,(R Z6316 u80 80),Z1871,Z1871⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7210,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z249,(R (R Z4219 u15 15) u79 79),Z249,Z249⟩,⟨Z1355,(R (R Z5223 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u109 Z2110 109),(R (R Z6574 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3089 124),(R Z7415 u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z508,Z4550,Z508,Z508⟩,⟨(R u93 Z1486 93),(R Z5376 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6793,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3493,Z7534,Z3493,Z3493⟩⟩,⟨⟨Z788,(R (R Z4804 u72 72) u86 86),Z788,Z788⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5984 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z6985 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3718,(R Z7673 u24 24),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,(R Z7847 u64 64),(R u65 Z69 65)⟩,⟨Z1192,(R Z5079 u84 84),Z1192,Z1192⟩,⟨Z1950,Z6368,Z1950,Z1950⟩,⟨(R (R u56 Z2861 56) u64 64),Z7266,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4262 u84 84),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1395,(R (R Z5248 u15 15) u79 79),Z1395,Z1395⟩,⟨Z2180,Z6612,Z2180,Z2180⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z7438 u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z559 u79 79),Z4655,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1502 29),(R Z5457 u86 86),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),(R Z6824 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3536,(R Z7573 u24 24),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4844 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1752,(R (R Z6074 u44 44) u108 108),Z1752,Z1752⟩,⟨(R u49 Z2576 49),(R (R Z7061 u44 44) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3764,(R (R Z7712 u44 44) u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),Z5143,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6426,Z1976,Z1976⟩,⟨(R Z2970 u60 60),(R Z7308 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4322 u86 86),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1415,(R (R Z5276 u15 15) u79 79),Z1415,Z1415⟩,⟨Z2231,Z6658,Z2231,Z2231⟩,⟨(R u124 Z3296 124),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z582,(R (R Z4752 u72 72) u84 84),Z582,Z582⟩,⟨(R u29 Z1557 29),Z5593,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z6865 u44 44) u108 108),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3596,(R (R Z7616 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨Z959,Z4916,Z959,Z959⟩,⟨(R Z1814 u103 103),Z6146,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),(R Z7095 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3850,Z7743,Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,Z7787,(R u65 Z22 65)⟩,⟨(R Z1010 u24 24),(R Z4956 u86 86),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1850,(R (R Z6266 u44 44) u108 108),Z1850,Z1850⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7177,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4202 u15 15) u79 79),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1341,(R (R (R Z5207 u15 15) u79 79) u84 84),Z1341,Z1341⟩,⟨(R u56 Z2046 56),Z6516,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3034 124),Z7383,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z496,Z4486,Z496,Z496⟩,⟨(R u124 Z1455 124),(R Z5343 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2315 109),Z6761,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,(R Z7508 u24 24),Z3395,Z3395⟩⟩,⟨⟨Z682,(R (R (R Z4784 u72 72) u84 84) u86 86),Z682,Z682⟩,⟨Z1643,Z5720,Z1643,Z1643⟩,⟨(R u113 Z2513 113),(R Z6941 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3675,(R Z7656 u24 24),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4016 u72 72),(R (R Z7821 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z1148,(R (R Z5062 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u109 Z1917 109),(R Z6326 u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u39 Z2807 39),Z7221,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z263,(R (R Z4228 u15 15) u79 79),Z263,Z263⟩,⟨Z1359,(R (R Z5228 u15 15) u79 79),Z1359,Z1359⟩,⟨(R u109 Z2122 109),Z6584,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7419 u80 80),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z512,Z4587,Z512,Z512⟩,⟨(R u93 Z1490 93),(R Z5385 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6800,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3501,(R (R Z7548 u44 44) u108 108),Z3501,Z3501⟩⟩,⟨⟨Z792,(R Z4817 u72 72),Z792,Z792⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6002 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z6996,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3733,(R Z7678 u24 24),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4094,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1197,(R Z5092 u86 86),Z1197,Z1197⟩,⟨Z1961,Z6386,Z1961,Z1961⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R Z4268 u84 84),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1402,(R (R Z5253 u15 15) u79 79),Z1402,Z1402⟩,⟨(R Z2185 u108 108),(R (R Z6630 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7447 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z563 u79 79),Z4676,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1506 29),(R Z5468 u86 86),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6833,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3564,(R (R Z7577 u24 24) u64 64),Z3564,Z3564⟩⟩,⟨⟨Z907,(R Z4858 u72 72),Z907,Z907⟩,⟨Z1759,Z6088,Z1759,Z1759⟩,⟨(R u49 Z2586 49),(R Z7071 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3774,(R (R (R Z7717 u44 44) u64 64) u108 108),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,Z5159,Z1304,Z1304⟩,⟨(R u39 Z1996 39),(R Z6446 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u124 Z2987 124),(R Z7320 u24 24),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4342 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1421,(R (R Z5284 u15 15) u79 79),Z1421,Z1421⟩,⟨(R Z2237 u108 108),Z6676,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7478 u64 64) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4757 u72 72),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1580 93),Z5618,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2469,Z6869,Z2469,Z2469⟩,⟨Z3616,Z7624,Z3616,Z3616⟩⟩,⟨⟨Z980,(R (R Z4924 u15 15) u79 79),Z980,Z980⟩,⟨Z1819,Z6156,Z1819,Z1819⟩,⟨(R u56 Z2647 56),(R Z7114 u24 24),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3857,(R (R Z7751 u44 44) u108 108),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3974 u72 72),(R (R Z7798 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z1065,Z4992,Z1065,Z1065⟩,⟨Z1857,(R Z6290 u64 64),Z1857,Z1857⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z7191 u80 80),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4207 u15 15) u79 79),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1347,(R (R (R Z5211 u15 15) u79 79) u86 86),Z1347,Z1347⟩,⟨Z2067,(R (R Z6541 u44 44) u108 108),Z2067,Z2067⟩,⟨Z3044,(R (R (R Z7404 u44 44) u80 80) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z500,Z4518,Z500,Z500⟩,⟨(R u29 Z1470 29),(R Z5353 u84 84),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R Z6780 u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,Z7513,Z3434,Z3434⟩⟩,⟨⟨Z695,(R (R Z4790 u72 72) u84 84),Z695,Z695⟩,⟨(R Z1653 u80 80),Z5778,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2517 113),Z6954,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3682,(R Z7663 u24 24),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4048 u72 72),(R (R Z7825 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R Z1172 u24 24),(R (R Z5067 u15 15) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1937,(R (R Z6346 u64 64) u80 80),Z1937,Z1937⟩,⟨(R Z2835 u120 120),(R (R Z7241 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z4234 u15 15) u79 79),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1369,(R (R Z5236 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2156,Z6596,Z2156,Z2156⟩,⟨(R u124 (R Z3103 u108 108) 124),(R (R (R (R Z7427 u24 24) u44 44) u80 80) u108 108),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z536,Z4600,Z536,Z536⟩,⟨(R u93 Z1494 93),(R Z5433 u86 86),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),Z6810,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3512,(R Z7556 u64 64),Z3512,Z3512⟩⟩,⟨⟨Z796,(R Z4827 u72 72),Z796,Z796⟩,⟨Z1729,Z6012,Z1729,Z1729⟩,⟨(R u113 Z2552 113),Z7010,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3741,(R (R Z7690 u44 44) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4123 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u86 86),(R Z5101 u86 86),(R (R (R Z1248 u72 72) u84 84) u86 86),(R (R (R Z1248 u72 72) u84 84) u86 86)⟩,⟨Z1968,(R Z6404 u24 24),Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R Z7286 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z357,(R Z4280 u84 84),Z357,Z357⟩,⟨Z1407,(R (R Z5261 u15 15) u79 79),Z1407,Z1407⟩,⟨Z2189,(R (R Z6638 u44 44) u108 108),Z2189,Z2189⟩,⟨Z3242,(R (R Z7460 u64 64) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z567,(R (R Z4735 u72 72) u84 84),Z567,Z567⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5476 u86 86),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6843,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3575,Z7583,Z3575,Z3575⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z4875 u72 72),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1763,(R Z6124 u24 24),Z1763,Z1763⟩,⟨(R u49 Z2591 49),(R Z7077 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3799,(R Z7726 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z158,Z4168,Z158,Z158⟩,⟨Z1315,Z5177,Z1315,Z1315⟩,⟨(R u39 Z2032 39),(R (R (R Z6466 u24 24) u44 44) u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z3012,(R Z7341 u24 24),Z3012,Z3012⟩⟩,⟨⟨Z465,(R Z4366 u86 86),Z465,Z465⟩,⟨Z1430,(R (R Z5298 u15 15) u79 79),Z1430,Z1430⟩,⟨Z2241,Z6696,Z2241,Z2241⟩,⟨Z3331,(R (R Z7485 u64 64) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z605,(R (R (R (R Z4768 u15 15) u72 72) u79 79) u84 84),Z605,Z605⟩,⟨(R u93 Z1592 93),Z5653,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6886 u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3620,(R (R (R Z7636 u24 24) u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4928 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1825,(R Z6185 u24 24),Z1825,Z1825⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7138 u44 44) u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3873,Z7760,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z3983 u15 15) u72 72) u79 79),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u65 Z30 65)⟩,⟨Z1101,Z5016,Z1101,Z1101⟩,⟨(R Z1866 u108 108),(R (R Z6302 u24 24) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R Z7199 u80 80),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4212 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1351,(R (R (R Z5216 u15 15) u79 79) u86 86),Z1351,Z1351⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6552,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3082 124),(R Z7408 u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z504,Z4527,Z504,Z504⟩,⟨(R u29 Z1477 29),(R Z5368 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z6786 u44 44) u80 80) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,(R Z7521 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4799 u72 72) u86 86),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1658 u80 80),(R Z5970 u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2522,(R Z6974 u24 24),Z2522,Z2522⟩,⟨Z3708,(R (R (R Z7669 u24 24) u44 44) u108 108),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4056 u15 15) u79 79),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u65 Z65 65)⟩,⟨Z1179,(R Z5075 u84 84),Z1179,Z1179⟩,⟨Z1946,(R Z6356 u24 24),Z1946,Z1946⟩,⟨(R u56 Z2841 56),(R (R Z7250 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R (R Z4251 u15 15) u79 79),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1382,(R (R Z5241 u15 15) u79 79),Z1382,Z1382⟩,⟨Z2170,(R (R Z6602 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7431 u24 24) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z547,Z4619,Z547,Z547⟩,⟨(R u93 Z1498 93),(R Z5442 u86 86),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),(R Z6818 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3530,(R Z7567 u24 24),Z3530,Z3530⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4837 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,(R Z6042 u80 80),Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z7022,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3760,(R Z7704 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4130 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5122,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z1972,Z6416,Z1972,Z1972⟩,⟨(R u62 Z2952 62),(R Z7299 u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z364,(R Z4296 u84 84),Z364,Z364⟩,⟨Z1411,(R (R Z5268 u15 15) u79 79),Z1411,Z1411⟩,⟨(R Z2211 u44 44),(R (R Z6648 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3259,(R Z7464 u80 80),Z3259,Z3259⟩⟩,⟨⟨Z573,(R Z4742 u72 72),Z573,Z573⟩,⟨(R (R Z1552 u86 86) u126 126),Z5537,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6857,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3585,(R (R Z7598 u44 44) u108 108),Z3585,Z3585⟩⟩,⟨⟨Z936,(R (R Z4904 u15 15) u79 79),Z936,Z936⟩,⟨Z1789,Z6138,Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R (R Z7088 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3827,Z7735,Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z162,Z4188,Z162,Z162⟩,⟨Z1323,(R (R (R Z5195 u15 15) u79 79) u84 84),Z1323,Z1323⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6480 u24 24),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z3023 u60 60),(R (R Z7363 u44 44) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z476,Z4434,Z476,Z476⟩,⟨Z1440,(R (R Z5315 u84 84) u86 86),Z1440,Z1440⟩,⟨(R u45 Z2301 45),(R Z6719 u24 24),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3339,(R (R Z7494 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4772 u15 15) u72 72) u79 79),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1627 u24 24),Z5663,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2505 49),(R (R Z6910 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3642,(R (R Z7642 u24 24) u64 64),Z3642,Z3642⟩⟩,⟨⟨Z993,(R (R Z4936 u15 15) u79 79),Z993,Z993⟩,⟨Z1834,(R (R Z6206 u44 44) u108 108),Z1834,Z1834⟩,⟨(R u113 Z2713 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3877,Z7773,Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R (R Z7780 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z1004,(R Z4947 u84 84),Z1004,Z1004⟩,⟨Z1845,Z6258,Z1845,Z1845⟩,⟨Z2734,Z7163,Z2734,Z2734⟩⟩,⟨⟨Z167,(R (R (R Z4195 u15 15) u79 79) u86 86),Z167,Z167⟩,⟨Z1332,(R (R (R Z5201 u15 15) u79 79) u84 84),Z1332,Z1332⟩,⟨(R u56 Z2042 56),(R (R Z6506 u44 44) u108 108),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u124 Z3031 124),(R (R Z7379 u44 44) u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z491,Z4452,Z491,Z491⟩,⟨(R u124 Z1449 124),(R (R Z5326 u84 84) u86 86),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6753,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3359,(R (R (R Z7505 u24 24) u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4778 u15 15) u72 72) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1632 u24 24) u64 64),Z5688,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6935 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3671,(R (R (R Z7653 u24 24) u44 44) u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4002 u72 72),(R Z7814 u64 64),(R u1 Z36 1)⟩,⟨(R Z1118 u24 24),(R (R Z5059 u15 15) u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R (R Z6321 u44 44) u80 80) u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2796 56),Z7212,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z256,(R (R Z4220 u15 15) u79 79),Z256,Z256⟩,⟨Z1356,(R (R Z5224 u15 15) u79 79),Z1356,Z1356⟩,⟨(R u109 Z2115 109),(R (R Z6576 u44 44) u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3091 124),(R (R (R Z7416 u44 44) u80 80) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z509,Z4551,Z509,Z509⟩,⟨(R u93 Z1487 93),(R Z5377 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R Z6794 u24 24),Z2329,Z2329⟩,⟨Z3495,(R (R Z7539 u44 44) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z789,(R (R Z4806 u72 72) u86 86),Z789,Z789⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5986,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6987,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3719,(R Z7674 u24 24),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R Z5081 u84 84),Z1193,Z1193⟩,⟨Z1951,(R (R Z6374 u44 44) u108 108),Z1951,Z1951⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7273 u44 44) u108 108),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4263 u84 84),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1396,(R (R Z5249 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2182,Z6616,Z2182,Z2182⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7439 u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R Z560 u79 79),Z4656,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1503 29),(R Z5459 u86 86),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),(R Z6825 u24 24),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3538,(R Z7574 u24 24),Z3538,Z3538⟩⟩,⟨⟨Z883,(R Z4848 u72 72),Z883,Z883⟩,⟨Z1753,(R (R Z6076 u44 44) u108 108),Z1753,Z1753⟩,⟨(R u49 Z2577 49),(R Z7068 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3765,(R (R Z7713 u44 44) u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),Z5151,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1983 39),Z6428,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u124 Z2975 124),Z7311,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4326 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1416,(R (R Z5278 u15 15) u79 79),Z1416,Z1416⟩,⟨Z2232,Z6660,Z2232,Z2232⟩,⟨(R u124 Z3297 124),(R (R (R Z7472 u44 44) u80 80) u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z586,(R Z4754 u72 72),Z586,Z586⟩,⟨(R u29 Z1564 29),Z5599,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2459 u64 64),(R (R Z6866 u44 44) u108 108),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3613,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3613,Z3613⟩⟩,⟨⟨Z960,(R (R (R Z4921 u15 15) u79 79) u84 84),Z960,Z960⟩,⟨Z1815,Z6148,Z1815,Z1815⟩,⟨(R u113 Z2616 113),(R Z7107 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3852,(R (R Z7748 u44 44) u108 108),Z3852,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R Z7790 u64 64),(R u65 Z23 65)⟩,⟨Z1042,(R Z4961 u86 86),Z1042,Z1042⟩,⟨Z1851,(R (R Z6268 u44 44) u108 108),Z1851,Z1851⟩,⟨(R u56 Z2750 56),(R (R Z7181 u44 44) u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4203 u15 15) u79 79),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1343,(R (R (R Z5208 u15 15) u79 79) u86 86),Z1343,Z1343⟩,⟨(R u56 Z2047 56),Z6524,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3035 124),(R Z7398 u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z497,Z4492,Z497,Z497⟩,⟨(R u124 Z1458 124),(R Z5345 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2316 109),Z6768,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3399,(R Z7509 u24 24),Z3399,Z3399⟩⟩,⟨⟨Z692,(R (R Z4786 u72 72) u84 84),Z692,Z692⟩,⟨Z1645,Z5724,Z1645,Z1645⟩,⟨(R u113 Z2514 113),(R Z6942 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3677,(R (R (R Z7660 u24 24) u44 44) u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4024 u72 72),(R (R (R Z7822 u44 44) u64 64) u108 108),(R u1 Z42 1)⟩,⟨Z1160,(R (R Z5063 u15 15) u79 79),Z1160,Z1160⟩,⟨(R Z1920 u103 103),(R Z6328 u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2828,Z7224,Z2828,Z2828⟩⟩,⟨⟨Z267,(R (R Z4230 u15 15) u79 79),Z267,Z267⟩,⟨Z1360,(R (R Z5229 u15 15) u79 79),Z1360,Z1360⟩,⟨Z2133,Z6586,Z2133,Z2133⟩,⟨(R u124 Z3100 124),(R (R Z7422 u64 64) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z515,Z4588,Z515,Z515⟩,⟨(R u93 Z1491 93),(R Z5389 u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z6801,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3503,(R (R Z7550 u44 44) u108 108),Z3503,Z3503⟩⟩,⟨⟨Z793,(R Z4821 u72 72),Z793,Z793⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6004 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R (R Z7002 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3735,(R Z7679 u24 24),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4102,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1198,(R Z5093 u86 86),Z1198,Z1198⟩,⟨Z1962,Z6392,Z1962,Z1962⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7280,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4270 u84 84),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1403,(R (R Z5257 u15 15) u79 79),Z1403,Z1403⟩,⟨(R Z2186 u108 108),(R (R Z6632 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7448 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z564 u79 79),Z4692,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5472 u86 86),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 Z2385 45),Z6834,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3566,Z7580,Z3566,Z3566⟩⟩,⟨⟨Z908,(R Z4863 u72 72),Z908,Z908⟩,⟨Z1760,Z6106,Z1760,Z1760⟩,⟨(R u49 Z2587 49),(R Z7073 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3793,Z7718,Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z141,Z4162,Z141,Z141⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R u39 Z1998 39),(R Z6448 u64 64),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u124 Z2988 124),(R (R Z7325 u44 44) u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4344 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,(R (R Z5292 u15 15) u79 79),Z1424,Z1424⟩,⟨(R Z2238 u108 108),Z6680,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3318,(R Z7479 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z593,(R Z4761 u72 72),Z593,Z593⟩,⟨(R u93 Z1581 93),Z5620,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2475,Z6874,Z2475,Z2475⟩,⟨Z3617,(R Z7626 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4925 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1821,(R Z6166 u64 64),Z1821,Z1821⟩,⟨(R Z2652 u60 60),(R (R Z7121 u44 44) u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3861,(R (R Z7752 u44 44) u108 108),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3978 u72 72),(R (R Z7799 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u93 Z1082 93),Z4997,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1860,(R Z6294 u80 80),Z1860,Z1860⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R (R Z7195 u44 44) u80 80) u108 108),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4208 u15 15) u79 79),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1348,(R (R (R Z5212 u15 15) u79 79) u86 86),Z1348,Z1348⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6542 u44 44) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3051,(R Z7405 u80 80),Z3051,Z3051⟩⟩,⟨⟨Z501,Z4519,Z501,Z501⟩,⟨(R u29 Z1473 29),(R Z5354 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2320 109),(R (R Z6781 u24 24) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3451,(R (R Z7515 u44 44) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z696,(R (R Z4792 u72 72) u84 84),Z696,Z696⟩,⟨(R Z1655 u80 80),Z5797,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2518 113),(R Z6959 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3684,(R (R Z7666 u24 24) u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4050,(R (R (R Z7826 u44 44) u64 64) u108 108),(R u65 Z62 65)⟩,⟨Z1175,(R (R Z5068 u15 15) u79 79),Z1175,Z1175⟩,⟨Z1940,(R (R Z6348 u64 64) u80 80),Z1940,Z1940⟩,⟨(R (R Z2836 u103 103) u120 120),Z7243,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4235 u15 15) u79 79),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1370,(R (R Z5237 u15 15) u79 79),Z1370,Z1370⟩,⟨(R Z2157 u44 44),(R Z6598 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R (R Z7428 u24 24) u80 80),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z541,Z4602,Z541,Z541⟩,⟨(R u93 Z1495 93),(R Z5434 u86 86),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6811 u44 44) u108 108),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3521,Z7557,Z3521,Z3521⟩⟩,⟨⟨Z797,(R Z4828 u72 72),Z797,Z797⟩,⟨Z1730,(R Z6028 u64 64),Z1730,Z1730⟩,⟨(R u113 Z2553 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3756,(R Z7696 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4124 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),Z5109,(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨Z1969,Z6406,Z1969,Z1969⟩,⟨(R u113 Z2933 113),(R Z7292 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z358,(R Z4288 u84 84),Z358,Z358⟩,⟨Z1408,(R (R Z5262 u15 15) u79 79),Z1408,Z1408⟩,⟨Z2203,(R (R Z6640 u44 44) u108 108),Z2203,Z2203⟩,⟨Z3244,(R (R (R Z7461 u44 44) u80 80) u108 108),Z3244,Z3244⟩⟩,⟨⟨Z568,(R (R Z4736 u72 72) u86 86),Z568,Z568⟩,⟨(R u93 Z1527 93),(R Z5480 u86 86),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2409 109),(R (R Z6849 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3578,(R Z7587 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R Z4884 u72 72),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1765,Z6126,Z1765,Z1765⟩,⟨(R u113 Z2602 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3800,(R Z7729 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z159,Z4170,Z159,Z159⟩,⟨Z1316,Z5178,Z1316,Z1316⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R (R Z6468 u24 24) u44 44) u108 108),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z3018,(R (R Z7346 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z471,(R Z4368 u86 86),Z471,Z471⟩,⟨(R Z1435 u60 60),(R (R Z5302 u15 15) u79 79),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2297 45),(R Z6710 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3333,(R Z7489 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R (R Z4769 u15 15) u72 72) u79 79) u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1594 93),Z5654,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2485 u80 80),Z6887,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3632,(R Z7637 u24 24),Z3632,Z3632⟩⟩,⟨⟨Z988,(R (R Z4930 u15 15) u79 79),Z988,Z988⟩,⟨Z1828,Z6192,Z1828,Z1828⟩,⟨(R u49 Z2687 49),Z7141,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3874,(R (R Z7769 u44 44) u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3984 u15 15) u72 72) u79 79),Z7803,(R u65 Z31 65)⟩,⟨Z1102,Z5020,Z1102,Z1102⟩,⟨(R Z1868 u108 108),(R Z6306 u80 80),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2787,(R (R Z7201 u64 64) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4215 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1352,(R (R (R Z5217 u15 15) u79 79) u86 86),Z1352,Z1352⟩,⟨(R (R Z2082 u72 72) u120 120),Z6556,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3083 124),(R (R Z7410 u64 64) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z505,Z4528,Z505,Z505⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5372 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2324 109),(R Z6787 u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,Z7526,Z3458,Z3458⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4800 u72 72) u86 86),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1659,(R Z5972 u80 80),Z1659,Z1659⟩,⟨(R u49 Z2524 49),(R (R (R Z6975 u24 24) u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3710,(R (R (R Z7670 u24 24) u44 44) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4058 u84 84),(R Z7836 u64 64),(R u65 Z66 65)⟩,⟨Z1180,(R Z5076 u84 84),Z1180,Z1180⟩,⟨Z1947,Z6358,Z1947,Z1947⟩,⟨(R u56 Z2843 56),Z7251,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z300,(R (R Z4252 u15 15) u79 79),Z300,Z300⟩,⟨Z1383,(R (R Z5242 u15 15) u79 79),Z1383,Z1383⟩,⟨Z2171,(R (R Z6604 u44 44) u108 108),Z2171,Z2171⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R (R Z7433 u24 24) u64 64) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z548,Z4620,Z548,Z548⟩,⟨(R u93 Z1499 93),(R Z5443 u86 86),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),(R Z6821 u24 24),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3531,(R Z7570 u24 24),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4838 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1749,Z6052,Z1749,Z1749⟩,⟨(R u113 Z2557 113),Z7027,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3761,(R (R Z7705 u44 44) u108 108),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4132 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u86 86) u120 120),Z5126,(R (R (R (R Z1253 u72 72) u84 84) u86 86) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u86 86) u120 120)⟩,⟨Z1973,Z6418,Z1973,Z1973⟩,⟨(R u62 Z2953 62),(R (R (R Z7300 u44 44) u80 80) u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z366,(R Z4312 u84 84),Z366,Z366⟩,⟨Z1412,(R (R Z5270 u15 15) u79 79),Z1412,Z1412⟩,⟨(R Z2212 u44 44),(R (R (R Z6650 u44 44) u64 64) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3260,(R (R (R Z7468 u44 44) u80 80) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z576,(R Z4744 u72 72),Z576,Z576⟩,⟨Z1553,Z5576,Z1553,Z1553⟩,⟨Z2435,Z6858,Z2435,Z2435⟩,⟨Z3589,Z7606,Z3589,Z3589⟩⟩,⟨⟨Z941,(R Z4905 u84 84),Z941,Z941⟩,⟨Z1799,Z6140,Z1799,Z1799⟩,⟨(R u113 Z2612 113),Z7089,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3829,Z7738,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4190 u15 15) u79 79) u84 84),Z163,Z163⟩,⟨Z1327,(R (R (R Z5196 u15 15) u79 79) u84 84),Z1327,Z1327⟩,⟨(R u39 Z2037 39),(R (R Z6489 u24 24) u64 64),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u124 Z3026 124),(R (R Z7370 u44 44) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z478,Z4442,Z478,Z478⟩,⟨Z1442,(R (R Z5316 u84 84) u86 86),Z1442,Z1442⟩,⟨(R u45 Z2302 45),Z6726,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3341,Z7495,Z3341,Z3341⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R Z4773 u15 15) u72 72) u79 79),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5666,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6912,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3645,(R (R (R Z7645 u24 24) u44 44) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z997,(R Z4939 u84 84),Z997,Z997⟩,⟨Z1837,(R (R Z6208 u44 44) u108 108),Z1837,Z1837⟩,⟨(R u113 Z2714 113),(R (R Z7154 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3878,(R (R Z7776 u44 44) u108 108),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R (R (R Z7781 u44 44) u64 64) u108 108),(R u65 Z20 65)⟩,⟨Z1005,(R Z4953 u86 86),Z1005,Z1005⟩,⟨Z1847,Z6260,Z1847,Z1847⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7166 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z176,(R (R (R Z4196 u15 15) u79 79) u86 86),Z176,Z176⟩,⟨Z1333,(R (R (R Z5202 u15 15) u79 79) u84 84),Z1333,Z1333⟩,⟨(R u56 Z2044 56),(R (R Z6508 u44 44) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z3032 124),(R (R Z7381 u44 44) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z492,Z4466,Z492,Z492⟩,⟨Z1451,(R Z5340 u84 84),Z1451,Z1451⟩,⟨(R u109 Z2313 109),(R (R Z6757 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3385,(R Z7506 u24 24),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4779 u15 15) u72 72) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1637,Z5701,Z1637,Z1637⟩,⟨(R u113 Z2511 113),(R Z6936 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3672,(R Z7654 u24 24),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4006 u72 72),(R (R Z7818 u44 44) u108 108),(R u1 Z38 1)⟩,⟨(R Z1119 u24 24),(R (R Z5060 u15 15) u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1905 109),(R (R (R Z6322 u44 44) u80 80) u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7215 u24 24),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z261,(R (R Z4226 u15 15) u79 79),Z261,Z261⟩,⟨Z1357,(R (R Z5225 u15 15) u79 79),Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z6578,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3093 124),(R Z7417 u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z510,Z4552,Z510,Z510⟩,⟨(R u93 Z1488 93),(R Z5381 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6795,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3498,(R (R Z7546 u44 44) u108 108),Z3498,Z3498⟩⟩,⟨⟨Z790,(R (R Z4808 u72 72) u86 86),Z790,Z790⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5996,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3721,(R Z7675 u24 24),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4082,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,(R Z5083 u84 84),Z1195,Z1195⟩,⟨Z1954,(R (R Z6376 u44 44) u108 108),Z1954,Z1954⟩,⟨(R u56 (R Z2863 u24 24) 56),(R (R Z7274 u44 44) u108 108),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4264 u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1400,(R (R Z5251 u15 15) u79 79),Z1400,Z1400⟩,⟨(R Z2183 u108 108),Z6620,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3211,(R (R Z7443 u64 64) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z561 u79 79),Z4670,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5463 u86 86),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2382,(R (R Z6828 u24 24) u64 64),Z2382,Z2382⟩,⟨Z3540,(R Z7575 u24 24),Z3540,Z3540⟩⟩,⟨⟨Z894,(R Z4852 u72 72),Z894,Z894⟩,⟨Z1755,Z6080,Z1755,Z1755⟩,⟨(R u49 Z2578 49),(R Z7069 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3767,(R (R Z7714 u44 44) u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),Z5152,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1984 39),Z6432,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u124 Z2976 124),(R (R Z7313 u44 44) u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4327 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1418,(R (R Z5279 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2235,Z6664,Z2235,Z2235⟩,⟨Z3300,(R (R (R (R Z7473 u44 44) u64 64) u80 80) u108 108),Z3300,Z3300⟩⟩,⟨⟨(R Z587 u44 44),(R Z4755 u72 72),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u29 Z1566 29),Z5603,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z6867 u44 44) u108 108),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3614,Z7618,Z3614,Z3614⟩⟩,⟨⟨Z962,(R (R (R Z4922 u15 15) u79 79) u86 86),Z962,Z962⟩,⟨(R Z1817 u103 103),Z6152,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),(R (R (R Z7111 u24 24) u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3854,(R (R Z7749 u44 44) u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3950,(R Z7793 u64 64),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z4974,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1854,Z6270,Z1854,Z1854⟩,⟨(R u62 Z2754 62),(R Z7188 u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4204 u15 15) u79 79),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1345,(R (R (R Z5209 u15 15) u79 79) u86 86),Z1345,Z1345⟩,⟨(R u56 Z2049 56),Z6536,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3041,(R (R Z7399 u24 24) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z498,Z4496,Z498,Z498⟩,⟨(R Z1460 u84 84),(R Z5347 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2317 109),(R (R Z6772 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3427,(R Z7510 u24 24),Z3427,Z3427⟩⟩,⟨⟨Z693,(R (R Z4787 u72 72) u84 84),Z693,Z693⟩,⟨Z1647,Z5733,Z1647,Z1647⟩,⟨(R u113 Z2515 113),(R Z6947 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3679,(R Z7661 u24 24),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4032 u72 72),(R (R Z7823 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z1167,(R (R Z5064 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1924,(R Z6332 u80 80),Z1924,Z1924⟩,⟨Z2831,(R Z7232 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z282,(R (R Z4231 u15 15) u79 79),Z282,Z282⟩,⟨Z1362,(R (R Z5230 u15 15) u79 79),Z1362,Z1362⟩,⟨Z2136,Z6588,Z2136,Z2136⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z7423 u24 24) u80 80),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z522,Z4595,Z522,Z522⟩,⟨(R u93 Z1492 93),(R Z5398 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),(R Z6806 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3505,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3505,Z3505⟩⟩,⟨⟨Z794,(R Z4825 u72 72),Z794,Z794⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨(R u113 Z2550 113),Z7004,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3737,(R (R Z7681 u24 24) u64 64),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4118,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1199,(R Z5096 u86 86),Z1199,Z1199⟩,⟨Z1963,(R Z6398 u64 64),Z1963,Z1963⟩,⟨(R u49 Z2895 49),Z7281,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z354,(R Z4277 u84 84),Z354,Z354⟩,⟨Z1404,(R (R Z5258 u15 15) u79 79),Z1404,Z1404⟩,⟨Z2187,(R (R Z6634 u44 44) u108 108),Z2187,Z2187⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R (R Z7454 u44 44) u80 80) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z565,(R Z4733 u72 72),Z565,Z565⟩,⟨(R u29 Z1508 29),(R Z5474 u86 86),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6838 u64 64),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3568,(R (R Z7581 u44 44) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z929,(R Z4869 u72 72),Z929,Z929⟩,⟨Z1761,Z6114,Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R Z7074 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3794,(R Z7722 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z150,Z4163,Z150,Z150⟩,⟨Z1309,Z5164,Z1309,Z1309⟩,⟨(R u39 Z2001 39),(R Z6452 u24 24),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R Z2997 u126 126),(R Z7332 u24 24),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z455,(R Z4350 u86 86),Z455,Z455⟩,⟨Z1425,(R (R Z5293 u15 15) u79 79),Z1425,Z1425⟩,⟨(R Z2239 u108 108),(R Z6688 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3321,(R Z7480 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z594,(R Z4763 u72 72),Z594,Z594⟩,⟨(R u93 Z1583 93),Z5633,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2482 u108 108),Z6875,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3618,(R Z7629 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4926 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1822,(R Z6176 u80 80),Z1822,Z1822⟩,⟨(R u124 Z2662 124),(R Z7127 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3866,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3980 u72 72),(R (R Z7800 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u93 Z1083 93),Z5007,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1863,(R Z6298 u80 80),Z1863,Z1863⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R Z7197 u80 80),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4210 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1349,(R (R (R Z5213 u15 15) u79 79) u86 86),Z1349,Z1349⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6544 u44 44) u108 108),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3079 124),(R Z7406 u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z502,Z4520,Z502,Z502⟩,⟨(R u29 Z1474 29),(R Z5358 u84 84),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),(R Z6782 u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3452,Z7516,Z3452,Z3452⟩⟩,⟨⟨Z714,(R (R Z4794 u72 72) u84 84),Z714,Z714⟩,⟨(R Z1656 u80 80),(R (R Z5926 u44 44) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2519 113),Z6966,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3688,(R (R (R Z7667 u24 24) u44 44) u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4054 u15 15) u79 79),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u65 Z63 65)⟩,⟨Z1177,(R (R Z5072 u15 15) u79 79),Z1177,Z1177⟩,⟨Z1943,Z6350,Z1943,Z1943⟩,⟨(R (R Z2837 u103 103) u120 120),Z7244,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R Z4236 u15 15) u79 79),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1375,(R (R Z5238 u15 15) u79 79),Z1375,Z1375⟩,⟨(R Z2158 u44 44),(R Z6600 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7429 u24 24) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z542,Z4603,Z542,Z542⟩,⟨(R u93 Z1496 93),(R Z5436 u86 86),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z6812,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3527,Z7558,Z3527,Z3527⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4831 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,Z6032,Z1735,Z1735⟩,⟨(R u113 Z2554 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3758,Z7697,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4126 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R (R Z1250 u72 72) u84 84) u86 86) u120 120),Z5117,(R (R (R (R Z1250 u72 72) u84 84) u86 86) u120 120),(R (R (R (R Z1250 u72 72) u84 84) u86 86) u120 120)⟩,⟨Z1970,Z6408,Z1970,Z1970⟩,⟨Z2942,(R (R Z7295 u24 24) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z360,(R Z4292 u84 84),Z360,Z360⟩,⟨Z1409,(R (R Z5263 u15 15) u79 79),Z1409,Z1409⟩,⟨Z2209,(R (R Z6642 u44 44) u108 108),Z2209,Z2209⟩,⟨Z3255,(R Z7462 u80 80),Z3255,Z3255⟩⟩,⟨⟨Z570,(R Z4738 u72 72),Z570,Z570⟩,⟨(R u93 Z1529 93),(R Z5489 u86 86),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2411 109),(R Z6855 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3581,(R (R Z7590 u44 44) u108 108),Z3581,Z3581⟩⟩,⟨⟨(R Z933 u84 84),(R Z4888 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u39 Z1770 39),Z6132,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2603 113),(R Z7083 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3823,(R Z7731 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z160,Z4172,Z160,Z160⟩,⟨Z1321,Z5186,Z1321,Z1321⟩,⟨(R u39 Z2034 39),(R Z6472 u24 24),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R Z3020 u60 60),(R (R Z7355 u44 44) u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z472,Z4422,Z472,Z472⟩,⟨(R Z1437 u60 60),(R (R Z5306 u15 15) u79 79),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2298 45),(R Z6712 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3335,Z7490,Z3335,Z3335⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4770 u15 15) u72 72) u79 79),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1606,Z5656,Z1606,Z1606⟩,⟨(R (R Z2486 u80 80) u108 108),Z6896,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3633,(R Z7638 u24 24),Z3633,Z3633⟩⟩,⟨⟨Z991,(R (R Z4931 u15 15) u79 79),Z991,Z991⟩,⟨Z1830,Z6200,Z1830,Z1830⟩,⟨(R u49 Z2688 49),(R (R Z7145 u44 44) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3875,Z7770,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3986 u72 72) u84 84),(R Z7807 u64 64),(R u65 Z32 65)⟩,⟨Z1114,Z5050,Z1114,Z1114⟩,⟨(R Z1869 u108 108),(R Z6308 u80 80),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7203 u24 24),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨Z244,(R (R Z4216 u15 15) u79 79),Z244,Z244⟩,⟨Z1353,(R (R (R Z5221 u15 15) u79 79) u86 86),Z1353,Z1353⟩,⟨Z2083,Z6572,Z2083,Z2083⟩,⟨(R u124 Z3085 124),(R (R Z7411 u24 24) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z506,Z4532,Z506,Z506⟩,⟨(R u93 Z1484 93),(R Z5373 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R Z6788 u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3488,(R (R Z7532 u44 44) u108 108),Z3488,Z3488⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4801 u72 72) u86 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5974,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6977 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3712,(R (R (R Z7671 u24 24) u44 44) u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4062 u86 86),(R Z7839 u64 64),(R u65 Z67 65)⟩,⟨Z1181,(R Z5077 u84 84),Z1181,Z1181⟩,⟨Z1948,Z6360,Z1948,Z1948⟩,⟨(R u56 Z2846 56),(R (R Z7258 u44 44) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4254 u84 84) u86 86),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1389,(R (R Z5246 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2172,Z6606,Z2172,Z2172⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7436 u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z554,Z4651,Z554,Z554⟩,⟨Z1500,(R Z5449 u86 86),Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R (R (R Z6822 u24 24) u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3533,(R (R (R Z7571 u24 24) u44 44) u108 108),Z3533,Z3533⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4839 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1750,Z6060,Z1750,Z1750⟩,⟨(R u113 Z2558 113),(R Z7030 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3762,Z7706,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4138,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),Z5128,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,(R (R Z6422 u44 44) u108 108),Z1974,Z1974⟩,⟨(R u62 Z2964 62),(R Z7303 u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z368,(R Z4318 u86 86),Z368,Z368⟩,⟨Z1413,(R (R Z5271 u15 15) u79 79),Z1413,Z1413⟩,⟨Z2229,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2229,Z2229⟩,⟨Z3261,(R (R (R Z7469 u44 44) u80 80) u108 108),Z3261,Z3261⟩⟩,⟨⟨Z577,(R Z4746 u72 72),Z577,Z577⟩,⟨(R u29 Z1554 29),Z5580,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6863 u44 44) u108 108),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3591,(R (R Z7612 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨Z944,(R Z4906 u86 86),Z944,Z944⟩,⟨(R Z1812 u103 103),(R (R Z6142 u44 44) u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),Z7090,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3830,(R (R Z7741 u44 44) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4191 u15 15) u79 79) u84 84),Z164,Z164⟩,⟨Z1328,(R (R (R Z5197 u15 15) u79 79) u84 84),Z1328,Z1328⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6498,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z3028 124),Z7371,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z486,Z4448,Z486,Z486⟩,⟨(R u124 Z1443 124),(R (R Z5318 u84 84) u86 86),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2303 45),(R Z6733 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3351,Z7496,Z3351,Z3351⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R Z4774 u15 15) u72 72) u79 79),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1629 u64 64),Z5671,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2507 113),(R Z6932 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3653,(R Z7647 u24 24),Z3653,Z3653⟩⟩,⟨⟨Z998,(R Z4940 u84 84),Z998,Z998⟩,⟨(R Z1840 u44 44),Z6224,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2719 113),(R (R Z7156 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3879,(R (R Z7777 u44 44) u108 108),Z3879,Z3879⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30126 ok30126)
