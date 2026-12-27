import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s19209 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1144013269855109172) (lf 90119) (lf 90119)) (node (lf 11363464594523139899412) (lf 6051207674188580175886) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040911015) (lf 3178869)) (node (node (lf 24740957888517) (lf 1130484879725854732) (lf 24740957888517) (lf 24740957888517)) (node (lf 1876173) (lf 118761215164496) (lf 1876173) (lf 1876173)) (lf 7315726385) (lf 98962489499700)) (node (node (lf 1279055281468375052) (lf 1130494776941264932) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 6510223437) (lf 16712114409) (lf 1116992771199516700)) (node (node (lf 128104447385737) (lf 972891879123910736) (lf 128104447385737) (lf 128104447385737)) (lf 2056395) (lf 3227941) (lf 7527091331768779194412))) (node (node (node (lf 1409392645) (lf 9298276005921082507318) (lf 1409392645) (lf 1409392645)) (node (lf 12282388647) (lf 1044916484390125588) (lf 12282388647) (lf 12282388647)) (lf 1117020815994978472) (lf 3539325)) (node (node (lf 11745222791) (lf 1071941932861472780) (lf 11745222791) (lf 11745222791)) (lf 57730333745223) (lf 68727597867061) (lf 1144026463994478659)) (node (node (lf 88255274378863047984037892) (lf 137999849750566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 2007257) (lf 139105000128732) (lf 136347495694364)) (node (node (lf 26941055082509) (lf 1062968269717995608) (lf 26941055082509) (lf 26941055082509)) (lf 193520556802136) (lf 3359031) (lf 6715425586424339398702))) (node (node (node (lf 1543626759) (lf 9372062994310682837068) (lf 1543626759) (lf 1543626759)) (node (lf 499763) (lf 91270471270436) (lf 499763) (lf 499763)) (lf 130307900154029) (lf 138546787147804)) (node (node (lf 1946329107) (lf 1044920335231418382) (lf 1946329107) (lf 1946329107)) (lf 14564335817) (lf 9298276040563618513076) (lf 92365419511836)) (node (node (lf 88858040197222780681601030) (lf 1130538757541249062) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8191327264458147414166) (lf 3416479) (lf 7379481348182792060968)) (node (node (lf 26941189349391) (lf 16846225512) (lf 26941189349391) (lf 26941189349391)) (lf 1990819) (lf 3391821) (lf 9371846805035894243374))) (node (node (node (lf 7305658333200028598407) (lf 891797947497889800) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8389107765) (lf 114360350015526) (lf 8389107765) (lf 8389107765)) (lf 909359) (lf 810742501865848876)) (node (node (lf 5838921751) (lf 1044920335634071572) (lf 5838921751) (lf 5838921751)) (lf 12249124504285802504266) (lf 140204310192311) (lf 918829986595848220)) (node (node (lf 57727112241189) (lf 2056240) (lf 57727112241189) (lf 57727112241189)) (lf 16711885001) (lf 3473689) (lf 918826689403387944)) (node (node (lf 130853629116558) (lf 747672308155727880) (lf 130853629116558) (lf 130853629116558)) (lf 1876133) (lf 3375457) (lf 9297978767246163886132)))) (node (node (node (node (lf 1204357) (lf 900819987475267638) (lf 1204357) (lf 1204357)) (node (lf 12148170917) (lf 7305649321597894688782) (lf 12148170917) (lf 12148170917)) (lf 9076870068535266164902) (lf 3375481)) (node (node (lf 9887797121270128132100) (lf 747682759690207244) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 5839069255) (lf 127557845188696) (lf 5839069255) (lf 5839069255)) (lf 13577299093589848621104) (lf 1144013269854871604)) (node (node (lf 19193315342) (lf 1130512369127571492) (lf 19193315342) (lf 19193315342)) (lf 794705) (lf 1024123) (lf 1117002666804314140)) (node (node (lf 3154485291) (lf 1062963871671484496) (lf 3154485291) (lf 3154485291)) (lf 6510321741) (lf 3309863) (lf 9371765739143089799212))) (node (node (node (lf 11074084997) (lf 1117002666804510792) (lf 11074084997) (lf 11074084997)) (node (lf 1107986125593821334) (lf 91269531746326) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16040943819) (lf 3473791)) (node (node (lf 14026924173) (lf 1107970729880502284) (lf 14026924173) (lf 14026924173)) (lf 48933703852041) (lf 13724936101522781798452) (lf 136347495694403)) (node (node (lf 125905692598437) (lf 1130517866820010022) (lf 125905692598437) (lf 125905692598437)) (lf 1761367) (lf 1720444884832141374) (lf 1144050653250650140)) (node (node (lf 90673421238059478307651620) (lf 1130537661385048152) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 843843) (lf 3506487) (lf 9150395804158429397038))) (node (node (node (lf 4764917767) (lf 1144031961552781398) (lf 4764917767) (lf 4764917767)) (node (lf 516139) (lf 1071946878650023972) (lf 516139) (lf 516139)) (lf 139104127393965) (lf 783718705078321192)) (node (node (lf 3556941829) (lf 1130534357884059662) (lf 3556941829) (lf 3556941829)) (lf 14564270217) (lf 66528440148023) (lf 783720896249823260)) (node (node (lf 96218610196615) (lf 138001997414448) (lf 96218610196615) (lf 96218610196615)) (lf 1777753) (lf 3547567) (lf 9371729708147047514152)) (node (node (lf 25841409253391) (lf 16846258284) (lf 25841409253391) (lf 25841409253391)) (lf 7047258149) (lf 3457359) (lf 9298077843139431333934))) (node (node (node (lf 11342520455) (lf 1130522262853320712) (lf 11342520455) (lf 11342520455)) (node (lf 4228309039) (lf 13959299120) (lf 4228309039) (lf 4228309039)) (lf 1144045712696983726) (lf 963864889196724268)) (node (node (lf 117659959222418) (lf 738675561106538518) (lf 117659959222418) (lf 117659959222418)) (lf 14027432077) (lf 2039929) (lf 1135002771930857500)) (node (node (lf 26940786647049) (lf 1130522267014070342) (lf 26940786647049) (lf 26940786647049)) (lf 1007709) (lf 3440925) (lf 1144006672785342504)) (node (node (lf 3288703017) (lf 7674737322161552801800) (lf 3288703017) (lf 3288703017)) (lf 7047274535) (lf 3490145) (lf 9371846808334429126708)))) (node (node (node (node (lf 1335431) (lf 9298077847537477845046) (lf 1335431) (lf 1335431)) (node (lf 1499191) (lf 9002749776382260445198) (lf 1499191) (lf 1499191)) (lf 8121032745) (lf 3187075)) (node (node (lf 13758734477) (lf 936833944040112140) (lf 13758734477) (lf 13758734477)) (lf 117661167575174) (lf 7986913395) (lf 1135007169977540662)) (node (node (lf 303139) (lf 1062939682415673380) (lf 303139) (lf 303139)) (lf 14027423944) (lf 2089211) (lf 112156629106716)) (node (node (lf 11611234443) (lf 1098992668690514000) (lf 11611234443) (lf 11611234443)) (lf 6241755165) (lf 3457325) (lf 963864884700430380))) (node (node (node (lf 11074183301) (lf 9372081006510169096264) (lf 11074183301) (lf 11074183301)) (node (lf 1499305) (lf 10066722838) (lf 1499305) (lf 1499305)) (lf 7315693645) (lf 95660598911004)) (node (node (lf 1712269) (lf 738675560569667598) (lf 1712269) (lf 1712269)) (lf 99135754527527676485877768) (lf 139104664576181) (lf 1144050653250650179)) (node (node (lf 6641602578041397330052) (lf 1130531060959739942) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 65426780905495) (lf 140204511707358) (lf 6715389554328785485864)) (node (node (lf 130303739125925) (lf 14496522328) (lf 130303739125925) (lf 130303739125925)) (lf 1925349) (lf 3350935) (lf 7527091332868290822190))) (node (node (node (lf 11208302727) (lf 698134917183275016) (lf 11208302727) (lf 11208302727)) (node (lf 1466539) (lf 114360215797796) (lf 1466539) (lf 1466539)) (lf 1135037413930401964) (lf 92365419511843)) (node (node (lf 188423) (lf 698140415546802196) (lf 188423) (lf 188423)) (lf 8560262142083443769480) (lf 140204444672243) (lf 918828887084204060)) (node (node (lf 6715398561535624495238) (lf 127553751547952) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5973401673) (lf 3293449) (lf 9371756729744811786280)) (node (node (lf 91277957880799342247591950) (lf 1130538762373087342) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 16443580645) (lf 3424599) (lf 1116988373153349678))) (node (node (node (lf 900812293645844612) (lf 1130533257969762312) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8523341871) (lf 15972810800) (lf 8523341871) (lf 8523341871)) (lf 1144045712696983726) (lf 1116987276527599660)) (node (node (lf 5972877321) (lf 936833944711200790) (lf 5972877321) (lf 5972877321)) (lf 7449747527) (lf 66528306077785) (lf 963869282075574300)) (node (node (lf 10920940888539839889416) (lf 1130533262130511942) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 2056413) (lf 3359007) (lf 783720899605282860)) (node (node (lf 12148170899) (lf 8560226073697495678984) (lf 12148170899) (lf 12148170899)) (lf 7986798631) (lf 3178857) (lf 9298077846437966217268)))) (node (node (node (node (lf 1089541) (lf 9371909859828724056118) (lf 1089541) (lf 1089541)) (node (lf 11437512784544503578646) (lf 9529851918) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1117020816129425576) (lf 3416479)) (node (node (lf 122891) (lf 1044920335097200652) (lf 122891) (lf 122891)) (lf 1646665) (lf 2007157) (lf 1135017065582231619)) (node (node (lf 1400995) (lf 1107975678689460260) (lf 1400995) (lf 1400995)) (lf 1761491) (lf 14020088513050675347516) (lf 117654187327516)) (node (node (lf 1417261) (lf 13959913552) (lf 1417261) (lf 1417261)) (lf 16980353229) (lf 3375413) (lf 1135001672419639340))) (node (node (node (lf 1006706695) (lf 9371909871923351961676) (lf 1006706695) (lf 1006706695)) (node (lf 2039989) (lf 127553416003606) (lf 2039989) (lf 2039989)) (lf 7315497005) (lf 117653516083228)) (node (node (lf 10134659219) (lf 891797947900542990) (lf 10134659219) (lf 10134659219)) (lf 13490512009) (lf 16712114357) (lf 819747494782369820)) (node (node (lf 8412526040113556504708) (lf 1130534359494672422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 119311441649815) (lf 3219847) (lf 9150359772062875484200)) (node (node (lf 129753983303820) (lf 1071984265065775208) (lf 129753983303820) (lf 129753983303820)) (lf 1990887) (lf 3293511) (lf 9297978763947629002798))) (node (node (node (lf 13355835527) (lf 747682759421771784) (lf 13355835527) (lf 13355835527)) (node (lf 2056347) (lf 129753378816036) (lf 2056347) (lf 2056347)) (lf 909419) (lf 1134999476013858856)) (node (node (lf 3691175955) (lf 137998641790996) (lf 3691175955) (lf 3691175955)) (lf 13758980235) (lf 140204310421719) (lf 1135001672419213340)) (node (node (lf 8486322024707295297670) (lf 130852286480432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8120967257) (lf 3244301) (lf 7896107275837910876200)) (node (node (lf 131403384938639) (lf 16846323828) (lf 131403384938639) (lf 131403384938639)) (lf 1941733) (lf 3473755) (lf 7527091336166825705524))) (node (node (node (lf 7453250302387237781643) (lf 10402988040) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 680003) (lf 8560262136579375169606) (lf 680003) (lf 680003)) (lf 7449944145) (lf 1144009971319816227)) (node (node (lf 153937533648904) (lf 1130534358420930582) (lf 153937533648904) (lf 153937533648904)) (lf 1504262754050588742) (lf 16712130805) (lf 1144013269854748700)) (node (node (lf 15637749927) (lf 1107994370387132486) (lf 15637749927) (lf 15637749927)) (lf 1826971) (lf 3490079) (lf 810742497369554988)) (node (node (lf 8929043885775664726162) (lf 127552476479496) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15638257863) (lf 3285391) (lf 9298122882434240004148))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9298276004821570879540) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11363716799950764785700) (lf 82472901722126) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 16577781959) (lf 3277173)) (node (node (lf 42333143932933) (lf 698140415009931276) (lf 42333143932933) (lf 42333143932933)) (node (lf 1679493) (lf 127557308317776) (lf 1679493) (lf 1679493)) (lf 7315529777) (lf 1135006070465789987)) (node (node (lf 1279072875734867988) (lf 90170355744804) (lf 1279072875734867988) (lf 1279072875734867988)) (lf 663629) (lf 16712114393) (lf 1135007169977434140)) (node (node (lf 15637749897) (lf 1130522267685158992) (lf 15637749897) (lf 15637749897)) (lf 1663131) (lf 3309861) (lf 7896026213243641315372))) (node (node (node (lf 2483134469) (lf 9372062982216054931510) (lf 2483134469) (lf 2483134469)) (node (lf 12282290327) (lf 9932505108) (lf 12282290327) (lf 12282290327)) (lf 109412288176133265261412394) (lf 3359103)) (node (node (lf 95667109314694) (lf 1130534357749841932) (lf 95667109314694) (lf 95667109314694)) (lf 48933166964745) (lf 66528306044981) (lf 117654187327555)) (node (node (lf 88255274414891845003001860) (lf 891803996086911014) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1777813) (lf 139105000063196) (lf 138546787385372)) (node (node (lf 59926672416805) (lf 1130533263338471512) (lf 59926672416805) (lf 59926672416805)) (lf 193520556802128) (lf 3408183) (lf 7527082325669036064814))) (node (node (node (lf 2617368583) (lf 9372081008709192351820) (lf 2617368583) (lf 2617368583)) (node (lf 499755) (lf 891802890870849572) (lf 499755) (lf 499755)) (lf 139104127590605) (lf 139646432731164)) (node (node (lf 3556941843) (lf 1130531059349127182) (lf 3556941843) (lf 3556941843)) (lf 15638077641) (lf 2023543) (lf 1116985074618007580)) (node (node (lf 88859811084653856798556166) (lf 11141341222) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9076770979996205891734) (lf 3449251) (lf 7527055300772736909352)) (node (node (lf 26941189316623) (lf 1130534364192292972) (lf 26941189316623) (lf 26941189316623)) (lf 1089999768121016482) (lf 3457357) (lf 7896125293534955274286))) (node (node (node (lf 1122313) (lf 1130512367248523272) (lf 1122313) (lf 1122313)) (node (lf 4094009373) (lf 118758396592166) (lf 4094009373) (lf 4094009373)) (lf 140203773485231) (lf 819749701120606252)) (node (node (lf 118209782145171) (lf 1062934734143586324) (lf 118209782145171) (lf 118209782145171)) (lf 12249052440094493458444) (lf 135805189939383) (lf 963865983540641820)) (node (node (lf 26940786663433) (lf 936857584546742342) (lf 26940786663433) (lf 26940786663433)) (lf 136354006221000) (lf 3522841) (lf 963862685677174824)) (node (node (lf 26941189365801) (lf 91268592222216) (lf 26941189365801) (lf 26941189365801)) (lf 1892455) (lf 3408225) (lf 9371765743541136310324)))) (node (node (node (node (lf 1335429) (lf 7896125297933001785398) (lf 1335429) (lf 1335429)) (node (lf 12148056213) (lf 7969732108252646506510) (lf 12148056213) (lf 12148056213)) (lf 1908841) (lf 3424633)) (node (node (lf 11610988683) (lf 85221546786828) (lf 11610988683) (lf 11610988683)) (node (lf 4899528711) (lf 130856380121176) (lf 4899528711) (lf 4899528711)) (lf 1657385143260282928) (lf 918834384642531382)) (node (node (lf 19193643030) (lf 972867689868099620) (lf 19193643030) (lf 19193643030)) (lf 6510223437) (lf 1040507) (lf 1135017065582231580)) (node (node (lf 3020251147) (lf 1130533262801600592) (lf 3020251147) (lf 3020251147)) (lf 8389402717) (lf 3522857) (lf 7527172396562072010796))) (node (node (node (lf 1122437) (lf 1135017065582428232) (lf 1122437) (lf 1122437)) (node (lf 1499317) (lf 891795194289455126) (lf 1499317) (lf 1499317)) (lf 9224444023324234301610) (lf 3506559)) (node (node (lf 1171593) (lf 10403020812) (lf 1171593) (lf 1171593)) (lf 57729796874249) (lf 139104933028083) (lf 138546787385411)) (node (node (lf 99517413499013) (lf 972868789379727398) (lf 99517413499013) (lf 99517413499013)) (lf 65426915254343) (lf 1720444884832075838) (lf 1144052852273938460)) (node (node (lf 90673421184014633310388236) (lf 1108004265991782488) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 843811) (lf 3359035) (lf 9297969756748374245422))) (node (node (node (lf 4765048839) (lf 1135043453861691488) (lf 4765048839) (lf 4765048839)) (node (lf 1007679) (lf 11006246948) (lf 1007679) (lf 1007679)) (lf 1135037413930598604) (lf 810740302842593320)) (node (node (lf 98966046916740) (lf 1098963530759962638) (lf 98966046916740) (lf 98966046916740)) (lf 15638012041) (lf 69826975031351) (lf 810742494416699420)) (node (node (lf 127004935774343) (lf 114359611818032) (lf 127004935774343) (lf 127004935774343)) (lf 53332287348809) (lf 3383707) (lf 7896017203845363302440)) (node (node (lf 61026049777679) (lf 1099009161364930670) (lf 61026049777679) (lf 61026049777679)) (lf 7315693605) (lf 3539279) (lf 9371864819434403758126))) (node (node (node (lf 13490004103) (lf 1044920334828765192) (lf 13490004103) (lf 13490004103)) (node (lf 516151) (lf 14496235568) (lf 516151) (lf 516151)) (lf 131407344877742) (lf 94564442800163)) (node (node (lf 117659959222406) (lf 747682760361295894) (lf 117659959222406) (lf 117659959222406)) (lf 130306155323533) (lf 66528440393833) (lf 1144009971319816220)) (node (node (lf 57727649128485) (lf 1044943975603830854) (lf 57727649128485) (lf 57727649128485)) (lf 1558312547454173258) (lf 3473693) (lf 9372080988917983051816)) (node (node (lf 1466419) (lf 7969885227341442498568) (lf 1466419) (lf 1466419)) (lf 7449927751) (lf 3514795) (lf 7896125296833490157620)))) (node (node (node (node (lf 1204363) (lf 9371864823832450269238) (lf 1204363) (lf 1204363)) (node (lf 65424633258007) (lf 9076536752677232869390) (lf 65424633258007) (lf 65424633258007)) (lf 7047028777) (lf 3219847)) (node (node (lf 918828891447050372) (lf 1130517865075179532) (lf 918828891447050372) (lf 918828891447050372)) (lf 126457260597382) (lf 16577896691) (lf 1144014369366499382)) (node (node (lf 319523) (lf 1130533259848810532) (lf 319523) (lf 319523)) (lf 1728595) (lf 2056435) (lf 1117004865827602460)) (node (node (lf 15772000427) (lf 1130537660848177232) (lf 15772000427) (lf 15772000427)) (lf 8389369885) (lf 3457327) (lf 9150548925446248644652))) (node (node (node (lf 1220741) (lf 963882476886474828) (lf 1220741) (lf 1220741)) (node (lf 2039991) (lf 7969885235038023893014) (lf 2039991) (lf 2039991)) (lf 7315693613) (lf 100059182293020)) (node (node (lf 1712265) (lf 747682759824424974) (lf 1712265) (lf 1712265)) (lf 12101532535098593320968) (lf 139104933028069) (lf 1144052852273938499)) (node (node (lf 8412526040113757855906) (lf 1062940781927301158) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 12617969311018801217558) (lf 1148555360443678942) (lf 7379472340983537303592)) (node (node (lf 130303739076749) (lf 16846094424) (lf 130303739076749) (lf 130303739076749)) (lf 1990885) (lf 3547567) (lf 7896026214343152943150))) (node (node (node (lf 13355786375) (lf 698136016694919176) (lf 13355786375) (lf 13355786375)) (node (lf 1466523) (lf 118758262374436) (lf 1466523) (lf 1466523)) (lf 9298226494919463764140) (lf 92369916264488)) (node (node (lf 450583) (lf 738675560972320788) (lf 450583) (lf 450583)) (lf 1663051) (lf 140204444672231) (lf 963864884028997660)) (node (node (lf 8486322024707362447522) (lf 138004279394352) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 8120901719) (lf 3326217) (lf 819747497601056808)) (node (node (lf 91277957943850287122169870) (lf 15973179502) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1908965) (lf 3539287) (lf 1135002771931267118))) (node (node (node (lf 1006739467) (lf 1071941932593037320) (lf 1006739467) (lf 1006739467)) (node (lf 1040447) (lf 16509747248) (lf 1040447) (lf 1040447)) (lf 7449976937) (lf 1135001675037114412)) (node (node (lf 5972860937) (lf 1044920335768289302) (lf 5972860937) (lf 5972860937)) (lf 5436399631) (lf 1693419988264583256) (lf 98962489376796)) (node (node (lf 11342766245) (lf 1071965573368102982) (lf 11342766245) (lf 11342766245)) (lf 1810587) (lf 3408159) (lf 6715425585324827770924)) (node (node (lf 16308936883) (lf 114358336749576) (lf 16308936883) (lf 16308936883)) (lf 6912794663) (lf 3211625) (lf 9371864822732938641460)))) (node (node (node (node (lf 872488965) (lf 1116992771199860790) (lf 872488965) (lf 872488965)) (node (lf 11437512780695877238806) (lf 130851414065166) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1049465172316979368) (lf 3441021)) (node (node (lf 122887) (lf 1130531059214909452) (lf 122887) (lf 122887)) (lf 48933703852103) (lf 68727597867123) (lf 1144024264971190339)) (node (node (lf 1466531) (lf 11007123492) (lf 1466531) (lf 1466531)) (lf 1990867) (lf 14020088513050675216444) (lf 1117010363385823260)) (node (node (lf 26941055131685) (lf 16846028880) (lf 26941055131685) (lf 26941055131685)) (lf 17114587351) (lf 3391797) (lf 1144008871808598060))) (node (node (node (lf 1543577607) (lf 1117004865827766348) (lf 1543577607) (lf 1543577607)) (node (lf 2039977) (lf 129752439291926) (lf 2039977) (lf 2039977)) (lf 68726792233005) (lf 6442737692)) (node (node (lf 12013707411) (lf 936833944174329870) (lf 12013707411) (lf 12013707411)) (lf 119311039013063) (lf 16980549861) (lf 900812289282998300)) (node (node (lf 1368103) (lf 1098969578946330662) (lf 1368103) (lf 1368103)) (lf 135804250415255) (lf 3227907) (lf 9371720700947792756776)) (node (node (lf 129753983254668) (lf 1130534363923857512) (lf 129753983254668) (lf 129753983254668)) (lf 1892515) (lf 3342663) (lf 9371765740242601426990))) (node (node (node (lf 11208417415) (lf 1130494775062216712) (lf 11208417415) (lf 11208417415)) (node (lf 137450900242586) (lf 130852890460196) (lf 137450900242586) (lf 137450900242586)) (lf 909415) (lf 1144006675268616232)) (node (node (lf 5838659603) (lf 891797948303196180) (lf 5838659603) (lf 5838659603)) (lf 15772246155) (lf 140204310421687) (lf 1144008871808172060)) (node (node (lf 1384489) (lf 138004682096688) (lf 1384489) (lf 1384489)) (lf 8120901705) (lf 3375385) (lf 900812290893873192)) (node (node (lf 96218677297294) (lf 82472499068936) (lf 96218677297294) (lf 96218677297294)) (lf 15906676901) (lf 3490139) (lf 7896026217641687826484))) (node (node (node (lf 1155085) (lf 16845438984) (lf 1155085) (lf 1155085)) (node (lf 1679561) (lf 118760544075846) (lf 1679561) (lf 1679561)) (lf 7449944113) (lf 918833285130903604)) (node (node (lf 153937533632520) (lf 10403102742) (lf 153937533632520) (lf 153937533632520)) (lf 1504262754050588686) (lf 16712130793) (lf 918834384642424860)) (node (node (lf 128104447402121) (lf 13288824902) (lf 128104447402121) (lf 128104447402121)) (lf 1728715) (lf 3522847) (lf 9150395803058917769260)) (node (node (lf 1482805) (lf 129751499767816) (lf 1482805) (lf 1482805)) (lf 15638257831) (lf 3375473) (lf 9371909858729212428340))))) (node (node (node (node (node (lf 1106053) (lf 9372062981116543303732) (lf 1106053) (lf 1106053)) (node (lf 11363716799950764785684) (lf 6125057700878335901710) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 16577781927) (lf 3252619)) (node (node (lf 42334217805837) (lf 738675560435449868) (lf 42334217805837) (lf 42334217805837)) (node (lf 125358017413252) (lf 129756331606096) (lf 125358017413252) (lf 125358017413252)) (lf 7047094321) (lf 1135006070465912884)) (node (node (lf 1279072875734867980) (lf 137999715532836) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 6510223433) (lf 16712016089) (lf 1144014369366392860)) (node (node (lf 1044928033423917192) (lf 1044949473161969744) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9224371956932425629850) (lf 3162407) (lf 819749696624312364))) (node (node (node (lf 9463472261) (lf 9372080996614564446262) (lf 9463472261) (lf 9463472261)) (node (lf 16577388711) (lf 738672805482364950) (lf 16577388711) (lf 16577388711)) (lf 16040960235) (lf 3383707)) (node (node (lf 9597722761) (lf 1098963530625744908) (lf 9597722761) (lf 9597722761)) (lf 57729259986953) (lf 68727329300533) (lf 1117010363385823299)) (node (node (lf 88255274414894044026257412) (lf 1130512369261789222) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 2007189) (lf 1139548161054703836) (lf 139646433230876)) (node (node (lf 59926672416781) (lf 1071975468972752984) (lf 59926672416781) (lf 59926672416781)) (lf 193520556769360) (lf 3424567) (lf 7896017207143898185774))) (node (node (node (lf 4764852231) (lf 1117010363385905238) (lf 4764852231) (lf 4764852231)) (node (lf 1007677) (lf 972867685371478052) (lf 1007677) (lf 1007677)) (lf 139104127590573) (lf 139646432993308)) (node (node (lf 1946329093) (lf 1062934733740933134) (lf 1946329093) (lf 1946329093)) (lf 14027399305) (lf 69827109511255) (lf 1134999473395925020)) (node (node (lf 88859811120682653817520134) (lf 16845684774) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 9076798002144061472918) (lf 3482023) (lf 7895990182247599030312)) (node (node (lf 61026184060967) (lf 1130537662727225452) (lf 61026184060967) (lf 61026184060967)) (lf 7315726437) (lf 3359055) (lf 918829987938271278))) (node (node (node (lf 4899282953) (lf 936833943771676680) (lf 4899282953) (lf 4899282953)) (node (lf 8389107757) (lf 127554489745446) (lf 8389107757) (lf 8389107757)) (lf 140203773452463) (lf 900814494413422636)) (node (node (lf 100065692762246) (lf 1071941933398343700) (lf 100065692762246) (lf 100065692762246)) (lf 100344827939109294114947084) (lf 9372063017957968232630) (lf 95663954444316)) (node (node (lf 57727649128487) (lf 1130517868967493702) (lf 57727649128487) (lf 57727649128487)) (lf 761939) (lf 3375389) (lf 1116985074618466344)) (node (node (lf 3288719405) (lf 1044909887320358920) (lf 3288719405) (lf 3288719405)) (lf 7986815079) (lf 3440993) (lf 900818887963639860)))) (node (node (node (node (lf 1138823) (lf 918834385984782390) (lf 1138823) (lf 1138823)) (node (lf 16443154597) (lf 8560027918612425900046) (lf 16443154597) (lf 16443154597)) (lf 8121032807) (lf 3449251)) (node (node (lf 13758472331) (lf 137998104920076) (lf 13758472331) (lf 13758472331)) (node (lf 98531217821732469624815622) (lf 130857453863016) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1657385142991847472) (lf 100062001020963)) (node (node (lf 19193643022) (lf 1044925283906158628) (lf 19193643022) (lf 19193643022)) (lf 6510223433) (lf 1007723) (lf 1144024264971190300)) (node (node (lf 7181017131) (lf 1071971070926241872) (lf 7181017131) (lf 7181017131)) (lf 6510321693) (lf 3375405) (lf 7896125292435443646508))) (node (node (node (lf 11074117765) (lf 1144024264971386952) (lf 11074117765) (lf 11074117765)) (node (lf 12282405033) (lf 1044917583901753366) (lf 12282405033) (lf 12282405033)) (lf 1941613) (lf 92369915805724)) (node (node (lf 1712271) (lf 16845471756) (lf 1712271) (lf 1712271)) (lf 57730333745161) (lf 136905641320629) (lf 139646433230915)) (node (node (lf 125906229502117) (lf 1130522264866586662) (lf 125906229502117) (lf 125906229502117)) (lf 48934106488855) (lf 140204511772910) (lf 6420241649148895789096)) (node (node (lf 90673421238059478307651596) (lf 1130538760896692312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 106994141370981130044981282) (lf 3391803) (lf 9371756733043346669614))) (node (node (node (lf 9597689991) (lf 1144050653250650208) (lf 9597689991) (lf 9597689991)) (node (lf 417835) (lf 8560181053094384680996) (lf 417835) (lf 417835)) (lf 1135037413930598572) (lf 819747494782369827)) (node (node (lf 1237015) (lf 1107970730014720014) (lf 1237015) (lf 1237015)) (lf 128107668971721) (lf 113038991888536552793096246) (lf 819749693805658140)) (node (node (lf 100617059360903) (lf 138002668585008) (lf 100617059360903) (lf 100617059360903)) (lf 66526963769431) (lf 3178761) (lf 810740298346299432)) (node (node (lf 91276186993368266130636814) (lf 1130537662861443182) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 7852564517) (lf 3277139) (lf 963865984212058158))) (node (node (node (lf 11342520453) (lf 1130531058946473992) (lf 11342520453) (lf 11342520453)) (node (lf 8523341879) (lf 15570108464) (lf 8523341879) (lf 8523341879)) (lf 139654017663150) (lf 94568939520044)) (node (node (lf 1543675913) (lf 85222217875478) (lf 1543675913) (lf 1543675913)) (lf 15906480269) (lf 66528440393817) (lf 819754091852234780)) (node (node (lf 57727112224777) (lf 1130531063107223622) (lf 57727112224777) (lf 57727112224777)) (lf 1827037) (lf 3490077) (lf 6641611587432091074604)) (node (node (lf 3691421747) (lf 8560181037701221892104) (lf 3691421747) (lf 3691421747)) (lf 7449927719) (lf 3260771) (lf 918833286473154612)))) (node (node (node (node (lf 1335435) (lf 963870382258569270) (lf 1335435) (lf 1335435)) (node (lf 65424633159703) (lf 90169483231246) (lf 65424633159703) (lf 65424633159703)) (lf 108807751456828358694338600) (lf 3375485)) (node (node (lf 1171471) (lf 972862741059141644) (lf 1171471) (lf 1171471)) (lf 1035945575462789254) (lf 16577880275) (lf 109957605818403)) (node (node (lf 1351843) (lf 1071946881670430756) (lf 1351843) (lf 1351843)) (lf 5839151123) (lf 2056427) (lf 1135019264605519900)) (node (node (lf 11745452171) (lf 1107999867945271376) (lf 11745452171) (lf 11745452171)) (lf 1810637) (lf 3506479) (lf 9298122878036193493036))) (node (node (node (lf 1351813) (lf 9150548943038434689100) (lf 1351813) (lf 1351813)) (node (lf 16711606441) (lf 114359276273686) (lf 16711606441) (lf 16711606441)) (lf 8389501005) (lf 109955995164700)) (node (node (lf 114358739894408) (lf 85221681004558) (lf 114358739894408) (lf 114358739894408)) (lf 14027399367) (lf 16980582645) (lf 774711497837576220)) (node (node (lf 8412490009117514285188) (lf 1130533259983028262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12618104419557713788950) (lf 3162371) (lf 7895981175048344272936)) (node (node (lf 95119165653132) (lf 1062977065811017832) (lf 95119165653132) (lf 95119165653132)) (lf 1876131) (lf 3162439) (lf 819750796135940142))) (node (node (node (lf 10134610055) (lf 698139315229851656) (lf 10134610055) (lf 10134610055)) (node (lf 1400987) (lf 8781695104366632828964) (lf 1400987) (lf 1400987)) (lf 1135037413527748780) (lf 92365419733032)) (node (node (lf 712727) (lf 1130494775867523092) (lf 712727) (lf 712727)) (lf 630859) (lf 140204444672215) (lf 94564442800156)) (node (node (lf 8486285992611741450374) (lf 129752774836272) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 66526963769417) (lf 3178765) (lf 9297978760649094119464)) (node (node (lf 91277957943850287122137102) (lf 16846274670) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 15638241445) (lf 3359067) (lf 1144009971320225838))) (node (node (node (lf 5033271307) (lf 1130534357481406472) (lf 5033271307) (lf 5033271307)) (node (lf 581699) (lf 7969930297422576746566) (lf 581699) (lf 581699)) (lf 7449976913) (lf 810743593928343587)) (node (node (lf 153933104447496) (lf 1062934734277804054) (lf 153933104447496) (lf 153933104447496)) (lf 7449747471) (lf 1693419988264484952) (lf 1116991671687872540)) (node (node (lf 128104447402149) (lf 1130534361642156102) (lf 128104447402149) (lf 128104447402149)) (lf 1827027) (lf 3440927) (lf 7527082324569524437036)) (node (node (lf 12282388627) (lf 8560262102494514708488) (lf 12282388627) (lf 12282388627)) (lf 16040927463) (lf 3309929) (lf 963869282746941492)))) (node (node (node (node (lf 1409359877) (lf 1135007169977778230) (lf 1409359877) (lf 1409359877)) (node (lf 11437512784544503480342) (lf 6051207677487115059220) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 9150634525732254580904) (lf 3473789)) (node (node (lf 385039) (lf 1062934733606715404) (lf 385039) (lf 385039)) (lf 57729796874311) (lf 66528306159669) (lf 112156629106755)) (node (node (lf 1351717) (lf 16845668388) (lf 1351717) (lf 1351717)) (lf 16309215443) (lf 14020088513050138345532) (lf 1135024762163740700)) (node (node (lf 26941055131661) (lf 1044953871208480856) (lf 26941055131661) (lf 26941055131661)) (lf 1585320401323098192) (lf 3424565) (lf 9298276000423524368428))) (node (node (node (lf 2617319431) (lf 1135019264605683788) (lf 2617319431) (lf 2617319431)) (node (lf 136351657132200) (lf 130851950936086) (lf 136351657132200) (lf 136351657132200)) (lf 139104127639757) (lf 6442999836)) (node (node (lf 7748434236364146507923) (lf 1130517865209397262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 128107132035271) (lf 139104664461493) (lf 918826688060915740)) (node (node (lf 30239724216359) (lf 1130537658029604902) (lf 30239724216359) (lf 30239724216359)) (lf 135804116066455) (lf 3260675) (lf 6641611585233067819048)) (node (node (lf 1433647) (lf 1099005862830047336) (lf 1433647) (lf 1433647)) (lf 1990891) (lf 3457353) (lf 900815589428756526))) (node (node (node (lf 13355901063) (lf 85221278351368) (lf 13355901063) (lf 13355901063)) (node (lf 4094074925) (lf 1044926379994775590) (lf 4094074925) (lf 4094074925)) (lf 1040495) (lf 783720904101576748)) (node (node (lf 3691175943) (lf 1130512368053829652) (lf 3691175943) (lf 3691175943)) (lf 1679437) (lf 140204310323415) (lf 810743593928343580)) (node (node (lf 26940786663461) (lf 135250333057072) (lf 26940786663461) (lf 26940786663461)) (lf 14564384969) (lf 3408153) (lf 9150485872852442087464)) (node (node (lf 130853629149350) (lf 738665108900970504) (lf 130853629149350) (lf 130853629149350)) (lf 2007269) (lf 3539291) (lf 819754094670823476))) (node (node (node (lf 24740957888523) (lf 698136016963354636) (lf 24740957888523) (lf 24740957888523)) (node (lf 13758963845) (lf 130855172161606) (lf 13758963845) (lf 13758963845)) (lf 7449747505) (lf 963869282075697204)) (node (node (lf 1269907) (lf 10067337238) (lf 1269907) (lf 1269907)) (lf 1504262754050555918) (lf 16712130777) (lf 963870381587218460)) (node (node (lf 11342749833) (lf 13288562758) (lf 11342749833) (lf 11342749833)) (lf 2056403) (lf 3178789) (lf 9297969755648862617644)) (node (node (lf 64324987412517) (lf 130851011411976) (lf 64324987412517) (lf 64324987412517)) (lf 16577847527) (lf 3457393) (lf 1116991671688233012))))) (node (node (node (node (node (lf 1138821) (lf 9372080995515052818484) (lf 1138821) (lf 1138821)) (node (lf 11363716799950764670996) (lf 738668407435853838) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 15503777959) (lf 3277175)) (node (node (lf 9887652997285959254020) (lf 1130493675819008012) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1630279) (lf 130855843250256) (lf 1630279) (lf 1630279)) (lf 1657385143260479568) (lf 1144013269854748707)) (node (node (lf 157234323701774) (lf 891802896575283236) (lf 157234323701774) (lf 157234323701774)) (lf 663625) (lf 2056315) (lf 109957605818396)) (node (node (lf 1400875) (lf 1130531063778312272) (lf 1400875) (lf 1400875)) (lf 1810525) (lf 3211559) (lf 9297978762848117375020))) (node (node (node (lf 10000343173) (lf 963880277863219272) (lf 10000343173) (lf 10000343173)) (node (lf 16577388695) (lf 747680004737122326) (lf 16577388695) (lf 16577388695)) (lf 15906726059) (lf 3408255)) (node (node (lf 1171597) (lf 1130537656284774412) (lf 1171597) (lf 1171597)) (lf 57730333810761) (lf 13724918087124272316468) (lf 1135024762163740739)) (node (node (lf 99517413531813) (lf 936839992360697894) (lf 99517413531813) (lf 99517413531813)) (lf 1098999269854691476) (lf 1720444884832141422) (lf 1135043453861691420)) (node (node (lf 59926403915789) (lf 1130534362850115672) (lf 59926403915789) (lf 59926403915789)) (lf 843877) (lf 3473719) (lf 810743596881182766))) (node (node (node (lf 2617434119) (lf 1135024762163822678) (lf 2617434119) (lf 2617434119)) (node (lf 516147) (lf 1044925280483147812) (lf 516147) (lf 516147)) (lf 130307497500845) (lf 774711505823563816)) (node (node (lf 3557007381) (lf 1071941932995690510) (lf 3557007381) (lf 3557007381)) (lf 15638143177) (lf 69827109511223) (lf 1144006672784883740)) (node (node (lf 100617059377319) (lf 108862053597232) (lf 100617059377319) (lf 100617059377319)) (lf 9076798001593970114710) (lf 3514795) (lf 783718700582027304)) (node (node (lf 61026184060943) (lf 15838961772) (lf 61026184060943) (lf 61026184060943)) (lf 7852597349) (lf 3408207) (lf 9150503890549486485550))) (node (node (node (lf 9740205152082650513412) (lf 1130517864806744072) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8389107741) (lf 130853024677926) (lf 8389107741) (lf 8389107741)) (lf 139654017663206) (lf 918828892922937388)) (node (node (lf 117657878806662) (lf 16845537300) (lf 117657878806662) (lf 117657878806662)) (lf 15906513101) (lf 9372063017957162926262) (lf 1116988373152940060)) (node (node (lf 57727112241161) (lf 972886381565771846) (lf 57727112241161) (lf 57727112241161)) (lf 761931) (lf 3391773) (lf 1134999473396383784)) (node (node (lf 3288719401) (lf 9127198728) (lf 3288719401) (lf 3288719401)) (lf 7047274567) (lf 3473761) (lf 9298059832039456702516)))) (node (node (node (node (lf 1204359) (lf 9150503894947532996662) (lf 1204359) (lf 1204359)) (node (lf 1098977826827436180) (lf 8781388847497343172622) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 8121032777) (lf 3506553)) (node (node (lf 11610988677) (lf 891797947766325260) (lf 11610988677) (lf 11610988677)) (node (lf 126458200129735) (lf 135255768875116) (lf 126458200129735) (lf 126458200129735)) (lf 1657384043480219696) (lf 100062001127478)) (node (node (lf 157234323701774) (lf 1130531060825522212) (lf 157234323701774) (lf 157234323701774)) (lf 14027432137) (lf 2072827) (lf 963882476215304220)) (node (node (lf 11745468587) (lf 1130534362313244752) (lf 11745468587) (lf 11745468587)) (lf 8389369933) (lf 3391789) (lf 918828888426643500))) (node (node (node (lf 1155205) (lf 9372062992111659581512) (lf 1155205) (lf 1155205)) (node (lf 16711606453) (lf 1062931982679670806) (lf 16711606453) (lf 16711606453)) (lf 7315742797) (lf 94568939094044)) (node (node (lf 1155209) (lf 698140415144149006) (lf 1155209) (lf 1155209)) (lf 12101532535098593321030) (lf 16980549875) (lf 1135043453861691459)) (node (node (lf 125905692565637) (lf 1044926383417786406) (lf 125905692565637) (lf 125905692565637)) (lf 65426781003847) (lf 140204511772894) (lf 6641602578033813061672)) (node (node (lf 90673421238059478307602444) (lf 14496784472) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1892581) (lf 3506491) (lf 7379517380278345973806))) (node (node (node (lf 10134560903) (lf 1144052852273938528) (lf 10134560903) (lf 10134560903)) (node (lf 11585104751533025017898) (lf 108862657576996) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 1067481769849749676) (lf 819747502097350696)) (node (node (lf 188435) (lf 10403037198) (lf 188435) (lf 188435)) (lf 128107668906121) (lf 113039213249465437307715638) (lf 900814488306286620)) (node (node (lf 127005875364007) (lf 138003205521456) (lf 127005875364007) (lf 127005875364007)) (lf 6510288983) (lf 3211529) (lf 9297969753449839362088)) (node (node (lf 91277957943850287122169894) (lf 1108016360619688046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15906709733) (lf 3359063) (lf 9150548926545760272430))) (node (node (node (lf 13490266249) (lf 1062934733338279944) (lf 13490266249) (lf 13490266249)) (node (lf 516143) (lf 15838576688) (lf 516143) (lf 516143)) (lf 139654017630382) (lf 94564442988588)) (node (node (lf 5972877333) (lf 891797948437413910) (lf 5972877333) (lf 5972877333)) (lf 8707854109071898132620) (lf 66528440295513) (lf 918833285130780700)) (node (node (lf 57727649128457) (lf 1062958374113345606) (lf 57727649128457) (lf 57727649128457)) (lf 1810635) (lf 3522845) (lf 6715398563727063498796)) (node (node (lf 12282405043) (lf 7969930263337716285448) (lf 12282405043) (lf 12282405043)) (lf 7986798663) (lf 3342691) (lf 9150503893848021368884)))) (node (node (node (node (lf 729663413244969092) (lf 9298122883533751631926) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11437260579116744491030) (lf 91268994875406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1117020816129425608) (lf 3391869)) (node (node (lf 3154239499) (lf 1130522263121756172) (lf 3154239499) (lf 3154239499)) (lf 126458200121478) (lf 9224480056519836713138) (lf 109957605818435)) (node (node (lf 1368227) (lf 1098968479434702884) (lf 1368227) (lf 1368227)) (lf 12470512451469747699730) (lf 2072701) (lf 1144026463994478620)) (node (node (lf 15772016811) (lf 1130538760359821392) (lf 15772016811) (lf 15772016811)) (lf 2072797) (lf 3522863) (lf 1116987273641721900))) (node (node (node (lf 1105927) (lf 9298122895628379537484) (lf 1105927) (lf 1105927)) (node (lf 1482921) (lf 118757322850326) (lf 1482921) (lf 1482921)) (lf 8389500973) (lf 112155286855708)) (node (node (lf 1543675923) (lf 137998239137806) (lf 1543675923) (lf 1543675923)) (lf 15638012103) (lf 139104933028021) (lf 783718697226534940)) (node (node (lf 8412526037914533249156) (lf 1071947981182058534) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 135804250415303) (lf 3195139) (lf 774711501327269928)) (node (node (lf 129753983303844) (lf 1130533264412213352) (lf 129753983303844) (lf 129753983303844)) (lf 1925351) (lf 3260743) (lf 9150404811357684154414))) (node (node (node (lf 11208351879) (lf 738675560167014408) (lf 11208351879) (lf 11208351879)) (node (lf 2056363) (lf 127554355527716) (lf 2056363) (lf 2056363)) (lf 1957999) (lf 1116985077504344104)) (node (node (lf 5838921751) (lf 85222083657748) (lf 5838921751) (lf 5838921751)) (lf 15772262603) (lf 136905775440055) (lf 1116987273641295900)) (node (node (lf 8486322021408760414342) (lf 138004547862576) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 6510288969) (lf 3195149) (lf 9371765736944066543656)) (node (node (lf 131403384971431) (lf 16375832692) (lf 131403384971431) (lf 131403384971431)) (lf 16443613413) (lf 3391835) (lf 9372062977818008420398))) (node (node (node (lf 9597722763) (lf 1098963530357309448) (lf 9597722763) (lf 9597722763)) (node (lf 614467) (lf 8560226107782356140102) (lf 614467) (lf 614467)) (lf 7449976881) (lf 95663954616366)) (node (node (lf 153937533648916) (lf 1071941933532561430) (lf 153937533648916) (lf 153937533648916)) (lf 7449665551) (lf 1693419988130267224) (lf 1135006070465789980)) (node (node (lf 11342766217) (lf 1130537660177088582) (lf 11342766217) (lf 11342766217)) (lf 2056415) (lf 3473695) (lf 7896017206044386557996)) (node (node (lf 16308953267) (lf 118756383326216) (lf 16308953267) (lf 16308953267)) (lf 16577798375) (lf 3457387) (lf 9150548929844295155764)))) (node (node (node (node (lf 2483101701) (lf 1144014369366736950) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730988573316399126) (lf 891794094777827348) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1117020816129196200) (lf 3506557)) (node (node (lf 11745222795) (lf 1130533258238197772) (lf 11745222795) (lf 11745222795)) (lf 44535120453641) (lf 68727329415221) (lf 1135019264605519939)) (node (node (lf 29140078370853) (lf 91269867372582) (lf 29140078370853) (lf 29140078370853)) (lf 14430134419) (lf 139105000128748) (lf 1144031961552699420)) (node (node (lf 24741897609229) (lf 1130531064315183192) (lf 24741897609229) (lf 24741897609229)) (lf 1585320401323098192) (lf 3473717) (lf 9372062976718496792620))) (node (node (node (lf 4764803079) (lf 1144026463994642508) (lf 4764803079) (lf 4764803079)) (node (lf 516157) (lf 747687701318516772) (lf 516157) (lf 516157)) (lf 139104127639725) (lf 136347495456796)) (node (node (lf 1220629) (lf 972862741193359374) (lf 1220629) (lf 1220629)) (lf 128106595147913) (lf 16980549813) (lf 963862685005709340)) (node (node (lf 30239321546759) (lf 1107976778201088038) (lf 30239321546759) (lf 30239321546759)) (lf 9076798002144061571270) (lf 3326211) (lf 6715398561528040243240)) (node (node (lf 26941189349415) (lf 1108013062084804712) (lf 26941189349415) (lf 26941189349415)) (lf 1925283) (lf 3375437) (lf 9150485876150976970798))) (node (node (node (lf 13356032135) (lf 137997836484616) (lf 13356032135) (lf 13356032135)) (node (lf 4094074909) (lf 11140464678) (lf 4094074909) (lf 4094074909)) (lf 8523735087) (lf 810742494416699427)) (node (node (lf 5838659591) (lf 936833944576983060) (lf 5838659591) (lf 5838659591)) (lf 59928820162573) (lf 140204310323383) (lf 819750793317302300)) (node (node (lf 22542605918217) (lf 1269808) (lf 22542605918217) (lf 22542605918217)) (lf 16711885015) (lf 3424537) (lf 9298059825442386935848)) (node (node (lf 130853629149326) (lf 90169080578056) (lf 130853629149326) (lf 130853629149326)) (lf 16443547813) (lf 3318163) (lf 9150404814656219037748))) (node (node (node (lf 42333143932939) (lf 698139315498287116) (lf 42333143932939) (lf 42333143932939)) (node (lf 1646725) (lf 8560262142076933308496) (lf 1646725) (lf 1646725)) (lf 7315726417) (lf 98962489376803)) (node (node (lf 1269899) (lf 747687708499165220) (lf 1269899) (lf 1269899)) (lf 1712209) (lf 136905641238745) (lf 100062001020956)) (node (node (lf 15637749925) (lf 16845946950) (lf 15637749925) (lf 15637749925)) (lf 1728667) (lf 3195173) (lf 9371756731943835041836)) (node (node (lf 64324987297813) (lf 130851279847436) (lf 64324987297813) (lf 64324987297813)) (lf 16040911047) (lf 3482023) (lf 1135006070466150452))))))
set_option maxRecDepth 524288 in
private def p19209 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1866027829114a217fc1798617941a12145034613860e2942308ca9b0215010e02181c307d2050a306c3d90509181e17982f1141d17fe5218485149917e610880e8852b0fe414a458587e216120acc11702b117de1508b6c8bdf00e45b445ed807a2d221bac04b06e917ae13a8b428bd3044457b443b8a1210ea2efc50f162517761e98616824b044409241238222048a0a0c11302810a3613a828c8287044c0a145298a1614a22edc509154d16ce2848ac28a37142428d451d8a121472295c50b0a55162e2d9858a8af716cc2bd456f8b6615ba2b1c5b30ac516b62f585ac8b6317ac2f4453f8b6214fa2a9c5b10aa516e62ef85b8884717fc21145c38bfe170a2dec5ff0b791676306859c8a7b186429e424f8c32093a2e0c6190b81173631285cc8b4318942d043178bf20c5a2ecc5f90c0d155e30985568a6b184429a44238bee108a1d6c5ef0759175e2f683ac86d717741b545d58bb20daa2e6c5d506d516b62ed836a8a7b175c1b543178b9a0c5a127c5ad049d000e29e80028a7714ec00145358a6a000a29fc53f00052d360258b4c968b0a8c5a244e7822a139a18dc513063504861e581208a47143c2914ae380ba2b8a05ec0fd0179125e28984968a5f144429745318a2214c20aac11702a9054e08b81528273045409c4137822a04da099c115026504d608a813482a3045c0a8442b8a2a10aa290c50f0a41147e287851e83f3046c0fc4131822a04c2292c50f0a49165e133859695f3016c57c4aaf87322aba174c2e905092dd615c829296e70ffc1494b5d884a112a2d7c3d916b905de015817700e115b62b6824f0bd616ba5b8c22104b52dbe1cd853296a7045c5a94b6b84ea2daa0a2c11302892db61e384f116652dae196828c868b044c1a24b6987d22d225a9c40516a52bc62038af08aa3177c2a880668c0b017c3024b67872a0c9a5b2c299052516ae31285ab049d2d26089816316912d8e1e78b5488ab045c22a4b5785962d5a5aec02f16b92d861dd801686eb09d410a8b43169a0dd42dc4b5f879e00bc15b8b5d85da0a125adc3fb08312d6626883c2968b00fc5a24157822e055a5abc3d308392d56212844e96a708940ab4b51884a11aa5a7c5670ae52d3608983f302892be61fd8af896970fd42354b498386050a5a3c1bd01452d1613a83ef06560a32266c49109990dd62ef8588844f089c0724345838a050a1a1c34306ea0d12249c05f15b10f7624983dd07852cde10a8b3696870fbc198828c9683177c2a84b3f809e01c259ec3d10a02107259bc113166d2cee0de846c9673002400280e4966f0fa40238144966b01641494acb952a042a22ac05f159503ae16183d3082d03a6075800f01d102e605c80ca88a311541d884508b2317fc2c84b3387ce1052273c3e1027113961ec8abc8243044401181a702410ee627283b909cd169630685a486370c6c24b4b318232064400b4b2f84ea012c14646038bf2180a0f7c1ef04b52cb612a81b49657045c20083c2965311bc2a64585853e1612593c0670aff15fc309854e964b11bc2f845858b0a2c9403345b580ce16d4592c6110a992c8e155829d10c52c860c781da892b0f0c28984950709161613a81130b0a16d40a284c90519185e16384168c170fd420c45418c2e15042f183a08a87150c3054b1f8c2216d258ec11102412c6e18384868a33142428c4b1983b611aa58bc50904c2146258acaa508d52c4e25f8520962314441cd84e10a5d2c3e296822503c12c3613580d302152c2e137809d02192c2625d84af078510ee132843b0a392c1e2128b00960b0cd42e885748a470e642914b03861211745434b018a1e1484291849307ae0f0a29cc11500520f7c106817d026d14de00185390a6d2bee02e8afa95ff0e8c2958afd952617822afc60d0abd2bee19e8403052d2be608b822302f2055a57bc3c902412bd60fb825a95e70e541774af186720a5a299c5110a652bbe08a8035002d2bb618c838495c30adc5704aeb9192231c1c24ae995ca17ca573c3e1006a0a12572c6130afd2b8e19c82bb05210af615e8ae187f20a4a562c0bb04b501e607f80788ae32b142b84adf880e077256ec393071a1e6256acad50ae12b6e22b81de954315142bb45c9954217220acc51102b21004202853295b3101c1494ad7822e05622e2c5c515ab18942f04ad3831e077a568cac70745181620382968ab318142ac4acf8c4a1712566c50f0a452b2e20381568b9f18942e74ac98ace178a2a2c5450b91163e30c858e958f2a742f14ac58c4a18522e8c5430ba114b6288852c95871284130851a9583104408f8a46957f2aec55ec425089910860c781dc883f107c1d7842095770ebc1d884669573151c30f4ab780f6188e2168ab08bf7188c31285fa8bfb15142fe4aa784c62a9a55aca930c29149e285845d0a4d2ab612f8aac9567046408d825a9563063c0dc4aaf8a1e112429245978a12165a556c5090726128428d45678c32159a2cdc6190b352aae1048aa4955302fc24c8326954f0e4c21b851c954b063c12d4aa38726040a2a5c54b0b9e0cd22cbc3930a3511be308858488db11b41db846e8a9315242cb4aa18bfe18a22c9c5ff0b252a7e18c8326953b186430b4a998a162a6254dc6250ae12a6622e82730a562a5e0868a958c5615e62f585789527189431145478a8e15b2548c3090745) (ReplayFast.packedGroup 6 0xb7c15ec481130901fe0d2889d0106006412a81b907060dcc1298be3023a04441e58169142615f45f482bd05de177413a803f164e0a7c4c88033041e237c0ff86cb0eea01fc06085348bbb018c00c85dd053202d45a4897a8bbb05a41e58a130b062d042c08559034a2c9c561800101120b7c45d8963056e2d2215ecbe302d20f2c509858316822274041801901fe0af42ee8b27158600fc01e88b916d2248a2eec97b054626bc1fa85050bb92fa60b483cb142616042ac83f5034a00641e88be90112000459382990a02105a5f5cbeb12c60aa44b34beb853e0a8c4c04be980660b7c1908be511be03cc4c04be587ea14040754be381fa03fc577891a97bf03fc5b449d3806a00ac42b489d88ee274a334c0ad10a5039607e80ed11ee08c4072408381fa03fc577808288372f8c5ef889c8107106c0418255037203f407f8017022e07744aa8a4317c22f8c334889c97c706840d289109487290c0e381c3126d290e1c1837906e60dfc45981c515d5255607f80a28837020c12a81b901fa03fc4aa888b12b2240c0d38017022e077448f8be10396028c45a408384aa06e41c180fd06e603fc04189551116231448181a717c60bbc00b81170776247c20d815b148604844a3857d07e6012c2378143037a028c04e88b48837045c48f83bb076a191c0b0841b12a12f8e48181a701fa03fc33382df1296005c08b83b5123e0a1416282c310ba06140af8646918b03f407f8aee8cd3222443e88850386068c5f040838cd203f407f8083034606944628884968f095458c4a4d81fe028c0de8a4c918b045400b466781fa03fc3338016810719a412a81b917ca0e0c07e837301fe2bbc00b83bb118a2d1c177866717ce191c521806f053218bc218830311222194528896301062f8a5f3c989059621665f3815d02d221625f3c8ff02c6215a5a3c2c3058a06143238989931205ac0b288fe931324340ae892e918b03fc07e8017076a2f941c18373050a0bbc07f80fd002e0efc1dd825508d602b40ed466984aa06e45f280fd06f203fc44e8933002e04541da83bb077e24440d0815d0c8e290c4b789890cca0a2446286690b0e2b9456b89b5082e119c26a852e9313045412a81b907060dcc4c4866705de0b0c162818493130454037818505860c0c4c44a4385260ae415b8184918b03fc1f9804b1486050c5a388c497cb03f407f8117002d2f8e01f8b2697c303f407f865d002d2f7e0d1888497bb035408445df872e177a5edc08502092f4e1808389010a04145c38bd288531454214838497b3046408b81da97af0e345c54bd58a160e3429e4bd387120b925e8c4b1097a0f0a5e7cb8915fa0e825e6cac90741090e08681af95aa0e820d5c1af048606aa5e5ca9317552e3e26a839b0a5d10ee1c48b8f08752f262508265086e146430d861d0b3a16441014bc7880a054a18fc38b0b6502f618f80bc978b117c5e1c2730a552f0620881e914d92efe20884f68a930e6c29841d3813a074c2a482fa977b0e3c28e4ac183d22b0256dc09515b516362d5858d035116562ca81d29777016c0a84bb987b604ca5dbc24f0b46085a2cac5790b29080e0f4811f035209341014bb583da080a5d9c13307be0f6c2924bb1952614a25d7c38f08750b9616a82e4896f12dc2904bad886a1472307c5b10c1d2ea60478ba8975709cc2944ba98116005a5d3c5ad0c3d2e96193837b05dd2e8e16a82e09743104427a4b9f8b4a15d25cec40102a52e6e549852a94bb057c52e4b99829a02840ed452988ba14aa262c4c50a51043e04e810e972f06d41ed8136972b0b5417d4b9380ae005a5c8c5930b4d2e3e30f85b107392e3655082fa9717031c08145c98a56172417d44cb899614a25c4c26d098e14a2158c2890561172e1fd81528a9315242e54b878b8615aa5c2c3df02652e0e0da819308951836019860c9703051c0ed4b7f846208cc20f4b7d87aa04ca5bdc3d516f300a409a4b7787e6050a593cb27142517e62fc8b4c96db035c5a64b6b803e2c9c56b4b6983b2028a5a4c05916e515462a8858896870f8401a813696270f8416082e894ab00c452a417582ea04da57bc05b0446055a56bc3c914252b0e00d803900cd2a9e15a82e887db082c06542e9805e0ba21a2c3ed068929560bf83d5149f082c09b441b8586106a215c2d7085529360338a499652050a0aac40702a9285629a85558aaa0222509c02303422c72508c3df026d282e0148070941301440384a0587c204d2500c0290261185e1f481670285184e0ec840115ad01260248b6a8bff12ac1e145b7874214f42f142bf83ee0c6a14bc1970785011e1db844a8013285452882f314a2002452782bf00a60a5c2428046852f014c5238479052e2922266cabb0c150f761fa83cf08310a5e1ff8296852b17342b24177884a0f72023c2f5052e0ffc52a4009801201440bb40098c26002452885ff052a185c5008a051412181c1fa8183167a28440238a0f1415011e1f98047065a0a342db85d9083e13a427d8a13042a133230bca5105e617fc14a8a4e8bff29442ff86169213035c14645ff9212294417985fe8eb303543ac4a438386050a507c505083d283601583d3050910761fb84fb0839281e05b802100e614da484c05305210a5602982948c33241c484838480131864004804f01cd18961e7841a8c33013c30c818300e1)) (q (ReplayFast.packedGroup 6 0x293443e403b807609f412a811d036a184c3c586668c27095408e81b501fa03fc141801704f6199213ec95f00fe00040728451008a0e0c12a837906e60dfc46281b50c32006c1e782f1122a10945b1844d01d609f201dc01b12be01fc00080e508a203f407f81a10076153458f8aef07060de41b9837f0c3200fc13e817915f22d4c47485eb123109f601f885911fe0bcc1f98a4d116103ae1fa80fd06e603fc08b8b2b002e09f407584168077257c03f800101ca1144309803f007a00ec4918af911dd184e00d861300cd229647780ed11b5184e0f4895e8c1b245452a88e488a303f407f889908a206843064451913221ac4c2896b01fa03fc228860d95de2432228c303007e0a7c00d80ff02d20bc40338b271372153c1d38557024a230452680a303b224ba072c00101ca2b8443580ff01fa045c00b803311c203b44798af108a117ce07688f282ab0f3c129837f084a0f741e1850109f6125a091c06716520d12075c4ab0a410396570828700fe00044af80fd01fe22644358985125e006c0b1803d08fa26e4577890d016a177459383a7149901fe000895f01ca01fc44c89b910d6006c07581550c1a24bc0b1803d068a16245a080670532048c46085f3006615f2306c0fd01fe045c01980168be72d94561415581d6000403f886b12be226407289b904aa03f407f85f30246077c46081c702aa2bbc0da890d03422334396415582b6058c0aa892e8be7238415d845181e62672075c00100fe25ac000807f01ca26e417b80ad1181020e49b892305ee22ca03fc0ff01fa09541f28045079e0dcc1bf82e7058618342278451076e020c03f80ea89ff0dcc27f45b5803e006c44240e5808a039409044ef807e16d45a243e595de06d21e4c4d108cd039612a88c503690006022825501fa03fc072800115de06d4090400181ca000414c83c910ca0a74465886087930004072829905560a94465896281cb0394000895f09de0aac45240e580020a644af804504aa23140da83c9055a0a940728895111e0b9c30683e481cb05bc129847b122a26940d082e70c1a239419089cb041e03940ff872e89df11ec439412384aa03fc0518adf1669000607e80ff15de0002073c47b12e50006073895f008a09540da847b00022284090c3d909dd00064af847b01ce048c0b780010242184c01f8b6b123504864af816f07060de41b9837f0be6048448a8b6b007202b457545f38be6242a466cad90309039e4af80e7090a2242073c0fd01fe2bbc07348a588f62632073c95f024605bc00088a50c26233456b847b0be6160c5a0848501ce2632466c95f090a2942465cb490169229600d816f01fe0f9c01f8b6b14a20bc417989151162293405181d911fd184e0b7838306f20dcc1bf861916d611ec01e8039007625cc49188b911de088c30945f382de2dac23d803d007226944958bdf117d039e00d8ac300ce00f401d80e711d62f7c45743e590fe03b40738882879321cc23d895e844f05ac56b412392be011412a80fd01fe2bbc0da847b10e610941ec844f05ce1214432400190f2089c4af816f008a095407e80ff15de06d400088850792007c1f285f315ca048c0fd80f101e6220c43f803301710f9607f80fd15de22141e4847b16661214450888f13222242000c3d902de22941f28000914b03fc07e8aef07b211ec242891514a213be1738b5487cb0f2456b8ae907c9000600d816f03422b5c5b5847b0b02160c000803f007a15645a0808905ba113c471842512e5089e4af816f01fa03fc27884ef15de233411388a5122e2dac23d803d0072272c49d88cb044a184a466c16f115224645b5847b007a00e44e7893f17be2332113c32501fa03c4079822711a11016202840107fa24fa202c9cf080a24da471c0ff11c624fc4e788a916d22b0c46648e395f603c447d48ab884a2caa44ec161120521de1ec885087cb0f94277841486730edc22740e781fa0ce4073486f825606d242ac15b02da293c481485387b20b04428c2e7050913fe27f85208cd3105c25ac4b50a4115f607e80ff16c1106e45a82f712b10f2e0ee80a2858f251c178894a84ff0f3c166841681070b1c1b982e709fe1484228407f896a0c9a022c95f0106011403f412185762dca03fc019006a00ac019841b122221bc471816904fe03cc4d080ed11ea01fc4da85e90afa11bc07e8b3901ce084419c822312de2d34499407f81da23d45bf8b38808b020c01580450106227403f812100660f2c240886a87970dcc1bf8be5064d04960398088808b020c03f802b008a04862418864808b020c44e807f005621440d2801913a6044401982c110aa04841608b7310c209d402280ad10a601cc4554045808a19a2090c3cb023a0694090812502b621640b581ff080221ac59e88769157284c42a48518056214227fc3d109fe105a03fc07f11550af61f98a4c80ff2274041807f057a26bc01f8be3090223044aa81bd03b224bc0b183f30286161c5728121006a24325f1c03f04ea069400c8073090200d4019890d11c204440b48121142715f42c085350ab2030404349af932212044b5499187fe0ad414942bd857a01fc031889d0106006407f80b5090626144b1816f16920a6405181d9124e00f41f48a4c8bbb0a641558b4912d50af61c1837305de01fc0d2808304aa06e42ee82bd053e1e2e13f878a8bbb) (ReplayFast.packedGroup 6 0xb744df80db9602112a01dc859000200dc07289c704aa16d41f680670a9e15345728b1f007609d40a581db029a077c02d8149083625444868899118223cc0888b2700e614dc1d380db0519106e13a8001006e03942da80670a9a2c7c59683e7051a106c458888511d201cc06d80e10c9a14d220dc001006e0394033854d163e0f9c14682750a9e044420d88b5111623b403980db0a6d106e07289c716d612140908890807725ac4a3803b0bd2241a0a5c0010e5a018c0c2814b006e03944e3885907da1d0c44e887308362dac462c47b114122765a889c68e87000403181850296016c01b80e50b6a271c42c83ed00ce153458f801112a2243444c88c111e62c9c17b85eb079a26e44df817782ee26f21f6cb2d000200141f68743054a217644e829f13091d0e4b582ab12c60484073472d965a2164000800500c603944e380b510ba106c3a1889d007622e404e872c913b0a94151885313391d0e072885910ba0e0c1bc8063016a2cb41b9837f0e86227443986188e871adc3968741061e098c3a1489d800200dc2da80670a9e2b9420d846103ca17a44dc487391620bdc48a441b8836251a42ec063016a2cb409089c68e871d1c5e9874290b300040318059016a000400289c710af0ad443b4855925e11ec49b4851856a089a39ac0590169036645d88f11122249c036801b00e6070c06c406d80ce2b0c03645f38532089a228cad10a3908be5488ac70a39089e1738ae682a7249c0e188ba81cb271c004c15b01ca002411783db068e000400281370416089c02d815302de17cc470415381ca0024113815b045e0d1c000805b02a508be117895102da240a117c16f02d22432004c00910f1054e072815b11da25440b6890307b60d1c000800510aa03b446b40e5801221e407283fb08a1039639a815b068e000400283cf026e002443c80e5083208bc228825500ae077c0a94347805a0d1a39ac00910f2246c0b4895e883b216448f890302be2172078c2ed012500ce485811701fa03fc019801700b603c4474434787b606cc09a433180d6008a052c0a5000100260ad80090046014402788eb11da05940ae88f311d2295429c873484fb053c114400980120014012800081d703f407f83bf002d008e05980af0045002613e80b302b6002403880eb022e215a004c3d9019a056c1bc837f009a0144029885710a2039420e8347001221cc0ae8927066222ca439c94b066222d2428c98910a1215e1658be710a3254444e891e84fb02cc0ad825506f20f6c29c8137026a082c0d98001009a01440ed873504fa1094236878b0a5d09f6000804d00a209f44288053066109f613e88b490a3252c493816513091e2e1fe846a8e6b0dcc1bf82cb141e0c9a06cc0d90a9919a607e80ff022e017c00b43a987e624245a6415180b6088c0a840d9822611bc0a181410752036429a466781420002332c05912a9177614f85dc8cbb252c4c68345124d181e47b80f1134916061c982670a3911464af816312850fb64a882a5128d0f9604e874087970a14198c2f505e625ca162c3930a390a161c1837906e60dfc45d8aeb05e222e213ec8c102ca22ca113c227123e05bc497422782c6059c4a8415597122a54586412587ee13ec20c40e580220fd40aa407f87fe2d42037cae705ce06e2036c0fd003a16d41f6887e808b0f6401582c510a1000601180b30001008e0008023022e03aa011c07f004500ee1c1837906e60dfc44781a10c31008e0368255118a06d4000895f008a076c072827d14860af44c48331004606841e582270b0215641ec802b007601bc14282dd024a22e4015857d16e90f2e46081c3125d0cc647f81c311610af62128b4a84fb257c072825503b601b446281b5000209f41dd865d03422dd4483429391fe2624021890c84fb0004075c0fd01fe00ac00b40e584aa076c03688c50002257c447888910fa22140ae81c301fa03fc015857d002e0a4c037864880db01b403f80e504aa01fc46281b500da00044af825503b603f407f802b0afa005c1df846b148619740d0860681cb0bcc43e407f81560002036c00101fa03fc03681150052005a036c927112200044af8255036a29440d0815d0156076c45d81c30e5a01b45f0403b81fa03fc32380168003095407f807f01d60f2c03f803b10ca03944af88910002114412a88c5036a05e452881a112c609f41bc837f15f22d4c1a388f1132a0cc439a427d82d2294452a8af903b3237c07688f081d701fc01d886512be03f407f80eb02d22bbc52840eb81d60114212895f000201fc072845107ea11ac01d886512c600fc13e825503b2076c15e892683b30114212895f000201fc072845107ea11ac0ec80b481d701fc072803b10ca257c0008451008a095407e80ff05322fac1f280ea80770c0c01d427d81fa03fc57785b4807703f407f803b04fa2bbc42b427d80760394430827d0c270bc443943cb879602d213ec255023a06d44af8045000201fc0728451079e10941fa8b63089a09ec1b9866881d70f3c075403b808a257c000807f01ca11441e7825501fa03fc01d8299053e2fac57781b508fa25cc075c42507ea13fc226403b92be01fc00080e508a203f407f803b111e03ac0b4827c81d703f407f80eb04fb2bbc44240eb807e01141e7895f04aa047400f81b508fa22842128b63089a03ac44482f307e6))) (q (q (ReplayFast.packedGroup 6 0x295443f4061938e0064017808300da007c0308a51014e0bcc06d4061938e00bc07f8060810700bc00c89c700da039c0418287014e0a141e582f71319039e04189c700320f3c21280e70896024422640e780320fd44e3842501060f3c12a803b08d6029c59581da80770fd421283c10075020e00089c7003200bc04180e700ae0fd4212803f01ca019c2a6846f08d606f45bb894281cf0fd421282551632000400883cf07ea10941e1825306fe039c1ee8111092e12b42558175165a1132088c011079e0fd421283c90785039e1fa842502220002041c0e7007e0394033854d08de153c000827512be00641c1837906e60dfc091808300b6050c1d383ab07d6228457588f7164e01cc29b80b70c19050e01f80670a9a2c7c1c1837906e60dfc146814315d623dc179832d131a0b344d2414385e20bdc45d88af059a0cb445f4123807e019c2a68b1f08de000402b805502460a340a182f1068a249c47582cd065a24aa0a1c03f00ce153458f800100ae048c146805508de24dc5b688f682470fac1f9893681cf00fc07280670a9a11bc000801900c6271c044807f016a015c02a865d05e22c7c237803f126e0ea447b4083850e020c5218b76811300441e7842507ea0f0c20b846706f21344297407f938e00bc00c806d858621da017c005005e000202fc0a7000100ee1b98467160201b2019c00500020f3c175850504fe0edc047844e8033271c01d8019053216ba00cc03b003200cc4a8404985e62302019c0e5138e03f407f802f05da16bc04981990366243400f8033125e045c334801712d600dc02b805b00ce2304479854f0a9a2b9458f8b1d05ee17ac1e689b9137e10140bb4033803e018c01e80670a9e1534572846f163a0e9c1e685ed028626f446081bd064202a433282d0803300ec4e380ff0066012402f8019003e0bb40498089058d017e02480330076271c02f80e700fe00bc33440e7807600cc02489c70112263423d894a81130f64553405f938e0394002803700be016442b894b01ce249a03fc07f124e00f4044407f84aa01fc05481da81130fa404440e7917615442f7408981ca271c12a807f149a076a024c03b005e00ec02482ed138d01260198669009200ec07280ff0126066404485e90b062d04033803d0072029c4594089938e03fc04981b3090a240a024c03b138e121404440338076271c02480e70246006400f801d028a121407289c701fe0bb41958093036629444698853064a242c019891705262c942fb4123890a00bc07289c701fe048c01f80670a9e2b941768093029606642f4832a8297039401f80670a9a11bc2a78ae5138e10941b9837f01fe024c0cc81b30bd22944149811708020f64429844b00662c24193412381ca271c07f896305d602a404988b9033206cc01c890700ce15fc2f440e781ca271c07f8947007e0224033854f15ca039c176802f0125039e07289c7033206cc2f48902811303fc0444049807601240a580e701ca271c07f803f00ce153c572847b005e048c17685e90332024a195c2ed01fe036c04980a9058f06cc528414b938e006400f847b024505161c1837906e60dfc07f80610c31048e07f80611229036e07f806111610126024803a811300640444049928e256417b80491169022600f890300c30bb40d98092809302a4163403b800200ec02b804900c2215448f406181ca000401d80570092271c42c80610112036c00d88c51115036e000803701ca019c2a6846f0c2e1184000803701ca0fa4033854d08de05141088b1f00aa0de44b988f70c0e0dd414689cf065213f429883b88113000401b8951113224bc4dc801b02450186000800507da018442e896a80c30a940304049807602b44e38425000200ec02a805710b2039406d8667009225ac49788f306ea1e2c4df404990b200ec06d800100aa00dc07280890b122d042dc806700360074447888310fe0c8c1f380491129022607288590076036c33389c7084a000402a80570f16022449188ef166e25e2044c0010076015402b803701ca022400d80670a9a2c7c0a58485124e23c41ba8994829723b42f5895c81b717744c282a512c5022644c8883111222a415283748077216401d897a80db0de42974061855617cc4b1403b807621640008037000a039404482a500c2016c036801b00ce153458f814b116a036c23d88c681b7016c45788b508ae121406d414b8002016c17982f711f6036e1f380370276271c1ed801106e617ac02484051332052c4d289ab084a0b9c06d414b800a214c4e3406d87ce0a9407289c710fa220c036854d163e0124179889510a62242030c3e7054a000401b8005138e09540ed80610036222c43e88890bde0bdc1798589114222442dc842510a60a343c58895065622a2030c063000201841f382a5006e0394033854d08de2c7c1468329029617e4459414b854a0f9c000803701ca019c2a68b1f051a0ca4237825503b6018c030800505ee052c2fc891e8297039415282f3138e010c0418927084a11ac20284ef10a624aa044c001006e001407289c712a22264460801b10ba019c2a6846f011223cc02d892f07e617b2044c8c11132000401d885900c6033403089c7000a217417b89b90802109401b83db002202240cc8135022305242354089938e1094039801b01ca0dcc033854f0a9a155c58f80890bd6) (ReplayFast.packedGroup 6 0x112a448c42d03750f761a983dc8adb07b42b6473584be031c39a81d88ccf199c28f488f828e1082445ca9b15260fb2444c26104fd12d61cb84b4910b117423087d488d30ebc23448838c4e159c0ec487f81aa03da259c399096521f62168acc8967110c25985248bff0e642918521087a110c2ff449d893a128c1d643f987f20f0a43cc46105f521de13588738b422a6c10b8107027602540ed45eb8bd615a242ec85d10b121ae0fa825a805b063c55881b7005a0f5409b41d5831e1d0c313857307d907460ea824903a121961ea81ba90c311d428e485d8ade188455648598726076242bc3fb00ad1d0e13383930ace2a743a143ed84e60fb242ac56503b11e2e21681b6850b09ac14247458c2a16ca3a1c06d156e14723a0c56702051cd62b4859d040108660708219173e042a396c59d0ae919a630f854703b1199e0dc81b7005a2842332cb4f01cd0b1e23182c68cbb09cc085464d84e60432324c457012a078230cc119022e077230bcb9f042d184e5e18273152d18363c2879b02aa1e5a2abc3b70899084e54985570a1609ac54d8a93021a084c04a85ab030e077a303c5f300b6076a2fcc39506bd084e13685270426042a198c513066117ce0ef81db0802055a2f7c39515d916be18c832706ba16ba2f6c5750bd7157c07b45e98c2a14722eec18906fd03d62ba855f01e90fae3158579011106b61f581ac86bf0d7c54f45d5976215922e9c26904e2207a1bfc46106fd16d62a3862a835715ac2c881aa8ac7158c5238a5d13c9158e2b1816702da28fa2cac04d00a2076a2c1c50f062e06dc1b9820d0a4915fe2088a6c8afb279c52f815f1495082610481b08ac727740b089e0897b12f4222851e8aaf115c5e1455184ce2a8a2a7c27315962f0a286c9f902d6277a256c273095913fe4f189e702ca27e227ec9e7144603b4518421f84ce0e4c10f41b18362096a278c251036913be20c860b07ee14b220ac4570829139e207848c82a709cc0a980e1159512b60c781db0842025422b84ad0219136e5ce8bc70a5913560a781dc89a3077c0ed8401099701440ab44ad952a2f0a255c0d30431125e1c782df0a3910ae1ca8ba488471384299441b824e06ea20bc4650a650e0e2328463070510562618532880b046c1d343ed97862b6c086421f8a3a2ae403641f181fa07c455241cd839a093410f43eb8b2215aa1f2c49909e50f7606b80f6879b035440a43cb83e6125a1e4c4370f1d0eae1c783930e210ea626a8b6e874f07c400b4383954a2acc0f983c286ff2c2c13785948587137c161437583ba015c0ef429795660a5c12d405780ae055a1a0c12703090cc60f9825a82b3016c0ac432d8ac6174a195c18f00322aac0da4317836e0bae104825a858f11941e142c389b60f0a15bc19308550a4e231842a850b0384085427f886a2ef2129c18f036d09162858afe843b098c5e9421b854613ba0ecc25f171505de13c831682eb143421140e784c6039a0a9c26d099501b6133806c8297012c5bb404382ca010a030c3db00c1051601a8a04828706045bd413985962832091c03509cd044e5d58afd152104461c480eb86160e8a073c39117b5036e1c6825f06b20e845648bd681b30e341d040838612020a052c897112a0e12051cb050215022606a810a81070d3c1d2407f8a160e8c57f85e108ae2a6c5698095021901de0ee81df00ee2e4a036c393020901ae224852280d3134c5ac4061805a06cc09c405d87ae22aa02ac21d048e086a027c2450ba9012601e8616808b0d6c1ac8353104d00de1ff8466805f13c420a402585ce112a00fc0550145006600c8879003e0134052401f938e007c0118053004a259c45f804505e62602012c02500460144034804f00a602cc1bc837f003e0d0412a81db01ca00dc4b1802f11e20cb43a240378532271c14d82a7117225ac04482f512e5009600f80e5004609541bc837f00a601ac028804f00d2076c1a087410eb223b447581c3115d007e012801f00a6008a019c0910895007e00c8879004602cc00f804901ca0174019848512c500ce02688cf01ca012400f80b300ba014412a804d03b6013c01b803304ea03944e3829d124e23c42d7811300860c8c4488587140e237a02ec05104aa01340ed8947129622d414e803380d20f9200fc01f003221ac059801f12d6006443589850066008a024c331004900ce0268048805f054c4a5401f803e00641678878803f271c1e7801f07ea141420b401f803e00940348a0e804b006443c401f8032271c000802f004a00cc00f402f938e00041e7801901d615f427f844b05d600bc000403b81fa03fc3248016805f02bc00fc8610c26219200cc9c7005e007c01d801900ba01b45f5405d938e007c01d829900c601fc2d78323000202d402a81d9053e229201dc0630076000402c807f016900ee00f82990b5e271a00fc9c7003200bc036806112be03644b18083138e006402e801f07f6045c1e7842505da0f0c01d844a803f01744e38019003e05fc1a3401f81b20184491803d12be01744e3801901ca241c00f80670a9a11bc1a28973084a0fd40538b4681b3017400c8b5f138d0176072802f12be018400080db006e258c334805d00b2036206dc00100c6036c39a800100c2257c00c89c70112020a06dc06100320adc4bd408388fa25ca030c0190106006c00e80610b6a)) (q (ReplayFast.packedGroup 6 0x6cc0a2402585560ab40908043004a05bc0b3811507c201844904043805e13a40a2812709d6010c4c984f91351049e1bb811506e214541c0825907c2100c0178145135a13e44cb4025850e00bc28a838104b20ddc1b8811507c22d0c48c8061080607ec1ff8127004a263c4d389d10642273424884a70c0211bc59b8ae311f100961f0847308f60092093c93708e624e2090c287005e2d0c10683c481e724641ff887505320294436847910ce00bc0a283e104ae214449540a9805e282a029c0531415029608a83d507f1018628a8513080d009628a850f12ae00944a64049890a11e44ad402f82e600bc490889b1232012449283ff00c101260178921113601242428928809300bc0ad889b124205f442d8049125a0a1c48c80a5003a2354192893d0bee17c458f8b4512820ff40568914814b00bc0ad889b124205f442d8049125a246410d894107fa018623d89388093121449482c1044e120449a402f82fa00bc42f889b07c200da021c5130a1e0d0201bc5150a1e12142408867004a21c2017c9611136010c2c48b4108de17c401782a5006e16e41f98329007a056c4818481009217dc45382ed01e5012644d838106ee0dc41be8049024202a44d18061014904862748919050e226c0bf8511045a049c17683b909d610242428a8f0242265a054c5f5090a02a2079c061138902a64c580611125012644d815b16660f1c24289a905da17d44c9403787be0c9402489b2805f010c23785f11136056c1a2802f006d012607988e6806f012448c402f85fe00bc01b83c4805f00bc01bc037015100be1f4802f04160ba415a8948805f2144113897712d20a6401742e984160ad4240897084170f8412b837106fa0ba419381b904150d1644d8035123201241608853068a12044b88471122d01260248485124501264a6896507fe11ec4c74043807a226c0ad804905320aac15682a508a608dc02143459292255c238847312b5010e02185f51299010e02183450a0617d627c81228a07263c4b28b49117913e601a8257127500de493803712fd0f161e283c7138a264c428897687bf144c287820d0a060f7a229c94f068a24ca024c04912c102a6192832111b203cc4a74049807a226c0ad834501520124242898e85db0f8428a850f041a049c4e288a705da114a024c04911350d0610683de8153056c44d8043007a0d141a085f51682240c0548049809206f4288846c8153232405488a28683056c01e834512320f8401a889b02fe05f428a83810a2609641bb83710a1e0454240893f07fa100c4e1897510a60b9c4d384530bee0d044e684f907bd24fe240803d068a24644a183ff127d250e48c840910a2270a49fc919009206f4288846d0811082e105812288e3145412b851107fe2d240ed847092772c4c42981b8913705fc4e041b39232254c1ff89bb1276226c0d98477136d24ee48c83ff1376254c12b807b0372214423e898687f3145428983f89103006c00e88808f8311743e04937925224944288934806f14542888036926725a44d383ff123124be4cf82a510d124ae17481b8924f11ec4ea492388f225241ff895a92331454289811507c20f0a48bc47b1385245648a847b11912456237804312720bdc49249118616243621a84509217117c12245dd813a1772484c265086e11421c1c5110705231e1c588c68bdb034c2f68b0c9207006c4814907807a240e0b1806687e70fcc597414b837a052a0d5c11f035523fe04881ba91f7034c13588ce8567019415948f78aa223d65a7810a91e707645a780888917122c2fe85e691e30d641d248ef95fa0e92476c4430976149230cc09d17190d361a683a086ff02741bf4131826204cc00283af02ad0a4e0cb829287570e2c1d5458584be2f5a12ac255003210b40dc407f84e601fa03bc61900ed080e12e82028097012c2c24451871611423abcb0d0ead238647083a091d70d641a7879291d3098c08248e595722eba471c5e3074520be46883a2880f101c1e1437b86b20d5c417436f86f60dbc19348e19736178246fc11511bd158e2b182eb12a6217c0b3892091bf04640db48db97a214920d7c1af0211235e1c5838d07121c52469ca7514fe0a944f748d195aa042a467c1af02151d761ac83570eb92336128820e91972a6c58643a795660e9c12d48c787462b5408648c586b213d21f6ca931536063c1f641c984de07220d5c085087206ac07348c1850a1fd245ac0d506a609bc45a48bf84de02220f1c1e3117d113e1eb844e917f06240e7487d86e621f407248bb823e07a45254891872e2c2429040f583da031c39685a102be03d2396c1ed04be031c586872d0401168613980d30b410b161338567153a01b4162807b112122e61a980d5116b17b404445a18c2e2c320e4ca9b0b4216ac08381c9042d22ce55a851c91630e4c33485da8443096c11081da879b034c1e648a584d62292457c3cf15790f7e1ef84c088ff11fc534421984d6086243bc0d310ed22a60b38a5e898b2e145dc851e81eb09b406980f50215125621b84c48397072c52f41bf837e085a201c4030929131e58684c7114b15d42d284aa914309ac139881e898b128428c44ab83da12aa1f5c27307d6131244ec59b0409226654e827e912f1ff40aa87dc83fb163c12781fd03510f261e4883d08721e621e4c435079122560da842507b6) (q (ReplayFast.packedGroup 6 0x5342878327175203f443543278a1e063c12a8af5064d06c612881f707c1006e00d81b0876b07942ee43ad873223b2014c3d500510ade22082b686e3006c48e41fd84ba07f20e6c26903990d8612e8494869b09ac263420980360822175c01b05d50d1e13584aa86830e6c1dc852e84db0e6c08dc3c50a6104661c5838d0d8900ce02985e08003000408c811b11be10b400c82150065002e0058a1b0386299a10ac50f04b508365908115814e06d2019c3bf076a046408a81b50066237a0e3c15d02d629920e2c45f0a9d068e252849f0759066e563834c830b28c410a8a7282cb0e24106411791961852078c359179d024e1a984c909e500fe3268649178500ee2b280e68047014c304401586b20e2c1d0401184ca2442005c4570396071c0e28a1680030004008800b022a005448e89610342068c45680f11391004600883b507820004287802309820fd44ec4023800208ec011803b0c8d008e0008011047608cc011803b822e04544a283411239008e283850f0a22045432586590cb6194c3278261071607b4136891d12c2066c0d185ab0bd1004611c823700220eec1da84188023000428783bf076a113411b822b047200441b8862f0cda2b74338817d0cc5004603d850f022e04540578401068e05941b0890e8003046408d802304b60064216800b002a004400085230125008e01d81190022046c011825a80770fe41da81170016046400883c10236045412d8001083a0f8c03d803b0802061411b803f022a257c48d89d703460fd2200c62d0cb2195c329839300da0d645e6403b8016004411d8233047218b432c86470076193c32582630a1201b40c4826f0ad90fe600c8ab287ef0e4c334858087eb19c433084a10ce50b0e161852c87e713745b743e986062e5218dc4e107360c6c163853287c703f407f801700be2f621f0c1df1156076a1efc4d308ca14b21e3c34f07410f16148852e8773137426c83c281b30d3c06c4327831e2b4c0ed8ab1064e06d2113c22705c10e7e1448a32873b159c54e85511552146a1c2c61916150a461fe8b071599016602c8290870310941ff83c2814b23441cf40298052029215ac38b05690df61c5811286ef185458b437180360dc4482888d034e255a0bdc3fb02f6132a0b2c01b02d60594480437180360ddc1b8891286ef068c0d0889e86e30694443436182ba05a442d434780362484482815f10bd0d1623087c0868305744b043398306107a193c3db11550c9618483a486470d6410542f184e2242a0e5ca19039629c2176c0d300c502a60548b8885d30e3408942b58a82147212bc25705690b9604a82428593295c0b28a40858322cc5e142b989160e9215ac01b036d096613988e0845b098c0d28104843b10e410e420b871a082a113c5c30bcd086e1a780d5119d08361ac83a084170e7c0d9cac90b09060613788f282fb0d6447d417380ca03ea0b3c30305c9052e2c08ab5178504de5e281358c5615e4585412783da132410c4121860210ea079c411118902a657e839c814b060409b406f87360e12031c26b105d010e021855080c32394073405395362c2a028c5fd090d013604a8bdc8097099c488404984ce09fa021cab90b0100fe28084c0807b109421381de806f0ebc19c403584ca10dc1c5851c80631094234844a805f00bc3b28413105100be208840f0eb500962f18a90803700bc00d820d1685006e017801b07c200c41b8837d064d006e00d80a91335006e01780350036009401b82c900e201340308048806f006c1f0802f06e20df401b4025803600bc1f0837106fa009416480378a72049a012c01b004a00bc5a183e1006a00c4038804d00c200dc4b688c305ee26ea01bc0f3083d009615c805280370f84017801b006200dc01e804312320f8c012896d11ba0fd41fd801d129225d40378924807b006c01e8485129100f648c83ff009100de00d891910c602941ff8036803724641f085150a26006c1fd8b2b00920bc44dd4037809221b200dc91907c2006c42f803708fa21b41fa88748037048448c8025005e00fc242847d007a26ec4e18939026a0fdc1a3817313a2006c10d804b061201444d3403d92320f8c012802f0a2200f201fc03f024224640178b43004a14444ab8921068e223400d816712a6012403180670a9a11bc0a5846c82cf0fd4178895a807b0fd44db8931068e059c59d803c82e70bc4451416787c200bc0188880826b256c0b18938824f00c41934121805e04840a2842d04ae06e4053806080c7018c12b825902de158a090c48308ea256a037c1c5007b058c01e8a49120d018628a82570a22119c236840103b501463ad83610ec900c60188a4e804b0a64573812100c200bc01883d5026a0144012829904ae0c8c037812710c6259415489688243018414c802f0242107a093c12710ce0a6c4344127853e0a8c4c1412180c200bc5a180f386e20df425c8505064d01860308051004a21b44b682a3053e24bc054898680c300940288061053200bc12b814515ce01be048806e80c32c8c43382a512c901460598061004a095c026805103b6144423680f312ca252423e897481e7095c0ed851108da03cc45b82f712b503ce288846d01e622f423e88c881e7144423682f705e6263a054c02f09f20512030c2990151009614c802501e6014e0178052804b0094021c0a5005e) (ReplayFast.packedGroup 6 0x204a225c44b0dcd111e223846a88971ba42d986dc81c706e41ed844a817b038c05e44ab94be29b40b08a4a894f144c2148256894b063c5cb8ab0808f0ebc023403d831e2ac41ed803d089503f607e8ac4893f2e0c0dd43db83720f6c0da449d94c2058c4f94497883610a224ac38b07121f2205cc1ed018e0812013c0270171123e0198a90887f0e6c21f844507060ee42994447832606e21d8c511154907e61d783b3076207e458a4441870601da214c44708820f0a15bc429056d122e0fa821487f30fe452044838b0a1fda23ac0690a59119e1c683890e1d114e222843f078510ee01a86d288570e2c1d18ac7175d07462b88b0a839b04f40e881cd08ae130c2964427886a10dc3c6441b8a262bd21b7c3a9009d068e2ec836e809f013c0d143d9809e12721e5c04f0a75000e02780028753013c29f4381809e14d21b7c04f0bad0dae027853686ab2c2c3e742fb85a60bea1a5cac711e10cde13d836306dd0abe157871a85c3098448842df871a1c72157c5b30de10a5637e81d90fb50a4611587a4816f0d641c580b684f310442474277812a2c820dfc5730aea093c2d281be84eb118404e8b0b15420fa2113c8a51619046e18684e681d7063c4478b8108ae02541f440b78a8216ca04bc3091211010602080970043159c54e8020810709bc184809d118d0086027826707261544082827f016e008450a404f809e020c1c6822701d611d41d085090bc2178c54d856703b20a42075c227010603ac28482770906089c35382750106013c1c6811a84ef0d3c04140eb81060d3c113804f04ee09e4041838d0b5a187c14a80eb0932165c21385e304ea0cdc35783550d3209ec1574295809e020c1c684270bc609d411380bf052a03641ac83370d5d03ae0278083071a09dc13c836b0af6089c075825f04ce0a46342822b161a1a42075c349009e09dc13c8083071a16b430f8227052210b42c080eb0d3e09ec5b3869906320d2c35340eb809e020c1c684270bc603aa148c04f01060e3413b827906d615bc082807b06920dbc21385e307460bfc2d6861f044e2bcc1488581055f03ac34f4291809e020c1c6827704f20dac2b78105084e178c1d182df052209ac345822b0b0a19ea148c04f01060e3413b827906d615bc08180ef08a509d6113808304ea013c1c6827904ee1acc2848267052a0dac2d6842708ea02fc2b7861f0bc60d2408285970a3a0e8c03d8497093210b417f842b0d41089e0418275009e0e3411383a10bc2178c54d856705220764586868904561a4a148c41d055d089e1578319072e0d24113839b05c20f6429084af0a620a441c0833e85c30e5c5664227872e020c13a84b50d620d5434d827b0d422b34041842d044d0abe1d482af010612d417043a9855e020c027838d0742178c2b383970752161423343a9809e020c1c684750496086a157c04f01060e341d482af08e90ea61ac8082855f0e5c2908321136109d6041804f071a09e413b8bd5004905c61cb84010a49020e0b886ad0a16013c13c827704ea1a741c8808306d615942bd8b0d03b21a3c1158680852b013c13c8277052909d60b886ad08ba0abc13a82770a5218a42a283a8855f05c413986ac810705c404186ac82e305c435582af096a1aa2196c3970a410abe0b886ab055e1a8c027827904ea177c34080d506a6031c199832d01ed0c7618e83ca875309ec34b830705f10abe1cd817108e61aaa0b8c04f0726142413c827702e21aa45c786a30a7a15cc14282330d1d05c602783930a1209e413b8ba707521284340804f055e08ac347806d00f613a413383930a3a10b421d858b0bb609fc337869d11fe2ac420d827b023a19dc32a8697005e019409e817088771424027839304ee09e41b542af809e099c1c9856b0ade16f4310851d086a1a7413d869706b60aba1d4c04f0726099c28d861504ee09e428485cc810709e413b850b0b99013e31e808306b218fc1ab863508760c0402784b50c81013e1d48435009d0ea604183570c6a0e2421d411b8612046c22b83a8844f09dc1c4830b044e0442241c3590d5d0b861a786a482372a442e2811a809f09e413b82e10b861874027851c88f30c244778baa866f2e3c353411b84ea09dc17c4083810609cc041863d04ea09dc22e852b0c52151418482f88107020c31c863d04f209d413b86450736046c29785b712fa0cdc4d8411b8c7a0e1c1c5811b0c8111d613c82770b6d020e06a808283370e2c0cd85b2810718f413a8279066617442f2808288e70e5c08d44718342080202ac13d00a90bd65e182f50c990b5e16b83c2852b15441c9829488df03bc2a842af84ea103c18382ae88d312fc55744678cfa12dc352445384f209dc1b5857b0215113622e854e887709ec31b442784ee09e429e4425891a17ec5e1441d872e09b2193c39902350146028861c8003000419343f580020fd208dc001023509b6000826c868300041a0431b80020c6a161c00105850e060008380877300041dc429180020a42209c00111b510260008890880f00042ff42c780020b1a034c00100d1100e0008ba88803000458443c380020f0a00bc001002d0fe60b489e284a7058c4ef41298252094a095c12b080902f60fa80bc87a30e5c1e883cf0a490fd607e8ba904a90f8e1a783c58612082a1e0c393077f06cc54843bb886a087a193c18f03b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bea258c71303b21fba225c44b0da11106220842b043a1c0a220c90d0f0d02a605486b8887f159c01244318ed6242439d442f870215321f7c09f0142005a1f2c1e9023e2912094c39b0a62118c1a0852f09b21194287818f07ca114c094866687cb063c0f883e506e6006412a842d011e06dc2928077025a12c416343e5831e10fc55881b7011e04b4220433189322efa172c43904f105ce05f817285c317842f18a9b0ace2c340ec80e70ee502ee0ec80e70ef9004605d801100662e3c1708331096a0e2408885e30472159c0ec880685c30b8425a81110bc22a6c1198b0d0e050b8625a82e51536222c586818f04660b82198c4b50e5506ae0f481aa84230764073877a81e7130c29340bb80220e24079843101760cc405e821106b21074188433196221b6c3948439061604442f385fd065709e4176c2310d8d09e60f48278857708c436240bb871200cc05d80bd04220d6418883a10c1e0a1a108c3890e02064e18582ec817b1c0c0be87268177063c05d8001012a028408883f50bc2085420d8acf03ea0fa4097845709a902ee39584230222115c2f08acf07d20254590803d029a0fd420183b1017602f2079c011071210c4079821103260cac1ac80db11f60e842f185e50ace150c07382bb0ee60e6c11b852f0e62130c5d0432b883a13820c9c38903260d6447d82e1843a1e1a108c389162208441ac83a10bc6159c13fc22b04fd084610e879e832708743ce40f380660e240c780f30422143c0c98359074217942a1828702ca07c42c1842d088a00641958331080602841f04287873614c42978465098613641f2419387120a1c0ec819301a60c2403141939046064c3ef4211806603cc1c48211034608dc019818f07120b841ac88fb068a0e843aa839b0602179c2f284110bfa150c46284f709861264299831d08ae0b1c243812d0f150b8618482ed1041068e401817d0fc103ce0c78389045603cc000809501420fd410a841b03ea04bc0a781dd08ae068c54840f381e60d64401821183660442079c21107120ca41d085e10bc6179c2f28acf0ace17f42a181d91006201c34182d5060203ac211874f08ae104417c88c509ee121c1f7842e802303cc019804b05c20b9454d8b0d0466004436642e1971e063c11c850305c21be2281c88b05cb1784088427f83b2039c3bf41ef81a609ac26741658bc2178c54d8567161a07643f140f380660b940f780f30a6a0d64185850281e705942f285430bc61d0c0c7835907360e2447d827f045608dc35c80f30a5d09fe1ac81650bc62a7418f85e11536144413f41ef8a6e14441c4818f06120e8c2f085e315361d0c21a82e1161a006437a81ef0e010b9601983890a0e0d6429585e10bc62a7417280490a690b9654e831f0e860b92283c5070a6f012c00886d68a6b0d641c4801511f6178c54e8baf063e1b3411586ca85cb063c445831104561be213fc389161a09fc21a86ed047e006417282208a570c2c1d2451f91161d12283c111031e17842f1874311161ca20f1c269027a078a0e9c1e5031209bc16a846103a512f608f858c851b17842f18a9b0ace2c341464193873614bc26e84d904da0dcc25e84530326095a270c82309c21e7a0d6c0e7010a06b2270c6651619132e25a88d689470e341c388d704da1c5a225c1d90ee900ce019844b092a1f2c1848b8f0f8e23c42f08a9b16222c343d84495891e0d9c18484610709112e2258137022612d424a444b806604dc3e38309068723c45e585e086271e8c0ec86e080670c2c01942cd86b21b5a143cac90221068e2f08acf07d100ce143803307120e8c2f18a9d0bc22a6c0d18233161a128c3dc428780660e241d185e115360b34225834907120e8c2f084cb0736108c2708457159e2a6c16a82f9050e0cfc1a18313019a1734125810a89970d6429542cd80660e241d185e3153a178454d81a3059a0f9e1c483e7161a128e02486de859b068c019822b0599112e1ac84ca859b0e241d185e3153a112c16686e88897012417086dc87cf23ec3dc434591f62092188c8fb0e090b3610587aa851b1b7c073876e84e30e24225820b00921eaa122c631041619d20d1c4b5034610741c4828d0616134c1bd8271048a0d5c1a2412f8806114c0dc81bb03262cc409783c285771c140738788851b068c20e8311051a11b4581428d83461074188830908da0e2454384610519068e18584b5083a068a146c5070dd608ac10587ac834714ac1ac852b07120ca4251846d016202cc056828d074a17942a1851f042208c4115845d08c2068a146c299151629c450d89ff13fa0aec166803914fa2a341f3828d02de16ec2a98ac289470d7454041a386b219e43a487ad08b2116c20888c509ee128c24881a28a570e241d185e1152614ac13a8bc30fad03ce26180f28a57118408987d68a3f118422e850791f61eea1f2c45307ca147a05cc25f0171133e06388f688630e24089442f892210c421781a38346133a25ec4bd077100ce1c480330745140e1d282671132178a054c359015113e65358a6302ba294a0b6c16d1495139e0b7816314c9129e0b7816914ad072e0c7814f094e2dc2005c00b0395127624e8a6889a70d5c1ac87be862f2cc40da420f87ae083a12bc257062d132e58687b6898f0bac0da406f8a2201ba260c3cf10c9111e5a8844688470e6c21144bf91f6) (ReplayFast.packedGroup 6 0x1faa01fca9b0bc20c9201bc22b007e007400880370e1e0d3c026838709961484389849906120e942f28543046213dc20886bc809b1bbc06a834f094606bc3708095000208c436884c511761af201bc38d007e012c288801d002201341e385e10bc62a6c2b384a317ba0c4c04a8473072e0de42908acd095e12ec00081b1006e0a5a026c38d077e1faa01fc22b11ae004400e803f078e178c54e85670436128c11f8313009a076408287f100f600d428e86230895013600e806704661c4a01fc8d70e1e0efc01f404b802200740258839009a204c06b834f00fe204c0088839097e0d9404384b5108101fe008801d009620e4026834f10860e2c25f404d8022007402588390e2e0e3406c85e30ace076411587f28097028c00e80110096013400e84b500fd01364058155096a20d2025c01d009613641c684cb0099012e00e801108ce1c3c02582331069028e46b84d911ae0074008870f106e099c05180bb03b215443f580ef045611bc2a780e9074611f451840bb8aca159c2b78a930bc618845e188610745028e1338259056a117c21381d50f85021e13584c9014501fe0a983eb101d019e38a819b0ddd01361f5871280970d645e780db101600fe11587ea807b031c2f5401d803a00f401f85df07120d3c1d085e11536086c142823f04560c04220403f803a00f42ef80110222178c2b38a9d007e039c5d7871c807f1b4c0258794803b00f401f801100fe12d40268389010e02ec074823d02b60d3c1d085e50abe178454d80d511f62f740b280f9146e18cc376809b013200741b180c30532019a05dc04d07120d3c1d08087028e02ec2f08a9b17ba02541228b0e8177179c2fe838909620a3411886c90d6e0c04172408787120d3c1d085e50a86178c2b382e101ce076425a83970462084429083310e5d01fe008804d0712086c11f834f11f601fc1808233088101fe008804d0712086c11f834f0742179c2fe85e30ace01fc18080870242244436c843904f20aea043c389009602ea026c04d010e04442f18567046608c417884c5017a1b4c37888bb0d7d02f610e80db0eed01361c481110bc6159c54e804d009210ea03fc38907420b8418088fb0855013605d871c807b013403f819301d6177c11c8389069e0e842f18a9d0ace178454d821b17ba08fc04a803d00f604145d680bc81d7177c07581938022177c0c9407f809a01fc0fa8389069e0e842f08a9b007e082c5ee809515a6091623184650811082e1c4834f0742178c2b385e11536086c47d8bdd047e025401e807b020a244438141f58022021e1c481110bc2178c54d8567161a0a5203fc04d0712004403f834f074217942af808681d70e241a783a10bc62a742f08a9b09460f9a043c34f094623ec0b286df018e1e8203fc1110bc22a6c585807e809b08ac043803f002203ac01f8389069e0e842f08a9b009a0e241a783a10bc22a6c0c78bdd012a076c01e814d08060fd40fa83b081d7063c1198511071204442f085e3159e159c54e82f1060203ac12282f906461d2c10587f8848b08cc0c78511055e1c7435f820b800221f405580ad16e21272043c011010d019e2178066810f082c1198389069e0e842f2855f09460594185830107120d3c1d084a30bc62a740cc827104620d3c1c484a3048a0e842f2855f01aa03e42f08a9b17ba00e40b2801d0436092c2a185e30b82159c16a80990b6e0c541e58559010e076439e8411072e13dc24c8520810f007404382e286171ea406384b0841704442f085e31536159c119830105e20d64585820a85f30e2402582ae85e3120c38d429181aa03e213fc14f084105961a7887e80ff2c343d9403f807e0e24008807f069e0e842f085e7153617f40b2830b0436128c5ee8311047e1bac04a89110e5608cc00087290db610e41954165871201fc1a783a10bc62a7413f8049068a177c0b2427f871201fc1a783a10bc6159c0ec8a9d05220124283827f07120d3c1d085e115360136026800085230e2403f834f0742178c2b381d9028e08ac3d641478712128a03fc3890e3e04442f085e31536159c58681d9103208ac3fd403f802200fc1c4834f0742178c2f08acf15260c2c17c403f87120a44185811105e217842f186e315362a4c54e807f161a00fc369843b0dfa051c38e822b0d7e1bc426288ba85230e24148852b06b20c2c08882f1043a178454d832f00fe2c343c1432f8a06064a148c291022217842f183ed0ace08cc270429187120c2c08882f10bc6159c0ec829085f3142c16a845d0a4e0be4197853c8a0f08ac40341938712064c283452b87120e842f08a9304e623ec1218bc30dfa025422b830b05e208743d98ad30f05141e40b804b0df9140e25a87ce84171e9410586e282431b5c090872689c30e240ec80e711d61e4c3bb8bcf04561e0a215c70308561b3226cc273043511be2f185670bc22a6c586865d08de205a258c6e70e36128e137821a81fb03f40654343953a00d2019c38d11f50046008803306862e3c2658a910bc22a6c586823310250d0e01984cb02250a1e00a8ac7006900ce1848343002200cc25183a30bc2178c2f28a9b0a862c3425888130df6203c1cd8359050e1e0404b847310210a1e1438743102112c62b384b104561364588871689b30c8c58887f28963128c11584b086870c24008834305d21c4a26ac7d90b0a)) (q (ReplayFast.packedGroup 6 0xde02e803b031e213441f881f006e0e440f680fd1091028e406839111162152044c6ff01121c92043c00100ba00ec09483cd010e028c41d881b01762112051c0c70146049c11385ed09da0842051c80d01462052043c7210dfe049c38c400180ba00ec0c7800103a602841fa8087083604bc0a780e7095a2002073c03b00ba074c0c7800101420fd410a81eb010e100c0da811d01ce106c097814f0959039e392883f07221cd202ec4b500b902ee1c8809384d623ca02ec0930176039c3ee805d1001039e0498141020203dc073834d02ea20320a0c09301761f54392883f103e174c1c8872503b2034c47a410181121bfa05dc41d0175024e0a081010f4e2004137809282eb0e444418bc482030504080883f026e1f12080c14102ea0e440ce8141020106760ec8565152622145e14193800a032a07ec1d90ad21674063825f0076143c39a8205023a12640da81b7072e023c07e85ae82832c4405dc1750282031c05d883b0f8a22d441940bb872207d414c80ba82eb1c4413a86e482831fb413a87a682031f5413a883e81cf07d441d40bb8f9a09d441940a387220a5a049c0bb0fd902261a68720806f035c01b4081861e2942037c31900dd00f63ea881f027a1da201bc0c706a60f74264803d006e156a01dc089007612d4040822b0c1902063cd8779010208cc11d87850e6e03d436a408181021e6c3cb83eb0c1a1e44049878f073211742a78bc3019a18ac2bc864d012a0eb42918521087a06c420084e304f9024e3bc82730daa0e442ea81d881031e6c09b87708077177c01d405d961a15e43158155178a1f4201dc0930112039c25a81930076225c450825d00ba206c3908b0d0e5a031c2b9856701460a3202ec25d073206f445081550dfe1a34063845d0a522a642a786270c52026c04c80cf0ace166c0ec810106ce02041b583a90b0e05d411e815b0282148c2908a7114be12bc02e41758bfa1a3412e81a1033a0694103817507b209ec2068b1b101100ee0c9889704ba067c1a682130e4200ec41d419f901a01fc37f4193903e200439280b9096a213205cc0c7161a089c2f6857309da02e2073c09301ce12d41da80f78f6a1e9c1a687d0812708ac04940e78112067a049c0890126064c07b86f304661ff4118874d03d2039c3f6841108ba1094183827b0fc9039e131843901ce06b42b28187111503de1198193046213140d38523087a110c204814f117603dc271845d1532153c04a80cd036208a20d3c8bb0ec201fc36041938e4a200403f883f0a4608c45dc88bb0ed1024e044819f01260e642908231170a064c236845d04a2047c52d419f876a1f5207bc76507d61d8a051c1a1020102262ef80888127028c0fe4089833e0e6404487790a421b5424c80930f0a086c58640938daa031c12f83990a4212641188737012605c43b840939616079c1bf8573049a2272044c19f0732069c04487dd04da14840c987f5048a126412585750ffa150c04940898732148424c8acd085a09b40d480890496084407b881b043608fa108c211102a086e2b980b98b3602e2044c21d011208ec07b821a83531bfc38c8259044e13241258720834f067c0d381710325069e0cf82950732148424c8acd085a08c413681710113031c12e821d04a207a408f82070b32167c54d8591011209240d440f7818e097406a8353117200f407b824706ca156c2ae85611536173c2b3859b0bfa2f7419a83330202080410282f305ee06840d384eb0911067e0cf878f0ef21b541c881d90aca2a6c5868785162208cc3c887970533035414bc3530079067e14b82af0532031c131807f101a09ac0f68b0d0ae6159c2cd819f08e2040214cc299055f01fc3f64299846608c4262807f10761d8456083d109dd0a5e37982970e221bfc0518227098614b4297846306da2b342278520852f1bcc14ac231098a22ec360428f86ca0cca0b8c171065a10f422184af058e0b0a146c81b033e1ff2138c35106a620a20cfc0c703da067a0fec3b50f8905c6149832d02e212ec23282c2833f166c2b38103020208041028369034e067c0fe4259876a1b92128c3b50e8d092e2598407076e119423a424591821f7211fc81b050a211210ec3b50f99086e1da87d083270ed43d340a38326028a108cb0d102907ce12881f307c1083e08f8752825b11841818435071e0fa42e385c1174501de0c781b7156214440f8812d00ee1194231838306e6104a105cb9100a9028e37280a30da907d613a87d083a7063c00080a70142017c55883db0836114c163827e832701fc13a877082a7116c22c83d8828f0ee418e412188ba0b02088c45f058102ee22f82d5060602ea075c0e9144d02f60748a30817702742e440a38606074a042c2670739016602c828e80ff0e4421c808501ce2e1c0b3405980b201fa043c18f091501fe1ff849303c1013624f8251041d00f601e81d8806f0d942a5401d8066177c00e82390065007646b8011003a00dc026834f11f6235c1e385e3153a159c40886fb101e1604251806d085a1ec403d8ab1050e1e02026c80b02fa20d2019c0330099019e043836511f500ce01b8011003a12d4033834f006601fc2f686fb01b6203a019c7d900661bba03fc0c70df6049c38940678e1e1fac06d8834809b00dc00e801111ae01341a783c70bc6159c47d84d4809b20dc405870f03de) (q (ReplayFast.packedGroup 6 0x178c54e85db0a3a146c32f8777085a1264019819f05260a043b983c303ee0c6a06fc26701520d3c1e389090bc2178c32f8a9b0ace05b406f8bdd025201b206ec01d010202a405d86f710061df41ac88f111f6178c2f387e10ace17f406e87f9084609ec22b87e7081e046408d40dd8dee02ec47885e30ace23a403e85e50a86179c2fe835911f61f84131816d0182031434180df0702180406d82310e9d036e1ac8279082210cc46284f7092212a2040c30901020e2c1d181b301b90206040839b01ee1b64393835911e217842f385e5153617f42a18b0d0e06036c11881028103020409683a30bc6159c2c281f50e3903860f48bbf0822054c2464081803a02a41a783e3074a17942af80dd01e208c40e0810300ca020206ec1ad12121b5a040c1b10e16048c04040db88220652041c18f1562095424b40118106036c00a801d00220c9c035839b01fa0ed43bb40db803a020c193839b00d6036c07084b5010600741cc85210932148c216806b01b60d3c07e86e706121b2403383a50dbe178c118858f0b36080c35b40db810612d4041801d07c61614193856507362a6c06d83548107004404180150176123a041c19b01ba074c0f98b8f01061b8a0f9c1d303e603720fac0b70e3507ce1c58309035a123c37341d3878203760cd80f70e3a1ba45c7872706b2037207bc0f70b09066e1f181d30716066c1a784a311f608cc36f419b8336074e1f180fd0dd1071e23082fa835b0d2c18f419b87160f8c0cd81ac83830d3c14840e181c21b8a0d2c2d30709029611980d5003a0d3c1948703034a09ac2ba85d1014a06fe13d870a80bb09bc02e41b18db21bdc08f86c4814b0c14144828f014906be0488449156106b625186e683531524231834080ef144408381f100ee0fbc216844503e6006455240d786a6035a0a3c3b3028d041e0478106834f00543d3401183f600420b6c16d0741067612e811f1769065e2b2856711c62a6c54982f481bf026c06f81ae832b07a4246841509e904661168486802f14440f88091002e09541d84017831e0244046810703720f6c0d38016815307ec00880a9003a063c0488255098d03c6393870300ce1c72054c239003a08dc13d841f01521d741418145026a28240ba40a983f6004411b827b083e08ac05480e906c628dc5358a8901e227dc0598485150103c6535816f0eb20a9402c8a7a815307ec008823704f608ac2ef80a9015602cc2688197023203c2054c1fb002202a40b5c54908c604661408340815309ec11b85df015202b4078c41f061229a4541847b09022a1c55f8a84815307ec008827b046e107c11585df06120e940ca80a90bc6115453589f715120a040a28a9d14f605ac15280f08153107c1d285e10bc6159c08c80050152281409a40a983f60044054819c8233107c0fd80110be602a40a281348153177c08c80a9017e0c840a288cc832b0e942f08a9303c204bc22b8bc3086105ae27c816b16b62a220b5c16b02de294c5bc89f680bf028402f408d832a027c16c808d00f1069e05081f2834b1c741428702833f11941f9419d9536222c3ab417589560b240e384aa82db1d042f14141853e29e209ac135094e143209aca6d02da279a097c4ff09ce22a453641038d8a025c35a40f18ebe1aec2ed8732815302a408182630e721cc4078873a81531b1c05486c2820f063c43740118022005407ec34f01b9004600a801101fa041c096848e820f11a400e40fd802a0044070838d091d03861da86d2810b136c52f4011802a021404180dd026a004407e8bc501c103f6008810704f62f141bd408580220214048825500220e6c1378319072a0adc07e8349013a04ba07ec31907360a041dc80fd16dd04be01f810c810b00445c7826f06320e540978141013a0e2c08682430ae60d2404282cc828304bc04e826f021a0d0c2b9412f80220e6c193848f071a0ed436c412d87160b7a088c43704ca0442087c09d0259037601f8b0a80e712d4374403384d60e2c1d088cf0486178c06e8567004201cc0364015802a043c09787a5069e00cc3d5838b11f608cc3d0412f802a043c5c7812e806712d400ac10f0f520d6401982dd0cea05043d280d502ea1eac1c58015050e06bc2f185670dba1544036809b025302640944175821e019c3d083eb0f5a0d64019839900d61484566876d085a0f5c21e83090586115c11882b903d21cf20a0c10f0f520d640a087ab0716005414388fb0bc61db43d086dd058a08c45a14141821e00cc1cc826d025f1eb417486dc821f08e4087801d025e09ec269412f8dce0e3447d822b0f6d043e00e8359021e0e2c00a88fb0bce16f41158359046e1cfc13d84110f5e0c24159412981820314093c3810aa9043e1ac85df0dd20e3447d822b0f71019e06a835900cd041e1cc84b682030e542b38a9d0aa201b42cb8581017e01ec24c842d066e0bba06bc0d709920cd207ec46b07fe0cfa07bc38d087d039e1fe844681c30d5c13d883081770e2c1c686f6814712e42fc408981a606fc08381c303822eda043c26f021d01760f6813d050a038430b404585020b5a01dc9f111a60a844f44001807601ac000403784e2011442240018bbe12d401d805d000200dc3ee87fd02aa200409487f5099208640f5847306f20ec201bc0870002017401d818f011200dc05181ed069a20ec1c8887710a9) (ReplayFast.packedGroup 6 0xa8414c813304be246a02fc05f01562dc44b0887b02d20dc200ec22b046608c40c78b9907ea0a7415081df03ba029c0a78b7107b60072150c4cd15760a7c0a7801d16e10a7e0ed80ab025d0a760b280e10a3e036213cc0c710ba09e40b9429b8396145c1188233045614b41108291053206b445881728533145c42e81b303d210dc5e088af14dd072e11980f1045603dc11880df04c604640c78b9907ea088408984ad0a3e072c1d54221831e2e641fa841b0a2214b411082c7014e0f6a139c195023206cc0398273099d0a5e2a78072852b10dc0d1429390ba05ca148c11b025a037c45881648507068c0d9828301ed0a3e14780ef14420a8450f428f94560a84516428d946229ac0778a22836b0fe452f404d837601340da428783660a0e03081b080a301442c0427f885a23fa020c45f178a153c30980410c4d09f61c8843504ce04820a0c0e3053a27d2071c03b01160a9c14d89ec81170aac1548140807700ec46982ad054629da043c09d171a021a03cc191011601e416d80e284f310dc021427194de11fc53641e583ce0794096426d80020652131c0f1179203da12fc173023e06b212dc5b5175509661d7855684a302740d3412b83a60d8c008839f0095023e12d83a70256023c278424b83ce02a201bc435017500460088036848b0044442403d802200f2000c011000100be008802e848700441e6423f8022228211ac011079108be008868c84530044335421d80221dc210dc0110fa50866008884a842b004441e421380221c8a108c0111075083e00887b4840f004437f420580221f72101c011101907fe008880883fb004440d41fb802220720fbc011103d07d6008882683e7004438c41d3802221120e0c011108d06fe008867e836700443bc41b180221fb20d7c0110fe906b600887fc834700443ff419b802220020cbc0110f090656008879882fb00443c7417380221e5a0b8c0110ca105b6008876282cb00443a6415380221d1a096c0110e6d04a60088752823700443b3411980221b52089c0110e49040e008870681fb004431d40fb80221c4207bc0110de503c6008872081c300443b440df80221b0206ec0110ec1036e008875a81b300443b240bb80221f1205bc0110dc902a600887d0814b0044415409b802220fa04bc011109d020600887d480e700443cd406b802220b2031c0110d29012e0088828807f00443f2403980221ef201ac18f112a2ac2019c4dd082d00961e78b5c803b144c28a83c2802b00441078784802302a400882e900950046025838d003a00940258039002a00442b38a9d00da00d42c0807b0c461dfa00ec039007e012c0088039002a007440381af0efe098c343838d074223ec0b685e10bc6179c2f287e3018a030454d85670bfa150c1198105100a09ec03e87e9061a00cc001860301b608c43a8404b8072012c05d801102261be2025c03900960d6425a86f48097004401c84790df100fe008804b06ae018a01cc0f7007e00e41ab806b04c2007400a80810612025c22880730d9d020613d801c80e710b4033406b803a0d5c0df403f896a03dc00e803906b20d5c13d8708807311e401c83c500221c1401f8b0c807311e41e2801d002200e4395839507160984035871f016e0e8439485e30bca2a742af82350a361b1c24c827b06be05cc386406b84c20e2c008801d002a0f1c2f18a9d0a3a00d421686db00cf024455840398022007400a81af073212d439480390e3e0c241d285e50abe150c03380fb04621b6c3638bb300ca0f941ae870c80cf0e64008827b0e1a103c27b849903fe149409182e714a100e619285e50a86157c2f385fd0bc22a6c00884b50e52007400a81af0db6190c5ee8165038200e406480c3061202641d480e105d9018e13d87e8802b018c1be8063092a0054033838d032e1612033c49500c60c245d5862b0b6223c403986e680c71254008801501ee1baa029c0530ac900ce068809b02110046008801d0066024400b806b00c601a403380bb034600943a186f502fa1bb2034c091031e06d400b823b1685019e0198011003a02440c781b9085a019c1c58261045d019e008801d006601ac07b809100c60954288818f04b607ac18487030e4e23c443b85e080c7020c232827e8067007400880a900660c9c125839b00d2018c37a86f100ce05c4376406380220074019824b064e0e6c03480a9071a018c3fb835911f605c43ed4063871a004400e80330496148c03483990a4210f4054834f01b217942a1806311f605c43ef4069806600741cc85210932148c21683270736004412580f700d21c6c369835906120e942f085e31536163c2cd8b0d04061bf411886be80d30074008824b01ee148c21e83990a420d3c19285e10bca2a6c2a18063161a05c43804063893213cc261852d08ca1002019c0a901022e3c05280bb00c601a41e380330bc60d0c36540698152025c3bb40338022007404080a50152018c13380bb07be0d3c1e385e3153a00d428e851b0cbe10b424c803305260a043b98069057e0f0a031c0a5015202ec0408b8f06121fe406a806304661f82052c081014a0e2c1e08a91010217842f18a9b153a00d458682330d9902965c780f7014a1c72040c309003a020405480bb05ba037407e88f10bc62a7401a86cb01be03c207ec0a9012e1dea078c2670152004400e835911e2)))) (q (q (ReplayFast.packedGroup 6 0x81c11d8b8f01be01740f940098002084c02b81130476002406f40578046081c13580f901ee07b458685750b4a085c09d84ac80470004011801d016d008e1098023021e03ea011c023045603da011c23101be084c11980f10942015c0118bbe80af03c413d80ca804310b421a81b9012203ea001c0f90002040c13383930486034c068822f020a02fc0638205000607dc13e820304f6028c0fe8bab00222a6422e80a50c4e026416084250ace08b4010400381a603e408280c7040a0314077822f01a2033c00081030726142412183290a222e3c1cd81fd00ae083c00b819700c210dc2ed82030032087c30a861b04f617bc03e8543014a0b4c00184f70b9a126c0bb405781a6090c06680f9020a031c10280ed017e015c0f382370251015e5c781fd046e0a344f3812900ae15fa082c0d301f200040818043086e065c2168435040602442a8856515362ac4585820e8207034c0fd40f981a6081a03fc1ed04c201fa079c2850409015602a82fc807f02a401f81a681d7031c06f40e5819603e206cc0d901c2055409440e386ce21e206dc26704ca046206ac31916ce04e2008c3070021032e1ad8010814f0a2c00840a5881e0042044c3bd028d01fe134808880d7096c42c400f801e064a034cb0d04090196586819680af141402b406388ba038202cc403062d015e167833880ab0a24008405182ca07bc094403580a20154004cb8f02b6000400480f7035e035401a823301d208141358b0d11ee15dc2ba80bf0b2616f42d2805700d609440d381e70399015e0d780d502b600040d981e9086e0ed403f8a27145e069c0d88259177209ec512801100b218940af8161060e0a3c158403580122e3c0d780d501ee056c3028035036607a41da807f034e06c400e80e914560a2413d8010806b04ec07b80010466136c102806901e601ec01a4009971e056c288800100c600741ef824301d201940ab8057001e001406580a5031e01a45698009168606da004c00903f22d72052c15b0262029400a811f03de0462052ca1d144a031c0f4811880cb2e3c031801d0486056c000806b04c2056c2848065040e09ac0f6811903d210dc07184bc80d72c8403480a7006901961c9885903de133c2b2824715361cd408482770029018e5c7815b0466090c07484db00c6083c0f780b680c7079c513808b04de133a02ac051035a03c41c98055003a2c44054818103a5015602881ad01e207bc0fe405182b608e411580f103fa09ac0698051002e092c05484db027a247c51380e90a920e6c22b852f098601542d185a70ace164c03681cf00f6061c2634051847208ac078817303d2014403f821102d607f406980e904f60164095405183fa034c0ad80a909b604f402880ea808f07bc0cd4035831e2ac400e8035008e0dd2025c169025900fe072821a80770194008403985a200ec0084033818e22e2008c03903fe09ac0698001014a040c008806b02aa012c2678104802300e40ff826b02060004052839300222e3c0fa88f30209004601c81ff01a60004052804b0206217401f80631672004411b8033167e036c20f812e80c708dc017841f147100460748363002228da01cc103000202941c98063003a00e4137807700d62c440fa88f3045600fa088c18514bd041611c803e80670e6c111823702b200cc57b40e590ba02da047c293036500de01b821a80ef0e4c0888040802f041c28881f107de063c0ed8077002e01e40478b9915a600d403d813b01ca03cc10183bb03f503ce13580d3161a15cc2ba85670b4a01b410b821504820e4408240e5820e14440f883ef031e076c03b801700f2023c5cc814915a600d403d80fb0426037c103838f086a09ac0728167076216fc0f580d310e5023e1fa808e81c7062405b820701a6062c0c6824d0492061c07e811f04ba000410988730b32067410080e30b5215e458640e3818603240f680d3068e085c1f8813f06dd022e103813d016d005600a820480e309ac2d5818710ed01461cd85490a5e115c261820b03c500ee01d80e3011605044f5401d80e20484028822b003a044c0cd80c7008610b421a806701350076091862701e60072091c121031e2e641fa841b00a200741158a9d024603dc130888901f6019c21684290a32135c25080f082471d0c0284121846608c4028822b024601441c9826700e208ac00082790366066c14a812080e3000400e822500e2137c118822b044a000414881b51402077c0ba412380020a441318118810710dc0b9405180020144118811a80a30004109822b034600740ad8051044a01c40ca8133050206ac10a4071803a063c5908421014e0ff455883db01062d72028c01d044a0004028819500bf063c10640518456000445d81a2803b000400e822b046208cc0288195031e2e641fa811b0442025c25682a100be2b4a028c11b0346066409188ba8057115c028401d8536072c11582310466145c1c9801d0522053c0ee814d03ae094c0158123026900ae015827b00e1094e28b8283046a0fda0efc23104662d5a09ac2330a2e08c4148813516fe2d6c1e781df04be217413d828683bf292c52d847714b107760ee81e1015606d60978b7d02bb06d42be815d04a507762668abb026605d20a7c22b0a2e08c41c9801d052208cc0a781dd099a0a7a0a7c22b0a2e08c41c9801d052208cc02f81df1576) (ReplayFast.packedGroup 6 0x28c4004800702b6120404785810c2a187c54d85470006216407981ae800f000c11e4005800600140008b8f048603a411d8025147200242428a350166276c0b7811b025205b40b283930125000e115800b002a022c0018009000e00542b98579153a18ac02480bb178a026a001c0150016022c00180090026001c00780010036006410f804300f602fc02682091475006e0038015161600da009c00b002a08dc00480cd00fa01dc0038005000208e4115815100ba00f409781e7006202cc138400b8026002c11580e90736005400780050a9214bc1fe833b067a00e405784468027002c11580e90736005400780b10a92039c297400b846e08e400a80050456136c0018a31147228a42428027038628d40568a02800f08dc1158239000e0054009801f019a03a45dd800b0a220e6c00d80290046079c125820f161a15d413d855f00760392014c27b005d008e0028a6c8037003c048825502a60274585857704f617bc2a28011038d002e236803d0016054a009c2390456000c006802f061e28d42428a30801b001451c4007801a004c007800700b203fc0c882ea802f09ec0084015801e000400a808d013e01e200ac237001e005c11c801d0006063c00280150142165430389db146228e40b780d8802b003c00e8107031e0fd420285f304ae006c08a400f805a0024011800f005609b2007c023001e007400480150b02185454d8065005221745868129046e0812011c00f003a00b400480150002086401181fc805b00d400a800f000a000400e802d171e090c0748a3b147211ec2728a3c806b003c00e8025005b000c0048015000208fc08585730af22a7431585811756025a012cb8f01050056000800f00120054136801d0006113404b8025009e00ae014808e804b00145c780e90106120451c40158012003c21b801d032e01c40d98239086e0024007801d032e000411a8b0d000609ec2ba855f009e039401d8088801f005400780250152021c014c0051781009e0548411010d00960078001002a086c21b8001043608e400483f7034d00561da800f843a08a4000819504ea2c2c04e846102fa15cc2bb85670a8a002442c806d0aa206cc06080c50456065c13d801100c20bf403a80a7024d00160028179002900160138233004e08e400a83fb02ae001402d817b004e13a4000800f052213f40f48003032a00d41394005802a0fec0ab800510ae172c013800104722b4c252802d01220092013c01507f60f4c20c4015808e011400a802b015e130405580271642002411c8125005206ec15e852d0016015a023c233008b0114015401580560054022c0270596107a00ac015004f060c01540158056050c0228a4b09f6140428282330472020c00a80d5004e0442022c4e90056050c00081e5008a10b423b808503d2065410e8035003a000c14b404589f600040228233171e14b412180e9115e28ea022c1e5001201140f48073043a0074001844c808b000408d80e100c6052a015c0010056011400e8003089a011c04b8b8f010603a451489db0476058c08d40478056011400e800900061134028804703ed01c6133850903da01c442c40478472011a028c01d09d200d411c8050808b00ac119804480fb000403e4045805600040228b8f0106090c07488fd047228a44ed8163047605940a9812900fe046a022c045005501de0b8807702a50116045800904720914236804514ce27f40b180518476014203bc07701c1022e000810300fb025c0e2821a80bf01f40d8404b8002022c10c402b800200ac0ad815d07aa182c277804b007a08ac01f81e70089012e0ad83d50c1610840a2403d80ba056c0f38a5f14e2117c01e402b8012023c01582370456036427783cf07aa021410f89fb14b229bc03d84c1009500ae004808f08160264043801d047a0f4c0bf805f011210dc2ed821f0c2a01ec54d80a3012a02d40f082ff0055028e0868109047e06a412140998012023c1da8b0b011215cc2b382c50aa205fc0758164811f000410c811b000208c411b808b83f602e40d14089800204b40ca8237011d021e0008153047608dc01f40858002046c21a843701ba23fc0964037800200da041c243017901f610a885d04210116236804480e301c42b2406181a6021a02ec20f01520554040405782a6083c0d380f50101012e0d0804a809f020c10c4045848a29c2011c1170b01008609b80968013008c10380010426002408c80db004202dc02780f700ae03c4069805d0c2a10dc00c804480bb09ac308404582aa044c2888baf0a32147407d849906ca2c342ba85d101ae07cc0cf839b011201142f74057809e08e407b404f809e008c10381ed004202dc00082130012036c08c850901e201c430a8360809f008c10381ed004202dc13580010426002406d81190a1203f40698227161a01c42b985750b32093c2d2818d0316085c1f8804f0476037a027c1ed023e067409f8201009e032406183a8804300241da81188013008c103800901e2000410981550226015c05b818f002e03dc0f684a1004221dc1bb4057804603e4103800901e20004109850900ae03dc0f68261094207242cc8615176a16cc28c811d04fe0eaa02bc00901e2008c1038155022608dc0de802301be022c0f38084801308e40118207001202dc02b8113161a15e43158bc480af002405b80f70046)) (q (ReplayFast.packedGroup 3 0x1c00080050041001e00480050006003c0cc80070012014c42c4007837e01040cd4005800a08cc00280030002002400e803f000e09bc0058011035e22fc2b98577153a1514024800d02020bfc187825108c20152008c00b0726217447981d28017000c00081a3043200cc0e04007800a00740008003007e00240038b0b013a15cc2bb85670a8a076413a80e3002e0032003c005003a0004001803f0012068c00881d10b0100160018005000e0024025800b0023000c0008009001e10b421a800d0122019c13d839504aa00fc037846100220692006c0030002017a005c581008618540638a9b00d1001e0748243001a) (q (ReplayFast.packedGroup 1 0xc00780010016068c04b81fb095a07b409d85a08017001c00e80050006003c0ea819b00e207da003c0050006000400380810436069c0358008800f) (ReplayFast.packedGroup 0 0x24003801d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19209 : (runProg 6 (evenMask 217) (s19209,get4 s19209 0) p19209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h39 h56 h64 h72 h76 h79 h80 h88 h92 h96 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u72 Z817 72) 80) 96)
  have u112 := (R u96 (R u80 (R u72 Z823 72) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u92 (R u80 Z1638 80) 92) 96)
  have u94 := (R u96 (R u92 (R u80 Z1644 80) 92) 96)
  have u128 := (R u96 (R u92 (R u80 Z1651 80) 92) 96)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s19209 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5646 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1328 u28 28),Z7054,(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u113 Z2614 113),Z3842⟩,⟨⟨Z264,Z6036,Z264,Z264⟩,⟨(R u106 (R u98 Z1755 98) 106),(R (R Z7802 u64 64) u128 128),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,(R u56 Z2853 56),(R Z4451 u112 112)⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z6352,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,(R u39 Z2032 39),(R u92 Z3093 92),(R Z5135 u78 78)⟩,⟨⟨Z1031,Z6602,Z1031,Z1031⟩,(R u109 Z2325 109),Z3491,Z5445⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5705,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1388 92),(R Z7232 u88 88),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R Z2680 u120 120),Z3879⟩,⟨⟨(R u72 Z332 72),Z6086,(R u72 Z332 72),(R u72 Z332 72)⟩,Z1826,Z2959,Z4619⟩,⟨⟨Z906,(R Z6404 u88 88),Z906,Z906⟩,(R u106 (R u98 Z2176 98) 106),(R (R Z3207 u94 94) u128 128),(R (R Z5184 u78 78) u112 112)⟩,⟨⟨Z1107,Z6634,Z1107,Z1107⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3572,Z5509⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5815,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1469 29),(R (R Z7500 u64 64) u128 128),(R u29 Z1469 29),(R u29 Z1469 29)⟩,Z2770,(R Z4183 u78 78)⟩,⟨⟨(R u12 Z460 12),Z6146,(R u12 Z460 12),(R u12 Z460 12)⟩,(R u98 Z1855 98),Z2994,(R (R Z5083 u78 78) u112 112)⟩,⟨⟨Z957,Z6444,Z957,Z957⟩,Z2237,Z3331,Z5330⟩,⟨⟨Z1151,(R (R Z6672 u64 64) u128 128),Z1151,Z1151⟩,(R u113 Z2519 113),Z3672,Z5550⟩⟩,⟨⟨⟨Z139,Z5994,Z139,Z139⟩,⟨(R u29 Z1507 29),(R (R Z7611 u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u56 (R u39 Z2797 39) 56),Z4318⟩,⟨⟨(R u15 Z531 15),Z6210,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1945 u34 34),Z3044,(R Z5106 u78 78)⟩,⟨⟨Z993,(R (R (R Z6492 u64 64) u88 88) u128 128),Z993,Z993⟩,(R u106 Z2282 106),Z3436,(R Z5385 u112 112)⟩,⟨⟨(R (R Z1199 u88 88) u95 95),(R Z6806 u88 88),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R u113 (R u98 Z2558 98) 113),Z3758,Z5596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5667 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1335 92),Z7086,(R u92 Z1335 92),(R u92 Z1335 92)⟩,Z2626,Z3858⟩,⟨⟨(R Z270 u8 8),Z6050,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u39 Z1770 39),(R (R Z7822 u64 64) u128 128),(R u39 Z1770 39),(R u39 Z1770 39)⟩,(R u56 Z2863 56),Z4467⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z6368,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,(R u56 (R u39 Z2038 39) 56),(R u45 (R u29 Z3115 29) 45),(R Z5154 u78 78)⟩,⟨⟨(R u29 Z1044 29),Z6610,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2331 45),Z3505,Z5453⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5780 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1412 u95 95),(R (R Z7331 u64 64) u128 128),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u113 Z2719 113),Z3884⟩,⟨⟨(R u72 Z383 72),Z6094,(R u72 Z383 72),(R u72 Z383 72)⟩,Z1836,(R Z2971 u42 42),(R Z4699 u112 112)⟩,⟨⟨Z922,Z6420,Z922,Z922⟩,Z2189,(R (R Z3234 u47 47) u64 64),(R Z5191 u78 78)⟩,⟨⟨Z1117,Z6644,Z1117,Z1117⟩,(R u49 Z2497 49),Z3578,Z5518⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5856 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1474 29),(R Z7508 u88 88),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2780,Z4258⟩,⟨⟨(R u12 Z473 12),Z6156,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u98 Z1859 98),Z3009,(R Z5088 u78 78)⟩,⟨⟨Z968,(R Z6460 u88 88),Z968,Z968⟩,Z2242,Z3339,Z5339⟩,⟨⟨Z1160,(R (R Z6688 u64 64) u128 128),Z1160,Z1160⟩,(R u49 Z2526 49),Z3684,Z5557⟩⟩,⟨⟨⟨(R u72 Z173 72),Z6004,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u29 Z1564 29),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R Z2835 u120 120),Z4346⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z6238,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R u98 Z1963 98),Z3052,(R Z5113 u78 78)⟩,⟨⟨Z1001,Z6576,Z1001,Z1001⟩,(R u45 Z2300 45),Z3454,(R Z5411 u112 112)⟩,⟨⟨(R u56 Z1214 56),Z6848,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u49 Z2579 49),Z3762,Z5616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5678,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1360,Z7092,Z1360,Z1360⟩,(R u56 Z2646 56),Z3866⟩,⟨⟨(R u72 Z289 72),Z6070,(R u72 Z289 72),(R u72 Z289 72)⟩,(R (R Z1813 u97 97) u103 103),(R u49 Z2895 49),Z4507⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6382,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R (R (R Z2077 u103 103) u112 112) u120 120),(R u109 (R u93 Z3147 93) 109),(R (R Z5160 u78 78) u112 112)⟩,⟨⟨(R u93 Z1076 93),Z6618,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2338 45),Z3531,(R Z5494 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5788,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 (R u92 Z1444 92) 96),(R (R (R Z7342 u64 64) u88 88) u128 128),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,(R u56 Z2746 56),(R Z4133 u78 78)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z6114,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,Z1843,Z2979,Z4727⟩,⟨⟨Z930,Z6428,Z930,Z930⟩,Z2209,(R (R Z3261 u95 95) u128 128),Z5315⟩,⟨⟨Z1128,(R (R Z6651 u64 64) u128 128),Z1128,Z1128⟩,(R u113 Z2507 113),Z3613,Z5523⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5954,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1493 93),(R (R Z7545 u64 64) u128 128),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R Z2784 u120 120),(R Z4293 u112 112)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z6170,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,Z1869,Z3026,(R Z5093 u78 78)⟩,⟨⟨Z983,(R Z6470 u88 88),Z983,Z983⟩,(R u12 Z2251 12),Z3357,Z5351⟩,⟨⟨Z1171,Z6696,Z1171,Z1171⟩,(R u113 Z2550 113),Z3719,(R Z5578 u112 112)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z6012,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1568 29),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2839 u103 103),Z4358⟩,⟨⟨(R u12 Z574 12),Z6262,(R u12 Z574 12),(R u12 Z574 12)⟩,(R u39 Z1983 39),Z3066,(R Z5121 u78 78)⟩,⟨⟨(R Z1013 u28 28),Z6584,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u109 Z2316 109),Z3460,(R Z5426 u112 112)⟩,⟨⟨(R u93 Z1286 93),Z6857,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u49 Z2590 49),Z3793,Z5623⟩⟩⟩,⟨⟨⟨⟨Z35,Z5697,Z35,Z35⟩,⟨(R Z1383 u28 28),(R (R (R Z7117 u64 64) u88 88) u128 128),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R Z2676 u120 120),Z3875⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z6078,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1818,Z2946,Z4583⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6394,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 (R u106 Z2110 106) 109),(R Z3180 u64 64),(R (R Z5178 u78 78) u112 112)⟩,⟨⟨Z1095,(R (R Z6626 u64 64) u128 128),Z1095,Z1095⟩,(R u109 Z2363 109),Z3563,(R Z5501 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5806,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 (R u92 Z1452 92) 96),(R (R Z7387 u64 64) u128 128),(R u96 (R u92 Z1452 92) 96),(R u96 (R u92 Z1452 92) 96)⟩,(R u56 Z2750 56),(R Z4167 u78 78)⟩,⟨⟨(R u65 Z434 65),Z6134,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u98 Z1848 98),(R u106 Z2988 106),(R Z5076 u78 78)⟩,⟨⟨Z934,Z6436,Z934,Z934⟩,Z2224,Z3320,Z5324⟩,⟨⟨(R (R Z1145 u88 88) u94 94),Z6658,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u113 Z2512 113),Z3649,Z5530⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5978,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1498 93),(R (R Z7560 u64 64) u128 128),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u56 (R u39 Z2790 39) 56),Z4306⟩,⟨⟨(R u15 Z524 15),(R Z6188 u88 88),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u109 Z1906 109),Z3037,(R Z5100 u78 78)⟩,⟨⟨Z988,(R Z6478 u88 88),Z988,Z988⟩,(R u12 Z2261 12),Z3375,Z5376⟩,⟨⟨Z1193,(R (R Z6708 u64 64) u128 128),Z1193,Z1193⟩,(R u113 (R u98 Z2554 98) 113),Z3738,Z5589⟩⟩,⟨⟨⟨Z244,(R (R Z6026 u64 64) u128 128),Z244,Z244⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7776,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u56 Z2846 56),Z4417⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z6280,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,(R (R u39 Z1998 39) u47 47),(R u92 Z3082 92),(R Z5126 u78 78)⟩,⟨⟨(R u92 Z1024 92),Z6594,(R u92 Z1024 92),(R u92 Z1024 92)⟩,(R u109 Z2321 109),Z3465,(R Z5438 u112 112)⟩,⟨⟨Z1304,(R (R Z6873 u64 64) u128 128),Z1304,Z1304⟩,(R u113 Z2604 113),Z3823,Z5641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5650,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1329 u28 28),(R (R Z7067 u64 64) u128 128),(R Z1329 u28 28),(R Z1329 u28 28)⟩,(R u113 Z2615 113),Z3847⟩,⟨⟨Z265,Z6038,Z265,Z265⟩,⟨(R u106 (R u98 Z1756 98) 106),(R (R Z7807 u64 64) u128 128),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,(R u56 Z2856 56),Z4461⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z6354 u88 88),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,(R u56 (R u39 Z2033 39) 56),(R u92 Z3094 92),(R Z5136 u78 78)⟩,⟨⟨(R u92 Z1035 92),Z6604,(R u92 Z1035 92),(R u92 Z1035 92)⟩,(R u109 Z2326 109),Z3495,Z5448⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5706,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1394 92),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u92 Z1394 92),(R u92 Z1394 92)⟩,Z2705,Z3880⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z6088,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1827,Z2961,(R Z4675 u112 112)⟩,⟨⟨Z907,Z6414,Z907,Z907⟩,(R u106 (R u98 Z2177 98) 106),(R (R Z3208 u94 94) u128 128),(R (R Z5185 u78 78) u112 112)⟩,⟨⟨Z1108,Z6636,Z1108,Z1108⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3574,Z5512⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5816,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1470 29),(R Z7503 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2777,(R Z4185 u78 78)⟩,⟨⟨(R u12 Z462 12),Z6148,(R u12 Z462 12),(R u12 Z462 12)⟩,(R u98 Z1856 98),Z2999,(R Z5085 u78 78)⟩,⟨⟨Z959,(R (R Z6446 u64 64) u128 128),Z959,Z959⟩,Z2239,Z3333,Z5331⟩,⟨⟨Z1154,Z6676,Z1154,Z1154⟩,(R u113 (R Z2521 u97 97) 113),Z3675,Z5553⟩⟩,⟨⟨⟨Z141,Z5996,Z141,Z141⟩,⟨(R u29 Z1508 29),(R (R Z7617 u64 64) u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2828,Z4322⟩,⟨⟨Z554,Z6214,Z554,Z554⟩,(R Z1946 u34 34),Z3045,(R Z5109 u78 78)⟩,⟨⟨Z995,Z6570,Z995,Z995⟩,(R (R Z2293 u76 76) u112 112),Z3439,(R Z5403 u112 112)⟩,⟨⟨Z1202,(R (R Z6817 u64 64) u128 128),Z1202,Z1202⟩,Z2575,Z3759,Z5597⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1347 92),Z7088,(R u92 Z1347 92),(R u92 Z1347 92)⟩,Z2628,Z3860⟩,⟨⟨(R u72 Z276 72),(R Z6054 u88 88),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u39 Z1772 39),(R (R Z7829 u64 64) u128 128),(R u39 Z1772 39),(R u39 Z1772 39)⟩,(R (R u56 Z2864 56) u64 64),Z4479⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z6374,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,(R u56 Z2044 56),(R u45 (R u29 Z3121 29) 45),(R Z5155 u78 78)⟩,⟨⟨(R u29 Z1050 29),Z6612,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u45 Z2332 45),Z3515,Z5464⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5781 u112 112),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u96 (R u92 Z1440 92) 96),(R Z7334 u88 88),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,Z2731,Z3885⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z6098 u64 64) u128 128),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,Z1837,Z2973,(R Z4703 u112 112)⟩,⟨⟨Z926,Z6422,Z926,Z926⟩,Z2197,(R (R Z3235 u47 47) u64 64),(R Z5192 u78 78)⟩,⟨⟨Z1118,Z6646,Z1118,Z1118⟩,(R u49 Z2498 49),Z3589,Z5519⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5866 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1476 29),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R Z2781 u120 120),Z4262⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z6158,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,(R u98 Z1860 98),Z3018,(R Z5089 u78 78)⟩,⟨⟨Z972,(R Z6462 u88 88),Z972,Z972⟩,Z2247,Z3341,Z5346⟩,⟨⟨Z1167,Z6690,Z1167,Z1167⟩,(R u49 Z2529 49),Z3688,Z5558⟩⟩,⟨⟨⟨(R u72 Z174 72),Z6006,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R (R Z7672 u64 64) u88 88) u128 128),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R (R Z2836 u103 103) u120 120),(R Z4349 u112 112)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z6242,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,Z1966,Z3054,(R Z5114 u78 78)⟩,⟨⟨Z1002,Z6578,Z1002,Z1002⟩,(R (R u45 (R Z2312 u13 13) 45) u47 47),Z3455,Z5417⟩,⟨⟨Z1254,Z6849,Z1254,Z1254⟩,(R u49 Z2587 49),Z3763,Z5619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5679,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1376,Z7093,Z1376,Z1376⟩,(R u56 Z2647 56),Z3868⟩,⟨⟨(R Z298 u78 78),Z6072,(R Z298 u78 78),(R Z298 u78 78)⟩,(R (R Z1814 u97 97) u103 103),(R u113 Z2921 113),Z4511⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6384,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2083,(R u109 (R u93 Z3150 93) 109),(R Z5162 u78 78)⟩,⟨⟨(R u93 Z1077 93),Z6620,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2339 45),Z3540,Z5496⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z5802 u112 112),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u96 (R u92 Z1446 92) 96),Z7363,(R u96 (R u92 Z1446 92) 96),(R u96 (R u92 Z1446 92) 96)⟩,(R u56 Z2747 56),(R Z4141 u78 78)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z6118,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,(R Z1844 u34 34),Z2983,Z4731⟩,⟨⟨Z931,Z6430,Z931,Z931⟩,(R Z2211 u47 47),(R Z3263 u95 95),Z5317⟩,⟨⟨Z1140,(R (R Z6652 u64 64) u128 128),Z1140,Z1140⟩,(R u113 Z2508 113),Z3620,Z5526⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5958,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1494 93),(R (R Z7551 u64 64) u128 128),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2785,(R Z4294 u112 112)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6178,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z1871,Z3030,(R Z5096 u78 78)⟩,⟨⟨Z984,(R Z6472 u88 88),Z984,Z984⟩,(R u12 Z2252 12),Z3359,(R Z5358 u112 112)⟩,⟨⟨Z1172,(R (R Z6698 u64 64) u128 128),Z1172,Z1172⟩,(R u113 (R u98 Z2551 98) 113),Z3724,(R Z5579 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6014,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R (R Z7687 u64 64) u88 88) u128 128),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R u56 Z2841 56),Z4362⟩,⟨⟨(R u12 Z580 12),Z6270,(R u12 Z580 12),(R u12 Z580 12)⟩,(R u39 Z1984 39),(R (R Z3075 u28 28) u64 64),(R (R Z5122 u78 78) u112 112)⟩,⟨⟨(R u92 Z1017 92),Z6586,(R u92 Z1017 92),(R u92 Z1017 92)⟩,(R u109 Z2317 109),Z3462,Z5431⟩,⟨⟨(R u93 Z1287 93),(R (R Z6862 u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u49 Z2591 49),Z3794,Z5624⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5699 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1384 u28 28),(R (R Z7169 u64 64) u128 128),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R Z2677 u120 120),Z3876⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z6080,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1823,Z2947,Z4587⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z6398 u64 64) u128 128),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 (R u106 Z2115 106) 109),(R Z3181 u64 64),(R Z5180 u78 78)⟩,⟨⟨Z1096,(R (R Z6628 u64 64) u128 128),Z1096,Z1096⟩,(R u109 Z2420 109),Z3564,(R Z5502 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5808 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 (R u92 Z1457 92) 96),(R (R Z7391 u64 64) u128 128),(R u96 (R u92 Z1457 92) 96),(R u96 (R u92 Z1457 92) 96)⟩,Z2754,(R (R Z4169 u78 78) u112 112)⟩,⟨⟨(R u65 Z440 65),Z6138,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1849,(R u106 Z2989 106),(R Z5078 u78 78)⟩,⟨⟨Z936,Z6438,Z936,Z936⟩,Z2225,Z3321,Z5326⟩,⟨⟨(R (R Z1147 u88 88) u94 94),Z6660,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u113 Z2514 113),Z3651,Z5531⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R Z7563 u64 64) u128 128),(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,(R u56 (R u39 Z2793 39) 56),Z4310⟩,⟨⟨(R u15 Z525 15),Z6198,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u109 Z1917 109),Z3038,(R Z5101 u78 78)⟩,⟨⟨Z989,(R Z6480 u88 88),Z989,Z989⟩,(R u12 Z2262 12),Z3432,(R Z5377 u112 112)⟩,⟨⟨(R (R Z1195 u88 88) u95 95),(R (R Z6778 u64 64) u128 128),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,(R u113 Z2555 113),Z3739,Z5592⟩⟩,⟨⟨⟨Z247,(R (R Z6028 u64 64) u128 128),Z247,Z247⟩,⟨(R u106 (R u98 Z1749 98) 106),(R (R Z7781 u64 64) u128 128),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u56 Z2847 56),Z4435⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z6290 u64 64) u128 128),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,(R (R u39 Z2001 39) u47 47),(R u92 Z3087 92),(R Z5129 u78 78)⟩,⟨⟨Z1025,(R (R Z6598 u64 64) u128 128),Z1025,Z1025⟩,(R u109 Z2322 109),Z3467,Z5440⟩,⟨⟨Z1307,(R (R Z6877 u64 64) u128 128),Z1307,Z1307⟩,(R u113 Z2605 113),Z3826,Z5642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1330 u28 28),Z7082,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u113 Z2616 113),Z3854⟩,⟨⟨Z267,Z6046,Z267,Z267⟩,⟨(R u98 (R Z1761 u97 97) 98),(R (R Z7811 u64 64) u128 128),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u56 Z2859 56),Z4463⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z6356 u88 88),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,(R u39 Z2035 39),(R u92 Z3098 92),(R Z5137 u78 78)⟩,⟨⟨(R Z1038 u88 88),Z6606,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z2328 109),Z3498,(R Z5449 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1395 92),(R Z7308 u88 88),(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u113 Z2708 113),Z3881⟩,⟨⟨(R u72 Z380 72),Z6090,(R u72 Z380 72),(R u72 Z380 72)⟩,Z1828,Z2964,Z4683⟩,⟨⟨Z908,Z6416,Z908,Z908⟩,(R u106 (R u98 Z2182 98) 106),(R Z3209 u94 94),(R (R Z5186 u78 78) u112 112)⟩,⟨⟨Z1111,Z6638,Z1111,Z1111⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3575,Z5515⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5854 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1472 29),(R Z7505 u88 88),(R u29 Z1472 29),(R u29 Z1472 29)⟩,Z2778,(R Z4187 u78 78)⟩,⟨⟨(R u12 Z470 12),Z6150,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u98 Z1857 98),Z3005,(R Z5086 u78 78)⟩,⟨⟨Z960,(R (R Z6448 u64 64) u128 128),Z960,Z960⟩,Z2240,Z3335,Z5334⟩,⟨⟨Z1155,Z6680,Z1155,Z1155⟩,(R u49 Z2523 49),Z3680,(R Z5554 u112 112)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5998,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1509 29),(R (R Z7622 u64 64) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2831,Z4330⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z6218,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1948,Z3048,(R (R Z5110 u78 78) u112 112)⟩,⟨⟨Z996,Z6572,Z996,Z996⟩,(R u45 Z2298 45),Z3451,(R Z5409 u112 112)⟩,⟨⟨(R u56 Z1205 56),(R Z6823 u88 88),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u49 Z2577 49),Z3760,(R Z5612 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5675 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1348 92),Z7089,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u56 Z2633 56),Z3861⟩,⟨⟨(R u72 Z277 72),(R Z6056 u88 88),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1789,(R (R Z7839 u64 64) u128 128),Z1789,Z1789⟩,(R (R u56 Z2865 56) u64 64),(R Z4493 u112 112)⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z6378,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,(R u56 Z2047 56),(R u45 (R u29 Z3125 29) 45),(R Z5156 u78 78)⟩,⟨⟨(R u29 Z1051 29),Z6614,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u45 Z2333 45),Z3527,Z5475⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5782 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 Z1441 92),(R Z7337 u88 88),(R u92 Z1441 92),(R u92 Z1441 92)⟩,Z2734,(R Z4126 u78 78)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z6100 u64 64) u128 128),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,Z1838,Z2976,(R Z4707 u112 112)⟩,⟨⟨Z927,Z6424,Z927,Z927⟩,Z2198,(R (R Z3259 u95 95) u128 128),Z5313⟩,⟨⟨Z1119,Z6648,Z1119,Z1119⟩,(R u49 Z2505 49),Z3591,Z5520⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5867 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1477 29),Z7533,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R Z2782 u120 120),Z4265⟩,⟨⟨Z512,Z6162,Z512,Z512⟩,Z1861,Z3023,(R Z5090 u78 78)⟩,⟨⟨Z979,(R Z6464 u88 88),Z979,Z979⟩,Z2248,Z3351,(R Z5347 u112 112)⟩,⟨⟨Z1169,Z6692,Z1169,Z1169⟩,(R u49 Z2531 49),Z3703,(R Z5572 u112 112)⟩⟩,⟨⟨⟨(R u72 Z179 72),Z6008,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u29 Z1566 29),(R (R (R Z7677 u64 64) u88 88) u128 128),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R (R Z2837 u103 103) u120 120),(R Z4350 u112 112)⟩,⟨⟨(R u12 Z567 12),(R Z6246 u88 88),(R u12 Z567 12),(R u12 Z567 12)⟩,(R u98 Z1969 98),Z3055,(R Z5115 u78 78)⟩,⟨⟨Z1005,Z6580,Z1005,Z1005⟩,(R u109 Z2313 109),Z3456,Z5418⟩,⟨⟨(R u29 Z1255 29),Z6850,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u49 Z2588 49),Z3771,(R Z5620 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5693 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1380,(R (R Z7094 u64 64) u128 128),Z1380,Z1380⟩,Z2652,Z3873⟩,⟨⟨Z300,Z6074,Z300,Z300⟩,(R Z1815 u97 97),(R u113 Z2933 113),(R Z4569 u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6386,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z2096 45),(R u109 (R u93 Z3151 93) 109),(R Z5163 u78 78)⟩,⟨⟨(R u93 Z1082 93),Z6622,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u109 (R u106 Z2360 106) 109),Z3542,Z5497⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5804,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u92 Z1448 92),(R (R Z7376 u64 64) u128 128),(R u92 Z1448 92),(R u92 Z1448 92)⟩,(R u56 Z2748 56),(R Z4151 u78 78)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z6122 u88 88),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,(R u98 Z1845 98),(R u106 Z2984 106),(R Z5073 u78 78)⟩,⟨⟨Z932,Z6432,Z932,Z932⟩,(R Z2212 u47 47),Z3317,Z5321⟩,⟨⟨(R (R Z1142 u88 88) u94 94),Z6654,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u113 Z2510 113),Z3642,(R Z5527 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5962,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1496 93),Z7553,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R Z2786 u120 120),(R Z4295 u112 112)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6184,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R u45 (R u39 Z1873 39) 45),Z3031,(R (R Z5097 u78 78) u112 112)⟩,⟨⟨Z985,(R Z6474 u88 88),Z985,Z985⟩,Z2259,Z3372,Z5361⟩,⟨⟨Z1173,(R (R Z6700 u64 64) u128 128),Z1173,Z1173⟩,(R u113 Z2552 113),Z3733,(R Z5580 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6016,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7769,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u56 Z2843 56),Z4369⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z6274,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,(R u39 Z1987 39),(R (R Z3077 u28 28) u64 64),(R Z5124 u78 78)⟩,⟨⟨Z1019,Z6588,Z1019,Z1019⟩,(R u109 Z2318 109),Z3463,Z5434⟩,⟨⟨(R u93 Z1292 93),Z6863,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u113 Z2602 113),Z3799,(R Z5638 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5700 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1385 u28 28),Z7174,(R Z1385 u28 28),(R Z1385 u28 28)⟩,Z2678,Z3877⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z6082,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1824,Z2950,(R Z4603 u112 112)⟩,⟨⟨Z883,(R (R Z6400 u64 64) u128 128),Z883,Z883⟩,(R u109 Z2121 109),(R Z3182 u64 64),(R Z5181 u78 78)⟩,⟨⟨Z1098,Z6630,Z1098,Z1098⟩,(R (R Z2456 u47 47) u64 64),Z3566,Z5506⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5809 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 (R Z1463 u76 76) 92),(R (R Z7394 u64 64) u128 128),(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,Z2768,(R (R Z4171 u78 78) u112 112)⟩,⟨⟨Z455,Z6140,Z455,Z455⟩,Z1850,Z2990,(R Z5079 u78 78)⟩,⟨⟨Z941,Z6440,Z941,Z941⟩,Z2235,Z3323,Z5327⟩,⟨⟨Z1148,Z6662,Z1148,Z1148⟩,(R u113 Z2515 113),Z3656,(R Z5546 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5982 u88 88),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1505 29),(R Z7572 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u56 (R u39 Z2795 39) 56),Z4314⟩,⟨⟨(R u15 Z529 15),Z6200,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1924,Z3042,(R Z5102 u78 78)⟩,⟨⟨Z990,(R Z6486 u88 88),Z990,Z990⟩,(R u106 Z2270 106),Z3433,Z5379⟩,⟨⟨(R (R Z1196 u88 88) u95 95),(R Z6794 u88 88),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,(R u113 (R u98 Z2556 98) 113),Z3741,(R Z5593 u112 112)⟩⟩,⟨⟨⟨Z255,Z6030,Z255,Z255⟩,⟨(R u98 Z1751 98),(R (R Z7793 u64 64) u128 128),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u56 Z2850 56),Z4447⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6291 u64 64) u128 128),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R (R u39 Z2002 39) u47 47),(R u92 Z3088 92),(R Z5132 u78 78)⟩,⟨⟨(R u92 Z1029 92),(R (R Z6599 u64 64) u128 128),(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u109 Z2323 109),Z3488,Z5441⟩,⟨⟨Z1316,(R (R Z6880 u64 64) u128 128),Z1316,Z1316⟩,(R u113 Z2612 113),Z3829,(R Z5644 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5652,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1333 u28 28),(R Z7083 u88 88),(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u113 Z2617 113),Z3855⟩,⟨⟨(R Z268 u8 8),Z6048,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1765,(R (R Z7814 u64 64) u128 128),Z1765,Z1765⟩,(R (R u56 Z2861 56) u64 64),Z4465⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z6366,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,(R u56 (R u39 Z2036 39) 56),Z3105,(R (R Z5152 u78 78) u112 112)⟩,⟨⟨Z1042,Z6608,Z1042,Z1042⟩,Z2329,Z3500,Z5452⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5774 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1396 92),(R Z7320 u88 88),(R u92 Z1396 92),(R u92 Z1396 92)⟩,(R u113 Z2714 113),Z3882⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z6092,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,Z1835,(R Z2970 u42 42),Z4687⟩,⟨⟨Z920,Z6418,Z920,Z920⟩,(R u106 Z2185 106),(R (R Z3232 u47 47) u64 64),(R Z5190 u78 78)⟩,⟨⟨Z1114,Z6640,Z1114,Z1114⟩,(R u49 Z2490 49),Z3577,(R Z5516 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5855 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1473 29),(R Z7506 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2779,Z4254⟩,⟨⟨(R u12 Z471 12),Z6154,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u98 Z1858 98),Z3006,(R Z5087 u78 78)⟩,⟨⟨Z967,(R Z6458 u88 88),Z967,Z967⟩,Z2241,Z3337,(R Z5335 u112 112)⟩,⟨⟨Z1158,(R (R Z6686 u64 64) u128 128),Z1158,Z1158⟩,(R u49 Z2524 49),Z3682,Z5556⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6000,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1510 29),(R (R Z7629 u64 64) u128 128),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R (R Z2834 u103 103) u120 120),Z4334⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R (R Z6232 u64 64) u128 128),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R u98 Z1962 98),Z3050,(R Z5112 u78 78)⟩,⟨⟨Z999,Z6574,Z999,Z999⟩,(R u45 Z2299 45),Z3452,(R Z5410 u112 112)⟩,⟨⟨(R u56 Z1208 56),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u49 Z2578 49),Z3761,Z5615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1358 u94 94),Z7091,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u56 Z2645 56),Z3863⟩,⟨⟨(R u72 Z285 72),Z6066,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7848 u64 64) u128 128),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R (R u56 Z2866 56) u64 64),(R Z4495 u112 112)⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z6380,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,(R u72 Z2069 72),(R u109 (R u93 Z3141 93) 109),(R Z5159 u78 78)⟩,⟨⟨(R u93 Z1070 93),Z6616,(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u45 Z2337 45),Z3528,(R Z5476 u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5787,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u92 Z1443 92),(R Z7338 u88 88),(R u92 Z1443 92),(R u92 Z1443 92)⟩,(R u56 Z2737 56),(R Z4130 u78 78)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z6106,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,(R Z1839 u34 34),(R u106 Z2978 106),Z4723⟩,⟨⟨Z928,Z6426,Z928,Z928⟩,Z2203,(R (R Z3260 u95 95) u128 128),Z5314⟩,⟨⟨Z1121,(R (R Z6650 u64 64) u128 128),Z1121,Z1121⟩,(R u113 Z2506 113),Z3595,Z5522⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5868 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z7538 u64 64) u128 128),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R Z2783 u120 120),Z4266⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z6166 u64 64) u128 128),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,Z1864,Z3025,(R Z5092 u78 78)⟩,⟨⟨Z980,(R Z6468 u88 88),Z980,Z980⟩,(R u12 Z2249 12),Z3352,Z5350⟩,⟨⟨Z1170,Z6694,Z1170,Z1170⟩,(R u113 Z2549 113),Z3716,Z5574⟩⟩,⟨⟨⟨(R u72 Z186 72),Z6010,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R (R Z2838 u103 103) u120 120),(R Z4351 u112 112)⟩,⟨⟨(R u12 Z569 12),Z6258,(R u12 Z569 12),(R u12 Z569 12)⟩,Z1974,Z3060,(R Z5118 u78 78)⟩,⟨⟨Z1008,Z6582,Z1008,Z1008⟩,(R u109 Z2315 109),Z3458,Z5419⟩,⟨⟨(R u93 Z1281 93),Z6856,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u49 Z2589 49),Z3774,Z5622⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z5696,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1381 u28 28),(R (R Z7106 u64 64) u128 128),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R Z2675 u120 120),Z3874⟩,⟨⟨(R u15 Z314 15),Z6076,(R u15 Z314 15),(R u15 Z314 15)⟩,(R (R Z1817 u97 97) u103 103),Z2942,(R Z4571 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6390,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R Z2107 u42 42),Z3158,(R Z5164 u78 78)⟩,⟨⟨(R u93 Z1083 93),Z6624,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u109 (R u106 Z2361 106) 109),Z3543,(R Z5500 u112 112)⟩⟩,⟨⟨⟨Z88,Z5805,Z88,Z88⟩,⟨(R u96 (R u92 Z1450 92) 96),(R (R Z7382 u64 64) u128 128),(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,(R u56 Z2749 56),(R Z4155 u78 78)⟩,⟨⟨(R u1 Z408 1),(R Z6124 u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u98 Z1847 98),Z2985,(R Z5074 u78 78)⟩,⟨⟨Z933,Z6434,Z933,Z933⟩,Z2223,Z3319,(R Z5322 u112 112)⟩,⟨⟨(R (R Z1143 u88 88) u94 94),Z6656,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u113 Z2511 113),Z3647,Z5529⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5974,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1497 93),(R (R Z7556 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,Z2787,Z4302⟩,⟨⟨(R u12 Z522 12),(R Z6186 u88 88),(R u12 Z522 12),(R u12 Z522 12)⟩,(R u109 Z1905 109),Z3034,(R Z5099 u78 78)⟩,⟨⟨Z986,(R Z6476 u88 88),Z986,Z986⟩,(R u12 Z2260 12),Z3373,Z5362⟩,⟨⟨Z1187,(R (R Z6706 u64 64) u128 128),Z1187,Z1187⟩,(R u113 Z2553 113),Z3735,Z5585⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6018,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7770,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u56 Z2844 56),(R Z4403 u112 112)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z6278,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,(R u39 Z1996 39),(R (R Z3078 u28 28) u64 64),(R Z5125 u78 78)⟩,⟨⟨(R u92 Z1023 92),Z6592,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R u109 Z2320 109),Z3464,Z5437⟩,⟨⟨(R u93 Z1293 93),(R (R Z6868 u64 64) u128 128),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u113 Z2603 113),Z3806,Z5640⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5701 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1386,(R Z7229 u88 88),Z1386,Z1386⟩,(R Z2679 u120 120),Z3878⟩,⟨⟨(R u72 Z329 72),Z6084,(R u72 Z329 72),(R u72 Z329 72)⟩,Z1825,Z2953,Z4615⟩,⟨⟨Z894,(R Z6402 u88 88),Z894,Z894⟩,(R u109 Z2122 109),(R (R Z3206 u94 94) u128 128),(R Z5182 u78 78)⟩,⟨⟨Z1101,Z6632,Z1101,Z1101⟩,(R (R Z2457 u16 16) u47 47),Z3568,Z5507⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5810 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1468 29),(R Z7489 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,Z2769,(R Z4179 u78 78)⟩,⟨⟨Z459,Z6142,Z459,Z459⟩,Z1854,(R u106 Z2991 106),(R Z5082 u78 78)⟩,⟨⟨Z944,Z6442,Z944,Z944⟩,Z2236,Z3327,Z5328⟩,⟨⟨Z1149,Z6666,Z1149,Z1149⟩,(R u113 Z2517 113),Z3671,Z5548⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5984 u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1506 29),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u56 Z2796 56),Z4317⟩,⟨⟨(R u15 Z530 15),Z6202,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1940,Z3043,(R Z5103 u78 78)⟩,⟨⟨Z992,(R (R (R Z6490 u64 64) u88 88) u128 128),Z992,Z992⟩,(R u106 Z2271 106),Z3434,Z5380⟩,⟨⟨(R (R Z1198 u88 88) u95 95),(R (R Z6805 u64 64) u128 128),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,(R u113 Z2557 113),Z3756,Z5595⟩⟩,⟨⟨⟨Z256,Z6034,Z256,Z256⟩,⟨(R u106 (R u98 Z1753 98) 106),Z7797,(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,(R u56 Z2852 56),(R Z4449 u112 112)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6350,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2030,Z3092,(R (R Z5133 u78 78) u112 112)⟩,⟨⟨(R u92 Z1030 92),(R (R Z6600 u64 64) u128 128),(R u92 Z1030 92),(R u92 Z1030 92)⟩,(R u109 Z2324 109),Z3489,Z5442⟩,⟨⟨Z1327,(R (R Z7033 u64 64) u128 128),Z1327,Z1327⟩,(R u113 Z2613 113),Z3830,(R Z5645 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19209 ok19209)
