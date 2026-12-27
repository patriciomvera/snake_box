import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s27067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117660831105108) (lf 57349) (lf 57349)) (node (lf 101717107974297) (lf 900818886755680308) (lf 101717107974297) (lf 101717107974297)) (node (lf 106994141370981130044981282) (lf 882795691481792520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506491) (lf 127557845188688) (lf 3506491) (lf 3506491))) (node (node (lf 47832446984211) (lf 8855301930079440338968) (lf 47832446984211) (lf 47832446984211)) (node (lf 140750441922748) (lf 8855401031261475225664) (lf 140750441922748) (lf 140750441922748)) (node (lf 16175145189) (lf 7305793440084505690132) (lf 16175145189) (lf 16175145189)) (lf 3342703)) (node (node (lf 1297071879269629976) (lf 900806792127774750) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 59928551710789) (lf 140754333909014) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753663525096) (lf 101160438923296) (lf 140753663525096) (lf 140753663525096)) (lf 86866519416862)) (node (node (lf 167133284139054) (lf 123151745400876) (lf 167133284139054) (lf 167133284139054)) (node (lf 123709622509769) (lf 1130538759688732742) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248944320) (lf 1062940778772955174) (lf 17248944320) (lf 17248944320)) (lf 107214463926324))) (node (node (node (lf 1543577607) (lf 711652309645639704) (lf 1543577607) (lf 1543577607)) (node (lf 1564861) (lf 8855446060660679245876) (lf 1564861) (lf 1564861)) (node (lf 1876069) (lf 1044942872669356040) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 1099008065946943596) (lf 3227975) (lf 3227975))) (node (node (lf 100615985488019) (lf 963853888913047576) (lf 100615985488019) (lf 100615985488019)) (node (lf 97926681115943860034904130) (lf 1008923970718318668) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315742765) (lf 140747554947094) (lf 7315742765) (lf 7315742765)) (lf 3473789)) (node (node (lf 10846928735012479320070) (lf 1080950779504394270) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62128917192783) (lf 17181925408) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852433461) (lf 1062958370958917664) (lf 7852433461) (lf 7852433461)) (lf 100066497314860)) (node (node (lf 93091568025198314593337380) (lf 819750794793762862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 680011) (lf 1130537662458789992) (lf 680011) (lf 680011)) (node (lf 3211529) (lf 8781713129760258621496) (lf 3211529) (lf 3211529)) (lf 1008913531129298998))) (node (node (node (lf 1188989885655097350) (lf 6715398552731947221016) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 499765) (lf 963870381587398710) (lf 499765) (lf 499765)) (node (lf 15906676901) (lf 129749620490248) (lf 15906676901) (lf 15906676901)) (node (lf 3391829) (lf 1153055660864077932) (lf 3391829) (lf 3391829))) (node (node (lf 31338296188951) (lf 6641611579735509680158) (lf 31338296188951) (lf 31338296188951)) (node (lf 963880284776317062) (lf 138001997414408) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129856700463) (lf 8707745990788493377558) (lf 62129856700463) (lf 62129856700463)) (lf 107212584615960)) (node (node (lf 12349391012) (lf 98961281417260) (lf 12349391012) (lf 12349391012)) (node (lf 16309182611) (lf 138003206160422) (lf 16309182611) (lf 16309182611)) (node (lf 7986667575) (lf 1108013059601661984) (lf 7986667575) (lf 7986667575)) (lf 13086916652)) (node (node (lf 65424767508503) (lf 7896107279136445759534) (lf 65424767508503) (lf 65424767508503)) (node (lf 1843421) (lf 140754334695542) (lf 1843421) (lf 1843421)) (node (lf 3490073) (lf 118760409792580) (lf 3490073) (lf 3490073)) (lf 1008911880586788928))) (node (node (node (lf 46732801122323) (lf 8264952076524132401176) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953575607) (lf 7896107289032050409536) (lf 12953575607) (lf 12953575607)) (node (lf 16577798375) (lf 675621313334919188) (lf 16577798375) (lf 16577798375)) (lf 3408225)) (node (node (lf 118759605084308) (lf 8264952079822667284510) (lf 118759605084308) (lf 118759605084308)) (node (lf 119310502125765) (lf 1130531059751780372) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211053) (lf 1153055655092715542) (lf 7584211053) (lf 7584211053)) (lf 1008895936929988632)) (node (node (lf 3154468903) (lf 105558753935404) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856248672326) (lf 1130512371275055172) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716105719864) (lf 1044925280483409956) (lf 206716105719864) (lf 206716105719864)) (lf 95662612439086)) (node (node (lf 9076653869361651826838) (lf 8855446057362144362542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332689952801) (lf 1098960780235292680) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 1044943972181082182) (lf 3326247) (lf 3326247)) (lf 13086867532)))) (node (node (node (node (lf 1335431) (lf 1008923970718318659) (lf 1335431) (lf 1335431)) (node (lf 12953526453) (lf 8855337974269622157364) (lf 12953526453) (lf 12953526453)) (node (lf 1876163) (lf 891803990382395400) (lf 1876163) (lf 1876163)) (node (lf 3408193) (lf 135254426697808) (lf 3408193) (lf 3408193))) (node (node (lf 84023517546408279848181778) (lf 7896107267041817853976) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 581699) (lf 1008916274136842312) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 1071938082557263892) (lf 1925227) (lf 1925227)) (lf 3252619)) (node (node (lf 319523) (lf 8855337962174994251806) (lf 319523) (lf 319523)) (node (lf 12249124504285802504266) (lf 138001863180320) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16577896691) (lf 1098979471933243424) (lf 16577896691) (lf 16577896691)) (lf 86867056287774)) (node (node (lf 12282405043) (lf 131948912214060) (lf 12282405043) (lf 12282405043)) (node (lf 123159866687688) (lf 138004547862608) (lf 123159866687688) (lf 123159866687688)) (node (lf 3162371) (lf 1153051258119880742) (lf 3162371) (lf 3162371)) (lf 963877534721294388))) (node (node (node (lf 4764917767) (lf 783709901133545496) (lf 4764917767) (lf 4764917767)) (node (lf 1564851) (lf 864791189650931766) (lf 1564851) (lf 1564851)) (node (lf 7047258149) (lf 1107993268392067080) (lf 7047258149) (lf 7047258149)) (node (lf 3457353) (lf 1108016364713328750) (lf 3457353) (lf 3457353))) (node (node (lf 118209782210711) (lf 8855401009271242670104) (lf 118209782210711) (lf 118209782210711)) (node (lf 125357748953282) (lf 1080981565829988430) (lf 125357748953282) (lf 125357748953282)) (node (lf 7315497005) (lf 747680006884605974) (lf 7315497005) (lf 7315497005)) (lf 3383707)) (node (node (lf 12282355879) (lf 810743593928343596) (lf 12282355879) (lf 12282355879)) (node (lf 62128917192777) (lf 90165322481691) (lf 62128917192777) (lf 62128917192777)) (node (lf 134706416615604) (lf 14496170016) (lf 134706416615604) (lf 134706416615604)) (lf 107215269134380)) (node (node (lf 101716973740181) (lf 8264961095818015064110) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056413) (lf 1130534364192292972) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 1153052358839484472) (lf 3326217) (lf 3326217)) (lf 900827140743299136))) (node (node (node (lf 1433735) (lf 783709903281045528) (lf 1433735) (lf 1433735)) (node (lf 1548469) (lf 963870381587415094) (lf 1548469) (lf 1548469)) (node (lf 9003074085041038983332) (lf 17180524552) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359063) (lf 1153056760509939822) (lf 3359063) (lf 3359063))) (node (node (lf 31337759285257) (lf 783713201681711134) (lf 31337759285257) (lf 31337759285257)) (node (lf 1646665) (lf 16846094344) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 1044917583902015510) (lf 7449731119) (lf 7449731119)) (lf 864780748853870616)) (node (node (lf 15570763940) (lf 1080962874132037676) (lf 15570763940) (lf 15570763940)) (node (lf 51132995510293) (lf 1130537658029604902) (lf 51132995510293) (lf 51132995510293)) (node (lf 135805928128694) (lf 140753326932000) (lf 135805928128694) (lf 135805928128694)) (lf 123151745310764)) (node (node (lf 93696104730989123407855654) (lf 95663149383726) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794719) (lf 81369229328392) (lf 794719) (lf 794719)) (node (lf 3473695) (lf 1098986069003206724) (lf 3473695) (lf 3473695)) (lf 109962102145096))) (node (node (node (lf 10182836929063844724740) (lf 819738700165857304) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819292319) (lf 105558754033728) (lf 12819292319) (lf 12819292319)) (node (lf 16040911047) (lf 882786895388737556) (lf 16040911047) (lf 16040911047)) (lf 3162467)) (node (node (lf 1810581) (lf 819741998834958366) (lf 1810581) (lf 1810581)) (node (lf 1044953874296258756) (lf 137998775877654) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722695761) (lf 118758261948448) (lf 62129722695761) (lf 62129722695761)) (lf 89620801224734)) (node (node (lf 11745452199) (lf 109956263641132) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415315) (lf 1130531062973005892) (lf 135804250415315) (lf 135804250415315)) (node (lf 208914994790492) (lf 1107975676206120996) (lf 208914994790492) (lf 208914994790492)) (lf 963865988708352046)) (node (node (lf 31339772813337) (lf 819754093462863924) (lf 31339772813337) (lf 31339772813337)) (node (lf 12986944728738600452128) (lf 91262015504392) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211569) (lf 1107994367903793222) (lf 3211569) (lf 3211569)) (lf 117660831105100)))) (node (node (node (node (lf 106663500726406) (lf 711652306961285144) (lf 106663500726406) (lf 106663500726406)) (node (lf 864792845495992472) (lf 1080962874132234292) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1892547) (lf 891813885987192840) (lf 1892547) (lf 1892547)) (node (lf 3547567) (lf 140753058463824) (lf 3547567) (lf 3547567))) (node (node (lf 100615582834835) (lf 83568521478168) (lf 100615582834835) (lf 100615582834835)) (node (lf 1630403) (lf 963880277192114248) (lf 1630403) (lf 1630403)) (node (lf 13355938164705535279146) (lf 882787994900365334) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3449251)) (node (node (lf 1466531) (lf 1008893184392658974) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 16844980256) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 107757508788256) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008895937332641822)) (node (node (lf 16308920467) (lf 7379508373079091216430) (lf 16308920467) (lf 16308920467)) (node (lf 1008925627905540248) (lf 17181925456) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293443) (lf 7305793459875714990136) (lf 3293443) (lf 3293443)) (lf 900827140072210486))) (node (node (node (lf 1630343) (lf 900803493190008856) (lf 1630343) (lf 1630343)) (node (lf 2056371) (lf 900819986133090358) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 1044943972181000200) (lf 7852564517) (lf 7852564517)) (node (lf 3490125) (lf 9003074085033454960744) (lf 3490125) (lf 3490125))) (node (node (lf 7896026205551489900690) (lf 864777994169057310) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 15302435010) (lf 8855446079352376918102) (lf 15302435010) (lf 15302435010)) (node (lf 131957302051044) (lf 828744800177422358) (lf 131957302051044) (lf 131957302051044)) (lf 3506559)) (node (node (lf 15503515783) (lf 95662612267052) (lf 15503515783) (lf 15503515783)) (node (lf 12396716473473078771784) (lf 1130534359360454692) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986896983) (lf 134148203872288) (lf 7986896983) (lf 7986896983)) (lf 10939367468)) (node (node (lf 134702322458773) (lf 864786791201767470) (lf 134702322458773) (lf 134702322458773)) (node (lf 1126021967398977738) (lf 140754334613612) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3457291) (lf 891820483728162884) (lf 3457291) (lf 3457291)) (lf 107215269232704))) (node (node (node (lf 1543675923) (lf 8855220865286147522584) (lf 1543675923) (lf 1543675923)) (node (lf 4362592287) (lf 1008906378532257846) (lf 4362592287) (lf 4362592287)) (node (lf 7047274567) (lf 1062977062656868360) (lf 7047274567) (lf 7047274567)) (lf 3359067)) (node (node (lf 10330428900450345582600) (lf 8264925058224903012382) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 57729796874311) (lf 134148203438088) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080995317913796782) (lf 1108004265656238102) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 900827138058944536)) (node (node (lf 3154468875) (lf 100060793061420) (lf 3154468875) (lf 3154468875)) (node (lf 12544308438262509879316) (lf 1130512370469748792) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913385) (lf 140753863868448) (lf 7986913385) (lf 7986913385)) (lf 131954482479148)) (node (node (lf 101717107859607) (lf 95663149400110) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054815) (lf 82465519747080) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 1062968272469459012) (lf 3195173) (lf 3195173)) (lf 109964249645128))) (node (node (node (lf 12147925139) (lf 8264961083723387158552) (lf 12147925139) (lf 12147925139)) (node (lf 4362575905) (lf 105558754050112) (lf 4362575905) (lf 4362575905)) (node (lf 15503777959) (lf 1107966880112705556) (lf 15503777959) (lf 15503777959)) (lf 3178857)) (node (node (lf 10551960982613844549658) (lf 8855256897381701435422) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 127557845983428) (lf 1130511268676403222) (lf 127557845983428) (lf 127557845983428)) (node (lf 13577312605488510992464) (lf 891803990382395424) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 810737553727979550)) (node (node (lf 16040583343) (lf 1080973869248479276) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415303) (lf 1130538759554515012) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711431637323710524) (lf 9076861023945032040484) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 1008901980485607470)) (node (node (lf 3825655833) (lf 8855256909476329340980) (lf 3825655833) (lf 3825655833)) (node (lf 141302345474265) (lf 5368971272) (lf 141302345474265) (lf 141302345474265)) (node (lf 3424565) (lf 1108004268877463622) (lf 3424565) (lf 3424565)) (lf 131952334995532)))) (node (node (node (node (lf 2483200005) (lf 7084261376612771282968) (lf 2483200005) (lf 2483200005)) (node (lf 516147) (lf 963869282075836468) (lf 516147) (lf 516147)) (node (lf 1925283) (lf 1071957873766367240) (lf 1925283) (lf 1925283)) (node (lf 3293509) (lf 140753326932048) (lf 3293509) (lf 3293509))) (node (node (lf 118208171548823) (lf 83568521494552) (lf 118208171548823) (lf 118208171548823)) (node (lf 46734412161093) (lf 117653516173388) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943819) (lf 1062931982679539734) (lf 16040943819) (lf 16040943819)) (lf 3375485)) (node (node (lf 88255274414894044026257412) (lf 1008893184392675358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 53331750412365) (lf 138004682096672) (lf 53331750412365) (lf 53331750412365)) (node (lf 64329148440629) (lf 1107993268392067104) (lf 64329148440629) (lf 64329148440629)) (lf 95668450738220)) (node (node (lf 64324987412517) (lf 8264952088618760306734) (lf 64324987412517) (lf 64324987412517)) (node (lf 761883) (lf 138005085618292) (lf 761883) (lf 761883)) (node (lf 3482023) (lf 9002902921859335503928) (lf 3482023) (lf 3482023)) (lf 100061195821110))) (node (node (node (lf 40133852209159) (lf 963853888912719896) (lf 40133852209159) (lf 40133852209159)) (node (lf 4362575925) (lf 8265042165009354391606) (lf 4362575925) (lf 4362575925)) (node (lf 15638241477) (lf 1107994367903711240) (lf 15638241477) (lf 15638241477)) (node (lf 3178833) (lf 1153055660595642472) (lf 3178833) (lf 3178833))) (node (node (lf 18143619768341) (lf 86867056099358) (lf 18143619768341) (lf 18143619768341)) (node (lf 98531217821732469624815622) (lf 138001057775624) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 9002839852772854530070) (lf 1957999) (lf 1957999)) (lf 711652308504789016)) (node (node (lf 12416508069) (lf 819754091852234796) (lf 12416508069) (lf 12416508069)) (node (lf 7718215763) (lf 1130504672680280102) (lf 7718215763) (lf 7718215763)) (node (lf 974903) (lf 134154915053600) (lf 974903) (lf 974903)) (lf 5235040300)) (node (node (lf 9002857884217955877012) (lf 8855301942174068244526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794717) (lf 140754334629998) (lf 794717) (lf 794717)) (node (lf 3162391) (lf 8781541999571487998020) (lf 3162391) (lf 3162391)) (lf 105558753960000))) (node (node (node (lf 12013723795) (lf 810731500911099928) (lf 12013723795) (lf 12013723795)) (node (lf 516151) (lf 8855446061760190873654) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 1108015258624950280) (lf 7986798663) (lf 7986798663)) (lf 3490139)) (node (node (lf 119309428007061) (lf 810734799445983262) (lf 119309428007061) (lf 119309428007061)) (node (lf 44535120437257) (lf 1130493676355878932) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407344877742) (lf 9076861016248450646038) (lf 131407344877742) (lf 131407344877742)) (lf 83568118751256)) (node (node (lf 4094009381) (lf 1080963973643681836) (lf 4094009381) (lf 4094009381)) (node (lf 1761367) (lf 1130534360702631992) (lf 1761367) (lf 1761367)) (node (lf 206716105818216) (lf 7305793448880598712356) (lf 206716105818216) (lf 206716105818216)) (lf 878301994572759086)) (node (node (lf 7010591510958326464662) (lf 1008901980485746734) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321431) (lf 891795194289242120) (lf 15101321431) (lf 15101321431)) (node (lf 3162407) (lf 9076861041537218084932) (lf 3162407) (lf 3162407)) (lf 1008916278633300040))) (node (node (node (lf 17044108140551) (lf 864774696573861912) (lf 17044108140551) (lf 17044108140551)) (node (lf 141300197728441) (lf 963875879145603136) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789404873) (lf 828743700665794580) (lf 132506789404873) (lf 132506789404873)) (lf 3391851)) (node (node (lf 35736342749209) (lf 864777995511398430) (lf 35736342749209) (lf 35736342749209)) (node (lf 5302214667) (lf 1130533258909286422) (lf 5302214667) (lf 5302214667)) (node (lf 141303419347177) (lf 1071947978161569824) (lf 141303419347177) (lf 141303419347177)) (lf 864780749256523806)) (node (node (lf 7583834159) (lf 123151745384492) (lf 7583834159) (lf 7583834159)) (node (lf 9076798002144061571270) (lf 1130531063107223622) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014103650366) (lf 7305793449980110340134) (lf 210014103650366) (lf 210014103650366)) (lf 864790095440904244)) (node (node (lf 4362543129) (lf 864790090139303988) (lf 4362543129) (lf 4362543129)) (node (lf 140752589668568) (lf 130849265942536) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506487) (lf 1153051260267364422) (lf 3506487) (lf 3506487)) (lf 13086916686))))) (node (node (node (node (node (lf 155655) (lf 123151745450051) (lf 155655) (lf 155655)) (node (lf 12953526455) (lf 900818887158333492) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 891802890870751240) (lf 1892581) (lf 1892581)) (node (lf 3522875) (lf 129756868477008) (lf 3522875) (lf 3522875))) (node (node (lf 47830836371463) (lf 900803493458673688) (lf 47830836371463) (lf 47830836371463)) (node (lf 140750441922744) (lf 8855446067257749012544) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241481) (lf 882786896194338836) (lf 15638241481) (lf 15638241481)) (lf 3457393)) (node (node (lf 1297089471455674392) (lf 900806792530427934) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 59928820162629) (lf 137999715434528) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990771) (lf 118759604289568) (lf 1990771) (lf 1990771)) (lf 107212987531294)) (node (node (lf 167133284139052) (lf 131948912164908) (lf 167133284139052) (lf 167133284139052)) (node (lf 123709622509721) (lf 140754334302278) (lf 123709622509721) (lf 123709622509721)) (node (lf 17248813248) (lf 140748629082150) (lf 17248813248) (lf 17248813248)) (lf 107214463942708))) (node (node (node (lf 2617319431) (lf 7895918115857467949080) (lf 2617319431) (lf 2617319431)) (node (lf 1548467) (lf 7379562420672666271798) (lf 1548467) (lf 1548467)) (node (lf 7315726437) (lf 1062957271447273480) (lf 7315726437) (lf 7315726437)) (node (lf 3293511) (lf 1108015265201700972) (lf 3293511) (lf 3293511))) (node (node (lf 118208171532435) (lf 1008889885857841176) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926681079912863791333380) (lf 1080981565829988428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584194637) (lf 738672807629848598) (lf 7584194637) (lf 7584194637)) (lf 3506557)) (node (node (lf 10847144912193109418018) (lf 8265105202209998159902) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 53331750395977) (lf 1130494776941264932) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443654372) (lf 1071965570347876384) (lf 16443654372) (lf 16443654372)) (lf 107214597963820)) (node (node (lf 93091568025198314593337364) (lf 819750794927980590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765570287955020955674) (lf 1130538761970434152) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3227913) (lf 9003074058645175894072) (lf 3227913) (lf 3227913)) (lf 1080963977066709046))) (node (node (node (lf 1188989885655097348) (lf 7084333434206809341976) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 499757) (lf 1008906378532192310) (lf 499757) (lf 499757)) (node (lf 16443547845) (lf 130849266335752) (lf 16443547845) (lf 16443547845)) (node (lf 3424597) (lf 1153056760375722092) (lf 3424597) (lf 3424597))) (node (node (lf 31337759301641) (lf 6715398556030482104350) (lf 31337759301641) (lf 31337759301641)) (node (lf 1035937878814244998) (lf 5368930312) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449960527) (lf 1153029266813255702) (lf 7449960527) (lf 7449960527)) (lf 783715955561054232)) (node (node (lf 127555698213028) (lf 98961684070444) (lf 127555698213028) (lf 127555698213028)) (node (lf 1089988771729391762) (lf 1130531060959739942) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 135805189939383) (lf 1071986461069115424) (lf 135805189939383) (lf 135805189939383)) (lf 117658683621420)) (node (node (lf 30239992635415) (lf 8265042160611307880494) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 81366008102920) (lf 1826911) (lf 1826911)) (node (lf 3359007) (lf 1044942872669454404) (lf 3359007) (lf 3359007)) (lf 1008911876090257472))) (node (node (node (lf 46730922074117) (lf 8855247886883911794712) (lf 46730922074117) (lf 46730922074117)) (node (lf 12953575599) (lf 8265042170506912530496) (lf 12953575599) (lf 12953575599)) (node (lf 15638257863) (lf 8707538824106122330132) (lf 15638257863) (lf 15638257863)) (lf 3490145)) (node (node (lf 253979) (lf 8855247890182446678046) (lf 253979) (lf 253979)) (node (lf 128106595147973) (lf 1130533258775068692) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856913489) (lf 1153056754604359702) (lf 62129856913489) (lf 62129856913489)) (lf 1008889885857701912)) (node (node (lf 7449468967) (lf 963875879145439276) (lf 7449468967) (lf 7449468967)) (node (lf 12617996332616565440534) (lf 107757508788251) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 206715971502136) (lf 1062939679261327396) (lf 206715971502136) (lf 206715971502136)) (lf 95668451000366)) (node (node (lf 9076653868811560468630) (lf 7084369478396991160372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555735073) (lf 1107967979624251400) (lf 53332555735073) (lf 53332555735073)) (node (lf 3457325) (lf 1062958370958999622) (lf 3457325) (lf 3457325)) (lf 5637767235)))) (node (node (node (node (lf 1597575) (lf 1008923977362178134) (lf 1597575) (lf 1597575)) (node (lf 106115288703129) (lf 98961281613876) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876131) (lf 91264834125832) (lf 1876131) (lf 1876131)) (node (lf 3440961) (lf 1062977062656868432) (lf 3440961) (lf 3440961))) (node (node (lf 84023517546404981246148614) (lf 8265042148516679974936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 614467) (lf 1080973869248512072) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 9003074038853966594068) (lf 7449976939) (lf 7449976939)) (lf 3375481)) (node (node (lf 1351843) (lf 86866653708318) (lf 1351843) (lf 1351843)) (node (lf 12249124504285601153092) (lf 108856349032475) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443662547) (lf 1107986671322202144) (lf 16443662547) (lf 16443662547)) (lf 107212987596830)) (node (node (lf 12148170899) (lf 1008923970718318636) (lf 12148170899) (lf 12148170899)) (node (lf 1008925627905540248) (lf 138004682096720) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3187075) (lf 9076870032243798425638) (lf 3187075) (lf 3187075)) (lf 1008905279020490804))) (node (node (node (lf 4765048839) (lf 810731499300421656) (lf 4765048839) (lf 4765048839)) (node (lf 1564843) (lf 7896071254737473241142) (lf 1564843) (lf 1564843)) (node (lf 7315693637) (lf 140750642249736) (lf 7315693637) (lf 7315693637)) (node (lf 3375437) (lf 140753864687732) (lf 3375437) (lf 3375437))) (node (node (lf 118209782145159) (lf 8855446045267516456984) (lf 118209782145159) (lf 118209782145159)) (node (lf 13423386818) (lf 1080987063388209230) (lf 13423386818) (lf 13423386818)) (node (lf 110016382146554406048989228) (lf 1153012774138593302) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408255)) (node (node (lf 15503581351) (lf 819750793317302316) (lf 15503581351) (lf 15503581351)) (node (lf 101553901350691461298487368) (lf 138003206144036) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16443539636) (lf 127550328799264) (lf 16443539636) (lf 16443539636)) (lf 109962102112300)) (node (node (lf 101716973625493) (lf 8855256906177794457646) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056415) (lf 1130537662727225452) (lf 2056415) (lf 2056415)) (node (lf 3358987) (lf 9076897063737167347768) (lf 3358987) (lf 3358987)) (lf 105558217064483))) (node (node (node (lf 1433759) (lf 783709903683698712) (lf 1433759) (lf 1433759)) (node (lf 1564735) (lf 1008906378532208694) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 127557845188616) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 1153056760912593012) (lf 3408215) (lf 3408215))) (node (node (lf 31338296188937) (lf 783713201815928862) (lf 31338296188937) (lf 31338296188937)) (node (lf 44535120453701) (lf 138004279394312) (lf 44535120453701) (lf 44535120453701)) (node (lf 110620845065368920025317422) (lf 1062931982679932950) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 878307490654584856)) (node (node (lf 1400875) (lf 864791188308672556) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 1130538757541249062) (lf 64327135043605) (lf 64327135043605)) (node (lf 1112522164304265398) (lf 1108016358136594464) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 123158389325868)) (node (node (lf 93696104730989123407855638) (lf 963865983540887598) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338079) (lf 118757188075528) (lf 6510338079) (lf 6510338079)) (node (lf 3490079) (lf 1107993268392165444) (lf 3490079) (lf 3490079)) (lf 109956263641155))) (node (node (node (lf 10182981044251920580612) (lf 819738700300075032) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819226783) (lf 963875879145537600) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 81369229426708) (lf 16040911015) (lf 16040911015)) (lf 3195235)) (node (node (lf 14765490324) (lf 819741999237611550) (lf 14765490324) (lf 14765490324)) (node (lf 118760746303684) (lf 1130493676490096662) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584194665) (lf 1098968476816801824) (lf 7584194665) (lf 7584194665)) (lf 86865915248670)) (node (node (lf 16040452267) (lf 109956800512044) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 1130533261996294212) (lf 119311441748119) (lf 119311441748119)) (node (lf 208914994790460) (lf 140748494864420) (lf 208914994790460) (lf 208914994790460)) (lf 963865983540813870)) (node (node (lf 3825655861) (lf 819754093865517108) (lf 3825655861) (lf 3825655861)) (node (lf 1585320401457250336) (lf 101158828113928) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244337) (lf 140750776565830) (lf 3244337) (lf 3244337)) (lf 123156241842252)))) (node (node (node (node (lf 1409359877) (lf 6420178589958019465240) (lf 1409359877) (lf 1409359877)) (node (lf 516157) (lf 98961684283444) (lf 516157) (lf 516157)) (node (lf 1892515) (lf 101160438923272) (lf 1892515) (lf 1892515)) (node (lf 3178821) (lf 1071986461069115472) (lf 3178821) (lf 3178821))) (node (node (lf 118207768879251) (lf 963853888912982040) (lf 118207768879251) (lf 118207768879251)) (node (lf 1663171) (lf 1008916274136907848) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 891795194289324054) (lf 16040960235) (lf 16040960235)) (lf 3539321)) (node (node (lf 1351717) (lf 1080950779504328734) (lf 1351717) (lf 1351717)) (node (lf 12322848423588720623686) (lf 14495776795) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 2007157) (lf 118760409694240) (lf 2007157) (lf 2007157)) (lf 1008893184392585246)) (node (node (lf 8929043885775664726162) (lf 810743595539005486) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123159866572952) (lf 138004280311912) (lf 123159866572952) (lf 123159866572952)) (node (lf 3350935) (lf 882806687403638840) (lf 3350935) (lf 3350935)) (lf 107214598144054))) (node (node (node (lf 11208417415) (lf 83567984345112) (lf 11208417415) (lf 11208417415)) (node (lf 2056363) (lf 900819986267308086) (lf 2056363) (lf 2056363)) (node (lf 6778560549) (lf 1062958370958917640) (lf 6778560549) (lf 6778560549)) (node (lf 3408207) (lf 9076861061328427384936) (lf 3408207) (lf 3408207))) (node (node (lf 7896026202252887867526) (lf 900806791724892190) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1630279) (lf 137998775795720) (lf 1630279) (lf 1630279)) (node (lf 16108069098) (lf 972878684648570902) (lf 16108069098) (lf 16108069098)) (lf 3539327)) (node (node (lf 100617059360903) (lf 95663149137964) (lf 100617059360903) (lf 100617059360903)) (node (lf 12396716473473078755400) (lf 1130537657895387172) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986896951) (lf 135247849717792) (lf 7986896951) (lf 7986896951)) (lf 5100822572)) (node (node (lf 6936804533563976614036) (lf 864786791604420654) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810525) (lf 1130537662861443182) (lf 1810525) (lf 1810525)) (node (lf 3490059) (lf 972886384317087812) (lf 3490059) (lf 3490059)) (lf 105564055650368))) (node (node (node (lf 10134659219) (lf 6715425574329711493144) (lf 10134659219) (lf 10134659219)) (node (lf 532543) (lf 1080963973643927606) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 140753058463752) (lf 7047274535) (lf 7047274535)) (lf 3391835)) (node (node (lf 101715094462613) (lf 8855220868584682405918) (lf 101715094462613) (lf 101715094462613)) (node (lf 44535120453641) (lf 138005084798984) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317913796782) (lf 1153049058022850582) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 89620398833688)) (node (node (lf 15772016811) (lf 100061195714604) (lf 15772016811) (lf 15772016811)) (node (lf 12544308434414017740820) (lf 138001057972280) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986913337) (lf 140753998102560) (lf 7986913337) (lf 7986913337)) (lf 810743601377476654)) (node (node (lf 135802102669479) (lf 963865983540903982) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 747680004065902600) (lf 778319) (lf 778319)) (node (lf 3227941) (lf 1098997069488488516) (lf 3227941) (lf 3227941)) (lf 109956800512067))) (node (node (node (lf 12147957909) (lf 8855256894083166552088) (lf 12147957909) (lf 12147957909)) (node (lf 4362543137) (lf 963875879145553984) (lf 4362543137) (lf 4362543137)) (node (lf 1908841) (lf 738671708118220820) (lf 1908841) (lf 1908841)) (lf 3211625)) (node (node (lf 10551960982613777399830) (lf 7379562407478526738462) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302231115) (lf 1130512368188047382) (lf 5302231115) (lf 5302231115)) (node (lf 132507192107241) (lf 91264834125856) (lf 132507192107241) (lf 132507192107241)) (lf 810734798842003486)) (node (node (lf 1071961176664260774) (lf 5235114028) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441649815) (lf 140754334285892) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652382) (lf 1153051257985663012) (lf 210014640652382) (lf 210014640652382)) (lf 1080959579020197934)) (node (node (lf 35737953542169) (lf 7379562419573154644020) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709958095064) (lf 14495776776) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522869) (lf 8707908146763358076998) (lf 3522869) (lf 3522869)) (lf 131948912148547)))) (node (node (node (node (lf 4630683653) (lf 7379409281792660979736) (lf 4630683653) (lf 4630683653)) (node (lf 516123) (lf 1008905279020630068) (lf 516123) (lf 516123)) (node (lf 1990851) (lf 891820483057057800) (lf 1990851) (lf 1990851)) (node (lf 3342661) (lf 140753461166160) (lf 3342661) (lf 3342661))) (node (node (lf 100615582834823) (lf 963853888912998424) (lf 100615582834823) (lf 100615582834823)) (node (lf 46734143692805) (lf 117653516222540) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040943787) (lf 1071939182068498454) (lf 16040943787) (lf 16040943787)) (lf 3391869)) (node (node (lf 15369412773) (lf 1080950779504345118) (lf 15369412773) (lf 15369412773)) (node (lf 62127843434573) (lf 138005084799008) (lf 62127843434573) (lf 62127843434573)) (node (lf 958549) (lf 140750642249760) (lf 958549) (lf 958549)) (lf 95662008287276)) (node (node (lf 31339638464533) (lf 8855247898978539700270) (lf 31339638464533) (lf 31339638464533)) (node (lf 778323) (lf 17181925592) (lf 778323) (lf 778323)) (node (lf 3547567) (lf 1062950674377605176) (lf 3547567) (lf 3547567)) (lf 963877534855512118))) (node (node (node (lf 1188963496369373188) (lf 1008889885857513496) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 4362575917) (lf 8855337975369133785142) (lf 4362575917) (lf 4362575917)) (node (lf 15638241445) (lf 140750776483848) (lf 15638241445) (lf 15638241445)) (node (lf 3211601) (lf 9076870070726705397868) (lf 3211601) (lf 3211601))) (node (node (lf 13745439023113) (lf 963857187447603230) (lf 13745439023113) (lf 13745439023113)) (node (lf 98531217821735768159698950) (lf 107756703145992) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211051) (lf 9076626829067826954262) (lf 7584211051) (lf 7584211051)) (lf 878288798956634136)) (node (node (lf 15637733541) (lf 864790088797028396) (lf 15637733541) (lf 15637733541)) (node (lf 5704933395) (lf 1130511269750145062) (lf 5704933395) (lf 5704933395)) (node (lf 7986798679) (lf 135254426697760) (lf 7986798679) (lf 7986798679)) (lf 13086867500)) (node (node (lf 1499191) (lf 900815588086579246) (lf 1499191) (lf 1499191)) (node (lf 6241820749) (lf 1130538762775740532) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 9002902928456405270596) (lf 3277079) (lf 3277079)) (lf 107215269298240))) (node (node (node (lf 14161207443) (lf 810731501045317656) (lf 14161207443) (lf 14161207443)) (node (lf 4228243487) (lf 900825483691229248) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 140753326931976) (lf 7986798631) (lf 7986798631)) (lf 3539291)) (node (node (lf 101165338640532) (lf 810734799580200990) (lf 101165338640532) (lf 101165338640532)) (node (lf 57729259970569) (lf 1130494775867523092) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 1153051257046138902) (lf 1974385) (lf 1974385)) (lf 107212584894488)) (node (node (lf 7315234853) (lf 900825483422728236) (lf 7315234853) (lf 7315234853)) (node (lf 47834326425623) (lf 1130537659237564472) (lf 47834326425623) (lf 47834326425623)) (node (lf 1693418338862825528) (lf 882795692287361060) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 864786796906020910)) (node (node (lf 9076653869361651925158) (lf 1080959575597416494) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321375) (lf 82468740972552) (lf 15101321375) (lf 15101321375)) (node (lf 3211559) (lf 1153055658179723332) (lf 3211559) (lf 3211559)) (lf 1008916280780783688))) (node (node (node (lf 30238650343447) (lf 864774696976515096) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115624304824) (lf 1008911876090396736) (lf 106115624304824) (lf 106115624304824)) (node (lf 16175145191) (lf 972878684514353172) (lf 16175145191) (lf 16175145191)) (lf 3309933)) (node (node (lf 53328528793625) (lf 7896071241543333707806) (lf 53328528793625) (lf 53328528793625)) (node (lf 15705137346) (lf 1130534358420930582) (lf 15705137346) (lf 15705137346)) (node (lf 132507124990184) (lf 1107976775717404704) (lf 132507124990184) (lf 132507124990184)) (lf 878307491057238046)) (node (node (lf 7583834157) (lf 131948912148524) (lf 7583834157) (lf 7583834157)) (node (lf 8191327264458147414166) (lf 1130533262130511942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1720439936224313406) (lf 882796791798988838) (lf 1720439936224313406) (lf 1720439936224313406)) (lf 878307492533633076)) (node (node (lf 11511056563710617616408) (lf 7896071253637961613364) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 140752589652184) (lf 134148203479048) (lf 140752589652184) (lf 140752589652184)) (node (lf 3309881) (lf 9076897071433748742214) (lf 3309881) (lf 3309881)) (lf 117660831105102))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123158389325908) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106115288719513) (lf 7896107282434980642868) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925349) (lf 90165322481672) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 130856380121168) (lf 3350935) (lf 3350935))) (node (node (lf 47832447049751) (lf 900803493592891416) (lf 47832447049751) (lf 47832447049751)) (node (lf 140750441906360) (lf 109956800544840) (lf 140750441906360) (lf 140750441906360)) (node (lf 16175145161) (lf 891794095449096212) (lf 16175145161) (lf 16175145161)) (lf 3482023)) (node (node (lf 10625756967207516225560) (lf 7896107270340352737310) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 100344827939109294114947140) (lf 137999849668640) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986913395) (lf 1062950674377408544) (lf 7986913395) (lf 7986913395)) (lf 107212987547678)) (node (node (lf 1466419) (lf 117653516222508) (lf 1466419) (lf 1466419)) (node (lf 119311441666201) (lf 16846094416) (lf 119311441666201) (lf 119311441666201)) (node (lf 141303352131776) (lf 1108004266729979942) (lf 141303352131776) (lf 141303352131776)) (lf 98966985932852))) (node (node (node (lf 4764803079) (lf 8264852997332330070040) (lf 4764803079) (lf 4764803079)) (node (lf 1548459) (lf 864791189114060854) (lf 1548459) (lf 1548459)) (node (lf 7852597349) (lf 1071964470836232200) (lf 7852597349) (lf 7852597349)) (node (lf 3342663) (lf 140753327816812) (lf 3342663) (lf 3342663))) (node (node (lf 100615985488007) (lf 1080947480969510936) (lf 100615985488007) (lf 100615985488007)) (node (lf 97926681115941660810297348) (lf 1080987063388209228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194605) (lf 1153011674626949142) (lf 7584194605) (lf 7584194605)) (lf 3539325)) (node (node (lf 10847144907794593103878) (lf 8855401012569777553438) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843418185) (lf 1130511269615927332) (lf 62127843418185) (lf 62127843418185)) (node (lf 134706416615604) (lf 1107994367903711264) (lf 134706416615604) (lf 134706416615604)) (lf 105564055535660)) (node (node (lf 93091568025196665124454420) (lf 819750795330633774) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1827037) (lf 140754334580840) (lf 1827037) (lf 1827037)) (node (lf 3260681) (lf 9076861034940148318264) (lf 3260681) (lf 3260681)) (lf 900825483422728227))) (node (node (node (lf 1197998185629564939) (lf 7379481339386699038744) (lf 1197998185629564939) (lf 1197998185629564939)) (node (lf 12953559221) (lf 1080963973643862070) (lf 12953559221) (lf 12953559221)) (node (lf 16443547813) (lf 134148203872264) (lf 16443547813) (lf 16443547813)) (node (lf 3473749) (lf 9076897093423981297774) (lf 3473749) (lf 3473749))) (node (node (lf 18143619751945) (lf 7084333437505344225310) (lf 18143619751945) (lf 18143619751945)) (node (lf 8486466154191170060422) (lf 16844980232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61030076637231) (lf 891795194960723990) (lf 61030076637231) (lf 61030076637231)) (lf 783709902542848024)) (node (node (lf 15570616484) (lf 963869282075574316) (lf 15570616484) (lf 15570616484)) (node (lf 64327135158341) (lf 1130533259983028262) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805928259798) (lf 1099008059235991584) (lf 135805928259798) (lf 135805928259798)) (lf 117653516083244)) (node (node (lf 34638307581975) (lf 8855337970971087274030) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510338135) (lf 882786895388639240) (lf 6510338135) (lf 6510338135)) (node (lf 3408159) (lf 1062957271447371844) (lf 3408159) (lf 3408159)) (lf 1008913531800387648))) (node (node (node (lf 46732801155093) (lf 7084369463003828371480) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953575583) (lf 8855337980866691924032) (lf 12953575583) (lf 12953575583)) (node (lf 15638257831) (lf 8781325800401094754324) (lf 15638257831) (lf 15638257831)) (lf 3514795)) (node (node (lf 221195) (lf 7379517371482252951582) (lf 221195) (lf 221195)) (node (lf 128107668906183) (lf 1130534358286712852) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584211049) (lf 882795691481792544) (lf 7584211049) (lf 7584211049)) (lf 1008913529116033048)) (node (node (lf 61026049810471) (lf 1008911876090232876) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672278) (lf 138001863278660) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056435) (lf 1071946878650286116) (lf 2056435) (lf 2056435)) (lf 95668451049518)) (node (node (lf 1515577) (lf 7379517383576880857140) (lf 1515577) (lf 1515577)) (node (lf 1585320401457348688) (lf 140747554865160) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457327) (lf 1071965570347958342) (lf 3457327) (lf 3457327)) (lf 13086916684)))) (node (node (node (node (lf 1335443) (lf 1080987063388209187) (lf 1335443) (lf 1335443)) (node (lf 12416622745) (lf 98961684267060) (lf 12416622745) (lf 12416622745)) (node (lf 1925351) (lf 1062940778772611080) (lf 1925351) (lf 1925351)) (node (lf 3506497) (lf 1071984262045827152) (lf 3506497) (lf 3506497))) (node (node (lf 84023517546408279848181766) (lf 8855337958876459368472) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 680003) (lf 1008916274136858696) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 9076861015148939018260) (lf 7315742795) (lf 7315742795)) (lf 3408249)) (node (node (lf 1368227) (lf 86867056361502) (lf 1368227) (lf 1368227)) (node (lf 44535523139655) (lf 138001997414432) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880275) (lf 140749836845088) (lf 16577880275) (lf 16577880275)) (lf 963857187447791646)) (node (node (lf 12282388627) (lf 1080981565829988396) (lf 12282388627) (lf 12282388627)) (node (lf 123159866687640) (lf 138005084799056) (lf 123159866687640) (lf 123159866687640)) (node (lf 3195139) (lf 9076897053841562697766) (lf 3195139) (lf 3195139)) (lf 1008913530995081268))) (node (node (node (lf 1237127) (lf 819738698689380376) (lf 1237127) (lf 1237127)) (node (lf 2056383) (lf 8265006136212335362102) (lf 2056383) (lf 2056383)) (node (lf 7315693605) (lf 108857020432392) (lf 7315693605) (lf 7315693605)) (node (lf 3440973) (lf 140753998905462) (lf 3440973) (lf 3440973))) (node (node (lf 6715326495144419672198) (lf 810734797835304990) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125357748953282) (lf 1080981565829988436) (lf 125357748953282) (lf 125357748953282)) (node (lf 131957302051044) (lf 7231952421693516349462) (lf 131957302051044) (lf 131957302051044)) (lf 3441023)) (node (node (lf 12282290311) (lf 864786790262095916) (lf 12282290311) (lf 12282290311)) (node (lf 12396644407632502292552) (lf 1130531060825522212) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023543) (lf 129749620490272) (lf 2023543) (lf 2023543)) (lf 109955995164716)) (node (node (lf 134702591025317) (lf 7379562416274619760686) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056403) (lf 1108015258624950299) (lf 2056403) (lf 2056403)) (node (lf 3391755) (lf 1153055657374416952) (lf 3391755) (lf 3391755)) (lf 105564055633984))) (node (node (node (lf 11678236806) (lf 7895990173451506008088) (lf 11678236806) (lf 11678236806)) (node (lf 4362592311) (lf 1080963973643878454) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 129756868476936) (lf 7449944167) (lf 7449944167)) (lf 3424599)) (node (node (lf 10330428900450345598996) (lf 783713202218582046) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 57729259987013) (lf 138004547862536) (lf 57729259987013) (lf 57729259987013)) (node (lf 132507192058031) (lf 1071939182068891670) (lf 132507192058031) (lf 132507192058031)) (lf 900803493189935128)) (node (node (lf 3154485291) (lf 900819985864507436) (lf 3154485291) (lf 3154485291)) (node (lf 12544308438262509879364) (lf 140754334040102) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 135805122822326) (lf 140753461166112) (lf 135805122822326) (lf 135805122822326)) (lf 131952334995500)) (node (node (lf 101717107957911) (lf 1008901980485681198) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376054863) (lf 1062930883167813640) (lf 6376054863) (lf 6376054863)) (node (lf 3244321) (lf 140750642348100) (lf 3244321) (lf 3244321)) (lf 109964249628744))) (node (node (node (lf 10268876947) (lf 819738700702728216) (lf 10268876947) (lf 10268876947)) (node (lf 1581121) (lf 1008911876090331200) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 118757188173844) (lf 16577781959) (lf 16577781959)) (lf 3309923)) (node (node (lf 1302559) (lf 7896026205547059920926) (lf 1302559) (lf 1302559)) (node (lf 127556839325892) (lf 1130494776001740822) (lf 127556839325892) (lf 127556839325892)) (node (lf 7584194641) (lf 1107975676205760544) (lf 7584194641) (lf 7584194641)) (lf 107212987269150)) (node (node (lf 12819226791) (lf 963880277192015916) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881991) (lf 1130534361507938372) (lf 122610110881991) (lf 122610110881991)) (node (lf 208914994659388) (lf 8707908128071660404772) (lf 208914994659388) (lf 208914994659388)) (lf 963877534318641198)) (node (node (lf 35737953558553) (lf 7896026217641687826484) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585320401323032608) (lf 107756703186952) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309873) (lf 1044953874094161990) (lf 3309873) (lf 3309873)) (lf 123151745384515)))) (node (node (node (node (lf 2483101701) (lf 6641539518842936737816) (lf 2483101701) (lf 2483101701)) (node (lf 499763) (lf 963869282075787316) (lf 499763) (lf 499763)) (node (lf 1990891) (lf 118759604289544) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 1099008059235991632) (lf 3195205) (lf 3195205))) (node (node (lf 87421443301511) (lf 1008889885857775640) (lf 87421443301511) (lf 87421443301511)) (node (lf 1728707) (lf 1080973869248577608) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 82468741054486) (lf 15906726091) (lf 15906726091)) (lf 3187075)) (node (node (lf 10773348923200854310916) (lf 86867056377886) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12322920488879407095882) (lf 138004279394336) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 7852679253) (lf 1062957271447273504) (lf 7852679253) (lf 7852679253)) (lf 1008913529518686238)) (node (node (lf 1482805) (lf 810743595673223214) (lf 1482805) (lf 1482805)) (node (lf 778333) (lf 138004548747372) (lf 778333) (lf 778333)) (node (lf 3416479) (lf 9002893914660080746552) (lf 3416479) (lf 3416479)) (lf 107214598160438))) (node (node (node (lf 13355901063) (lf 83568118562840) (lf 13355901063) (lf 13355901063)) (node (lf 1126004373065187498) (lf 900819986669961270) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 15906709733) (lf 1071965570347876360) (lf 15906709733) (lf 15906709733)) (node (lf 3457359) (lf 1153051262549065832) (lf 3457359) (lf 3457359))) (node (node (lf 7896026205551489900678) (lf 86866519228446) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 47834058006599) (lf 137999715434504) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906717924) (lf 8707691947592964833302) (lf 15906717924) (lf 15906717924)) (lf 13086916643)) (node (node (lf 127005875364007) (lf 963865983540641836) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 1130538757407031332) (lf 1728595) (lf 1728595)) (node (lf 974951) (lf 17180524576) (lf 974951) (lf 974951)) (lf 13086851116)) (node (node (lf 9002857885867424759972) (lf 7896071250339426730030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510321749) (lf 1108016358136594459) (lf 6510321749) (lf 6510321749)) (node (lf 3522827) (lf 8560181070686570725444) (lf 3522827) (lf 3522827)) (lf 107215269249088))) (node (node (node (lf 12013707411) (lf 7084360455804573614104) (lf 12013707411) (lf 12013707411)) (node (lf 4228309039) (lf 8265105215404137693238) (lf 4228309039) (lf 4228309039)) (node (lf 7449927751) (lf 1071986461069115400) (lf 7449927751) (lf 7449927751)) (lf 3440987)) (node (node (lf 119307280507029) (lf 6715425577628246376478) (lf 119307280507029) (lf 119307280507029)) (node (lf 57729259986953) (lf 138005219033096) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957436268718) (lf 8781713111068560949270) (lf 131957436268718) (lf 131957436268718)) (lf 83567984533528)) (node (node (lf 128654538793122) (lf 963870381587218476) (lf 128654538793122) (lf 128654538793122)) (node (lf 102762974726246480931749908) (lf 1130531062167699512) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986815033) (lf 747687703466000420) (lf 7986815033) (lf 7986815033)) (lf 819750800632234030)) (node (node (lf 135802102669463) (lf 1008901980485697582) (lf 135802102669463) (lf 135802102669463)) (node (lf 6375989279) (lf 828744798566531080) (lf 6375989279) (lf 6375989279)) (node (lf 3309861) (lf 1108004268743245892) (lf 3309861) (lf 3309861)) (lf 109964249694280))) (node (node (node (lf 98966248267922) (lf 7379562404179991855128) (lf 98966248267922) (lf 98966248267922)) (node (lf 11806208975238779568160) (lf 1008911876090347584) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584161865) (lf 747678907372978196) (lf 7584161865) (lf 7584161865)) (lf 3309929)) (node (node (lf 12819095703) (lf 864777994974527518) (lf 12819095703) (lf 12819095703)) (node (lf 7181279307) (lf 137998776270870) (lf 7181279307) (lf 7181279307)) (node (lf 141303419363565) (lf 118758396182560) (lf 141303419363565) (lf 141303419363565)) (lf 878300893987373086)) (node (node (lf 4362461229) (lf 5637767212) (lf 4362461229) (lf 4362461229)) (node (lf 135804250415255) (lf 138001997496390) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640652350) (lf 1153055656032239652) (lf 210014640652350) (lf 210014640652350)) (lf 1080971124630487086)) (node (node (lf 4362543157) (lf 864790089602433076) (lf 4362543157) (lf 4362543157)) (node (lf 1153045214564942040) (lf 127550328406024) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359031) (lf 1153049061244076102) (lf 3359031) (lf 3359031)) (lf 131954482479180)))) (node (node (node (node (lf 4630814725) (lf 711652309108768792) (lf 4630814725) (lf 4630814725)) (node (lf 417835) (lf 1080962874132299828) (lf 417835) (lf 417835)) (node (lf 1990819) (lf 107757508788232) (lf 1990819) (lf 1990819)) (node (lf 3162439) (lf 140753863868496) (lf 3162439) (lf 3162439))) (node (node (lf 118207768879239) (lf 1008889885857792024) (lf 118207768879239) (lf 118207768879239)) (node (lf 55531042086981) (lf 123151745450060) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941613) (lf 1098960780235374614) (lf 1941613) (lf 1941613)) (lf 3416479)) (node (node (lf 125356406513826) (lf 963857187447930910) (lf 125356406513826) (lf 125356406513826)) (node (lf 53331750412361) (lf 135247849324571) (lf 53331750412361) (lf 53331750412361)) (node (lf 958517) (lf 108857020432416) (lf 958517) (lf 958517)) (lf 98966985670700)) (node (node (lf 64325255864357) (lf 7084369475098456277038) (lf 64325255864357) (lf 64325255864357)) (node (lf 778315) (lf 1130533264412213352) (lf 778315) (lf 778315)) (node (lf 3383707) (lf 140749837041720) (lf 3383707) (lf 3383707)) (lf 1008906378532012067))) (node (node (node (lf 1188989884648439812) (lf 1080947480969183256) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 532541) (lf 100060793241654) (lf 532541) (lf 532541)) (node (lf 16443613413) (lf 14496169992) (lf 16443613413) (lf 16443613413)) (node (lf 3244369) (lf 1153052362329145452) (lf 3244369) (lf 3244369))) (node (node (lf 31337759301653) (lf 1008893184392396830) (lf 31337759301653) (lf 31337759301653)) (node (lf 118210990497927) (lf 138001863180296) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211023) (lf 7305793441184017317910) (lf 7584211023) (lf 7584211023)) (lf 89620398571544)) (node (node (lf 15637880999) (lf 900818886352863276) (lf 15637880999) (lf 15637880999)) (node (lf 16309215443) (lf 1130512369261789222) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 17181638688) (lf 7986667575) (lf 7986667575)) (lf 10939433004)) (node (node (lf 31339772698647) (lf 900815588220796974) (lf 31339772698647) (lf 31339772698647)) (node (lf 761941) (lf 140753863868443) (lf 761941) (lf 761941)) (node (lf 3293463) (lf 9076689904751377694788) (lf 3293463) (lf 3293463)) (lf 963875884313002048))) (node (node (node (lf 945853788350218387) (lf 810731501447970840) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 516143) (lf 900825483825446976) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 140753461166088) (lf 6912794663) (lf 6912794663)) (lf 3318163)) (node (node (lf 118757524684948) (lf 810734799982854174) (lf 118757524684948) (lf 118757524684948)) (node (lf 57729796874249) (lf 1130511268542185492) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856946281) (lf 1153052356557783062) (lf 62129856946281) (lf 62129856946281)) (lf 83568521404440)) (node (node (lf 11068532865973856059428) (lf 105558217064492) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 52232641372183) (lf 1130538758749208632) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716105818168) (lf 891802891542118436) (lf 206716105818168) (lf 206716105818168)) (lf 900815593925050414)) (node (node (lf 9076653869361651925142) (lf 8265105211006091182126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967038111) (lf 1062931982679457800) (lf 14967038111) (lf 14967038111)) (node (lf 3260711) (lf 1153056757691367492) (lf 3260711) (lf 3260711)) (lf 1080973872671359048))) (node (node (node (lf 47830836387863) (lf 7896071238244798824472) (lf 47830836387863) (lf 47830836387863)) (node (lf 1153027620231151800) (lf 1080969471202066496) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257865) (lf 8707691946493453205524) (lf 15638257865) (lf 15638257865)) (lf 3342701)) (node (node (lf 53330676293663) (lf 8265006123018195828766) (lf 53330676293663) (lf 53330676293663)) (node (lf 44535388921925) (lf 1130537656955863062) (lf 44535388921925) (lf 44535388921925)) (node (lf 140753663541484) (lf 882806686598234144) (lf 140753663541484) (lf 140753663541484)) (lf 900827138461597726)) (node (node (lf 167130062766124) (lf 5637783596) (lf 167130062766124) (lf 167130062766124)) (node (lf 9076798002144061571222) (lf 1130534361642156102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303419248833) (lf 891803991053746214) (lf 141303419248833) (lf 141303419248833)) (lf 900827139937992756)) (node (node (lf 106115288719541) (lf 8265006135112823734324) (lf 106115288719541) (lf 106115288719541)) (node (lf 843877) (lf 135247849324552) (lf 843877) (lf 843877)) (node (lf 3359035) (lf 1153055658313941062) (lf 3359035) (lf 3359035)) (lf 131954482479182))))) (node (node (node (node (node (lf 1204359) (lf 131948912214083) (lf 1204359) (lf 1204359)) (node (lf 12416639129) (lf 8265042163909842763828) (lf 12416639129) (lf 12416639129)) (node (lf 1990885) (lf 882796790993436680) (lf 1990885) (lf 1990885)) (node (lf 3375425) (lf 134154915053648) (lf 3375425) (lf 3375425))) (node (node (lf 84022336846697872777953286) (lf 900803493995544600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 565315) (lf 963880277192048712) (lf 565315) (lf 565315)) (node (lf 1080992019110461640) (lf 1062930883168305172) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424627)) (node (node (lf 303139) (lf 8265042151815214858270) (lf 303139) (lf 303139)) (node (lf 12249052440094493458500) (lf 107756703186971) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13651122103080490516530) (lf 1071957873766367264) (lf 13651122103080490516530) (lf 13651122103080490516530)) (lf 89620801552414)) (node (node (lf 3691421747) (lf 123151745450028) (lf 3691421747) (lf 3691421747)) (node (lf 123709622395033) (lf 138004279394384) (lf 123709622395033) (lf 123709622395033)) (node (lf 141303352131776) (lf 9076861025044543668262) (lf 141303352131776) (lf 141303352131776)) (lf 107214463991860))) (node (node (node (lf 2617434119) (lf 8855148807692109463576) (lf 2617434119) (lf 2617434119)) (node (lf 2056381) (lf 864791189248278582) (lf 2056381) (lf 2056381)) (node (lf 7047258181) (lf 1098986069003108360) (lf 7047258181) (lf 7047258181)) (node (lf 3424585) (lf 1099009165458571374) (lf 3424585) (lf 3424585))) (node (node (lf 118208171532423) (lf 8265105198911463276568) (lf 118208171532423) (lf 118208171532423)) (node (lf 97926681115943859833552900) (lf 1008923970718318670) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129722466349) (lf 7305658333195195957270) (lf 62129722466349) (lf 62129722466349)) (lf 3359103)) (node (node (lf 10847144912192639614982) (lf 8855446048566051340318) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 62128917192781) (lf 1130512369127571492) (lf 62128917192781) (lf 62128917192781)) (node (lf 16443654324) (lf 140750776483872) (lf 16443654324) (lf 16443654324)) (lf 105557613084716)) (node (node (lf 93091568025198314593222676) (lf 7896026214343152943150) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1810643) (lf 1071986461069115419) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 1153051259327840312) (lf 3293449) (lf 3293449)) (lf 900825483422752832))) (node (node (node (lf 1302663) (lf 783709903146827800) (lf 1302663) (lf 1302663)) (node (lf 1581245) (lf 100061195911222) (lf 1581245) (lf 1581245)) (node (lf 15369543845) (lf 135247849717768) (lf 15369543845) (lf 15369543845)) (node (lf 3490133) (lf 1153055660998295662) (lf 3490133) (lf 3490133))) (node (node (lf 31338296188949) (lf 7379481342685233922078) (lf 31338296188949) (lf 31338296188949)) (node (lf 1035945575395639430) (lf 14495735816) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927759) (lf 1153030366324899862) (lf 7449927759) (lf 7449927759)) (lf 819744752580083736)) (node (node (lf 15570763942) (lf 1008905279020367916) (lf 15570763942) (lf 15570763942)) (node (lf 46734814781461) (lf 1130534359494672422) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805928259766) (lf 1108015258624950304) (lf 135805928259766) (lf 135805928259766)) (lf 123156241842220)) (node (node (lf 65424633159703) (lf 95662746730542) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338127) (lf 891794094777597960) (lf 6510338127) (lf 6510338127)) (node (lf 3440927) (lf 1071964470836330564) (lf 3440927) (lf 3440927)) (lf 1080969474624847936))) (node (node (node (lf 46732801122309) (lf 7379517368183718068248) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819292335) (lf 105558351380544) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 9002686729286012026900) (lf 16577847527) (lf 16577847527)) (lf 3539297)) (node (node (lf 1548437) (lf 819741998700740638) (lf 1548437) (lf 1548437)) (node (lf 128107668906181) (lf 1130538756333289492) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584211025) (lf 90165322481696) (lf 7584211025) (lf 7584211025)) (lf 1080971123154092056)) (node (node (lf 11142328850567594852390) (lf 1080969471201902636) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441748167) (lf 138003206406212) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 1098968476817162276) (lf 2056427) (lf 2056427)) (lf 95663149309998)) (node (node (lf 35737953558581) (lf 819754093328646196) (lf 35737953558581) (lf 35737953558581)) (node (lf 1585320401457348640) (lf 90162369658888) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3178801) (lf 1098987168514834502) (lf 3178801) (lf 3178801)) (lf 117653516156995)))) (node (node (node (node (lf 1597587) (lf 1080987068958376032) (lf 1597587) (lf 1597587)) (node (lf 12953526425) (lf 963869282075770932) (lf 12953526425) (lf 12953526425)) (node (lf 1990887) (lf 882806686598234120) (lf 1990887) (lf 1990887)) (node (lf 3522881) (lf 1099005860212703312) (lf 3522881) (lf 3522881))) (node (node (lf 87421443301523) (lf 83568118824984) (lf 87421443301523) (lf 87421443301523)) (node (lf 1614019) (lf 1080973869248528456) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 1153051256911921172) (lf 7315742763) (lf 7315742763)) (lf 3424633)) (node (node (lf 1400995) (lf 963857187447865374) (lf 1400995) (lf 1400995)) (node (lf 61028331806791) (lf 5368971291) (lf 61028331806791) (lf 61028331806791)) (node (lf 16577880243) (lf 891820483057057824) (lf 16577880243) (lf 16577880243)) (lf 963877533244899358)) (node (node (lf 16308953267) (lf 1080987063388209196) (lf 16308953267) (lf 16308953267)) (node (lf 119311374549144) (lf 138005219033168) (lf 119311374549144) (lf 119311374549144)) (node (lf 3219847) (lf 1153055656166457382) (lf 3219847) (lf 3219847)) (lf 864791194952532022))) (node (node (node (lf 1368199) (lf 864774695634173976) (lf 1368199) (lf 1368199)) (node (lf 1466539) (lf 8855301946572114755638) (lf 1466539) (lf 1466539)) (node (lf 7852564549) (lf 118760543928328) (lf 7852564549) (lf 7852564549)) (node (lf 3457357) (lf 8781713156148537688168) (lf 3457357) (lf 3457357))) (node (node (lf 7895918115861830975622) (lf 819741997224263710) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 125357748953282) (lf 1080987063388209236) (lf 125357748953282) (lf 125357748953282)) (node (lf 131957302051044) (lf 7305739397988488773654) (lf 131957302051044) (lf 131957302051044)) (lf 3473791)) (node (node (lf 15503646887) (lf 900815587817930796) (lf 15503646887) (lf 15503646887)) (node (lf 12396716465226540220488) (lf 1130533259848810532) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 974963) (lf 130849266335776) (lf 974963) (lf 974963)) (lf 109964249595948)) (node (node (lf 134702591025301) (lf 864786791067549742) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056395) (lf 1130538762238869612) (lf 2056395) (lf 2056395)) (node (lf 3440907) (lf 1153056756886061112) (lf 3440907) (lf 3440907)) (lf 105558217089088))) (node (node (node (lf 1204243) (lf 8264925054926368129048) (lf 1204243) (lf 1204243)) (node (lf 4362592303) (lf 963870381587464246) (lf 4362592303) (lf 4362592303)) (node (lf 7986815079) (lf 134154915053576) (lf 7986815079) (lf 7986815079)) (lf 3490135)) (node (node (lf 10330428896601853558792) (lf 7895990176750040891422) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 40136939708425) (lf 138004682096648) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957436268774) (lf 140747555340310) (lf 131957436268774) (lf 131957436268774)) (lf 900803493190197272)) (node (node (lf 3020251147) (lf 100060658843692) (lf 3020251147) (lf 3020251147)) (node (lf 12544200348022960848916) (lf 1130511270958104632) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1112522164304265398) (lf 1108019656671526944) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 131948912074796)) (node (node (lf 105015777091751) (lf 1080959575597350958) (lf 105015777091751) (lf 105015777091751)) (node (lf 778327) (lf 1071938082556772360) (lf 778327) (lf 778327)) (node (lf 3178789) (lf 1044953873959944260) (lf 3178789) (lf 3178789)) (lf 109962102161480))) (node (node (node (lf 99516071190675) (lf 7896026202248525037592) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362592289) (lf 1080969471202000960) (lf 4362592289) (lf 4362592289)) (node (lf 16577781927) (lf 1062930883167911956) (lf 16577781927) (lf 16577781927)) (lf 3342691)) (node (node (lf 86441664369572614550798358) (lf 8264961087021922041886) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 127557845983430) (lf 1130504671606538262) (lf 127557845983430) (lf 127557845983430)) (node (lf 7584161873) (lf 882796790993436704) (lf 7584161873) (lf 7584161873)) (lf 783715955963707422)) (node (node (lf 16040452263) (lf 1008916274136809516) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881943) (lf 1130537660042870852) (lf 122610110881943) (lf 122610110881943)) (node (lf 208914457788476) (lf 9003074047650059616292) (lf 208914457788476) (lf 208914457788476)) (lf 1008901984982138926)) (node (node (lf 4362543159) (lf 8264961099116549947444) (lf 4362543159) (lf 4362543159)) (node (lf 141302345490649) (lf 108856349032456) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391797) (lf 1062968272603676742) (lf 3391797) (lf 3391797)) (lf 123158389325900)))) (node (node (node (node (lf 4630585349) (lf 6715326495137909162008) (lf 4630585349) (lf 4630585349)) (node (lf 499739) (lf 1080962874132250676) (lf 499739) (lf 499739)) (node (lf 1925315) (lf 1062950674377408520) (lf 1925315) (lf 1925315)) (node (lf 3227973) (lf 1108015258624950352) (lf 3227973) (lf 3227973))) (node (node (lf 100615985504407) (lf 1080947480969445400) (lf 100615985504407) (lf 100615985504407)) (node (lf 1613893) (lf 8265105225299742343240) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 118757322391574) (lf 15906726059) (lf 15906726059)) (lf 3219847)) (node (node (lf 10773348927598900822020) (lf 963857187447881758) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535523156041) (lf 138004547862560) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679221) (lf 1071964470836232224) (lf 7852679221) (lf 7852679221)) (lf 1080950779504255006)) (node (node (lf 29140480991253) (lf 7896017207143898185774) (lf 29140480991253) (lf 29140480991253)) (node (lf 761939) (lf 138004682965102) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 891813886658396216) (lf 3449251) (lf 3449251)) (lf 100066497560630))) (node (node (node (lf 13356032135) (lf 83568521216024) (lf 13356032135) (lf 13356032135)) (node (lf 1548349) (lf 7896107283534492270646) (lf 1548349) (lf 1548349)) (node (lf 16443580645) (lf 1098987168514752520) (lf 16443580645) (lf 16443580645)) (node (lf 3539279) (lf 1153052362060709992) (lf 3539279) (lf 3539279))) (node (node (lf 1253401) (lf 86866653446174) (lf 1253401) (lf 1253401)) (node (lf 98531217785703672605851654) (lf 137999849668616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16108069092) (lf 8781478923887937257494) (lf 16108069092) (lf 16108069092)) (lf 734173610880778264)) (node (node (lf 8486322024707295297670) (lf 1008901980485435436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839167571) (lf 140754334023716) (lf 5839167571) (lf 5839167571)) (node (lf 974935) (lf 129756868476960) (lf 974935) (lf 974935)) (lf 10939383852)) (node (node (lf 9002857885867424759956) (lf 8265006131814288850990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321741) (lf 1130538762373087342) (lf 6510321741) (lf 6510321741)) (node (lf 3195157) (lf 8707755023276515573828) (lf 3195157) (lf 3195157)) (lf 105564055699520))) (node (node (node (lf 14161191059) (lf 7379508360984463310872) (lf 14161191059) (lf 14161191059)) (node (lf 4228309023) (lf 8855401025763917086774) (lf 4228309023) (lf 4228309023)) (node (lf 7449927719) (lf 1099008059235991560) (lf 7449927719) (lf 7449927719)) (lf 3473755)) (node (node (lf 119309428007063) (lf 7379508364282998194206) (lf 119309428007063) (lf 119309428007063)) (node (lf 57729796874309) (lf 17181925384) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957436235950) (lf 9003074039953478221846) (lf 131957436235950) (lf 131957436235950)) (lf 107212584878104)) (node (node (lf 3020251173) (lf 1008906378532012076) (lf 3020251173) (lf 3020251173)) (node (lf 12544308438262509764628) (lf 1130533261190987832) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852597305) (lf 828752496758816804) (lf 7852597305) (lf 7852597305)) (lf 819750794189783086)) (node (node (lf 135801968320663) (lf 963865983540953134) (lf 135801968320663) (lf 135801968320663)) (node (lf 778271) (lf 882787994900283400) (lf 778271) (lf 778271)) (node (lf 3326245) (lf 8707908145663846449220) (lf 3326245) (lf 3326245)) (lf 963880284506996808))) (node (node (node (lf 1237015) (lf 864774696439644184) (lf 1237015) (lf 1237015)) (node (lf 141300197744825) (lf 1080969471202017344) (lf 141300197744825) (lf 141300197744825)) (node (lf 13282160193960349040712) (lf 9002758786880050085908) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342697)) (node (node (lf 122058542669974) (lf 864777995108745246) (lf 122058542669974) (lf 122058542669974)) (node (lf 5167996939) (lf 1130531059885998102) (lf 5167996939) (lf 5167996939)) (node (lf 141303419363561) (lf 1062940778772611104) (lf 141303419363561) (lf 141303419363561)) (lf 819744752982736926)) (node (node (lf 7583686701) (lf 117653516156972) (lf 7583686701) (lf 7583686701)) (node (lf 135804116066455) (lf 138003206422598) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640521278) (lf 1153056755543883812) (lf 210014640521278) (lf 210014640521278)) (lf 819754099167117364)) (node (node (lf 3825639449) (lf 864790089736650804) (lf 3825639449) (lf 3825639449)) (node (lf 140752589668572) (lf 129749620097032) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424567) (lf 9076861042636729712710) (lf 3424567) (lf 3424567)) (lf 5637783619)))) (node (node (node (node (lf 1105927) (lf 711652309242986520) (lf 1105927) (lf 1105927)) (node (lf 11584834534455200006170) (lf 8855401024664405458996) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 8929278100447367282850) (lf 118760409694216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211591) (lf 140753998102608) (lf 3211591) (lf 3211591))) (node (node (lf 118209782161559) (lf 1080947480969461784) (lf 118209782161559) (lf 118209782161559)) (node (lf 46734412128261) (lf 131948912214092) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315742797) (lf 1107967979624333334) (lf 7315742797) (lf 7315742797)) (lf 3441021)) (node (node (lf 1368103) (lf 1008893184392724510) (lf 1368103) (lf 1368103)) (node (lf 62127843434569) (lf 138005219033120) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852433461) (lf 118760543928352) (lf 7852433461) (lf 7852433461)) (lf 107214463729708)) (node (node (lf 64324987297813) (lf 7379517380278345973806) (lf 64324987297813) (lf 64324987297813)) (node (lf 778267) (lf 1130534363923857512) (lf 778267) (lf 778267)) (node (lf 3178761) (lf 8707908139066776682552) (lf 3178761) (lf 3178761)) (lf 1008906378532118582))) (node (node (node (lf 9740205143286557491204) (lf 6641611576436974796824) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094074925) (lf 100061195894838) (lf 4094074925) (lf 4094074925)) (node (lf 15906676933) (lf 127550328799240) (lf 15906676933) (lf 15906676933)) (node (lf 3375445) (lf 9076897092324469669996) (lf 3375445) (lf 3375445))) (node (node (lf 18143619768329) (lf 1080950779504066590) (lf 18143619768329) (lf 18143619768329)) (node (lf 1035945575462789314) (lf 108856348991496) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7584210991) (lf 882787995705966614) (lf 7584210991) (lf 7584210991)) (lf 83567380365336)) (node (node (lf 15637880997) (lf 98961147199532) (lf 15637880997) (lf 15637880997)) (node (lf 14430134419) (lf 137999850012710) (lf 14430134419) (lf 14430134419)) (node (lf 65428660084791) (lf 1062977062656868384) (lf 65428660084791) (lf 65428660084791)) (lf 5637693484)) (node (node (lf 65424767508519) (lf 900815588623450158) (lf 65424767508519) (lf 65424767508519)) (node (lf 761933) (lf 140754334679156) (lf 761933) (lf 761933)) (node (lf 3424537) (lf 1153030369411907652) (lf 3424537) (lf 3424537)) (lf 963877535526600768))) (node (node (node (lf 1220629) (lf 7896017195049270280216) (lf 1220629) (lf 1220629)) (node (lf 516127) (lf 900825484228100160) (lf 516127) (lf 516127)) (node (lf 16040927463) (lf 140753863868424) (lf 16040927463) (lf 16040927463)) (lf 3375457)) (node (node (lf 118759605084310) (lf 7896017198347805163550) (lf 118759605084310) (lf 118759605084310)) (node (lf 12101532530700077023300) (lf 1130512368053829652) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129856946257) (lf 9076897045045469675542) (lf 62129856946257) (lf 62129856946257)) (lf 963877532842246168)) (node (node (lf 1433647) (lf 105558351282220) (lf 1433647) (lf 1433647)) (node (lf 65426780905495) (lf 140754334187576) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862825528) (lf 118758262308900) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 900827139535339566)) (node (node (lf 9076626847213796245654) (lf 8855401021365870575662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 1071939182068416520) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 118760544010310) (lf 3309863) (lf 3309863)) (lf 1080973874818842696))) (node (node (node (lf 47832447000599) (lf 8265006119719660945432) (lf 47832447000599) (lf 47832447000599)) (node (lf 1153027620231151800) (lf 8265105220901695832128) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789388489) (lf 9002839851673342902292) (lf 132506789388489) (lf 132506789388489)) (lf 3285391)) (node (node (lf 53330676293657) (lf 900806791993557022) (lf 53330676293657) (lf 53330676293657)) (node (lf 59928820162635) (lf 1130538756467507222) (lf 59928820162635) (lf 59928820162635)) (node (lf 140753663541480) (lf 891813885987192864) (lf 140753663541480) (lf 140753663541480)) (lf 89620801486878)) (node (node (lf 167133283991596) (lf 117653516173356) (lf 167133283991596) (lf 167133283991596)) (node (lf 9076798001593970114710) (lf 1130537660177088582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248944352) (lf 118758396526630) (lf 17248944352) (lf 17248944352)) (lf 98966985867316)) (node (node (lf 12416639157) (lf 8855301945472603127860) (lf 12416639157) (lf 12416639157)) (node (lf 827427) (lf 17180131336) (lf 827427) (lf 827427)) (node (lf 3473723) (lf 1153056757825585222) (lf 3473723) (lf 3473723)) (lf 117653516222531))))))
set_option maxRecDepth 524288 in
private def p27067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa2429f8ca31ee2030c2d3865d0bbe05f40dd848d1aaa17ec2d086970c2a19ac15c83591ad2358423281bb051204a46b5848f0a2e359c2d6c5090a89145e28b858d9f4607ea28bc51f0a2e0a942008d5b0d6a3e5229fc0251f3200f42d3865d0bbe05f40dd848d1aaa16a4302862505123e746b484590a6e0ae2247c4890916359427b84d2891b042422e812682fb00947cc803d0b521814312828902fa328c7b88d691f42355422e8f9e82fb169c32e85ed0b421a5c30a859f0d2a05f46ab80d7091a14fc09e8d54891b16a430286250b421a5c2c6866b05122ca42308f9d06ea35542a580b30212117479a8503009e100415c80050916123424783cd062a18cc34e85ad008905f61448f9b1ad2116478385531aaa359c21b8fa308ca043409b815f030205f426d84a7090e3ddc1518d5a9f4709cc6734fa188ca35ac7c78fa108aa359427b8e989f430a247cfcf8705713e760eb8f9b86ea152229fcd6908ba042414485a10b52169c34b86050cba19ac31285df0572049c092853f02be1004244848b1aca117c26c4f99802e356c7cbc28f1f2b10e47c9c2e7055d3ca608480c3037a3ca40204f918196339a7c7c2890a963a4c1ac8d6508aa0ae27c6c2890212117409382b903760d642a54f8b88ba04241448e930a9210541ac84d10572057c3118f8302493e266b48f8786b215227c2c61d01861a542cf803e9f0719742ef436f86de0dae1b583b09f033be43384f7f82c604927bec18109c2358c7bdc4af1ef310542914f7785ce357a732c0371cc93dd605f8ce69ee7071c7b44f7188b20d7c15c4f6f8cea00fc0f0c65d0b4d077e0ef822903c13da60848f689edb0dcc1624f6b82120494793803e9ed3114c0138126857f0a4415f4f678cfe16ea7b2c03105853d8e1ec83f298db02641ee837c8a570dc415f45279a0602d60648c6c816302d400380b0896f14ac2038526896712dc20284b28bc71a142f14f618b020fe27afc44702393d7624984d09eb70f0479f4f5984d209ac09b4f5784ce07627aac053015d3d4e201840509a13d4630286768a9b014c03a45498a92103c2a64e839d060ec21fdc3c107e50ac614782b087f30fec1d283f89e9f1acc301c21f0c22180a7a6c1cb1e971ab42fbc6910bed110e147844305613d2620184d09e8f0a3c22382b09e8b151c2a281d706f53d0e0ea837a9e83098c2684f3f87b60fca78cc0251e313cf622f84ce9e7706fc0934f3984c609ea79bc009083d3cd622e8f309e6711ac2694f3185120ada797c28900560ae2796c10d08d6107a795c109017e071c01d8f29824e3c9e26b859e9e4b016c1b583429e470b4c7894f0988d63c22790c03d0ba3174478fc6970b4117ae34485ea9e3b11dc09284d70ce1179e34a85e69e273c1c789803c9e373be431c4f1985120adc78bc03d1e2b1874789c6950b3d1a9e35386a90c7d3c462a88b8e9e1f0b741688ac09e1b0d34785c69f0c871a443214f0989ea133a286c41f0aca14341d84f07851204242ec861d024e14f415c4f05887a13d42564f0385ce121a34dc1f103f2288a2cac69b0b2a19841f3468f8d3e15742cbc5970d1d3c0611e856a9dff0ee42b44efd850e0a8a77dc5cf1df31a5430e4ef794ca242407c888c822b041c08a4ef5848215aa779c45f090d3bc6143842705ae0a8a777c2f3076e0c1a735c2691cd53bb6071825700f603ba775c0e304b603c2774c243095215ba773c6630cca1832772c3b507c90a1675485c685070a1411082828b1f00142c7858c8933126417d4edd806a3b72771c3e91dc315e476fce530cbd16fe34885be9dbb0a441bb846d058d0aa621c82a89db710a408a4ed986e20b1276bc18903b53b5602980b29da70a3c085801085c70b8c7644ed18d2e16da767c4470559186632e86189d9b1a5c2e84ecb8a12152a764c4631d813b1e02a82349d8b014c2ebc1b100e9164e2c985d685830a441604ec185220b0a75ec46908e205ca732c2911d81170e75e85c286270c4c2e4c5990b9118d673286349d87124c2674ec188e20b0a75fc10d026d3af6354865e9d7710542924eb988da3ade14882c69d6b0a4423882c69d67043423881369d63091c14045f38a12148a2cdc59b0be53abe34b86148c931aa432445998b3218d2756ce5b0cc13aae24282f08c9f19943274ea98b2e1932753c6190cba1752752c6150d2e19ca751c51d048215b2750c24704f53a7e24984ae8a17159428583b09d3b11842434e9b8806151a74cc40f082a133a74bc403080a133a74ac3d31cbd3a4e23385468b3b167435385788d0716643414e918aee3a3e72986989d1b0f4c25e85729c9f082c7274e8b821e044411a4e8984ea39342bc4e878b3a17d40e54e859cee09d2741c05b01ed17be34e85ee9d030a4c14a83b09cff061c0d14e7d866e0d4273dc33706c939e601a82c29cef396c3044e7583f207d442b4e73849239c603980ea9cdf061c0e54e6d840e037a735c09701ed39a621b848689af1a542ec44d589aa103426b460f8b36183a733c4bf0a7215d2334c4bd07a614e42b9458b8b1619a42004e658d0a1aba2f2c6850bc9398e25f8e6187ae15e272fc4bd0af1397602980109cb71a7434d4e598c0e395e35485c29cab1ac42e5c6650b95394e35486a69ca30824727c24504f5393635386a90c0d0fb619083c707d10fae1f6839507d5) (q (ReplayFast.packedGroup 6 0x11a47604d67881e100c2914d65887e0ab26b1c6650c011a5e0ca80748bc318142f0461588ce151215bc10902c6139478e42a587923b8a151c01b0512176c2f086970c0a185431282a3054a0ae415b8349068e0f34179864d874619341b24d619f0211da6afc1c106be28da320c69d0c81142e01a8eb480b7142c1d8805b0685357601b8eb49ab70a1c15241278212049a6aac1091efd339e1d1864d8c9a1a4432a4ca3835e12da639c0311d6d3016213844d0c3b139423b406b80d6357a2dbc01300790b1e0ea8f9a826f11bc2a2406b826e11cc0a2806b194600cc2db829108e20dcc16345b7826e11cc0a4806b19460514019810d180a357430e82ed051e16dc6b58e5d18e516de012813705aa114414481d101ae00cc2db82b906b202cc058805301da31cc009803f0b461a242e68ce7071a0f7c081461d804a04dc16a8451051207440198d551ac20d6415c861d0d2a167c01e80171ab60aae14782aa9ac3035c05980531e0d3556012813705aa114414480d70b6e3b62035cc051eea01aa33bc0170bb319d42d3c65d0b4e00f2035cc05004204dc239814500d60b242ec8291006e11c41708d5b002e00fc2d486050cee35546b48371058d355609b82e11ab6109c164844f08ee154426d84eb09ca359c6b18d65087a3a7a2ecc06b05923014010813708e605240a28d5d051211442db8f71057235a41ac8f1e8b7716a47a8847680d7301409b84730292051403581bb0b76176233fcf510b5116ee01081370512114416a85b71ee23e2415c45b7826e0b540fd42c389d611da035c0210cfe31cc009805100d63574148803708e20b141ac85ba80d719fc63980510026008409b828908a20b54161803f041a081c2d085a913ca1a5c30285b70c4a3dc415c8d6906b211bc765806b0a3e359a33fc0d9058617667328d5c8587008409b828905aa219c0e98d6903f63dc209bcc051ac219fc2318291026e0b241618d548a573c9c01d42c38bb20b0c0e3852b1ad139e62f084010c0a19ba6abc2c91d81176633f8d611abe176465185ed806a17b22ecc67f006235846af82c30046042433f817d1ad2116c2ec81269aab39e465145d99eea35847cc85d90d2a167c161802300750dde148803506ee0b12161cd610cfe118c148813705920b0c6aa452b826e35846af867f08c60a44164852a858700dc16142af80160aba340c5e702fd18ce08486328cff355c6ae44cb8996178430286808bfb1aa42fe821e8b77022c01d85a58b7619fc2d24d579ac204dc1648c05059e356c154c28f055104de09b80311ac204dc0168c0519463dd46af8c051f32007c01f85a90b4e181432e86250bbe007c6518d5d05123dc46b484611eee355422e82b91aae042424681251f1a02140af841502c635942698485008e206a6abcd571efa035c6af4f7d9aba3ddc6aa8c051aae007c6af80b71f3200fc65182890b5218143128f711ad2117415c8359040e15227bbc13d1aad3c7e0e985489aaf35746028d5f005a3e646ab801f19463c7c0178d549e3f030c78f4f6d886a124c27984b09ebb09cc0804f1f807e3c9c78ac1bd09193c4e2848546826f04dc6024ed985720d641c74633824a06042f3c5e70bb116e634a85b887ff0ffc1fe81bd024d0ab614782ac8087042402144ab891612aa2fdc051011517b6231829105ca3db2281c289038e3dc4246848f9f06188a0bec29108c20b9476c41379ac204dc0be41fb9e2a010209bc48f07fa35740128f131aba357c01285031f3200f409b8f5d1aa904de28184211e3e00947cc803d027a355c08685a70cba17b42818421085e359c0fd813702be18cc7d18f7d1d8635920fdc0251f3200f42d3865d0bf604f46ab8f91037610bc6b384b71f4606540fd4f5d87fe0ff42d3865d0bbe04940af81631aca3cee2798f5c9e3f356c3198f029e2711942308d551ad2357c7cc8f128a07358c2158d5b0842140c6af466b8d2e19ac2004f0798e635ae0628ce682fb3584247817c96530424011804388b63cea020c0410002010a35ac287002e0a922c6c0d31da91316279845f09a505f66b084c502f9140e1478f92898b35742c68d57027a355435a845d02120094594812502be0a2401e8f190b4216a42cf86970c0a1a5433586251e0e35a42308f8d082a140c20084c51aca13cc2694b29804a176434a859f007a1ad67cc8d5e8b1b00941448d5f1f3200f42d085a90b4e167c34b86050cba1a5433586250bbe16346aa810908ba3cd424681251e0e06ec6b484611f1a140c20084c51aca13cc7c5458d804a357c7cc803d0b4e19742f685fb0b52181431285a10d2e18541448435021a11942c681bb03de04dc0af818109b612c420a84931aca115415c853d1f1e35a22c6c4350c6616346b485531ef6359a2c6c4650c663e6414486b50b1a02dc06180c9194631cc1ba8ed48b1b0a2421a8f031ab6163415246b59f3210d42328f031ab60a940eb8ca3018616362f98d670a3e1632319c4f91ad505f66b0817d091f123c6af453f9e3e185228bc10908b6071c093448f88c60a4417282c282fb358c6b08d5d051200946af8f99007a16a42d386050cba18942ef817d037612346aa848f1aae074c0e88d691ee2328a247cd61004a3e6401e85a70cba177c0be81bb091a355424784551aca35ac27b812909a9123e0128d611f3200f42d486050c4a) (ReplayFast.packedGroup 6 0x35c462c8e3305aa00b4159810b009a3b4c008809705da1b427d7c359039e35c462c8fc31f8e33647e481391f5d3f266c38147091a06ec2c686509f8f3164061807f1b4a123409c8d869f8700bc0168d8719b201fc24641cf98b2073c6fb80251c663e0c30e41cf822605a423480311d6e05240a28f7f02de3ed40e7804d07ba03da7dacf7f02de02a40264fb189de11da7d3c169059235a47d38df69ad300c46b44f5986963d627a8c35903763d427d7cfb51b4919467d88c8c8b330c542cc86509f4b0dcc75b45a78bbe0b242d3469788661a5a721c2e71c452ebe17082ac80a305a423580371bb2109c62c80171c8635c409c8da50aae388c71f816918b22ebc75b837319b2030c24c82e3096e03a40ca8c8d00a201a2721cc591bb2005c08b81950a3e12dc71f4e3b89ee390a6b0ceb706e6388a30ec45105aa005421483668b77005c01f450b80a606ac03a436d9f4a00fa1b3c5bb00790b8e1b68367076105a60b48e3318b20b8c16e8e1685c705a47198d611ae210a471d844d05c63ebc0f086750c390b8e1718df718b200840118cd91b0e388c1b9850a9f5f3ebc7dbc03d18b13ec67d88c589ac30b8c6fb80311ac2323471d81691c66113462c8e171a8e138c062804103c219d474c8dd91f86008c7db4fc39c7605a471984e3089a31646468d47018a01040f086751d3237642cf84d702da3eda6b0c10b1f5e0b8c6fb82911c7605a4719844d18b200c4008805319b2008401e81e10cea385c2718e991ac13ede6c384711c460b847604faf98b200546b880171bb20b8c6fb8ecf1f5b0b8471142e39c7605a4719844d18b20b8c78c8015002e35c46b0cf471bb1355622684e3061e35820b4c1691bee3e9c71d81691bee35546c38f811c2d355671d81691bee115462c813b1ae2005478c82e3861e385a0c0c3090c5e19420b4cc5902d200847d641699c7631640b48c8d00263ebc01d859f09ae05b46c385a11d9a0b8c6ec818108663e6409e8da485c700c417141699c2e00c462c8d5502d2005c1718dd89aab316416c8fc282d338ec018829118b200f42cf85a309ae17ac0b68d87021a05a4008805319b1060609d8d7082d301dc71d816d1b0e04340188463052205a475f8011031a04f40ee8f1f009905b622b8d5482d338ec70b84e7175e057c0c0826d1a8e09cc6d2816902da3eda0b4c0e700620a44745801100aa01b4038823502d2078c1084fc5802e3f0e6ec8f971c453ef60ce8fbc9f8300d47644fbf88663bf27dec431022d3eee0c481dc9f73118c7924fb79b0e115c0924ea785923a9a7dac0cb1a8d3ece79381249f6303146a34faf98b202ec7d6cfa919b13eae1728e229f5317b47114fa798b20b4c70b4fa5817e351a7d1c4ef05a211da7d0c2611ca135866b08f309f3f3bf475284769f3b045c0ca84b69f373c547214f998036066c08b4f95804e06f40934f938312099c0ee437d874a0df27c8c09300b93e3e1318e509f1b3b3433984769f1700ac22e8d549f1336940cd8c8c9e2b117c78a4ea7886604547538d5a9f0713bc70b4697803a1a5c08b4f8188ba00ac0b1830f0d113dfe0b7846b1d7d3df613481dc817b014405e80869ef7081413d4f77892e0552779c3e70b6a1982197c32f0c7618e47578ef91de53dd60a9841e9ee314dc44d4f6b881a12b224dc49b02a93d9617e86009e3709941404ef186063bc2196ceeb1e360cb20e6c1cd01653d7e2348eb69eb310bc6ad4f51824e123c15c4f45848e03aa795c18b00b93c8e1d280ea9e2b13dc2434f0588c216b230bc63d0c2d3c0e59383b09de73bf41fe8f309ddf08940754edb88a6049274cc42708ed35b6247848c8d131a2477546a989de13b46b6469d84c63a8234ace971de5185674c86148d2315f414146898c4a17840924687837602c2342c471058919e622d8f2280b73a0402d466f88de3d12336c0211e5519960118f6a856f114c15b42c388460b0a331c4931e090ffe01383fe8a0700ac281465d85123dc232dc02b1e2919660838eda816b032c05a465786323bba308c4391e0503c607180f08233041c08c4117820e045a150c28705410a9e14382a681e7038c07940ef81c603ba090c10902410ae614482b8824b042409241238212048a15dc289057516ce30885b28bff19942ff45b18cca16c2323c6650cc518c633286468c0b199431845c18cca17022d4c6050b51164632e85908c47197431145bd8cba16f22c4c6850b1118be342862e8c531a1431445078d22141a313c6910c4d17c634885f089231a7424845b58d3a16d2300c6a90c0116ae35485aa8beb1aa42fa463d8d1218f22e6c6890b99001634a80048a0f1a1c28344918cf21242200c66f0801195633684008747196c1d146538caa0e8a328c6570745180632883a28bff19641d145b58ca60e8a10fc601043d16be2ff821e808b16bc02245ab8b5601122d9c5b5008916c62d980448b1316c402240058b1200122c8c59100093cd621e8f7a891b00ac2464f2585223d9278fc10d1eb13c760858f5e9e0f0a547924eeb80563cd224cc29309313b8e1ea8eea8a2315942884155821e055217dc29305f50476085811c858b0a4416241938222064a1a1c29506850dde23683769d6700dc7594ecf851e3b3a76cc22f0456076a765c16f09a93ad609480b09ad7023c0084d638746087c6b186589ad3))) (q (q (ReplayFast.packedGroup 6 0x3f561e483a29fa714e42ae4fd1866e1a9e29b83510d4e15da7e7c3d11ca63f3612f8ed09f970bcc52e4fc79ca6397e1ea825f1cbd3f1625f85789f8706240db42fd85fa0d327dbc52d00ee077a7dac12d03b13ebe0c385211cd53eb634c8e531f570f5c1d142a3877a1574151856c9ce30f047384f4b83963d2c2bb4fa985e60c127d3c3d1010a3e6e29e8e7a9f33061c735c2411cd53e2612b83d1010a14f407981cb0bee171a7c1c38307f13dfe1e080ea9ebb14e42bb85b10ab506c60d8860a9da314dc2bb4ecb8f5203f43ed4e6b834617c4734c69f0ad9390e03981b69c7f1ab42cb85609c77147c2ae4e33899228ca713c5370a7228da711c2f3062926464c889bf133e16bc6b04e17897e12f44de4df78a3614745014dd98d46191c1f24da58a7216e41d14d878746146c6b8c6ab1cb63bfa6b1c1f10a720e8c28d85b89ac30ef47514d5795a602fc57e4d4787b639aa66cc25d04be231a653c25f0aee323672a80f098b30f4c179863497a713242bc431387aa021415a831301e52eb635586979cb63a8a31ac5790c6a0c52328c3bd0a3615b2308c09d00211816747856c8b7315742d8c5970d5916be74783a28b57181435845898c860d322afc263050114661e982b50a820cdc1b0450787823d12244c5410aed0f8e1e983a384b20db629c857686ab083c14142a38b2e1a7a0e7c64f0d61071634f81b18b2e158a0b4c2611d6105662648e26820b097c0798577020701dc29681dc81a70984102827e810301a4040802b00522f4a040c0691812009c5ec40698042008c0128ca680a303247cc85d1008101160b48051008a35a46fb806908ba361c09e810280d30d547d381cf036205a40228d691bee01a40288c59175a034c66c8103027a361c1b68107051216842cf8ecd09ae3be408a848d1e620ae40ac8157038a070c04085af0b1e0be42c44103839e044c0288169028238ec76540d382d201146b48df7020a167c26b81030b423b341518c8d00a600b40e7811300a201341548dd90d2e034c04b821f028104167d381b102090d561aa804502d2014422f8421090d0a8e0b480511c7605a40228d691bee01441d18da5027a361c22e8fa700d2117c62c8bad07c602ec71184870c2210842028dd909a60a8c08143e382d201146b48df700a23e9c0d8806908be316401f859f09ae040c2698405090d0e8e7d381cf036205a4022806900a2117c62c80c9007e16847668fbd1c7e39a41aac0511c7605a20e7cd7102d20114028843b1f3506c60288fc518b1066e0168e5c808b01447218044820701a40b4815f02de361c05ec45d0249021e300863f06a9011662c8dd9002e0a1c0288485059201a40b4845f175a021c6fb80bd005e00b46c38cd9021211740cd85a10b3e3abc76684d71df2196c24681251dd60ae46d280810386057c0b0835b027e163c2698d7105f21224219866b1ab6045c28c8507008902f66ec80871bee316400b8051090a0b240348169175a02f46b88433020633640cd85a10b3e3abc76684d71df23bf46ad8115022e0eec11f81571c2e0bf47658d8708ba123477582b9038a061c1e683371ac5066e164810580d23eda081cc5900d20b246ec8017010e37dc0b481031f6a0d646c3845d1e2e0ae2081c0bd1ae23764711843318b2005c1648069007a1684766811502ae041462c801708660b24034803d0b423b3408b819b0b4617346a386970ca2040a0cdc0d501ae3e22081c38d015e0f7c0768102820b014470b8c59002e10cc1648eaf1dfa0bf47668117020e0a1c0348473175a013c029858f191a16ac0cd8f590d16157a05ecdd9010e37dc62c801700a20b24034813b027e3edc6c38da50b3e168c22e84d70b9a3e540928cd902be3f240768d4701963d72043cfab00a101a60288c590042009466c8fa91bed01460b48c5900a2007c0108023004a33646c38df708d63582028c0691bee38cc0438c8d1c2e05a423480311aae31640098fb703c219d42d08ecd1da23abc6b484ef1c460b846ec84271ab63a6422980511b0d021e0e78d711c66021c6d285571c7e06c425b4087839e35c40348df702d211a40188d5718b206ac05e867503c23edc00b8086817b38cc0e78d710272361c22980691bee3e0c719816908d200c46ab8d691d323eb46ec40879e3a3762034cc5900d2005c6ec81cf1e8e35c2034cc591c660b5422881cf1ae205a47db859f09ae3be42dc82b91f5e01a403b81051db6361c017816f0272087c6d281bb0aae38fc222808701b606c408e4087809a03b405e8087191a013c2eb421f805e3dfa082c15f039e35c462c8e3305aa3edc2cf8ef908a2135c15c8faf0b4617346a381051b0e00bc09c8da504e60404076804c820b38cc2288c5905aa3edc2cf8ef9057201a41ad84d71f5e3cc41e685a30b9a0a240b484b9175a0424246825503860214040800502a20be42d985b10c6e0e8c10f831507c609c408240699c66114462c82d51f6e167c77c82b906b2336426b8fc31b0e12340dd802d0b423b447d78fc71b4a01a405980d71c4501a662c84d71db6058466c845105aa3be415c8359091a06ec0168da50b1a323412a81091e620a245d6804f000a0be42d885f90396061c0344fc9805a01327e3c1e5028d3f0e0168c591c660b547db859f09ae114477c82b91f5e05a47bf816f1f8602840264fc3839e) (ReplayFast.packedGroup 6 0x5d42b189c108e63fda2d8c5770b62367a289c59b04a20f5c50281f50a260e0c4978a910d5a14dc2cb851d0ab9144e2cd825107ae281411c83c107e60f64542896b125e14742894a059b0e280c6c3893d04760f047f98a951409235e46b85769b43396c3284d9f83ea38ea6cdc5371cf5070e0e18d87878239ca66ccfc70c55070e10381c2925f3b4454841c38b3601540f281c286db061c4c841c3878224bc11e8a9506da094466c8a0513ca0f4404281c307453366128851d19b228dc51883d10a6e3a447fe4cd984a2038c0c38f8913222a1a54ac3d907060fca4c8c51d1ffa1a6434f85fd0be23fe2497c95b13e6288c52d82430a3a0f5c1d185139d1e3ff21b6c94d127a25b40c38f8880ab166c02a851306d91f7625c811f0ab7098c0b9455987723a8a1b6c20f06da25c4348896f0796091c7bd896b129a146c6c383a30a72127435685970ab211cc27d821f028d0db61b6855b048e083c7bd827b04521f7450389e50796090c1dc83a31bee18123eec0731c8606cc085811b0a46106c308c0e101b60e2404986108ab7083c3488d9f14110db6071836d06aa15f412f83d7047e06541238a951ef626443ee8a3a86db24bc1238a95041e3dec12f823f19b20db435586ad0bde17dc2cb855a99b3267c1dc8ea30d32394c719888c925f038c12f83d7048e08fc54a8f7b138628e43eec14d0fb91abe2598e408bcb0f5c12f85410bc9144e02a859b0d5e144c66c892f097e223435586ad0bde17dc2cb820f140225346cd893d1b3f09147384d9b8482156a66cc20f0d3928061238f7a8a27091c50086ab1cb6129412186510ade15ac1df85130a3a083c13d82291c86283254ac20f1e712806500820507ae397c1d18a329403091c79c8e17111926fe7f3869e911b097c73046af848e1aba422c57f05051abe357896f12d625a41dd88450cbe394c1078f39125e096c7bd836d12991abe25286af041e3ce40bb89ba8d5f1abc1df8ee90d46191c0bb88451386059c503484587960c9c1f246af89b612cc0ca84b709b61474253c57f1c8106a612d8e6282cf098c727405582ce01540ccc4a5094625a202ac2470b36059c35783d704be0154131827b035206642bc86b10b96080c54a807b01e5066627384bd03ca136c25983d704be13947058203027e082454a806b108a3d740cc8a008353079434c869f1ca6165c2bc85770a7213942b18203041214744f240558b36059c35780fb094e091c1e080eb00be015425f892f1376090c1df856f0d3e1a84321862f137e146c1a883a109ce0c2202ac59b02ce1abc07d84a7048e0f04075888d09b612cc1eb825f0af21aac72d8da1093601547a58d9f1b35015626d827719b213442b382350352015403a4cd989b612cc2338cd90089367e26d827b09de367c22f8f15080a3d027a5c1f104f6098454a4da182ce166c357825f07ae15e435685970d56396c26d84b31c263d2c6d080cb18a93d3e130827a9e970794277856119b3080c29c8a95929a28c41218901877e15ba446c4db0abe385c26a84b31c79129e26d896f1512129c2bf84b307263892422c3d704be14e403d8f4a8fbb14e40c38f4f0aed1abe4188883077e0f5c48046938aba16c42bb45e5810a15ec0e1ce5501e5059e2cd8cd9048e0f04075805f0fba20c4446857d0abe221442283d504be13240a68a950d561abc35885ef0bca172c0b380f30d220a040f282610412219c42b81c3047e1a4a54ac57d110a157c5e988448fbb166c66c8fe912e22a2c25984a9077e090c3ee87df048e0f04075825f07ae15bc34c8e53074615dc51d852d04c22a540fe818900e207740ed803300212a5654a851b141212dc0fb82031b453fa61e0857d1fd53f5e29c8ce299b333644b7824715120f5c12184a9077e15bc34c8e53074616bc51c4cd9879603ec4188883076e24062548243048e15bc34c8e530746219c2d7c2611fad166e48088f319b224242cd81e50b5d235e74786508b373364484890111e6166c40d8fe9120e083c1e488d70d32394c1d188e52007098475048d79166090c46b4fe99036083c348459b99b2242448088f30b3616be2d78691120d16be4598243120223cc1dc88ff048e12a413d8261079215bc2d788e48b372404479859b0406239246bc6511205166e48088f31166090c29c88d71fd214740c3859a99b322cc48088f319b2400c46bc20911ad400e0f284a5048614742b5869f0be2083c101881b11ca39fc7f4c0651205336645984a504862404479900304f6098c13088e519b21aac72d8fe90add336629c8cd8a007240412388f299b3231c66c84bf0ae9400609481728ab7061c12c851d03d614e40d0855b0392044c239811f02853ffe105828286db0f241b64ffd89520efc2b84ffb877e3ba27fcc21d02ae068210cc21903453fde09481469feb0bcc1844ff38a360ef429b8e910ad93fc628d855c9fdf0e3c7f6c3d907ed3fae1fb83f907b20e3a480c8b30476094c0ba8273118e22cc4818fe911fe12a477486990d3e1a8472985970bc6146c2ae85630a7211cc472826702523fac25c89010af13fae0b9814b02ba044c0a24fe9877a240a349c51d0345166e0d1855d0b361a4a7f3c64306a13f960998f569fc7094c7f0c3cf1da13f7e29b8fdd84a615da480c3d312013dee1308f7a9fb714747cc4fd9839e0d927ebc20304f5)) (q (ReplayFast.packedGroup 6 0xf3c2a08489066e01fc7ec50619d1e40ea081c3d704be040a82fc6990ca1417629c82a28207395c7298102836706cc22281b69f6b09a47da505b8486194282cc6b10af5415e35885cb1fd1415624281469ccf1aac733416584aa394c2fa81650bf9414e2368546a0a311bc2a34351873619041a8447988f213ea31ac3d30c693f9604d8fe49ccf0954733504f8822105c267502b8a5a01dc815504d8a6e2952825c2cd185941260c481d8a08f00b407b50458d32394c24450438a4606d2820c47b083d40fe2648d4a9c5b0e34716503d88c2151a81dc25d1fc140e62648aaaa06f07c443f4fb5814a3ed27e2c3cf1f89072e03d81caa06b01dc0f14eed87ae3bb2819c24d03da09d2818c23d0ad940be1cf857682cb05942ba4bd387a62f4a816c02d01b9404e80986b2a0573fdc72a80ee82073fdc08180ee9fe7044480b421d84a608726b5c3b31ce5087634c86a51fe6404a04ac0951ad5059610e8165039140a672d856e8547146c15150278a4606da812c0710021408e0fc81ef10e1408672c80f0814f029c07b4f75845e08947ba501f80de004280ec0f71d0602ca80dc7470e96107a2e0c5c10c1940662528978a02f062c0084f759d163dd411a454b880e100c2a550159ce23bb2809c60f04e9404624284faa01f0944078490189462402806c11b02913df60c48f7ca0170924075431384ae0c4a73fc4531cfd24be149892e9ff308fc7fc4d5585a235527d1c4511f453ca60118f289f8b09747e24ca7878a39ea1b6c24106d9166e18c859a8b670f5c65341cd80b20732072c0e50b653fde1eb8ff6891309642444fbf803a3efa05ec02b01793d6600d8f589ffb090c7fe465d80521972804c44102391a1601b8684a00f09940e1500587ae1a6472b80f09fef097c2bb4f5782523d5a244c3cf09113fce1eb8e571ca603bc0e085769fd70f241f34fe987a201f40774fe787b63f362be83f69f970f9c7e3cedf0aed3e3611e86509ebb10f44454f1f9e3e03da76dc0231db53d2e1b885489e83083c0a0468980561a2279bc00b1e6d38ee1878e3a8d1311743444f3b82be3cea79ac4f91e69014621980509e43019408b4ef7884e3bf2336c45b0cd93ba6219801d1db33c8408a4ed181860102765c35f0ff53b0e1c38383057d3aee1eb80f09d23185c77e4e7f884611da73ac02f009939c672c82749cc70f5c7d58e551dd9398633f82c28d03058c340816c86db01941b644c589261312295c0230a5605b21f6c3ed1f8e197a71dc4551e31370e0e8814898ff105425a461d804a1872530c02b056d297e2348ec293cb009415c488b89263cb20e9c1d30a8d220e20684b49063164c20047d9804a13ac21182d508a20d9a3d3cefd0f4b14fc01e45e99d9a17a22fdc3cb0349179e01080bb0bf505fe0b18457004605fc2f381248d9f121417646cd9e4e00f2353c25104e9178e7c686588b7b04a41038146814f028c05380108b370edc7fa433b87923f5476f83e6815309a41ee80a901ed0ce62018528866b0bc417584631d6d070e1ee809901ed0696078815d8b860f9a0a7cdc3187e0b3c6f040e985960b646084055829e03a42cd80f9106208ec1288055038606941e080e3110e0ce40758249110612a442b85211ffa1a6434f86a11ca617c42f18e7513223fe40ae8197110a0cd41eb8ed0867303a42cd814f01f2220c02f859b029e03e4074888704a20eec19c83d1066e146c35343398b36053c07c80e9110e017c442833585e6166c1ea805501d2070c0d2814f01f222241ec83bb106208ec36786cd04a2038c0bd8ef70a36194434c869f1cae394c30086430aee22341d1833506720cec1ab852d0a6a12e4261829d0caa16f4079807701160dfc00f8ec11d921846201840d0ae312d427d414f80aa053c52d436d877a14842b88f0b1cf9053e2cd805507ae097c074887512b60efc77486990d421a94729862f0aee2234297853514be297472b83bf07ae097c3d287a701c60bcc261860106760bcc25483bf01c60c2c14f829d01e6195403c8591029e16ca0e1c0fb01fa21d20d2ca6301f2222a074c0550b36070c7658a6101fa03a425b87d900e6083430840e994c23b2c07e896f047609440718a891cc20efc2548ffd0d321a8431781a501d22a4c54689e504e631fc1068207140e0db451c41a581fa39845448e3b01d606940398a069c7703f45448e6104763ff40ba89c30d32395c1df87d904a2038c11180e7151a0f541798601066a0124079801100ee01720d2c23b1ffa1a842f1869f0be212a43ec80eb00be01b40d28011022638ec51c81e71cfd398607e851b152529865308a5a9c8710f475d84ae9c77081c0968140834b057410e81a494c3298c4ad8a6106322972530c3cb140b0edc6ec8ee893cb038c1ea82f30c020d1e1a3830a93830f447e641c380aa166c1e08d870386256c4e08a9514c2296c4f98a5f0a4208fc7fe86a314be038c1e883371f9617fa4e0c3bd14bd25b609481de925f004420c82fa91af07d40f789e48a2704a476c81728387166c1eb8251140a144c0e185370b61070e2cd825107ae2814289823911ae24bc0e18d870a7225b46cf8a3702ea27040948e338282051c70bc43b0239367e1e08a9492db25344b6809f01bd24be289859b04a20f5c50283830b6214dc29c8a3712da0e0c28f823903ea070c328869f0b2e) (ReplayFast.packedGroup 6 0x8cc116810b087644a423d847d08be05cc5ac81630d1244ae25e89c4a2532ce42b382330aca08b420f912902e62d640b186890ebe12f42428774a253413c27b8b5e8eb308cc11684b902c605cc29c8758a24f159c2b2810b052244745aa843b211544762398146a1e3154c2918ba09abf133c56745bb85b616ea577c231045a07641d583ad028e40f488e844b08f611f422f846306fe2bbc8918bc095df0204119822d02e608c40ec8aef224e43c489291291abe2bb2894c1bf0a0628ec88a84bf15f5449e119822d02e62cf45be81bf224d43c6119822d02e643c45768b4703820d7c88a84bf14ad43c602181bf0bbe188c8788afb224f058c88ac537134d43c60df835f21e2295c25e8f97172d2bbe119822d02e608c40ec8b3915de2d445ac81c706be4452892d1231706447e5b982cf15ad44760858231045a07640a3843b207a159c2b29105083e051c1d583ad05220dfc118822d03b2447c88e9125224e2b545c082cf16e1449e3cd81bf038e2bba892cab7167a0b3c59d511f852208c411681d90592121488f9123169a0eac1d6829106fe2f040df879b8a6e1e6a891c227045a448613d8580a23f2ce45778b510a062d7288ec3ab075a0a441bf8231045a07643c887d70a822d745a581bd15fd446e5648b77059e2d9a81ec565207944665b382d71709445e5a8855716fd44560b189a6a2272d7c2aa8bc0a223444416882d716c144465ba82cd16c9443e2228522a21b1504797510b86ea2dda884c46909b1441e23384d8a20b159c2b2810b051e111c20f51038aaa2dc2880cba9180a2daa87fc2c321fb155c5d550fb9f462e3a344c1630d1143e65bc8b69059e2b2a87bc427084a2dba748c30308563a4419950f582b604522f4c5e903053c7e0e88f1ea1e7117c2358144a1e300a41af82baa0b30f5c12e8ee30992172c82c4feb84a60ee47f542a5897e0a92877c0f700a943b60f7907ca1d70f6c13280f6a1d3005c2158d5a9edf005c2288f6f1d31439e0dd848ca1cb00ac34050e3802a00f2870c02300793cbe22e8f2ea1bf26242548a9e9f8f0f247e350dd80d638740ce8d9c814f099405350db80f6095c0ae5097830e425a7f5c23d1fd63f2c33086671cb6183c818855304e90c063479030842f146c1df8337078a3b9432f86610c82396c1a6856d0ad2085c1808600a1b3118c15f49bf9ac214844df50d784be03ca841c25d1f953fa607c8fe89cf3095c8414bd3840e39e2553c3c9154d0d0612e8bd2832306441a050d5802a01aa4c8c243132104161eb81049fa30f3c7e8432f85960cba33cc02b0cf116c612985b0a19f09644ce5005849e4012770c3c91dc20f9a703c373219d374e60f82d71895313e7038dd305b2313a869c2430ad9434607f86b6a14303f4850421d843a3fea814c23d2051062e19d894a80df01bc0c54fe984a23fa2867c03505894336238841e9f8f3f1c1f450cb845208840da50c99e8e0bb2863c2530549431616d8dc0a1870a5420d84110a8e0dfa860c3b7076a27220c5c33f031542fe12f85fa9ef310f47bc84b4a17b10dc21d81b4a17714f466850b98c62183285bc3b7076a1f927e5c3c91f9531fe2038c7e9fe709247f981b7036a042c81250b597e234ac68e861d00d542c608590b0a16722ec254890e9f23102c20c84b48317062c7c848838806220a858c10d028142be6ef8e0105aa30f2856c43f056105761e5815d01dd42ae1e283e6a15302641c2837aa14f0c8c502501784923a2c80b8234a14b042c0889042a14711fc1585043883a102c82150a181f61b22742cf8d047a3a1284fce5b1ff5170e1f485c301e142763818ffb0dd9409e0f788ae834b0f2c12881a4836706cc81350998772426284dc23d0545426611e8f8d0ade20dc2548890a127090c496508387a202140794529883610242944e5981f239621b2c3651d4541b6747856ea05f10d474f4f13888a149250dc51d143539e60489082814f0f74053408d84b2023250dc51b143536be252906c834708e40d14123821239e409141659ca640bc0b240899ca602241cf83a2867336bc6d68f130a120ce2286c46d0a1941b628e856a8397061c0f481caa0af097c82b8fe0a057099c094825f07ae3d5c81581da9e933a7c2498f489e37091c78d5019a0da128c80c506da0da263a820c4812081396612f8e58831f063c0ed4e8984a63a221a0c3410a2141962098419099d39ae29083bd00ca39aa553c3cf07a62a9a81cc239210902361e790648113061c8494003811a000c0444143821604340a149d5a072278425e89d4a07312fc81c509780fe3d3284ac18d03b9424e29c8164a10b094c84250918c0e423e7298fe0a11b14e42d9508b88c6107a844c173040e421e1178f56a10b07d413a5083831a3d5a0b5c16b09353d3612c85411e9a1222840ce571d7541fe7478fe0a0fb093413a507b975a3eaa83cc4370a49413629c904ca0ef094c74a5075890a0522839c429022d40de1eb825f01dd3aee12f8ebaa047408c8394fbf85923efa811d023206d41ce8118a2c9cb309d472c8eeca0e3091479c506f89663522836c4a915490d961cb8364a0d7094c1e982751c9a0e8a834c10f021a05ca646c88d04be0f5c6465067888212ba832c5410af5029605280a10021418e2848e9b0a45171e0e78360819b171c2df80cc8fd71fac3f780109fb3)))) (q (q (q (ReplayFast.packedGroup 6 0x140e2b281368923114474c8557035b136c5ac40d581aa140c0d684911676143459e85b70ce63abc28a45b7884e3e8c59f4515835a140c55b849116760b6c06a850d167a2d042db8b491eb22b6c06c81ab00ea014c57680250cea07842dd80bf160914365a085b71692142c2a88b4a8a17159428a4491835a03542818491167a0eac147810b088e0ea42b383af0a1a2d2c2db8551169112460d68ab701aa140c59f85b71692109416a8025220a35547d18b470ce219d42338ef903c22d2c32e803d00822bb400980b70a162b6a15bc56520a506b615b867109ae03540d685030b6e2b4c2a88ad5159212440dd81d51ed22aca248c5651e963a4c5608f8b159d0ade06a81ad0a06114c2b383af07560ea408582b7157a0a3c22384910b6e2b4c212855108ee2b542868f0f158912462778ac4856f03540d6850308a60adc5698ac90aca154456a8ad709220b34560851588da0dc42a244918aca3a6460284db159e16041018e92856f16dc06a41ad81aa16dc28181ad09ae19c424882d50a2a2bbc229856721ee11dc26d82b70aa2419c5d542b78a0606b426b867109220b54229847709b6008c06a8515056e2bbc2ef86231e5e0d643ac8a5f0a92119c0ff90092201297e2b3906700891d662b384cf1abe2eda28ac0d50a0606b42ef84d70ce2124416a85b70c463cbc1ac8aef0a06145428180d503fe3b542a484250aa243ea28ac5151f4610948048baa8a2b40245c44491835a135c338850308a603542b284910eb22d0c223828f021614542128b988eb3114c5b382db1d32301457784db172e2ddc52f8b948b1b109c16d86b4892306b426b86710a06114c06a810b0b6e124414784470a2a108c2128b7f17560b846b245158a2a0b747d845158ace0ebc1d583a916ea2e342868f10892303542db81ad09ae19c42ef81e10a0643dc24882dd05b62d92248c45308ee1d642778b64835b008c28181ad05920b7416a816d171635a45ba41ad81aa15945a18503035a124433a81e10eb2008c06a8503035a19d40f086711df205b4229812703763b6c0af8b6d0a2a3dcc578802d15ca2d8479783590b1a00f40098adc95cb159c884451596da159c8838b70892343dc011816d08a6049c0dd8edb02be2bbc23b84db0a2a15445728017050e3b6c0b0802302da114c093810921c216840f08eaf1dee124435a4ae58aca2dc47498b6c8a2b13545d944918a2a195417a84911ccd16de2b28b42835b008c281845301aa05b45738b8b09de16dc0d681ab17662b9421280130cff11dc33f90e08b6f008c0b68447051e114c09381bb0ace0ebc1d583a902162bfc5db850d16fa2ce40209009175239fc3388ef91e5e01fc57d802d0b6d2ce62cf8ef91f0e3cba57fc02302da15942a88b388b6f008c8048ba91da639fc029867515ca07842db4ae78a06441476d815f08a6008c09380d508ce39747a88ae715fe2bbc2a88ed5201215947898baa9dab111c2b381ad096a2eaa57fc50301aa114c0118127220a119c72e8edb02be3d4457386711df24432573c02303762e3c277803d0082004c05b8ae7035640240228e7f0ce23be4797835900fe2bfc0168ed49ea3114c2b2859f03c23be433a8f2f09aa136c23b853d084a2d0c5dd4e5da20a119c2348565170215445bf8b43835a3c4a59ccf1317652bbe2758e7e95c318942d490e08eb3005c87045038eb2035409f8acb1686008c2818b9f02da177c0f0803d002e004c5b48ae103563c72281c0d5027e2b2c3ac8b430a0600c42348d691d6e4414178837116d20dcc5d1801715ee19b458a4503827e2de428191051abe2bbc5d14503827e2de45658b87021610442338ba30a062bdc33c802d002639745704aef96f22b2c5c38b69002e19e24f9c46916f11d6606a813f159619945b482d9170d19961648ece84fb138434041bf816e153206ac14716722bbc11383ab045a08c41d6810b0876422c0df847b08c211f40ed866513e60de4891827d0eb2235c2b28227046203540d949f3a24627cc51b8b298a6e2f024f9c5391781235e34d886703de21d23acc8d7144607ac4f94665821610ec8458ecf224906fe085843b21161d6459c8aef0ace1594882841f037e2d8400b86650d9b0b645ba46658aca199488585448ccb2cf40118b810d9a2ca20dfc22d04623d4400b82cf2236076c3328231045a076c0df911d090a1e4629c8790a23b448c5a641bf837e1dd629b8d6c8ccb08cc1168b4b08ba1994242904f02e62edc0b18689097a1dd2332c4870f2207c43328bc102c613dc5db511b9ea20b3c2b285450a8e0d641ba81bb168235b66b68f2e9ea3159459d845d1ea22dc42a2854706b20dd40dd911b091a123c4f24f519676117459485df0c46009429b82b905a62d923acd11d16722bbc0858acb0876422c5608f51220a1d6455e4f51956e11740158233045a08c423d846108be076c56a8173159e010c0df81630bbe26ac88a862306b212f415d4759852e422c5608ab70ace159420f875915aa357c88d83750a89357e22e802b0aca15147a885468eb32adc2b3822d046214b40df81db226a1e443ac84851abd44d656082cb1589422e2b385650522422a899c557171944c6223912f8aca148a896c55715a544a61708ecea24f15446b38b5a96732ce45a79105223a2d5423d8b59a2462d7a59cc1471572449c5a882cf1672) (ReplayFast.packedGroup 6 0x1fd4254875095ff128c252873495f7015426747df8dfa105c204829108360a3c17483f90afa1f7c3ea85230f9a12b428d84a31c2a13bc7184aed84d6070a265c45509951b7e36f87bf01f21c3a37ec291051e1bf460f8c2f059630f237ec291051e1bf416982d91b651bf6148828f1b820b3c6ef450d8a363512267c3c10a1a2bb42678409001e106c37e8ae7070e08c411380d50a4616040758075041206d237ec50d099e0fcc1ec8afa899f2bfc20b84110fbe0f0458886fd099e1f4425e8d2e96231f7c20b84110522133c3e884bd1a451bf657f87df05260a5437e8b4b07612bb657f829105260a545908d271a6a0fe457683c107621bf61ed86fc95db0a446938b21082e1044007800b0526106c14a838707020f041d8854507b6354c26780af1a9a32841878eca8a1b0f0457683f91a6a0a44693850d15fe1044204800f00160a4c20d829507620f641ed86fd070e151429180af1aa63544650835f0a36200237ec7d10dfa0c3c6464aed8a1a2bb42868ae716130a4414782ea95db2b9c57f8293052a0f041d883d90fae2bb429b8d3a8a1b2bfc204829108360a3c06a8b0916422c345818b110a1a2c6418787f90a46146c58d450d803a13dc27a8b150a1a2c5a5a5c7d1082e104426784bd16312bfe5a78aff05222c341658aee95ff2bfc5a78293052a2d2c1f783f107612d2e1488b4b15dd2bfe5a48aff1a792d3e1478b091a362b9c6894aef8522347457782cf17e12d2e1658d1e899700ac0b184cb02d92d26148828f1a360b2c6934b4385b6412a59cce5306812bfe5888ae71a692bf613580f695f7002c147833495ef0a4414786ce95df0a3c6884aed8822106c2a24ae787e20fbc7404ae5848a0a02571c51b0fc91ff636b83190db50c8619087e1064e1ff2190c31906421fd21a5c34b054d2ae60108ab895bb009400a8ed895b710a423b4ab9802a030c01f4a8f848e157a52fc243094a0ee42b7488b885a43d23d3c4291f451d6622e82d31e511b3600e8d5a8cff2dec1878ba88cef13245cb466fa15a13ea32ec0ff1fd516de2db8efc8c9b114c277867e8957137c255461b82c63b6a2dbc53f21c116a62a88b8f0a162e122aac5671e79145627387fc8a1b3bc4752845109d23a62188c3110c0111be17983bb0c9911660128013019200fa223d0ef1641074e2b2846f03a511165d28551177d110626484bf151d0ff61fe82d3059e2d921fecac505962af2161cac10d9a2d820fdcac116fa2dec0dfc02304f904de56482d31709046e7878ac505aa2dd206ac0d502360b24732811b026e035409d8ac116f20b745ba411b826e06fc08d8b74837f042c06a850d088a046c09c813b170e44cc5a9411b8216035408d84450a1a04dc0df8b7b0ace12d20dfc0d5027604dc085811b088a14345bc84ef0ace159424e81bf05da2d8418187cd15163cb427d41bf83f6035409b810b02361114286813b16f204e45a8910508960b0c33a81e11da2010457980b701923b1456f411b83f6035409c813b02160ff408d81bf08e214348828421088e116427484770ce619d475781e108822d3c7688af088b32da457b8017060600843d34447806e11c47d28471006e0bc476041bf823612741fe81fb026e035409c813b16a22de40df90fe8883005c778411b826e035409c810b08b2046c2238514837f19d40f0804101962c3208dc45907fa07ec06a81390aaa110408d8b5716d62eac87f86730cea3abc0f08f591da2010457181bf15f1155622c813701aa04e40858515a22e14362b385650522433222cc13701aa04ec2b3856502162de45ce829108e214321fec1fb026e035409c813b0ace1594085844b220a0ff422c8b79173a0a44286c441083d116606a813b027204dc0fd844b220a042c1fe84590ace1594226850d0882107c14882ed16fa1f7c27a8b828a1b43f45ab445989de04dc06a813b0aca2de45ce84e7052211044458b9e87fb112c2b3856508b20c0c1fe900d083e0a4417687cc88b32d3c5b4855716dd0ff622583fd002e0c0c77e861b0b521164227850d16fe2eec28183711731143628d851d141911665aa8b79006e01040618b931f4a2bda0fdc13701aa04e409d85670aca042c5658ab915820a4423881fb083d04de09b80d502762b2c09c8ab90aca11642ab852315a5124626489b488b3035409d8137159604e455c81fb888a44b20d6c46b0ace05bc26c41378566035409d8137035a0b2476790f8835b035409d81370ace15940d6844b08b211545d18b9f0a8e04a426c41ad81aa04ec09c813716aa00940d68445088e2e845b48553002e2e8c5c9850306b20dd44f28f8515ed06b606a813b027204dc5aa8025056615941d583ad035a2da400b912f1742154c5d1850306b2279431285a9007e19bc1ba80c315ed06b606a813b02722d542b2910508de43c45d1413781aa04dc882846f035a155c2aa9131177506b606a8137220a11bc09c912716b904de16a8451004a035409c8137169e19dc0d68e98826f124406a8139026e07ec5cc850d01862bf42aa8bbb06ea140a286c2d5004a3dbc26d9123177d07ee2b2910e826f12445b78137016e03240618add1d8a2bc209bc2d508a207ec4f2835901aa0b5409b8af12206159423781d70a9d04de1ac85650cba04dc5b8449181aa04e42488557169d124606a813905aa009400b85d90921)) (q (ReplayFast.packedGroup 6 0x353213dc5950add064e28a80ad0326378414782e90ae237141488de30326104420d827b040631042a382cf0f22011213dc28f05d215c46e282911bc6064c62082cf048e34b413d826500a915c620b840909690ba628a80ad216e0ba41e483e50cbe19847298e5b07463a8c3918fa10e3d0ba628a80ad216e12a41e483e50cbe19847298e5b07463a8c3c98fa10f010a4e101900283272bdc0c985150afd064e20b840915ee12c45d18515015a0c842ce8417081218cc28a80ad064215c427c82e90526105c208841b048e1c0c132804b1d4205540f2823503261cbc05485470dda0c643c98ae3078e3692376c6ed0dca1e52397c51507191c0e3d082470a2a02b485b859d08220a44005841b009a366485f80fb0ffa0e140b38f7b0a8a1e6c3c380451c8a37ec18786ec8ae3167420b84090ae10ba6147829105d21454056848506411b5e06a8b2a8a9f1f34254872e85271454056854f082e102425a86d70dda1c0c39a872902b603541d583a90b3a0a44149829516620c3c781472981aa056c035470381aa0a44147831900d62d945ba815b07fa2b140128ee88ddb1f84254873a8daf2e2457b8de08a9f105c20484b506421d445c445158b3a105c20482910ebe153c2be83f107de12bc3a88e8116f62ea45c4830f0a29153e1e0854e8d970b4416e8c1a8d8316741488e1f1c920c3c6ff42c387fa0b0a2a7c6c1082e102425887510822106c758822d04c23a041ec854f0f360112360c59d082e1024319c4b509f9167620b8411209e18cc056859d0afa36522cec59d09721d0437d87290f62223435dce8f1ff516763a086bb0c6602b41e0859d1d02413c25c84170812094c36080f907ee1bb425a8703213a13dc25486990f422e745d58e530aa215d2360c633099e02b235dc77d09721aec44686ab1cb61df43608ffb0dad16763be8633015a1d7c82784110522106c14783d907de1f542a2859d0a6e387c6ee8dff05962bdc368459d8c6602b43be875f07de0f6c1ec800f001602bc3ea84110836151436584cf078612e43eb869904a61672365c6fb0d9601f429b8ce28faf18cc05683db01f242723eac633015a0f6c1ec877d0dbe133a3becb530c6602b46c3875f070e0e0c3d487d50efa1f5c5b3c537079e16c25a9cb530c6602b43af904f05220a3c27b8ba115cd2d4e31980ad1b0e14a4148828f0f0e376c70e82cb1bf9202e6738e7a8e83105c2088b528c671d0482784db0972105c20884d902be012c0b78b670c662bdc40580548c670a4468e8cf3005611743194b678792094c2bc86b10b962d9c8638ebb076e1c0a5b3c25304da2d9c07e8c590e091d0620b84110e822d4e02584d88e832d4c18c8705097222343558e5b1bb203ec5a987411ff61b023a0c4b9111a1aac72d8dd901fa2d4c1918055209e0a4414782ed09ee3fec3a08ffb1ac21ca47ff871e96a7376425c841b0e062d9c44680fb0d561b5c72d82470fca35843c0820b1c9e01cc5a94de19bc21f8419187d09bc30c6418e87cc9bb312e46cc825f216e3b826ccc70506321c0a405d04f05220a3c40584f71b9a37ac1678c489b2b2a3c26c4d3d84862ece836888c97471d4470c4193801e106c7bd8e4f03251e6e29c879a9743444487c4b7f847a24025b7c3cb01fa28143944b678f6203f4381480b85220a3c405814f059a203e16a8c1c90170a441478db116863782402c7fb00fa1b6a3f5c38d1a791f7e1648b7e8fb73b9c13a47c586320fa23a5c6970cc11c566ec8ea284ff07f413f41b38fbe1ec2056c80f0f8a02b40d98805001e002c12387eb07761d2c34f86430a3639f440590070e2a1a647298b668e97201428d800f00161fac20b84110812106c7fe901a815b003c0058805077a146c3f580ad0e9615a2056c00f00161fac05688050a360ef40d9869f0c860d5c14c8af70fb51e86204841b0a4502b62bf80ac8dcb14e402240ad8dca203c3e282470822003c005841b1e360a0438a82610a8e1e84056853900f6338a407cb6f04da1024007800b08360a3c2c188050a461fac6ed82990fb62bdc4074b9985220f7404c80a92185203e20b84110812106c407817b2035033e03b80ce970b11cc2b14b7f87261bf25bbc31b1fe92dbe28d880496db3a3c4464b679ef63eac3d04b5984ca1fbe2bf828083672d643f788050a36106c204852303661b9406284170e9612d462b4b598812106c3f788050a46146c5ac4b5d9cee1a9a5acc41708121d2c5abc4b51a892d5610482828f1b094c5ab41b380be2d543e287ef077e06cc3d081ef16b21e3428e853906012d663f784170812106c3a584b5100a148c28d820d1b4506ce3f783bf08362d641008189049206ca5acc7c50812106c3c6852503ea1474751869f0b2e158c103847305220a3c6cc8d95059a0bb43ed4b57847242448424b5580be2804208841b0f422d5c10785470a722d525abce4f048a082c20d8b5296ab102420d878d0a4a14740f58daa96a708a40d94b5187ba42a23c3c51b0f0d2d3e11e90328e9712a43a54b4b863228123c3c51d0f0d2c862a28b289623198472d8d608feb3b7c1f247df86321ed23afc7df0fea12143af4afb8a6e38fc7f047f58dfa0f0479f8afa8fbf1d7c208840905220a3c17584868ebf1f7c37e87f50f52133c02a804b0fa21d7c3ea8aff86823a3c7c647f585220a3c174475195fe) (ReplayFast.packedGroup 6 0x7520ebc1d7099212f44ef41d793a612fc55441d5856a07540b18b4083ab21244d1909713290706220912b137904de00585670aca11ec2408137083e1f3c33b875c82fb0354598815b175104c627c83f30afd02ae59e85670156047e21a811589f212ba055c0d5164e159c5bd815b03f600ee27b8f3c806b40f40ea8035167a2bcc58680d5164e080c5608581002a02fc27b852b16f900d601d8359207a07540dd803505520ff201ac3ab045a43bc6b68b04806700d45c1803315ae0b4c5c8403b8aca11842a2403380660d6401d8b4d0a062ca201dc03b174a00cc0558bb908be0d642b28b208157002c25c811f00762e9401a8b830ace08cc2b2822d02e6058c344875d097a41044e240439d5e3b343668521022d00ce01d8ba5006a2e0c01980d5166e04f45a68ad71e5e0054570403b806a2e0c01d80330086074c5a680d5166e10a401a8b831abe119c5308bb880872b5c5e08043169a00d45c182d501aa2cdc00a845108521dd429e80ab13ca3bec08a40ab88e6111416a80d5166e005422884290512041c29e853313ca187c3118ecd0cd619d408b84a115b606545d884db1c85010e01a8b8300160b5422880d5166e11cc2b2804315b6111427284eb17723d745d8404385aa035459b8025002a176201dc2d1172100d601a803b05522e9201dc03b17220b7456b403b875608b42238b9b00760dcc1c7403b80660eac11680d7088d00d656b803b01aa2cdc5b98b9b006a2e942f68b0100423ba40ad8bb10ace10d425a403595ae2e4401d80d5166e2dcc219801d173600d45e0844f0c9a13bc74c8b4d0cea1a140f08373007a0084580403b96e62b5c16c8b90806b142c5cd403380662d7c01a903d1782154c1618bbe806b2d7c5d285572226418c5df4033806a00ec5c1868500662e948898371173500ce01a803b170611c4019822d04622e6c0be8e0703b900ee0058035021a2d7c06a8b370ace1594113823100762e94232841f086e10e421a90bd177e447c5d8819d02b624f201dcb5f01aa2cdc56b801505aa10a401d8b01157216847668291022d00ee01a81d7222500d60dd8b5f01aa2cdc56b8015045a08c45a681db03b20ddc5c1848d0bb63b347de8bbf17360a441ba81171e0a10a45d2403396be035459b8ad7002a08b4118803b037600cc0218b4d03b202ac01a8b83091a176c7668fbd177e3c1414890731749010e096803a806708b411881db0066077201dcb5f15ae159c2b283ab075a00ec01b803317062c040218bc106fe07041af8a370262447c16a8f3708722e92021c56520a100ee01d8bc100860adc5c14043969a117401d8bc116be035459b8ad7002a418c5df8fbd0b9e135c7ca802d160100ee0168b5f01aa2cdc56b8015169a007c02185df03c22c04061803a8587159421b85228523035459b8195033a12dc5df428f80ae3a0c11080ea83670f047ad836b01ed00460058010831f14240c741938682395477140ad84023e4a005c1b3015a064c0058fea8367133c005c00b0822106c0d9875f07060f046c385290a8a0a3c6a383db0f363a043c38bba851f06cc208841b0ebe002c1c1854508120a4402a828f100214dc3f287f9062e0ad46f4428f8366102402a800b1b0e14a43af8383051e0b0c3c4851f0fd21fec18b82991b910b0e16183d7032609440d9840900aa002c6c383370a6e3f842d886ad1d520d8415a8782858706cc3af800b1b0e0e0c0c9870b0e1e2d9c37a42958a6e16c20d9c0ad0366064c07e870b1b3214543308e5b1f1906ce0058b99079242dc0d987fb0fd20c641f2865f1ca60d04025876c836706cc1e48fdf032506ce1e490b70d62191c0d983e515ee0c820d9c3c9216e37841f2419383260a4414a800b058606cc5a887bf0f6a1024208841b0a8a14dc2c186c08367064c37d82c3001606cc32f8e531fee2c241c285370f7d06ce0c986fb07ae0b0c0d984098a9e002a0d9c0ad03261eec0d98ee48587064c3d48409015a19fc2c182c28813064c3d486fd00160e0c204467f8326002c3d887a90dfa0f7c191838917322dbc37d459d8c8618b22a7c3870ebd105e29b8311879e0cdc1da83e50cbe394c32485770ae60d8410d83108813064c3df800b0822106c6c385450ef614a43dd85370a3e2eec5738e4a85d3146c1de8fd0801f1324770400b8016064c00780ad05d21ea432e86d085d3003c3ef42c396922bba007c00b001e1d7c57382c3082e102425a859d05221f442a7867f17110b0e148828f0585003e3af800b07823fba005c723001602b4174800f15ee0b242ce8291051e0c846f58c491c3637346ce801708aa032c78c84bd0dcd0ba6148828f001e346c6938bff002e16746a682c90e5d003e174800b8ebe0e0439186db001e1cd40c9841108360f6c2a2800b0d8214dc36f474187520eac1fb400f8812106c291875f001e0fc45738231044e03540da870580ea03aa36dc4090836148c3af81930f6a1b6c3fc81f90a362d6c5738dac85d3064c2c1400b801e002c0578d3519420ba440287048e770f6c39ac3c107ed1c8e57b82c90b3a105c2048291051e1c8c176813d09621d4471e8e191b123e046fc472f9c7634d2391caf703261602376c2610dd90a9612e82a48e3f39140b18d8c8e071fd47ea46ed83fa3eea319c57f1e3515c676f8ee48a2b1c2c1e48ee485d316741488d27061e))) (q (q (ReplayFast.packedGroup 6 0x3d8c52b441b883623c40ba8533809626aa25dca53088228bc1298d8713e20f046b086991ca62a54223cfe114ad1106123844711e211045298a450776097c25d8a59078203ac02f8a950a363f4452b44bb87be12ea294cd611d5a3b9228ac4370be5142e17e8600888311041e084bb8afe12ea220c873088e23c42208a590a062912284c25b0bf5140e1db80fb217d133e840865e8883111c478825f048e03ac02f8a4512b20efc7fd86990d3e394c3218fe114ae0f6452983f30a360e0422083568977111c478824709760d5443980fb14b2157c1e083f7135613541ec8a4d14ae02c4264807d19b912ee22388f1048e157c52681931355128612184a904f5127e14c8dc4888f29143d1847b14b2111c3308e5b1ff6256223dc2470782114c075444794a6111c5224467878a0eba223c467076a111c1f24467878e2932230c30d061e16d4355857288a7066c875444f87920ed42ca8d6088930fa4223c3191499034606885c104e911161a08a4c88830a6451d443d87b6066c07b441f81f20944066c0cd01dd106e03e80ed016e0d6405883590a9214dc66844119cae3b8a204c2531f950c0628e81f50601100600b82d90b6d070605d81c087fb00c416043af876a0f9a1d6c23d0ca239dc5a7437f866e0f141b14377892a0bea053c2d30081002e00580a686d7002c7f943218016405a161c00b203d0ade0059024814b002c052409580160252148c00b1ee9066e005819a84fb3b0420682fa84f70ee41e4827a84630cdc0ecc3bd137d070600a8021007d06b659c869882633a3c7fb4035806a24fc2518948806b12a42528a10806704c40198035044e08b40d68481224106b600580d50ace1594858841f08ca05020bec1ed1cb104de12188b4826300d406a81488237008c8714043a13e182201ac043006a035409881371aca046c03586a9165a2ad416e897103b213ea08dc0d502fa046c2148145038219cc7668659000200545628ac11aaa06b456741c183822e245ba84eb03a7114456d41c189de1e9c56d853503a62e020becb87173a2b2c5bc842d05a62b7209bcd6501aa04dc0e0817d165e2e745bd81fb89de18720bec1c101aa056c5968b27084600946aa817d03b306b40a241c181aa2ad40ad8acc826300d409841378e522e22098ce65026d010e01a813116d22e1c02182d91595010e01a813116d22e1c0218033172608b41d58b1521de015406a8b2d003a07640e08b9e83b313d40258f488383220c7038acb1c762de2098c043006603542b3813100d62d9400e843303b22e2c0e08c050ce63b3425a8117087a14745c641c1a22215942d481c11719076627a84b2838310f42914131806600d4021813105ae159c09b81c103b23c2456741d981aa2ad400e84270ace30143398eaf1d9a1b3408b84b5087a147c56941c1806600d40218131026e0b5c06a83af07560ea41d6801703b2070427a8b31180a38ec33a8f0303c211c401e86d70042381c57541c185ae03542b38b0300aa012c79981c1166107660198035026e0b5c27785670c3a07640fd816f1e6507ee7328b7d0382012c02a8b0c83b3002c277861d002e043416b842709ea076460286730cea3abc76681e10d9a045c020803d00ca00847328af303362b7a0ecce6516f904de06a814482630354592842909de2af416e80150c9a18740988b3a808700d406a8043164a2da45b58107085a056c09b89690e5a127c0a28abd03a600545b88659089e14bc418413796d22d9416e8abc808700d406a804303b211240fd823104fa01ac5c681370b52444213ec00b046213ac06a85670aca0c0c16b8a8b026e1f2427d8b33083e119c2a88b348463002c06a85670aca2cb45c3815b060613b44b4897b0e620b2c27d89f3083d07ee00580d50ace1594225841f03f62cb45c3815b06061cc20fdc10d089e114c1188b3f06061f220ecc035008603540fd81d9089e114c118827d060625a40ad8b3503a62c8a13ecb8f03a62cfa118c2d7222244642858b8e83f7035401a8b2d170e056c18184ed12d225ec16584fb1ad22de20ecc1d905ae0b6c56241d989d610ac06a813700d60c0c06a8f9f0036328c56c413789d610ac00e815b0bc5010e06a8b89165e2e74277801d08660b5c02181371d3219cc7668f9c826f113c229804503a62d12021c00b173a03542b3856508922eac021844b08a6107c0868b44808703545978433003a3a640218672806b04f401a41319cca2d8201ac033006a35a409b83ab075204c45cb80d516562d04564803b172906fe0118fb321c504de119822d0a1605cc118822d0bda078c1d58137037e2cfc5828ab721de0b640ea8b3a837f07640df8b1f176e2b5400a80bf0a5507662f683ab045a2ba457a8ab321de0b6457881d588722eba0dfc107037e2b3c58c80150cd906fe22d8027038e049c2f081630eae1d54845852f0842120420084bb135504de118822d03c60354598806b16462cd4575816309ce071c3aa89ab0902422a055c15b04f900ee0ad81be806b00cc01d800b0156159c1198565045a00d427b84f908f612040b9841f03aa1f3c395875d099205f201ac0ab006a155409b81d59f2e0ff209bc233045a05cc06a81c116622b3c5a38bb71716005433c403b8066159c01d8033006a02ac1d58233172e08b40b983ad06f2079409b85810382075c1018209041e) (ReplayFast.packedGroup 6 0x29e5fe80a703aa350209cc4390561029e09c8cfb1a660704676802f014d070621181fb1a4904e67a3811b823633b2053c423021a04e46858d250382327c061845105560b248568d33008a398405341c18382014c00844238e520aaa0e9c11b19f507060e08ced03aa31c45fe801308b21094692866517fa33ec0118d411a661934211803d008a167c26b861b1db6352c0af846903a510965fe845919f607546a08c7100260b546998f810c9a352c21284231a9e01143318d5288b307546a08c710026155c02284590fb2349222cc1d51a8211646a5844d0aae01142758423038233b463884710e5611dc699867503c2100222cc557008a07546a081c119da31c409c8d0b08b234943948d6888b30b542288e6108b1155e0e08ced03aa35043988d4b0272342c2ab8d530cc6353a398c1d51a8231c400981c119da34cc16e8e3b1a4a44a469d440185ba010406481391a1507060ea8c71038210020e9c49309b107065fe811b19f6350400c811309d6222c2ea8ecd03c219cc0e98d2508e21cac56d81c1089a327c6a58dc3043d1cae1648f2483a70b540e9472985c234ea200d0ad008907567cb8d3a82372ff408d8d190e5a07546a0811b1a3210cc69987290802352c1818f6d0089075608d8d190866005416d872e82370054011811b1a4a07546a084290e5605b46a58d6905921cba395c0150bb6135c766872b11160b246b2804483ab34ec08d81d51a491cb616c8d328237046c5fe82d31a65046e5fe8d33002a1cb422e802b1f02352c08d845f0b42167c76684d71116049479d80448e5b3504214872d17fa0054397c64d1a651cb66a082d11a651cae00a859f00791ca608d8f270e151c8e1dc851d0d1e3a8a390c2d900811c766d086608e3307d4208434b87923f7a00dc01b06951c3e16b8b428523120c148470b804605b2119c3d721ad08ae115823281ab035459746ff83d616e237ed04720391ace07e81a48cff08fc6d74291841a40320e5c257039508ce119829089a33f3c32f44118fb60f9a138c4110cbd09be10690a483cf1b7c353416182861c9437e81e704e2058435e80f90dd209bc3a1853721361cf2137c0a90e42417439e416182861c940f3826f04e2134438c90b1040e083438e810d0e42061c20c8413083a1cdc2a384d90a720d042648bb51b161acc0b0860282cb1c840c387430a7a15840b2868a89a3079c37e81430e4a1344390804b0dd203f407c87470d7a0f046c3871d030e2a547c4874289a309ac02586e884d7050c39280f90d7a081c85841e7a1621bf40a1872504d61c840ff84d103ce012c374873704a21a9c1ea902083cf09ac39081ff0e3a050c39284d10dfa1c6412782750c0e395c3c687430152079a135c6ff028606ec108826b0e3206ec20c8413021a10742a3853919f6058c26c8d4a84d706ec209810f0012107433f85470a7209ac58f83208dff050c3928207041a1c84268871d02861c9487686071cae061c12686fd0dfe1c6429c81648dff012c0f346fd83ca42c237dc3871e7d1bd60ff820d0f1e398c36441e79d761ba20d1c1e7030e068a2f1c51f0bc51b9e13381e28aab07fc2aa46e5821a043c13b906502e51b1e29c86c68dbf420430346db9f5a3e3236bc3b90da303f4366c23d03ea2d7475146c187020fe2354c1871cd51a261dc90308cff1af43908e630dd119e63a381750edd19de72d8558875b0eb4383466d879616de1dc83e68b2b3a143cb44d1847208ec38e427784ee1c643ad817b0ee509de125872502f21d32125c17502ee1f1a0a1c1430b2a0884088810b0412410a0a1c59504c2098c0a187550e42092c2db840b083a1494268827721611346121810d0216363c2f9816316da15aa0a1c5b70b2a098c1308413081610742a3852502861d4c0f585391b5609dc72541438816107426885250b6e165420e82610826151c08685391c961c7c13b84f7028513462db859504c6098420c84130816107426885470a4a106420584af0cda1c643b984a50dc919b608685e38a721c7a2bdc3b921a5092e2db859504c60984132824b0dd21bc437b86ef030e053412185e30d6e07a433685390af519b634c8ffd0dfd15ee72985f50bfa07241cf857a8bcb13242f2461f82b615ba2dbc5950b6e3e44130841d0826151c30f84a9008a147432cc5390eed187e28e877e8b2b102c20e85951ca2149430f85a902162ccc0ad8f911755187e728840b083a165429284190b6e2efc30f857d095e1d345d584ed1719187e728840b083a165429285b7177e00cc38e87470afe0ee41e484851d46050c34c82031ca60e8c39045fb8bf61d3425187308bf712a425287f08be7056c6ba45a98a3a16a22f1c10d02163d0205ac0b5182a031c5e540b5816a031463d45d9819602fc65945c180ee3d3220fc3d100fa107a2bdc1630af516de28e871c8b53146c3c24595848e3a2a2b3c0970a8a078a2b2c31b1c45157e2318c728aab04a476b4551810a07ac29e82571cdd153e73880ee8a670ef42da44bb80fa0572220c7f50681106e20d88f10a661104517817512b1106e52289590836112684f86608837106c52c83b70796110451780fd0891111e14c83bb06ad106e2208a2f04a6106c4ac8a451ff61a647298447097628ea223c381088d12ee20d84bb0782110416485811fdd106e2208a2f078212ec43989590836)) (q (ReplayFast.packedGroup 6 0x10061a283c307ff0f0401f43c381c61ffc1d6c3d7056d0e5e1e183d9056e1ffa1c8c287051a146c1de8f0d1f190d4e11e90310aa61a9a10fc5b5043d0ade1de82b6868b0f4414682890a6e0d8475486ad13810b0e28d83bd06990ade143828d0516146c147c5890ca509de146828900fa0d8a10fc64b043d09be1a9839706ad09ae0c481ff1f6a0042125c1ff1f8508de145828d0b69087e29b836083a707bc0f881eb10a906d6036801083670f6c052c0a501ed066e1dc8bad1fa9065e0ca851d096e34220b2c2670406144a0b0c28f0761056625e8a328013002421e41578012114a0a1c00908f5002e004800a82230024161410f80120ada052c009014902560048094821b00240cd401180120042029c0fb21b5009e0138516801b0e9407b400980a60024006410b87720f1c18e871480130f7c0a1810b009609dc10f81610816043420e8583001205d47f5815701fe074c2928753028a14740cb400987be160c019810f02c2012c20c84130816002420e875b02220d1413480a9064213643d983910a4a11440ac411184860ee4209841d0216151c3c78fd50a721aac6bb8e5b0c3d00360298143001a012c0b2400d80a6050c004800d083a0f041ed804b04ee087c0198111152a0d0c49783b08223050c1e0810b009609dc10f803302c210041ed840b021a0024006841d0222402c0758525044224bc0a081450366079423981b515f61ef2088c143009609dc088821f821a042c0df4111883200cc17d8110836b104c20e854500123b040ba875d0ec61d4c3b4824b0a3a0ad46fd41118782042c025816107b6102c006841d02220ec4291834300ea039c05481b503ca087c0ba823d0eca41743aa421f8486108a0dfc4850289059633c87c082af1d6c07f86c280a7102c0df805302ae059420e81d30a4a02dc086810b028a16a40cbc10d0216363c6ba8c5f02c2005429585f31c8e13cc72041658286087c209800907820fdc1ec8eb707f2102c15886cf071d055e858814300a606fc205810d083a042c0cb820d0b0614941e085a902ae03ac06c8145090a01541568c4e82af050c0cb820d0b5208dc11085830782104c20e82070a8e102c29281e5021a042c2008145152a11cc27b815720d209ac137871f02ca1962137c75507ae36920b2c17502c909ae209841d0a8e043437b86f10e0e178c37741978286102c086810f083a042c200826f0442092429282110b52055c0cb817309ee05120cbc1970dd205d4377419781f209ac0ba86c282af1be407182490ef21c9411b84190816042c25a87ad07fe3fec6b7869902ae17f40cb80e7191509be0a181e50832104c205841d096a09bc2a383ad0f1e1c9429c83ff00890eb6209841d0a8e08f41d680f90dee417438343ad8816106425a86c70d7a1b4c254804484df050c0ff800d043e0f04382424b8a6e1da40ba8742837f050c2c0810d021606fc0a2421f84de087a0dfc4130816121c164840b083212bc0a18413021a10740858161049609dc37282670a8e17ec0228d731b12316c22d81be80a7050c209841d089a074c02981ff0a8e00dc22c86f90d6e0eb437b445980a607fc0f2825f0a72165437a444d8816107429285a90899114628e8778889b1064205810b19d605840ad8b56884b14f401b44238d921e3c0f8853905461eda200c25304be097437c804b0eb50d16209810d083a044413481c30acd09be13783450e210ffe25487ac868b087c85080f90dc109be85090d0843f1be485087c0814f394c72b83d7014e03ba0fdc537006d07867c686991ca63f8a0eac6051381074e124826e814f3edc7fb405384924292028c4ff0926140201fc3811ec500de01f8d41014e346401b82d71a6500de0298cfb17fa029c68c8017006e19d40f0802f00a200fc17682f108e2074a0e0cf2301ed00de01f8d410382014c67d803f1a82029c68c8c051a96109c23b84511a4a00dc235816f043e3adc054804c83a700f40108eb706e6327a029cbfd014e346400b803f1a82109c397405197fa029c68c803f1a82005c0298eaf1a663bc402281d300a234942c6842703aa352c22684770ce219d426b81e1006207ec676810b20120adc30d8c71080233ea0fdcecd014e346401f8d41084e045c28f8f791a9d07560288d691a49074e01f8d41038313bc6994051807e35040538d1917fa109c69d805108a2009433886751df207844f285bb06b2046e05b838e80a719cc0538d19007e35042138c051a9635a469280519f4634ca01fcbfd00a233ec08d803f027e342a01fc05119f6008c0538d19002e2c740e08ced03aa074c2ed85df1d5e0784311803f1a7602dc06480c318e2327c02985ed0bae34946a78f2f1dd610bc1e68efd0d6a0bcc1dd834510150756053872d1a31074e0288cfb0046029c68c80170f4a074c69281d5193e17b469d41d580a233ec01180a71a32005c0de8f9507fe048422b8efd02be352c2628045060634ca0e9c05119f6008c0538d19002e3c5c0288cfb017a057c32d8f2f1dd6074c02284c5207d074e1e680a71a32005c58e842b21d23bf419b846e8383074c028c0a71a322ff439680a71a322ff400b813d1a1604ec67680510b423b344458fbd008a07046a7405180a231c45fe813d1a1604ec676810d1572066c64f4051814e34645fe813d1a1604ec6768d3305b201420e0cf351aa5) (ReplayFast.packedGroup 6 0x7b60f690148847091c13187ee882314e447643018dfe0e8c1ca8300836709a40d943d58a721bfa1e1c3190a510eb6264831918b10e661a0838b86321fd21b6c651068b3a3c7ea42df87aa130477185c90ac90ade0fc841085170ee4145428f8ca23ab41d7428d8cbe16da145cffb1d5a1f12143c18903fe40aa13bc23d07463934876421f8afa2a3a10dc5c50d563fdc81b852d00ee1bb20e1c0f9207106e611c90ec80df01cc0378011013a0372043c1b904ee0eb41a2808703861afc04381c30daa0f2450283190db1070e0e1821b07720a2c14683c901c6180432f83e50d32087c15b87e2843f3fec18c873884370ee421141c38132070c114822105bd021e1e4805f050e087c1478513010e18fc10d80e31ca615e41b6807300da0c84379436d8d72012c36284c90db1087e3dc86dd043e01b41c5428780be0ee41e4828d05160a1c07185b5010e1aac7fb86dd0a720db21a2c3ad07320ee41a2828787720a1c145800b07850e661cc80ff0f5e0ee42218726873311441dc83c90731114632e87b888031d2c1f343ad8fce0ee4221874487330eb41f343918132070c114822105860b7e07583a700ba0c82161c06d064109de16f839105be06e4404839905be0b0c371900704ed0b0e16f84010f861d24161800b0e250b0e16f8287051a0a2c07183d70fda0b0c25486010c560c2a200c2df01f2116438941cb839617dc200439985be20241cc845104ee0b7c80380a90dc607c43cf445185be0e461c8880287330b7c1cc82778e260f5c0718287051a0a2c3f682c30c021d24315827687330b7c00587c3100602a43cf823d077a41f43048e5b0ade1fb4254874886ff08e428f84b504e90d3e1e38b4a868b0a3414580e3079603ec77940a3867e028c0388f2a843f0f2c1dc821e851308f4876409b8122026c00841b983720d1414442c385be0dfc40183bb0fd90a2616183b3072a0e641dc8e7305110b0e161806d00be0a1c146828b07160d3c322862f06421c0413b86ea87170c8438442c385be0b0c401870907161142161c2df05861c4c234838b0f8511a616f84598e92012c0ba877085870b0c228c423009611443d7873302ea1d82228c28708861c6c39c86570b560d02221c28705161142211c28705160f0e37584510e010b0e143828b07161bac38084a9061618b432182c28717025421e437f876a0edc3f1436d94021e62144c2df10060a243c54321808e0042147c3bd08dd0a26143828d05160ef4290828e837306e416f86e3077211a210fc28d0516038c07e8ef28373087c0dc87e3076e11a213bc4a9061508de29b8458843f06e416f880283730b7c13b821f0e2608dc16f87ed077a0db41d283a9037211bc3c541b99e8e0a1c14682490556110c144863f069e017c0dc8229045e411c1904289879e0d6414682890c92148c1b183c3017e14921b6c3bd05be0a1c146828b0e9212a41b6878b2016017c1a7859d061508de1bf838b08460ef41e78287051a148c11b863f069e02e4689442386b211c21c5c28715750dfe1de83cf06b20dfc1e18287051a0a2405f80c508460d8a1bfc3cf050e0a3429182370c7e14ca10fc359050e087c1c5837f15750e2e10f835905be151c1c58ac706ff0dfc1e14547843e0ed41e782890a4a0dfc1f38287051a0a2432f86610c9219041b1853381760d3a1bfc3b5050e0a3414480bf018a108c1bf4525957e0b84563421f876a087a238c2df07190f0e16f828705122c4c58583c3160d10f6132800d1e890f0e170838a87230b7c1c887c2875b198432082c2872f019423842df872e0ef421e82df08d20f0c1d64469843e086c2344523851a0a2c1e78600872f0b7c3ff8397068a1c221cbc143072e1ee222cc1f70ab910063568ff6875b050c386421f851a0a2414583cf043d0b7e21e82df02861c043f180e307590b7e16f843d07b210041e08f4507ee017c2be84590fa60c944034459850e0a3414583bb069e1914321862f0d3e0c2c2518ffb0e9d0b7e16f843d08020aac0a182870a2e15f45b18d1108b2201c1d687168a2f0f047f642df887a0f6420082870512145c322862907821f2c16f84751f9a1fca28bc7e3087a0f047a2805f0a270a1c14683bd069d0b0e143828d058510f61cb843c88b30a2c14383bf060e18b4313840100aa0a2422c44f387b20fea11bc28d051208da25ad0b904dd0e5e1c883970fc511c628f826e86f70dec2368f2488df0a1c1468d6108d714847864397872e11bc7ad439788de0e4438480e307820fcc235839688df11c4237838307221b7407c870900961d9c0ba873e88df0e44237447b8d323fea212c1bb084911c6129823d072211c40fc82750c12396c7fd873e88e31b741c1846f88d61ffa22cc47505bd11361c08f608803100422683910fed1006200804b08b20e047ad4459889a11ac3b58aff0ffd1006226840104a611641c084690e1911ae1298468884b15242124469851a0a2429b8fe1079e171a22cc44d08023d6c1c88708883b16d420e4453863618d211bc2370c960d8a226c401050e0a2c22686eb0e020efc228cffb09521a84317830a889b050c21ec287051a1ee439383bd0486146c78686508847192c320834e84ef0f44071828d051614cc13b441d8d563f8220cc23d0d4d09de3258276882707e47424087850e0a3414583bd0a36021a205c60120bd))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf0c465454f905a19e429c86ad0b2e3fc441b434584e2002c2a78271052617b44088345102d17b62f685088a9f09c4005854f001e03ec30f462b879222bc2fd851b1171187e12e83c90c3e3fec34c8e53068215dc29c88e88c3f0edc45b88af0ae70c640e0454f852609c2284c8350d761992222c319103d05761e487f50ae50146028850081df198472d85591f422362007c0ef04e2003c4e383c707720f9c19d865f0cc2268472b8e531cb6195481b8ff70ab201dc29686ed1325003e077815d015209741dc800f067628f20aec27101de09741dc815d001e242a0aec25d0772064c4478e630a9e420c0ae8a3d0cc214b403b8e5b0dda156450540ef894203bc222827080a3220c028444586320edc1bd80a9067625421bdc8b7106a153c33084451cb63e8435442a58d6e3e8447440ef84e20dec07782a5048e14241ef8b588a13234c30088cc87db3fec45f42a586f609c41ef86330c5603bc1bd82a5104e180441042a5876e0fac32f8e53054a1422077c0ef06f618ac07683b70c3e195c1f6862c8c5709c41bd826107be1642077c37b01de09c2222c95100a620d2077c3cb076e0fa432f8e5704b603bc03b8ee30cc2396c72980ed054a3fdc296862b1cc63a8c22286ed142d0dee138837b0d8e1a9a32ace5b01523e8432a46a78d863e84362437b87d6197c729827106f61b1c26d83b7079209741a0857909721b2435f86a71d66121485a900909f51afe1388e5104ca1afa364c3eb0cbe394c1a086611cb61b1c1db80a91f421ada363c3cb076e133c1f446c5876e028c0e088c28d870fac3308e5b0016195235fc1c111d11ade75188da8d5315644a046a79a5e058c679466d9ff620f21bdc3df06f51116222862c8c570edc30f862b0d6e197c335c3c70aa9193625e88ca8a1314241a0862d91a6014c4d5462b9ca6187c1a086b68c3f204c42483ed10a10ca6489832911fd0eb612e83ac8aab0edc3e2452789da18b205ac0b50a4d10961ac84248a9f03ec336442f84ce155200dc42f003511861e98460897707d44c843dd84a2153a15bc0fb09750a7e16e864c851b0b4c71d427184e20f7414f828d01fe03f440e428d853e0f74138828d138e223c485824f07960ada146c29f07ba09c41e3861f051a09441e382b787720ada146c3c7108e0a34771461f903a23241dc824f056d0a7e13883dd053e0c647f5858b81fe03f440f45099236014c52643dd84e20f7431580ff015221a4051819b10b10ade11e82b687bb09c414f83190c5603fc30f884884e30a7c138844107ba0a7a1a2c3451ff50f7605483dd06322894051819b13e90f76513819b0d5109c614f83dd077214244d788f514ce09c43364509863223dc28489b087bb0a7c1dc858b135e299c1e383dc8b170c642c54441888203ec47a831911ed162e054866a888321dc18c8878853f11047f5829f08820f244d7858b125912d614c8396853f0a7c2208fea853f1a9c220829f076e23d40c98a66853f0f2422083e90cbe420435f429d853e0a7425a46bf88821a9c1e483e90cbe394c1a088f68d7b3fec4a545c384b6170a35cc8770b1620ba30fc24f0c3d1ade152889e8d6b08ec87646a9814627da353c4410c570f7c2c180a30c55187e0ba83ad1069110622080fd01fe187c409881f078e20742b888208c3f110407f83df0152028c0e982110b0612dc6d6851d0a3621722f1c8490c8e178a288cf8d1d5a178a051c0a30641110628880a90c3e03ec47b88c511ea0f1c1db84408c3f21dc42188790bda2062288c511144a0ee40e0451187920edc3fa83c90a22187a33ccfd5105919d625f8a768cd70cec51346659faa21aa331c51b11b919662038e9a8caf0cec4d146558ab22302329c53913cd192e0a290f31d7d19167518a0c8a4f149c5f9463f88063daa31ac62d1c161394709462d89c213ac706405189fe014426c43dd87ce2ce432f43939452289414c8a2286f70e4c694409981320f741bd8c6c8c5702a410881d31a19137670884dd1c310a3672b828c8c530bbc175c13905d5170e1e585c283a718ac0e986288c57074c0fc81f510a518a643281f713c5189e28e851b13f10df61d3837c8c4706240f1461f8af2187c2648fd51339053e0a7870f101e36c2288c25d219d09f613e83b0867b0cf4288461f9faa289a04ec09f0159024e04e80928c371484486460586463b92049c0930021180619383b70a36128c77f86a10d4618bc32383e5073a0c222fdc1f11b4917de15e82ea87ab0f547ea45f3835a35822f6c25b0759178e1e383191dc90f0e1e383c28ae30c642b8834083d307a435445df825605122ebc00700e9172645484bd1135171e81c88de8b7704d437345b58a3e158a1bfc1f300ca0dfa0d1c05f034516ae1da83b7153516a629c8a2a8b3b099c80045958a72295a2c8c57f1d6107061e48702811f023c03681c08b1f0ef41df8a9a8b1b1a64729834114e50c1e14c83068a47147428d8a18896b12d4291458b877211241f445898a7225522b3c2651d411596121828e8ac314e488a455784860f241474547894612944bb45338a7207c465d452587a63a22091c3411551021e0438122800b021c0024523810e1952289c0870cd51306043858a896b021c2c84475810e163a238c539149111be1a0897e88d311d42b04459878e226a228c1f70e45110e7d0833b1481) (ReplayFast.packedGroup 6 0x162e7fd850da1021a62189c85310b6215c42f82f3062e0c4a0a6c50d029a012c412908d0b150536286814d104a09942f68e5110c117b60a688251076143444a884f0a3a3ff434c8e53001640ec453414d909e20ec2868895029a21842e1cfa110e21aec7d5414d9076090c12d80e3029a14747fe86990bfa061c2c5c29310e1087611d821c8a1b2254286883b1ff61a640259081104915ee8098fdc8a1b143441d454f9ca60d0444e450d90fe05d4427437b8a7221a21a2c86b03de21e20d4c345035215fa1a2c1a9112a22ac251837b151e213c25f854e83530dec25981a91066225c2528177108e098c28686990cfe0d12286ce53112e012c2c5881c83530dec25981a9107a19b425486991cae394c0a18827206e3eac7fb807710e614b437688a5096e14320d4c4b3028615ec0d48ffb0d32394c0bb85ed102506a625183bf102220a40d486ab1cb615a42c8c51b106d15ee283805f0286091c25183bf04c63ce40f2857b1ff61a64729858b0526394440b8fdb1029162e44684e71a5915ee0a1881105264234416454f9a923d246a6437b8af6153c43b882f1ff61a64729882f06f6206402581771085153e2bd854f02f620ca2a7c17b047a240434c81791ca641dc2a79081102115ee44b8881107a19b434c817510a2012c84088268a9f012c4244443a102207a220c04b1099100629e872287c30ee432e8401088203ec07f854f11ea25742218e8f07c1153e2a7855584ca39422a7c0ff01f60f244868d631f42239a221c04b0a9d110620080ff001e110485586611cb6110c1f0895c8887003c7d081fa8883110c5354401880203ec07f8555088227d446c82650a6e3a8449f81e504860a8c5064555801e283c487804b0ab22a640d689ca8a9f26bc1a08a668803003c07f84012156197c72986611cb60f247f08213051e1912200c3c90802283a13fc24504fd142603f8f9a85fb0bf42ff44a187be1faa152c3190b8503fe152800f01fe09b41ef850888a314dc20444178a9a425403a43af809626c2188c319082d0ade1308590854b003c15b82a501f60ebc18883c900961144222c9b120c21112228c353069e24b2220c53708a10c4600782b701f60a941d780fb0a6e23dc220831111f10ebe47d804b079226d45398353876e0e62152c2b7048e03ec00783df054a3ce40f2804b075e0a4c2a480b1071a18ac29b824319a20a8c1a943af81f622ec1a78916854b0ebc15284a104ca3a840f283c5076e14dc2a786ab0d5a1ac472d85970c8e3fec7f883e5063225f22a7c489207624ac1a789a28943099475081e51f4214dc22884a120761aac3568e5b0b2e3fec7f88942894326541a78928854b1284152435380fe23aa152c3c5076e03ec1a986b10c8e0f9418c86ab1cb60a946b1891486a712241a944a184c23a840f28fa101f6128435586ad1cb6165c2ac85371fe22372250c5372076114446043af85260edc1e483af0d561ac472d86470942140e18c83e489433fec4bf43af9faa0eba222cffb12bd0ade00783df088a142402583b7079212841f3865f0cc2394c72d83b709120adc1498ffb115d12861e4857b0cc2396c2818fa1094111161ef800f088a14262c187ea888b0edc00782930a921112281c549006e3fec2c444a19ff615644a241fb8a9207ea15bc25f056d11161e4833b07ce197c72981fb075f269c1a08a4886a740ec461400f875e0d4c02988771fd60d4c02983af10ee003c07e804b10390ebe32e805306a6003c1d780fb009623d21f0c2430ca229a21d7c00f0096014c1a988f50796014c1a990810cbe0ebc534405386a6014c419824311220db4149886880a7003c025844501f6014c1f083530bf62432222c00f00960d4c25083b9217e1112250c3531f420ee41e490bf07ce236433b8660888b0cec47340ef84860db2029c00f00960d4c029881d079620cc12188910e3a3b92029c35300a603ec1dc83c9088a03bc1f2405386a60fac33082931cb60ee42228053129e416c51f44458382239a17dc4990cca0bea1a9c3530096003a1f4c34f0b150d4e2818353079220442228a0486f7397c43c435386a603f4281837b105e3fec35186470cad0dee281837b06320a4c284437b801e098c1e585031d4207941498a050a9d0a26144882c86a712841bd8503076e0d4c18c883486a7097c1e583e91f8e19843338e5b0c1e0d4c35c437b801e140c250826307960edc75081e50a9e3e84415837b0ab23ab42aa4633895222fa2b2c41b02f622ba281c56501fe140c31945658a06159432bc3b707920f9c22083e48a0719742b285030cad19960a981728caf198472d8ffb116112d625a8e99072d195614c8fa88c670f242bd45658aca0f241db82930c660f9418c862b1ff61a647298fd511d118ce3308e5b1ff618aa2b2c00f04c63a8414982090c6603ec1e583b700a627ac2b289388c6703ec1e583b7080115ee1db83e6868b394442c4271838a3a8a007c00f068a09c442380fb1192028c0548993134207a44e442718af6002c138457b8af60d14419889104861944316c6991ca60d04447457b868a003c07d857b121517ee28d85fb0526239a2bdc0fb06821aac72d88b50af6146c48645ed9cbe21221a2c34504e2002c2f688291ff61a647298fd50526210230fd03501e517b600780fb04e20d141e488cd0a3617ec4618fa11182)) (q (ReplayFast.packedGroup 6 0x15ce4d7892d069e26c229ecfeb02ba14f21a9c64104ad09de13b857284f7138413d427782ba0d4c1f0881307be3e840078841109a09dc1c680b10a920214668435382ba0d4a29ec8c5079614f21a9c00f06a60f844268813108e03f412883b70a8114f64d99093051d05760ae853d00ba170e4ca8929069e264a29ec15d0b8614f42b9c3e1107d14f67d083e1108e0ee4424857310810d4e1f0884282d325247fd8a1082bb05a40ae808f84ca091c047832082bb14f40ae83c913ea0d4c4fb41698b8614f400583e110b2217c12e81688b8714f40ae83e110a916e61dc85408a7b017429e45a9899219d22ccc5370b51155635e8a248a7b05742aa83e110ee20bc1a78878861707c47e9415d861605744c983b70a7a0f241c88997132a0e2e1c5834a8a7b0574185865d107d0eb60f7853c82bb0c2c1d68599072213240ba8945127e14dc1db815c8b33282c1c8824f142a0a244a043ad86160f8442c83ad10b50c2e185805d001e0f84426884710960d2c2f186b08b2305d44bf434584da07e41a2455d8a92153c01b415d86320572185c05d061510961008097008e10922a7c5370b290c2e1f0800f08b20c2c3558e5b213111661e2845880bb0174739453d8a7a426a2a0d0ab211e197a289c5410912073c65341a18342044c5c2814885870b0c06d43658a3a1574345868d0c92396c1b244c78986131c289410384ce040a052c269014914361de826e8a13305c68280c518f912ee6e98c3c893f286c6d64229893e073c0464111870a17da02ec095074e0e9407b8229008e0c84088805c893f0f3c2844193936e23f40c98a7488a7114c06580c117bd114e60c80bf196d093637f8576842b085474341ed849a03e40f6409d8a5a027220fc1f9083d0a167d382851cf1110629b85b92075109608880da87ef09cc6d4437b8136036a192c2731b4d0c4e18d8fa882cb097c174414d897a2eca082c51d04820752053c3cd0b3101460a68105014e15f428b8105029a029c2be83f9071e087c2428050814f053408280a70286225c4528827113e0eec41e866d048612a434c8bb31ca612e42648ff707c62144296816510e5029e0a6810502860dec0828313014e128c25983bf07ee0f0401f82ab00aa0c9424f43f7904222641fb88368817122472a8e78862705340828143029a0414189889706f720cc40e888f1cbe1aac72d824306f50c4e283805f09660c4a1fbc4bd1a790c4e1fb88a90626209a1fbc3bf09460fdc41c85c91a7a208a1fbc3bf079e14dc18980451022207c410861504860bcc25e8ba704dd0dee328889086270efc12f89c105121aac41b8641035105a683f81688613097c144426f866e102a0a6c14d04de0412144c6bb1fc109be43b882f048612a4184887d05122064025884304ba09ba184c3bf078200fc43d88750a36194414c869f0d42190c31783068513097c43b887d04df20bc1218fe10d56396c1894169877e3fec751882a829b05340b488910096211c3168f8c82d3207444883d704a2223c7c686db0d3221a472b8e5306823f742bc88470a5a12e4133812902d1053608280a704de05320d6c1ad1ff509be025826f061220a41e98ffb0d32394c7ee83e3051209da184c04b04de0d043558e5b047a0c4a137c37b109105361e083f7047a0c4c34c869f0d42190c3178425007e01541378835029a20da137c3bf0952114c13788210882207a137c3c11ca60efc4468fab097209bc1798317061109be44c886b0a360a64133812904de05cc02f8eee88a721244258441862e1952212ce531cae094c7f08823109a0f5c7fb888d1f5614b425c886f04ce04a40b9822f0c3d0fde11e83130d32394c1a0837b82ea20d2189c3bf1ff616442b6430b86823dc47ee4307869a0e8418542fd85e612f4229425781c60f4419b82fc8353146c73e414d87760bcc18b8306820b0414189814d020a227441d8895035221c435d83e2835302a47d088a710c214748308ffc820b209444a814d1076090c07185c310c214747fe86990d3e1a9472b8e530be20414438825703d6061c7fc8602820b09842d78203044604120a6c895107606a40a683138096213a0a6c4a9029a21fa0d4c87f104a225441d84a9047a0efc2b786991ca605d442781a91f5621c20d4c3bf0ade1a647298e5704ce04a45d98ff7097214b40b4c173045e40d4119414d877e08f42b7854f0d3103c612880e3030e12ea053c0a7029a06a410f80f1108e15f40a18eb1111e2074130837b20b103c62be816901e20f040a183f7102e0f64212882284ef14dc42640f18d2208240b4825f07ae15f41e083f707b2014424283bf01e2171434b831282d315f40b440a7829a029c13b804b103a21dc448850d1f1909de13b882f009617b213bc441077e012c40883d70d9a09dc41582871059110602583c11ff61a64352860f0092107481c908110291076087900a843b0cdc20e40a7814e21dc4198175108d029e0a680a7077e08744218829047a12a4129856f0d321a94729860f1fc243b422082898152210210ec21d105e08f441785fb107202a40518289105a074c41580890c0d17ee21281b3105908760ba8ffb0d32394c1a08878814f0efc2fd88431052204c11e8253095208742b788410d9a1a6441f81ff0782402c0538071025a00422fdc5fb105e20448028f8d106d17ee0ba85ed9032) (ReplayFast.packedGroup 6 0xa3c4a141b98dae24fa0d1c003011e22d410588b880070a4400183cb06ad000e148833b06b2023c05b806f03460a947fd86a30d4a191c307866b03720e2425b89150a360d2c64e8bfb008216940014389813e23a20d1c2910676023c1c48ffb0d3e17c41c583990a3a0e7402a83851cda03740d188ea873b042c48a439986760e2c047829107123fec35186470d4218bc25483b7060a01541c2859b1cda037c06e81e500be3ebc474438b81260cea1c4c291011e01bc46e851111b50d2e19183ea854b3fec351864705490ca62358ffa860b0c8c1db82990c0a0e74182429180de023c19480fd079608ec1dc8291051e2832194c8d9121a0ca4290869f0b2e0d2c0fa856308e616f41b6c19b11cd0d5e07e8ffb0d46191c2db434b82ea2322148c25101fa0a4219dc33b011e01bc1a583570b561aca1abc06f011e0cec1a586b3076a0edc3c68a0c86970f241dc83e70cce183c22885c6867703f404783c900de0f7c1dc8583096e0cec1f2835706521a6434f8e530c860db41a5891c86db12a428d8bbd1c82220c63f85451c96142c19b88df082207d41038dac86af243446c8295121d0cee3308e5b06533fec344861b11b10c9e5888466863314846b08f0b06ad0c460378a5f0ada150429088e2854b236433588da85230f2c38c4283878e140a13fc46d18e509ee18c871484bb087450740fb81f628fa081c10312c109566b086991ca6122481d89a0811f0f24025827b04aa023c1dc89b314d20e64538425584f6012c1c883c904fe097412a8571011e29ca12ac25502b9097613d827f0096057412e907f1ac109fe025815d072209fc4e983c3139509fe025827f0622023c4d8427f8096023c4d7427b80960e441e4827b04fe0ee40ba897d073225d213fc3c913ae27444e490c1071509ee1c8827f04f6012c0ae83c9052a25fc2b8897684ff05d413dc04b02ba0e441e4829513a614444e54277840e25b212dc48913d509564e585f3153107560cd8a4e81f707ac200406f80de0ed41db80fb07c2224207dcd6b00df07540c580fb00de0f8412a881910220fa440e4255832a075402581a483ab01740ea420b8a2222da0eac1d5015a03ec121820b11ce0db4486420b81f608061a785fe83ab02b40c580fb116208f4301418b832a062c0d2804b031603ec7d0800f0c560f8412a418b841609140ca818b1e7205720c5c1670bd9040e1a78a7081ff1a3c86940fb80de062c07e80fb020620bc43b887b001e090c07f851b03a9040e037818b01fa0f2c0ca80ad04be040c15285370aee1aac3588e5b0b9639e42aa41038316040c100421d8d760e8a100c0ad00de03f425985fb0b321524100804514fa12944b042018966097c1e585990a9215dc02286ab1cb6155409585471501062e03780fb01da06541ef818b034a080412f800f071a18ac05885490a6e3344042882d051221a2100c26303fa133c13f418b81da0f7c2f6820b099e0a0a095c0850a2501be0ca806f054a0f141dc83e70cbe394c81d8276813b08340c48bd31fca0042039c65f0cc2394c72d8ffb11ce1224487406f80a60f7c0398053025609b404e833b07be161c2598d4900de02b41068d0d204e1ad42b2406f80a618243068e5b0c8e062c037838507d60ca419383ec83170ee485590b28257027419d805302ce096a04ec053013a040e1ef807380e608342b980e107121214148812b05621282056c2010a790276056809d0796014c1dc855707ce134410e81030cbd027604e80ad8796014c1dc83e70cbe198472b8e531cb6097c7e590370a5a01dc0568a5f0746106a04ec0530aae062c1dc8409013a08761288ee1043a08f413d418b80a60ee412f818b013a3f2a268c4d112c5040e0c482010205155e0b38052899f41c42c144a1870a31cc176433b80ba014a12ac255208a205a145c00f08b2224c41c828b11350bfe0078893069e20e2099c2670266188a09ac1350c45096e458855711f1095640e8ffb1021087619d8958842f128c5bb41fb85a637b2029c05306b212840fd83df1f42160a0fdc05306b207ea095c12b08fa051a029c0530c3e085a029c053042f003c1f08feb10f9069615285c302ba06941f082550b72096c071835907be0e341e283b91f4202c42a484cf10da21a44e0851b043a085c17f8d708b730f1441083b904ba3f8419b851b0d561ac43208e5b0c8e0d3477f8ee506062072267c085217509561dc825501fa21dc1a9c87b1382146c10b86ab06a61ac212ac81903c220820d2c1a51f420f8415285c302ba095426785c884ab205c12a85b88b930f142db45419242297c45c41a58b860a941f085c902ba15041dc81a48a83093c2a083b5104117262e183e102ba2064152825b10f60ed42a042a582ba0a942e485ed1f4218ae1f0883910de03bc450461f9f4216ac1f0833b10dd185624282ee8c0722bc1b688b88b930a942e4800e8bff22dc47480ef1229164608680de897f132425f891a854b17fc2e1815d0c06185430f80fd076e0a942c8461f82ea22ea30ac5ff0c06258c1a78a7281ff03fc43e46038bfe05744878a6b079603f411e828f153517fe00785fb80e6024c10680da8bef0f8443e45c384ee170a29ec07306f509de13b815d0a7a17b610585e380e63f2406d45c9841615ce039809301b5134626890aa8a7b057429e857301fa233446485111195))) (q (q (ReplayFast.packedGroup 6 0xc55543198006292a188c00313990c3600189dc860b000c4f042ff800626da15ec00315490ad60018aae854b000c52c429f80062272147c00312310a2e0018a8c8353000c54441698006270a069c00312dd01ce039828b096600d425b8d4480e7000c51083c1129205a443180d3143e0f641c183f50b022874147824300e5034e0b488630352034c148c9ff03c22872069c16910c6285c1238a8f01a6266c2f289f082d303e44ff825f142225240b486990512394c50f8ff7051f000c2968a210a0e14e44f88261051e0e0c1018416851f000c2798a208353000c51083c1051e238c2c08507152a017c50f825f03510a3e0018a210782287437d80470722282415582c1143e285c5088299056a0c5c6d8428b8a362872141c0f903cd09ee00b8427053d09761e0900a84b7271c025890a84af3f1474a8489134509560188f5e846f0b5c02a42198006251c6b0898684170f5c80742018a3a198a0eac4bb03aa380416c8dce83ab0b7486241c1800612dc24f41b98006298c0fa8a068327000c0c941a985d228720d2c38707f1068628784cd0a89066e1e880e30a19062e094908882bb3c2c0804137a08a15b2098d0df094a128c4ba408983d60222085c0032099041625284a312b903fe0018a7481df16a407740fd846e1a2c3468e530bde08642bb40ef937212f44d8408f8b961ac47f0406f80ae01d2029c46503bd003e2018c72800b07dc2204003800600140778053001e01bc047818b10bd023e0298003001e091c002819b0b5e21ba037c08f000a000c03780fd01de041442c40fd81fa0c2441540fd800600140778105011d014e07f800301fa014c00780050262042c42c41318006001407e8053011e04c4840847b105504c6001800501fa0a2c07e878c82171e3444940fd811e03f407fc08f0006001443b83b706a6042a047c003000a023c0ae856703ca000c002800f009604c407f82ff113503fe00280ef026e14dc28e80fe811f000c002808f02bb2084001800502ba01bc40a415d8006001440e83c3103d023e0258003011e0014098800f07be0e342c184b70a3a38aa09bc00f000a1164077883304f620d2098c08f02ba205206dc4bf01b6234a095c51b088d04461de83188217003c2fb410383ee16d2080c3bd035103ee1e78d9a81df0ee402840e18b862662047c1950349001605b83e080070014047806f1286000c500819b12a5023e00180ef01c20f2c1da8005011e280407d851f07aa253c294844f020a0c8c4aa809300a903ee00180ef000a03840378a01076a24fc49c812b038225141918093127903be00280ef01f625ec1e1898281f7000c0778247000a0f7c28f83d50afe034c300894e81df001403789490c0224fa070c005011e000c03788ad0482280430140db897e1932033c59101c100160028003011e019c50083b901b60f2c07d823f012614742ac869f0d4617c42cb864707ce0f9402a831d0646083c0778a3c81270e1404980dd036a044415e82b108fe0bba07dc0db000601bc50080fb0d32394c7fb8fd50ca60d3c4f440fb84863fec3288a0c81b7000c500808f00de036c100836c81df07ac0c381a080e704c4328406780060f7c020c57f06a90016001806f000a0edc03983cb1402019c1a78a0506120754071804105222922033c3cb076e3fec50286990d3e1a8c729864300ce09744f6406780ce096a039c003000a0edc0478a0100e60a0c2ff40db91ba03bc46a40678a36095a020cffb0d323d9419440058006023c037806709b62804002836d0082066c52040418772010407d406780de0f7c259806701b6283c54d8aa30a8e148425b84a681b7000c03780db02020a4c07d410180060f7c123857f151e034c12a40db877228445068a5f0d321a7c324864303523e9c02f89e7040a0dea033c00309660ee4136808f016e01bc46c8137122624344878521066e0c442528327078a1a7c08085290c8617341a685a30e4212dc62b404181c60cdc1e2851f04be270429b8fd10d561ab435880670c823aa4323834d1b360d84772808308c20cba002c9e711b228340958a0e8007000c0378005127625844ae83c312bd00160028003011e01bc1dc8041096e189c69c810b070a040c1e580da8207040c479410b800a000c02083b9011e06e406dc44907cd01060028003011e01bc47a89f514d20f2c11f828e800b000c047806f07be001425480410216189c25b83850416388471580db09f201b417780310021042e02a81039ff61a8431786a30c8e12a41828323140a0f2c47c404180de023c00183b9000a3fec34c869f0c8606e40858a05069e0b2405b84b70c4e01040818ffb0d3e190c351825714e50a461d08ffb0d4218bc25481eb068e3eba020c1b90772040447d88f90b9a0cdc2d1850b00822b42085c1b9214e0152002c3b90006023c03783df13ea042c02a800514d60e14534829101b6017c18c82971d55036e1c2809301b900160378003011e23d408589f5048629a41dc83cb0e2a156434f85970c861a64324851d01c61eac1378231066e017c0338061069a299c17c830d06c601dc04180db000a07943098ef70ac50a464fa851d14de12cc2c384a5096e3902085c9f50216299a105c4b30b0e12a425b86271c8106e61e283cb11f5068e16d83668007068c001806f0372082c1db86d0841701bc11e80fd0796) (ReplayFast.packedGroup 6 0xec2101c20304b50866235821921a63fec1de83e484b7099c7504191867a0644057425788c618420eec1dd09ba137c2718e34848b364c6cb82cf1825010e11d804304e907062c181c08473002c0258178846f0b4462541fb85ba07ea118c4d50b0a35320fec20101f2189a077c0db01f203ba0a7c1fd029e1c3c365422399322fdc05d8c6e8443038c55641fd829e07f416c82cb186107f661082d31b69077671e84eb1c6d066e6a88e1d1c7208dc6ed416586fa2a52098c07b042904ae09580f902622d541b18517150104ae09880f901e205941b18a8104ba29f402f80f906c6259c1e08ffb0d3e190c1b1803f025629920b2c2090afe3e8420d807b02ca14cc32c80f103e232c425982b1196a0c0c6564165821a141a098c0f107560c244c440f182ca244c12f80f1154604c453782bd0a0e017c1748a9e81e3077454f813114de066c12280f100a207f448983d71ac63d3c52241fd857a2a7c0988a6f01e2014487580a900ee085452241dd857a2a7c0cd813114de03c402881fd148a085403b807b21d6244a0cdc0f100a2066c0988a6f057a01dc875891300f60a4c522419b826229bc03982bd01e201440fb800b12260f5c283851d096e15346d28cb9040629120b2c131001629ba098c1311226012c4e7817512f504c654f80f100a203e4129841281e30af40788d8700e503c6078813101c62a8a098cd9f057903c653780f1200e244c54f83bd20f6280452240f1857a29bc0788a451a8e244c551850700be059454f40f19546061c098891303d603c2098c5510bf2193c7d38a9e81e30af42e090ea81c7068c07180f112422624025817513b503c6047808316ce01ca071c08f00c30184041805100e607d425983c1096e038c11883ad2136017c20d852d01d6026c1118221040e0772071c51d03ea2a7c4c4813101e2368c103841a8107361c028406187a2038c1a7823d00c239cc1d982bd056a09bc179831c80c308f41368587081201cc0fa851d056a070425b83370462426c1de8f8d00c2066c71585310a761a7c06b8643057a33841a682f705ea020c14e408f8452023c0f08920845309b42c0873b0347078415a40d184a615ea066c1f706c901e6032851f03e603e4128823907ae40e42d880cd0c12182c1bf80d10a6a01e42f78597002e069c08184330345073e132857f15c905e60e7844902f20caa0e7c17702f60bfa046c08d01a6002c0bd8366811b023400581cf02ee256a0e7c179011903ee328898481ef14dc238408d8016023402589b3011a012c0bd8932811b023402880f701f6073c054804b014610f40f4817b1251073e025817b126903ee0f080f784520f6c13480f70152012c4da89b100ee14dc07d81cf1d1908a6046804b1086136c4ce89b101de08a44da86690d5a165c22689ad03e214e4234421583e20852046c257009603b412d808d0722272a046c4bd0096351c4d0840d011a1ab4754851913760e1c7ad42579a8e012c12b800b133a10f60bd892a84af012c21e82570722274a12bc04b087a002c4d882591a8e095c230c6ab1cb62dfa21ec25905f910366a3804b1392269412c82fd13a10d961e7853706c9085629c82590a360c2c15182150d150eae03e89c1039e03ea047c251011e3fa21d4c51d0a36250a1b5c4a3094a22d2196c6331225016603e807f11e1002e0058058846b07142b4419388a6341a0aacc43017e33320a1c50902862fdc0638bcc828703240658c6e80b30a4c0a1843d008e06d402c4143812a0166025804702860e340a1810b0a92382400880591eee055424d8045080a103471482b11d7e3adc6ea8d851be20c0c165830f065901661328247032603dc02c810d046a0ea47a2419384ca091c1d283ab1d8e3d1204ec273025e02740c4c583096e11ac6a8412f80a203ce05b846101e602a40c981f903ca02dc23080f3015207dc1ab81891f6a09a403b8f7d209204bc2d6836a832707e41db8aa701fe14dc23f8ea90d5a0d0402582fe81e707e41c583d704be064c1e5832b20b61a6472b80f2832702dc0fc846103ee0d5c0c481e500ee03047ab819288ff39ec1e5447b887210fc280446d8a4e18d427384ef1c5d0d4e09f84fa85230b64236413584ce150c09a407388f6287c1a9807311c6050c148447b943a01cc47180a908fe11ec1a98143096e074c108851b1b5911fe1a9807311c6050c2c0447b943a11ec4ff835300e6238c6a389f107220eb450f447b80e6238c0a183528007000c4ea405180060142236c0031d2111ae0018a1a88cf000c80c44618006408a196c003065911660018a5488a3000c3ce444f800620ea224c003126d111e00188d0882f000c427440980062032199c00306650cc600183308803000c4d443f5800627ba1f6c00314850fae0018a3887d3000c51643e780062a4a1f2c00315390f86001891e87bf000c45143d5800629421e5c00314f50f2600189d8878f000c4c543c580062a5a1e1c00312450ee60018aa0876f000c53f43b580062ac21d1c003120d0e860018910873b000c4774399800623821c5c00311f90e26001892686f7000c43f436d800629b21b3c00314c50d8e0018a8286c3000c4a34357800627f21a9c00314410d3e00188aa8697000c4ab4347800622f219dc00313010cbe00189788657000c4b243298006263a193c003130d0c8e001832a863b)) (q (ReplayFast.packedGroup 6 0xb32165c2cb059b23e4164c2c912190b2e0f28a8f119a23741f0851d0882145c48e42c987c20f0448a8ffb0d32394c1a088cd07a6094c2bc84b90aee14b414483e3123a23ac1ec803f04ce04a42ce83fb00660bec117836f03c505760ae8650857b119c83742b9879e14dc068403d859200f215bc2c908ed0ad61648332854b0b2419842a185920a8214ec2c91ab50a6e1648efc85330b2415c429585923cc2148c2c90645010e16d804285170a6c021426f863e010a12cc3170085094616c8042849f0b5c02140398072010a126c2d5008509161698042846f0b440214231859e010a110c2cd0085086e1658042842f0b7402142139d7a31ca0b2c38302c907ee1df821683eb005c14841d783ae107c06d41ef82ee05ec4da414b87a60a3a04cc099072a0e7c2b6814b0d3107ae2eb804c839706ec2a4800b016e02c403d8fd70376152400580b7016215f4259807b0a7207c40e580451976082401a410185d2040428d83bd0426190c73441d586d60cb205ac10d016907260698d6909fd06c60d8903881d303a402141b981b601f40eb4007800e01320d6c1d505e2010a071c59901c616520d4c22114f906662778d3e8317310c69780c5191105660ac82c082d30e1c0248169066a42b485184fa82d313dc7af814e82b33d7c23c8eb681d309140748c0f05a636420a7c2ef03f6010a07ec47b0559034e176814f0085029e14c8042813b0cdc053409984b20932046c1f70a6e0f3c07e405584b207aa021c043011a01540058a5b14ba012c4ad81ad13590236046804314ba023404c804312b626b40d68a5a8133010c046895b0086296c025858b11e50236046809912e2002c484858b1515026604c83c10afa3ac47f68261031502660d4804306ce002c1d180550b16034a046c0990352010c1b3800b0746015404e809900860d9c7c7808c813b05a416f828a81330264046c08d001601540cc84db096606e204cc08d001601540cc83c11ce6014404c88ff013a396c0ac4099811a02641e08e7300a2002c02a85070332136c25981c91cb6056448188b30a3635140bb81af0d3a231a0acce63043605620e4cffb0ad2146c4b541b9896e37dc6a2409d813215a428d8a84811b010c52d819909b612cc52e808d063634b2046c4db0086023402a4099877a0efc5424043847a0264129823103f23a14542804312d5026604e81b9013208c4136881b0152056446b906b1109027604c809d04a608c40e4808310ae07d47428886839308c40fc86df083106e6118809904a606e44448413152106e611e8231039207844434099846202640dc8ebb0b66171429b8e5b1f1a2a420dccd9f0139026604e8d9f0132027412982310316351c48282891165026604e8231037202640c58d47120a07844814099952a0e0c1d3809911fd06e604e8d9f150e08c429b85b2813b02740f78158813b09b412781b90746094411b8169013a09ba11bc17501a506e611b804b084a06e40b4424f81a60154025817502d106e6127826d037209ba11bc23700aa094c136812f04df3a141f34237846209b411b80a3031108c602a823102b202a411b83db1a8e0f041c783f2846f0f140f083e6846307bc11885390a3a0c020f7c53903de08f415183e6846314e40f78237010608c211bc055016e0f0411880a3071e3cfa118c23d0546280a0f5c1f10a720c2c349868d072a0d42046c08d14c907261e7853703f203420acc159144607ac47281c910ce0944118869b1d0a28d2118c05503d7012c4cf81eb068228ca0f5c15914461aac72d8f8d14690566005805507d605642be8517031505665188a3b011a23941df84a3129a090c0ac8bb2839303b402a83eb1b3e062a0e1c2530085062e2a48e27006d04de133818a80071474120819503860bfc00181f5046210040e4839103d604dc186423181520c345538295079107262c18401042214e419c41c38016111c0768003048e0c441df907b0b5e1002001c44707ae147412082ff0b0607d40e48417038603e43048e891cb612e42b5849d09fa000a0e4c1c903d70ef41e441c9832a0bfc0fa907b0802061e10381c0829714e412c81eb030e394c2fa80890bfa15d40e4844702961f72114c51d00e5073e11e82430655068e29c83d4832f121427f85010096011c804864a810b068c0cb82a5010a0d3c0f482b4834701cc042834f0346073c1b180f90712028c1da82b5032e3f6415241cf834601cc042834f0256073a0d1c073034608a40e7c1cf071108a6042834f032e398c15241a386c6065c1528085069e2d3c3038e5307c60c72042c1a3010a0834039408584520214182836302ea0ca2042c197054a061c0424229841e068a042c1a303ca065c1528229076a3d340cb82a5010a012c1c4422988462bb41c48197054a0d8c36d82b48347211411483b503460d8a114c197054a08a41828aed071215cc0398fad1ac20ad2114c15f0006057c26a82290712401c1b1858507ee08c2114cc8d108a0d8c2c283f6832f09bc422819704de0d8c114838901f20d3c29e807303ea07020cbc2b7046e01cc137836303ea065a11bc26f0a7a08dc1a7426f856e09bc114c22906c509be1378207069d09be15b8363071203e411bc2b706c603cc114838904a23a1415a4229815208a41da41fba15e07ec11b8c2e84cb01f403f88e884b702fc5e6406f80de) (ReplayFast.packedGroup 6 0x20c21d8439086a1204241806b05b604cc090888b0b9e135c0d48483090210e4041813d087601ac0eb8039026610dc13b82db086a048444585cf09ae06c42ea86190462321405b801a836330746bd8db10e1602f40d88dc683d7008c0108ca883af10ec041843905b601ac09e8435090630f40d28d7f1c06222c2e784d70e1635a470241a59b8230f41188dde80730364099843b010601ac21c82db090610d4090888b0b9e135c01c8050824306946e24039827a020c21c8481090606a42418481010610e409e803903b21c2c0e58f5302be0494090845b0376075c16841d99af608c46be41d7880e1c2c74981cb8612371a0d4cc1d185a302c0d480bd0363057c7a941a9835230b46058f8b188506a611883090e1635f205bc083016e120c21a8133094606920d3c4e1031506966f182311881067e5f882311a3903ee6658d2d017e310205bc439086e12042418133016e082404340b78906029c07d80b682d3147413840fb8902081c02881ff03ca06a40398473015229f449080f9045206c205bc4810906029c52984350cb214e486f8044810f08a413b4083887210d42408483080603ec07880830606021a041c0fb0902120c21d8439086a10dc0998277016e01440918077033e05a41228d59010636420cfc20d00e60694600819f178a036460f41a5848a35646d9819f01b2320205bc483086a10e407d8481026600cc21d8407034a04f403b82fb024602dc12280c5017e32040868cbc816f02dc0788259010a300460d8c0702b600ac3408c1f184a0fc41f784990762306c60f802b08ba0e3c783835906d22f5c15d82d30c4a178401341a5890610dc21a843901f612040998277087601dc0918169048a032c6c841699802020c607414d88760502041c27302b606744b3808300e504ce24184031e49048e5f682451a1d044e167895c81f7120c1378439086a100c16f80879e4a01da041d0cb1ca101e6276807780ee086c1228c2280ef36dc1288c3280e30154030800b00f201dc0418fa10a92136c25982430a8e163c0228411039601c203cc97f12ee22ec66c81fa80ef015403084db096601dc14985490a8e01140bb856080ef0f0402a84db096601847a2805f00161a7410181e50a92090c2a38077008a14e417440778a92151c2c78523008a3e642088071829a2922030c06100e223ec12f805514d60bf4539407180aa01844b1804b03dd0186030805502f625fc230907680c301540bd897680ab021c03c806100aa01c403b812314f20854515407780e201540438fa1022501c61e08055201601c4182808700f2018403b832101f63e844b188fb14d629e412f83d7077a416c12184a90d322ecc72985770a5a04cc248825a81f703ec091c57d16a903ee47d807b14550156043807900c201540af80fb0b1a258c82d8a788227258c0d98a6b11f63fec1eb86991cae435a07dc0b707823d147f381ea80ab018403c808701f6044c4da89970afa091c032851f0502015413089a6822701840438079043e258c17689fb047e01940fb80551456416c34f85f10b2e069c2b1811308e604a40a240fb94f2087c4eb408780c207e411e80fb010e275c02582830595021e030812301f6148c11e81f904a63e3474282a30d321a7c07c852f0a6a14e472985970ac6021c02581b30ac1021e2968523096e02dc467841111be099c0328e6b022207640248129030a109c1cd891703c615e42618f55010e31da07dc23d02ea03ec34c8e5308dd048e182806104a605a40ba8049024505a611e81f9130a3a1415180f90b1206cc45d4123847a07e44eb8e85054603e42b081b3119d03b627f80d184aa034a03cc98d00f224940058a81009605d44ef4079955a263403080791502072c149841a80f30f5c07683c1047601e407c81f902fa01cc0688e8907ba106c80583050a5a01dc02f813303ad01860288169155a0ef404180731d461a6472984b70a422aa409183e313be106c0258a01124a2a042c080610d5d05a604181690a4612dc0da825700620e1c31441698106148c25b83c104ae1bec1c381a5205a05a40264257855609dc018825504ae0b12184c23104a23792182c3c10839076e76e8d5d03b50c061188cc485f70bec10d824518550bee61d82511b7d09de13b8de7188a08c46e442f5849e010c62242f19c16094462842ef849e010c62042ed93f6147c53c406181e20184254898c85d327b40ae89ea85bf1294251897285bb09446e842db80d6435400e8c1c84ef09dc6dd8245184d09de128827684b711145394105820a0b6c4b342238446096c06280b917b9096e12d8c6285b7129425480f0826b04d402642d9874a0e9c7a18378819b05e4042408d819a02e404640998a721474120809885af31241188dea83eb13b40fa42a588aa0c3c27382a485ab3a5c15642d39852086c61c42d19b9637a41188c4684ef30dc10d8c448343152c74e4137826e09dc0d08f5681c30b44538400380060382168c0a714cd0a9614a86210c7a0a92167c975059e014412981f905a224c402588b501f23a12168caff12e50b3e05b832f00a2020c49f82cf12ee2d9c4ba42cf9b3e0cba0c9c45303262fe40618c9a859b11ec74b42cb8592248445c890d1ff61a8431781fb12290b2645c83e105921a4416642c985960b3c1648b5511f10b3e16783e085970f8416582cf8afa)))) (q (q (q (ReplayFast.packedGroup 6 0x42e1c3800282070f6c00140ff8afa000a07ec3f9000503ce1f8800281db0f04001407180e2000a066cfbf0a7e00e2056cc5d09ce3122053c04b09a5028669b80c51899027e104858081273dfc0014085803a3a9a02ec135182900366ab8b1a8007024c006842300050036006809308cd003604984b300ba029c042800d07160db42c281cf077e03b471a40419aba034a001c0cd0082024c04281770006027a020c0a100ba0cac02081c905260d2a050c05d065600341a380411f420c9c098834a80bb09b40208093010a00340e0817902f60d1c07c8287014202b2020c0510126010404281790082029c2de805c80830144049804081db13945d940a7814e03b402e40a7814e04f404f40ed814e04a414980cc81bf125c0b940ad839e003419581e7068d029e23980a7015a037c0018093010a03b41df8177065d03b610481e50126119c23582348007082400140df815a033604980cc815b029c05680df03ca03b42278355040e0172076ca8f001a0d1c0e78283065502b6053813f003602b40498085094a037c6b9809318b636240af80ed090e118c0cb40ed804600e42cf84d7017a37e41728e2481bf024c2bf40ad886a024c7b684af092e156c2ce805c814f024c2598093108a11cc04984670b0e0af40f98d8918b60c94079836d06560efc7fd86a10c5e1a0c07f8093010a0c4c18d80170a5613c204fc0931089026680481448127003404c81ed0126027c04c81e900f63eac35885cb0465026604f805d0d3202640538e5306320d047c78400814f1a7c2cb86991ca6024c00681f11f5614e47f882ca8133024c04f869f0b2e190c34c8e5300ba136c04c888d1fee3eac29a852f08a20fb41fa81a302060e5c05384270ce6131c18c40a78b2e190c25a81028133003404c4093813e01740068051014e024c04cc39901320e72049c09f00ba029c10c86990d421a8c729862f0c62024a053c1670385024e04f8ff71f56042c0d1834b07da024c1de851b0952029c183409f8526027c0e780ad0d3219441e540ad813e00341c58e53111a07bc2c1809f001a0e2c729888d097213f427f8473093a02b4097804901be0d5c28e81c51de9037e124810f1ef2092a056c09f065600341c5825f06da03f414483b6813f09b400682530b0602b427f85010972127404f812f01be05f434c8e53111a052c2bc40df847a094c13a8e890c120e54814409f84da160c056805d013e03760768500815b09b406e80df04e60174056818681bf0374136805d015a062206ec0df04da04bc06e847304a6003402880f915f60f0a06ec0dd01be059425c81cb047a094c006828f07a615e43558e5b0ca20b2a0b2c26d0b06037406f8165025e11cc27e849d038a05f20b2c165039703e4028417d847a15bc78083bd02ca03e41ef4165801a072a06fc26d025e08f4129800d04ea181c72b820b1d0a0b2a06ec26d00ba027e06f809f070a037202ec1fb00ba05940be845907da0a241a5417d87ae102c1e3821d077105960be81c101260aac2c1816483f700341ce828f07c61aac72d81ed868e3fec1d041c3841a00342f141c1838202140bd800d068e0704042817b067608f472f86ab1cb6240419741c1879603fc1f483e30d56396c0e7865082fb05f40e0837a82fb08f40fd800d07a601440e180f9073a07b410e817c838701440fd83d3047a07b4028823d001a05f409781c283db00341a381ed069505f600683ed02fa0e820fdc0ff053e08f400681fa83e712cc2338da683d30d2c7fd83ec838300341f4838b00f608541e5419798b638641228df881fb024c06f405d83e6003600580fd00ba00340518211038103f602e800d0216152400585831c5901760068239010a01740058583032e03f20eec21b17b107261b081e9064d066e5f880c11825040603f807d020223aa09ac5d91a06030c64b4053840e006c02940df81be3e0c06f8227013e0724042800d03ba04cc792803108c604d4235819a83bb359415482ad059a07720e4c0df01fb03f40b2c1331f72072206fc0df07060594102858282cb037c1c190030b05014e1168053090d037e04f816501be081416c8a950b05059604f8e650476077c10281650b0508ee2a18f24845b006c74e4227815a12da099c2fb0265080e61d8deb05f6085c1548df483873fec10181c307d1080e352860f0d32395c8198eed071507ee07f831902fa0a3a0f9c25f04a60e2a0f7c0ff09920bfa050c1f306c10036134804703de107413580a1001907be00580a9012e12dc2c1846b071a38aa0e0c12f0381025e04b8207058506d61c3805081bb03740da80310c51076601880d281db42b407641d7a15a06b20e5c51b0595048630b829a81d7006c78a4009878208b4113800901d501de03b8120814b011c20e83a50149053685680d2824b04942478294816f006c24340838046169c3854039802a00f200dc01b010610ec21c8435086e1204241806b007205347328277024202dc0ce86950362138403990cb1ca216020cfc19f1a2106c60e58c4283530764605414d8036053201cc0830872120c01c8e6502670b5c6e640398036020c2408483007102de6c98d970462304a01cc43b00d610e421b84211b9a360c86e801d022e173c26b84371c3a10d470c843b00d6041c20184210d2a386c22b848b098214147928e1f1bd6439c32c401b827a) (ReplayFast.packedGroup 6 0x81431f802101c5005608582ab025e00240bc80148013034c06e8d69001213ea00ac10b055604bc86c8085002a0bea01ac10b025e0ff414b80d3011e01f414b820d0069023e047810b043601f409783fd013a13b4078825117de30440b3827314d20a2c0488c0303e617a44454091811e042c10d807d025e0ff404e84ed01e2059c1288bef182209cc535809117b202541c981bd0276302204ac10b043601f409783fd011e027414b84ed01e2059c1288bef182209cc5358091026e04ec4d78c0902c630d407582fa812329a40168095002223d40488285072502760858044811f042c03e83030089021600482fa80fb042c004824f04a20a5c0978c5321b20bea01ac12f021607b4085821b025e005486c8202803b007410d82511821007660782451b2100560058fb900160aa407580450042005410d824502463094245830f01d630942658c0708ca04f405b8c0f01fe09cc25b862704ed005615480eb008a00746dc81231836005470b8d58802b00540ad888b02fe174c6bc85eb030604f40f4401d855203ac022842b04a20c0c5f78c3501e203fc25b82770c4e09cc608835303e6300c255801d0cf619f430c8593054e147c08c4021801600842368d6901a6002c010846d09b60b52010c00b09b61a5405b8463055201e200cc03900d5002e050800b0216008400c810d01da00d4114808e806b13b456284e1189200d462140198216043c00580a10042003c028807d09da2b0c03581a7179201cc05384e1085a00640ad825505ce04f44458c2d183a302c2e785d508ba02140158ef90c320d2414a829905360bcc04e407d82160144087807c81a30c0c7a38bc4814f13ac2768c3e80e7304c08d8bf08043043c010800f9c2e047400790c8806b04c40534021806a02840058073021a023c27684eb00d600e4010802519920b94662408f8216043c03880e700a2002c04784b7020a16bc0ab80590a9e152466f407382160284028800b021e01cc068807d80e205f4047810480e701f4039806521bd01f606284ed09d601f403581a71a5600e409e825500460094678403582160284028800b021e00d406a80c5045213b403581a7007209540128d1c81ab014411480d189da01ac0d3803904aa00946424035821a00d411484ed09d601ac0ce8039004207ac658813d1991028608580a105c20b9c28084fb01fe432483a81bf21e60844096816f0362013201cc0151116174401c40a1821e121406884fa813f01f463c80cb18d501f606280c91a01016e17280a08017016c0da810d0016316c0bd8cda8017016c03e800b0b0101f608585d70022039c03e90110262136c08580ed021e095427b849900de2b345bd8b9d0c3a035203ec18709fa0624026816b02e23b1a02dc1b502fa016c2c08c5b191e03146a4405b82fa043c0858143044608440e88485037e13ec12a90c8801712dc0858051021e016c005809f0452080403e8143044609e42d780b080fb03cc098854d00e203ec03e8af900de139c24c8cd4813f351406280bf1916153466b4077804a0a9202dc4b718ae01dc11480f3026201140858c41159a13bc2738c5118aa0b9404f805b179a029e24c806e80ef01140da8bf7182e050c060810d17b9016e050807701ea017c62d8045021601440878c41159a04c40798223028600b40e6813d181a00ac1528c5508be13dc24c82c70762016c7838415014e064207ac2eb0089028603b8025002601140e3803d008a0144050810f018a009402f859f09ae088c0a18d2d162e04f41528cf71a8602f424c848d02be06ec7e4810301ea03b437e41c7808a042c17540779bde30cc022810b00a203146904045838e01141548076838f01140e38c33188208dc62841c7838e085c1228df2838f382c1268de2808b3ee402282ef05e105ee05f8d48808b01140bd82ab1bae43647e08dc505ba04bc103805082f701146118c51011710e41578ec8808b01141558c22808b082c0d28215008a085c1b980fa808b085c701821702f608541ac837106e63b3c0228ccb00d643547328021085236040e380270bb617747668f67022e179c0458195190e013c03a42158582085415f417b825e05ec160821588060aba105c2171b89081e6608d15017e308a102c2d304a209146de41fb834a0e3c07681c283e730cc0ad8c0283e337d410b8c3a834b0aac0d241ef936203e4465403b9bc630b46f2803b1af906960d68fb9034906c6081814502923c7c75f407980f206c427080768237031c5e44009801201440e283fd0966359427c80d2801312cc00480f309f2359408d80d300660ddc17141ed87fa034a08dc11b0011079e06280b917c100266b281e709f200244418f2483cf359431f81e71e4a00220f4c2731b21079e27c863f016d06960d281e7183e086c61741d583aa03e408241e7834a09141288db2839f0ad430b8fbe801300246e08db3046e373a004c0091bbe088470040098436093c6f640038012000a02ac05500050186030800283970c1400141b5836a000a0e4c3ff000507166cf800283873fb400141c18d82000a0d9c25d0005068e0d98002832f087c00141898e76000a01fc03f0005055e0ab8002830f1d04001417d8a0e000a0bdcec3000505e66c3800282ef3d8400141678d22000a0b2cf5b0005052e1ec800282630fbc001412f8706000a087c3810005)) (q (ReplayFast.packedGroup 6 0x2f40b6815f09aa310a00cc4331d5e3b34790829c801f0054010806d00f6003c00c804f808a034a00cc011021e04f409f810d00f21174084802d004a004400490d5007a004c2d0859f0376135c77c80b3017a0a6414a804f079a11d417c815101ca18dc0418314801f00840078015004a006409f806b21aa04f402f4019801e01b403d8c95018a31840108015004a00440a6800b199606ac00c407b8c520042009c0250026004203ccc75018a33ca02fc011195200e40418ccb1eda3332022c011215a029c005402180120084028403b890a0042010c00f0076032c0108c948077003c6588021821a027a007c00f00da02fc0618d008027169c246400f80424354009808d0022043c01a80bf002231ac0d5800e806b06d4008402180da02fc0108d2880673be426b845d0115008605d80bf002a31ac008810f004a00f42d08ecd1d5e0024010800b00ea1274856900900e2013c5878d1100d60d741ad8433019a041c14e83bb08ea0bdc0c04021802206540d781ab00d641cc08b84330862383c1738dc8802b30b40048d1d00a202fc0628cc5021a3212008c0150146069400480ed006600c400880d704f90056010809d016e18fc34a82ab002a01e40448581016e103c1049079010d005601a82ab002900d600480510556017a010c2ab01a6008407f84f905560054022803b00da00d4074813f0226056c0358095048a086c600406d8012014201dc2ab002a0024028803b027a017e0748035819603040638035021a2f1c03d809080770024028802109f20114155801509ee00ec01a8081018202fc074813f00be05540d480ab00d5017e1818085180202ac612403b8012014401084f9008a0aac00a810d00be03a409f806d0075017e004805103ca032c063805301a2050201dc2ab004213e427b806b00be00ea052c1cb03f9028e004814b01a9025660182511ab1022e0458126811b04fc0a7408b80fe0a62044c00903f501f6667808900fa331c1228be480fb0234044807d0116330a046c08919a6085c5f2408980fa330c04480fc80fb2f94128801703ea336c07e810f011a2f9414b8cd301a609ec03e408d85ca331c1468f6d19b902261738cd305c2331c6678be51e8e0ac4652843f0c3a13a466d407d9aba32aa036c2590009019e27584ed1a5501961af807080bf0acc26d84f709f2062c0298045027e04f403581a902b6439202ac16f1ce9010e05680590085012e1b980b0808715242a78be28013012c07e804300121602025c0430012160403e810b0043008415481328087010c0bc817d00da0364008802f1c65010e1078066800b00240288005031200240218095048e0a0413080b10a9203dc038826519c5010e0218005031203b40e180711fc61ac42e58fe903c20b2a021c005031203b447b81c300e20eac5384005800a03fc021805500be012c0f08fd9075627dc51380a511ed012e002804301fe012c02a405f8a3a0904046404b94e203e416481a300950156004808910f1010e0048051000a03fc0768071007e010c07f8a710a360ef402a89f7096e07dc032816905ea0442021c0f9047a07e402f82cb116e146c84d86510a5a14e434f817511d216fc321859703de158c094842f04ce236c0328e6b072e061402180cf03c5017e054804a800b017c002800900e20374044c1e11131017e0028253001208f402f8e850ca207e41a286990152110a02fc0050296017c4e88089059602a457e8a470a7200dc1ba8164811308f41298009113207e436f827480bf001411e8253001222640fc82750c0e017c84082ca80bf001411e8253001222640fc82750c0e02a452380890146284a002c0ff01da002443c805513ee147402f8a7301c600141d7405f93ee14740fb803f14e212dc1de80651a6205a4127811080ab03fc4af824301da136c0d98a7100be299c1de851b20b60574254869f0d420154321862f007e038418340e390f2415c47b40dd83f208f415c40d7867e0e3a06ac38f0349029e08681b2814307fc0a3409d8556034a04dc0ff0382037204bd00900163c740d6401d910631fc2a240098012042c0e28485003a06b412a866e803b00240858614801300240d24015803a067a004c10b025e0aac00490d9002a025c13b401582f2042c155812f0012436400a813309f2011470b806b02b60ea204bc179096d012e0fc804b047a025c4d185390546274204bc23d03f205d44a88539054625f204ac0ed01fe070a03dc21b1789016602c8a5700f6249201ac035197e0c045ed4035806a09141288cbc8123320c5e482311909023e5ef80c518c901ce05c8bce80a7027c039403583ba2f5a010c03503e200841228c52806b38446f5824d1891008611b81f0803b048c10d825117dd005600a808f02ce042c097805321b20aa401080350246007413985990a920812047c10b025e014c86c82a9004200540d080b7003a08142a98d6704ed021660382451af101f6085812f07f9014e085812f03da042c1554021802a042c01081491d9e04bc08581ec8043042c09790d9055200540108097006a048c04d8137009a04b40ef90d90552007413981670a2a09dc0bc86268043042c010809b00a5008608582ab002a04bc08580d30d0a051a00ac12f0216035c15580150042014c0f6402182160aac097820d03da0054107810b055604bc86c81a1016e) (ReplayFast.packedGroup 5 0x1400790ad0042005c017830f010633c2009c0330046012401780250abe01a401c80330abe00040118049098a42b401080170012014401780251a46326c67c801300fe01c201cc00900a2003c001801103720a9464940238066000401780230072000c026902f0083099c21a817302a612c201cc03b0065008e00080330022008c0da8039090a0004019855f001e009402084930326139c2ae40418066000401ec435095900e60008033005e000c0268039086a2a3c0cb82631d3e037c08f4039801200d60e582108067000485681d9005e072c04c402f8002004401781d7021e42b4020402f804a0024028802f027a04d2017c00900a200040018055004a004485682e5027a003c0108193002e0a3464980c319fd00960008003002200247e48025021e02c40948001005b00948568011021e000c7e4810d005a09547b680d2805b000c00480b104ce00ae0b982250125009600881c9005a008e00890ad06690006008800117e600ac011802519ea347c0e48d5c805700040158bf31a6e07d4689801100723d1c674402b9a520006000801100560b84007802f00ce0662017c011021e00cc2ae8001000600bc02a84b90022043c002809b0a9200dc2cc823d20aa079429240338002000c017805500220284005402f802206d4000802b008a0b84005810f08da13ec019802f039500ce007800300220204050805919260a9464d402b80020044005810f0006034c0ec825502b23ae4026846d006e10bc2a7400180220b94173800f0056000401081f51a8601dc6904021801e004468780771a2d0006007801117ee2fbc5f6802117f2137c152842b061e0a44000812080570044172800f05ce06d40018055006a00ac5fb8bef17da2fa421584ed056a073c31d863917ce3abc26b829b0542018c5e1810d027e2f4432d8bea805700440018055006a0b9400782e7036a043c004802b03ea343c677802509da0ad431c84d7006612343438c908057004417382e5005606d201ac01105ca003c17381b5004200d4015cd1519ee348402d8017005631bc01e810d0b3e00cc64c4035801e00441818d0f19de009401c8ce5027e33f43ac80c919220434634402197ee0c0c5f640198966002a001c103002203b40b28003008e0c8420e816106ee002a00ac45d00560492007c015001e30f200ac035001e312400a800f00322f6c027802118262b140088009026203cc5f880b9179207fc005806f029a10d424a8114809f07940cd8034804300440878bdb0a9201946234019803200d408680528033003c00a804f0022121409f813d18160024028801105ce0b6c035802b183a04345e480190bb6))) (q (q (ReplayFast.packedGroup 4 0x5602481ca8027004c00680490022043c00a8019002e0044242813d0081005e0248017002100660248011029a005e0e5800a802b099c75b8eb9042608bc2dd4013821a003413381d1005500360048013001a00140248017006a005200bc0090396074a00ac00900a200040018011002a043c17280b1001e064c00b80bf00ee32ba00bcbd509ce016200ac0b500b9004e01d800d800a0124004801309f613fc028814d06ee000400180110012075c052810f026203cc025806118e6103c6b3800d03ce0ec4080834300ae319a009c0110392000c00480b100a200040098043017e01f2009c581000b004c54780ff00220124076841d007e001404b86290bbe31ca009ca8f01fe012400880ed027200fc19a80058022107400c40018002007400b815f00260014001801100122fc45fc8bf50abe2fbc18782a5002a00a45f48eb517a10006009800104aa3db40a6401d800211cc0a6800517e211cc0008011003a0b840eb401d8026357413f803718e6112c2778005000200445f48bed084e0adc33884d7005a009c5e84017800a00040088bf1002e00c400f8bef054a2fe426290ad03b1005e001804c8027072400840058022072401980250002157c0118049098a01c400e8037000a348c1af8c9a800b00cc2af8011002600040118049098a) (ReplayFast.packedGroup 3 0x140268031000e053c008814d001606d47e48e750002114c00981ab0289001e0078003000a001c004817d00ea003c104800c8027023c05f8072801f00240288011090a000c002800101de000c0028fc9000207542598c55017e3352006c003000a3f240048011090a01440c98e7502820134018800f0002036c70b84e7025500160018011001201240068267000a004c0878015021a02bc0c681db0032006c23e81290b3a0504112822b1c2e063c0db4015800a0034843859c8027004c002800d0012421c05a8050802716740064005801a004400a81290b3a054c0029009013206fc01e4005800a004c008901102ed)) (q (ReplayFast.packedGroup 2 0xc00380050396012426a4007800612ca002c001002203b401f8255001618a2001c001000613d427b8001002203b401f8255029e034c00582b10396100c202804909b1000e000801101da00fc12a803b029a1402000c009000600140268031000e053c008814d001606d423684fb000204ac06d40098006) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27067 : (runProg 6 (evenMask 217) (s27067,get4 s27067 0) p27067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [12] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h62 h63 h64 h68 h72 h78 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R (R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88) u104 104)
  have u70 := (R (R (R (R u72 (R Z405 u68 68) 72) u80 80) u88 88) u104 104)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u69 := (R u71 (R u70 (R u65 Z221 65) 70) 71)
  have u6 := (R u70 Z247 70)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u7 := (R u71 Z300 71)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s27067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4652 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1442,(R Z5609 u103 103),Z1442,Z1442⟩,⟨(R u49 Z2505 49),(R Z6796 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3595,(R (R Z7797 u44 44) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z528,Z5008,Z528,Z528⟩,⟨(R (R Z1656 u80 80) u88 88),Z5739,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u84 Z2667 84),Z7248,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3825⟩,⟨⟨(R (R Z798 u8 8) u14 14),(R Z5269 u103 103),(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨Z1930,(R Z6292 u64 64),Z1930,Z1930⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7436 u80 80) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩,(R Z4219 u102 102)⟩,⟨⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R (R Z5483 u86 86) u103 103),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z2273,Z6596,Z2273,Z2273⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7607 u104 104),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,(R Z4436 u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4930 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1484 93),Z5643,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2522,(R Z6842 u68 68),Z2522,Z2522⟩,⟨Z3645,(R Z7824 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z550,(R Z5036 u106 106),Z550,Z550⟩,⟨Z1733,(R Z5802 u102 102),Z1733,Z1733⟩,⟨(R u62 Z2743 62),(R (R Z7306 u64 64) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3877⟩,⟨⟨(R Z957 u20 20),(R Z5294 u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z2038,(R (R Z6348 u64 64) u80 80),Z2038,Z2038⟩,⟨(R u62 Z2965 62),(R Z7456 u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩,(R Z4322 u86 86)⟩,⟨⟨Z1329,(R Z5523 u102 102),Z1329,Z1329⟩,⟨(R u45 Z2306 45),Z6664,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3352,Z7723,Z3352,Z3352⟩,Z4496⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4967,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5674 u102 102),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2555 113),(R (R Z6858 u68 68) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3708,(R Z7847 u64 64),Z3708,Z3708⟩⟩,⟨⟨Z571,Z5222,Z571,Z571⟩,⟨(R Z1813 u103 103),(R Z5996 u68 68),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2797,Z7357,Z2797,Z2797⟩,(R Z4064 u86 86)⟩,⟨⟨(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R Z5435 u86 86) u103 103),(R (R u84 (R Z1036 u68 68) 84) u88 88),(R (R u84 (R Z1036 u68 68) 84) u88 88)⟩,⟨(R u109 Z2128 109),(R Z6424 u44 44),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z3018 63),(R Z7477 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩,(R (R Z4344 u86 86) u106 106)⟩,⟨⟨Z1370,Z5545,Z1370,Z1370⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6712 u64 64),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3437,(R (R Z7741 u44 44) u104 104),Z3437,Z3437⟩,Z4534⟩⟩,⟨⟨⟨Z469,Z4986,Z469,Z469⟩,⟨(R u93 Z1580 93),Z5711,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2603 113),(R Z7180 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3759⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z5242,(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨Z1846,Z6212,Z1846,Z1846⟩,⟨(R u24 Z2844 24),(R Z7396 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩,Z4102⟩,⟨⟨(R u24 Z1149 24),(R (R Z5457 u86 86) u106 106),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2210 u44 44),Z6536,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7540 u104 104),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,(R Z4387 u102 102)⟩,⟨⟨Z1411,Z5577,Z1411,Z1411⟩,⟨Z2444,(R Z6776 u68 68),Z2444,Z2444⟩,⟨Z3506,(R Z7770 u104 104),Z3506,Z3506⟩,(R (R Z4592 u102 102) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1450 84),Z5613,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u113 Z2509 113),(R Z6809 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3615,(R (R Z7801 u44 44) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z535,Z5015,Z535,Z535⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5756 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2681,(R Z7268 u104 104),Z2681,Z2681⟩,Z3854⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5273,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1948 u6 6),(R Z6312 u80 80),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R u113 Z2921 113),(R Z7441 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4227 u106 106)⟩,⟨⟨(R u93 Z1281 93),(R (R Z5490 u86 86) u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6612 u104 104),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3317,(R Z7626 u64 64),Z3317,Z3317⟩,Z4448⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4952 u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1489 93),(R Z5656 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2526 49),(R Z6846 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3656,(R Z7828 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z557,Z5043,Z557,Z557⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5824 u103 103),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u62 Z2754 62),(R Z7324 u104 104),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3881⟩,⟨⟨(R u84 Z967 84),(R Z5418 u86 86),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z2047,(R Z6369 u104 104),Z2047,Z2047⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7461 u44 44) u80 80) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,(R Z4328 u86 86)⟩,⟨⟨Z1336,Z5527,Z1336,Z1336⟩,⟨(R u109 Z2316 109),Z6676,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,(R Z7729 u64 64),Z3359,Z3359⟩,Z4516⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),(R Z4971 u103 103),(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5681 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2574,(R (R (R Z6862 u64 64) u68 68) u104 104),Z2574,Z2574⟩,⟨Z3716,(R Z7851 u64 64),Z3716,Z3716⟩⟩,⟨⟨Z579,(R Z5226 u102 102),Z579,Z579⟩,⟨Z1818,(R (R Z6004 u44 44) u68 68),Z1818,Z1818⟩,⟨(R u63 Z2807 63),(R Z7371 u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩,Z4078⟩,⟨⟨(R (R u84 (R Z1041 u68 68) 84) u88 88),(R Z5439 u86 86),(R (R u84 (R Z1041 u68 68) 84) u88 88),(R (R u84 (R Z1041 u68 68) 84) u88 88)⟩,⟨Z2154,Z6440,Z2154,Z2154⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7482 u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩,(R Z4351 u86 86)⟩,⟨⟨Z1382,(R (R Z5552 u102 102) u106 106),Z1382,Z1382⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6756 u68 68) u104 104),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3464,(R Z7745 u104 104),Z3464,Z3464⟩,(R Z4554 u102 102)⟩⟩,⟨⟨⟨(R Z480 u14 14),(R Z4993 u102 102),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u93 Z1591 93),(R (R Z5718 u102 102) u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2613 113),(R Z7192 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3765⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z5250 u103 103),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1865 u104 104),(R Z6236 u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2852,(R (R Z7404 u44 44) u80 80),Z2852,Z2852⟩,(R Z4194 u86 86)⟩,⟨⟨(R u71 Z1186 71),(R (R Z5464 u86 86) u102 102),(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z2218,Z6548,Z2218,Z2218⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7544 u104 104),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,Z4398⟩,⟨⟨Z1416,(R Z5590 u103 103),Z1416,Z1416⟩,⟨(R Z2459 u64 64),(R (R Z6780 u68 68) u80 80),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3546,(R Z7774 u104 104),Z3546,Z3546⟩,(R Z4600 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4922 u86 86),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z1462 u124 124),(R Z5621 u102 102),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u113 Z2513 113),(R Z6830 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3620,(R (R Z7807 u64 64) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z541,(R (R Z5022 u102 102) u106 106),Z541,Z541⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5768 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2705 u61 61),(R Z7297 u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3861⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5280 u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1989,(R (R Z6320 u80 80) u104 104),Z1989,Z1989⟩,⟨Z2942,(R (R Z7445 u80 80) u104 104),Z2942,Z2942⟩,Z4234⟩,⟨⟨(R u93 Z1299 93),Z5511,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2293 u124 124),(R (R Z6628 u64 64) u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3325,Z7688,Z3325,Z3325⟩,Z4476⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4956 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1495 93),(R Z5663 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),(R Z6850 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3677,Z7834,Z3677,Z3677⟩⟩,⟨⟨Z561,(R Z5211 u86 86),Z561,Z561⟩,⟨(R (R (R Z1763 u66 66) u102 102) u106 106),Z5853,(R (R (R Z1763 u66 66) u102 102) u106 106),(R (R (R Z1763 u66 66) u102 102) u106 106)⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z7345 u104 104),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,Z3885⟩,⟨⟨(R u84 Z972 84),(R (R Z5422 u86 86) u102 102),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z2055 u8 8),Z6388,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u60 Z3002 60),(R (R Z7465 u80 80) u104 104),(R u60 Z3002 60),(R u60 Z3002 60)⟩,(R (R Z4334 u86 86) u102 102)⟩,⟨⟨Z1353,(R Z5534 u103 103),Z1353,Z1353⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6688 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3366,(R Z7733 u104 104),Z3366,Z3366⟩,(R Z4520 u102 102)⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4975,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1556 29),(R Z5688 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2578 49),(R Z6869 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3733⟩,⟨⟨(R Z591 u44 44),Z5230,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1824,(R Z6017 u68 68),Z1824,Z1824⟩,⟨(R Z2835 u127 127),(R Z7381 u44 44),(R Z2835 u127 127),(R Z2835 u127 127)⟩,Z4084⟩,⟨⟨(R u29 Z1056 29),(R (R Z5446 u86 86) u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z2159 u44 44),Z6500,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3054 60),(R (R Z7487 u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R Z4356 u86 86)⟩,⟨⟨Z1394,(R (R Z5559 u103 103) u106 106),Z1394,Z1394⟩,⟨(R u45 Z2395 45),(R (R Z6764 u68 68) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3489,(R Z7749 u44 44),Z3489,Z3489⟩,(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u78 Z491 78),Z4997,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u24 Z1620 24),(R (R Z5725 u103 103) u106 106),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2617 113),(R Z7200 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3793⟩,⟨⟨(R Z748 u7 7),Z5254,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R (R Z1870 u68 68) u104 104),Z6256,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R Z2861 u64 64),(R Z7414 u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z4202⟩,⟨⟨(R u71 Z1194 71),(R Z5469 u86 86),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2223,Z6564,Z2223,Z2223⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7559,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩,Z4403⟩,⟨⟨(R u60 Z1423 60),Z5594,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2473,(R (R (R Z6785 u68 68) u80 80) u104 104),Z2473,Z2473⟩,⟨Z3566,(R Z7780 u44 44),Z3566,Z3566⟩,(R Z4606 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4926,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1473 29),(R Z5632 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2517 113),(R Z6835 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3639,(R (R Z7811 u64 64) u104 104),Z3639,Z3639⟩⟩,⟨⟨Z545,(R (R Z5029 u103 103) u106 106),Z545,Z545⟩,⟨Z1723,(R (R Z5790 u102 102) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2719 113),(R Z7302 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3873⟩,⟨⟨Z908,(R Z5287 u103 103),Z908,Z908⟩,⟨Z2032,(R Z6336 u80 80),Z2032,Z2032⟩,⟨Z2956,(R Z7451 u80 80),Z2956,Z2956⟩,(R Z4314 u86 86)⟩,⟨⟨Z1316,Z5516,Z1316,Z1316⟩,⟨(R u45 Z2301 45),(R Z6644 u44 44),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3335,Z7702,Z3335,Z3335⟩,(R Z4487 u106 106)⟩⟩,⟨⟨⟨Z150,(R Z4960 u86 86),Z150,Z150⟩,⟨(R u29 Z1501 29),Z5667,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2551 113),(R Z6854 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3689,(R Z7841 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z566,(R (R Z5215 u86 86) u106 106),Z566,Z566⟩,⟨Z1789,(R Z5988 u68 68),Z1789,Z1789⟩,⟨Z2787,Z7350,Z2787,Z2787⟩,Z4055⟩,⟨⟨(R u84 Z1017 84),(R Z5431 u86 86),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u45 Z2089 45),Z6408,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R Z7471 u44 44) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩,(R (R Z4339 u86 86) u103 103)⟩,⟨⟨Z1358,Z5538,Z1358,Z1358⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6700 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3422,Z7737,Z3422,Z3422⟩,(R Z4527 u106 106)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z4982 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5698,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2589 49),(R Z6876 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3739⟩,⟨⟨Z607,(R Z5238 u102 102),Z607,Z607⟩,⟨Z1831,Z6180,Z1831,Z1831⟩,⟨(R (R Z2839 u103 103) u127 127),Z7390,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4091 u103 103)⟩,⟨⟨(R u24 Z1106 24),(R Z5450 u86 86),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2189,Z6520,Z2189,Z2189⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7522,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,Z4376⟩,⟨⟨Z1407,(R Z5567 u106 106),Z1407,Z1407⟩,⟨(R u109 Z2409 109),(R Z6770 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3498,Z7761,Z3498,Z3498⟩,Z4570⟩⟩,⟨⟨⟨Z517,(R Z5004 u103 103),Z517,Z517⟩,⟨Z1645,(R Z5732 u106 106),Z1645,Z1645⟩,⟨Z2660,(R Z7240 u104 104),Z2660,Z2660⟩,Z3803⟩,⟨⟨Z783,(R Z5261 u106 106),Z783,Z783⟩,⟨(R u45 Z1886 45),Z6276,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2877,(R Z7419 u80 80),Z2877,Z2877⟩,Z4210⟩,⟨⟨(R u24 Z1210 24),(R (R Z5476 u86 86) u102 102),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2236,Z6580,Z2236,Z2236⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7588,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,Z4426⟩,⟨⟨(R u60 Z1432 60),(R Z5601 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z6789 u68 68) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3578,(R Z7790 u64 64),Z3578,Z3578⟩,(R (R Z4624 u103 103) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4655 u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1444 84),(R Z5610 u106 106),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u113 Z2506 113),(R Z6797 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3596,(R (R Z7798 u44 44) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z530,(R Z5012 u102 102),Z530,Z530⟩,⟨(R (R Z1657 u80 80) u88 88),Z5743,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u84 Z2670 84),(R Z7249 u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3829⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z5270 u106 106),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨Z1936,(R Z6296 u80 80),Z1936,Z1936⟩,⟨Z2893,(R (R Z7437 u44 44) u80 80),Z2893,Z2893⟩,(R Z4220 u102 102)⟩,⟨⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R (R Z5484 u86 86) u103 103),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨Z2275,(R Z6600 u64 64),Z2275,Z2275⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7611 u64 64) u104 104),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,(R Z4440 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4931,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1485 93),Z5653,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2523 49),(R Z6843 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3649,(R Z7825 u44 44),Z3649,Z3649⟩⟩,⟨⟨Z551,(R Z5037 u106 106),Z551,Z551⟩,⟨Z1735,(R Z5803 u102 102),Z1735,Z1735⟩,⟨(R u62 Z2748 62),(R Z7312 u104 104),(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z3878⟩,⟨⟨(R Z958 u20 20),Z5298,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z2041,Z6352,Z2041,Z2041⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7457 u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,(R Z4324 u86 86)⟩,⟨⟨Z1330,(R Z5524 u103 103),Z1330,Z1330⟩,⟨(R (R u45 Z2312 45) u61 61),Z6668,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3353,Z7724,Z3353,Z3353⟩,Z4498⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z4968,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5675 u102 102),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2556 113),(R (R Z6859 u68 68) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3710,(R Z7848 u64 64),Z3710,Z3710⟩⟩,⟨⟨Z573,Z5223,Z573,Z573⟩,⟨(R Z1814 u103 103),(R (R Z5997 u68 68) u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u63 Z2801 63),(R Z7361 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩,Z4066⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5436 u86 86) u106 106),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z2133 u106 106),Z6428,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3045,(R Z7479 u80 80),Z3045,Z3045⟩,(R Z4346 u86 86)⟩,⟨⟨Z1374,Z5546,Z1374,Z1374⟩,⟨Z2382,(R (R Z6749 u68 68) u80 80),Z2382,Z2382⟩,⟨Z3460,(R Z7742 u104 104),Z3460,Z3460⟩,Z4535⟩⟩,⟨⟨⟨Z474,Z4987,Z474,Z474⟩,⟨(R u93 Z1581 93),Z5712,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2604 113),Z7183,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3762⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5243,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1847,Z6216,Z1847,Z1847⟩,⟨Z2846,(R Z7397 u64 64),Z2846,Z2846⟩,Z4103⟩,⟨⟨(R u24 Z1155 24),(R Z5458 u86 86),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2211 u44 44),(R Z6537 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7541 u104 104),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,(R Z4390 u103 103)⟩,⟨⟨Z1412,Z5587,Z1412,Z1412⟩,⟨Z2450,(R Z6777 u68 68),Z2450,Z2450⟩,⟨Z3531,(R Z7771 u104 104),Z3531,Z3531⟩,(R (R Z4595 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4676,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1451,(R (R Z5617 u102 102) u103 103),Z1451,Z1451⟩,⟨(R u113 Z2510 113),(R (R Z6810 u68 68) u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3616,(R Z7803 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z536,Z5016,Z536,Z536⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5757 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),Z7284,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3858⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5277 u102 102) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1949 u6 6),(R Z6313 u80 80),(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u113 Z2927 113),(R Z7442 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4228 u106 106)⟩,⟨⟨(R u93 Z1286 93),(R Z5494 u86 86),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2290 u106 106),(R Z6616 u104 104),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3318,Z7628,Z3318,Z3318⟩,Z4451⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4953 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1490 93),Z5657,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2528 49),(R (R Z6847 u64 64) u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3671,(R (R Z7831 u44 44) u64 64),Z3671,Z3671⟩⟩,⟨⟨Z558,Z5047,Z558,Z558⟩,⟨(R (R (R Z1760 u66 66) u102 102) u106 106),(R Z5828 u103 103),(R (R (R Z1760 u66 66) u102 102) u106 106),(R (R (R Z1760 u66 66) u102 102) u106 106)⟩,⟨Z2757,(R Z7331 u64 64),Z2757,Z2757⟩,Z3882⟩,⟨⟨(R u84 Z969 84),(R Z5419 u86 86),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z2051,(R Z6376 u44 44),Z2051,Z2051⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R Z7462 u80 80) u104 104),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,(R Z4330 u86 86)⟩,⟨⟨Z1347,Z5528,Z1347,Z1347⟩,⟨(R u109 Z2320 109),Z6680,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3361,Z7730,Z3361,Z3361⟩,(R Z4517 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),(R Z4972 u106 106),(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨Z1553,(R Z5682 u103 103),Z1553,Z1553⟩,⟨Z2575,(R (R Z6863 u44 44) u68 68),Z2575,Z2575⟩,⟨Z3718,(R Z7852 u64 64),Z3718,Z3718⟩⟩,⟨⟨Z582,(R Z5227 u103 103),Z582,Z582⟩,⟨Z1819,(R Z6008 u68 68),Z1819,Z1819⟩,⟨Z2810,(R Z7372 u104 104),Z2810,Z2810⟩,Z4080⟩,⟨⟨Z1042,(R Z5443 u86 86),Z1042,Z1042⟩,⟨Z2156,Z6444,Z2156,Z2156⟩,⟨(R Z3049 u124 124),(R Z7484 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R Z4352 u86 86)⟩,⟨⟨Z1383,(R Z5553 u102 102),Z1383,Z1383⟩,⟨(R u45 Z2386 45),(R (R Z6757 u44 44) u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3465,(R Z7746 u104 104),Z3465,Z3465⟩,(R Z4555 u102 102)⟩⟩,⟨⟨⟨(R Z481 u14 14),(R Z4994 u103 103),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u93 Z1593 93),(R Z5719 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2614 113),(R (R Z7194 u80 80) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3767⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z5251 u106 106),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R (R Z1866 u68 68) u104 104),Z6240,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u24 Z2853 24),(R Z7408 u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩,(R Z4195 u86 86)⟩,⟨⟨(R u71 Z1190 71),(R (R Z5466 u86 86) u106 106),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨Z2219,Z6552,Z2219,Z2219⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7545 u64 64) u104 104),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,Z4399⟩,⟨⟨(R u60 Z1417 60),(R Z5591 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2460 u44 44) u64 64),(R (R Z6782 u68 68) u80 80),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3547,(R (R Z7775 u64 64) u104 104),Z3547,Z3547⟩,(R Z4602 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4923,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1468 29),(R (R Z5625 u103 103) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2514 113),(R (R Z6831 u68 68) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3632,(R Z7808 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z542,(R Z5023 u102 102),Z542,Z542⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5769 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7298 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3864⟩,⟨⟨Z883,(R Z5281 u102 102),Z883,Z883⟩,⟨(R Z1999 u7 7),(R (R Z6321 u44 44) u80 80),(R Z1999 u7 7),(R Z1999 u7 7)⟩,⟨Z2946,(R (R Z7446 u44 44) u80 80),Z2946,Z2946⟩,Z4235⟩,⟨⟨Z1304,(R Z5512 u102 102),Z1304,Z1304⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6632 u44 44),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3328,(R Z7689 u104 104),Z3328,Z3328⟩,(R Z4480 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4957 u86 86) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1497 93),(R Z5664 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2532 49),(R Z6851 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3682,Z7835,Z3682,Z3682⟩⟩,⟨⟨Z562,(R Z5212 u86 86),Z562,Z562⟩,⟨Z1765,(R Z5968 u68 68),Z1765,Z1765⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R Z7346 u44 44),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,Z3886⟩,⟨⟨Z979,(R (R Z5424 u86 86) u106 106),Z979,Z979⟩,⟨(R Z2056 u8 8),Z6392,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u60 Z3003 60),(R (R Z7466 u80 80) u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩,(R (R Z4335 u86 86) u102 102)⟩,⟨⟨Z1354,(R Z5535 u106 106),Z1354,Z1354⟩,⟨Z2329,Z6692,Z2329,Z2329⟩,⟨Z3368,(R Z7734 u44 44),Z3368,Z3368⟩,(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4979,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5689 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2579 49),(R (R Z6873 u64 64) u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3735⟩,⟨⟨Z594,Z5231,Z594,Z594⟩,⟨Z1825,(R Z6020 u68 68),Z1825,Z1825⟩,⟨(R Z2836 u103 103),(R Z7387 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4086 u102 102)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5447 u86 86) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2160 u44 44),(R Z6504 u104 104),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z3056 60),(R (R Z7488 u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩,Z4370⟩,⟨⟨Z1395,(R Z5560 u103 103),Z1395,Z1395⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z6766 u68 68),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3491,(R Z7751 u44 44),Z3491,Z3491⟩,(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u78 Z497 78),Z4998,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u24 Z1623 24),(R Z5726 u103 103),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2628,(R Z7207 u104 104),Z2628,Z2628⟩,Z3794⟩,⟨⟨(R Z750 u7 7),Z5258,(R Z750 u7 7),(R Z750 u7 7)⟩,⟨(R u45 Z1873 45),Z6260,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2867,(R (R Z7415 u80 80) u104 104),Z2867,Z2867⟩,Z4203⟩,⟨⟨(R Z1196 u88 88),(R (R (R Z5473 u86 86) u102 102) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2224,(R Z6568 u64 64),Z2224,Z2224⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7560 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4406⟩,⟨⟨Z1425,Z5598,Z1425,Z1425⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z6786 u44 44) u68 68) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3570,Z7782,Z3570,Z3570⟩,(R Z4607 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4927,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1475 29),(R Z5633 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2518 113),(R Z6839 u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3641,(R (R Z7814 u64 64) u104 104),Z3641,Z3641⟩⟩,⟨⟨Z546,(R Z5030 u103 103),Z546,Z546⟩,⟨Z1727,(R (R Z5796 u102 102) u106 106),Z1727,Z1727⟩,⟨(R u113 Z2720 113),(R Z7303 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3874⟩,⟨⟨(R u84 Z924 84),(R Z5288 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z2033,(R Z6340 u80 80),Z2033,Z2033⟩,⟨(R u62 (R u60 Z2958 60) 62),(R (R Z7452 u64 64) u80 80),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩,(R Z4315 u86 86)⟩,⟨⟨Z1321,Z5517,Z1321,Z1321⟩,⟨(R u45 Z2302 45),(R (R Z6652 u44 44) u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3339,(R Z7707 u104 104),Z3339,Z3339⟩,Z4492⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4961 u86 86),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u29 Z1502 29),Z5668,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2552 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3690,Z7844,Z3690,Z3690⟩⟩,⟨⟨Z567,(R Z5216 u86 86),Z567,Z567⟩,⟨Z1791,(R Z5989 u68 68),Z1791,Z1791⟩,⟨(R u63 Z2789 63),Z7351,(R u63 Z2789 63),(R u63 Z2789 63)⟩,Z4056⟩,⟨⟨(R u84 Z1019 84),(R Z5432 u86 86),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u45 Z2090 45),Z6412,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u60 Z3007 60),(R (R Z7472 u44 44) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩,(R (R Z4340 u86 86) u103 103)⟩,⟨⟨Z1360,(R Z5542 u102 102),Z1360,Z1360⟩,⟨(R u45 Z2334 45),Z6704,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3427,Z7738,Z3427,Z3427⟩,(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z4983 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1567 29),(R Z5708 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),(R (R Z6877 u64 64) u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3741⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z5239 u103 103),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1834,Z6184,Z1834,Z1834⟩,⟨Z2840,(R Z7391 u64 64),Z2840,Z2840⟩,(R Z4092 u103 103)⟩,⟨⟨(R u24 Z1108 24),(R Z5454 u86 86),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2204,Z6524,Z2204,Z2204⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7523 u104 104),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,Z4378⟩,⟨⟨Z1408,(R Z5568 u106 106),Z1408,Z1408⟩,⟨(R u109 Z2412 109),(R (R Z6771 u68 68) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3500,(R Z7767 u64 64),Z3500,Z3500⟩,Z4572⟩⟩,⟨⟨⟨Z518,(R Z5005 u106 106),Z518,Z518⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5733 u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u84 Z2661 84),(R Z7241 u44 44),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3816⟩,⟨⟨Z784,Z5262,Z784,Z784⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),Z6280,(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7421 u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,Z4212⟩,⟨⟨(R u24 Z1216 24),(R (R Z5477 u86 86) u102 102),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2237,Z6584,Z2237,Z2237⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7589 u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩,Z4428⟩,⟨⟨(R Z1434 u20 20),Z5602,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z6790 u68 68) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3586,Z7794,Z3586,Z3586⟩,(R Z4628 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4656 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1445,Z5611,Z1445,Z1445⟩,⟨(R u113 Z2507 113),(R (R Z6798 u68 68) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3613,(R (R Z7799 u44 44) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z531,(R Z5013 u103 103),Z531,Z531⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5754 u102 102) u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u84 Z2673 84),(R Z7257 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3830⟩,⟨⟨(R Z802 u8 8),Z5271,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1945,(R Z6300 u80 80),Z1945,Z1945⟩,⟨(R u49 Z2895 49),(R Z7439 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4224 u103 103)⟩,⟨⟨Z1254,(R (R Z5488 u86 86) u106 106),Z1254,Z1254⟩,⟨Z2277,(R (R Z6604 u44 44) u104 104),Z2277,Z2277⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7616 u44 44),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩,(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4932,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1486 93),(R Z5654 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2524 49),(R Z6844 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3651,(R (R Z7826 u44 44) u64 64),Z3651,Z3651⟩⟩,⟨⟨Z555,(R Z5038 u106 106),Z555,Z555⟩,⟨Z1736,(R Z5807 u102 102),Z1736,Z1736⟩,⟨(R u62 Z2749 62),(R Z7319 u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z3879⟩,⟨⟨(R Z959 u20 20),Z5299,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z2042,Z6364,Z2042,Z2042⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7459 u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩,(R Z4326 u86 86)⟩,⟨⟨Z1332,(R Z5525 u106 106),Z1332,Z1332⟩,⟨(R u109 Z2313 109),(R Z6672 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3355,Z7725,Z3355,Z3355⟩,Z4513⟩⟩,⟨⟨⟨(R (R Z218 u6 6) u7 7),Z4969,(R (R Z218 u6 6) u7 7),(R (R Z218 u6 6) u7 7)⟩,⟨(R u93 Z1527 93),(R Z5676 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2557 113),(R (R Z6860 u68 68) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3712,Z7849,Z3712,Z3712⟩⟩,⟨⟨Z576,Z5224,Z576,Z576⟩,⟨Z1815,(R (R Z6000 u68 68) u104 104),Z1815,Z1815⟩,⟨Z2803,(R Z7362 u104 104),Z2803,Z2803⟩,Z4067⟩,⟨⟨(R (R u84 (R Z1038 u68 68) 84) u88 88),(R Z5437 u86 86),(R (R u84 (R Z1038 u68 68) 84) u88 88),(R (R u84 (R Z1038 u68 68) 84) u88 88)⟩,⟨Z2144,Z6432,Z2144,Z2144⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7480 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩,(R Z4347 u86 86)⟩,⟨⟨Z1377,Z5547,Z1377,Z1377⟩,⟨(R u45 Z2383 45),(R Z6754 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3462,(R Z7743 u104 104),Z3462,Z3462⟩,Z4536⟩⟩,⟨⟨⟨Z475,Z4991,Z475,Z475⟩,⟨(R u93 Z1582 93),Z5713,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2605 113),Z7184,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3763⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5248,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1852,Z6220,Z1852,Z1852⟩,⟨(R u24 Z2847 24),(R Z7401 u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩,Z4104⟩,⟨⟨Z1161,(R Z5459 u86 86),Z1161,Z1161⟩,⟨(R Z2212 u44 44),(R Z6540 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7542 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4394 u106 106)⟩,⟨⟨Z1413,Z5588,Z1413,Z1413⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6778 u64 64) u68 68),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3540,(R Z7772 u104 104),Z3540,Z3540⟩,(R (R Z4596 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4693,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1453 84),(R (R Z5618 u102 102) u106 106),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u113 Z2511 113),(R Z6813 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3618,(R Z7804 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z537,Z5017,Z537,Z537⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5763 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2687 49),Z7285,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3859⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5278 u102 102) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1978,(R Z6316 u80 80),Z1978,Z1978⟩,⟨(R u113 Z2933 113),(R (R Z7443 u64 64) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4231⟩,⟨⟨(R u93 Z1292 93),(R Z5495 u86 86),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6620 u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3319,Z7630,Z3319,Z3319⟩,Z4452⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4954 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1492 93),Z5658,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2529 49),(R (R Z6848 u68 68) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3674,(R (R Z7832 u44 44) u64 64),Z3674,Z3674⟩⟩,⟨⟨Z559,(R Z5209 u86 86),Z559,Z559⟩,⟨(R (R Z1761 u66 66) u102 102),(R Z5839 u106 106),(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R (R Z2781 u102 102) u126 126),Z7343,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,Z3883⟩,⟨⟨(R u84 Z970 84),(R Z5420 u86 86),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z2052 u8 8),Z6380,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2999,(R (R Z7463 u80 80) u104 104),Z2999,Z2999⟩,(R Z4331 u86 86)⟩,⟨⟨Z1348,Z5532,Z1348,Z1348⟩,⟨(R u109 Z2323 109),Z6681,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3363,(R Z7731 u64 64),Z3363,Z3363⟩,(R Z4518 u102 102)⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4973,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u29 Z1554 29),(R Z5683 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),(R (R Z6864 u44 44) u68 68),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3719⟩,⟨⟨(R Z588 u44 44),(R Z5228 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1821,(R Z6012 u68 68),Z1821,Z1821⟩,⟨Z2820,(R Z7373 u104 104),Z2820,Z2820⟩,Z4081⟩,⟨⟨(R u29 Z1044 29),(R Z5444 u86 86),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2157 u44 44),(R Z6448 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7485 u64 64) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩,(R Z4354 u86 86)⟩,⟨⟨Z1389,(R Z5554 u102 102),Z1389,Z1389⟩,⟨(R u45 Z2393 45),(R Z6759 u68 68),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3471,(R (R Z7747 u64 64) u104 104),Z3471,Z3471⟩,(R Z4556 u102 102)⟩⟩,⟨⟨⟨(R u78 Z486 78),(R Z4995 u106 106),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1606,(R Z5720 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2615 113),(R (R Z7195 u44 44) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3773⟩,⟨⟨Z724,Z5252,Z724,Z724⟩,⟨(R (R Z1867 u68 68) u104 104),Z6244,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u24 Z2856 24),(R Z7409 u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩,(R Z4196 u86 86)⟩,⟨⟨(R u71 Z1191 71),(R Z5467 u86 86),(R u71 Z1191 71),(R u71 Z1191 71)⟩,⟨Z2220,Z6556,Z2220,Z2220⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7552,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,Z4400⟩,⟨⟨Z1419,Z5592,Z1419,Z1419⟩,⟨(R (R Z2461 u44 44) u64 64),(R (R Z6783 u68 68) u80 80),(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3550,(R Z7776 u44 44),Z3550,Z3550⟩,(R Z4603 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4924,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1469 29),(R Z5626 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2515 113),(R (R Z6832 u44 44) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3633,(R Z7809 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z543,(R Z5024 u102 102),Z543,Z543⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5770 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2713 113),(R (R Z7299 u80 80) u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3866⟩,⟨⟨(R Z906 u20 20),(R (R Z5285 u103 103) u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z2001 u7 7),(R Z6328 u80 80),(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R u60 Z2949 60),(R Z7448 u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩,Z4236⟩,⟨⟨Z1307,(R Z5513 u103 103),Z1307,Z1307⟩,⟨(R u45 Z2297 45),(R Z6636 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3331,Z7694,Z3331,Z3331⟩,(R Z4484 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4958 u86 86) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5665 u106 106),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2549 113),(R Z6852 u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3684,(R Z7836 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z563,(R (R Z5213 u86 86) u102 102),Z563,Z563⟩,⟨Z1770,(R Z5976 u68 68),Z1770,Z1770⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z7348,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,(R Z3946 u106 106)⟩,⟨⟨Z980,(R Z5425 u86 86),Z980,Z980⟩,⟨Z2083,Z6396,Z2083,Z2083⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R (R Z7467 u64 64) u80 80) u104 104),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩,(R (R Z4336 u86 86) u102 102)⟩,⟨⟨Z1355,Z5536,Z1355,Z1355⟩,⟨(R u45 Z2330 45),Z6693,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3370,Z7735,Z3370,Z3370⟩,(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4980,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1564 29),Z5693,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2587 49),(R Z6874 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3737⟩,⟨⟨Z595,Z5235,Z595,Z595⟩,⟨Z1828,(R Z6024 u68 68),Z1828,Z1828⟩,⟨(R (R Z2837 u103 103) u127 127),Z7388,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R Z4087 u102 102)⟩,⟨⟨(R (R Z1091 u69 69) u86 86),(R Z5448 u86 86),(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z2161,Z6512,Z2161,Z2161⟩,⟨(R u60 Z3061 60),(R Z7493 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩,Z4374⟩,⟨⟨Z1396,(R Z5561 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2397 45),(R Z6768 u68 68),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3495,(R Z7752 u44 44),Z3495,Z3495⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u106 106),Z5002,(R (R Z509 u66 66) u106 106),(R (R Z509 u66 66) u106 106)⟩,⟨(R Z1629 u64 64),(R Z5727 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u60 Z2645 60),(R Z7219 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3799⟩,⟨⟨(R u71 Z767 71),(R Z5259 u102 102),(R u71 Z767 71),(R u71 Z767 71)⟩,⟨(R u45 Z1879 45),(R Z6264 u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2868,(R (R Z7416 u44 44) u80 80),Z2868,Z2868⟩,Z4204⟩,⟨⟨(R u24 Z1203 24),(R (R (R Z5474 u86 86) u102 102) u106 106),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2225,(R Z6572 u104 104),Z2225,Z2225⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7565 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,Z4408⟩,⟨⟨(R u60 Z1426 60),(R Z5599 u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2484 u80 80),(R (R Z6787 u68 68) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3572,(R Z7786 u64 64),Z3572,Z3572⟩,(R Z4608 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4928 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1477 29),(R Z5634 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2519 113),(R (R Z6840 u68 68) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3642,(R (R Z7816 u64 64) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z547,(R Z5031 u103 103),Z547,Z547⟩,⟨Z1729,(R (R Z5797 u102 102) u106 106),Z1729,Z1729⟩,⟨Z2734,(R Z7304 u80 80),Z2734,Z2734⟩,Z3875⟩,⟨⟨(R (R Z934 u66 66) u86 86),(R Z5292 u106 106),(R (R Z934 u66 66) u86 86),(R (R Z934 u66 66) u86 86)⟩,⟨Z2035,(R Z6341 u80 80),Z2035,Z2035⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7453 u80 80) u104 104),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩,(R Z4318 u86 86)⟩,⟨⟨Z1322,Z5521,Z1322,Z1322⟩,⟨(R u45 Z2303 45),Z6656,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3341,(R (R Z7711 u64 64) u104 104),Z3341,Z3341⟩,Z4493⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4962 u86 86),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5672 u102 102) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2553 113),(R (R (R Z6856 u44 44) u68 68) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3691,(R Z7845 u64 64),Z3691,Z3691⟩⟩,⟨⟨Z568,(R Z5217 u86 86),Z568,Z568⟩,⟨Z1800,(R Z5992 u68 68),Z1800,Z1800⟩,⟨(R u63 Z2795 63),Z7353,(R u63 Z2795 63),(R u63 Z2795 63)⟩,(R Z4062 u86 86)⟩,⟨⟨(R u84 Z1024 84),(R Z5433 u86 86),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z2121 109),Z6416,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3009 60),(R (R (R Z7473 u44 44) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R (R Z4342 u86 86) u106 106)⟩,⟨⟨Z1368,(R Z5543 u103 103),Z1368,Z1368⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6705 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3428,Z7739,Z3428,Z3428⟩,Z4530⟩⟩,⟨⟨⟨(R Z455 u77 77),(R Z4984 u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5709 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2591 49),(R (R Z6880 u64 64) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3756⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R Z5240 u106 106),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨Z1837,Z6196,Z1837,Z1837⟩,⟨Z2841,(R Z7394 u64 64),Z2841,Z2841⟩,(R Z4095 u106 106)⟩,⟨⟨(R Z1120 u6 6),(R (R Z5455 u86 86) u102 102),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨Z2207,Z6528,Z2207,Z2207⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7531 u104 104),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,Z4382⟩,⟨⟨Z1409,Z5572,Z1409,Z1409⟩,⟨(R u109 Z2421 109),(R Z6774 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3503,(R Z7768 u64 64),Z3503,Z3503⟩,Z4574⟩⟩,⟨⟨⟨Z519,Z5006,Z519,Z519⟩,⟨(R Z1654 u88 88),(R Z5734 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u84 Z2664 84),Z7243,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3817⟩,⟨⟨Z787,Z5263,Z787,Z787⟩,⟨Z1925,Z6284,Z1925,Z1925⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7434 u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,Z4216⟩,⟨⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R (R (R Z5481 u86 86) u103 103) u106 106),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2238,Z6588,Z2238,Z2238⟩,⟨Z3310,(R Z7597 u104 104),Z3310,Z3310⟩,Z4432⟩,⟨⟨Z1440,Z5603,Z1440,Z1440⟩,⟨(R u49 Z2490 49),(R (R Z6791 u68 68) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3589,(R Z7795 u64 64),Z3589,Z3589⟩,(R Z4636 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4659 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1447 84),Z5612,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u113 Z2508 113),(R Z6808 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3614,(R (R Z7800 u44 44) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z533,(R Z5014 u106 106),Z533,Z533⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5755 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2675 u124 124),(R Z7267 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3837⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5272,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1946 u6 6),(R Z6309 u80 80),(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨(R Z2916 u61 61),(R Z7440 u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩,(R Z4226 u106 106)⟩,⟨⟨(R u29 Z1255 29),(R (R Z5489 u86 86) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2286,(R Z6608 u104 104),Z2286,Z2286⟩,⟨(R (R Z3316 u124 124) u126 126),Z7625,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4933,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1488 93),(R Z5655 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2525 49),(R Z6845 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3654,(R Z7827 u44 44),Z3654,Z3654⟩⟩,⟨⟨Z556,Z5042,Z556,Z556⟩,⟨Z1737,(R Z5823 u103 103),Z1737,Z1737⟩,⟨Z2750,Z7323,Z2750,Z2750⟩,Z3880⟩,⟨⟨(R Z960 u20 20),Z5303,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2044,Z6368,Z2044,Z2044⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7460 u64 64) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,(R Z4327 u86 86)⟩,⟨⟨Z1333,Z5526,Z1333,Z1333⟩,⟨(R u109 Z2314 109),Z6673,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,(R Z7726 u64 64),Z3357,Z3357⟩,Z4515⟩⟩,⟨⟨⟨(R u72 (R u71 Z331 71) 72),(R Z4970 u102 102),(R u72 (R u71 Z331 71) 72),(R u72 (R u71 Z331 71) 72)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5680 u103 103) u106 106),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u113 Z2558 113),(R (R Z6861 u68 68) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3713,(R Z7850 u64 64),Z3713,Z3713⟩⟩,⟨⟨Z577,Z5225,Z577,Z577⟩,⟨(R Z1817 u103 103),(R (R Z6001 u44 44) u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2804 63),(R Z7369 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩,Z4074⟩,⟨⟨(R (R u84 (R Z1040 u68 68) 84) u88 88),(R Z5438 u86 86),(R (R u84 (R Z1040 u68 68) 84) u88 88),(R (R u84 (R Z1040 u68 68) 84) u88 88)⟩,⟨Z2145,Z6436,Z2145,Z2145⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7481 u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,(R Z4350 u86 86)⟩,⟨⟨Z1380,(R (R Z5551 u102 102) u103 103),Z1380,Z1380⟩,⟨(R u45 Z2384 45),(R Z6755 u68 68),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3463,(R Z7744 u104 104),Z3463,Z3463⟩,Z4538⟩⟩,⟨⟨⟨Z479,Z4992,Z479,Z479⟩,⟨(R u93 Z1590 93),(R (R Z5717 u102 102) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),Z7185,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3764⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R Z5249 u102 102),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1858,Z6228,Z1858,Z1858⟩,⟨(R u24 Z2850 24),(R (R Z7403 u80 80) u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩,Z4108⟩,⟨⟨(R Z1174 u7 7),(R Z5460 u86 86),(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨Z2217,(R Z6544 u44 44),Z2217,Z2217⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7543 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4395 u106 106)⟩,⟨⟨Z1414,(R Z5589 u102 102),Z1414,Z1414⟩,⟨(R (R Z2458 u44 44) u64 64),(R (R Z6779 u68 68) u80 80),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3545,(R Z7773 u104 104),Z3545,Z3545⟩,(R Z4599 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1456 84),(R Z5619 u102 102),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u113 Z2512 113),(R Z6829 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3619,(R Z7805 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z539,(R (R Z5021 u102 102) u103 103),Z539,Z539⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5764 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2688 49),(R Z7286 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3860⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5279 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1983,(R (R Z6317 u80 80) u104 104),Z1983,Z1983⟩,⟨(R u113 Z2934 113),(R Z7444 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4232⟩,⟨⟨(R u93 Z1293 93),(R Z5499 u86 86),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6624 u104 104),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3320,(R Z7631 u64 64),Z3320,Z3320⟩,Z4470⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4955 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1493 93),Z5659,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2530 49),(R (R Z6849 u44 44) u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3675,Z7833,Z3675,Z3675⟩⟩,⟨⟨Z560,(R Z5210 u86 86),Z560,Z560⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z5843 u106 106),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R (R Z2782 u86 86) u126 126),Z7344,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,Z3884⟩,⟨⟨(R u84 Z971 84),(R Z5421 u86 86),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z2053 u8 8),Z6384,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7464 u80 80) u104 104),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩,(R Z4332 u86 86)⟩,⟨⟨Z1349,(R Z5533 u102 102),Z1349,Z1349⟩,⟨(R u109 Z2325 109),Z6684,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3365,(R Z7732 u64 64),Z3365,Z3365⟩,(R Z4519 u102 102)⟩⟩,⟨⟨⟨Z406,Z4974,Z406,Z406⟩,⟨(R u29 Z1555 29),(R Z5687 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2577 49),(R (R Z6866 u44 44) u68 68),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3722⟩,⟨⟨(R Z589 u44 44),Z5229,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1822,(R Z6016 u68 68),Z1822,Z1822⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7376 u64 64) u104 104),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,Z4083⟩,⟨⟨(R u29 Z1050 29),(R (R Z5445 u86 86) u102 102),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z2158 u44 44),Z6496,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3051 u127 127),(R Z7486 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩,(R Z4355 u86 86)⟩,⟨⟨Z1391,(R Z5555 u102 102),Z1391,Z1391⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6760 u68 68),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3488,(R Z7748 u44 44),Z3488,Z3488⟩,(R Z4558 u103 103)⟩⟩,⟨⟨⟨Z488,Z4996,Z488,Z488⟩,⟨(R u24 Z1614 24),(R Z5721 u102 102),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u113 Z2616 113),(R Z7197 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3774⟩,⟨⟨Z747,Z5253,Z747,Z747⟩,⟨(R (R Z1869 u68 68) u104 104),Z6252,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u24 Z2859 24),(R Z7413 u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩,Z4198⟩,⟨⟨(R u71 Z1193 71),(R Z5468 u86 86),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2222,Z6560,Z2222,Z2222⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7558,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,Z4402⟩,⟨⟨(R u60 Z1420 60),Z5593,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2467,(R (R Z6784 u68 68) u80 80),Z2467,Z2467⟩,⟨Z3564,(R Z7777 u44 44),Z3564,Z3564⟩,(R Z4604 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4925,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1471 29),(R Z5628 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2516 113),(R Z6834 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3635,(R Z7810 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z544,(R Z5025 u102 102),Z544,Z544⟩,⟨Z1712,Z5774,Z1712,Z1712⟩,⟨(R u113 Z2714 113),(R (R Z7300 u44 44) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3868⟩,⟨⟨(R Z907 u20 20),(R Z5286 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2031,(R Z6332 u80 80),Z2031,Z2031⟩,⟨(R u60 Z2950 60),(R Z7449 u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩,Z4239⟩,⟨⟨Z1315,Z5515,Z1315,Z1315⟩,⟨(R u45 Z2298 45),(R Z6640 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R Z7697 u104 104),Z3333,Z3333⟩,(R Z4486 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4959 u86 86) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1500,Z5666,Z1500,Z1500⟩,⟨(R u113 Z2550 113),(R Z6853 u68 68),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3688,(R Z7839 u64 64),Z3688,Z3688⟩⟩,⟨⟨Z565,(R (R Z5214 u86 86) u103 103),Z565,Z565⟩,⟨Z1788,(R Z5980 u68 68),Z1788,Z1788⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),Z7349,(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,Z4054⟩,⟨⟨Z988,(R Z5426 u86 86),Z988,Z988⟩,⟨(R u45 Z2084 45),(R Z6400 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7469 u44 44) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩,(R (R Z4338 u86 86) u103 103)⟩,⟨⟨Z1356,Z5537,Z1356,Z1356⟩,⟨(R u45 Z2331 45),Z6696,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3413,Z7736,Z3413,Z3413⟩,(R Z4526 u106 106)⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4981,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1565 29),Z5694,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2588 49),(R Z6875 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3738⟩,⟨⟨Z601,Z5237,Z601,Z601⟩,⟨Z1830,(R (R Z6028 u64 64) u68 68),Z1830,Z1830⟩,⟨(R (R Z2838 u103 103) u127 127),Z7389,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,(R Z4088 u102 102)⟩,⟨⟨(R u24 Z1096 24),(R Z5449 u86 86),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z2162 u44 44),Z6516,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z3067 60),(R Z7514 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩,Z4375⟩,⟨⟨Z1406,(R Z5566 u106 106),Z1406,Z1406⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6769 u68 68),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3496,Z7754,Z3496,Z3496⟩,Z4568⟩⟩,⟨⟨⟨Z512,(R Z5003 u102 102),Z512,Z512⟩,⟨Z1639,(R Z5728 u103 103),Z1639,Z1639⟩,⟨(R Z2651 u20 20),Z7224,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3800⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z5260 u103 103),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u45 Z1880 45),Z6272,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2871,(R Z7418 u80 80),Z2871,Z2871⟩,Z4206⟩,⟨⟨(R u24 Z1205 24),(R (R Z5475 u86 86) u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2235,(R Z6576 u44 44),Z2235,Z2235⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7566 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,Z4422⟩,⟨⟨(R u60 Z1429 60),(R Z5600 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6788 u68 68) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3575,Z7789,Z3575,Z3575⟩,(R (R Z4623 u103 103) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4929 u103 103),Z88,Z88⟩,⟨(R (R u29 Z1483 29) u61 61),Z5639,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2521 113),(R (R Z6841 u44 44) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3644,(R (R Z7817 u64 64) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z548,(R Z5032 u103 103),Z548,Z548⟩,⟨Z1730,(R (R Z5798 u102 102) u106 106),Z1730,Z1730⟩,⟨(R u62 Z2742 62),(R Z7305 u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3876⟩,⟨⟨Z936,(R Z5293 u106 106),Z936,Z936⟩,⟨Z2036,(R Z6344 u80 80),Z2036,Z2036⟩,⟨(R u60 Z2962 60),(R (R Z7454 u44 44) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4320 u86 86)⟩,⟨⟨Z1327,Z5522,Z1327,Z1327⟩,⟨(R u45 Z2305 45),Z6660,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3351,Z7718,Z3351,Z3351⟩,Z4495⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4966,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1505 29),(R (R Z5673 u102 102) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2554 113),(R (R Z6857 u68 68) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3707,Z7846,Z3707,Z3707⟩⟩,⟨⟨Z570,(R Z5218 u86 86),Z570,Z570⟩,⟨(R Z1812 u103 103),(R Z5993 u68 68),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u63 Z2796 63),(R Z7354 u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R Z4063 u86 86)⟩,⟨⟨(R u84 Z1030 84),(R (R Z5434 u86 86) u102 102),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z2122 109),(R Z6420 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3015,(R Z7474 u80 80),Z3015,Z3015⟩,(R (R Z4343 u86 86) u106 106)⟩,⟨⟨Z1369,(R Z5544 u106 106),Z1369,Z1369⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6708 u64 64),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3434,(R Z7740 u64 64),Z3434,Z3434⟩,Z4532⟩⟩,⟨⟨⟨Z459,Z4985,Z459,Z459⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5710 u106 106),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2602 113),(R (R Z6882 u64 64) u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3758⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z5241,(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R Z1839 u44 44),Z6200,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2843,Z7395,Z2843,Z2843⟩,Z4100⟩,⟨⟨Z1148,(R (R Z5456 u86 86) u103 103),Z1148,Z1148⟩,⟨Z2209,(R Z6532 u64 64),Z2209,Z2209⟩,⟨(R u60 (R Z3076 u44 44) 60),(R (R Z7539 u44 44) u104 104),(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩,Z4384⟩,⟨⟨Z1410,Z5573,Z1410,Z1410⟩,⟨Z2435,(R Z6775 u68 68),Z2435,Z2435⟩,⟨Z3505,(R (R Z7769 u44 44) u104 104),Z3505,Z3505⟩,Z4576⟩⟩,⟨⟨⟨Z522,Z5007,Z522,Z522⟩,⟨(R Z1655 u80 80),Z5738,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2666,Z7245,Z2666,Z2666⟩,Z3823⟩,⟨⟨Z796,(R Z5268 u102 102),Z796,Z796⟩,⟨Z1927,Z6288,Z1927,Z1927⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7435 u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩,(R Z4218 u102 102)⟩,⟨⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R (R Z5482 u86 86) u103 103),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z2241,Z6592,Z2241,Z2241⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7605 u44 44) u104 104),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,(R Z4434 u102 102)⟩,⟨⟨(R u84 Z1441 84),Z5604,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u49 Z2494 49),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3594,(R Z7796 u64 64),Z3594,Z3594⟩,(R Z4651 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27067 ok27067)
