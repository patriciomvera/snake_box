import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s25448 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008885487810969616) (lf 90117) (lf 90117)) (node (lf 61026184060967) (lf 8265096218100487585864) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 135250333057104) (lf 1728595) (lf 1728595)) (node (lf 3244301) (lf 8560036937906308562980) (lf 3244301) (lf 3244301))) (node (node (lf 79791760605864921497911300) (lf 8264925058224903012382) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015777091735) (lf 85221547048972) (lf 105015777091735) (lf 105015777091735)) (node (lf 729175) (lf 7305793433487435923464) (lf 729175) (lf 729175)) (node (lf 3375445) (lf 1153056757825585222) (lf 3375445) (lf 3375445))) (node (node (lf 12013707411) (lf 954868679756480552) (lf 12013707411) (lf 12013707411)) (node (lf 4362592311) (lf 1044920335768289302) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 90169885884436) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 86866653634590)) (node (node (lf 855771350710796430) (lf 900818886621462580) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 40136939708425) (lf 108862053597232) (lf 40136939708425) (lf 40136939708425)) (node (lf 16309182643) (lf 135250937036836) (lf 16309182643) (lf 16309182643)) (lf 105561438314560))) (node (node (node (lf 1597587) (lf 810727106085814288) (lf 1597587) (lf 1597587)) (node (lf 26941189333009) (lf 963886876812034132) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762974726248130400632852) (lf 1108016360619688046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3490079) (lf 140748629082150) (lf 3490079) (lf 3490079))) (node (node (lf 5167521805) (lf 819742001921966110) (lf 5167521805) (lf 5167521805)) (node (lf 4362543159) (lf 747682759824424974) (lf 4362543159) (lf 4362543159)) (node (lf 778323) (lf 1153049057083326472) (lf 778323) (lf 778323)) (lf 3440993)) (node (node (lf 954862087049461892) (lf 123151745400872) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11806208975238779568176) (lf 16845946950) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990819) (lf 891794095449096212) (lf 1990819) (lf 1990819)) (lf 13086867496)) (node (node (lf 12148056197) (lf 1008905280899776564) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745161) (lf 891813891691561016) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986667575) (lf 15570108464) (lf 7986667575) (lf 7986667575)) (lf 116561319460940))) (node (node (node (lf 13221568645) (lf 7822320286348798918672) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412501) (lf 882790748243132424) (lf 64324987412501) (lf 64324987412501)) (node (lf 1761367) (lf 6789068426640514777096) (lf 1761367) (lf 1761367)) (node (lf 3326259) (lf 7969885253729721565240) (lf 3326259) (lf 3326259))) (node (node (lf 96217938927759) (lf 86869740716062) (lf 96217938927759) (lf 96217938927759)) (node (lf 12886417588) (lf 698140415546802196) (lf 12886417588) (lf 12886417588)) (node (lf 9224371956932425629850) (lf 9076626823570268815372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3187075)) (node (node (lf 963870386419851410) (lf 7896026214343152943150) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1614019) (lf 891802896575283236) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 10066984982) (lf 7986798631) (lf 7986798631)) (lf 864790095440904244)) (node (node (lf 31338833174565) (lf 963870381587415094) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874296242312) (lf 1130522266879852612) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7852466233) (lf 127556503011396) (lf 7852466233) (lf 7852466233)) (lf 8322138179))) (node (node (node (lf 4765048839) (lf 810734797835272222) (lf 4765048839) (lf 4765048839)) (node (lf 9002839869819446395028) (lf 140754333794312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 118756383326216) (lf 135804250415303) (lf 135804250415303)) (node (lf 3342661) (lf 1153030369411907652) (lf 3342661) (lf 3342661))) (node (node (lf 26939175837705) (lf 1008901980485435432) (lf 26939175837705) (lf 26939175837705)) (node (lf 2056371) (lf 1071941933398343700) (lf 2056371) (lf 2056371)) (node (lf 794719) (lf 747675606690611214) (lf 794719) (lf 794719)) (lf 864780748316999696)) (node (node (lf 10330573028832359645192) (lf 95665833738286) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 47834058006599) (lf 91269867634726) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 9076626829067826954262) (lf 15638257865) (lf 15638257865)) (lf 100063880175670)) (node (node (lf 57728186064937) (lf 105561438388288) (lf 57728186064937) (lf 57728186064937)) (node (lf 100949364644900102929465358) (lf 1130531063107223622) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248813248) (lf 2097232) (lf 17248813248) (lf 17248813248)) (lf 6641539514444890226704)))) (node (node (node (node (lf 1138821) (lf 783705505100316688) (lf 1138821) (lf 1138821)) (node (lf 96218744414351) (lf 116553870327884) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 1130531064315183192) (lf 14295916691) (lf 14295916691)) (node (lf 3408153) (lf 1098968476816900132) (lf 3408153) (lf 3408153))) (node (node (lf 900799099506311300) (lf 810734799445983262) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135802102669463) (lf 1071941932861472780) (lf 135802102669463) (lf 135802102669463)) (node (lf 794713) (lf 1153029265873731592) (lf 794713) (lf 794713)) (node (lf 3408215) (lf 1099005860212703312) (lf 3408215) (lf 3408215))) (node (node (lf 14161436819) (lf 109956263641128) (lf 14161436819) (lf 14161436819)) (node (lf 4228309023) (lf 1130538756467507222) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942040) (lf 108861583835156) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 963857187447791646)) (node (node (lf 8191210140077751713934) (lf 8265042163909842763828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57730333745223) (lf 118757658394672) (lf 57730333745223) (lf 57730333745223)) (node (lf 8389566517) (lf 108862791794726) (lf 8389566517) (lf 8389566517)) (lf 109962102161480))) (node (node (node (lf 1409359877) (lf 819734302253563920) (lf 1409359877) (lf 1409359877)) (node (lf 11215908654132681310224) (lf 1130481580922486792) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 119311307530389) (lf 140753864188020) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227941) (lf 1044936275599491120) (lf 3227941) (lf 3227941))) (node (node (lf 79174300680324) (lf 7822284265248361283614) (lf 79174300680324) (lf 79174300680324)) (node (lf 4362543157) (lf 1130504671069667342) (lf 4362543157) (lf 4362543157)) (node (lf 1810643) (lf 78074720927756) (lf 1810643) (lf 1810643)) (lf 3342691)) (node (node (lf 5838725143) (lf 1008923970718318632) (lf 5838725143) (lf 5838725143)) (node (lf 1441187618913452080) (lf 15570526312) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258149) (lf 1098959680724140052) (lf 7047258149) (lf 7047258149)) (lf 13087244328)) (node (node (lf 88859811084653856798556166) (lf 8265006136212335362102) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906183) (lf 1130531062167699512) (lf 128107668906183) (lf 128107668906183)) (node (lf 135805928259766) (lf 107764488110136) (lf 135805928259766) (lf 135805928259766)) (lf 10939760716))) (node (node (node (lf 11074183301) (lf 954842291477512208) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337364) (lf 137997836746760) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003847) (lf 8559955857719852957704) (lf 65426781003847) (lf 65426781003847)) (node (lf 3424567) (lf 972878680488017976) (lf 3424567) (lf 3424567))) (node (node (lf 711647915559436422) (lf 86869740732446) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1414164371881738282) (lf 1130494775867523092) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8389402717) (lf 90169483231246) (lf 8389402717) (lf 8389402717)) (lf 3416479)) (node (node (lf 3825393685) (lf 864786791067549742) (lf 3825393685) (lf 3825393685)) (node (lf 1613893) (lf 1071946881670430756) (lf 1613893) (lf 1613893)) (node (lf 15638257863) (lf 17181098006) (lf 15638257863) (lf 15638257863)) (lf 963869282075697204)) (node (node (lf 26940786663433) (lf 8265105215404137693238) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 1130534361507938372) (lf 44535388872717) (lf 44535388872717)) (node (lf 1693418338057388088) (lf 17181474884) (lf 1693418338057388088) (lf 1693418338057388088)) (lf 116559172304980))) (node (node (node (lf 13355786375) (lf 86866653413406) (lf 13355786375) (lf 13355786375)) (node (lf 31339772698647) (lf 698140415009931276) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571270) (lf 17180983304) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293511) (lf 140750642348100) (lf 3293511) (lf 3293511))) (node (node (lf 10035244958226898321416) (lf 98961147199528) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9224227824150015983770) (lf 10403102742) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 140747018207246) (lf 6376054815) (lf 6376054815)) (lf 954842291477438480)) (node (node (lf 1269907) (lf 95665833754670) (lf 1269907) (lf 1269907)) (node (lf 127008023060679) (lf 1044926383417786406) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 1153049058022850582) (lf 7449731119) (lf 7449731119)) (lf 105564055633984)) (node (node (lf 1433771) (lf 105561438404672) (lf 1433771) (lf 1433771)) (node (lf 44535523155985) (lf 1130537660177088582) (lf 44535523155985) (lf 44535523155985)) (node (lf 3449251) (lf 135254426697816) (lf 3449251) (lf 3449251)) (lf 711647911196475408)))) (node (node (node (node (lf 1138823) (lf 8264925050528321617936) (lf 1138823) (lf 1138823)) (node (lf 131403384938639) (lf 117656066375756) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 1130538760896692312) (lf 1744981) (lf 1744981)) (node (lf 3440925) (lf 9076680879959936892964) (lf 3440925) (lf 3440925))) (node (node (lf 109960827576452) (lf 810734802667208734) (lf 109960827576452) (lf 109960827576452)) (node (lf 9076653869361651925142) (lf 1107970729880502284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509769) (lf 1153030365385375752) (lf 123709622509769) (lf 123709622509769)) (node (lf 3391835) (lf 1153049062452035672) (lf 3391835) (lf 3391835))) (node (node (lf 696341) (lf 1008916274136809512) (lf 696341) (lf 696341)) (node (lf 516127) (lf 11141341222) (lf 516127) (lf 516127)) (node (lf 140752589668568) (lf 130851816718356) (lf 140752589668568) (lf 140752589668568)) (lf 107212987924510)) (node (node (lf 1351843) (lf 1008905279020564532) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 130852286480432) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443654356) (lf 130853024677926) (lf 16443654356) (lf 16443654356)) (lf 963880277192015939))) (node (node (node (lf 2483134469) (lf 819734305340571664) (lf 2483134469) (lf 2483134469)) (node (lf 92487031301390908245950482) (lf 10402988040) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134704738771093) (lf 630578719991365640) (lf 134704738771093) (lf 134704738771093)) (node (lf 3211559) (lf 17180524592) (lf 3211559) (lf 3211559))) (node (node (lf 43433863553039) (lf 900806792127774750) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362543145) (lf 85221681266702) (lf 4362543145) (lf 4362543145)) (node (lf 1827027) (lf 101164465455116) (lf 1827027) (lf 1827027)) (lf 3309929)) (node (node (lf 118208171532435) (lf 810743595539005486) (lf 118208171532435) (lf 118208171532435)) (node (lf 1153027620231151800) (lf 16510050422) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 1153049057888632852) (lf 1892455) (lf 1892455)) (lf 900827139535339566)) (node (node (lf 127005875364007) (lf 7822320307239519846454) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 1130537659237564472) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986913385) (lf 127555697705016) (lf 7986913385) (lf 7986913385)) (lf 116553870327875))) (node (node (node (lf 1006706695) (lf 963849490866487312) (lf 1006706695) (lf 1006706695)) (node (lf 134702859493557) (lf 1130531058946473992) (lf 134702859493557) (lf 134702859493557)) (node (lf 103366625961301253300994070) (lf 7969669054559328321544) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3408193) (lf 1107986671322398776) (lf 3408193) (lf 3408193))) (node (node (lf 783713206178758790) (lf 1008893186271871006) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548443) (lf 882790749048438804) (lf 1548443) (lf 1548443)) (node (lf 761941) (lf 108861181181966) (lf 761941) (lf 761941)) (lf 3359103)) (node (node (lf 5973155863) (lf 8265006131814288850990) (lf 5973155863) (lf 5973155863)) (node (lf 97926681115941660810297348) (lf 91269867372582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 7305649325995941199894) (lf 16040911015) (lf 16040911015)) (lf 878307492667850806)) (node (node (lf 57727112241161) (lf 900825483825446976) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806791) (lf 1130538759554515012) (lf 61028331806791) (lf 61028331806791)) (node (lf 208915598639164) (lf 130855172161606) (lf 208915598639164) (lf 208915598639164)) (lf 117658683932758))) (node (node (node (lf 11208417415) (lf 86869740421150) (lf 11208417415) (lf 11208417415)) (node (lf 93696104730989123407855654) (lf 1130494775330652172) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061472918) (lf 74772159791112) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3457357) (lf 1153049061109858372) (lf 3457357) (lf 3457357))) (node (node (lf 79724123619464) (lf 98964368425000) (lf 79724123619464) (lf 79724123619464)) (node (lf 8389140541) (lf 1130494776001740822) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 9076626824669780443150) (lf 15101321431) (lf 15101321431)) (lf 89620801191966)) (node (node (lf 156136825651212) (lf 1008901982364893230) (lf 156136825651212) (lf 156136825651212)) (node (lf 963880284776317062) (lf 1098969578946330662) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2105583) (lf 101166076067876) (lf 2105583) (lf 2105583)) (lf 107215269249088)) (node (node (lf 1400997) (lf 8265105220901695832128) (lf 1400997) (lf 1400997)) (node (lf 53331750395977) (lf 118757658394704) (lf 53331750395977) (lf 53331750395977)) (node (lf 3383707) (lf 135255500439656) (lf 3383707) (lf 3383707)) (lf 711647914283483152)))) (node (node (node (node (lf 1204363) (lf 810727102998806544) (lf 1204363) (lf 1204363)) (node (lf 1071961176664260750) (lf 116556554731598) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610133) (lf 1130537662458789992) (lf 64327403610133) (lf 64327403610133)) (node (lf 3359007) (lf 140748628820006) (lf 3359007) (lf 3359007))) (node (node (lf 13624254603) (lf 819741998834958366) (lf 13624254603) (lf 13624254603)) (node (lf 1515577) (lf 698140415144149006) (lf 1515577) (lf 1515577)) (node (lf 123159866687688) (lf 140746615816200) (lf 123159866687688) (lf 123159866687688)) (lf 3539291)) (node (node (lf 98966046916740) (lf 117653516156968) (lf 98966046916740) (lf 98966046916740)) (node (lf 12819292335) (lf 12349300792) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 738671705970737172) (lf 1990887) (lf 1990887)) (lf 105564055535656)) (node (node (lf 1351717) (lf 1008905279020580916) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 138005219033136) (lf 57729259970569) (lf 57729259970569)) (node (lf 974935) (lf 13153894448) (lf 974935) (lf 974935)) (lf 109964250021960))) (node (node (node (lf 4630814725) (lf 7822284257551779889168) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 1130494775062216712) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 7969633025762309292040) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178801) (lf 882806687403638840) (lf 3178801) (lf 3178801))) (node (node (lf 87420906365067) (lf 900806795214782494) (lf 87420906365067) (lf 87420906365067)) (node (lf 105565532897460) (lf 1130534357884059662) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056403) (lf 135249326424076) (lf 2056403) (lf 2056403)) (lf 3375481)) (node (node (lf 118209782210711) (lf 7084369475098456277038) (lf 118209782210711) (lf 118209782210711)) (node (lf 565315) (lf 747687708499165220) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 91269531746326) (lf 7047274535) (lf 7047274535)) (lf 1008901984982138926)) (node (node (lf 1035923583015338118) (lf 100060793241654) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 1130512371275055172) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986815033) (lf 17181376568) (lf 7986815033) (lf 7986815033)) (lf 117660831105102))) (node (node (node (lf 2617368583) (lf 8265105194513416765456) (lf 2617368583) (lf 2617368583)) (node (lf 134702322458773) (lf 1130537656016338952) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 101164197019656) (lf 119311441748167) (lf 119311441748167)) (node (lf 3178821) (lf 1153049060304551992) (lf 3178821) (lf 3178821))) (node (node (lf 44531361898509) (lf 95662612267048) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564827) (lf 137998642053140) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 130851414065166) (lf 15101305045) (lf 15101305045)) (lf 3473791)) (node (node (lf 5973155849) (lf 7896107279136445759534) (lf 5973155849) (lf 5973155849)) (node (lf 109964384813188) (lf 882796796832153638) (lf 109964384813188) (lf 109964384813188)) (node (lf 9076870068535266164902) (lf 7305739397988488773654) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 963870381587324982)) (node (node (lf 31338833158153) (lf 900825486912454720) (lf 31338833158153) (lf 31338833158153)) (node (lf 61029271330887) (lf 138001997496390) (lf 61029271330887) (lf 61029271330887)) (node (lf 210014640521278) (lf 15570108496) (lf 210014640521278) (lf 210014640521278)) (lf 123153624596547))) (node (node (node (lf 1122313) (lf 783713201681711134) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 1130504670935449612) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 7969822176946659196936) (lf 5973401685) (lf 5973401685)) (node (lf 3539279) (lf 8560262136579375169606) (lf 3539279) (lf 3539279))) (node (node (lf 9731932296) (lf 963870381587218472) (lf 9731932296) (lf 9731932296)) (node (lf 12953559221) (lf 1130511268676403222) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 82473304375316) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 900806791725080606)) (node (node (lf 1288081174635470870) (lf 7822284277342989189172) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1646665) (lf 140748629696550) (lf 1646665) (lf 1646665)) (node (lf 7986913395) (lf 118758262374436) (lf 7986913395) (lf 7986913395)) (lf 963877535526600768)) (node (node (lf 1548429) (lf 954873077803089992) (lf 1548429) (lf 1548429)) (node (lf 101553310987325458780586000) (lf 130852286480464) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293449) (lf 135256305746036) (lf 3293449) (lf 3293449)) (lf 79169937801232))))) (node (node (node (node (node (lf 90119) (lf 6641611572038928285712) (lf 90119) (lf 90119)) (node (lf 61026184060943) (lf 954873080487510088) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167571) (lf 138005219033168) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 828752495148138532) (lf 3244303) (lf 3244303))) (node (node (lf 110510650499207) (lf 783713204902936606) (lf 110510650499207) (lf 110510650499207)) (node (lf 135802505339063) (lf 972862741059141644) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385289) (lf 882780299124572168) (lf 5973385289) (lf 5973385289)) (node (lf 3391829) (lf 1044953867785797712) (lf 3391829) (lf 3391829))) (node (node (lf 14161191059) (lf 963875879145439272) (lf 14161191059) (lf 14161191059)) (node (lf 4362592303) (lf 1071941933532561430) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401323098192) (lf 9932505108) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 107212987547678)) (node (node (lf 999886538786652302) (lf 900818886755680308) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933703852103) (lf 138001997414448) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224480056519836713138) (lf 17181212708) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107215269625920))) (node (node (node (lf 7158066364012550996100) (lf 7084369458605781860368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622097) (lf 1008923972597448790) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974708232082422267924) (lf 1130538762373087342) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3522847) (lf 1153049059096592422) (lf 3522847) (lf 3522847))) (node (node (lf 9887797105876965343236) (lf 7379562407478526738462) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4362543159) (lf 1130494775464869902) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 1153052355618258952) (lf 680011) (lf 680011)) (lf 3490145)) (node (node (lf 116560313360516) (lf 8322138152) (lf 116560313360516) (lf 116560313360516)) (node (lf 1441187619047702584) (lf 1269840) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 133056343589026) (lf 8560181044298291658772) (lf 133056343589026) (lf 133056343589026)) (lf 116561319460904)) (node (node (lf 98967120789636) (lf 7379562420672666271798) (lf 98967120789636) (lf 98967120789636)) (node (lf 119310502125765) (lf 1130512370469748792) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805995245751) (lf 15972810800) (lf 135805995245751) (lf 135805995245751)) (lf 117653516156995))) (node (node (node (lf 10000375941) (lf 8265042144118633463824) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 1130511267736879112) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 7305577260705321746440) (lf 65426915254343) (lf 65426915254343)) (node (lf 3424565) (lf 8781541992974418231352) (lf 3424565) (lf 3424565))) (node (node (lf 96217938911371) (lf 954849988058923038) (lf 96217938911371) (lf 96217938911371)) (node (lf 516157) (lf 10403086356) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 972854491232206860) (lf 1810525) (lf 1810525)) (lf 3219847)) (node (node (lf 963870385950048390) (lf 8264961095818015064110) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 1130512369127571492) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 118757322850326) (lf 6912794663) (lf 6912794663)) (lf 954862087988478004)) (node (node (lf 22542605918217) (lf 1008906378532208694) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 1044942876092203076) (lf 5302231115) (lf 5302231115)) (node (lf 7047159865) (lf 130855037943876) (lf 7047159865) (lf 7047159865)) (lf 13087244366))) (node (node (node (lf 9597689991) (lf 819741997224230942) (lf 9597689991) (lf 9597689991)) (node (lf 9002857884217955877012) (lf 698136016963354636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 127552476479496) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162439) (lf 972885277557784644) (lf 3162439) (lf 3162439))) (node (node (lf 44531361882121) (lf 95665833492520) (lf 44531361882121) (lf 44531361882121)) (node (lf 1400987) (lf 1130534358286712852) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 828740400520232974) (lf 6510338079) (lf 6510338079)) (lf 878307490117713936)) (node (node (lf 1261056277933637640) (lf 954858784151945262) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 98531217785703672605851654) (lf 137999850012710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638249672) (lf 882787995705966614) (lf 15638249672) (lf 15638249672)) (lf 107214598537270)) (node (node (lf 57727649128457) (lf 954868679756595264) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644899552838074382) (lf 1071965573368102982) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 3195139) (lf 127557845188696) (lf 3195139) (lf 3195139)) (lf 6715326490739862650896)))) (node (node (node (node (lf 1204357) (lf 783705505234534416) (lf 1204357) (lf 1204357)) (node (lf 131403384971431) (lf 8322138188) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309215443) (lf 1071975468972752984) (lf 16309215443) (lf 16309215443)) (node (lf 3424537) (lf 1107975676205858852) (lf 3424537) (lf 3424537))) (node (node (lf 900799099506311300) (lf 810734799580200990) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135801968320663) (lf 1130534357749841932) (lf 135801968320663) (lf 135801968320663)) (node (lf 729161) (lf 891787498379329544) (lf 729161) (lf 729161)) (node (lf 3424599) (lf 140753058463824) (lf 3424599) (lf 3424599))) (node (node (lf 7748434236364146507923) (lf 109956397858856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516151) (lf 140747891458070) (lf 516151) (lf 516151)) (node (lf 123709958095064) (lf 9932767252) (lf 123709958095064) (lf 123709958095064)) (lf 1008913529518686238)) (node (node (lf 303139) (lf 900818889842688052) (lf 303139) (lf 303139)) (node (lf 48933166964745) (lf 138003205521456) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852433461) (lf 11140726822) (lf 7852433461) (lf 7852433461)) (lf 109964249645128))) (node (node (node (lf 2483101701) (lf 7822239221555506102288) (lf 2483101701) (lf 2483101701)) (node (lf 1369129474381381648) (lf 698139315229851656) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 121510599237781) (lf 140753998405750) (lf 121510599237781) (lf 121510599237781)) (node (lf 3309861) (lf 140749836845104) (lf 3309861) (lf 3309861))) (node (node (lf 1171471) (lf 7896071241543333707806) (lf 1171471) (lf 1171471)) (node (lf 4362543157) (lf 882790748645785614) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 6789041407241773760524) (lf 1810635) (lf 1810635)) (lf 3178857)) (node (node (lf 5838921751) (lf 117656066375720) (lf 5838921751) (lf 5838921751)) (node (lf 141300197744825) (lf 16846225512) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 140747421122580) (lf 7852564549) (lf 7852564549)) (lf 878300895061114926)) (node (node (lf 88859811120682653817520134) (lf 864791192335286326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125705) (lf 1071957876786708536) (lf 119310502125705) (lf 119310502125705)) (node (lf 135805928128694) (lf 108863999754296) (lf 135805928128694) (lf 135805928128694)) (lf 8322121795))) (node (node (node (lf 13221666949) (lf 963849490866470928) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740197) (lf 972862740790706184) (lf 101716973740197) (lf 101716973740197)) (node (lf 47834326425623) (lf 82472499068936) (lf 47834326425623) (lf 47834326425623)) (node (lf 3359035) (lf 1044936275599687736) (lf 3359035) (lf 3359035))) (node (node (lf 783705509597364358) (lf 8265096195010743402526) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564861) (lf 85222083657748) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 91268994875406) (lf 794717) (lf 794717)) (lf 3441021)) (node (node (lf 5972877333) (lf 864786791201767470) (lf 5972877333) (lf 5972877333)) (node (lf 46734412161093) (lf 1098968479434702884) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 6125057705276382412822) (lf 15638257831) (lf 15638257831)) (lf 1008905283517022260)) (node (node (lf 57727649128487) (lf 963870384137617462) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344237589254090412032012) (lf 1098986071620747332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1693417238545760312) (lf 13288210502) (lf 1693417238545760312) (lf 1693417238545760312)) (lf 116556554731587))) (node (node (node (lf 10134610055) (lf 954849988058611742) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508519) (lf 10403020812) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191327264458147414166) (lf 738665108900970504) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3342663) (lf 8560262135479863541828) (lf 3342663) (lf 3342663))) (node (node (lf 10035389073414974177288) (lf 954862082686615592) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1548349) (lf 16845553686) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 7305739393590442262542) (lf 778319) (lf 778319)) (lf 963849490866397200)) (node (node (lf 1269899) (lf 8265096203806836424750) (lf 1269899) (lf 1269899)) (node (lf 118210990497927) (lf 1130531060959739942) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911023) (lf 1153056754604359702) (lf 16040911023) (lf 16040911023)) (lf 105558217089088)) (node (node (lf 1400971) (lf 7896161332227578953792) (lf 1400971) (lf 1400971)) (node (lf 53331750412361) (lf 1107994370387132486) (lf 53331750412361) (lf 53331750412361)) (node (lf 3482023) (lf 17181638744) (lf 3482023) (lf 3482023)) (lf 7822131135164449013776)))) (node (node (node (node (lf 1204359) (lf 783705508321542160) (lf 1204359) (lf 1204359)) (node (lf 855780147877691534) (lf 123153624596556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327135158341) (lf 140751985139800) (lf 64327135158341) (lf 64327135158341)) (node (lf 3473693) (lf 828753594659766310) (lf 3473693) (lf 3473693))) (node (node (lf 1006739467) (lf 7084369466302363254814) (lf 1006739467) (lf 1006739467)) (node (lf 9076626847213796245654) (lf 1130538755796418572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493385) (lf 972852292208951304) (lf 123709622493385) (lf 123709622493385)) (node (lf 3440987) (lf 1153056759033544792) (lf 3440987) (lf 3440987))) (node (node (lf 5704687637) (lf 109959484866600) (lf 5704687637) (lf 5704687637)) (node (lf 12953575607) (lf 16845684774) (lf 12953575607) (lf 12953575607)) (node (lf 140752589652184) (lf 134150351650836) (lf 140752589652184) (lf 140752589652184)) (lf 95668450738216)) (node (node (lf 1368227) (lf 98964368621620) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 138004682096688) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443654324) (lf 135251071254566) (lf 16443654324) (lf 16443654324)) (lf 963880284506996808))) (node (node (node (lf 4630618117) (lf 7379562399781945344016) (lf 4630618117) (lf 4630618117)) (node (lf 12282405043) (lf 16845438984) (lf 12282405043) (lf 12282405043)) (node (lf 134704470204565) (lf 78074452492296) (lf 134704470204565) (lf 134704470204565)) (node (lf 3227943) (lf 1098997064119550000) (lf 3227943) (lf 3227943))) (node (node (lf 43433863667727) (lf 7822320294045380313118) (lf 43433863667727) (lf 43433863667727)) (node (lf 532537) (lf 972862741193359374) (lf 532537) (lf 532537)) (node (lf 1827019) (lf 108861046964236) (lf 1827019) (lf 1827019)) (lf 3342697)) (node (node (lf 118209782145171) (lf 7896017207143898185774) (lf 118209782145171) (lf 118209782145171)) (node (lf 140750441922748) (lf 16846340214) (lf 140750441922748) (lf 140750441922748)) (node (lf 7449944167) (lf 1153055654958497812) (lf 7449944167) (lf 7449944167)) (lf 95668450983982)) (node (node (lf 127005338427527) (lf 7896107283534492270646) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595131529) (lf 1130538758749208632) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986913369) (lf 130854232637496) (lf 7986913369) (lf 7986913369)) (lf 116561319460942))) (node (node (node (lf 1543577607) (lf 1008885487811280912) (lf 1543577607) (lf 1543577607)) (node (lf 101716973625493) (lf 1071941932593037320) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 90169080578056) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3506497) (lf 140749837041720) (lf 3506497) (lf 3506497))) (node (node (lf 1187857) (lf 819750793317302312) (lf 1187857) (lf 1187857)) (node (lf 2056381) (lf 891797948303196180) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 9530114062) (lf 8389369933) (lf 8389369933)) (lf 3383707)) (node (node (lf 3825377289) (lf 864786794288775214) (lf 3825377289) (lf 3825377289)) (node (lf 117111478853765) (lf 137999849750566) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781959) (lf 8560027923010472411158) (lf 16577781959) (lf 16577781959)) (lf 954863187500105782)) (node (node (lf 31339370061861) (lf 7822320312737077985344) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535523106831) (lf 140750642962500) (lf 44535523106831) (lf 44535523106831)) (node (lf 1711436585662906428) (lf 135253218738246) (lf 1711436585662906428) (lf 1711436585662906428)) (lf 117656066375747))) (node (node (node (lf 13355901063) (lf 6641611579735509680158) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855638) (lf 85221546786828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1044909887320358920) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3359055) (lf 972886377069412422) (lf 3359055) (lf 3359055))) (node (node (lf 79724123619464) (lf 864791188308672552) (lf 79724123619464) (lf 79724123619464)) (node (lf 499765) (lf 85222217875478) (lf 499765) (lf 499765)) (node (lf 15101321375) (lf 7969885230639977381902) (lf 15101321375) (lf 15101321375)) (lf 864780749256523806)) (node (node (lf 1279072875734794252) (lf 7084369478396991160372) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 1035937878814244998) (lf 1130537658029604902) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17248936169) (lf 107763145932836) (lf 17248936169) (lf 17248936169)) (lf 954868679756505152)) (node (node (lf 1400973) (lf 963875881695756352) (lf 1400973) (lf 1400973)) (node (lf 44535388905489) (lf 138003205521488) (lf 44535388905489) (lf 44535388905489)) (node (lf 3178761) (lf 17181769832) (lf 3178761) (lf 3178761)) (lf 783705503087001616)))) (node (node (node (node (lf 1335435) (lf 7822230214356251344912) (lf 1335435) (lf 1335435)) (node (lf 1071961176664227982) (lf 1008923970718318670) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135043605) (lf 1130538761970434152) (lf 64327135043605) (lf 64327135043605)) (node (lf 3408159) (lf 8560118003799113007142) (lf 3408159) (lf 3408159))) (node (node (lf 11476787339) (lf 7822239229252087496734) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558581) (lf 10403037198) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 8560262102494514708488) (lf 778333) (lf 778333)) (lf 3318163)) (node (node (lf 116558232961156) (lf 123151745384488) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819292319) (lf 13154607172) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 7969822183543728963604) (lf 1892547) (lf 1892547)) (lf 10939367464)) (node (node (lf 10773132748219717271556) (lf 98964368638004) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 57730333810761) (lf 17181138992) (lf 57730333810761) (lf 57730333810761)) (node (lf 974903) (lf 13288128560) (lf 974903) (lf 974903)) (lf 5235114051))) (node (node (node (lf 9463472261) (lf 7896071233846752313360) (lf 9463472261) (lf 9463472261)) (node (lf 16308953267) (lf 137997836484616) (lf 16308953267) (lf 16308953267)) (node (lf 9002984002601856041108) (lf 1152999579059339272) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211569) (lf 7969876246530466807864) (lf 3211569) (lf 3211569))) (node (node (lf 96216999387275) (lf 86866653708318) (lf 96216999387275) (lf 96216999387275)) (node (lf 105565532897460) (lf 1098963530759962638) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728667) (lf 17181016076) (lf 1728667) (lf 1728667)) (lf 3408249)) (node (node (lf 118209782145159) (lf 7379517380278345973806) (lf 118209782145159) (lf 118209782145159)) (node (lf 581699) (lf 90170355744804) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 10066722838) (lf 7449927751) (lf 7449927751)) (lf 1008913530592428078)) (node (node (lf 1035927981061849222) (lf 963870381587398710) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1044945627757707400) (lf 107762542051396) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986683961) (lf 108864805060676) (lf 7986683961) (lf 7986683961)) (lf 123151745400899))) (node (node (node (lf 4764852231) (lf 963849493416689680) (lf 4764852231) (lf 4764852231)) (node (lf 6936804533563976614036) (lf 1107970729612066824) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 107761266884616) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195205) (lf 1153055657374416952) (lf 3195205) (lf 3195205))) (node (node (lf 26939175854089) (lf 95662746484776) (lf 26939175854089) (lf 26939175854089)) (node (lf 2056383) (lf 972862741596012564) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 135249460641806) (lf 1826911) (lf 1826911)) (lf 3506559)) (node (node (lf 1261038683465875464) (lf 95662746730542) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 954873085387358340) (lf 1130511269750145062) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1908841) (lf 828744800177422358) (lf 1908841) (lf 1908841)) (lf 963877534855512118)) (node (node (lf 57728185999397) (lf 105558351380544) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028197523471) (lf 972886381565771846) (lf 61028197523471) (lf 61028197523471)) (node (lf 210014103650366) (lf 15972810832) (lf 210014103650366) (lf 210014103650366)) (lf 123158389555296))) (node (node (node (lf 2751602697) (lf 783713201815928862) (lf 2751602697) (lf 2751602697)) (node (lf 101717107957911) (lf 882790748511567884) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288983) (lf 8560117987306438590472) (lf 6510288983) (lf 6510288983)) (node (lf 3178833) (lf 8781623065464292442182) (lf 3178833) (lf 3178833))) (node (node (lf 1204243) (lf 1008906378532012072) (lf 1204243) (lf 1204243)) (node (lf 1581245) (lf 891797948437413910) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600517712) (lf 6789077440436839301140) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 900827138461597726)) (node (node (lf 1288081174635470862) (lf 7896071253637961613364) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 44535120453701) (lf 138001057775664) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577896691) (lf 127554355527716) (lf 16577896691) (lf 16577896691)) (lf 1008911880586788928)) (node (node (lf 103365502861452) (lf 109959484899400) (lf 103365502861452) (lf 103365502861452)) (node (lf 12396576851988690042896) (lf 138004682096720) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326217) (lf 17181884534) (lf 3326217) (lf 3326217)) (lf 79170072018960))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6715398548333900709904) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 61026049810447) (lf 963880279742267464) (lf 61026049810447) (lf 61026049810447)) (node (lf 14430150867) (lf 17181139024) (lf 14430150867) (lf 14430150867)) (node (lf 3408145) (lf 882795691481890852) (lf 3408145) (lf 3408145))) (node (node (lf 110510650499205) (lf 7084360459103108497438) (lf 110510650499205) (lf 110510650499205)) (node (lf 101717107859607) (lf 1044920335097200652) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 7969876220142187741192) (lf 5973385289) (lf 5973385289)) (node (lf 3424597) (lf 1098997064119550032) (lf 3424597) (lf 3424597))) (node (node (lf 12013723795) (lf 1008911876090232872) (lf 12013723795) (lf 12013723795)) (node (lf 4362592287) (lf 1130534358420930582) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490649) (lf 101165002326036) (lf 141302345490649) (lf 141302345490649)) (lf 954852741804097566)) (node (node (lf 999903581552459926) (lf 7822320306140008218676) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874311) (lf 10402529328) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007157) (lf 11140464678) (lf 2007157) (lf 2007157)) (lf 109956263641155))) (node (node (node (lf 1089541) (lf 7379517363785671557136) (lf 1089541) (lf 1089541)) (node (lf 35737416572945) (lf 698134917183275016) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400518164) (lf 140754334629998) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3178789) (lf 1153056755678101542) (lf 3178789) (lf 3178789))) (node (node (lf 9731940491) (lf 864777994974527518) (lf 9731940491) (lf 9731940491)) (node (lf 3825655849) (lf 85221681004558) (lf 3825655849) (lf 3825655849)) (node (lf 1558297154291384394) (lf 1153055654153191432) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3514795)) (node (node (lf 1237015) (lf 963886874261880872) (lf 1237015) (lf 1237015)) (node (lf 1441187619047702576) (lf 2056272) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 972858889278717972) (lf 7852597349) (lf 7852597349)) (lf 123158389325864)) (node (node (lf 1368103) (lf 864791189248278582) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 138001057972280) (lf 128106595147973) (lf 128106595147973)) (node (lf 135805189939383) (lf 16509747248) (lf 135805189939383) (lf 135805189939383)) (lf 117660831105100))) (node (node (node (lf 11074117765) (lf 900799098633388048) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 1130512367248523272) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 666607517010395144) (lf 48934106488855) (lf 48934106488855)) (node (lf 3359031) (lf 9076689898154307928120) (lf 3359031) (lf 3359031))) (node (node (lf 96217938911367) (lf 963857187447881758) (lf 96217938911367) (lf 96217938911367)) (node (lf 499763) (lf 738675560972320788) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 140746884251660) (lf 6510321749) (lf 6510321749)) (lf 3375485)) (node (node (lf 963870386419851398) (lf 819750798014988334) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1663171) (lf 972867689868099620) (lf 1663171) (lf 1663171)) (node (lf 16040927463) (lf 130851950936086) (lf 16040927463) (lf 16040927463)) (lf 954862082686738484)) (node (node (lf 57727112241189) (lf 100063880265782) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214667) (lf 1130531062973005892) (lf 5302214667) (lf 5302214667)) (node (lf 1693418338862825528) (lf 134153572876356) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 963886874261880899))) (node (node (node (lf 10134560903) (lf 864777994169024542) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424645268) (lf 698139315498287116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 130851011411976) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211591) (lf 1044942872669454404) (lf 3211591) (lf 3211591))) (node (node (lf 44533509398541) (lf 864790088797028392) (lf 44533509398541) (lf 44533509398541)) (node (lf 2056363) (lf 1130537656821645332) (lf 2056363) (lf 2056363)) (node (lf 6376054863) (lf 1044913185855242254) (lf 6376054863) (lf 6376054863)) (lf 900827137522073616)) (node (node (lf 1261056277933621256) (lf 963865983540903982) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 98531217821732469624815622) (lf 972868789379727398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1957999) (lf 972859988790345750) (lf 1957999) (lf 1957999)) (lf 900825483422752832)) (node (node (lf 57728185999369) (lf 963875879145553984) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523156041) (lf 1130534361642156102) (lf 44535523156041) (lf 44535523156041)) (node (lf 3219847) (lf 130856380121176) (lf 3219847) (lf 3219847)) (lf 7084261372214724771856)))) (node (node (node (node (lf 1335429) (lf 7822203192758487072784) (lf 1335429) (lf 1335429)) (node (lf 105015105872015) (lf 963886874261880908) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1130534362850115672) (lf 14430134419) (lf 14430134419)) (node (lf 3375389) (lf 8560118002699601379364) (lf 3375389) (lf 3375389))) (node (node (lf 109960357789828) (lf 7822230222052832739358) (lf 109960357789828) (lf 109960357789828)) (node (lf 7010591510958326464662) (lf 1098963530625744908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509781) (lf 7969885227341442498568) (lf 123709622509781) (lf 123709622509781)) (node (lf 3490135) (lf 140753863868496) (lf 3490135) (lf 3490135))) (node (node (lf 1220629) (lf 954873077803057192) (lf 1220629) (lf 1220629)) (node (lf 4228243487) (lf 11007123492) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 118757188632596) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 89620801880094)) (node (node (lf 319523) (lf 98961281613876) (lf 319523) (lf 319523)) (node (lf 57729259986953) (lf 127553751547952) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727329169461) (lf 118758396592166) (lf 68727329169461) (lf 68727329169461)) (lf 954873077803057219))) (node (node (node (lf 4630585349) (lf 7896026197850478526480) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 1130484879457419272) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 5460866824533992112136) (lf 134704738771141) (lf 134704738771141)) (node (lf 3326245) (lf 140750776483888) (lf 3326245) (lf 3326245))) (node (node (lf 25840603766799) (lf 8265006123018195828766) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825639465) (lf 891797947900542990) (lf 3825639465) (lf 3825639465)) (node (lf 2056413) (lf 666609716033650700) (lf 2056413) (lf 2056413)) (lf 3211625)) (node (node (lf 47832447049751) (lf 123153624596520) (lf 47832447049751) (lf 47832447049751)) (node (lf 141300197728441) (lf 15973179502) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 8781623037976501747732) (lf 7852564517) (lf 7852564517)) (lf 819750794189783086)) (node (node (lf 88859811120685952352403462) (lf 900819986133090358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 1130534360702631992) (lf 128106595147913) (lf 128106595147913)) (node (lf 1112522164304265398) (lf 12348686392) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 13087244364))) (node (node (node (lf 13221798021) (lf 79173159321616) (lf 13221798021) (lf 13221798021)) (node (lf 103916265447589) (lf 1130522262853320712) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 6789077433839769534472) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 1071957873766563896) (lf 3350935) (lf 3350935))) (node (node (lf 783713206245908618) (lf 954849990743326750) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1548467) (lf 137998641790996) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 9529851918) (lf 6241820749) (lf 6241820749)) (lf 3506557)) (node (node (lf 3825393673) (lf 7822284274044454305838) (lf 3825393673) (lf 3825393673)) (node (lf 97926090784102505085681668) (lf 1107975678689460260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577847527) (lf 738672805482364950) (lf 16577847527) (lf 16577847527)) (lf 1008913530995081268)) (node (node (lf 31338833174537) (lf 1008906380411404342) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249052440094493458444) (lf 1130537660042870852) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2056435) (lf 118760544075846) (lf 2056435) (lf 2056435)) (lf 116561319788628))) (node (node (node (lf 11208351879) (lf 963857187447570462) (lf 11208351879) (lf 11208351879)) (node (lf 65424767508503) (lf 738675560435449868) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061571222) (lf 747672308155727880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3375437) (lf 8781623064364780814404) (lf 3375437) (lf 3375437))) (node (node (lf 10035389090457605734408) (lf 963869282075574312) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362575925) (lf 738675561106538518) (lf 4362575925) (lf 4362575925)) (node (lf 6375989279) (lf 828740402130911246) (lf 6375989279) (lf 6375989279)) (lf 79173159247888)) (node (node (lf 156136825323532) (lf 8265105211006091182126) (lf 156136825323532) (lf 156136825323532)) (node (lf 127008023044231) (lf 1071947981182058534) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040902830) (lf 91270471270436) (lf 16040902830) (lf 16040902830)) (lf 107215269232704)) (node (node (lf 11745452171) (lf 8265096213702441074752) (lf 11745452171) (lf 11745452171)) (node (lf 44535523123217) (lf 1130538759688732742) (lf 44535523123217) (lf 44535523123217)) (node (lf 3514795) (lf 130857453863016) (lf 3514795) (lf 3514795)) (lf 7895918111459421437968)))) (node (node (node (node (lf 1335431) (lf 7084360451406527102992) (lf 1335431) (lf 1335431)) (node (lf 1071961176664260774) (lf 963886874261880910) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327403610181) (lf 1071984265065775208) (lf 64327403610181) (lf 64327403610181)) (node (lf 3490077) (lf 91264834207782) (lf 3490077) (lf 3490077))) (node (node (lf 9814001136676590682123) (lf 7379517371482252951582) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 9076653869361651826838) (lf 140754333827084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123159866687700) (lf 1044909887320621064) (lf 123159866687700) (lf 123159866687700)) (node (lf 3473755) (lf 1153056760509939822) (lf 3473755) (lf 3473755))) (node (node (lf 117110136283283) (lf 5235114024) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575599) (lf 1269808) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 135249863294996) (lf 843877) (lf 843877)) (lf 107214061027368)) (node (node (lf 1400995) (lf 954862082686828596) (lf 1400995) (lf 1400995)) (node (lf 57730333745221) (lf 138005084799024) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443408564) (lf 17181229094) (lf 16443408564) (lf 16443408564)) (lf 1008916280780783688))) (node (node (node (lf 2483200005) (lf 864770298393133072) (lf 2483200005) (lf 2483200005)) (node (lf 12148170899) (lf 738675560167014408) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406084) (lf 639585917098639368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3309863) (lf 140753461166128) (lf 3309863) (lf 3309863))) (node (node (lf 81605370723237347941498886) (lf 7896107270340352737310) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 466985) (lf 1044920335231418382) (lf 466985) (lf 466985)) (node (lf 2056415) (lf 9395896332) (lf 2056415) (lf 2056415)) (lf 3482023)) (node (node (lf 100615985488007) (lf 8264952088618760306734) (lf 100615985488007) (lf 100615985488007)) (node (lf 140750441922744) (lf 2097307) (lf 140750441922744) (lf 140750441922744)) (node (lf 7986815079) (lf 1153056754470141972) (lf 7986815079) (lf 7986815079)) (lf 954858784151855150)) (node (node (lf 819750800901554310) (lf 8265042165009354391606) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668906121) (lf 140749837656120) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986913337) (lf 134152767569976) (lf 7986913337) (lf 7986913337)) (lf 117658683621454))) (node (node (node (lf 2617319431) (lf 79173159338000) (lf 2617319431) (lf 2617319431)) (node (lf 134702591025317) (lf 1130534357481406472) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215052822) (lf 91268592222216) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3522881) (lf 8560262128882793775160) (lf 3522881) (lf 3522881))) (node (node (lf 9346855575561) (lf 864786790262095912) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564851) (lf 1130512368053829652) (lf 1564851) (lf 1564851)) (node (lf 761933) (lf 118756785979406) (lf 761933) (lf 761933)) (lf 3408255)) (node (node (lf 5972860937) (lf 900815588086579246) (lf 5972860937) (lf 5972860937)) (node (lf 116561655931074) (lf 828753601303609382) (lf 116561655931074) (lf 116561655931074)) (node (lf 16577781927) (lf 747680006884605974) (lf 16577781927) (lf 16577781927)) (lf 954863182198366262)) (node (node (lf 26940786647049) (lf 7896107289032050409536) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806735) (lf 140754334285892) (lf 61028331806735) (lf 61028331806735)) (node (lf 210014640652382) (lf 17181491270) (lf 210014640652382) (lf 210014640652382)) (lf 117660831416406))) (node (node (node (lf 13356032135) (lf 6715398556030482104350) (lf 13356032135) (lf 13356032135)) (node (lf 93696104703966975552176150) (lf 137998104920076) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777753) (lf 7231952413996934955016) (lf 1777753) (lf 1777753)) (node (lf 3408207) (lf 1044943972181082182) (lf 3408207) (lf 3408207))) (node (node (lf 9731948684) (lf 900819985864507432) (lf 9731948684) (lf 9731948684)) (node (lf 8389107765) (lf 828747553654112278) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 8781623034677966864398) (lf 14967038111) (lf 14967038111)) (lf 864777994370547742)) (node (node (lf 1302559) (lf 8264961099116549947444) (lf 1302559) (lf 1302559)) (node (lf 8486466154191170060422) (lf 1107976778201088038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105577) (lf 108862657576996) (lf 2105577) (lf 2105577)) (lf 954870336271843392)) (node (node (lf 1548453) (lf 1008911877969543232) (lf 1548453) (lf 1548453)) (node (lf 53331750395921) (lf 127553751547984) (lf 53331750395921) (lf 53331750395921)) (node (lf 3211529) (lf 135255903092846) (lf 3211529) (lf 3211529)) (lf 819734300642836496)))) (node (node (node (node (lf 1597579) (lf 7896017190651223769104) (lf 1597579) (lf 1597579)) (node (lf 8781505959233624260750) (lf 117656066375758) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400632900) (lf 1099009161364930670) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3440927) (lf 972868784883367974) (lf 3440927) (lf 3440927))) (node (node (lf 13624270987) (lf 7896026205547059920926) (lf 13624270987) (lf 13624270987)) (node (lf 3825655861) (lf 16845488142) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 8781623031379431981064) (lf 761939) (lf 761939)) (lf 3375457)) (node (node (lf 116560313360530) (lf 8322121768) (lf 116560313360530) (lf 116560313360530)) (node (lf 12819226783) (lf 16845930564) (lf 12819226783) (lf 12819226783)) (node (lf 1892515) (lf 9002839851673342902292) (lf 1892515) (lf 1892515)) (lf 13086851112)) (node (node (lf 10773348921001831055364) (lf 8265105214304626065460) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 48933703852041) (lf 882806692436803640) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986667575) (lf 655408) (lf 7986667575) (lf 7986667575)) (lf 13086867532))) (node (node (node (lf 10000343173) (lf 8265006115321614434320) (lf 10000343173) (lf 10000343173)) (node (lf 8929043885775664726162) (lf 828747552714588168) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 5534689829625983565832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244337) (lf 1153029269094957112) (lf 3244337) (lf 3244337))) (node (node (lf 87420906365063) (lf 963857187447865374) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416630964) (lf 1107970730014720014) (lf 12416630964) (lf 12416630964)) (node (lf 2056395) (lf 828739302619283468) (lf 2056395) (lf 2056395)) (lf 3424633)) (node (node (lf 819742003734659206) (lf 819750794793762862) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 614467) (lf 828752501791981604) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 101165136543766) (lf 7449927719) (lf 7449927719)) (lf 95668451377198)) (node (node (lf 8486322024707295297670) (lf 1008906378532192310) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262138234951729288) (lf 138001863278660) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7852597337) (lf 13153992772) (lf 7852597337) (lf 7852597337)) (lf 123158389325902))) (node (node (node (lf 2617434119) (lf 1008885489690476560) (lf 2617434119) (lf 2617434119)) (node (lf 9002857885867424759972) (lf 1130538755527983112) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 108860778528776) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227973) (lf 891820483728162884) (lf 3227973) (lf 3227973))) (node (node (lf 44531361898505) (lf 954858784151683112) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466539) (lf 1044920335634071572) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 17181032462) (lf 6510338135) (lf 6510338135)) (lf 3539327)) (node (node (lf 1261056275651919880) (lf 954858784151928878) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 116561454579844) (lf 891803996086911014) (lf 116561454579844) (lf 116561454579844)) (node (lf 7047028777) (lf 7969822184643240591382) (lf 7047028777) (lf 7047028777)) (lf 1008913531129298998)) (node (node (lf 57727112224777) (lf 963875879145537600) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929465414) (lf 1130522267014070342) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1720439936224313406) (lf 16375513168) (lf 1720439936224313406) (lf 1720439936224313406)) (lf 711647908646338576))) (node (node (node (lf 4899086345) (lf 7822203200455068467230) (lf 4899086345) (lf 4899086345)) (node (lf 135802102669491) (lf 891797947766325260) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288983) (lf 9076626821371245559816) (lf 6510288983) (lf 6510288983)) (node (lf 3211601) (lf 1153040265150922822) (lf 3211601) (lf 3211601))) (node (node (lf 1543675923) (lf 105558217064488) (lf 1543675923) (lf 1543675923)) (node (lf 1548469) (lf 1130512368188047382) (lf 1548469) (lf 1548469)) (node (lf 1585320401457348696) (lf 675621313334919188) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 86866519416862)) (node (node (lf 105014031999119) (lf 8265006135112823734324) (lf 105014031999119) (lf 105014031999119)) (node (lf 48933166964805) (lf 107762541953072) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577880275) (lf 130852890460196) (lf 16577880275) (lf 16577880275)) (lf 1008913531800387648)) (node (node (lf 1433647) (lf 963880277192065096) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502259728) (lf 134150821412944) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3522827) (lf 747687701318516772) (lf 3522827) (lf 3522827)) (lf 954842291477217296))))) (node (node (node (node (node (lf 1106053) (lf 7084333429808762830864) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 1008916276016054344) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 17181925456) (lf 16309199059) (lf 16309199059)) (node (lf 3457297) (lf 1044925280483147812) (lf 3457297) (lf 3457297))) (node (node (lf 79174032212100) (lf 7379508364282998194206) (lf 79174032212100) (lf 79174032212100)) (node (lf 135802102669479) (lf 1130531059214909452) (lf 135802102669479) (lf 135802102669479)) (node (lf 729173) (lf 8560172030501967134728) (lf 729173) (lf 729173)) (node (lf 3359063) (lf 140751984590928) (lf 3359063) (lf 3359063))) (node (node (lf 14161207443) (lf 105561438289960) (lf 14161207443) (lf 14161207443)) (node (lf 532543) (lf 1098963531296833558) (lf 532543) (lf 532543)) (node (lf 141302345474265) (lf 107762072190996) (lf 141302345474265) (lf 141302345474265)) (lf 954849988058832926)) (node (node (lf 999903581552459918) (lf 7896107282434980642868) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120453641) (lf 16844980272) (lf 44535120453641) (lf 44535120453641)) (node (lf 8389566549) (lf 101166210285606) (lf 8389566549) (lf 8389566549)) (lf 109964249628744))) (node (node (node (lf 872488965) (lf 819734302119346192) (lf 872488965) (lf 872488965)) (node (lf 1369121227842846736) (lf 1130480481410842632) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 119311307530437) (lf 1130538762775740532) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195173) (lf 101160438923312) (lf 3195173) (lf 3195173))) (node (node (lf 9731940485) (lf 864777995108745246) (lf 9731940485) (lf 9731940485)) (node (lf 466999) (lf 828747553117241358) (lf 466999) (lf 466999)) (node (lf 1827037) (lf 1153056753664835592) (lf 1827037) (lf 1827037)) (lf 3539297)) (node (node (lf 3691241495) (lf 116556554731560) (lf 3691241495) (lf 3691241495)) (node (lf 1441187619047669808) (lf 14496784472) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 1044916484390387732) (lf 7047258181) (lf 7047258181)) (lf 10939760680)) (node (node (lf 30239724216359) (lf 7896071254737473241142) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 1130522266074546232) (lf 110514274869385) (lf 110514274869385)) (node (lf 135805928259798) (lf 2097200) (lf 135805928259798) (lf 135805928259798)) (lf 123158389325900))) (node (node (node (lf 13221601413) (lf 79170072313872) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 85221278613512) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 7969660047360073564168) (lf 65426915254295) (lf 65426915254295)) (node (lf 3408183) (lf 1153030368606601272) (lf 3408183) (lf 3408183))) (node (node (lf 6420178585566483398790) (lf 1008893184392675358) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 516147) (lf 747682760227078164) (lf 516147) (lf 516147)) (node (lf 6510321741) (lf 675618012652552206) (lf 6510321741) (lf 6510321741)) (lf 3391869)) (node (node (lf 1543675913) (lf 7379562416274619760686) (lf 1543675913) (lf 1543675913)) (node (lf 1728707) (lf 1044925283906158628) (lf 1728707) (lf 1728707)) (node (lf 16577798375) (lf 135249997512726) (lf 16577798375) (lf 16577798375)) (lf 963869287243235380)) (node (node (lf 31339370061863) (lf 8265096208204882935862) (lf 31339370061863) (lf 31339370061863)) (node (lf 13624688778) (lf 1071964473856475204) (lf 13624688778) (lf 13624688778)) (node (lf 1693418338862694456) (lf 135253084520516) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 1008922877850550356))) (node (node (node (lf 11208302727) (lf 900806791724859422) (lf 11208302727) (lf 11208302727)) (node (lf 1499191) (lf 1130484879725854732) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 135249057988616) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227975) (lf 1098986069003206724) (lf 3227975) (lf 3227975))) (node (node (lf 44533509398537) (lf 900818886352863272) (lf 44533509398537) (lf 44533509398537)) (node (lf 2056347) (lf 1130538756333289492) (lf 2056347) (lf 2056347)) (node (lf 778327) (lf 1107963581577953294) (lf 778327) (lf 778327)) (lf 107212048007184)) (node (node (lf 1302683) (lf 1008901980485697582) (lf 1302683) (lf 1302683)) (node (lf 98531217821735768159698950) (lf 1130522264866586662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 140747555340310) (lf 7449960527) (lf 7449960527)) (lf 900827140743299136)) (node (node (lf 3154468875) (lf 1008911876090347584) (lf 3154468875) (lf 3154468875)) (node (lf 53331750412365) (lf 1098987171132375110) (lf 53331750412365) (lf 53331750412365)) (node (lf 3350935) (lf 134154915053656) (lf 3350935) (lf 3350935)) (lf 711647911062257680)))) (node (node (node (node (lf 1597573) (lf 7895990169053459496976) (lf 1597573) (lf 1597573)) (node (lf 131404458746023) (lf 1008922871206674508) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309182611) (lf 1130537661385048152) (lf 16309182611) (lf 16309182611)) (node (lf 3391773) (lf 9002893903664964468772) (lf 3391773) (lf 3391773))) (node (node (lf 109960827576454) (lf 8264952079822667284510) (lf 109960827576454) (lf 109960827576454)) (node (lf 9076653869361651925158) (lf 1130537656284774412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441764553) (lf 8560181037701221892104) (lf 119311441764553) (lf 119311441764553)) (node (lf 3359067) (lf 140753998102608) (lf 3359067) (lf 3359067))) (node (node (lf 434197) (lf 963880277192015912) (lf 434197) (lf 434197)) (node (lf 516143) (lf 16845668388) (lf 516143) (lf 516143)) (node (lf 140752589668572) (lf 127553281785876) (lf 140752589668572) (lf 140752589668572)) (lf 86869740642334)) (node (node (lf 417827) (lf 963869282075770932) (lf 417827) (lf 417827)) (node (lf 48933703852101) (lf 138004279394352) (lf 48933703852101) (lf 48933703852101)) (node (lf 134706483601589) (lf 127554489745446) (lf 134706483601589) (lf 134706483601589)) (lf 954873085252239432))) (node (node (node (lf 1409392645) (lf 8264961079325340647440) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 1130485978969063432) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 76974940848136) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162407) (lf 127550328799280) (lf 3162407) (lf 3162407))) (node (node (lf 43432789811215) (lf 864777998195752990) (lf 43432789811215) (lf 43432789811215)) (node (lf 466997) (lf 1130512367651176462) (lf 466997) (lf 466997)) (node (lf 1810587) (lf 9395634188) (lf 1810587) (lf 1810587)) (lf 3228009)) (node (node (lf 100615985488019) (lf 7379508373079091216430) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115624304824) (lf 16846274670) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 9076770943156391444500) (lf 6778560549) (lf 6778560549)) (lf 878307492130979886)) (node (node (lf 100617059360903) (lf 900819986267308086) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 1098979474550980664) (lf 128107668906181) (lf 128107668906181)) (node (lf 135805122822326) (lf 118759604551736) (lf 135805122822326) (lf 135805122822326)) (lf 116559171977294))) (node (node (node (lf 1105927) (lf 954842291477528592) (lf 1105927) (lf 1105927)) (node (lf 103916265447573) (lf 1044920334828765192) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 675614716265152520) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3375425) (lf 1098979471933440056) (lf 3375425) (lf 3375425))) (node (node (lf 783713206245908614) (lf 963857189998084126) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1548459) (lf 828747553519894548) (lf 1548459) (lf 1548459)) (node (lf 8389369941) (lf 101164599672846) (lf 8389369941) (lf 8389369941)) (lf 3539325)) (node (node (lf 5972877321) (lf 7896071250339426730030) (lf 5972877321) (lf 5972877321)) (node (lf 97926681079912863791333380) (lf 140748495478820) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 7231862349700968775702) (lf 16040911047) (lf 16040911047)) (lf 98966986260532)) (node (node (lf 57728185999399) (lf 900825483691229248) (lf 57728185999399) (lf 57728185999399)) (node (lf 52232238784583) (lf 1107993270875504708) (lf 52232238784583) (lf 52232238784583)) (node (lf 1711436585662906428) (lf 127556637229126) (lf 1711436585662906428) (lf 1711436585662906428)) (lf 1008923977362178134))) (node (node (node (lf 13355835527) (lf 1008893184392364062) (lf 13355835527) (lf 13355835527)) (node (lf 65424633159703) (lf 747682759690207244) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076770979996205891734) (lf 747672310303211528) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3391821) (lf 9076770969544670511172) (lf 3391821) (lf 3391821))) (node (node (lf 79724190736521) (lf 1008905279020367912) (lf 79724190736521) (lf 79724190736521)) (node (lf 532541) (lf 747682760361295894) (lf 532541) (lf 532541)) (node (lf 778271) (lf 8781478919489890746382) (lf 778271) (lf 778271)) (lf 107212048400400)) (node (node (lf 156136825651220) (lf 963865986091106350) (lf 156136825651220) (lf 156136825651220)) (node (lf 1035945575462789314) (lf 1130534359494672422) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1958121) (lf 11006246948) (lf 1958121) (lf 1958121)) (lf 105558351306816)) (node (node (lf 11476967565) (lf 954868682440998976) (lf 11476967565) (lf 11476967565)) (node (lf 53331750412305) (lf 140754334302278) (lf 53331750412305) (lf 53331750412305)) (node (lf 3547567) (lf 134155988795496) (lf 3547567) (lf 3547567)) (lf 8264852992934283558928)))) (node (node (node (node (lf 1597575) (lf 810727102864588816) (lf 1597575) (lf 1597575)) (node (lf 1071952929991475342) (lf 1008922871206674510) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48933972254741) (lf 1130534363923857512) (lf 48933972254741) (lf 48933972254741)) (node (lf 3522845) (lf 1044926379994775590) (lf 3522845) (lf 3522845))) (node (node (lf 9597722763) (lf 819741998700740638) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 698139315632504846) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311374647496) (lf 1071931485487497224) (lf 119311374647496) (lf 119311374647496)) (lf 3490139)) (node (node (lf 117110136283269) (lf 116553870311464) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575583) (lf 2056240) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 17181081620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 107214463729704)) (node (node (lf 1466531) (lf 963869282075787316) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 135250333057072) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023543) (lf 12348489776) (lf 2023543) (lf 2023543)) (lf 109959484866627))) (node (node (node (lf 4630683653) (lf 864770298527350800) (lf 4630683653) (lf 4630683653)) (node (lf 16308936883) (lf 747682759421771784) (lf 16308936883) (lf 16308936883)) (node (lf 8117540287063797563540) (lf 6789041405042750504968) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 3326247) (lf 140753998102576) (lf 3326247) (lf 3326247))) (node (node (lf 81605370723245044590043142) (lf 8265042151815214858270) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 106115288719541) (lf 1071941932995690510) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 130851279847436) (lf 1826971) (lf 1826971)) (lf 3252619)) (node (node (lf 118208171532423) (lf 810743598760230958) (lf 118208171532423) (lf 118208171532423)) (node (lf 140750441906360) (lf 2097403) (lf 140750441906360) (lf 140750441906360)) (node (lf 7047274567) (lf 90170020102166) (lf 7047274567) (lf 7047274567)) (lf 963865983540813870)) (node (node (lf 1035927981531652258) (lf 900819989354315830) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044953874296258756) (lf 891820488761327684) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986815065) (lf 135252279214136) (lf 7986815065) (lf 7986815065)) (lf 117653516173379))) (node (node (node (lf 4764803079) (lf 954842294161932304) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025301) (lf 1098963530357309448) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 9127198728) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3547567) (lf 9076770962947600744504) (lf 3547567) (lf 3547567))) (node (node (lf 26939175854093) (lf 900815587817930792) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564843) (lf 85222083919892) (lf 1564843) (lf 1564843)) (node (lf 1024093) (lf 127552879132686) (lf 1024093) (lf 1024093)) (lf 3441023)) (node (node (lf 5973155861) (lf 900815588220796974) (lf 5973155861) (lf 5973155861)) (node (lf 954873085387358340) (lf 1130504672680280102) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15503777959) (lf 82468741185558) (lf 15503777959) (lf 15503777959)) (lf 963870386754863158)) (node (node (lf 57727649128485) (lf 8265042170506912530496) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556295) (lf 108862053679174) (lf 61028197556295) (lf 61028197556295)) (node (lf 210014640652350) (lf 14496235600) (lf 210014640652350) (lf 210014640652350)) (lf 123156242071648))) (node (node (node (lf 7305658333200028598407) (lf 7084333437505344225310) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407757334) (lf 828747552983023628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401685) (lf 828737103596027912) (lf 5973401685) (lf 5973401685)) (node (lf 3457359) (lf 140750776565830) (lf 3457359) (lf 3457359))) (node (node (lf 9731948680) (lf 100060658843688) (lf 9731948680) (lf 9731948680)) (node (lf 1024061) (lf 882790749182656534) (lf 1024061) (lf 1024061)) (node (lf 1843297) (lf 1153056754067488782) (lf 1843297) (lf 1843297)) (lf 878307491057238046)) (node (node (lf 1288081172555022350) (lf 7379562419573154644020) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1035945575395639430) (lf 1130538757541249062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 17181819112) (lf 11006509092) (lf 17181819112) (lf 17181819112)) (lf 963875879145463872)) (node (node (lf 1351821) (lf 109956397891656) (lf 1351821) (lf 1351821)) (node (lf 53331750363153) (lf 138004279394384) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227913) (lf 17181818990) (lf 3227913) (lf 3227913)) (lf 864770297587630096)))) (node (node (node (node (lf 1335443) (lf 8264952072126085890064) (lf 1335443) (lf 1335443)) (node (lf 35737416622121) (lf 123153624596558) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762089264516544363790356) (lf 1130537662861443182) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3473695) (lf 1107976775717748774) (lf 3473695) (lf 3473695))) (node (node (lf 1155085) (lf 8264961087021922041886) (lf 1155085) (lf 1155085)) (node (lf 35737953558569) (lf 738675560569667598) (lf 35737953558569) (lf 35737953558569)) (node (lf 761931) (lf 1153040260990173192) (lf 761931) (lf 761931)) (lf 3408225)) (node (node (lf 954862087049461892) (lf 117653516173352) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581121) (lf 13288824902) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1153029266679037972) (lf 1990851) (lf 1990851)) (lf 10939383848)) (node (node (lf 88255274414891845003001860) (lf 963869284625989684) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874249) (lf 1130511270958104632) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986896983) (lf 14496235568) (lf 7986896983) (lf 7986896983)) (lf 116553870311491))) (node (node (node (lf 11074084997) (lf 864770301614358544) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 1130504670667014152) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834291348) (lf 81372987424776) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3309873) (lf 891813886658396216) (lf 3309873) (lf 3309873))) (node (node (lf 96216999387271) (lf 1008893184392658974) (lf 96216999387271) (lf 96216999387271)) (node (lf 12886417590) (lf 1130538755930636302) (lf 12886417590) (lf 12886417590)) (node (lf 1663131) (lf 7969822179145682452492) (lf 1663131) (lf 1663131)) (lf 3449251)) (node (node (lf 963857191810515078) (lf 819750794927980590) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 680003) (lf 882795697320525860) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 108861718052886) (lf 7986798663) (lf 7986798663)) (lf 95665833664558)) (node (node (lf 26940786663461) (lf 100063880249398) (lf 26940786663461) (lf 26940786663461)) (node (lf 1044953874296258696) (lf 972885282054144068) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7852597305) (lf 118760409858116) (lf 7852597305) (lf 7852597305)) (lf 10939760718))) (node (node (node (lf 4764917767) (lf 783713199668396062) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424759956) (lf 140747891343368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 9127460872) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293509) (lf 9076689904751377694788) (lf 3293509) (lf 3293509))) (node (node (lf 44533509398543) (lf 963865983540641832) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466523) (lf 1130531059751780372) (lf 1466523) (lf 1466523)) (node (lf 6510338127) (lf 738668407435853838) (lf 6510338127) (lf 6510338127)) (lf 878288798419763216)) (node (node (lf 1261056277933637652) (lf 963865983540887598) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1630279) (lf 1130512369261789222) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 8560117995003019984918) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 100066497888310)) (node (node (lf 31339370061833) (lf 1008911876090331200) (lf 31339370061833) (lf 31339370061833)) (node (lf 100948774286038799349235726) (lf 1044943975603830854) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248821441) (lf 16509747280) (lf 17248821441) (lf 17248821441)) (lf 6420178585559972954128))) (node (node (node (lf 4899282953) (lf 7895990176750040891422) (lf 4899282953) (lf 4899282953)) (node (lf 105015777091751) (lf 1130512367516958732) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 1153022668803866632) (lf 5973401673) (lf 5973401673)) (node (lf 3244369) (lf 1153049061244076102) (lf 3244369) (lf 3244369))) (node (node (lf 10134659219) (lf 105558351282216) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 85222218137622) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 7969669061156398088212) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 107212987531294)) (node (node (lf 122606218043535) (lf 864790092823658548) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259987013) (lf 138001863180336) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577880243) (lf 134151425392676) (lf 16577880243) (lf 16577880243)) (lf 105564056027200)) (node (node (lf 26941189316623) (lf 1008916274136858696) (lf 26941189316623) (lf 26941189316623)) (node (lf 12396644407632368042000) (lf 138005084799056) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3195149) (lf 6789149506826970382372) (lf 3195149) (lf 3195149)) (lf 963849490866176016))))))
set_option maxRecDepth 524288 in
private def p25448 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd0c03483728c7318e41134fe181a207f4113464b807a02321adc42f06b50b26369864b05913f7e17e82629f6306340e48fb09fbb14ec1ed83629fb70d0c2a483ad06e53f660c98eea887f00f4043443b887612a421f4fd78a8e3c327eac3631fa702d430186668c7318e43174fd18a960ecc2b14fcf8682011c1ac4fcd88ca0a240a04fcb84ae04727cac54906860ea47ca4fc98a3614740114fc784f60ba27e2c1fd0195117e22f86689f57015c7d54fc3832606ea7e0c549074a158a7dfc28703750d6e1a0835a9f7b06342a0826f03553eee2a4834307520dca7dcc57b0b4d0d6e025835a9f6f06342a181aa9f6b152c790435b875e0d6a7d9c42f1e553ec60ff81a89f5f07f40684fad80863caa7d5c33b0a7e110c1b24fa9888216aa141c31b05053e9e0038017085a0d6a7d2c42f0235117e34d863488b7117c22d84c09f473ce43554fa1840206a2238c3390a5610541a8446f88de12c42384f0180ea3c027cfc41706a13e762168f429f370d041ad4f998a7e11341b24f978d3617e214ac06501190a4e14982d50529090e0c582429f1f06347c746338c66180e35b86029f2b118c1ba4f938016001c09e4f91800e04fa7c7c53900ba06aa1b7c34306dd0b361da808e84cb01bc1b9426184ca0b341304f8d9d3605e27c5c4d91f1313c42854eeb80ea3baa7c3c46106dd05160a28d0502aa36ba0a2c15302b234320a0c145002605027c2cf851a1a36bc0a48d429f0b3e14682815119f13e160ab814b1a793e0e26c84930a150a0e13182ba84fb0a0c13e82e89f030c641464e8581fe04fa359c64d0d65393e7278e891d0617047254e4f9c9e3a142df8e489c9f170c2de8e4e823f03fc08f4f7f812e032a2d7c097018d16ae2d585190b5d3afe0b38ebf09813df60c981bd8aaa06f27bdc3151de9144e1a084d906b9144628984a70a213de613986d70c931afc3244f778b52169c145846a9eeb13cc2854f73812e02a27b8c16b0151101e20385829edf025c0644f6d832a07ac0114f5580ae3d527b5c315065d3da62a1836386760d8a7b3c33b00c20d927b2c23305d13d8e025811a9ec3064c2a885229ebf033c2f94f3f870e3cfa7aec0f5011d3d6e2a880670371215e42b88210b0e206a42bc5890b16215a313c0810c4e1b0c2fa463d8d6e18f27acc55f03523d4e06786aa8c731b0431c4f3f9e7e3d4c0404f579e7219ea7aac33b06c6198e04086631ea71b042f94f51802600640644f4f972a16c45cc4f4d97fe3d2e2d88c029e9307a41094f478b0e2b9220ec41d1e8b1b2c342c6bf0d093d0e1a083b100820d6a7a0cddf0b6237722bec5230b9a15f42604f3f867606343178663035616741b24f3d854e0acc4d14f3b8b3a1af636585c70bd317a435e434f86720d3a79cc6c10cc53cde79b8f391b1e06fc6bd4f3983ae072c6b64f379ade36840e28d84833b062c0ce4f3580ca0222799c2b30fed3cc623984969e5f0ce42938391069d090e1218529006a067a796c1e90136031a654cca901ca035c6694ca99952037c65a4f2b81fe046a19bc33709f93ca6184812702f1194e18680b302f517962cc85d48bc713fc19bc3250d461a94329418582ce0612091c4531dca187208ec11d0016048a19ac191007e09540d14091866e0b2c19a408f8122001c047435780960d5a002c0050bca178a1bbc07306ed3c9e27f8f258bb63c8e368869c8c171afc30543778686119c2a983769e43064c14281ba9e3f14a40ce45ad8aa615ec14485ac9e3b08ec1744f1b803204fa78cc0ff02853c5e1a08191009a008a78ac3a50c593c4e0f481fa956f2ae455b84c09e2301341ac4f0f8d86189a786c57b0b593c2e11f82ba8c5b1524783410182020ba22f3c5e70c593c2604e80c886e30d0c1b84f0786860dca782c54f0aae08521dec19307793c061a18f009def3b7c55245ef8c4613fc2f786a6877b06ec2a585570779186677b86189e07159410c4ead8bd6187a33bcead0ced3c062ab83729dff15540dd4efd832606f277dc10502793be607f813c9def1b4c34e4ef583d20862779c5531de30d0c1bb4eef8686155c1bb46018d6e1802339c6d30ce53bb62bd85908cb71b0c32d4eeb8aae06ea343c6d30d0d3ba6307869e8bd717ac33b4ee78d8e1a7a346c6a50d193b962f4868a8cbf197c34d862a9dc7190c35f86109dc3196c36186ac9dbf059c0b580c8928f0c1c18789469dbb162417a85ce9db707a410a4ed99db216f42df8dae9db336c42e08de29b6b36d46f385c31bdd3b5e2f686cc9dab01ec62b4ed38da21b12768c6c71d893b3e17d832e9d8b0bcc7624ecd85ba0872765c195032e0ba2764c3230c2a176a763c5b30b62378a322c06b019117c62f8864504e53b1626b85890b9d3b0e75983229d831944307c6c90c1d061e06281869d7f041c0c24ebd868a0d1c2604ebb845e092275cc2331d6f07a417e82e89d6b135c0b74eb38d8e1942758c4d70b9d3abe31280cf8d8218ba066c0cd0022033a32ac5ef0ca93ab635a86d89d5713bc2ed4ea981fe008a753c167030d3a9620284388d8f1b243634ea382f63a863278e9f8da6186274ec17b1d371b6c310c6a50c411b4636986d09d330be419746158da21b4c32745ed8bda1852302c60f0d921812194c4df09fd0c9e19482c3064d3a5e26582ef02dd140e271830502f11406281849b0a01) (q (ReplayFast.packedGroup 6 0x9a447c4d0180723326294855f0d5a3c3c0ce45ad8a7216b2458c53903a206a2369c54300c208041e886d28d8700dc70446bf8a8601840678fc5035119ee10885511df918de10886c28c5f3b846a5442b8a6e1ab4355865b1e723cbc1f48362885310ac214460380be3fb205ac0b519910cc618983308b8300cc1e48174886313f42fe869e82eb0fec33e867b0cb63ce480e40b780b63f741018fd2816b02d44588d7702ea170405b85751b0502de1e9805b06f2400c6c0853f06c6199432d8d7b016e16c46bc8d7f076235cc29390351f3213dc24a841108620d4401b8d008b8305d46bb83d306be02d40c988b11ae2180c1da854b1af217042dd8d7f1b0215ec77f8523204e1ee2301cd711af616e42df8d811fce35fa0d5c43306b905d60ba8d74816f02dc6bd4175816a019c77740b79c1e16dc8018d80816b33246b68d77206a06ac458837902ea0ed41d98d6f1ae635e402d90150cd618dc2a181ff035a099c1e986670c0602dc05a80010cca196c2388d3704de38420bac8b106f206ac6bb8d6f1a32072c6bd40b782ea02da0d5cd6d116206ac1d68d74835722c40d58d79075635d20d5c8b106f211d47078e0b076e01a479b8d7b0a7216dc2de81ab0c5e3fac06786ab1f6235ca0bac1750d7e06b2708cd811fae35fa707cd7b0b8635c2705c8b1074e35d2704c417069909ee13d81429c0b095c21a4d4f8a9e3bc26a6c26f088e23e268cc0591e3d18be29c8e051c1638247d885531e1a1aac133862e8b5b3d4c7f541ab8a7201642db85bd0b5a149c2af86ad0d56196c06786571fd606ac68c90191a9916b66a78e110b5a383a458cf5d11613d6608a810a9a9700cc7ac4b438af63ffa458ccc9168640848178d371aee0f4c458452b8a560d425a1cd4b168635d281dd033116a049c4d95033825604a444a48b193fa04ac09489af206622c26a5cd4b199135462178f9a9a9735dc810902f2046352c79b903b206640f26a5cd5107a6352a81ec90f0252219a81dc90f025623d281cc1ff03513d760338f5d011940be811808f01ea35dc7e7902ea06f01041ac503581be35ba259c4b30a1d3cfe18b81809aa707846b74d4b9a9601646a88d531a9a072c79f503386360602813d0271ae938362a38562825b2594096893e9c07019c0454dff8a8e3ee2364c6c91c1a37fc0e58e02a06314541a7502f9aea0dec6b9502d8cfe1972311c623094940ae2798182a05303f401780930009409e6bc84451a6d40962198f9aa04701a41b84b4380d21ad25a0cb4116861302810c2951ebb00ec7ae501f87920d3a80ec34f0a2a0d8a770cee11f613d4e7a98fb0a0373ec429380370d5a196c1a8501984ce3c6280bc53706c53fae02c81ff0a7206a27d8c5270abd3e7e2a783749f3314dc1b18f5707f93dde22f8fb69eb30f247974f3f8a8607fc369c6d31ed13c7e80a854303fe1b4a76cc5df0121380618d8db589e63a9a319c0b50c6606a2369c66b0c6e06a2364c6c91c0e071c70046c9839e07846fe46c38aa206e235fc26702811ade2ab83748d6b15241ba45418a823cfa352c5551eed1a8e29c8f588d373b646da469980a23faa34bc0551f611a5619d8f988317062c78f45e589ce17920cdc18b0335067e0c5819e869b0ce41a641ad831a06b21b2c33b06c906a60c681a8830f0c740c3436786760d9a32bc3951f3d025632b80948c47195c31146178cae185a320c6a50c81193635286a28463193411845fb8c9a17ea334c69b0cd119c635a86708c0f1ad430346438d7e190a2fec6c90bf919be364866e8d1f1b4c347467f8d6e19fa2ffc6c30bfd129634c84a48d271a4c25246918d2a1292347c68f0949190634b84a48bfb1a4425242318c8208c204ac5fd012940562a1806107a60d8a809c54f06dd3f7602d8fdca02312347c54fb780c23eda7d5c38b1f5509961a182649eb7064c7ad44078b9a101a7b4c0611ed1194e27686528487076c121435786820d5a807c3151d9d042e0b4810a8b0717342c141b9832606e20dbc193036d0f1e1a283c6834706440d141b5832606d21aec34106b90dd61a18374847b065c11e418382ce060a0c4c167031106060b381809d630bdc758435986820d621aac34106a93bfe0388efe88cf154c2334fb580e23ed2788c3411e211fd62cd87f4a01b0e9c783500b80d23bc2804c1f905d13e7e01b8f9e9eb3072c7ac50078a9e3c1a141c2d505960a0a802c08700820eda105c3191d7106ee03381931eb61544105820f0375400e0338fbe8c6f193431b41bb837609e613c82e8a00315342b64fff8a9a169a7acc18d04023d627fec04107620a527fdc09d01953c9e2708f269ff3021c00480ca9dff064c1458efe9fef3e8c2af4ff583260a1c2aa81b69f7f064c7df4f878aa63e1a341c6c90d053e7e19c85271f3d3fb619d8fec9fe715541438f0c9fe301cc7774fef80ea3bba1a8c33906a106ae0c681aa81ab035404041bd80e2064c14581bc9dd7064c7754fed888a0d927d0c18d1f411a2e252868b0d7e1a4a775c2851dd53fae29c8fb09fd301bc7784f8f8a4e1b06299855e8c5f1b043178f8e9f7f15547df4fe78af63f962aa85a68d67012c79546a98bf61acc2af463f8d6617ea2fcc5f9044e1a6c31f45178c6e145c32686a89fc715241bc8f069f2b01cc7ca442988521302233c34300e6119c1ba43738a92) (ReplayFast.packedGroup 6 0x8fc536802b0a520d44208858b0b2a2a32534c08100a629a2532c1e308ba0d0c0b4816b0322008c0248a65028e29a688e8a6888bb05a40b58a7d17ce14dc02b8f1714f600b422e4beb81ce03845404be794da29f45d7c05720412c2e0408057163d2aee07c8ede952301843514a5b8126035c05bc3db016d28d602d8fd48d4b1184778467b83ae409a238c4611fe5119e58a816902d6119c2388a2514823c5c51a81d7203a294c2b88a5e88e32c540f1847502d205ac2e185bd0b6e11c478b8a570d4a2a345d78b4b209a407402a8051183a2dc455d82870cf5295e0f18a91169a413480e805500a230845ba910915791a9677684330af605ac0b48f1705a20b7c2c9825b02d2059c0a7815515820a2409e4471895e12ec5ce8bcb08e22f3a233c475162a0d242e185bd0b6e1a940f184668d4b12bc25d8a3d14ae296c238ceed0af642fc21b4467962a170c61484710cb61ab47d88b150b8630a4238865b0d5a3e3c2db85bd069211d42ad84af097614dc29c8b0b086a10dc352846718422eac2bd90be8d4b12dc25d8beb16ba15ec3524b0ba2462f9c233c4750ae20f046158467161530a601685b70b7a149c2fa8f970cb61ac41a88f8f0822448c2b88c2b1dda30a2891cc211dda307277cc05706c92c2e0a78b0a88e3078c01685270cae0d4423884111632448c07080811df201545b88fcb158d3be677c912394ca3f2c5464ef982ce0384040814f00ae448c77c811d04ae2c1a891cad31dd62b02890c1690092046a5f3cbeb1dda2f9a88fc1c516752b2e23a8e0502962b2a702c169095e12ec08d8e05023144760b4816708c604fa88dc5270a522df40268b3aa23306840fd4fc982d205ac7e45117840e2d4288ac5751735444e1d78fc4a223024c06b80a2a21f015c0b5816701a2084453781c90a863f72886cbc316b2078c02a85391fb9442e8858bd7073a2f6a885c38707162fc2884c16b02ce441e10880d0a20b3c3c31d510395ee2e74880c2851f252cf60b4816702a6051c59e8aed050a04f287fc4e3219143f6532814714d143ee10180d7044d43e60688ab6a1ef152c0dc50f5873e2eea879d0f3040607fc5b650f3897e12dc25784bb1542080455b50f182d6059c06850ef837e35da7eec16b02ce034476f81fd01a63f72876cf5f010143ae1828322a1d343941d990e7a1ce06fc0ea8a36a1cf2ce40e48a34a1cb43940eb81cb167143965a381bf16d1438e02b853708bb149c22e4177825205da870c55700ea40fa86fc347068611aa86ecec30ba1436e0ca8193042543662659080a1af04c409b8022a1ab131c1e650d389c242b479184fca1a30c6c27a81390309433e1e083b90a923bc2866c31b026a0602865c56106d20eda864c17b0437186427e421784360b5c10b50a989d242a2863c5890b16280a862c555036d430e2648edca18301b40da4eab86223aaa847c10d211d42fe12b85929df30a140388ef8a17b1af475850798b8e41e42ec4f0381563c0a85dced320fd419e26c9066879b0f0c1e650b9880611dc22950b7835e3e0285ac3072133139c84c50b3860e1762858c6cf20f942be3468452a15b138483750ab8b36171a854c3112131429605390a4a14f0d2421a50a5814a008a851c58d04914286277906e85eb133c2e390650b9d092617a8248a13f192430e509d80da086284dc1c31c2d42662cc85d88c87068c0fd42498492190c36585cea12f0bdc84ac4d70ba1424e17d9074a1231014235508f8b0a097a846c1a704e126ce2cc859b1365422e0368022a113161c2c489848c9b1b3432684f8a10f03d407c81fb00c6417a756cead07c141ae18e906a9d3b0c4474e85d8a10b154c1b750838ad2176a840c10f02dd19de2ed867707c141fe26785870b9d41f62c38eb0a0f71a342ee50798bd21b5a83bc6410db541d618a8332a0e716842ec507189d641be185859b0bb1419e2789066a0db41841e5506b818236d2834c4d90a19419e246850ca0cb17a43655063a0b2056a830c6710c25417e01f808c8d1b1a3436d505d8d9617a42e5505b85ea3b7408786cd0bda05ba82cc60f0c113a6618982b71d31415e09285970521415600381b8a0a701cc1b8461f8c0e187a828c52f00613aa60358ea8a09f150c0d4462780620384313504d805603843139026a09713d40c250498a52157a823c06f200d4116129811c8a57106c295463780da18da821c63506f23e5c040500d80924032820c4f51d4d40fe0268d78a06b06e41058fc29e4301c47904259809209640d1502f808e3e6a6a8c3a31aa1409e2948030a04b01341ae50218a6e0e34015901f8a52117280ec5290a66384401840d5804e014406a46a9809a3e6a22ec6a90101116622e845909814066293869086af10bc1ab46bf8a660f4435f501580964092348c351069e133420183cd0ce21a427d0c53d1f41403612981a29fff14bc80f4ff78a76009c07183d11ea93fb611982909fcf0ebc2b14fdd81023f5e7af81a89fa715241d485629f8b152c2b14d7f80e235fa7ccc281057d3d762ab81b89ea70e142af4f1f8792242235fcff706c5067603180ef012e1afa018c03103393c361da803f05291a4e34286929ddf08cc18c82909dc3129c2364e119e1e1ab42af4e0f8aae4032705c3d31f313826258850a9aff152c6bccfc30372082c0d14d7380d23f6a134c2990526))) (q (q (ReplayFast.packedGroup 6 0x2c5406a845d0c4e0f240518bb7070e15bc5e38ff7039207540ef8b59167e2e748068fb5146d028e171816905a205ac52b400386f600cc1fd85c10cfa000c2ff80a280930124333cb1508ba035434b862682eb2c5406a845d0ade189a024cb1501aa117431384bf02d212dc25784bb02d62fac02483870726442c53e8bb706b63c5c5698b4103aa05d40cc856f17c506660b5816721f6089c7d78aac82eb009c31d8f0f021e066a024cb1517d6035422e862702d205ac0248a7d00ae06640ea8a6d1e2e2efc53d856f02ea18061e88a888333015c58a816902d606645368f17177e29ec04085f50bee196c33f834f148214545448f5507f30f4c8878a628333015c01580810bee19fc5208bfc8093012416882e3033207ea024c2e305a207ec58a80d508ba189c1fc816b02d20644300871d004601240d08ad3021e23a2300c1c903be26045ae43f982d605a478b8027162a2fac22e80570c021994333866b0cb617fc33f85fb222202040e481df07f20f44361834d0822044489086b48d872f1c3618aaa8d6b1ad45638637152d0fe60b581691e2e06440b383f9099627dc45d879d0772138c011847509fa0684864869f131a0b0c30790808c03015c0138b1517d6035422e86270c02077c04085f70c7a2c540b581670ff23f8407946c38c6e2d62300c05702d605a478b80270c0228ac3618a3d1ed20d8c8188b58947b0f441e9856f097e0b8c25b82d9095e12ec0b58167042a43e2361d00d00ae05ac0b48f171f6a15bc51b85c107a21b0a51bca6515a128ae806805702d605a478b86610bf602040e48a371f6a3efc5158af70d2a2f3a51bc16902ce2b1c0a3815515de2d947e6813f16ea110429f8ef89457015c7da817507a215bc361c6c30d69180602b816b02d23c5c0138b9d145607245aa8a370cfa28f432e860122222a9c31b8bab14830f441fd4a3d82d605a478b8b9d02ce0d3c1a6851508223be48908441159e04fc0a38af4946f196c2ff834f2222145455383630c6e0f445d54a2b82d605a478b8b9d0322020438e85f50046196c02481a1069a2b3c08988e893032e847da900d15f6051c56946b596922eac8068ae08c4f2a145278bf517be2fac35a838702d205ac3138b4703223c5c1dd8787004601240d08add021e2602313c6b500ae0e1c013816b02ce07547fb80810c4e30542fa85150bfe444455a8fdd01a208445b446b580ae0e1c013816902d6059c1e48bc31e2e2d1c0ea80810c4e17dc28a863d1eaa0f4c7f08ab488bb0354594845d096e12ec78a8a2b1dd63f4c7df846d219e1ad2515c62d07521a5c2ba8bb502b2304a512cadb02b22b3a34bc57514bd117622e856f14561a5c51b8b1505c605a416882d902d60854529820114ae291c5128a4107922362515c697146e291c512845d162a0b8c0b482d9095e12ec0b581c721ce28f478b900d1fa62904515843714960f2420b856f042a294c100895c8d2f117458a8169095e12ec0b58beb0d2e07240ef90e714de2d845aa8f17201a3f4c5ac8437158e2d941e4841701f2212234bcb1517d6117434b8a6f00aa2a0c5f38bbf010217cc0678fa117fb15bc5444be795061a5c5378055162a2fac0b4816b1e2e2f9c5348a8901023d7c7d04a838d2e2a0422e8393073a29ec541835b1f2a43f234bc45d1fc61a5a5f3c56f08b91b0e0a38b028d2f2c545f5845d0d2e15bc013834302d205ac5f38191004601245fe8055010217d42f9865b019e3e845fc8bc715c20f243618fbb18152ff65f3816b02d20d0c0c8802300922b1c0a3815515de3e545b24be7804e2f9c5b08b591672414432f8ffe97cf009c02a80810bea17cc78780cf1f422d248288bc68d2f3c5422ec0d5162a0b8c0b482d102d62a145278bf516d2117452b8bc288bb01540e480e1004e0f241c980810bea17cc32d80cf069e145434b81a908ba2ad25e9c2010c723e825dfc027005a29ea546c53b1ea929a6015802714d9198e02b86631f55035606a82e302d20b440b586a514af3c5c0fd46a58d4a0e6487a46a5948e0e44520446798163e3c5df445d83fa43c206acb151462078c233816b02ce2fac22e802701aa1a9452b853700ae2ebc7aa8d7707a20f4c5a48a9f1fba03441088b3894af078c25f84b7095e12ec5a0904d203a01540288be316ba18dc55649f9976e2ebc59f46a5804e2fac0f1855b02d205ac0b38f1707761a945db8bbb0a6e3d547fb83d3178e2aac883910c8d4b009c78f90e317ad03565188b1508ce11742ad8169095e12ec0b5834301aa2fc43528b4503223c5c0118bbf078201241e4843715b604444fc46a583c6413480e805500a2302c5b291091565035658a8467146211745f58a57161a2c54518846708ba03541a1816902d6064478b802300921a94568911d14cb051c57b46a58686078c35286ad0cb629946a58147223a2bfa352cf8f1f6214c429a86a5184103565f58a570686009c0f1816902d615c42a780d50bea3e5c32d86b1169e064478b8a650a462f4c6a58fb10a5614d45fe857b180129960b4816b03223c5c011804915ae352c56840d5804e0354040805500a6447457791091531295e0f19027209a18a402880530c7a089c0fe911d21e22a6222ecbeb03c62a0c22e8a6514da14a40158a690bea3e5c32d8f0f0d62067c546855f14f614cc29a83a31512295c2308f9e951b) (ReplayFast.packedGroup 6 0x1c4039806b0ade29ac4c08965170207245ae4981954a07245504965809201ac16c807105c6084c31383db12ca43cc88b496581e2202a16fc575014628c416f854b14d90b7e34b81f70092001c0d18017014628c416c82df12ca0a444c0857514d9260617182d900da06dc2b7821892cb064416f84bb04aa160c291469781461a5c4b28575169d25960ea911490f70b8c16c8ff5213a3efa219c4330b7a2d2a22ec04b1301028e43d8b1100ce028c58a804903ee117243dc0a31632071c58a48479dbe0b46077804883333dc4024412d840e0f6c096887a81470b8c16c84af0976028c0cc806300ce01a4032821315de2bcc54c8afb039606fc0ff8b0115da15bc8068335160618ec5608b07087a0f6c57b841b12c50666051816902ce012401d808d1f9207dc1688ae9027e04f4144819885a328ac7908aed15e6075c5804199896e12ec1d683b508d1028e05180b5800e00ec02440a38146049416882d905be06644b2806300ce01a45158847016a0ed470682970aea0ccc15f40b5824a12dc25d846b1c0a2b3c0df80b4908f15bc034806700c6211c56d8e0d01063dc24b2c1990146049425b84bb011a021c02480ef12ca28ac1d683b508d6381456780b5037e2b2c5c449659f9204941718169096e0b6425d816b03263efc0dc802304320d0c23980b5162a075c2b78b288333028c4b2808d0332064c51b4965824a0b8c25b82d90976018c0338069042628dc515856f1c1a11cc05a8adb037e43cc5b08aa116ba2dd4529896495b712dc09284bb08e60b641718213170a2a945c08b5117222e5c529820712cb11344b24a2ba1ca28aa51bc3b321d228ae5c6911f16a1028e0d181f70092019c0518a2b0c770ecc81b40a383ee0124031806905b20b8c03382130c4e094c19a84af097610f44238a370ade2b6c8798083101a202c31d80a2946f28dc02448478092018c0348627170a2a945398b7d17020f4c4234adb85c60b44843808e959f2d940a58ac6957705a40b5819300ea008a55bc1c30101211e1e4837b108e020c4fb4633840e14f41ea8632956b070c1cf8539203d2a9e7e48f06951313bc0bd4a8580de43c2541c00701a1298e03680d08bff17fc4748a6294f729dc0e48b6107a22d7253bcb8507a22e02536cb9b03922de2535cb9103922db2534c65314cb3a841914a6385c60b64024806d042a018c52fc16701f2033252bcb8d071a2e02433c90b11ae02cc433463b8c76294e1ea83d317c5202603a8f5c8c7712fc25b84af09762ac455b83d1155917fe474829905c60b640b380490c4e08642ff806700e201d47fa80f30d8618ec5298a57100e1f7c17783051012204c26a90dc94af12fc25b84af0976059c10f87e5016615a455b4a539016087c41b463b896e12ec2398aa5170a2e445798b81172e0f5422688508bff0b8c47482d90432189c02485ff146203cc361863b154a2e145c88b5107aa081c405463b839243cc5508b6d0c762d822ffc0f5009201a447486270d86023c51b83b30bfd293e1e988da94970e147054a41946228f658a81e3165128de0338a2b962a2ca40e58b10930305a47d248e98ae22cd2361c1670fba12fc17184b705b212bc25d82190ff61fcc0598aa515622adc87983d100ea2ab235ac4ef21423a6c79446678cf64414113465f870e3fda31dc3d51015189e0248b1514d6035c0708a9b00c628c20cdc0390a5e189c82840a3882204448908ad680930124051819a8c4f197c1a740d58cf614a47084049809203540c981990c4e199c31d867f870a0e445db463b8cce189c06a819b0aa206e40fe8b1514d603942b28049032606640d2863b176e1b0c29b805b01260f4c7ea463b82d605a406a81930c76008c58a819b0c6e29ac07283c901ea1b9a31dc04905c60b4431d466781aa01240c982e302d20b440b586668c4f035402481930332066c2b78637162a29ac07282e302d20b440b58bc30792189c333c343004618ee01f81fa8c4f2ad40cc8bc302d205ac5ef837b07a61e744fb8847010a008a0cdc04901aa064c0cc82e302d20b640b58167033600fc7e480230372086406480d3068617fa300c113033d17fe5918a6b163e2cb458d85f987a2000e1e4800288bb2c340e98b1887f30e9c823419b85a20b8c0fd419982d205ac1a080410045035616882e301aa07ea0bac537070a18ba06acb2302d605a40c88049007e008c06a8b1514d605ac0b48191007e008c78b8b1b095e12ec1e4837b0f0e1c7458881cb038e2ca458c83b5201a10dc5938ac3082e1e8206ac343163d028e2b88c0480932c5417182d902d6059c22e8049148e2f5c5f5817517f2028c10a8b6101a208040798ab107b6202a051cb1501aa1174313854b02ea0b8c16c81b915760862024c6670bfe012458a80d508ba189c05183e50332066c1e48a7d07f218020cdcbb707a215bc5e341998092199c2ff80a307ca2c545f580d508ba189c25f82e302d212dc16c84af097605ac0b383411e2e15bc30085f916822f8c0ea819907aa18ec5568f0f01a2066c10a81930046043c0258ad28bf312fc25b84af097605ac0b3805707a20f4c5a48ab703aa034404081fd0bf118063008a7c8bff05a40b58a691e2e2efa051c66708ba028c53e8387162a2fac06a86270bfe14ec5fe45ff9eaa07240ea81df14de29b453b900d1f6a43f2051c6670092)) (q (ReplayFast.packedGroup 6 0x12fc1e98847153512fe0b4816b0f121e2c01144338cfe2f5c1bf8bba87b30f5c1b580a300ce018c1ec843316ba2f5c55684719fd607fc06f86388867018c54d80a306d60f5c1ec82d900ce0b8c031821300ca013c0b388670676028c1bf838517762d8457f8f431f9e06347f5842f150218c48148ad687b30b6403382e300c6084c0b38b81170a2a941c2886687af0f5c594436b80a628c4238837907ae028c1d8836b00760f647b88bdf17022d745db80ef0b5a2ab21b5c0a30092189c041806306d50f6605182e302d20b640b5803b1ee203bc041821307b20b7c219871f0e42008a16fc2df170911c6051816902d6064c2158067009200ec7b8802305a2119e3908b23163e10ce1e98a9a8857014c51843d982d205ac38987150045014e02983d78aea2cd2114c3d11519014e03c85c100a60de47e786a5165102de0c880450045014e59485c10452014c01589f880a708a405b85c100a60f5c1ec83431576011c5dd43d78146013c03a83d680a708a405b80a300a610ac02783d780de2e141eb8b608857014c11483d996c201545c280a30a723f741ebcab101b643b434c428b81b60202121c0550d45014e11480b70686170403a8abb0086014c0698b1501b6090c76f8a968487090c1a18abb008a01d429380a317f20a2c29986ad20363c3c2fd424380ea44245c280db1561014e05180b706862aec2e080450452014c2fa8f0f097d014e1a18abb00860114293805300ea0204121910905173e3c5fc424380a22ac2114c0b70b82028c1eb83d9000e011c0218045085610cc58a828b2212090c29380531f1e3ec45a48ae10a6a054c6108bab050e3df40fe84670cba198431e85e70452067c18f8f0a88cf3e3c2958657183a11c42334053800e059c35686b10cb63c3c7cb83510102014c2fd8ac12202447451245fb8c022cf2121c167167e2b442948bc70a66157c3568f0f0486051c881428b800e011c219804500860d0c051828b167e2b44555852900a202042fa8f971e1e1ac40cf855f048e14d42998bcb179e17fc5e3428b800e10cc02280430686028c14585fb0bea3e5c78786b103163e3c7d88ac50a6a14ac31545fb8102014454d428b82ce198432d85fb0d5a02047d8805100a614d454c8abd05163e4a315cb49169a2d2c2ffc57b1ec110ce0b380d301ce03747b78aa488570f64003842b01a6039c06e8ef6885717041ec8043000e0f5c05b80a30856020402a8053158e2bbc88e815516c910ae2e083d9008a010c023800d07ae02dc0518f970d6210ac2198055156910ce7cb86b10bea196c1a180a316b217fc563854f0a563ec45b8853516ea15ec291442b967e2ce429385390abd0f6605b834315760f5c2e080a31ee2034c1ec818b0c563e5c040805516210f667b880d303ee0d0c55d80a316762ce402a80810be6033c34c83d911610f5e05b85c1004a00b4015802907ae3f3c1ae83a303ee2d142198ac487b321ec0fe8a8487af07dc59f40b78b8201e405b83d707b20094016802b005207dc59f8ac51f9e0d7421783be87b305ac21583d901a602a21ecc3d917ae028c02b80810bea3c3c0fb84bf831635da1ecc42b0146039c1ec85f516150f66073809f014612fc25b84af0976196c7878691163607dc0c583d916811a460738079014612fc25b84af09763f3c1ae83bf085a07dc0c58b411696015c29b8525010218fc7a9442b808a010c00380a3014e10ac787818b161910ae215816902ce17d4332808101b62c7c29b836508823b7c09f8a97028e2a62215c16b02ce015c02a805116ba2ab410880c687b3028c02b853701023d542f98f971e721ac4348836487af028c5c0805707ae259404085f51e1e028c0fb818b16750f5e02b816b01a60f5c01280a887af034c0b580a9008e2df429b80a3170a10ac7d840b78b8202dc06983d717022e4402b8f710146446c35f8b8487af034c0738bd717f214dc05183d71ee20094023804519922cfa1ebc53700ae027c051802d1f1e1ab4355865b1e720d8c1b283d907ae406205bc5c1014605a40b386c303261a5c05b88e917c614cc4c08f8f0a4e1ab4358865b1f2e0d440408411009e014c57d813d050a2e840a98fad15a52606051816902d62edc1a0804700462604027901e91d3028c02b85371eaa02042fa8f0f1456062c474469189ca14dc2938f53069e0f0c3484a2b81460f445d789f983ee35da05bc193014605a40b58025000200b401588e9130202dc43d806d00460d040fb89f8930312fc25b84af097607dc5a048e983ee2d2243dc1f7153d1a5e36185c101462e045c8853710f6259434b487b9702064c036887b02d205ac012802d00460d045be46c38b82028c361853911d22e045c88a771eaa259601581f7167523a63618b2d00aa028c5e946c38b82028c5ae8baf03ee2ce22e0c5c111d21b0a43dca771ea91b0e02482e305b201b410a807914bd170603c85c08d2f295c5c08aa5171a2e4429983db1ea9170631385c1009117fe5b48b6d1f1e2d622e0c0a301e60dae47486c285bf2d840ff8ab081470b7c51e80a314610b7e16f82b516310b7e16f854712ca1a5c0fb8049000e068c02780a31462189c25b84bb0ade383443d8a6b0bfe0de415b85ab06d611ac53d8fe7130207245398b81170a17045be498194de2d845ae85c116b10b7e16f896581461a5c0fb8a310092) (ReplayFast.packedGroup 6 0x29420f2ca3b16f607945c741b7834a06dc86281b52182152c0388ac111c2250c152859b12ce33c2560cb6916ea23ec56d8cc7158209b46734b7592ce2dd25bcc59104b92dd661a8ac103ca33925b8c06502792db65bd8b53039a28ea5b4c22111f62b6c5b2c86f16c3166c38a4aef96162bba5aec0e719a52bbe5ae82fd065e254406989050442365c5b0823315de0a442aa81b900da433466680ad11592bbe6cb8b61046601c40dc854b1b4207945774b61834a06dc4fc854b03ca36825aec2fd065e254417e832f01a624141108a6d1b2e36144d481cd04660a34577caef18ad2d6636885d696ab0bdc75a861721612d065a0888083b32d540ec81cd1ad92d5662a81c118a52d3e187909894c301ec5304b4b85ee418c75a4b41834e2d02581c1811603018c7fc4aef85fa019404381a1160129ae032814284e30bdc562422d961627d45a582b7125a01ec116831515dd08b65a78b0b13ea2d2c15b89cd053208b4468812706122ce458a859b034a29aa116cb4f03d22c2c4fa8b4b056e273414c87db0fae0bf40b38b3f042a3dec50f830b0b3613ac0d28fd914e6176436b864904ea2c0c1388125144608b427a82e9097211ca5a8c03b03f52d3e58589f516960adc496807b15df25c4577822113f12d36029820a96972d2c5858e9913e92d2e5a588d1161627d48078b4c967307a41098edb0156159459c8a88969b2734496897115de02b411082a515812d2e58589f516930bf418b832e968f019c7e14b3f8ad62cfc4234b45836a4304038818096830a946c34b3f8b9a2a6a59ec01101512cee01e826096733a6c7554b0b863e2c2a594c31d1d6d2c9e03e848b02c92c660928296962b13bc7944b1189a61742586c00703692c2e5708225125a219e1788307158a1944433430186020a841914b07824e34ea54cc10d15312c0e09585a104e9060e09b8182960300f412d4aff846a03fc12d4aef95de273257dc2f10b9d2bde2f08db895eb178459b4a7d94fa0daa579c2ef06d52bbe49681a712e12bb6275908295c317846d34add91f641c44904adb91c202b44374ad391621b72568c65720ae05e2567c197153d2b2e7558f0315112b1e26b85d11dae10ca562c6c72129293e2778a4e94ef0bc453b8324956b05a411a8eb6954f135c17b8ab502dd03160628aa685eb161c24382f49583338c8608e12957b02bc4f34abb999e43046c34ab59dae3ac24dec36b137928de7538097146d2ace174809b9d4e026c51b4ab18b22097a556c59104c12aae15882a311f529f6760832485c7106c80d42cf859e0b8c53e4aa78186008a552c1851d7e050a550c4ed0f792a7e11a802295370bf475b8ecb046e148a54cc58504c52a5e4c0800700823bc41df4a8d842a29bc10c4a859bb235dc0e28d8a9503011c1e04a7d9d96148a53dc9c30162250a53bc6510d8e1122539c06d1f7d29be0368fc294db069c1108d8494d7427c13a40d9995232bc6ce80d91999297e0718cae94af08dc1744a5386820d0c1db4a4f815a05ea525cccd12cf292c4b380af1101292e05680b1118d28f60f580ca946f0614753806b019528ae023835c944b089411188e093f3315c4b28d8493030f0480583b692cb019c0da48e9815e13b40bd48d784960ba21e6c3e9079922c632a832290f7183c1b5486785660c8a423c56b0a451e2606f8a4a8cc70e2c33146bf870a1afa390c5371ea518be1c8862e8b5b0e442d640b58a5a02d238fc3e721a905de27481768e2b13bc74e471385e6420213dc1dd175d08c6082827a80b3016481c418f831e08c232bc4ef0cad18ae185862a88670bdc21946c380c2413a35bc0651d091a960258d508d47072c7f5469986863e1a34ac05f0d291a5e18b8db4830f059c0c3469186862aea33fc0750d6d19861888e9f0da213bc32b81790b2e0494236465d89960bcc24484fd1dd2436232bc3110bb118e617b84d70c1e1b1c0b7908f1d6118ce267811105ee05ba315c4e720e5189e2778e9f0da205e413685d886d713541b545ff89c213f22fdc69d09f9179e26e84cb09f9048e09181788b8313a409481788a6b13cc2ef850e8a5713f479185d8897f127424d83070b3242bc2ec4467842a086404b908a88930bc483f443389ae05c21ecc0a1139d0dae050817084ef11242fe427584ee0b1c13a42df80aa22c20d5c04b03550b661d9837285a3019478c42478442337c67081c3186902de0b4816b016d066623085aa816b091c0cf40a39f4e3c1a049c06b01a1014e0298a310332024c03182d081270b64171836b07b202d4033821300d2028c0498bdb17122acc5b281ff149e2fc2049c36b03320f6405a806700ca01a406984b709760dac23582d905c6084c1bc80a308563f3c0498bd705be2bfc22288de8127013c051838307362ab453e8b5d17be024c2b7863317c502d61bc80b500923f247e78f0708572c6c593837d163d0f660cc836b01460f6405a816902d610ac011834308cd10ae16c819321b61c4c5888a9b03fe2c521ecc2e3096e0b6425d816700d2020c0338065042611ac46b903d07b1066605a8199016a0dac05184b7097601a4033806300ca11ac2158f710c4d10ae16c82e30426059c3f987dd0ffe04a41eccaf315de07fc54c436b88560dac03483ab016a2a9a1ebc12715d10dae0298a3107ae0dac05a83d900923f3c2198b1f1646)))) (q (q (ReplayFast.packedGroup 6 0xaac191424585ee0912600c30b0b423de43154bfd8aca17925fcc03f03452fd656886c51d892fc674f86d115a20b745654beb83d209c436a861b15952f9e30b86cf1d89091630786c71d6a0914758411385e61344089816e97c7135c08990a295970c445654bdf807a04625edc04d03452f5e0508246979f002c00980868493135c124424789ae0bdc1238432979701140d14bc7803600340544bc3868e0d0421a48fb8b3623ea5dfc0dd18ad2ce659c864e976f001c08d4bb5843208540368f6e8c4f0c2c313860c975f13bc188817895130c445444bab95a2193a5d0c48b090e28025cec3231d422c525cdc2f91ed5114e24e845297230da41df4b898aca02ac10b4b81832a064c10a45dd8b42177252bc5cd14ad2df6021804504c12dd62a88fc296d3318c62a81c518a52d9600380ca96c300240434b518d1a113a5a5c61d168b182c0af4b4189ce16843158479080604ac8574ad189de0c4474f86d115a1187e18d828e824713a423c812281d3187c0744b3f807a046a59ec6db0c42170259cc6d10cad2c2e0318086960f3acc7584b03862e3a9a577c11116a92b7627a813903112b6e5a785ed0db52b1e0ed8e16848f185c1234ac5897212b421b4abd8c1a0c3c74f8a4e956704940af44a189421a0c21046059d820c8a076c60501d92aae82c816494db13445364a7b958200ec59e4a419482381c84d8c72948329040e881dd1bf919de2758676944b2aac5124a6f89a20bbc536c11102dd298662c80e71b59292e1598a25856a2412125ca25120a08844a840c785fa092c0634a4198d607146364a3386ba409402381fa93f30bf40d08b50826f13d409b8188937b00440da41b7814205b204dcb0b013606dc18a831d115a0c644d4859b157a1c52470c2f706d516be2d7861c8ef7166438a422d85ee3ad20dbcb0b13f2026c189831711c208b411081b72182292a0dbc09b06260c5c11688e1036e2dd2116c77b128506de0db809b062e0c4c470832b05ae034c5378063045a29b43bdc6b5110108b64a1889f044202b467441b781360c4c116831712ca06da116c09b062e0c4c17f822d0ef6250c44f8a4f0c36183c17b89bc8ef7026c18b877b15b60a946cb886f81be36b23bdcb6516c22d0204dc77b161621bc04d81e901a628cc0d78a6f120a17845308b4c8247100c0914a3390de2c2c11689a911d2279a3bdcb0b10de026c3bd8aeb11591dee585886f0efa1dec04d8edb02ce2cfa4e4c31109de3e34755486f939229ec15b8ab3013607a4069886f0366152c53788e100f628c4519486f85fa026c4e48a7b06660adc559819303d208b47e18a8d002e019c4378b3f0ae629024e4c09b156629ec1168167056e07a40698add139206cc2a58a6f00f628ce62b8a3318c63adc0eb824b18a529be17e8ac1158d27267908a6f030123ee2cc89c891d30bdc185859b09d62b1436a85d890df21bc47d892106120bdc4748ac50c352bae1888b3895bb2b74570c2710da92b1e88c80869567026c76d82fd0ae20cca53dd00f0135174e119828c81372c2c577809b0ba627e64a8890504422b822e9c1a5056e25940da90c100e22d142e98b0691c321bc35a88fa8ba72da44fc8ccd00f62b6a2d7c60b02c5026e585809b12a2174c11085af1b4d174e585809b120916be04d85e087af0bdc56342478d9e174a063c1f105d1026e57782b70136031c1eb82470b5e23844a18881024e34ec69c81bf1a6d091e032806b048e29ec47043d7818e0bf415b824b07ae16bc4708943110201ec0938d3b15d22bac62582e900c607bc65445af96d22c0c0318ccd15b602b4536889e87af0194035824711c22acc03d8a30818f0bf415b80d3018e0f5c2d781fb1e5a03622d7c0d30b5e2b041238b0791c2250c440807b024e312a1ebc2fd056e031c06981a10496021c581894311020f5c5594b0396ea2da447d8b0710dd031e0698efb1f2604f4043801902d2031c12388e1156629ee03d8c5518ae28f60df8c52848f2dd45b48adb1999026e57782b7013605fc27a85ab14f6091c1258a3c94f7034c5818b4b16ea250c4b6807b0256312a123c06500d6091c470894312da01ec2ce8c66848f2df45368a7b048d2df647d8929124216740588cda947b05fc25a82fd02ce0ba415b84f50b56034c0f78a3d16062acc5a58b7584423b525a5c8fb125216740958d46947b01ac06c44b1815207ea0bfc18500d63a9a04dc2fd01a605fc04d8181170228f40fd409b82fe0bf45be8aef056e0a641168125013623844a18f3700f6156c5a5810d04c6161475886cb0bd2166c2e2409b82fe2df40b38aef056e2dd417e8299045a034c2588b891d960ba45c8800b01352e460f582fd1eda435c07f82630b0a2e4411088fb12523ac45cbc6c50da218aa5c8cd8518ae340c6b781c311f624a40aa8f3b1d6112c617e80d3010e2b0400581fb0137050c27a809a82ff2df40b38aef056e2dd417e80d30342094c0438b8905d23db40bf810b096206120bfcb7d05fa059c06981a1010e2e2417481ef02fe03625c6cd85199a081c6d14ab391c201ec5198c5705d207bc61780e518bd05fe0bf80d30342021c5be816705fa2acc5c4cb171466039c5924b7d95de0adc17e80d305ba08d412581fb16fa2e067bf818096fb034c0a184f5146d2dd639d875d14da1c92560c03b010d259e0f28a3f03c2) (q (ReplayFast.packedGroup 6 0x12f4173857d180528a62e68bc1127e3fdc5e8493f8b7216c45cf8fe31799167e1a184bd05ce12d4256819117921aa42be842d0acf308c2d88c1e8a2f06441038a43096a0d0c25684bd05ce15f452e8c1314a229241bc86a9073629341b6c42d043b16c452c420786860b9425e85cd05ce12d416d84ad05c2064419c90190a4e0e647ff857d0a4614c42a7901d009e01cc037806906da28bc14b821d145228e452e8a5504de081c0c68941127e06b42b3859f0a2d407680c839906f20e4482f8a48a017295451c82e505b6085451d81cb201540665958c138322304a805c20111a53e7e2aa8ba31f3e2f827ffc5cd068630ca4a7c569129d3fe62e68fe495e317347fb4695896a0d040c884ad097a0b9c2be8b771fc616c45b9411f96c63f8c5b98525071a015c7c3804d0d7e1c840738b6f0d561ac42a68f391f2e2ddc34a808115e200a45648253085e047a7fbc55308c2169a7f9c341097a0b9c25a84ad03223d2c2928be9181e15f42db8c269e973d2c1cf855e9e9712f417384b5095a2f645ff857d1e953f8e2e68fe28c7f157c31f8f5c9f5317cc79c8fa91eb13fae51b8a5e9fcf14e42e685f31f2e3ce43588f590abe16742928c271fc709542c94fe19f0e01545c7854f182e2fdc0738bd29fbb0e4c5ec4c138b9a0d0c6094fd5897a0b9c25a84ad17a22ee41a1857c9fa7009c0148a669f9b16fc5ff4fb18b9a3ec27e4c5c30b5611945ee4f8d8b623e345d88fbb885a381a77fceff0d513ec621685909f5f16644a0475b8b321d6a7d6cc030b722e927d5c46320a53de67bc838507222ee27bccbd906fe2ef25d3cf79174d3e961ea893e9f3f16e45f64f9596c601845ec4f938a1617827c6c5b90b6e2e9a7c3c5cd03220d042914f7f8b722dda7bec5c30b6e2eca7bcc5b9182135b66b686d3174a170c5f98f9d17fd35b65ab8b730b863e745b3436780be11341b341dd96d207740e88d6c9ee704445a28a6c8b6b0c1c26485b49ee313cc18b81849ed701943254f6984ce3eda7b3c267019e3eda55bc02b156d3d7602a81c901013d662a18f669ea735c46c381c318b13d0e26c84348373019c0dc4bb780262eda773c4890a010c26093830904353a9626c848d1d49300626b84f91dce3ac257dc22f180116d617885ff0a561a7c35386c70caa2bec2da83228d7b1af457d4f3b8a920dba756c0b31d5911ee26e847b09f93cb6179816e9e4b01b487b44558b321152790c30f0a5506de26a81b68f13016c3c445ad839616b2636c4e118d92bb61878aec816b00d405a4f1f85e643625c0c02b1aed119e5c0846684d30494134454180c215021a9c3531d6a008a78cc30b12713c0e1778f029e2f0c1c18788d49e17138479284fc86eb118c1ba4c85990a0e4464d425d84ba405412d4f038c0a05c270acc710386385277fc42d04bd3bee18285c086eb01cc1ba4c338aae148a5dfc4e30c1a183c74f869f02f6037c27f4b5d9dfe11a22c7cbbf0b1e2d746194ef99bb236740f18c5e9d7f3afc21e4ef789c242ca2f1c4e1060e178a771c10302353b7e0df81d518dd2906520824d171e28ec0e88b5292cf0c1c79341e592ce07925becb7d1ee52a3616e823315193b5e86987e29d6b102475a440798ae36840e88d84846f08dc2034ec99d92434c4124e638732398a4b3c96703be078c5d44ed5868e147c28d85a908d117be2f78a889da30bbc0b844c5899213143e64ec987e230be86988268a5713842954a5f985e297a751c2531d453b16186821a9d83317c6ec8dcb04f635da75fcf1104c13a8e7888ea29d6b08d47ac4eb38282042a751c255087938ae1298e2a8b1f2efc06d80df18bd101e2c784069d3b1324263884c9d0b0bf412f4cd59b3e375c6c68de319aa16b46df4e739ce63a0c1c68c9290c708d413142a5854a0ac41518862977f33345df8d9c8437138c10d817891af0c14751424d849a235a617cc2f196a038462f4c2f81ca039c6174a5f9b3a297c62b4e2b9e22095421d4e178992131c4f04a9f9d962a7c1744e1180d203da705c20303fe3642703c5190b212de60c8819716f138167038e050446089442f4e078fbe1f9410f87dc9c0b21dc110886496f314845bc4dfd88920bc4761461989fe18640bd42a590ca0a944494acb8da23a7c0f483191595048600980070241114e2298edc849316241244cc3880a19822d7c1290b5d32b6035813e98630abc159897c96c330c46618155195903260318b6101912d960048b649adf002400380c89acf00fc0434c2989d602c46144beb862a2faa6a8c2c11c55177618585dc949f0c3c5274d398b4a11ba5f8c31917e115f62a9857c9a6f01e40b14c298ad230a259ec311167a4262602c2f31809340e1798be706d533a600c80130195339e77187128b03010c08c423d8b02103411e4b9d86222e72672c3191db5338e1838ec899c332c46d680e51b2d337e66e80df1bc1332664c8d2b028e359a663c019001602a2654c019015131ce74f86d1159531b627384eb14350aae17682aa8bbb139c2ee4c6b844629f61778a7c98a70bbc605424585ee091261ac2a90c0a1c4a615ced711c1091636a86dd048a22c2614c3c307d20f82600c12b1801308618b8c1d85f60cca60ac4d720b50aae18382aa956711d455943cd89aa0f32609c5490a452b7618d8adc968b2d143084c0b860e301676886510557) (ReplayFast.packedGroup 6 0xd360138fd3201a09ba10ec0031f0e15345ed8a5d0b7228fc12a821c852312d42568f9284df2a1c54985b914f109b68068438848701e417282e705b607940f18a4083a312242da417583a214e4073863e80070d341488c13068609b40ba82070b9a06440fb85231ffe153c00183c9150e2a2c53a8a710a4e090a001c1910522304c001826f17890d3614882e505b606441a685170aca3ffc5bf8479042a2d6c10088d8869b19641488c13068609b410385cd032200b42fc8523069a3ffc5c785310a9e2dac60b866584020a322fcc26d005a0a440ba82070a4e3cbc32d86ad08f21b042fc4659840e242423cc4790522304c1368191171e07447ff8b5288f30a44609834304da17340c881e3039230cc5b5426d84da000c609857517dd09b61488175032211e41368a4303ee17e45138fff147614cc2c68a388bf30d0c0ba85cd032207dc7ff85230a62153c5458b9316de16360e5862e8a2f0d0c2e681911792153c291426d8a2e0d0c2e6819104da16342de85b7184e154c291458d868612f417384b5095a064460785b10afa304228bc03f0a2d11e61a18175040e0b942e682db095a12e40c88bc514a207dc5438fff0a462e3c1e48b6b0a9e305c10a820112aa23641d58369038e30244af8ba908f23f8c21a895c8a2f01a41d5808c87f716c42de8a5d15e22932171c20105bd0a460018b20851b072407080551fae3d72137c93f1fa905d60018bd918262fdc0ba800317b2304c5fb8343097a0b9c25a84ad032215f47f18fac82eb2ffc2d885bd18062bc45f94003964a000c01bc571166d000e1378175032200dc0fb8a8b17260f24072800307a62ae41468a550522305c0f081cb175a2dbc19a90030acd0a462ba8c24851b0d7c2e684b50972078c0ef81c9182e2eb45b78fb50a9629cc2398b050a46308c22687a4806f09bc1af828d07a205d410385cd095a12e40c881f705c600dc291878b0f3a0eec1e48a7503c229e48068335087a1634547841b0f6500de13783d103ee0b8c0ba851b006e0f2453a81e103c6072c53c8a2714e20cd42aa8a8f0b622a4a01bc26f07a207dc171852702ea0d7c10389f7077600dc1a7865b05210b8e5438b8f01ca000a01bc1f7006e00cc533834d14ea40340f08a7885230f4429d82070cca19f41b183fb009e034c6b3428d87a2081c2e68191051a0f2448e426f84de2f142ba8bd4851b27dc3ce8a2c84df05d45bf81e103c6072c5cf8a4316b6019c7df826e80b7016c1e9901682eb05d458e426f927e2f420bac175040e173413788f717ee14dc80d8411083616445ff426f84de09b40ba810d04de2b141af8207051a156c1db890d082e106c607428d82ea04341378ac5040e0b8a137c175040e09bc146829105c70b8c47a841b121a1c8c1a6c5cd032207dc5168a8685c70f2448b841b0a2e15bc60c42918a6e18bc0ba826f051a14dc10382e311e90a362e6859084df05d40868207095a12e421e826f051a123c246890912220f9c485428d840e0a341488599121e124c49483e7123d0a462cc8918851b081c0fb828d18362a4c5cc856f01ca17e4611428d8b9a37fc7fc85a7171e2dac2a686d3182d09be2088537203505d610384ad097209bc12c828d082210d4592829100660f24484871d069a123c32c8919019e166448a817511cd24562e681911459239e60d8ff90b563da45b54291964a09bc12c84b9095a0a3421a900d04b20a4447348f583ee2a3a148c35f122a403410384b505b60b8425c83b51e1a192c706847300c60a44487818911ea40cc2d08b08945b1584291428d851a2c9247bc575180d0a36137828d079223dc48ec1f70aea2a5248ac1f7040e289c0168a750ade039c1148a8a91ef0f2412c904511cf07dc53c8a8f0b7e2a1a146c26f122e411448e858704de09641468c190a6e07dc3178a8e8a2f307c1e88914851b2ec438e85cd05b60b840c885230a96151c1478b73184e09ac47b426f95b21634146826f122e24747f18f46851b2b642c68207095a12e421e8ac50a2e0a3456f458d879207dc53345179212123c48c8dff0b322b9a146c53703ee18bc533426f8b9a164456c835f040e173416982e103222b9412f826f0346003c01f80450a4628b41dd8a670cbe1514571426f922624342c688e684db173412c8ac50b21081e1bc826d1e22081c137838707022ef2137ca4906f6290a103c26d06f23c441038a451fba2ee2136cbf917ba018c103806500ce005c1bc82e50b9a0b6c170819104262a8c7bc826d17b22abc5af8afd17062f840ff8e0d0a460a5c5f6854504de3e945f2426d97ba2aa4069820715463de428b806500ce018c00b83790b9a12d425684b903222f34291828d1d4609b2146ce0d1e6109b67bc82db05ca084c25a818906f20b8425c828d17820dec5e28af916fe38342a2847304d92aa61bc808e95470de4788426d84da2a8c5548f8d157d09b67ca8b5716ee2dbc226826d040625027cac12d175a308c7c6c1c7089a09a25eec03f06f202325e6cbc506f62fda5e0cbf7170e2e945b18f950a8a071c5e98bfa8a2f145c5e08bdd06f62fca5e0c38f06fa2f6228bcbb9177a0e0c5e0420786f2081c28b8a29807e01a40464207840e304c5148bc5145f304c0c88fff16d62e3c0e48fe09453081c1cf83a114523e1c51785b90b623e347f18bfe945f12d41a18191095a))) (q (q (ReplayFast.packedGroup 6 0x104628f84110b22159a2bec6110d0a107a2b3c3410b0e37122a6c491091e2bbc3e3447982b6135c138869f15de11e22a0c2f906651496121815b08322bbc25e87a709ae0ef423cc47509fa11e426f848f0f6512f60ad84930f4111e623c84fc82b7056c288815b082a09c432882f70bbe2bbc25e87750a2f0c1c191415b86820d0c1db84dd04e21aec304855b077201e43928aef0f8e0ad428b810d045a056c0b28617024a120436787cf1d62437c2c284a71785145e1a18341068e10ec21b8585094e17142e58597090211a43e744dd89c20ef41e744bd856a1c8a23cc4df09ba1ee21e7c4d7069b122427e434985ee0b9e3638b108487090c3ca834d09ae0f3c173869f069213fc3c383e70f15105e20b843488330f241eb43cf869a0d0c6e683bd04861e5426b850109fa0f3c3c54243869a10543c78587069a10543c7851f06823ac436685ed045a16441218de6882b0d041a384d9082a105e21b8585021a2a9a20ac341068e3d0a1a6c2f70f0e0d34372836b0c2e0db63679096869b0d341b6878f0882146c28f85910b4e161c2cc8df886db0db41a684d907f61b5459e8b4f0df641ac39843fb86820d1c30786c7045a3ac4086858508790db61a6844109310d3623a834d09ae1e4c1b6879509fa0ef6138869e869b0ef43c9836d06990ef6272878a86db1234577878e869b1e541a4c4df0f150b9e363860f06823ac41168585021a106421d878e85230e741c58e5c84ff00ec540427984fe09e2146c11111d509be033864a81bb014406e839f010109b61de831921ed066e1e4819a845708ac6f18dd7070a3732135c26b1a7e111c6e9426b888a110c6a342598486341c20a8d128487106420b8dc483cb075c0f2422b845637641c48dca84570e6c1c18dce840f136428541db840e36840ed8d96840f075c0e98db083cb073c0ed8e26839f392c0e98e2e823f14a40eb872081c70134001869121c1000e08f80e317e6000c7c38bdb03ca2e9412a8bff0b7a16cc0e741e58b76170c0e7cc030a8e2fda08fc11f01c6073c5fb411f823e000c5ed82d305c20ebc1ad8efe839f047c0718ba51f9a3ec4001411f81c6000c7c38bdb04aa047c2aa8f4d00063e1c08f854b01c62fda08fc0e30006047c2ac8bf6823f047c071800318062f6c12a85b117fd047e0018bdb04aa000c7c3854d0a8e154c0718207170e2f645ff8b6317ee2fec2928a9081c7000c071811f07623c4208fc11f00063e1c0f2822b0aaa073c11582430b56000c7c3822b0a9a047c2ad8bdb0aee3a64148424380063e1c11585550a9a154c0f2811f01c6081c25a84b908d616941218b7b16ae2e8c3698bac8487170c2df8fc9171635b460641df85ee3b0c84b41cf83be2d4c0e78b7a8457047c0f28f7d023e2e9c0f2c1e501c612b425c833504d908761d3902283cb409400141df839607845ab411f81c6000c11583b31655038e001811f03be40340f280e3145e000c7c38531040e2f8456a81f70a8a152c0148a7f17062f943328b5e81c7079400181df201a2f6c12a811f1f0e14c41a082070b9a064410e8be915aa07dc292802914fe038c5c181e302ea3d2c5af86af1ec218f45f2822721f6051c0fe8aaf15fa0a14860421d8322000c7ff81df0d2a000c7c3854f17b607940c88fff0ab6090c07184b5068212b425e82e70afa077c12a811f0a620d24103805508f202047cb86b11fe6157c1d185250b3e2f4c5ca41e580062f6c0ef8255023e291452c8c1307f629420efc11f00063e1c1a084bd05ce12d416d84ad05c206440ef8a45147e304c7ff857d0a9e294451c828f14ba09ac80541df823e000c7c381df0a96155c7cf41df81c6047c0018f8703ca28bc5f08b8317462d7c2a281df00aa2f4c5f241e5823e000c7c38531040e156c0f281f7043a29fc5c18ba316be009c14685b904022fb42a68be4843b156c07180031f0e14c41a08207097a0b9c25a84ad032215f42a7826f069a08745bd8bad0cca2d5a10ecf7f00aa16e45cc8bd31845047e1af80031f0e047c2a5821d077e08ae7888002843b08740018f87023e15541a085cd1ec2152c1b681e50a2e08ac61185b9175908ae28b80e30006081c115822904b210b45158fd28a2f305c0fb865f150d0db60018bdb04aa047c7c385550a962cac7a7821d00063e1c08f8555068217347b081e30ace08ae02b865f0d7e149447a421d86be000c08f8f870aaa152c5288a5d1e2240941b683be823f000c7c38207023e145c10e8b8f03ee151453a8b930cbe2db48068acd02aa15645c5421d840e000c7c3811f0a2e038c10e85450a9a2dac60d81f703920d342a0421d800608ac5b5821d03be2d5c8068ac902aa2d9c2acc3af1e2108ae07180031f0e081c0e486d3182e07dc2a3822b1846009c2a0451785ca0b6c51d8a3914a2151410a8a5507a208042b08956823f081c08f8517147628e452a81cb0da5145e2ad835f00063e1c2ac8bdb040e015c121821d0a2e038c040802703ee08aa071c0e701c607dc53a45178be63d9c7d4422b94ea1b4c545421d96de07dc32f8a70823f156c0018f8717b6153410e824304562d4c5bb81f701ce0d343318b67023e16e45ab422b80062f6c2ad82431f0e153423c8b17040e039c1158f5c88f3156c0fb834c8457000c7c3854d040e17cc2fb80cf1e7218f47db8f5904560a8c2ce8fe71765) (ReplayFast.packedGroup 6 0x8ae2df852482bb0bbc28b415b882a005e1a085c104560ed40ae85770456124400b859f045605741a1815b0a9a2c8459783d10f85170600785e10ace003c0ae83431bee37546f083d10ee212242da87c28b1b317c29fcdad02a6342a215c14d1b59008625684b50a1d005e010801702ce04fc0ad870b0b962ba21a0c34306820eec2ba815d068637dc6ea8de107a210aa1a3c0ab068d147e2268d9a83a70c4c0e944c5891219f225fc3151db50d1e7058b8c803b138432f400f802e0d1c00784c5010e3a6400e856709c212fc26586ef09fe1a7c363851f00f6317a28fc7291dba1c5a262c01d098a159a28dc65921591316265848921a6056c3b144bf803a1c742b34347803a159c1a384e10912132c27e869d003a159c36890ad02b63a643b14347803a159c010800f02321abc1a38489097d0d1e1a08347098610f426244bf803a159c270815d09fa1a7434f86d10c1e12fc385842b15da1cac0608f7a897f00742b384e109fa1a7c307869d0da2057418890ff1d5602ac7bd872b0ad210aa0e9c2b71fd9071618885c083831b240e081d303ae06fc70d41c1838a0704563447387b6334a1a2cc7103a631da096c30f0ad202c433b401d8bbe146c1a18021002e147c1a3812d094e0bec6108333062616a409e8473003904b60ae851b0a3e143c27884f30b4e192a00ec51b0a3e169c17d909306660c4c3ad80170a363bf400e80d102ba0d0c74a8e811ad633dc0968e2484ef35dc76f8e1482bb05742b382770bbe146c849856c84ef09dc1a284d70f590d1626a82778e6205742b3822b0a9a0d1413b4495800607ea1a2c15d0ace10540ae8567068a08ac28d851f0922169c0ae8343068237246ea8dfb0a7e15bc6d38df307761e2466e80ef0c6e32ec2c68d94868b05742b3822b08ea0d0c1a08573068a056c3cc82ef09260eec159866500f21cea20ac3450bf1071670981c51c5109de37783eb02b609da1f8c0a107d70c1c1598f0284ef02843d6415d8aca057426589670aca057413b83eb07e2132c3b684e11e4e13fc161877c87e31b9c3ca86e287d70fac18b857118390fae13b815d0aca1b7a13bc56502ba1c944b382770a363c9c188870b0ada2c94060878301ed09de265815d09c2159479384ff06220c3c2ea82770dee1cbc0608adc82bb1c7437f85650a3615b418e80c107d6122482084e109ee0d0c01080170a3e0d041a3878f030203dc2538125028601e41f88415183a3a6439285730b2613f41db86a1092a182c21e810d02b90fc61838f0b098e12fc3d243eb87d61e741f8878a87d70f9c1f587868dff159424486ff0622132c78546ff8e060f9c37f45d5860e0c2c3a842778aca1a7434f86d10ce6176c2ea83070eda1de43b883c304ee0f72198c2f906611e5626389668f270c2c793467d8cfa3c7a208c0c108211e3e0608ea68e3b056c38e478385f62c8c3c1475b8b361d6a3c1c5c50376403a3bec87b0d3d1b7e26584e11e4e13fc16183110d3e1b7c43d86fe8eeb117c7ac475d82a633fa3a6cefb1d4243aa2e5c1290fa914962928343068236f42e58dca8ddf056c377473b94da0444555472387ce13fa0f2c4890e45073e0f281ce8e573c7c395473182b61e0a392c4c9098e1eb2391c4fb1dd23c7a326cedd0912193238ec7c307de1bba388c28901211c2e0ad871082bf043c0af4415882a1db237dc0031af11b960b7860f0d83194428b4485890a01fc0b246bf8b2e3fb2358c2591a191abe28f859286630adc198425f85f2097a34ac38118c51a4662c8da9070236aa12fc233056e097a33ecee90a0119960ad87cc83b307647a9465f87ea13fa32ccf2309f110561f3877084571054115464b82b61f0c38887d50b32377c6fa83d50e2918fe27884688457294c115460995da3b4c224422b845617e60ad87988bef13c423545e5862e41022e2c3151e91159e0ad87da86cf14fc1b344799b7e37341c08c608857056c3e14411863a3a9a1a2c3430682104423c834508562c7c1bd854c88f30d0c590837f0b7e2caa1a2c479068a0d1c11585050a0e1302115c3430b7e08aa23cc4110686375423c837d0a9a37aa208c41106860d0458e8dc91b762c6c1c1859f1b7d056e1a085671b7a056c2b385bf0b8a172e1bf8dd88b8b159c1a18dca8b7f0de428d85628acf056c1bc851b0ac614961a183410a4a36ec1c28dc08a4b0dec1c88dce88f30d0c1a08dc906f637521fdc3fb19020e0c64143fb871e0df46454243897a23820adc3fb0a4a090c3e3847902b62d543e3851f083616446ee424382b6090c2a6cb23164a167c6f0424384860d0c1a083b7082b15d428843fb84860fec2498414882f0c740c243fb8a9a0fec25684af04e21b54292906f0eba105c2b3873a882f2bb43de43fb8a4a153412183fb082e1b54247906f0f9e1d7460a85990e9a42cc74c877c8acf135c2df86cd0bda1c4c2b345bf9dba159e105874c882f0d041a384168a9b15342928243091e124c2b3454d8a4a10542a685678ace1f3a2a6c4db0a9a2a84385454da1be0d0c09c8ed48a4b056c1de8ee6897b0284836447982b610461a08dbc82b7090c292815b08222bbc25e441188f21e9c0adc47902b60d04208854d0f8e2c746e48b1b0b3f141c2828ebc8a9b056c23c854d09260d2436a87bd0f9e146c1a1851f0682169c2cc85e507a2397a2b3c4e50f79)) (q (ReplayFast.packedGroup 6 0x177c610400d801a00540ca819105f607ec04f803702e20f5c39e417185f606540c881fb013e0f5c0ca819105f607ec04f87a909aa12c40b8816d05860b14086819705320adc39385930c8e192433786d705fd164e3af8787211900de01b873d0e9e0bcc0ca819105f607ec04f87a909aa05c4258c60d0c261b4433882ff832a064417d81fb0f52027c2c987d70bbe12c438282ff06261e1c2eb45938e3e1efa01bc1950322007e17d81fb013e0f5a00ac00d006e005416582ff032a06440fd809f0b260acc30f4015832a06442c9801509aa1b0439e873907ae425c04f86cd03f617b417e8f1f003d1b06177830309620bf461a801e8b271ccc10f871a88f302841eb4037806e027c23c44b180a63b2c0c98b13166e08042b8875688f30f5c3bf4037832a06440fd877f05fa30543a0401b89ae1c4a006c00d006e006c370819503221da423c8bc703f511e63bf84d305d630ac2e84037832612fc01b8592803711e4379877f032609c436a861b0f410036360800d032a064400d870d059612c2386c6c103fa064c0ca821503222f1c2b785711be6360c65d8de101ca167a360c19305de0acc3a182ef08f21c3413886c08e8f0c1c0ef47438f7243aa395ca8904063aaa382c1931b2a08046d34521868e148230fc4d51e05164e18a82908a43332c66c820119990946179836a849f0c6414b401f803e1d020cbc1970322074617e825a803f00543a581d10e9d0056006801f002a093c246811b04a21d0c24687830a4216446894251802a093c24685210b22007c006811b0e8d093e00a824f04a24044006801f0a42064408d8aac84a3094400a800d003e14842c981191d4a187a128c24f002a0acc128870516f21364202830709e20bbc19187b50c9d1c1600a824f05660bf4128c00d003e14842c981190e9e3a9408787831a39093e14c8015001a007c29087c3060e00543d782ef05320c8c32787530b2e13c438284050cc21c34395824f04a23a92382c2ef0646193c74f86050326003400f8521032e064408d85910e0a098c5d782cb16321e623a9c0150f5e0a6486887bd060e18142cd87528f5f00543e3830705320bbc19187a70ca2161430786c7045a0434752907d05de0c8c32786d10f5e13ac85947c7802a0c1c3e3479d8b0a1e723e3c2990c0a40443e447c38b260464752861f0e861f2426886e48f6b3dd4330870c8eaf06540cb8b2d165e0ba230fc61f0e862a9a3a3c19703223f7a395c30705de065c0c884d70f4e2a64372451d89e6061200ac7570a4214742d381930e560a6400a82928e570c1c3a3872b0fa11d1e18382ef032e064426b87b50f4e1b942c28589021a3f7c3a347b5860e1caa3abc3070eae057432786d10f691d5e151875f0eae1e562cc87948f6b42643ab90710f691ef626c848d1ee91ee63278e9f0da21e823d9c4910a211eb6661864e8f4f2c1c19147a58912434a302c2ef0c091e865448b891d550f3e27183ce8f3b04347524799a1d6193c3288e9f0c1e29bc3a98f2909da1eba23cc193032a0c7423c47438222043c3a1449988ca12623c3c59b0ebd1e0e3c3861f8b121e0a23cc0c104250a460ca819705f6014c17440158326005400f8197027e187c0a141dd852211e20e1c1dd16d2363c0e18d7a8f2b139c57090b28f1f0bcc61a478b8b8637923c3c74f0b161f223c1c5870e851df62a48fe88ef3166c41747718fd20f9c3f3476d8136210a233c00305ca07ec2b884668ecf2d3405bc5cd016d1d8e53281788eb708cc85b475189aa0284781474d9b6e36bc2db8db08e770c746da41b38366085a398c12908fa086a0c0c31d01820602206c40d026211b22f3c47d0bcd1cbe18382b30e574264394c61502b91c960f48ef5016e084a372c2ef0dc9061e27981868e3b2d2c0bc471785660bc43a6470b9d5a194a381c2ef056618163028a6c8a570c1c29541238252048a37fcfb51dd60eda37bc28512c91bbe0f881f505d10a2e0e48fa0801f025c021800e80a3014414546e780de0dc204cc099078d003e0078ea886a7003c1a946e3801e2b3a36fc00f153d031600780c48d93003c54d42cf801e0b3a233c00f08cd1abe00788468cef003c86b4667801e4292332c00f1ed9148e00785228047003c011465f8cbe33d41e98e7a8cbf0f441ea8cf287f737342e18dce85230fec1cb82908c97434424b463d96422cbc1ed8a9c8c5301047cd45ff85422e72113c055156d042e58b8227021517e626b8f028b9714dc824427b81ce09ea113c00305ca0b4c7e781fa8217172c5958b370bf215c45fd80031aee075c5de803905ca0b4c0fd818b0c523c3c31e86ad1f1e3de41cc8a49007601a4085808916c6034c10082268bf32cdc58e8571165e17e4299839103ae34022fcc003161d042e007803b05c212e40c9826f00ce380c14a810b2149175601d808c8b9715d459b45c181ae167a2dfd0c72112262a194c3ef065116d6088816c8b3f075c33345679a7a31640a38d048a9b0abc15988e4851b043c14640b7801e3d82024c00f016e0122000ca3500023d52292c00b1f21101e203851718c607246c7451783c6072c62a447395da3a6c329441585620894193434384662b421a0cddb08e6372a115c4890566132c1a0415b81820c7477a401789ea1042007c017001e056c2b3822b0ece12242da8798868317fc353865502b9) (ReplayFast.packedGroup 6 0x364c6c08db703ea06ea02ac1f71b0100d66c081d71b4900c60e58da4805f00046e3834f07920372015c5751bf500060178c67006237c40008fd11b2500066d28055000200c46f8835b1bd200bc63383b31ed609ac2378d47005636048068db7038e09a2018c0351b0200bc633808b1bbe0ec46f4837900aa374c29b8001016a1aac79c860300b6351c66d80311b26064c0078da501aa32e205ac0351b02377c02a8dd3023e369202ac02f18ce0b641d3808b1be100be00080551be20d6c6f4802f1b0240340ac8db6805f00bc00080551be20d6c6f481591b6e3ed405a40559bbe01540c58d8080ab01546e9827b1b4900d600081ab204a00d46fc418b80aa00048068db7031605346a3418b8002012c0c58fb31bd1062e03c808b0ab611d41df417583c6369202ac08b074637a402a81ab000100d62178034816b053c6a3408b80020d5c00090151bf200d62de8de8805f00c46c940019b4a00bc6c0803501160ec40008cdb00c60134046408b811637c401a8de9005e360405a833500a902d60ba8df080ab16f46fc4035811637c468a8c67005200d405a8dd300aa0e7c6ef405598ce364c02a8df103c6377c07380810be6033c17182df1bea07f4071c54f0ad902d663380351b26022c6f881e3071a377c3698050806b022c6f880b5006a37d205ac0010c6e336a028cdf50ae237ea01acd151bbe078c014839f01ce08a40a38dd30cde351a017c00119b6022c6f88d15006a075c017805101c61ab2028cc671be2075c05a80511ba502d60158d931be2075c2ab818b016a155c108856c83170de41324051871a172a017c02b1b2637c40178f0f0d5a01446e9811f1bbd01460368e0e805f075c0c54001811637c40008d810a52075c017805118ce0e9c6e98ddf00b63e8c3904051805e0de40008d81011637c40eb8d15006a01442fa80e39e1e062a05acdf50a664122017c0011b0200ac6c9808b1be200bc1018df50aa207f482a8358805f17040d440019a2a000401780dc80030134598800118ce02d403380e30df6374c2a88df51e220de452d80dd83ee32e205ac00118ce022c6f88d930d4618d433480b5074e3c42000c08b1be2345406d81e302a6051c6db8d470002364c35186351f2e03746ef4001850a3bac03881b51f86374c0fe85310aa20e3400083db1be905d63238de8816b374c02d8dde811734540458dd305b2319c78a80730339022e6ef8d150116151405a85628117345404580b587660ebc63381551bd1022e0458da519b6037c1e98fc519b636946fa82031b26085c015880b1b0203dc1d98f1081173454045806b00c6351c0a38c668117022c6c080b50ab237a205ac63b18ce055468a408b8062364c04591131bd1022e68a80311b2602d40ba815518ce010404541759a2a0ecc0aa8c66816b02d46f481550c76319a05ac3af1fa201667e780f880633694015c0591ba600ac63380311b8e0b646f880b519b60fe46fa820102ea034c077859f197105d60188dc70056319c02c8dd30113010404440b58056319c02c8dd30062371c16c8df11bbe06fc23840319bbe00c466d802b18ce01646e981bf016a37d48238379075a37c429c8d00816b00c466d802b18ce01646e981bf0a7a02d40cd8cb9007603bc6808df1075a0a2a05ac0591ba600ac633806906f20e443168df0806300ac63380591ba601a46ef85ad1fb637c2015c0311b8e02d40158df11bbe089c1b9402b8062371c297802b073205d2018c02b00aa01646e981bf006237c4294853906ea3e843518df519b6411c1bc817486eb18c40678f0f0dc219ec1bc81a99f9e32e2018c02b00aa01646e981bf074a0dd43128cdb03fe01442fa85f31e1e033c0d485151f9e00c465c462580b2374c8238ddf044e37d21bac3751bd20e746ef437580b2374c1d285490d4a0dd468a819d828e351a05ac3931bbd0166360805918ce0e1c6ef40598d8201646e3837b1bbd01663608379033a150c0df80411bbe0e0c6f48f9d06b637e468a80b50c4a033c02c8cdb00c60232360cddf0d8206766f885290dde0674633802b02eb05d46ef419d8dde06746ef46ef9be20e146ef46e18a521aac2af419d8a8606fc68c8cdb0d8237c4294872101aa1aac0ce8cb88d8306fc36983739bea15cc6fd428b86e63cd40df82cd1bd211bc135890e811301a41d38088844f039c1138f5f051519be0aa8ff108c637a2323c5c31b6d095612a81a28557002c003814281ab075c06a40b7863207a410980b71dea1d9c323856500a60ba417d82ab20d62b7433789070e5e24aa337c4d70cde239447788ed060e11f4785466f89ae314c389890512063ba42f342ab863207a41098647016e014c17482eb1dea1d9c33782ab10e2302c43042ab863207a41098647016e014c17482eb1dea1d9c2b282ab13922b4426b860d0c9e05bc0a4815c855723c45d582aa8cdf0c640f482130c8e02dc02982e905f63bd43b38865120e2fd447240b7863207a410980b71de9073e0e78d768c8f0c6411d87248baf346c0a38c7888ab139c22a45b580061bba2c9c4d10b69160e0b38b2889630a7457d440d800635fa145c05505150b5e27a840c84df0ed4137405b870a016a0cbc2d7032d0bfe0bf8aa484d3069413442e585aa2a32063c003018d0b3e7c3903e849b000c126419785ca0b3a0b8c23b0b0500de2048436802b))))) (q (q (q (ReplayFast.packedGroup 6 0xcf4273868b06a50a2e19f833b067a139c145424388ea135419281ff1ee20494151879106521bac1f982430fa50a8e27382a2865341ac192873709d21eda192c425064a112461043258672044419c8425065213541a7848d0e0e043c3a284ef06220c940938e990ea90ce619484d5069e123419f833d06721c1c277868f0c1a08b43e54339865213541a7847506720cfc20f868106e6107438743738652135419f837286530d3c246847506720cfc19e879f09a2044420f868106521e6a1b9c33d06e511262ef842583320d3c2468773093e1e021fcceab07aa2a221a7c34f033213c43c0850b033207fc3b284d906e21dca121c339067a090a1b8c48308390ca6275868e85470cfc19d845083330dc40cc830705461e8c3d5832909ae11c43cf432989060ca21b8c1ff03321e1214ac6c70c1e08b43ce8eb0806713c4019427386e2001c1ac419984e6066480881ff052a1e443db848b07ca375a151c47f0a2909ce0ff8449084a0a8c13987cb09a60fe4374906b0e6a1ec4274c33f067a14ca139c2730893121c27442a388920a8c274c1ff09161e32151c1ff0546120c37c42a3899a0a8a224c4490e0e13bc19f833d09aa0bbc34786c516221f2a224c329099a1c3c151c4ef05450fe61f983f8884b1e5c194878c84e70ca4139437389de1a3a0ccc199091a0a5419f833d066e193c26a868f064313ac3db40dd84ce0372171c5ab0001066623a827303fe125c171847506521c1c1aa8339067643446dd819900a21d52171c4ef067e0cf426a868f0c9e0cda151c33f067a1a3c3068a6e852b120429c42738a461f2a0ffc2e303fe1c040ff842509e63e0c3e087b1090e0ca20ffc44909d213cc208842506760cf418384eb052a1cfc57685690dae1b6436e86490bd619541f180ab1b6a40ac18d81250ec2166c151827304ea0b140ff8320852b13ac27484f31f0610441b990d109ae0a5436a8aed20e21cb21b9c4eb084a0c1c19f833d0a7a0dcc84c453d8e6e18243e2444985c61c3c2758425060e0b8c19f833d09ae17f432086d50d9a4264224870920221c1a274c4e90dda109427487ab07d7028426a83ea8a730c1c28a452386720cfc26881110afa29ba06ec5ab01b9145619f833b0b3242642738b50884717f421144e990ce109224ec2b303bd11c6159830705e21b943ce87a6884b11c4212849d0dda13cc7c184e90dd1127628a849d08ea0d3a24ec47109e614547c184111ee2049424e85df0f651276291833f067a127420e87350f6214ce57684eb20ed127619f833b067a1272291c4d709a21f2a228c2950d121142238c2e30e1e145423884e90e0d14563c082e30dea13cc7c1877309d304442688339067e121c83e8f45083d12f630788e0893b1f4c273868b08a91096212849d05c60054387449f88ea107626b8339067e41f42c3841c893b005426b82e3067e0cf4238870720fa1b1434784eb0e0111c6249834e88af177c60e44258f021dbc2758339067e0cf426b868f0cda1dac1f480a107950fe619c833d15e6135425e4353867e0cec2cc8456866f0acc0ae4325867e0cf41a942e3866e0fe419282e30fa50c961fc83250bbe1e02192c3f909e20c9415983110c0a05743d687ca87f313bc1fc42e38676120414882e288471b5484c43f9864a0cfc19e84d70d1e17f4306861b045a2ebc19c833b0296051c6df8dcd074e3182171c33f067a13a424085fd0d120b8a1bac2b31bf90dce26b907686a7188c0bc434f8bbe144219bc3250a210ca619c833f0b0e133c20e844885230cdc148428b8bfa0a2a192c49109260ca4341832508ea13a417183379dca1b5c85443258f8a134419243298926124423a86890652126c17184d10f890ca62498491065213b427487b686531a2423a833f067a0b8c3e28693064b11d419c833f0222107a171c33f067604a4228428b8d120a2a156c07b055a059216fc423093a10920f7c1ef04990b6604d885c85570ad42a6426b9d3e1b44395412d84d6127c096401d89a6007214ac33d067e17f2148c49d09360a2e2cc844e84f7010c654811a84d70c3c1f785691e4d09a6155829484ab111c2218d58844f1db44c4420385aa3b320ddcdd1088637920d4cd591ac2110c6ae41a1821e04444c2419d81de2b02007c1d7033d0036006800e833700341a940c5801a03120cac00d0d5d064e006867683230034333418b801a148a011c00d004505d602e8fbc803f013412a400d803e15d4006401f8322007c0c98f36801b00346d3411f8aea368206ec59d0001007e00f87190e4e0c1c00f80dd0e31007e00f83170522003458b401f8e4e1bc40ca8191023e007c38c411f860a0376178800d01ab0c9405ac2710ca1022e244833680b71364249850880ab132419440518b36000201fc599000100d622486c50da242d2019c405091a11b2018cfd916b900be2488f88805706843714001805637c40008dc7005e0e446ef402f805637c4017853300a100be0008dc7006200ac6f880330a4e157c6ef86ad0cb600bc6808d80806700046e380330072015465c4031806a00c46334035805605d46f84031805637c401a80311b26019c02d8df5005637c45988b3303ee00fc6d28cb903461bec0fa81f103c2155c6db8dd3018e09e452d8965041a336a018c02b006237c202dcda5005637c45988b3303c6072c0eb81e118ce) (q (ReplayFast.packedGroup 6 0x132c3d244678cca07ea20ec5b11d190ba618981e484770eec1df848f146503a60d7823b00920ba2062c30101d20c540f482fb00a6031480790d107ee35bc7a8846704f10fde2b88f7a818b0c040748053062a07a417d900f018a19cc1268a57083a3c4a062c0e90602403c029831503d20bec0628673049a295c4fc8f130ae215d40c58047097e155c30f83bb07ee3be431b4673857a403a11dc23b0535146e12681fa81d30c0407480cd09ea0c5c5808fea87df05346b241c786d2151c23740e98602146c0e380d90b1e17941f783f5013e01e44ad80e91175071e06c858f1b3a00ec0338d8b038e36b4195867280cf019c0434673964606fc6bb81ef0345146e18085e50ce60fbc46d8869015a248c28d8ccc8ce719cc2208cd301b2163c6ce837909122b046eb806700d20ed46c58dcb1bb21dd435140d799da035c65e467b98be36740e48d8a8ce70c0433980cd062e13d40478fea8cef02741e34675862e434415e832e8ce7023c2c740e9844203a20c4cadd161a062206dcced1c4e036c63b466f899616a62448f0a8817102c2d4466d808200f421b466980ca01a484846679106430c4394171881605c20dec1bd08d505c62d181708c9b1ad44dc4559815a1562323c019001633a40c446439bc636340e58d9e8c8307a417d8642828b051461f8c5902ae318211ec4bb047907366d68c5f039a362a20dc6b11bce106c6df4637921200744894559815e25a2080c169020112e66928c93028e359211ec4b9047a0ba220fc3a1072a320a180c301045620d441f84cb106e137c20f4301860208ac2ac8de08c6b02cc41b46238c6a188c4534635815e02c443b4627876e01041df46258ac215da180c4f70bc10a2e177830102ba3bdc18d813905150c06180893c8c4702b44a5461f8c3e188c1bf86948c47373c1cc8c5c8c3f36ec6e0838d18b51866088810f1035185642a83e710991826271861882770acc1538608826704ec09980228c130abc4b94603854e23ca193c2b1043e0c9a2fdc7f1102611cc42a45ef89523b822f1c233052d14ae2958f21100d10862c384208afb176c2be8569215a24e22e5c30f1e3117061e384c087ef0fdc1f783f513ed167678090471db515f685689a48adb42b44e240c589ea0c747538185026203122acc3ef07ea276a2a2c64d0fe109e613c81e5032a0852074ca4f015a03a2127c1b1049d08e611c82968a7b166c4d3451b89c613241888bbf0866039406b85ee89d3166c47c44dd89c2146a0ccc1e90332269a25ec59b1f5d0fc655e88e0803b007425e869e825b13cc7c14055825a091402a89f307d6284202ac12d07e2015421284e9119d0fc600a805483cb173478e4199863231ca096c12d048a0354112891909ae0fc206ac30705e20352002c199000904b60f2812c88e30c5417d81e91f8e403a0f2c05503ca109618a845683cb079400a88bd0bbe1ad460a89bb0662263a0f2c5df048a238430686171d3e19cc367801503ca11c426b8331149e10920f2c87f18522312096c24508f22772045c3b70aa6260202ac1e509ba04b4122853d0116089402a891e8a7b279402ac3bd00a9022e26482f709c20c1c04544dd825a27cc12282ef099615142f18225125504b609681e583ca288a194c32918510796122809b182a2672096c4dd048a04b42a284e1099614f40f2899e8a8b0fbc50e453d899612248698371139504b6122896f143a0fbc096453983d231ca299c31503d2138c2658c730a4712242fd4515846618e2274c96f08e6287224fc48921fd11c65278b151281109676e893287bb121c2c3905d20f9091612284eb10a10916122883b066e0f743284245884a216412280150fd911462b48ce288930b0414944318d4e195419b442590a2216c265884b083f0ef43914245848a203c2398850883b06545da43df85e241bc30a8300867f07a418c8aeb14ae0a6e0d8818a848b216c19f883b05de13bc18881e907be207412285db0aca09c4188861b0ca22a2419180ab0536086418c882c87bf0bbc277831104e21ffc36a861b0ca217645d783230b2e049414c829f1dde20b219fc85b067e305440e43dd84e2216a19fcb9b056e0cfa1a1c4d50622187c3138ed0867f1ad4416433d8c361b5432b8baf0677165c09281d2864b0c4c15b83428333066427084cb067e0cf424484308333066419f833d0fb2135c192833a86e71ca48594371856e2e6a1a9c2a31d4d0d3e05583e286770bdc26b86c50ba10ce61818c6a8643043c1578eba83270c5c27a83210bc9062627a819303110ca62f586d915d90c9634784eb0f750c860068184854702f405c8022852302f4866428b85321afa121c599048507fe0d38274833306642688199064a07fc19c879106e21f4a121c2af0b8d06660cc82430652135c3c0424385460c84121833b069e11fc14582910df90d3e0ff82430f090a8e1908f71024a0a8c261853486430c940cc87770fa630543a4832109ae0cfc19e85fd0c82129436a86cd0c2e41bc758822d0eb21614086825e848713541948339069e0c9426a832906721f1426c84f30486177c286434f864a07fc3c884d5067e0cec19e870909de17f43db867507ca0f7c1ee80ab016615947bd873686730ca40ff833f067a139c14582a30bfa11fc09286d51ee242a437c4329864a06640ff87650eee11fc14542a3867e) (ReplayFast.packedGroup 6 0x74c26384e1091213f434f860f0e261a7436880c1063a059c1028bfd1de9083e52b8194840b25ec86982fd03d23bd44d381e50329074e06e818f01f906662d5803e831f060420884b501820c740b385c51dea11c4038856b1f85037607e84c7018a13840c7848909fa1a7434f860f0e2613dc57a8489098e066406e81b511262d3444241999156434c0cc418f831e179c34f84c7036a09c4102418f818a0c5427084c703d2063c24484fd21a61a74639889c831f13841b8818f0d3a1a7c565827103a506d6188873081fb031407e85ab098e122427090d309fa1a74368803f12822bb44e040fd818a131c27084890cba13f434f86c701fa0b0c18781b50ba2254a0dace9904e224da07ec4e1091213f434e86d10cba16a484c80fd129e279207ece99126615a44cb40c5818a03f400b84cb09c20d340da80fd09ee178459a8af50436082c120820e836b03f40da8017018906d607e81b5054a132c29987a5112d0a9626584e10a4613841b88acb0cba22220dac0c5036a13d420880fc85170c647b2426f8ad6189205dc0bb017e008a074c00301d10906271869d0d3e1a9c74f860f0caa3ca412084310a05090613889aa841f0afc13741b58516090427b81b5041e1784137c2a51b71083e0da828b01fa13dc2f08db904de083c34e426f89c6063a107c1e91d3e1b446398baf0f4205440a4814d041e37ac68b8c6904de15da145c241036a0afa120c0fd036a090427b8af50bc22cd46dc826b84160aaa120c4f715ea178459a820b0581086e16082ab1b71074e32e8890836b03f40da81d3040b1384263818f0d3a1a7c368860f0e26081485688a0840b0dc444841d381fa138c18a81e9031e31cc34e418f898e0d320bfc127054e1c7207ec0fd02fe25840bf80fd031e434431b89be831f282c23988c082ff03f4145818f12b6137c264848909fa434c34e869f127a3a7c36886c702fe2ebc32b90c3024a165c0e98930831f03f40c790d1061e132410287a51371063e14580fd061e13240c788bb040b15a42d4418f861e132423984890d6a0f3c790821b13721a7c2cb81250d8e074c861898c81fb063c07e83e7036a25a20c7c0fd05160f9c26381b5031e43443d289c4831f138446484890cba063c7628f210676266a0dac48909c2131c17384fc831f0c244e2417f8d8e434474c866681fb122407e828b0a021a84305818f02fe06d417c84c7040a0c5c27a85e5030a0cbc0928299048234dc28d424189ba234a102c4dd10e906d6280869f0d8e19d4333417f851603f40c785010d3a1b44263830f1e162bb42b28205062e13d40bf81b50401081626e8898831f131c0c78205077a1402102c3091289063e280869d1d3e194c34f86c70da2425c2b640fd8912145414580fd1d324344280869d0da22bb433e888a81fb145414584c70a021a747628325061a182474f865309c61b441338f2104d63aac2b28205068e20246cd84c506ce19ac280869f0c1e1a7417b822d18020b2407e85790482063a262c4c51335145686885010d3e0a2c28a82b70b951456280869f0d8e0a2c28a85010d3e1a74145831315a208cc2e5c2710afb19f449b45158cce220c17c8514840336746ed82011b1514a633e8890837b06f4234415f855e057a28dd0c10cf50c861798320801f14a400740dd8882037227fc0c500a90676031819c89f7190c66a449f85de1e9a1fbc3050ec508a61c382288603072c5e9428b84560a2c1808e1707ee252445289db061a02cc24f43f787ce27a445383cf05cf0bdc173869e86030c044a4830f13b615a4337430185160f9c26390d106010a2e26584fb05160c1427184ff0d3a1a7c3538e9f0c1e19542188178851713ec1fb828b0afa21e227dc3f709c2252426384ff0d3e1b1c84b895288630bbc74b814921d50fde265843105160fdc26388a508e6276a1fbc3f709c213fc34e826b1b390fde14584e109fe1a743688aed114d0a2e1fb851b09f6256c26f84cb060e13fc3c7869d0d4e24c43688655051515f626384308a37131c1fb843189c210c427f44fb8606122415985010d4e0bbc45843f787ee25244ed84df0996146a1fbc4c70afa252c24484df09f61a7436890d107ed146e244851a8afb434424484c70602137c28d4545832203d228dc30f0ad219642ed43f789c2172c2be43018f4a269211dc0e118b10316180851b018a424a074c1e901d10316180851b018a08ec1fb90d106e20c542708d6f0a8a2bac0d78f6f0c81151674e87e10ee2151211dc0c506023a7428d8053062a07a417d85fb0ce62e6c52b824d032a3c4c25f857500da3f640ce823b1d8212247644673860219cc28d45fb9ef6159474e84e10bf613fc3c9869f04e220c22fdc4891e1630bc18583e71051146e18080c50bf6146c74c84890d061a542648f211dae166c23988288a3717ec18083170c8e13d40b382fb0bca05fc1978a3716ca199428d45fb818a1a3c27085fb091213f434f86c70d461a942398855218620622fdc4c90bf51a9640990c310051a8e3f090c30fe11a563f886b510611a4e3f985690ff5062686081888d1f0c0433ac2fb0ce91a062ca86808d1701041ae46899bb2362c0e58d9c8cdb19a4336808683132b744de81888d071f7c35a88048d03186408e88571a25031618080c521260c0406282fb06660c5c6d380cd19bd102e205846e8c6f))) (q (q (ReplayFast.packedGroup 6 0x227a2fcc01d111d17c600e88ac8bd300743f745e7803a27d22eec01d13bd176e00e89d68ba300744c845cf803a207a2e6c01d12f9172e00e89a08b93007447745c7803a24122e2c01d125916de00e891a8b53007440045a1803a24422c1c01d143d15f600e8a168af300744e1456d803a24822b5c01d10a5153600e885c89a300744b644c9803a2542261c01d118d129e00e8998890b00744684483803a281a22ac01d13fd05e600e898882df0c4427782950daa186c32b81790b2e05ba209c2c10a9a0a346824349899236e219dc8570c3234ca16bc493204909060a38d1682ff194419b416d860e17e2074c0530329012e4f4801d13ea05fc16b89f3091a27bc2688111009622bc12086b508e629b40b689ab12a60bac04f83191e2603a4575404b803a05fc4fa82d713e612344f7804b13b2044423a906b21a2254c4d5856915da0a9c2cd86d70002182c2f4900102ca17241cf8dda848300744fa817f05ae27cc24689ef0096276408886110c16090448342d7803a27d419d88af20d6254c0bf8475009627642738599169e1b5c36c89e91dca17ac1a4417f85ae22bc0bf89f3067727a402589d906c20c4423f90990dae3b9422a42d793d205fc4f989e10ada00744fa84f3040d090615a848482ff012c4ec89e102fe27bc241833b1bad05fe00e8f8b13e9012e00e89e9009627d40bf88af09e63dd47c1849113de27cc12089e082ff15ac00e804b005e27d2025c01d13d227d426c89e113de012c12089f28227121c0bf404b803a27d402588af092213644f784af095a129c25489e908e619844a9860d022625fc10586b51355012e00e89e913ea41ac2bc89f30922434400e89e912a62bb436b85e913ea27841e184eb09861b542fe85691356166c26c89ef0222121c23e841305ae40046968e6d0096144a16bc2d71cde3d8c6974579803a27d44f084d90adb09044f74455825211522b5cb3d13e50cee1f289e88483007427389f5067622bc279906b12a60c3c2b4824113560c6c0c281250b3241ec85c45598b9a062a11dcd97047632c204dc01d01350d9e00e83668a9f087c6cb453d80de353a299d0bb15d910c61828a68883f064407c42a58862107c29982a5072639aa299c39f1cc514ae00e8c3081b7036c06f80e7186d114622889270b1223aa228c5870b1623c21b8c4eb08a10d3600e8370853711dc7a2834c83cb2e5c2e741b5803a279a015c1e905fa06d401581fa832b07a418c81e5032a07a418c81e505363b6a294c2af164d14563688aed118502b63f880ad110512fe2ac84be8163188c28a40ad816202b44644523857a024225fc4bf1025146e032813e8a2b201c31a87e48a070c5c8254501817a3cfc03280f6869b133c1a644ff89da1c2a20fc475083d12262448ba089fb007449a421981ee003407c4197843206c40cb43f99d3e1b441fc44f98aa63fa20ccc199048913de868805487ef0bbc1fb44e983320152271c319035e178a270c1b10bc5131e26384e889bf3d4465644dd9e0a3fa2266c3871cf1132e0438d671675132668b815318d1083e18e816703d20bf4107815a898f11040cc41b38ad606ca0ebcd9d03ae3762205c40b08d513163ae8c5080ef1a6403b44bf816602b442a44bd866216ac74944a393d22bbc4f143cf834e0f3a24ac5990a7911f615390aa88f716ac25e800088a716242e386b90d761a1c3638452886310c420fc47b083e0a9223dc38f07360e74643447180d63c6c049444f992a39cc1c48c8a88633214649442380960d62210c0091505100e042808300450906120868d0bb90fd6183860487cf0c1c381424189ce0902091c3110b32048a1e7ce19218a38da1decb3902b90dc64a888ad08e6279a162c2c50be10d9e2d588fb00010d3e04b80d086770f0c275831106750d36201842086930d842b48455089e0494251834f20550cee266833a81fb07a417d816705d215c407e818a868f136421c433f85fa0cfa115c22b06dd0cee2018422864b0c1c3a8430d95a642ca184c59909ce2d3c34690b885cf08cc13142c99bb236740f08dac858700047638de70b6e37ba152ce651d060e5c64a428b9e0e0994708427985820a2c15f422b8dce153c780821682df049401940c584f21c4a00ec22b0996007415280c5059211ec34f86c702de425c4f0416f88f61a7c34e86d10d8e183c315859921322d3c161816f021a0b9c4df837112c10b9e758858504be0b8a164c47b0d3e183c3638713212e264a152c01d018a2774062801d09c21224869865d09fa26ec4c7869f04660adc17c8639142109e608782af1689090609585a12171081609581290fc5074e1578814836b0bf40f484950b050076115801c81bb061418d8822803b031406e801d00aa131c270847d09ee13f434e86d10c561a7c3078af5036a074c0b3847d10461c4c18d8599102a3ae429541b5898e138402a847d09fa1a7c307869d0da206d40e987e4803b037400e84ff08fa138426384fd0d3e0fd41a4861481fb06c425f401d89fe03140cc80fd062e0bec19784ff02ce3a6400e81e9164a09e200ec4e108fa131c27c869f0d8e1a743688205003a2d3c2be4205969e1a9207ec0fd09fd074e1b582c3213103f626384e108fa13f434e86d10c5606d407e87e3003a228207ec4c709c213f434f86c71d321a8c1fa801d0a51037607e80c501ba) (ReplayFast.packedGroup 6 0x22cc1348984845b01440d0860f131609a445c405182f213cc116850f0a221364028422d8bbe05e2028c1791ee2125c868846500a206920d0cbe7047e08b40d0811d0b2a16fc689422d82f213642ef86110c16183474f810f055e08b42798f7115661432116c8b902f2177c0e290671409089e05083cc8313331c2c04179890630545778179044e194c17c833d0c1e1b1c1168eb1021a161412f81a50d461ad430a8317065e0d9c00085a1002e140c0c48e0d093238ac79b433d890630540bc86d51d32115483881a484d31ad419e81a482ff219c4fd817f060e29f4112891282ff126c1348845060e11a418f817f0de1126e134884505e211f60ff805484eb082c0d2426988d209d4183826920221c0c501426988fa09d42348307056637f48088269116511f6433827508d213c41838703066e1a84501427584ea11f459e890e88fb11a423e82f10e5e22d483582b312b20dc44fe447d8e5e2812234c483063e1a343a34411854e166c23e90790d76126c2504373936605042d5903b1ad50cb62ef9066862b13bc1888e9f0da22ebc2ec90a9024a165c019805484eb0ac413a8747140909d62cc84e705620dca134c4f308220c7c4a3849c824f04a409388f884bb1aa412e41ff89ce1664159830c834b0b8c32e81a5134607fc44a8305136e404479e8dfd136107fe4d781a5134626dc0ff865d20d624ec17882e3202214cc4d841a5936e19742ef82e320ce06920ffc1ff136d08f61e184fe83ff209423c89ac834b2bbc4d8415b93a62bbc4ec4031850a01c40188fc2827b0684116898a806300c40ad8fb5050a01c40d282991722155c2aa8551089e04f427a813108d212a42028269047a2c0c36081ff0546029c07c423d8aee034c18b84f516060cb43608a5f146e08241ff823c84d313d4285865d0616176c3028652827b049414c813d020e11a426d84f10c2a1974794861d0c921a8c13a403182b60a1437b8269006212d427a8b71057a0afc18a8ab484d30a14038815b0dee041c09e826902b610147758fb50c4e0d7437f4269802e023a0adcfef1f6a056c1df8269050a0b8e4d982e282b70a140388a6b0dee05045e78b7502b509a67da828506f209a422743ff813603f21f8c3ff0bf109461f8825109fb13f460a867487e317e42428d030c110946527861b0c1e1b1c1f885cb04a219ca1f8c4d71dba0fc22b5c0f901ee029453143cf8b360f3a1f8c5f907e217420dbc0fd013615ac0db86668ad703f40db809b003a23a4253454d95c242620dbcc15003903f607e85e9036e1ad434141b7836e1a3407e85e90cde0c14177854d0cfa29a42b5454d863206dc34680fd0bd219bc18282ef064614e432741b78cae173c60a854c81fb07fc07e866f05de1a340db830d0b3213da0ffc1ff01fb195c2e783170a9a135c76e86c50da230740db863920de19f407e86828caf3a6400e81b70d062b84837463995da15aa176c59b0cb10a862cd863883ff19bc1778683054219bc34a830d036f13ac2b5401d836e195c0ff85e7054200742e582ed0b0613ac2f3859b061907fe0db85e703fe1cbc311418389ea02f40c141ff8dc2121400b8675036e179c17785830cae0a841b841b78dc2121432b830b0b3606dc2c184eb0bb21b5c32482a706ce005c2818675024a07fc2e241b78b360c2c2a6801d0b96043c2c184eb0bb21b5430781b70ce50c8667383208dc31ad432b44b18cb212c431244778b0e11dc85e43cb87860fa41e544cd9c0e0b0a227c44f0dc213343748c8c8df33c1478346f59a7e051c6844429823a10a483446f3a126403c19680e887ff305424241db83b635ec6a98d7087930f246a5902d07fd1bc6420870310651bbe297819e8677165408e833a8c33165408e861910ae3472264c307061e1322351c59b0cb916a6125866f0cfa087c2d4430386061a8a376cd691942051c69846eb9ab631dc0a78e488dd31b841c28c9a8dc3113c266839b0706323a266c39f073a1332227c44f1ce60e841c58e748da70eac81146cf9a8a37940a88db28d8312a470446bd85821af235fc86511aa11cc47f46038566180a35ec2ab0acd11262f1844885cf0bf4173426384c608cc15f46b9885e1aca358d011005e3e6a12ac2551c89104e08e84128d5f35140a38d108d5b2404577804a8d4f16ac352c4c700010b5e16b8f108d470c1442f44b382b2350a255c8091e4a0efa162c4ab09650a5624382c482ff0a540bf430d860e0c32229c2af08a51a863278405091a1982291c5410a451a7e8678047808e03e2162c2a70589114e27385990902114a267c587099e1af2162c59b0616161c23e82f5058a1ae234ecd0518b22f3c5ef42438902090a0a9c5671896054c67c44c58d3a13140ac815718791a766268d5d02aa33ea270cac31462051c57442e18bbe41d212dc2e10006096a16cc3190b4a138200ec01d05b1089e00e82268d2b00743bc468f803a2892125c01d04951a3600e8a4a8d0f00743c44683803a20ba33ec01d102119ee00e88808ceb00744b84673803a284a337c01d10790ffe00e83fe87fb00741fe466b803a250a333c01d12e9197600e89b48cb300744d44657803a2732329c01d1401190e00e8a0e8c8300744654639803a271a31bc01d13d918d600e896a8c57007450d4625803a27c2311c01d1445185600e88b68c13007445f45fb803a)) (q (ReplayFast.packedGroup 6 0x8844a984791291035e17e8194810f021c34780d708aa21bc66740d7810e115406b819d08fd035e043868f01a616a406b8b0b08aa08ea06bc68f01a600240038d6f00560ae4670408781a6039c04380d71582060206bc2bf01ce018c069808700aa04d4234408781ce106c069849109e20afc0438b01026a035c56080650cd201a4237844d08163bb40e38e4e810f13c420d849101ce06cc0f480868367018c03281b300d2102a043c41b0922039c06980870082432c5a38467042e085418e8d6e88cf106c2b887b281cf106c2338491057e163c0738159028a003452f4467857e039c0698055026a119a23fc13501ce36b2234c5ab0b3233c406f8e5088cf16ac2cc8e50830304d415f80d300aa16ac2cc8180889b04d415f844d01cd115606983ff0571039e073844f826a3162226c0df19c20674667441b857e106c09a807d18b1106e069808e882315d4116416d82da21c2200c0010e9a16ec2dc8de287fb37641cc8dbc87e715fc2d3437981a60de4111822511b90fbe4bc822511d50fb67bb8364872f0d8c7ab8396879737041e58de287cb408c37380f687b337846e4839106f60f646f943cf8ce616dc1b6c2b10e8d0a6e6d98c65029a351212ac111053506a60d482551c82113472b4255888a0952193c23305fa014c0f483190b6a07ea0d5cc591b5e053c69e4149829206ac11642fb967a0152170cf3906c90a7e1978c7881ab069c3f5886b053e22a411280d4853f19042ef82fb10d6069c3f5845705c20c4c43e889b04420f3a0d3c641053e22a421285df08ae21f4189889b10d6069c2cd83271c4a16ac3d98e0d06e6388a193c9650ad50a7e466830707ca2334193889b06da19540ae829f10d5035606a88cc87cb3014446432785fa0c9c074887c864f21ac19385150c9d0a6e14d907e87b33cec6ea43cd8c6a2bb42be425984b2106a1cac3cd07220e546eb43cd9b7e0e3c6de43cb865e37621dec3bd0fed0de64a6883904422402186c4e70b320c320dbc0d3036d02061bc808087930de42af439786f20ff21a8c37906a10d961bc836486c70de41b1401b872e006a1ccc39900350e561ca801a87830fcc00d43bf87da006a1ddc3e500350e4e1c9801a87230e4400d439d873a006a1d0c47f00350e361c6801a87170e2c00d43898712006a1c3c38700350e161c2801a87070e0c00d43818702006a1bfc37f00350df61be801a86f70dec00d439f8742006a1cdc39f00350e3e1cd801a86e7157400d425184a235ba0afcf0502bd0da61c883c886c3012c41f425b85a6096a1a5c5590d910cf68118f3b045902b625f80ac865f0e3c00d42e98842004c08d415982b21baa03ec07d00350b8e6af8e55029e31ea157c5130d610ab62ab807509e23bc206dc0db1b2d0a96006814483a70acc0e94275856620d20b2c06514d6380409f41538176085a0a4c1650292054a078c06b0cc9027604c83c7013a03c2135c6af18c906460c882a301e909a6135813484bf06442334247813a03d20b2c4c50bae052c0a78c4082b305940ac83ee82ab12e4123814b02aa313a0eec3b903ba006a00cc6910035004e00c801301a109460538f130841091e6928cfd029e3112116c2a50782006a115c5d3026905260a48151029a311a0f5cdb11b56333c6d686871b2d05966498151189d057e7f78fe90425032e1b0801a81530c4c107810f0136091c0548f2d0c1a0fc429c82508153059c17d820f021e034c1238f2d0c22182c0af80a905d2062c294801b02ca0ab4065416588ea120402a83691a71057e107810f048e3cb4308860b01a6049409c80550902057a054c20f015201ec065c5b704562f5c2e240a983d6083c08782471e5a184430586f3062608b40b28475041e043c04d80d30902121c02a80d309ea191c56e8b65019602a408c806f00c630b484880a10c85091e26b84d50ce508b6157820e845716242e2420f8136172c23c85d0826f0c7478286f90456099409b41a58ae6353c06041a18b3209120c7cc15094d060666080e51ca104d615a860281af035c06f80e5195501fe03f801a81830efc227801a80e701cc6a74017831e083c0c080c1002e04d40978544802f41ac00e831d01823a9c26d801709ae0684183878f07be199a0d0c4b10b9905fe1dd81798c3e006a0adc34b00350146245801b82fe006c4ec815b00a227420adc01b02fe176c0ad848d13aa139c0bc897702162cf445181670342006c0bf8ae113b1068684c906f04ea251a0bcc01b02fe27642c4817880a313ac26b81790b0a05fc00d85db02b613640288833139e0f6447083c30c26185c25286710802429c1e54179803605fc4ec817f0036014441983d9048d056e00d817f02b505be185841080a305bc02882e282df01440d2817f0036176c80889d913a641f436286d120e22742028c17f0036176c02888a313b205e44ea816f02b505e60bf801b00a22cf4451413d87a63742028c17f0036176c83590d1128e275400d817f0a9a276200dc179002a014409e801b0e2613544fd413d845a06840288179027a262c212892f130602cc38a859902de261a116c1a10d6a3a640d241a180a222e431988b30036221c0bc85df20ce0cba028c1790bbe05e412f906700a2068412f822d04d2221c197c33106e509a60d0860d1d3e183c0bc81c502de09a44c3425f80a20684307822d15de) (ReplayFast.packedGroup 6 0x6a629e80f6833b3fa47f78216832715247808265042d063e31f801c8303095c21a8b3e82c7215c72d41619b5e34f42228daa822f01a46a740fd80aa05042d581a8815316641028d6081373fbc0bf404788be0d9200ec09b003a02a402385fb11d2130a054c09b003a03f40238beb04261ad4054409b8136011c08b81610be2178459a833f0699058674c8117808e0a9c1f886f309fa11cc0c7409b863e1a343a3809a81fb03f402385f10d6a196207ec09b022e13ac17881610442026c08b84eb02c203f42f08de082c3011c1ef85fa822f06d404d82f1008e0bca07ec09b05e2011c1fc82f28137026c07e804b022e172c1548af70582045e00e8583008e1214239867500a60cfa023c181008e07ec18b85750a81011e0b18117008e026c07e816106ce123c28185e50262118c1518041041d058e34685e1036d045e02384750302058400e836705ee045c5a485030532049423280011ee60a8208bc09b01fa058400e82f7002e132434683cd0915011e04d80fd02c207ec28083670a06179409880b9004601040238117072a12246f18dd71b7e18b41bd8dcc822f045c023809b01fa07ec0b083670bca02e428085030262008c0208403077203e41bb8193000209641504117808e058400e85851dda2a9c00081110541011e04d80fd03f605840c083670bca02e428085030262008c0208125033a0a6400e81170876161475886cb0d9a182c2f68433013e03e403c808502c50106020804683f706740b082be836f026c07e80170992058400e85770aca425c0ef86c505da2d620cec181169208920c0c09b01fa058400e801709ae06dc0ce84fd0446087c0c08658836f11a40cec161062e0af47674173833a07ea054c1730bf5026e04d80a9036d026e04d82a78582089214ec48100a90a5603c81ab029a12ca13ac58b1c6503b6076843284933bb434d422f877a1f720e3c3cf038d07960f280fd0bbe0bdc1178249052a166c15382f504ea419c06a427584ea03f214ac0fd0bbe1f8c13ac31720ce150419d424981fa092400a87e2849309142d581a101fa177c0958d6b002a0502117c0fd0bbe03f435a8aef167a0f0c41541e581fa0c4c22b410d83ca1f9c08686b5104d04361178817021a3a6441a422f982a21320f2c22f104e434412281e5102e03f408688351ee20494229884c845f079440b829d045e043c124884c83cb043441a80fd1d32209c17c884d09ae0bdc34b8f7100d6049414a8849065a136422081e502861614204811510c610e416b843c821b0c7c13a884d09ae0c1c17780fd0dca181424f810d10921614752830d00a90f0e833824486e31c447b8432d865a091211ec7f90ff61fcc349823c82c701440b142f3836a15e42ff84c28447171c62985c8842719ac35a867a831307a42ce821282e711cc2bc416182c205cc05480fc82e706240b0d0d1002e0584264868d002e05cc31284d104460bbc1b841738e5e426457085e682c3005c74c84fd21a2126c14c816115c212620b0c6230b06172c3398c6d093215a424082f3021e13541e186d50dae1b642fe860f0c1617ac0b9809f01ea03e4055807907c6112c0b0449b86363b3a24cc30f18da2bb42ec85990c55122e5778636879b0c8c32786d10c0a0f32241c06f02fd11fe07c8a2b045911f626c8493085e109c2168ebe837b20240de44698bc214ac6a8401b9c72392400d8c7687030e046de41c7838e39a21c0cc5f0702372a233cc5b070e36ea22ac3d507a23342131c26305810ff61ff8c7f1ca60e1c1cd8e471f8239621bcc37907fa316c1c88c6287fb0e6c1fe444d98920e14621441b9a16343c1cd8c3e87ff31fc71e83931ca50ff66e0839307f90fbe1bb8fef051d00d606a886510da00d443843cf879e0dec1c38c88879f32441c98e60879709847038562872f35dc5c0803919050dfe11686b30289070e2d580010386131a1bcc3fd18bd0dae748839b1d0d0c9631482a4864337246f5801b18d10ac61aa8dc8854b37246f0837b1ba90a2e2a4828a849703bc152423b872a0f2a107c20f047637041bd8dce84770e441c28dba844f36c46d4862f196108963468af68447160c3a382b10ad9057646b815c8443193c34690ea82df121c0b7418f831e160a107cdcb1b7a0dfc6ec41c799320e0473b419587a20f4c6774189832a0ffc07e80a1041e043c0c483e9036a083c15481c68313342c0c48cb4838f0fa419281b48367367c2218d9a832b0f3c2ee41818b9a162419040eb8a76039e1e8839680cf019c0c0408795de241a033caef01a6039c112806707fe14ac2e6807b01d5019e019808702ce0604033819509ae082c82d83ee80cf019c04380330366034c04782ab058229820d9c1670216082a033c08721a2021c01981e90636057c24984f30636034c02d85750ae2030431380671db5065616980e881d70b04075418181ce0894019808701c227a44bf82f313c20dac830822681d7043c34e40e781ce241c17780d301d611f2073c08701a6039c27b40eba1a2021a073c795010e00cc60a88e501c30bf4074403381a60384177847d01c20894125822311c6021c0198aef06f1038604380d301c213da019c13909e6123484880330aa6168c0c540e181ce241c46a80eb01c22b6c21940eb8496021c279831b1d4e039c48380ab11fa028447086130c0e03ac1f488fe81cf)))) (q (q (ReplayFast.packedGroup 6 0x224220816081130e2402a82f508d602241d6827b19c207ea182ca0d08322882124c225060a089414e81ab00a234f41248dad01a60eb46d5805f01d615cc6d9429d8356014414e80d30106089418f8d3d1b5a0c147798dab00be03ac6d9857316861a6a182c5750e99058669e8161088e35cc10e8304853b0c7c14e430581160002175c49700b1060615383b3030210da13aca2b057a3f3a139c3d519d509161e883db19d907ee6588db11b5a0da46d440b18d160d74515842101e502b605680b10e2e133c06a41e5952e0d744c0411384e6000206fc2590aed03161bd83808123044c06f80c501222bbc4f4409181222bbc4644091869a0c5c0488225024a0ccc14c847505d63dca062c0df0226079406289db11762824153833e83cb079441b40c589aa044c06f83c1018a229c4f182a100b5031606f81fb05420d3418b805b044a15040928475018a26520fdc0d506760af446488c50b32120460a84bd1115044e08983070e061cbc427833b0489044e1f583070e061cbc504833b00a9037e06f83050226276c4338a0a82270c44050847913d22bcc19c8751068618344b4829917e2271206fc30501be0f045058c15131a0cc432640df860a2cf402a81fb055212a419d831109de0c545058a190142121c0888593022618344e28e9f06622a242ca899b01be09d218ac2f515de1984504860d11c10c1618281e583ca2152182c311106e215417882b31bfa43ac42783150c9d0bb6644839b1ce109ce28f8d3a825f0c6c097818484270c5c0a04037854e045401b41fb85ea0aa4109407d80fa09cc7fe835908c60ff203ec2731ffa0d6423186b903f601fc176803f00fa04443fe41fb860a07ec69183871a4d07ee18281fb073634821c2c259057d0d6601f849685db09cc7fe803f205e03e2139cfab041d068601f864b057d05e615a8f32807f0fe417682bd04e600fc000807d034100fe01f82bd07f2023c706869902f109ce15e83f9011e00fc62d82ed057a317c1bd83911e76318a01fc3f905da015401f82bd04e60fe404782ed00aa09640878c5f1c1a42141c2410f80fe01f4087427385da0fe41e68055085e0af404782a704460a847e7835904e6297c29283c70252312c03f86f501961fea1fecc5f070b318c1c28c5c871b0afc09a83fc836f0e340db8425070e32821c6ce8b1cee0e3464c43cd885e10b415e8f11079a0b0417382be884b0e140db43cd857a0fe404783cd0849109e1508222884b0aac1fe442381ee03d403485d487f30af404cc09905450dee233837b07f1106e49188ff10d21c5c48f440b9d5e003a204c903025221921fcc39318b90fc616082ab1b590f9616082ab18b10f7e02b80ea87b3308415f43c783ca1fc21c5c42302890c162268c4483f70e341c28c44836f39fc1cd8c9080b30164182902303f606dc02c8305204607ec6e68de3070a375a1c1c90312560c1c24f437582823ad415d41fb80b218ec0fd435384b20892182c05903f60c7c314423b84760c14648838319310c161ce838b1ced08ee7438c9f070e39f202cc05903f708ec14581fa83133c040c442d1856210646f042a3844a0cec15e829f87ca37841ec8dd5070e0e14634863b1be5097e03c8cc907361bb20e9c4c108b6041c0b2409981320f7c102810b0aea014c0e9825f05da116c1aa817f048e3cd400483c682cb0594151851a807b1adc168803d025f0c6c097835284bf15d40e9820f07be125c02982f3040a042c12f835883a702647d583de821f1cbc3fb409981320f7c1028575021e074c10780530216091c22c42839b5a36c41c88da883a715d4087809907ca083a04cc10f0ae215d412c83df05e60814085820f05060a7c04c80550cfe148410b90230b1e074a04cc10b00a6083c04c845885af1f7c4038813101a0c141ba40999e020264290821701b2201c4338812853f042c1ef820505e615d4029810f0506083c037829f1e12116214fc575021e1b9c107428387c6083a0e9c7df100e1c5c409410f8aea09641ef82f306ae0b5c1aa8fcf206e0efc176842d14be015420d819905ce074c2b3810f05061f8440a871710410a0e141818484bf109c14f42478132091c1e3425184a2097a1f1c167065e061403786e7063a3fec22c43df87be15d411d43dfa06e15d419ec0c1045a0cf41aa43bf80820d621ddcaef06c104361df83bb02190cf618f827306790c06237854705ea102a14fc0090b81006e00d830107260a7a180cc75073a38ea02ec05d060108be3fa822e86e315d411241fb83f636fc6e6837b1bad00761b8801c879b11f400e43c38bee0072156c2ad003905960b2801c862b0c5400e4347868e00721dec42900390ee6212801c85af0b5c00e42af855e00721cac7b300390b16162801c87131b0400e412d825a00721bec51d0039005600a801c805f00bc00e405b80b600720c3c18700390d9e39d801c8043008400e4207840e00721a6cf7100390cfe29a801c8677419c00e432fa0560072196ced900390c7e808801c86273dd400e42f99f06007217ac4f100390bce282801c85db123400e42bd89260072154c49100390a9e26c801c854313cc00e42598bbe0072112c5110039088e287801c8443142c00e42138a120072102c507003907ee0fd8dcb06fa36f20fdc383065e36ea0dbc1b71b960e3c6e741b787060e246ec41b58da6) (q (ReplayFast.packedGroup 6 0x51c0bf400580f203dc03580f900120aa47da8005179601240f7832b1f31001603c80f901ee362c2a1818d00d6027c05580570012034c5c08277010204242fa85f304ce033c79c81430d860d941b180fb09ca00141e281e7012a19e41f085650401003e0078d40803f003c6a0811500f207740128dcb070a00c403c826705020a2400f80451702009c014900d16c22b5c0f78bda803f0a04018827717b60134806801f029e12ec08381ef049a03c4079414f868e0d72012c0250449011606981091c3a198c70f4025822a003c6e5814f032e01e407c80f71a8205f46c5815504ce07b4012804504ee04220aac523057d053e004814f075e04540078dcb032a065c0cf82bf04ce06846b18d5502aa00b408441a1857e099c1608009075e01e41408e210342042413b81c9170a07ba084c0570012034c08441a1970200b45dd81ee833f002415480791a8203dc8498470832f003c08a814f1f6a35220cac07901f105566ab81c91aa9053e00482a9022a003c6e5805700f2034c0bf814f1a9238c47458141028e078c1338285198a38840138108829f0a84020812f07b1051e00482bd145504560078d4100f203dc07c800d0a7d003e215800f1b3904268218fb6801f002408a82bd001e07546bb81470211045600781d51aee049403c814e801f049403c800f170200a408a814fa01a055208ac009057a04268228d0a801f053c6eb81471b96342c00482bd00ae034c04085f51e1e0474004823f04ae094c6bb800f033e14bc2968e89075e399a081c275018103861c4800901ee020c10b8fbf0062040c07083b682073fbc156846c81c3002404182171f7e1a2c16082bf046e065a06fc0f5013e070429080a587ae238a01dc0f503e6002407b8059010612d401d8ef30802002407b808300b203d40f984b500763bc428c8ef3074e0d4c2a282c1006e164402c82c2807703d40fc80a5001203dc041854500a607dc1a9803b076e1a2c06f83750582066c14086de81bf060415586e3022a074202cc059014a03d202cc00901ee0484179820507560af41da80f5080605a406f81f7048e07e402c80e109810166084840f020616447ef826300b1038600480f7003a0eac31e408d81c221da02cc2ab03010026004805900d315d4090405980b20efc0624059851600260ca8121077e083c2118069145203bc0468f0100123cdc12c83bf041e3c1c298842300b201f41ac803f0342034420982d9026a0afc14141a1877e01641ac90d1034204d41138dac832b0efc1bc4181803a060471f82451c9906060ca82731c8505362d58f370d49046608d818102310486112812107620ed40a680ef1bc232ec6f98dc901a60da20a6c14d19ba37841e9801c829b04841d58dd48243028c0908463053d048615183248147028c0908069200e35cc2bb4121854a028c090829f067618a2090c08f01470844090855b036e07fc0518c99072232242ad81b7042a125c2308ca71e0e3e9c0a640a387320e6c73486991d1e16c40518e8c842b0cec1b741ff8242156c0db82110aa607fc1cc839b1cd23a3c7dd841c83ff156c0db85531932329c1c88c891f7605362d88ca4824308440908c99194205342a483cf038f00fc1aa414d824232640a68c9104ca0484650856f194632641208c3a829b0d7c04c81ff079d048610882151d1604841ad8cc8824308440e386991d1e3cec19d8f011c4218b4734802d1a9201fc0a68cc902ea0ffc0908631201a08fc78786ef1aed08566a482150476071c1c9862d1e760cec0a38bb71a3d09061ea801c84773524108835b048108561c9821105da0d5c12f421184760c84108821504863a2c1ce8ca084870e7c1c78c98842b08ec190821106d6327a108cf3b03ff0cec1aa406380c6120a072c0e506d105de23183e2819716bc0bb40998132032c02a41a78422298a04cc09905d5032e065801c81c3012c183803f0e06069a025c1ff06a60384455824900b208541858893061e21dc163804b00a60c7c0d38be3110a00bc256820a81c30d4c0ff804b114a134c10a830b11260c3c43b824301c22212124c35303fe0ad443242438b123b748328242842b0d4c0ff804b042a22ac1248aef034d092617a8206842b0d4c0ff90990daa1b1c84b804a83ff219c18382ef03fe1c0c467831f01a9084e15583e500f618620f6c2a1025d077e06983f5077507164f5836d144102b62cc82b50159065e10b8319032d070e0018ab517b505ce0f48edb042e0b2c0b941b3842e0c6410a82dd03da191412741ab8502084c15f41618b3231f20adc1b30001048e4a989e913c20ca41b0409197b6070a00ec01d02c202446f0401d849206ac0b081df003a278c50c8a092126258c1878123142a426436d8c210c42071406a412385520b4200ec1df049206ac00e82a902b60a6419684a2803b04440ef8aef02c227a450e859902462d041628021119227140b382a1003a0cc41de8d3482b706ac23a816104f6282c0ad82b084f704442c3907d07ba1b2c34282df0722394c7468fcb1a55077e1838703060e0acc12481df143109260b082a2835708940b0c1ab02c209243978a1c82c30924220816107ce06aa124c8670357096425182a7063e06ac01f8312835706ac4f28867143906ae0d58b3d114d06ae1598b3d061a0bc4464416194320c7c50e408984920a740d580511f0a) (ReplayFast.packedGroup 6 0x9f40d580ab003e032c08980d5011a087c1dd402d8012009c1da82bd00163cdc7ad81b91c0e0b9c1748058804f003400580f701f2315c04b81f714c6009a009c013001a002407b80f918ae12ac0fb8027947a3152009c0090106009c1108389044a008c00585750ae20b0401682fd0076004c128833504a60d1a016c2250aea0024011802d0d162602016c0230012381c345808b0585009e11280230016002415380b10aea079404584cc8047002c00482a9072a0c7c00e857504b2012c276847f0d16432c01180f50156009c0dc802d05320afc0178f37066a05c40c5402f82ba1afa016c02301ea002c00482a9072a009c18f82e90aea11fc34583b71f0a00a61bb8400804f008c004831f05520e542ba847f0d16096401784ad00a6034c01381f503e209a413c81fa804f0024154831f072a15d423f802f004e3cdc01481da804f0024154831f072a15d423f868b2196020c2b88259005e014c2098173095a40d2011c00905520c7c1ca857508fe1a2c865857104b203bc0fb8023042e03845a381db016d008e00482a9063e0e542ba847f03ee03bc34590cb0ae2002c0258259062206e406f85211e6e0a6447186bf1bfa2372006c009004600342ba8394801b008c006807901ee002c3be8005004e02fc2b7801d0aea0a8c1748038804f009c03c80f7001603e404b80d1063200f4011856f1db5009e03c80f7007a008c00580f9012e03441dc877d000a0034069837104ea01142b781f7026a009c14d81d91b5600b4114404580f203dc00580f9012e03441dc82be804700f4006807901f203dc04b800b00120114060822d04fe01bc51582af004603441dc819b1de6010c15c8294808b00f4006807901f203dc04b800b00120aa413a806302fe0344779804506320a5c16e84dc808b01e407b80f904ea018c00482a902fe3bcc000803d080e131a021c319047100f603c80f9001200f402182a904ea026a021c0f900120304116827f055e3fba01ec54b0ab201e407c80f7012e002c531820d0412069c036800d001200742ba82250752001401c8043004607e4080403980f209ac1e886f4801b01e407c80f7001600240068031055209d40a08039050a3fbc0bf8575069100e603c803781f200c413a8009055203dc04b800b012600dc0da856f02fd00de0058ce5028100c607c822500620c7c51584108063089407b80f9012e002c049806b001a050418c81450062069476d40298062400c2f74027800a00240698dbb07be370a012c2b3167a007e0ef801e802f0b5418c8eb2801700540058025040a048407c8017014e07b200bc00b004a081409080f701f2005c0be80bd00120aa42568167028604140f99008802f0df418d82bf00160094102812100120aa41be831b0b5603dc0558017026a113c55d80011b2e07242634025804e009401482bf052a04d40448c78805300941978027044a002409680d3010a03bc09a82bf011236b465f835d0aea38ec1b48e54804b0094013c009052207b486880850d3d009600480250262060c15f8027010a0642013c0f7049603e2012c0170b560afc000847b026a12542a784c6801700940048027025a0474213802f001607b412c82bb02760d742d580011b5234146d6859902220c12013c037004a002c01380f905fa07b4213825903ee0afc57f8028806f0274013c025048e009c014c00b03da08d4004812d0542059c1be834d05960b6c15f84c11dc6103c558402786260024017800b03da005c4b283b50542059c0e98003029900961898427001215c402c80b9017a100c20f400f8a860fb2002c005001e317a00fc1c51249003e0048085001e0d4c6e58389003e36746eb80251b5a0afc0f6804b004e0f0c6a081290296077c685825304ae35dc6ee85b30b7a00046ec8287076604646c58037037e2492013cdad1bae0e241448031031e00046c584430b6637741c1833521dd00960048085026a055c0a881ed1a16350435b831f1e55007e1a983f0801f001462f800f003e009c0128009057a0aa46d68d41057e049c1a680d510da21c42638476804b007c012802780120aa42d58001056a131a00fc00902420bcc1da8085001e0aa4097801f04b235046ce8dd903c20acc204401f8012048404282f3025e0ec41da800f057a0aa46e5801f004a35046de8dd900be149c29b83c9006a1aac09482e0804b00246d683b503ae37643448d7720060cd47a0401f84b20482007c01f1b5a002400f802505520484179803d001e009c1968134804f002415e80271d3200a2013c009057a0acc356402584321632007c01f000a00240078d77039e0ed41a2400f803e001400782c900120aa41da81cd00e2103487b80170a49007e00482a9000a003c6e5801f076a3ed40d58025004e09da012c009055206ac1da800f004a009e07c81ef1795009600482a903560ed47da8c6f00c20ebc6418c711aee0e5c07c80f7001a311401286311f6e3e841338c970ae60552012c52f0cb63c3c3008350803f00246e5801f1aee0af41548025024202141d8816501fe009c0a08267050a2a1402282c11b3a36f46c58dd9047e00e42058fb6808b0adc014c28d08a216546944027840a07b419f82be804b001462f401f80120aa4002800f035607dc07c8083046216d2007c00902d605a42018a46800b372c03c8115004a007c07c800f000a))) (q (q (ReplayFast.packedGroup 6 0x4415780c4802300040038011000607a41ac808f03123c04231813700de0b5418c801f0036036c62c8d871b2e072411740258002000c18c8fef004a137c039820307dd00967f78003063211247c0855307e5002e000800a804738c471a83d11c59007e1ac8003057e0b04099807709c5006e0018299216e04d2002c00100aa0014353401780020eac047401580020b32009c00102c5002e15f813501f9000e00180150006002c01980131e2e006c0058013002e007200dc8d514fa236200bc32915da1b7432a833711f9004e0058013082a19443078af30c9e1b4400b801d15da258200bc00b002602d420a401380261b5413881228027002c03d8003006600745768953129202841f480ec801b021c480400b8002000c00580130552003402a812502561cbc00082a101b9004e0008003002e000c15082070025006600082a7080a19b2009c00105de0c1c00783230c9e1b443028012802f0d8417b80171072044412a858702de01548688822802f0a841034013901a2bb400e400f800205e2006c00100160aa402a803f0e5e000440383091071002e00080030542023c085800b001a003c01f8359040a0614868817705aa0b2c15f81350032097430c400f800200340478013001e015404c83a1021e3cec646400f8002023c001801715ba0afc09a800f0035005e000808f00063c9400f8017026a0c047e0801a802f005c149401f857e0b0418d85e3002f16942b14013801a000c00990d10002023c15f813505c60564028839b18f1004e000808f018201541d0810f1926007480986e7193a0f5461c400d8002023c001800d0026015404c83a1021e414c64640138002000c006808f02720afc09a838b0035003e2b98fc103010036000808f007e0d64231807d21a204c415f8135003218647b186a90795002e000808f0422028c1ac81390719000e000800300160034066800104b200fc007858f14f60362007c00103320cc4340400b8002003400180cd003a0aa4047810d0b1e317c1e3807f0479000e000800f001a00fc23a80cd003a002c6668da70ae6004c6d0800306e602b41548054801f000400e8e05001a00fc066801319a60434154805500021dec702400d844a15d40068001044a09641c480cd003a381418884ed001e0bd418f81bd0026335c0bd8ccb1d3e072c32783370d7d004e00080b3015e0b5a007c00105f63812006c01d000203346ce8ccd00160f4c0718d9a8017367466683d51b45002600082130825001600082bf026a16ac0a0816100f602a2001c0d510e221941818a768003000400180091bb237b4002802f1b9d00160028003003d0026034800580060004011800d01ee317c6328c630efa00bc62e4003800200342b7801318c500062ad8001000a004c001400581f2040c0bf4003801e000400181fd0046002c00480d3010a009c07780bb004a005c0028cb30b3e35d40d181c3064e08340a08d8900ba34fa002c001005e001200bc009004e00941d88389010a000c05d80ef001e07f4011800b01a632dc2cf8d7d0346070c19380170282094c3674027801e0004002801d08aa37443438cd8804b00042ad800f000a03bc016802f1b86039465b40018046000408b81a88003008c7f7800f00060034004821709f20004012804107460e9c0a98c610062145c62a8c4b00863532012c0231fde000c10b84f900020674298800f001a002400f851718aa316c29383c90d56033c01b81751895007e00180231fde085c27c80010156002c00483ab0772007402584ed19ca04d40ae8494801f000c011800d0012034c6ce8c570106003c10e8fef075a353c6cc8da1003e085a007c00d18ae048408f800d18ae04842b88d9b0a6e003c69d805f1b3a002406980e71b45007e0778038801f00240068c57010a048458b8053001e0bcc102824703a5003e00580230282099c6cd800303fa00246cf800f1b2e0a141448d8502b601842a180470359003e0068c570242170c08f4003801e04842ba8009001e000c011800b01a6007c01283a7000a009c23880351b5634f402f80ea806b0024007801f004a0ec41d38005003a0f441fd4025801e034c0128027006a03bc6cc8da100730da46574025804a001201ac00f0012000c04181210046002c069802701de11c40fd80351fde3bcc1498259026900d6007802701de007c016802f87a20072016ccb31b9e03946dd4027803e009422a801c804b002400780030106008c1d58ef30801007e00780130046034c6d18ddb1bda007c6e18369196e03bc66c86870b5a37447f78d90803f00240078003002636cc1d8878a802715c4090400f801a002406980f701f2317c00f806f009e31740758c650ade040c031400380060964006812118d1000e00982250ae2000c00982bf004e03d404f80a50532003c7fa8520801f03d404f800b00460894012841b09ca099c007801f00021afc0b68575005a001432f81bb08860f54668402d804608747f784fb088e0fda013c00b00460a640018013004a106c27280ab0d7e0574025402591be240c48f886d05de10c200fc00b01ee0d3c07c400f801a0024027808301ee318401884ab00de312c62a8c5d088a003a009c0030046002c00482bd006a009435f40038532008c006805300160024069801308ea0af415f82c1004e0eac016800303ee07d40f880c701ea) (ReplayFast.packedGroup 4 0x4c00780048013004c00a800f00160024060822d004a3f6404840098026005401f80088027000400a800f00162f3c06480130a36006c0128019055607aa00dc001002613a200cc00100060c64777875b0ba63f942bd84ca802700045e780150016001c17a82a900322cfc7c280650052004a00ac0530035003e00380030542061c1b382f9002a003c000800301860c740b381e90036186417e802b14ae16445be401b8036000a00ac00302ce005400dc2bf01ae0b0200ac00303d2019c1b382a1082e061c18e81670ae219dc76d801502be004c102801b01d20b4c1348d9680370a8409a8b7b05fd005600382a902723f64009c0010016001c80280c0801715d400580130efa0e540034013800e002c1d683a50752000c1128573042e01d41368ef480170074005856f0025002e000800700160dc400a82a9000a00fc2b08559000635bc7a884df02361af4270820a80270d0422a813d19b1002e2ba856f000e0a8402d8003063a059c2b08559003a008c033800f00160b9475b4011853208ac155400b8582165400940078002001c047833d0002001c1128389011e000c2b9819303ba158c2a3854b031e002c150820706a9002e00080030366002a003c001011e001c008862d038e0de2008c001007e023c1aa80c4800f00041ac808f000e)) (q (ReplayFast.packedGroup 3 0x146a002c001001208940038395003a00140648017003204d46d68dab07a6333a002c00f000e00241ca800b000600142b38319004a3bbc3ad801102fe15547dc8026801f00040038009044a00fc01083950016000c5db843f000a0094014817e8013002c003801500260024154831f06fe052434d400980260054007800b0006002400d8025018205fc01f801f035e06c40118eef1ff23bb4013802988ba082a013c4e1059e0982011c01b0006007c0d780130016003c00a8025018200fc18c80090a4a3cac09f825b1569007e009800b001e005400d8025018200fc004823300060c647c0828f0a4a3cac7768e848037) (ReplayFast.packedGroup 2 0x183b90016001c00082c1057e000c18c8009044612bc002400b80020b0415f823300060c6425a84b71d6d0006005800700120004150805b001e0acc006400f856a002e0048db8800b09bc1a540018012086c0038009044a00fc1ca80050a4a3cac1a48001179e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25448 : (runProg 6 (evenMask 217) (s25448,get4 s25448 0) p25448).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h60 h63 h64 h76 h78 h80 h84 h86 h88 h103 h104 h118 h120 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u86 Z1095 86)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u117 := (R u120 (R u118 (R u86 Z2764 86) 118) 120)
  have u114 := (R u120 (R u118 (R u86 Z2773 86) 118) 120)
  have u126 := (R u120 (R u118 (R u86 Z2775 86) 118) 120)
  have u102 := (R u120 (R u118 (R u86 Z2776 86) 118) 120)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25448 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4794 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1155,Z5769,Z1155,Z1155⟩,⟨Z2083,(R Z6622 u104 104),Z2083,Z2083⟩,⟨Z3375,Z7495,Z3375,Z3375⟩⟩,⟨⟨Z164,Z5230,Z164,Z164⟩,⟨Z1392,(R Z6070 u104 104),Z1392,Z1392⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6839,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3707,(R Z7796 u64 64),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z440 65),(R Z5366 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1554 29),Z6270,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7188 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z4223 u103 103)⟩,⟨⟨(R Z771 u80 80),(R Z5608 u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1822,(R Z6458 u88 88),Z1822,Z1822⟩,⟨(R u113 Z2939 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4547 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4836 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1207,(R Z5841 u126 126),Z1207,Z1207⟩,⟨Z2159,Z6694,Z2159,Z2159⟩,⟨Z3465,(R (R Z7611 u64 64) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u14 Z262 14),(R Z5256 u126 126),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u12 Z1419 12),Z6118,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2302 45),(R Z6873 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3760⟩,⟨⟨(R Z510 u78 78),(R (R Z5392 u84 84) u103 103),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1628 u64 64),(R (R Z6316 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2519 113),(R Z7257 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R (R Z4284 u84 84) u103 103)⟩,⟨⟨(R u86 Z926 86),(R Z5645 u126 126),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1838,Z6498,Z1838,Z1838⟩,⟨(R u63 Z3018 63),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩,(R Z4596 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1317,Z5990,Z1317,Z1317⟩,⟨Z2189,Z6753,Z2189,Z2189⟩,⟨Z3561,Z7698,Z3561,Z3561⟩⟩,⟨⟨Z334,(R (R Z5283 u102 102) u126 126),Z334,Z334⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z6170,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2328 109),Z6990,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3866⟩,⟨⟨(R Z561 u76 76),Z5526,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6366,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2590 49),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z4426⟩,⟨⟨Z991,(R Z5681 u103 103),Z991,Z991⟩,⟨(R Z1870 u104 104),Z6544,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u60 Z3068 60),(R (R Z7447 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩,(R (R Z4643 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5195 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1357,(R Z6028 u64 64),Z1357,Z1357⟩,⟨Z2223,(R (R Z6786 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3641,(R Z7740 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z365,(R Z5335 u84 84),Z365,Z365⟩,⟨(R u93 Z1495 93),Z6218,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z7095 u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z4006⟩,⟨⟨(R u12 Z589 12),(R (R Z5557 u102 102) u126 126),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1770,(R Z6418 u104 104),Z1770,Z1770⟩,⟨(R u120 Z2660 120),Z7351,(R u120 Z2660 120),(R u120 Z2660 120)⟩,(R Z4507 u126 126)⟩,⟨⟨Z1007,(R (R Z5723 u102 102) u126 126),Z1007,Z1007⟩,⟨Z2001,Z6580,Z2001,Z2001⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4817 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1186,(R (R Z5789 u102 102) u103 103),Z1186,Z1186⟩,⟨(R u109 Z2116 109),Z6632,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3433,(R Z7509 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R Z189 u76 76),(R Z5238 u102 102),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1396,Z6086,Z1396,Z1396⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6847 u64 64),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3718,(R Z7805 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5373 u84 84) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1565 29),Z6288,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2482 u104 104),(R (R Z7193 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z4231⟩,⟨⟨Z776,Z5612,Z776,Z776⟩,⟨Z1826,(R Z6466 u88 88),Z1826,Z1826⟩,⟨(R u60 Z2959 60),(R (R Z7414 u16 16) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R Z4558 u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4841 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1226 u56 56),Z5960,(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2166,(R Z6706 u64 64),Z2166,Z2166⟩,⟨Z3491,(R Z7637 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z5261,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u12 Z1425 12),Z6128,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2314 109),(R (R Z6886 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3774⟩,⟨⟨(R u12 Z519 12),(R Z5403 u84 84),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6326 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R Z7269 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R (R Z4308 u84 84) u126 126)⟩,⟨⟨Z959,Z5658,Z959,Z959⟩,⟨Z1852,Z6512,Z1852,Z1852⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7434 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,(R (R Z4614 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4869 u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1330,(R Z6000 u104 104),Z1330,Z1330⟩,⟨Z2203,Z6758,Z2203,Z2203⟩,⟨Z3575,(R Z7705 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z5290 u103 103) u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6184,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2332 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3875⟩,⟨⟨(R u12 Z568 12),(R Z5533 u102 102),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1712,Z6386,Z1712,Z1712⟩,⟨(R u113 Z2604 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4447⟩,⟨⟨Z995,Z5693,Z995,Z995⟩,⟨Z1937,Z6556,Z1937,Z1937⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z7452 u16 16) u64 64) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩,(R Z4666 u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5200 u84 84) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1368,Z6038,Z1368,Z1368⟩,⟨Z2236,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2236,Z2236⟩,⟨Z3649,(R (R Z7747 u64 64) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z5343 u84 84) u102 102),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),(R (R Z7117 u64 64) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z4023⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5564 u103 103) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1799,Z6426,Z1799,Z1799⟩,⟨(R u63 Z2807 63),(R Z7387 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩,(R Z4518 u102 102)⟩,⟨⟨(R u93 (R u86 Z1070 86) 93),(R (R Z5730 u103 103) u126 126),(R u93 (R u86 Z1070 86) 93),(R u93 (R u86 Z1070 86) 93)⟩,⟨Z2034,Z6592,Z2034,Z2034⟩,⟨Z3333,(R (R Z7472 u16 16) u80 80),Z3333,Z3333⟩,(R Z4776 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4821,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1193,(R (R Z5805 u102 102) u126 126),Z1193,Z1193⟩,⟨Z2136,Z6648,Z2136,Z2136⟩,⟨Z3454,Z7529,Z3454,Z3454⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z5245 u126 126),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1409,Z6094,Z1409,Z1409⟩,⟨Z2273,(R Z6855 u64 64),Z2273,Z2273⟩,⟨Z3735,(R Z7822 u64 64),Z3735,Z3735⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z5377 u84 84),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z6298 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7198 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,(R Z4248 u126 126)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5620 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1830,(R Z6478 u88 88),Z1830,Z1830⟩,⟨(R (R (R Z2993 u114 114) u124 124) u126 126),(R (R Z7419 u16 16) u80 80),(R (R (R Z2993 u114 114) u124 124) u126 126),(R (R (R Z2993 u114 114) u124 124) u126 126)⟩,Z4567⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4847 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1278,(R (R Z5970 u16 16) u80 80),Z1278,Z1278⟩,⟨Z2178,(R Z6723 u104 104),Z2178,Z2178⟩,⟨Z3500,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z310,(R Z5269 u103 103),Z310,Z310⟩,⟨(R u60 Z1431 60),(R Z6138 u104 104),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2318 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3799⟩,⟨⟨Z551,(R Z5512 u102 102),Z551,Z551⟩,⟨(R Z1654 u88 88),(R (R Z6342 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2575,(R Z7282 u64 64),Z2575,Z2575⟩,Z4384⟩,⟨⟨Z980,Z5665,Z980,Z980⟩,⟨Z1859,Z6524,Z1859,Z1859⟩,⟨(R u60 Z3054 60),(R (R Z7438 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R Z4623 u103 103)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4877 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1346,Z6008,Z1346,Z1346⟩,⟨Z2211,Z6772,Z2211,Z2211⟩,⟨Z3615,(R Z7710 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R Z352 u103 103),(R Z5305 u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1487 93),Z6194,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7073 u16 16) u80 80),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3880⟩,⟨⟨(R u12 Z575 12),Z5537,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1736,(R Z6402 u88 88),Z1736,Z1736⟩,⟨(R u113 Z2614 113),Z7311,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4472⟩,⟨⟨Z999,(R Z5709 u103 103),Z999,Z999⟩,⟨Z1983,Z6564,Z1983,Z1983⟩,⟨(R (R (R Z3182 u54 54) u61 61) u64 64),(R (R Z7457 u16 16) u80 80),(R (R (R Z3182 u54 54) u61 61) u64 64),(R (R (R Z3182 u54 54) u61 61) u64 64)⟩,(R Z4686 u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5206 u84 84) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1382,Z6052,Z1382,Z1382⟩,⟨Z2240,(R (R Z6821 u88 88) u104 104),Z2240,Z2240⟩,⟨Z3675,(R Z7758 u64 64),Z3675,Z3675⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5350 u84 84) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1504 29),Z6244,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),Z7126,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z4190 u84 84)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5579 u126 126),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1813 u103 103),Z6438,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 (R u118 Z2868 118) 120),(R (R Z7400 u16 16) u80 80),(R u120 (R u118 Z2868 118) 120),(R u120 (R u118 Z2868 118) 120)⟩,(R Z4524 u103 103)⟩,⟨⟨(R u118 (R u86 Z1128 86) 118),Z5738,(R u118 (R u86 Z1128 86) 118),(R u118 (R u86 Z1128 86) 118)⟩,⟨Z2041,(R Z6602 u104 104),Z2041,Z2041⟩,⟨Z3341,(R (R Z7477 u16 16) u80 80),Z3341,Z3341⟩,(R Z4782 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4830 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1198 u88 88),(R (R Z5821 u103 103) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2152,Z6664,Z2152,Z2152⟩,⟨Z3460,(R (R Z7577 u64 64) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z227 65),(R Z5250 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1413,Z6106,Z1413,Z1413⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z6862 u64 64) u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3741⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5384 u84 84) u102 102),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1590 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R Z7203 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z4270 u84 84)⟩,⟨⟨Z883,(R Z5627 u103 103),Z883,Z883⟩,⟨Z1834,(R Z6488 u88 88),Z1834,Z1834⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩,(R Z4584 u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4852,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1292 93),Z5980,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,Z6741,Z2185,Z2185⟩,⟨Z3545,(R Z7689 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z328,(R Z5275 u126 126),Z328,Z328⟩,⟨(R (R Z1460 u76 76) u84 84),Z6156,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2323 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3858⟩,⟨⟨Z557,Z5521,Z557,Z557⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6350,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4402⟩,⟨⟨(R Z985 u84 84),(R (R Z5672 u102 102) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1866 u104 104),Z6536,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u60 Z3061 60),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4889,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1353,Z6020,Z1353,Z1353⟩,⟨Z2217,(R (R Z6782 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3632,(R Z7722 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z357,(R (R Z5331 u84 84) u102 102),Z357,Z357⟩,⟨(R u93 Z1491 93),(R Z6204 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3884⟩,⟨⟨(R u12 Z585 12),Z5545,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R (R Z1761 u102 102) u114 114),Z6410,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2626,Z7344,Z2626,Z2626⟩,Z4491⟩,⟨⟨Z1003,(R Z5715 u126 126),Z1003,Z1003⟩,⟨Z1994,(R Z6572 u104 104),Z1994,Z1994⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4703 u126 126)⟩⟩,⟨⟨⟨Z141,(R Z5226 u102 102),Z141,Z141⟩,⟨Z1388,Z6060,Z1388,Z1388⟩,⟨(R u12 Z2246 12),Z6832,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3688,Z7776,Z3688,Z3688⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5357 u84 84),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1527 93),Z6256,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u64 64),(R (R Z7173 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z4215⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5601,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1818,(R Z6446 u64 64),Z1818,Z1818⟩,⟨(R u49 Z2895 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4532⟩,⟨⟨(R u118 (R u86 Z1141 86) 118),(R Z5754 u102 102),(R u118 (R u86 Z1141 86) 118),(R u118 (R u86 Z1141 86) 118)⟩,⟨Z2052,(R Z6614 u104 104),Z2052,Z2052⟩,⟨Z3357,(R (R Z7486 u16 16) u80 80),Z3357,Z3357⟩,(R (R Z4790 u84 84) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1158,(R Z5772 u126 126),Z1158,Z1158⟩,⟨(R u45 Z2084 45),(R Z6624 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3385,(R Z7501 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z174,(R Z5233 u126 126),Z174,Z174⟩,⟨Z1393,Z6074,Z1393,Z1393⟩,⟨(R u60 Z2256 60),(R Z6840 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3708,(R Z7797 u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z441 65),(R Z5367 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1555 29),Z6278,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,(R Z4224 u103 103)⟩,⟨⟨(R Z772 u80 80),(R Z5609 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1823,(R Z6460 u88 88),Z1823,Z1823⟩,⟨Z2942,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2942,Z2942⟩,(R Z4548 u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4838,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1209,(R Z5855 u126 126),Z1209,Z1209⟩,⟨Z2160,Z6696,Z2160,Z2160⟩,⟨Z3467,(R Z7622 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R Z270 u22 22),Z5258,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u60 Z1420 60),Z6120,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),(R Z6880 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3762⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R (R Z5395 u84 84) u103 103) u126 126),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z6318 u16 16) u80 80) u104 104),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u117 117),Z7259,(R (R (R u113 Z2521 113) u114 114) u117 117),(R (R (R u113 Z2521 113) u114 114) u117 117)⟩,(R Z4288 u84 84)⟩,⟨⟨(R (R Z933 u84 84) u114 114),Z5653,(R (R Z933 u84 84) u114 114),(R (R Z933 u84 84) u114 114)⟩,⟨Z1846,Z6500,Z1846,Z1846⟩,⟨Z3041,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3041,Z3041⟩,(R Z4599 u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4863,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1321,Z5992,Z1321,Z1321⟩,⟨Z2197,Z6755,Z2197,Z2197⟩,⟨Z3566,Z7701,Z3566,Z3566⟩⟩,⟨⟨Z340,(R Z5285 u103 103),Z340,Z340⟩,⟨(R u29 Z1468 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R Z7009 u104 104),Z2329,Z2329⟩,Z3868⟩,⟨⟨(R Z562 u76 76),Z5527,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6368,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4442⟩,⟨⟨Z992,(R Z5682 u103 103),Z992,Z992⟩,⟨(R u45 Z1873 45),Z6546,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z3072 60),(R (R Z7449 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩,(R (R Z4644 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5196 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1358,Z6030,Z1358,Z1358⟩,⟨Z2224,(R (R Z6787 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3642,(R Z7741 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z366,(R (R Z5338 u84 84) u126 126),Z366,Z366⟩,⟨(R u93 Z1496 93),Z6220,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z7107 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z4008⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z5559 u103 103),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1788,(R Z6420 u104 104),Z1788,Z1788⟩,⟨(R (R (R Z2678 u84 84) u114 114) u124 124),(R Z7354 u104 104),(R (R (R Z2678 u84 84) u114 114) u124 124),(R (R (R Z2678 u84 84) u114 114) u124 124)⟩,(R Z4508 u126 126)⟩,⟨⟨Z1008,(R Z5725 u103 103),Z1008,Z1008⟩,⟨Z2003,Z6586,Z2003,Z2003⟩,⟨Z3319,(R (R Z7468 u16 16) u80 80),Z3319,Z3319⟩,Z4772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4818 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1187,(R (R (R Z5794 u102 102) u103 103) u126 126),Z1187,Z1187⟩,⟨(R u109 Z2121 109),Z6638,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3434,(R Z7510 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z190 u84 84),(R Z5239 u103 103),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1406,Z6088,Z1406,Z1406⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z6848 u104 104),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3719,(R (R Z7807 u64 64) u104 104),Z3719,Z3719⟩⟩,⟨⟨Z455,(R (R Z5374 u84 84) u103 103),Z455,Z455⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z6290 u64 64),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z4236⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5615 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1827,(R Z6468 u88 88),Z1827,Z1827⟩,⟨(R u60 Z2962 60),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R Z4560 u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4842,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1227 u22 22) u56 56),Z5962,(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨Z2175,(R Z6710 u64 64),Z2175,Z2175⟩,⟨Z3495,(R (R Z7642 u64 64) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z300,Z5262,Z300,Z300⟩,⟨(R u60 Z1426 60),Z6130,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2315 109),Z6890,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3793⟩,⟨⟨(R u12 Z522 12),(R (R Z5406 u84 84) u126 126),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1639,(R (R Z6328 u16 16) u80 80),Z1639,Z1639⟩,⟨(R u49 Z2530 49),(R (R Z7271 u64 64) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4372⟩,⟨⟨Z960,(R Z5661 u126 126),Z960,Z960⟩,⟨Z1853,Z6518,Z1853,Z1853⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7435 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩,(R (R Z4615 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4870 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1335,Z6002,Z1335,Z1335⟩,⟨Z2204,(R (R Z6764 u16 16) u80 80),Z2204,Z2204⟩,⟨Z3589,(R Z7706 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R Z349 u103 103),Z5293,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1484 93),(R Z6186 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7069 u16 16) u80 80),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3876⟩,⟨⟨(R u12 Z569 12),(R Z5534 u103 103),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1723,Z6390,Z1723,Z1723⟩,⟨(R u113 Z2605 113),Z7307,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4450⟩,⟨⟨Z996,(R Z5696 u126 126),Z996,Z996⟩,⟨Z1946,Z6558,Z1946,Z1946⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7453 u16 16) u80 80) u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩,(R Z4667 u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5201 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1369,(R (R Z6042 u16 16) u80 80),Z1369,Z1369⟩,⟨Z2237,(R Z6794 u88 88),Z2237,Z2237⟩,⟨Z3651,Z7748,Z3651,Z3651⟩⟩,⟨⟨(R Z375 u16 16),(R Z5345 u84 84),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1500,(R (R Z6236 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u63 (R u45 Z2396 45) 63),Z7119,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z4027⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5567,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1800,Z6428,Z1800,Z1800⟩,⟨(R u120 Z2820 120),(R Z7397 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z4519 u102 102)⟩,⟨⟨(R u93 (R u86 Z1076 86) 93),Z5732,(R u93 (R u86 Z1076 86) 93),(R u93 (R u86 Z1076 86) 93)⟩,⟨Z2035,Z6594,Z2035,Z2035⟩,⟨Z3335,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3335,Z3335⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4824 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1195 u88 88),(R (R Z5809 u102 102) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2144,(R Z6650 u64 64),Z2144,Z2144⟩,⟨Z3455,(R Z7567 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u1 Z195 1),Z5247,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1410,Z6096,Z1410,Z1410⟩,⟨Z2279,(R Z6856 u104 104),Z2279,Z2279⟩,⟨Z3737,(R Z7832 u64 64),Z3737,Z3737⟩⟩,⟨⟨(R u14 Z478 14),(R (R Z5380 u84 84) u126 126),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1580 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7199 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,(R Z4258 u84 84)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5623 u102 102) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1831,(R Z6480 u88 88),Z1831,Z1831⟩,⟨(R (R (R Z2994 u114 114) u124 124) u126 126),(R (R Z7421 u16 16) u80 80),(R (R (R Z2994 u114 114) u124 124) u126 126),(R (R (R Z2994 u114 114) u124 124) u126 126)⟩,Z4568⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4849,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1281 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2182,(R (R Z6733 u16 16) u80 80),Z2182,Z2182⟩,⟨Z3501,(R Z7670 u88 88),Z3501,Z3501⟩⟩,⟨⟨Z320,Z5270,Z320,Z320⟩,⟨(R u60 (R u12 Z1432 12) 60),Z6142,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2319 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3800⟩,⟨⟨Z554,Z5515,Z554,Z554⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6344 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R Z7291 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,(R Z4386 u102 102)⟩,⟨⟨Z981,Z5666,Z981,Z981⟩,⟨Z1860,Z6528,Z1860,Z1860⟩,⟨(R u60 Z3055 60),(R (R Z7440 u16 16) u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩,(R Z4624 u103 103)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4878 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1347,Z6014,Z1347,Z1347⟩,⟨Z2212,(R (R Z6779 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3618,(R (R Z7711 u64 64) u104 104),Z3618,Z3618⟩⟩,⟨⟨Z353,(R Z5328 u84 84),Z353,Z353⟩,⟨(R u93 Z1488 93),Z6198,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3881⟩,⟨⟨(R u12 Z579 12),(R Z5540 u126 126),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1753,(R Z6404 u88 88),Z1753,Z1753⟩,⟨(R u113 Z2615 113),Z7314,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4486⟩,⟨⟨Z1000,Z5710,Z1000,Z1000⟩,⟨Z1984,(R Z6566 u64 64),Z1984,Z1984⟩,⟨(R (R Z3183 u54 54) u61 61),(R (R Z7459 u16 16) u80 80),(R (R Z3183 u54 54) u61 61),(R (R Z3183 u54 54) u61 61)⟩,(R Z4687 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5222,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1383,(R Z6054 u88 88),Z1383,Z1383⟩,⟨Z2241,(R Z6823 u88 88),Z2241,Z2241⟩,⟨Z3680,(R Z7769 u104 104),Z3680,Z3680⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5352 u84 84),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6246 u88 88),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2412 109),Z7138,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z4210⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5587,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R Z1814 u103 103),Z6440,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2871 120),(R (R Z7401 u16 16) u80 80),(R u120 Z2871 120),(R u120 Z2871 120)⟩,Z4527⟩,⟨⟨(R u118 (R u86 Z1131 86) 118),(R Z5741 u126 126),(R u118 (R u86 Z1131 86) 118),(R u118 (R u86 Z1131 86) 118)⟩,⟨Z2043,(R Z6604 u104 104),Z2043,Z2043⟩,⟨Z3351,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3351,Z3351⟩,(R Z4785 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1199 u88 88),(R Z5823 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2156,Z6668,Z2156,Z2156⟩,⟨Z3462,Z7582,Z3462,Z3462⟩⟩,⟨⟨(R u65 Z232 65),Z5251,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1414,(R (R Z6110 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6863,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3756⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5385 u84 84) u102 102),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1591 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2513 113),Z7241,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z4278 u84 84) u102 102)⟩,⟨⟨(R Z904 u22 22),(R (R Z5630 u103 103) u126 126),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1835,(R (R Z6490 u64 64) u88 88),Z1835,Z1835⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩,(R (R Z4591 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4853,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1293 93),(R Z5984 u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2186,(R Z6747 u64 64),Z2186,Z2186⟩,⟨Z3546,Z7690,Z3546,Z3546⟩⟩,⟨⟨Z329,(R (R Z5277 u102 102) u103 103),Z329,Z329⟩,⟨(R (R Z1462 u76 76) u124 124),Z6158,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2324 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3859⟩,⟨⟨Z558,Z5522,Z558,Z558⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6354 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2587 49),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4404⟩,⟨⟨(R Z986 u84 84),(R Z5674 u102 102),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1867 u104 104),(R Z6538 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u60 Z3062 60),(R (R Z7444 u16 16) u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩,(R Z4631 u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4892 u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1354,Z6022,Z1354,Z1354⟩,⟨Z2219,(R (R Z6783 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3633,(R Z7731 u64 64),Z3633,Z3633⟩⟩,⟨⟨Z359,(R (R Z5332 u84 84) u103 103),Z359,Z359⟩,⟨(R u93 Z1492 93),Z6206,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,(R (R Z7080 u16 16) u80 80),Z2382,Z2382⟩,Z3885⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5551 u102 102) u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1762 u114 114),Z6412,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2628,(R Z7345 u104 104),Z2628,Z2628⟩,Z4492⟩,⟨⟨Z1004,(R (R Z5717 u102 102) u103 103),Z1004,Z1004⟩,⟨Z1996,Z6574,Z1996,Z1996⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7464 u16 16) u80 80) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5227 u103 103),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1389,Z6062,Z1389,Z1389⟩,⟨(R u60 Z2248 60),Z6833,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3689,Z7778,Z3689,Z3689⟩⟩,⟨⟨Z406,(R Z5358 u84 84),Z406,Z406⟩,⟨(R u93 (R u86 Z1528 86) 93),Z6258,(R u93 (R u86 Z1528 86) 93),(R u93 (R u86 Z1528 86) 93)⟩,⟨(R Z2457 u16 16),Z7177,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z4216⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5602,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1819,(R Z6452 u88 88),Z1819,Z1819⟩,⟨(R u113 Z2921 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4534⟩,⟨⟨(R (R u86 Z1142 86) u88 88),(R (R Z5759 u102 102) u126 126),(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,⟨(R Z2053 u56 56),(R Z6616 u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3359,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3359,Z3359⟩,(R (R Z4791 u84 84) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4814,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1164,(R Z5777 u126 126),Z1164,Z1164⟩,⟨(R u109 Z2110 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3393,(R Z7502 u88 88),Z3393,Z3393⟩⟩,⟨⟨Z180,Z5236,Z180,Z180⟩,⟨Z1394,Z6078,Z1394,Z1394⟩,⟨(R u12 Z2257 12),Z6841,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3710,(R Z7800 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z446 65),(R Z5368 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1556 29),Z6280,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2467,(R (R Z7191 u16 16) u80 80),Z2467,Z2467⟩,Z4226⟩,⟨⟨(R Z773 u80 80),Z5610,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1824,(R (R Z6462 u88 88) u104 104),Z1824,Z1824⟩,⟨Z2946,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2946,Z2946⟩,(R Z4555 u102 102)⟩⟩,⟨⟨⟨Z35,Z4839,Z35,Z35⟩,⟨Z1218,Z5954,Z1218,Z1218⟩,⟨Z2162,(R Z6700 u64 64),Z2162,Z2162⟩,⟨Z3488,(R Z7632 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u86 Z276 86),(R Z5259 u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u60 Z1422 60),(R Z6122 u88 88),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6882 u64 64),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3763⟩,⟨⟨Z512,(R Z5397 u84 84),Z512,Z512⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R Z7265 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R Z4296 u84 84)⟩,⟨⟨Z936,(R Z5655 u103 103),Z936,Z936⟩,⟨Z1847,(R Z6504 u104 104),Z1847,Z1847⟩,⟨Z3045,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3045,Z3045⟩,(R Z4600 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4866 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1323,Z5996,Z1323,Z1323⟩,⟨Z2198,(R Z6756 u104 104),Z2198,Z2198⟩,⟨Z3572,Z7703,Z3572,Z3572⟩⟩,⟨⟨Z343,(R Z5286 u103 103),Z343,Z343⟩,⟨(R u29 Z1469 29),Z6178,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),(R (R Z7015 u64 64) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3873⟩,⟨⟨(R Z563 u76 76),(R Z5530 u126 126),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6374,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2602 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4443⟩,⟨⟨Z993,(R (R Z5685 u103 103) u126 126),Z993,Z993⟩,⟨(R u45 Z1886 45),Z6548,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7450 u16 16) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,Z4651⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5197 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1359,Z6034,Z1359,Z1359⟩,⟨Z2225,(R (R Z6789 u16 16) u80 80),Z2225,Z2225⟩,⟨Z3644,(R Z7742 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z369,(R Z5341 u84 84),Z369,Z369⟩,⟨(R u93 Z1497 93),Z6224,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2393 45),(R Z7112 u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z4012⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5560 u103 103),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1789,Z6422,Z1789,Z1789⟩,⟨Z2787,(R Z7370 u104 104),Z2787,Z2787⟩,Z4515⟩,⟨⟨Z1009,(R Z5726 u103 103),Z1009,Z1009⟩,⟨Z2031,Z6588,Z2031,Z2031⟩,⟨Z3320,(R (R Z7470 u16 16) u80 80),Z3320,Z3320⟩,Z4773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4819,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1191,(R Z5796 u102 102),Z1191,Z1191⟩,⟨(R u109 Z2122 109),Z6640,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3451,Z7516,Z3451,Z3451⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z5240,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1407,Z6090,Z1407,Z1407⟩,⟨Z2269,Z6849,Z2269,Z2269⟩,⟨Z3722,(R (R Z7816 u64 64) u104 104),Z3722,Z3722⟩⟩,⟨⟨Z459,(R Z5375 u84 84),Z459,Z459⟩,⟨(R u29 Z1567 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2484 u80 80),(R (R Z7195 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R Z4246 u126 126)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5617 u102 102) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1828,(R Z6470 u88 88),Z1828,Z1828⟩,⟨Z2965,(R (R Z7416 u16 16) u80 80),Z2965,Z2965⟩,Z4563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4843,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1254,Z5964,Z1254,Z1254⟩,⟨Z2176,Z6714,Z2176,Z2176⟩,⟨Z3496,(R (R Z7659 u64 64) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z308,Z5263,Z308,Z308⟩,⟨(R u12 Z1427 12),Z6134,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2316 109),(R Z6909 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3794⟩,⟨⟨Z531,(R (R Z5410 u84 84) u126 126),Z531,Z531⟩,⟨Z1645,(R (R Z6334 u16 16) u80 80),Z1645,Z1645⟩,⟨(R u49 Z2531 49),Z7274,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4375⟩,⟨⟨Z962,(R Z5663 u102 102),Z962,Z962⟩,⟨Z1854,Z6520,Z1854,Z1854⟩,⟨(R Z3049 u124 124),(R (R (R Z7436 u16 16) u80 80) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R (R Z4616 u102 102) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4874 u102 102) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1344,Z6004,Z1344,Z1344⟩,⟨Z2209,Z6768,Z2209,Z2209⟩,⟨Z3613,(R Z7708 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z350 u103 103),(R Z5296 u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1485 93),(R Z6188 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3878⟩,⟨⟨(R u12 Z573 12),Z5535,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1734,Z6394,Z1734,Z1734⟩,⟨(R u113 Z2612 113),(R Z7308 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4452⟩,⟨⟨Z997,(R Z5700 u126 126),Z997,Z997⟩,⟨(R Z1948 u54 54),Z6560,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7454 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R Z4668 u126 126)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5202 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1370,Z6046,Z1370,Z1370⟩,⟨Z2238,(R Z6806 u88 88),Z2238,Z2238⟩,⟨Z3671,Z7750,Z3671,Z3671⟩⟩,⟨⟨(R Z379 u16 16),(R Z5346 u84 84),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u29 Z1501 29),Z6238,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2397 45),(R Z7120 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R Z4043 u126 126)⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5572,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1811,Z6434,Z1811,Z1811⟩,⟨(R (R (R Z2839 u103 103) u117 117) u127 127),(R (R Z7398 u16 16) u80 80),(R (R (R Z2839 u103 103) u117 117) u127 127),(R (R (R Z2839 u103 103) u117 117) u127 127)⟩,(R Z4520 u102 102)⟩,⟨⟨(R u93 Z1082 93),Z5733,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2037,Z6596,Z2037,Z2037⟩,⟨Z3337,(R (R Z7475 u16 16) u80 80),Z3337,Z3337⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4827,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1196 u88 88),(R Z5817 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2150,Z6658,Z2150,Z2150⟩,⟨Z3456,(R (R Z7570 u88 88) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R Z218 u13 13),Z5248,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1411,(R Z6100 u64 64),Z1411,Z1411⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6857 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3738,(R Z7851 u64 64),Z3738,Z3738⟩⟩,⟨⟨Z495,(R (R (R Z5382 u84 84) u102 102) u103 103),Z495,Z495⟩,⟨(R u93 Z1581 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z4260 u84 84)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5625 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1832,(R Z6484 u88 88),Z1832,Z1832⟩,⟨(R (R (R Z2998 u114 114) u124 124) u126 126),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R (R Z2998 u114 114) u124 124) u126 126),(R (R (R Z2998 u114 114) u124 124) u126 126)⟩,Z4572⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4850 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1286 93),Z5974,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2183,(R Z6736 u88 88),Z2183,Z2183⟩,⟨Z3505,(R (R Z7684 u64 64) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z323,Z5271,Z323,Z323⟩,⟨(R u60 (R u12 Z1433 12) 60),Z6146,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2320 109),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3830⟩,⟨⟨Z555,Z5516,Z555,Z555⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),(R Z7292 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4395⟩,⟨⟨(R Z983 u84 84),Z5667,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1864,(R Z6530 u64 64),Z1864,Z1864⟩,⟨(R u60 Z3056 60),(R (R Z7441 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩,(R Z4626 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4881 u103 103) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1348,Z6016,Z1348,Z1348⟩,⟨Z2214,(R (R Z6780 u16 16) u80 80),Z2214,Z2214⟩,⟨Z3619,Z7712,Z3619,Z3619⟩⟩,⟨⟨Z354,(R Z5329 u84 84),Z354,Z354⟩,⟨(R u93 Z1489 93),Z6200,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7075 u16 16) u80 80),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3882⟩,⟨⟨(R u12 Z580 12),(R Z5542 u102 102),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R (R Z1759 u102 102) u114 114),Z6406,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u113 Z2616 113),(R Z7324 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4487⟩,⟨⟨Z1001,Z5711,Z1001,Z1001⟩,⟨Z1987,(R Z6568 u64 64),Z1987,Z1987⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R Z4688 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5223,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1384,(R Z6056 u88 88),Z1384,Z1384⟩,⟨Z2242,Z6829,Z2242,Z2242⟩,⟨Z3682,(R Z7770 u104 104),Z3682,Z3682⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z5353 u84 84),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1507 29),Z6250,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),Z7154,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z4211⟩,⟨⟨Z724,Z5593,Z724,Z724⟩,⟨Z1815,Z6442,Z1815,Z1815⟩,⟨(R u120 (R u118 Z2877 118) 120),(R (R Z7402 u16 16) u80 80),(R u120 (R u118 Z2877 118) 120),(R u120 (R u118 Z2877 118) 120)⟩,Z4528⟩,⟨⟨(R u118 (R u86 Z1139 86) 118),(R Z5745 u126 126),(R u118 (R u86 Z1139 86) 118),(R u118 (R u86 Z1139 86) 118)⟩,⟨Z2045,(R Z6606 u104 104),Z2045,Z2045⟩,⟨Z3352,(R (R Z7484 u16 16) u80 80),Z3352,Z3352⟩,(R Z4787 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4832,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1200,(R (R Z5826 u103 103) u126 126),Z1200,Z1200⟩,⟨Z2157,Z6690,Z2157,Z2157⟩,⟨Z3463,(R Z7605 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u65 Z233 65),Z5252,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u12 Z1416 12),(R (R Z6112 u16 16) u80 80),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2298 45),Z6865,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3758⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R (R Z5388 u84 84) u102 102) u126 126),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1593 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2514 113),Z7245,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z4280 u84 84) u102 102)⟩,⟨⟨(R Z906 u22 22),Z5638,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1836,Z6494,Z1836,Z1836⟩,⟨(R u60 Z3009 60),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R (R Z4592 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1304,Z5986,Z1304,Z1304⟩,⟨Z2187,Z6748,Z2187,Z2187⟩,⟨Z3547,(R Z7696 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z331,(R Z5279 u102 102),Z331,Z331⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z6162,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2325 109),(R Z6984 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3860⟩,⟨⟨(R Z559 u76 76),(R Z5523 u102 102),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6358,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4414 u126 126)⟩,⟨⟨Z988,(R Z5675 u102 102),Z988,Z988⟩,⟨Z1868,(R Z6540 u104 104),Z1868,Z1868⟩,⟨(R u60 Z3066 60),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R Z4632 u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4896 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1355,Z6024,Z1355,Z1355⟩,⟨Z2220,(R (R Z6784 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3635,(R Z7733 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z360,(R Z5333 u84 84),Z360,Z360⟩,⟨(R u93 Z1493 93),Z6210,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3886⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z5552 u102 102),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6414,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u60 Z2648 60),Z7346,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z4496⟩,⟨⟨Z1005,(R Z5719 u102 102),Z1005,Z1005⟩,⟨Z1998,Z6576,Z1998,Z1998⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩,(R Z4768 u84 84)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z5228,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1390,Z6066,Z1390,Z1390⟩,⟨(R u12 Z2249 12),Z6837,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3690,(R Z7781 u64 64),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5364 u84 84) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 (R u86 Z1531 86) 93),Z6260,(R u93 (R u86 Z1531 86) 93),(R u93 (R u86 Z1531 86) 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7180 u104 104),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z4219 u102 102)⟩,⟨⟨Z767,Z5603,Z767,Z767⟩,⟨Z1820,(R Z6454 u88 88),Z1820,Z1820⟩,⟨(R u113 Z2933 113),(R (R Z7407 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4536⟩,⟨⟨Z1148,(R Z5762 u103 103),Z1148,Z1148⟩,⟨(R Z2055 u56 56),(R Z6618 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3370,(R Z7489 u88 88),Z3370,Z3370⟩,(R Z4792 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4815,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,(R Z5781 u126 126),Z1167,Z1167⟩,⟨(R u109 Z2115 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3395,(R Z7506 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z5237,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1395,Z6080,Z1395,Z1395⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6842,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3716,(R (R Z7802 u64 64) u104 104),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5371 u84 84) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6282,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2473,(R (R Z7192 u16 16) u80 80),Z2473,Z2473⟩,Z4227⟩,⟨⟨(R Z774 u80 80),Z5611,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1825,(R (R Z6464 u88 88) u104 104),Z1825,Z1825⟩,⟨(R u60 Z2958 60),(R (R Z7412 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4556 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4840 u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1224 u22 22) u56 56),Z5956,(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨Z2164,Z6704,Z2164,Z2164⟩,⟨Z3489,(R (R Z7635 u88 88) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u86 Z285 86),(R Z5260 u103 103),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z6126,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2313 109),(R Z6883 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3764⟩,⟨⟨(R u12 Z518 12),(R (R Z5401 u84 84) u126 126),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6322 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R Z7266 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R (R Z4306 u84 84) u126 126)⟩,⟨⟨Z941,Z5657,Z941,Z941⟩,⟨Z1848,Z6508,Z1848,Z1848⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩,(R Z4604 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4868 u102 102) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,(R Z5998 u104 104),Z1327,Z1327⟩,⟨Z2199,Z6757,Z2199,Z2199⟩,⟨Z3574,(R Z7704 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z347,(R Z5287 u103 103),Z347,Z347⟩,⟨(R u29 Z1473 29),Z6182,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2331 45),(R Z7056 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3874⟩,⟨⟨(R u12 Z567 12),Z5532,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6378,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4446⟩,⟨⟨Z994,Z5688,Z994,Z994⟩,⟨(R (R (R Z1920 u102 102) u103 103) u117 117),Z6554,(R (R (R Z1920 u102 102) u103 103) u117 117),(R (R (R Z1920 u102 102) u103 103) u117 117)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7451 u16 16) u80 80),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩,Z4656⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5198 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1360,Z6036,Z1360,Z1360⟩,⟨Z2235,(R (R Z6791 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3645,(R Z7745 u104 104),Z3645,Z3645⟩⟩,⟨⟨Z372,(R Z5342 u84 84),Z372,Z372⟩,⟨(R u93 Z1498 93),Z6228,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7116 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,(R Z4016 u102 102)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5561 u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1791,Z6424,Z1791,Z1791⟩,⟨(R u63 Z2801 63),(R (R Z7376 u64 64) u104 104),(R u63 Z2801 63),(R u63 Z2801 63)⟩,Z4516⟩,⟨⟨(R u29 Z1056 29),(R Z5727 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2032,Z6590,Z2032,Z2032⟩,⟨Z3328,(R (R Z7471 u16 16) u80 80),Z3328,Z3328⟩,(R Z4775 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1192,(R Z5797 u102 102),Z1192,Z1192⟩,⟨(R u109 Z2128 109),Z6644,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3452,Z7528,Z3452,Z3452⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z5242,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1408,Z6092,Z1408,Z1408⟩,⟨Z2270,Z6850,Z2270,Z2270⟩,⟨Z3733,(R (R Z7817 u64 64) u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z5376 u84 84),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z6296 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7196 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,(R Z4247 u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5619 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1829,(R Z6472 u88 88),Z1829,Z1829⟩,⟨Z2982,(R (R Z7417 u16 16) u80 80),Z2982,Z2982⟩,Z4564⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4844,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1255 29),Z5968,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2177,(R (R Z6716 u16 16) u80 80),Z2177,Z2177⟩,⟨Z3498,(R (R Z7661 u88 88) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z309,(R Z5266 u126 126),Z309,Z309⟩,⟨(R u60 (R u12 Z1429 12) 60),Z6136,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2317 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3795⟩,⟨⟨Z550,Z5511,Z550,Z550⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6336 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z7276,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4380⟩,⟨⟨Z979,(R Z5664 u103 103),Z979,Z979⟩,⟨Z1858,Z6522,Z1858,Z1858⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7437 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩,(R Z4622 u103 103)⟩⟩,⟨⟨⟨Z88,(R Z4876 u103 103),Z88,Z88⟩,⟨Z1345,Z6006,Z1345,Z1345⟩,⟨Z2210,(R Z6771 u104 104),Z2210,Z2210⟩,⟨Z3614,(R Z7709 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R Z351 u103 103),(R Z5301 u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1486 93),Z6190,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2335 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3879⟩,⟨⟨(R u12 Z574 12),Z5536,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1735,(R Z6398 u64 64),Z1735,Z1735⟩,⟨(R u113 Z2613 113),Z7310,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4462 u126 126)⟩,⟨⟨Z998,(R Z5708 u102 102),Z998,Z998⟩,⟨Z1982,Z6562,Z1982,Z1982⟩,⟨(R (R Z3181 u61 61) u64 64),(R (R Z7455 u16 16) u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩,Z4676⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5203 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1380,Z6050,Z1380,Z1380⟩,⟨Z2239,(R Z6810 u104 104),Z2239,Z2239⟩,⟨Z3672,Z7752,Z3672,Z3672⟩⟩,⟨⟨Z380,(R Z5347 u84 84),Z380,Z380⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6242,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z7124,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,(R Z4044 u126 126)⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5575 u126 126),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1812 u103 103),Z6436,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 (R u118 Z2867 118) 120),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u120 (R u118 Z2867 118) 120),(R u120 (R u118 Z2867 118) 120)⟩,(R Z4523 u103 103)⟩,⟨⟨(R u86 Z1127 86),(R Z5736 u126 126),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2039,(R Z6600 u64 64),Z2039,Z2039⟩,⟨Z3339,(R (R Z7476 u16 16) u80 80),Z3339,Z3339⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4829 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1197 u88 88),(R Z5818 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2151,Z6660,Z2151,Z2151⟩,⟨Z3458,(R Z7572 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z221 65),(R Z5249 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1412,Z6102,Z1412,Z1412⟩,⟨(R (R Z2292 u76 76) u124 124),(R Z6859 u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3739⟩,⟨⟨Z505,(R (R Z5383 u84 84) u102 102),Z505,Z505⟩,⟨(R u93 Z1582 93),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z4264 u84 84)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5626 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R Z6486 u88 88),Z1833,Z1833⟩,⟨Z2999,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2999,Z2999⟩,(R Z4583 u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4851 u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1287 93),Z5978,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2184,Z6737,Z2184,Z2184⟩,⟨Z3506,(R (R Z7687 u64 64) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z325,Z5272,Z325,Z325⟩,⟨Z1440,Z6154,Z1440,Z1440⟩,⟨(R u109 Z2321 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3854⟩,⟨⟨Z556,(R Z5519 u126 126),Z556,Z556⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2578 49),(R (R Z7293 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4399⟩,⟨⟨(R Z984 u84 84),(R Z5670 u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1865 u104 104),Z6534,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u60 Z3060 60),(R (R Z7442 u16 16) u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩,(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4887 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1349,Z6018,Z1349,Z1349⟩,⟨Z2215,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2215,Z2215⟩,⟨Z3620,Z7716,Z3620,Z3620⟩⟩,⟨⟨Z356,(R Z5330 u84 84),Z356,Z356⟩,⟨(R u93 Z1490 93),(R Z6202 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7076 u16 16) u80 80),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3883⟩,⟨⟨(R u12 Z581 12),(R Z5543 u103 103),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R Z1760 u102 102),Z6408,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z7335 u88 88) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4490⟩,⟨⟨Z1002,Z5712,Z1002,Z1002⟩,⟨Z1989,(R Z6570 u104 104),Z1989,Z1989⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4702 u126 126)⟩⟩,⟨⟨⟨Z139,Z5224,Z139,Z139⟩,⟨Z1385,Z6058,Z1385,Z1385⟩,⟨(R u60 Z2245 60),(R Z6831 u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3684,(R (R Z7775 u64 64) u104 104),Z3684,Z3684⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5354 u84 84) u102 102),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6254,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2435,(R Z7172 u64 64),Z2435,Z2435⟩,Z4212⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5598,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R Z1817 u103 103),Z6444,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩,Z4531⟩,⟨⟨(R u118 (R u86 Z1140 86) 118),(R (R Z5753 u102 102) u103 103),(R u118 (R u86 Z1140 86) 118),(R u118 (R u86 Z1140 86) 118)⟩,⟨Z2048,(R Z6608 u104 104),Z2048,Z2048⟩,⟨Z3353,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3353,Z3353⟩,(R Z4788 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1206,(R (R Z5830 u103 103) u126 126),Z1206,Z1206⟩,⟨Z2158,Z6692,Z2158,Z2158⟩,⟨Z3464,(R Z7610 u104 104),Z3464,Z3464⟩⟩,⟨⟨Z247,Z5253,Z247,Z247⟩,⟨Z1418,Z6114,Z1418,Z1418⟩,⟨(R u45 Z2299 45),(R Z6868 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3759⟩,⟨⟨(R Z509 u76 76),(R (R Z5391 u84 84) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1606,(R (R Z6314 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2518 113),(R Z7256 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R (R Z4282 u84 84) u103 103)⟩,⟨⟨Z907,(R Z5641 u126 126),Z907,Z907⟩,⟨Z1837,Z6496,Z1837,Z1837⟩,⟨(R u63 Z3011 63),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩,(R Z4595 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4857 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,Z5988,Z1307,Z1307⟩,⟨Z2188,(R (R Z6749 u16 16) u80 80),Z2188,Z2188⟩,⟨Z3550,(R Z7697 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z332,(R Z5280 u102 102),Z332,Z332⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z6164,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2326 109),Z6985,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3861⟩,⟨⟨(R Z560 u76 76),(R Z5524 u103 103),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6362,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z7298 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z4415 u126 126)⟩,⟨⟨Z990,(R (R Z5678 u102 102) u126 126),Z990,Z990⟩,⟨(R Z1869 u104 104),Z6542,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u60 Z3067 60),(R (R Z7446 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩,(R (R Z4642 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5194 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1356,(R Z6026 u64 64),Z1356,Z1356⟩,⟨Z2222,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2222,Z2222⟩,⟨Z3639,Z7739,Z3639,Z3639⟩⟩,⟨⟨Z363,(R Z5334 u84 84),Z363,Z363⟩,⟨(R u93 Z1494 93),Z6212,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2384 45),(R Z7083 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3984⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z5553 u102 102),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1765,Z6416,Z1765,Z1765⟩,⟨(R Z2651 u56 56),Z7347,(R Z2651 u56 56),(R Z2651 u56 56)⟩,(R Z4506 u126 126)⟩,⟨⟨Z1006,(R Z5720 u102 102),Z1006,Z1006⟩,⟨Z1999,Z6578,Z1999,Z1999⟩,⟨(R u120 Z3310 120),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u120 Z3310 120),(R u120 Z3310 120)⟩,Z4770⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5229,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1391,Z6068,Z1391,Z1391⟩,⟨(R u60 Z2250 60),(R Z6838 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3691,(R Z7786 u64 64),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5365 u84 84) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1553,(R Z6262 u104 104),Z1553,Z1553⟩,⟨(R (R Z2459 u16 16) u64 64),Z7181,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z4220 u102 102)⟩,⟨⟨Z768,(R Z5606 u126 126),Z768,Z768⟩,⟨Z1821,(R Z6456 u88 88),Z1821,Z1821⟩,⟨(R u113 Z2934 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4546 u126 126)⟩,⟨⟨Z1154,(R Z5763 u103 103),Z1154,Z1154⟩,⟨(R Z2056 u56 56),(R Z6620 u104 104),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3373,Z7490,Z3373,Z3373⟩,(R Z4793 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25448 ok25448)
