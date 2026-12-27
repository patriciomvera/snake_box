import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s35055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 1098992669428711462) (lf 57349)) (node (lf 319523) (lf 1015843) (lf 319523) (lf 319523)) (node (lf 17181450424) (lf 963865983540903982) (lf 17181450424) (lf 17181450424)) (node (lf 17248821471) (lf 1099005862830047336) (lf 17248821471) (lf 17248821471))) (node (node (lf 1122313) (lf 3309929) (lf 1071986467645800556) (lf 1122313)) (node (lf 3154468875) (lf 116557896908816) (lf 3154468875) (lf 3154468875)) (node (lf 114912455598217) (lf 1008911876090347584) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 9003083039456151584776) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365067) (lf 107212853329948) (lf 87420906365067) (lf 87420906365067)) (node (lf 106114751783057) (lf 774706002561171486) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912656949392) (lf 1071941932593037320) (lf 114912656949392) (lf 114912656949392)) (node (lf 8389566517) (lf 936831195797438484) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087049461892) (lf 13087703092) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135801968418967) (lf 6715425585324827770924) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159665344712) (lf 15973179502) (lf 123159665344712) (lf 123159665344712)) (node (lf 3293449) (lf 127555160834096) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3162439) (lf 1098992670099800112) (lf 1597579)) (node (lf 12148056197) (lf 7084261372214724771856) (lf 12148056197) (lf 12148056197)) (node (lf 97926681079912863791333380) (lf 819754096549871668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1152999579059339272) (lf 1925351) (lf 1925351))) (node (node (lf 80396297311661228071944203) (lf 3408249) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90673421238059478307651596) (lf 7527046286976412385308) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1053954476615417994) (lf 963880279742267464) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726059) (lf 135249326424076) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 878301993499017246) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308920467) (lf 7527082316872943042590) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 1098963530625744908) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13798700558169410289718) (lf 1062963871201722388) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 118208171532423) (lf 12885450816) (lf 118208171532423) (lf 118208171532423)) (node (lf 466997) (lf 105564659515436) (lf 466997) (lf 466997)) (node (lf 1810643) (lf 792724804284579878) (lf 1810643) (lf 1810643)) (node (lf 3408153) (lf 130855037943876) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 1044949475108126776) (lf 10000343173)) (node (lf 12282290311) (lf 6641611572038928285712) (lf 12282290311) (lf 12282290311)) (node (lf 1630279) (lf 116560312827956) (lf 1630279) (lf 1630279)) (node (lf 7315693637) (lf 135249057988616) (lf 7315693637) (lf 7315693637))) (node (node (lf 80999653353768227677749252) (lf 702640711203520528) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 34637770711055) (lf 7527091322972686172188) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886871693) (lf 117656066375758) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 1044949472155336716) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 936828446616682632) (lf 810742495423397932) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973740181) (lf 105563719991326) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832803989) (lf 698140415546802196) (lf 14832803989) (lf 14832803989)) (node (lf 1007723) (lf 936845489583030294) (lf 1007723) (lf 1007723))) (node (node (lf 153935386148872) (lf 963882483530252364) (lf 153935386148872) (lf 153935386148872)) (node (lf 417835) (lf 963864886579478572) (lf 417835) (lf 417835)) (node (lf 6241820701) (lf 140749300785200) (lf 6241820701) (lf 6241820701)) (node (lf 3178789) (lf 130857453863016) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617368583) (lf 3440987) (lf 140751448604740) (lf 2617368583)) (node (lf 15637815461) (lf 819734302253563920) (lf 15637815461) (lf 15637815461)) (node (lf 57729259987013) (lf 918834387863830582) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 8560117987306438590472) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835717) (lf 10939924496) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071953480082833550) (lf 112160655638556) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8707854109071898083468) (lf 13959913595) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 936839991487938574) (lf 7986913395) (lf 7986913395))) (node (node (lf 1946329093) (lf 900827139535339566) (lf 1946329093) (lf 1946329093)) (node (lf 65424767508519) (lf 954849990743326750) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248573974) (lf 891797948437413910) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3187075) (lf 129753378816036) (lf 3187075) (lf 3187075))) (node (node (lf 86321998758028) (lf 963886874261880899) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592311) (lf 8264961095818015064110) (lf 4362592311) (lf 4362592311)) (node (lf 6376054815) (lf 114362498113606) (lf 6376054815) (lf 6376054815)) (node (lf 3359023) (lf 9002902910864219226148) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 9003074048749571244070) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 5829873768000938803216) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 7896161322331974303790) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 1099008061853302892) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 4899086345) (lf 3244397) (lf 140753864622196) (lf 4899086345)) (node (lf 11745452171) (lf 9664692240) (lf 11745452171) (lf 11745452171)) (node (lf 15638077641) (lf 8265105220901695832128) (lf 15638077641) (lf 15638077641)) (node (lf 15503777959) (lf 936826797213990924) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938927759) (lf 963856087936163868) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953460881) (lf 94568603549726) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 698140415009931276) (lf 1728595) (lf 1728595)) (node (lf 134706483601589) (lf 127553281785876) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3691241495) (lf 954863182198366262) (lf 3691241495) (lf 3691241495)) (node (lf 1107986675685277846) (lf 7896017206044386557996) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15034122440) (lf 2097307) (lf 15034122440) (lf 15034122440)) (node (lf 3244301) (lf 17181311024) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3342663) (lf 9003074054247129382960) (lf 1089541)) (node (lf 8412526040113556504708) (lf 7822131135164449013776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840344261) (lf 7822320306140008218676) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 936830095480487944) (lf 1990891) (lf 1990891))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125925) (lf 6641611578635998052380) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710733) (lf 13690847308) (lf 59928551710733) (lf 59928551710733)) (node (lf 1071986469458493610) (lf 9002749775282748817420) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1225005488064806920) (lf 954849988058832926) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 64324987412517) (lf 98966650126366) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879364) (lf 698140415144149006) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577781943) (lf 9003074038853966594068) (lf 16577781943) (lf 16577781943))) (node (node (lf 963857191810515078) (lf 918844280247222339) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953526455) (lf 900814491796176940) (lf 12953526455) (lf 12953526455)) (node (lf 1826971) (lf 1044926383417786406) (lf 1826971) (lf 1826971)) (node (lf 3375389) (lf 127556637229126) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11074117765) (lf 3391829) (lf 1107999869891428408) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 7527055287578597376016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834057990151) (lf 123157382692916) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 8781388844198808289288) (lf 6778560549) (lf 6778560549))) (node (node (lf 112709673787531) (lf 774698305241579536) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 7527136358968959959068) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960662733) (lf 123159530176596) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307833036972) (lf 91268994875406) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 936845489248239752) (lf 918841537910636588) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 101716973625493) (lf 900806795214782494) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 828747553519894548) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020088513050138345532) (lf 936856484699471894) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 221195) (lf 13691543628) (lf 221195) (lf 221195)) (node (lf 1400987) (lf 6715425586424339398702) (lf 1400987) (lf 1400987)) (node (lf 15101305045) (lf 1062950677531951160) (lf 15101305045) (lf 15101305045)) (node (lf 3309861) (lf 134156257230956) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 1044949476047650886) (lf 4765048839)) (node (lf 12416589961) (lf 864770298527350800) (lf 12416589961) (lf 12416589961)) (node (lf 1477220814650114056) (lf 117659958689846) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7047274535) (lf 936857583271591944) (lf 7047274535) (lf 7047274535))) (node (node (lf 7527046280383705464964) (lf 107212048400400) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189365777) (lf 10469621788) (lf 26941189365777) (lf 26941189365777)) (node (lf 52232104501263) (lf 698134917183275016) (lf 52232104501263) (lf 52232104501263)) (node (lf 16443662515) (lf 936849887092736014) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 11678277678) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 123155906297886) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038151) (lf 11007123492) (lf 14967038151) (lf 14967038151)) (node (lf 3293443) (lf 96768163708966) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 116559172304980) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 8265006131814288850990) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 1098987171132375110) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 1153051257985663012) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 936849889374437424) (lf 1335429)) (node (lf 10773132750418740527108) (lf 702640711941718032) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1614019) (lf 963865986091106350) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1108016360619688046) (lf 876647) (lf 876647))) (node (node (lf 13490004103) (lf 3285391) (lf 1153052362329145452) (lf 13490004103)) (node (lf 59926403964965) (lf 7526983236581629083676) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 12885917760) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257865) (lf 936831195260567564) (lf 15638257865) (lf 15638257865))) (node (node (lf 711647915559436422) (lf 10469531676) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7717953587) (lf 783713201815928862) (lf 7717953587) (lf 7717953587)) (node (lf 5839151123) (lf 792718755963994124) (lf 5839151123) (lf 5839151123)) (node (lf 134706416484532) (lf 17181081620) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 30238650327059) (lf 13087719478) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 819749695416352812) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 882795697320525860) (lf 761883) (lf 761883)) (node (lf 3408145) (lf 129754720993336) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 936856486981173304) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 6715389541134645952528) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907571875973) (lf 918833285265195060) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990819) (lf 1153003977105915912) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 95667980976156) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12249124504285601153036) (lf 954875279510765644) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 59930564993069) (lf 936845488911941644) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 114908697059469) (lf 10940039198) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325255864357) (lf 7896026205547059920926) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262509764628) (lf 792718756098211854) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986913337) (lf 96767089967126) (lf 7986913337) (lf 7986913337))) (node (node (lf 7896026205551422750854) (lf 13422362659) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499763) (lf 963864884029276204) (lf 499763) (lf 499763)) (node (lf 999920077649821850) (lf 140748629696550) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3490077) (lf 17181491270) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221798021) (lf 3359063) (lf 1153056756886061112) (lf 13221798021)) (node (lf 12416589991) (lf 7084360451406527102992) (lf 12416589991) (lf 12416589991)) (node (lf 118210990497927) (lf 864791189248278582) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241445) (lf 8707610875103090622472) (lf 15638241445) (lf 15638241445))) (node (node (lf 86321394720901) (lf 900809545336029200) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403519221903) (lf 8265006121918684200988) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 14362312790) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076637231) (lf 108861181181966) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 10134659219) (lf 1008900885470511148) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 112160789856286) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1761367) (lf 1044920335634071572) (lf 1761367) (lf 1761367)) (node (lf 140753999085790) (lf 1098992668354969622) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 1269899) (lf 112163273277516) (lf 1269899) (lf 1269899)) (node (lf 4362575901) (lf 7896017207143898185774) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 891820488761327684) (lf 14832803997) (lf 14832803997)) (node (lf 3227943) (lf 17181818990) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3490145) (lf 1107999870830952518) (lf 13355786375)) (node (lf 828759099600830600) (lf 109960827043856) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 110514274869385) (lf 109964048269376) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 1044949471886901256) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171471) (lf 878296495806578716) (lf 1171471) (lf 1171471)) (node (lf 1369129474381430828) (lf 117658213859356) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12322920488879339945998) (lf 738675560167014408) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1108019665060905138) (lf 1153030365788028942) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 117110136283283) (lf 878301994975412276) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407757334) (lf 7379481350381815316524) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14430036119) (lf 12349038648) (lf 14430036119) (lf 14430036119)) (node (lf 3449251) (lf 127554489745446) (lf 3449251) (lf 3449251))) (node (node (lf 10551960982613777399830) (lf 14362632278) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806208975238779568176) (lf 7822320302841473335342) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 130855843618926) (lf 1843297) (lf 1843297)) (node (lf 3309875) (lf 1153022670817132582) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 936857585955946544) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 6346391609265000529936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 7527091336166825705524) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 936825697433911304) (lf 1925349) (lf 1925349))) (node (node (lf 13490069641) (lf 3277173) (lf 13490069641) (lf 13490069641)) (node (lf 59926672416781) (lf 86871887822876) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302214667) (lf 13422411848) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 108861046964236) (lf 7449976939) (lf 7449976939))) (node (node (lf 783713206178758790) (lf 774708756708950046) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12148170899) (lf 95668115193886) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 114359612309516) (lf 14295916691) (lf 14295916691)) (node (lf 7986896983) (lf 936856484565254164) (lf 7986896983) (lf 7986896983))) (node (node (lf 100615985488019) (lf 900827140743299136) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543159) (lf 7527136367765052981292) (lf 4362543159) (lf 4362543159)) (node (lf 778267) (lf 1071946881670430756) (lf 778267) (lf 778267)) (node (lf 3522833) (lf 108864805060676) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 936857586492817464) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 774698305979777040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7822338331541218279556) (lf 963869282075787316) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852597349) (lf 108860778528776) (lf 7852597349) (lf 7852597349))) (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189316623) (lf 810733700068573212) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323595) (lf 13691224140) (lf 130306155323595) (lf 130306155323595)) (node (lf 68726792233005) (lf 9002839847275296391180) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697043081) (lf 86869740642334) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593337380) (lf 7527136360068471586846) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 1044920335231418382) (lf 134704470319301) (lf 134704470319301)) (node (lf 206716105719864) (lf 129752439291926) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 3825377289) (lf 112163272900684) (lf 3825377289) (lf 3825377289)) (node (lf 516147) (lf 7896161321232462676012) (lf 516147) (lf 516147)) (node (lf 8389402717) (lf 1044931880975925296) (lf 8389402717) (lf 8389402717)) (node (lf 3440927) (lf 16376266868) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 1062963874422947908) (lf 1543577607)) (node (lf 15637880999) (lf 98965710602256) (lf 15637880999) (lf 15637880999)) (node (lf 1035937878814244998) (lf 109963377180726) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 1153018270757289992) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479126669) (lf 107212048023568) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403384938639) (lf 8265042150715703230492) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 90170356359204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943791) (lf 130851414065166) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 11543273516) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296204436) (lf 1008893184392675358) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12618104422856248672326) (lf 738675561106538518) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16510730462) (lf 107763145932836) (lf 16510730462) (lf 16510730462))) (node (node (lf 10478164980977407000588) (lf 639043) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107765) (lf 7527091332868290822190) (lf 8389107765) (lf 8389107765)) (node (lf 6510338135) (lf 1071964473856475204) (lf 6510338135) (lf 6510338135)) (node (lf 3375405) (lf 1153012775078117412) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 1153055658313941062) (lf 11208417415)) (node (lf 1044936280432230536) (lf 918813497142902800) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15638012103) (lf 112163071557696) (lf 15638012103) (lf 15638012103)) (node (lf 16577798375) (lf 1107999866670202888) (lf 16577798375) (lf 16577798375))) (node (node (lf 43433863553039) (lf 864776894858919964) (lf 43433863553039) (lf 43433863553039)) (node (lf 106114751783085) (lf 10469998620) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724066449) (lf 882790748243132424) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329415253) (lf 1153049057485979662) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 117110136283269) (lf 1008913530995081268) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 7895990184446622285868) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101255893) (lf 1704091) (lf 15101255893) (lf 15101255893)) (node (lf 3383707) (lf 17181229094) (lf 3383707) (lf 3383707))) (node (node (lf 122056462254230) (lf 117660831416406) (lf 122056462254230) (lf 122056462254230)) (node (lf 1441187618913452080) (lf 7822338317239982850094) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 193520556818524) (lf 17181573275) (lf 193520556818524) (lf 193520556818524)) (node (lf 3359031) (lf 9002902911963730853926) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 1107999868683468838) (lf 90117)) (node (lf 352291) (lf 1335420) (lf 352291) (lf 352291)) (node (lf 17181450416) (lf 1008901980485697582) (lf 17181450416) (lf 17181450416)) (node (lf 141302345490641) (lf 1108013062084804712) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1140924423) (lf 3342697) (lf 1099008065410072684) (lf 1140924423)) (node (lf 11745468587) (lf 954842294161932304) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 12885540928) (lf 15638012101) (lf 15638012101)) (node (lf 16040911015) (lf 1153052355618258952) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387275) (lf 954852741669879836) (lf 96216999387275) (lf 96216999387275)) (node (lf 12953460909) (lf 7822194193255813709854) (lf 12953460909) (lf 12953460909)) (node (lf 123159329734800) (lf 1098963530357309448) (lf 123159329734800) (lf 123159329734800)) (node (lf 7852433461) (lf 101165002326036) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087519248516) (lf 98966986260532) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135801968320663) (lf 7084360466799689891884) (lf 135801968320663) (lf 135801968320663)) (node (lf 15034138836) (lf 16509747227) (lf 15034138836) (lf 15034138836)) (node (lf 3326217) (lf 129754184122416) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3211591) (lf 1107999869354557488) (lf 1335443)) (node (lf 15369412773) (lf 7379409277394614468624) (lf 15369412773) (lf 15369412773)) (node (lf 97926681115941660810297348) (lf 7896071253637961613364) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 6051198663690790535176) (lf 1990887) (lf 1990887))) (node (node (lf 9597722763) (lf 3424633) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 7895981168451274506268) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 123158724870216) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 17181016076) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 918821190502998046) (lf 26939175837705) (lf 26939175837705)) (node (lf 8929043885775664726162) (lf 810734799580200990) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1107970729880502284) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 1107999867475509268) (lf 16577880279) (lf 16577880279))) (node (node (lf 118209782210711) (lf 13087801408) (lf 118209782210711) (lf 118209782210711)) (node (lf 532537) (lf 7896107278036934131756) (lf 532537) (lf 532537)) (node (lf 1810635) (lf 882796796832153638) (lf 1810635) (lf 1810635)) (node (lf 3424537) (lf 135253084520516) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3539279) (lf 1062963873617641528) (lf 11074084997)) (node (lf 15503646887) (lf 6715398548333900709904) (lf 15503646887) (lf 15503646887)) (node (lf 47834058006599) (lf 954862085371232308) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693605) (lf 17180983304) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 878287698908119056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 819740899323330588) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301381) (lf 15033172046) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307833233612) (lf 1062963870664851468) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 7674638247921714299016) (lf 864785690951942188) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 134702591025331) (lf 864777998195752990) (lf 134702591025331) (lf 134702591025331)) (node (lf 16443416773) (lf 10403086356) (lf 16443416773) (lf 16443416773)) (node (lf 14020088513050675347548) (lf 936849887629606934) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269787) (lf 1008918477656555596) (lf 1269787) (lf 1269787)) (node (lf 94905178124558540946620442) (lf 123156845821996) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 882806692436803640) (lf 8389369933) (lf 8389369933)) (node (lf 3195173) (lf 135255500439656) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764852231) (lf 3473755) (lf 1153051260133146692) (lf 4764852231)) (node (lf 12416491657) (lf 100065222246416) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 12214452278) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 1153022668803866632) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552966797) (lf 9664225296) (lf 112711552966797) (lf 112711552966797)) (node (lf 1071952929991475342) (lf 918820094212669468) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028197556295) (lf 129752774959212) (lf 61028197556295) (lf 61028197556295)) (node (lf 111830139851395719213236274) (lf 1153012773601722382) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3557007381) (lf 918841538044854318) (lf 3557007381) (lf 3557007381)) (node (lf 65424767508503) (lf 8265105202209998159902) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134471) (lf 114359612391446) (lf 14430134471) (lf 14430134471)) (node (lf 3195139) (lf 134151425392676) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 14228414548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 100067235512366) (lf 4362592303) (lf 4362592303)) (node (lf 6375989279) (lf 1044943975603830854) (lf 6375989279) (lf 6375989279)) (node (lf 3408175) (lf 1153030367264423972) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1153051258119880742) (lf 1106053)) (node (lf 1400995) (lf 6346382602065745772560) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 116559910174766) (lf 581699) (lf 581699)) (node (lf 17248821457) (lf 1108015261108060268) (lf 17248821457) (lf 17248821457))) (node (node (lf 9740205138888510980100) (lf 3309933) (lf 140753998839926) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 6346391615862070296604) (lf 15772016811) (lf 15772016811)) (node (lf 14027399305) (lf 117660629778496) (lf 14027399305) (lf 14027399305)) (node (lf 1908841) (lf 9002650696090946486284) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 963877533110681628) (lf 96217938911371) (lf 96217938911371)) (node (lf 864788446912544912) (lf 774706005648179230) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839167571) (lf 10403020812) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 129752305074196) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5838725143) (lf 963877534855512118) (lf 5838725143) (lf 5838725143)) (node (lf 1107986675685179542) (lf 98967589650476) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778333) (lf 747687708499165220) (lf 778333) (lf 778333)) (node (lf 3162383) (lf 108863999754296) (lf 3162383) (lf 3162383)))) (node (node (node (lf 872488965) (lf 3375433) (lf 1153051258790969392) (lf 872488965)) (node (lf 1368103) (lf 86871082516496) (lf 1368103) (lf 1368103)) (node (lf 112713432342661) (lf 7896107282434980642868) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 8707529810309797806088) (lf 1925315) (lf 1925315))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 6715398554930970476572) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 112158508171340) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1153011673955860492) (lf 1941613) (lf 1941613))) (node (node (lf 1225005488064790536) (lf 954870333990141982) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 64324987412501) (lf 810734802667208734) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544200348022960848916) (lf 10403037198) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577650871) (lf 1153051256911921172) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870386419851410) (lf 918844288233209928) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953526453) (lf 7822338316140471222316) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 1062940781927301158) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 129755660517446) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221601413) (lf 3424597) (lf 140751448506424) (lf 13221601413)) (node (lf 12416508069) (lf 783705505234534416) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 1008905280899776564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 9002749773083725561864) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293049483) (lf 878296495001272336) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524510351) (lf 864776895597117468) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510062301325) (lf 1008922873085821012) (lf 121510062301325) (lf 121510062301325)) (node (lf 1067481769849749676) (lf 96766553096206) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1204243) (lf 94568939372588) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 918821190637289502) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 882790749048438804) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001711) (lf 936857584211116054) (lf 17249001711) (lf 17249001711))) (node (node (lf 1286299) (lf 13690830915) (lf 1286299) (lf 1286299)) (node (lf 11946770586) (lf 7379508373079091216430) (lf 11946770586) (lf 11946770586)) (node (lf 15101305037) (lf 1071957876786708536) (lf 15101305037) (lf 15101305037)) (node (lf 3326245) (lf 135255768875116) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 1062963874557165638) (lf 9597689991)) (node (lf 15637881009) (lf 7822284257551779889168) (lf 15637881009) (lf 15637881009)) (node (lf 114912455614661) (lf 123157516910646) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986864231) (lf 8707754990291166740488) (lf 7986864231) (lf 7986864231))) (node (node (lf 7527046286980976582794) (lf 711654507528044572) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622097) (lf 85770229104668) (lf 35737416622097) (lf 35737416622097)) (node (lf 61028197523471) (lf 698136016694919176) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880275) (lf 1153022669206519822) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840616371454885892) (lf 11677491246) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93694038668630720082395158) (lf 10604216350) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16577716439) (lf 11141341222) (lf 16577716439) (lf 16577716439)) (node (lf 3326211) (lf 107763280150566) (lf 3326211) (lf 3326211))) (node (node (lf 1302559) (lf 116556554731587) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 105564793733166) (lf 4228243487) (lf 4228243487)) (node (lf 1827031) (lf 1107994370387132486) (lf 1827031) (lf 1827031)) (node (lf 3211569) (lf 936845490656772134) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1153022671488221232) (lf 1597573)) (node (lf 10773348927599370608674) (lf 7822122127965194256400) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630403) (lf 123156980039726) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 1108019659154571380) (lf 843843) (lf 843843))) (node (node (lf 9731907717) (lf 3342703) (lf 1153055660864077932) (lf 9731907717)) (node (lf 59926403964941) (lf 711654508266242076) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663051) (lf 112163608428616) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 90169349013516) (lf 15638241481) (lf 15638241481))) (node (node (lf 783705509597364358) (lf 13087506460) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3691405331) (lf 7822203200455068467230) (lf 3691405331) (lf 3691405331)) (node (lf 102158438002440724053245970) (lf 828747552983023628) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1103514964915290292) (lf 936839991890591764) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 47830836371475) (lf 100066497888310) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655861) (lf 7822239236948668891180) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 891802896575283236) (lf 778323) (lf 778323)) (node (lf 3440913) (lf 134152767569976) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1409392645) (lf 3539273) (lf 8560172056890246201400) (lf 1409392645)) (node (lf 10847144912193109418018) (lf 7084324422609508073488) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 125908377247941) (lf 7896125296833490157620) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 96766150443016) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957888523) (lf 3441021) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062944631225090188) (lf 783712105391308828) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 117661435084876) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 68726792429645) (lf 9002803818478277361676) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 97316511015049) (lf 10603749406) (lf 97316511015049) (lf 97316511015049)) (node (lf 64325255864341) (lf 8264961087021922041886) (lf 64325255864341) (lf 64325255864341)) (node (lf 14295916741) (lf 882790748645785614) (lf 14295916741) (lf 14295916741)) (node (lf 7986815033) (lf 101165136543766) (lf 7986815033) (lf 7986815033))) (node (node (lf 1543675913) (lf 13422362691) (lf 1543675913) (lf 1543675913)) (node (lf 499755) (lf 1008900880974069804) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 882802294390292528) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 15570960488) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 936857587298123844) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 7379508356586416799760) (lf 11879637129) (lf 11879637129)) (node (lf 127008023044231) (lf 7896071254737473241142) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443613413) (lf 9002758780282980319240) (lf 16443613413) (lf 16443613413))) (node (node (lf 95117487743109) (lf 900827137522073616) (lf 95117487743109) (lf 95117487743109)) (node (lf 96218744414351) (lf 105563585773596) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 15033401440) (lf 130305886822541) (lf 130305886822541)) (node (lf 61029808201775) (lf 13959806990) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 12013707411) (lf 1008913530458210348) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319140) (lf 918821193724297246) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 47834326425623) (lf 1062934734143586324) (lf 47834326425623) (lf 47834326425623)) (node (lf 17181884654) (lf 1107999867609726998) (lf 17181884654) (lf 17181884654))) (node (node (lf 1286173) (lf 116553870327875) (lf 1286173) (lf 1286173)) (node (lf 8389140541) (lf 98967723868206) (lf 8389140541) (lf 8389140541)) (node (lf 14832738461) (lf 114362363895876) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 135256305746036) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3514795) (lf 140751448621126) (lf 10134610055)) (node (lf 1044936280432230564) (lf 900799098633388048) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14027399367) (lf 918839882334961728) (lf 14027399367) (lf 14027399367)) (node (lf 7986798631) (lf 1062963870396416008) (lf 7986798631) (lf 7986798631))) (node (node (lf 25839664226315) (lf 878297595318222876) (lf 25839664226315) (lf 25839664226315)) (node (lf 1369121227842879504) (lf 963856090486456348) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 12322920488879339913230) (lf 747682759421771784) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 1062963870799069198) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 918841538447507508) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 7527055302971760164908) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577650839) (lf 13154607172) (lf 16577650839) (lf 16577650839)) (node (lf 3482023) (lf 129753513033766) (lf 3482023) (lf 3482023))) (node (node (lf 10551960982613777399822) (lf 14362001475) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 109962840309806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818524) (lf 134154378502260) (lf 193520556818524) (lf 193520556818524)) (node (lf 3375413) (lf 936856485773213734) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1153030368069730352) (lf 1597575)) (node (lf 12148121765) (lf 6420178585559972954128) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 819754093462863924) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 8707493781512778776584) (lf 1990885) (lf 1990885))) (node (node (lf 900799099506311300) (lf 3252619) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403915789) (lf 711654511353249820) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 116561655005256) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 13959790604) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 774706001822973982) (lf 1187857) (lf 1187857)) (node (lf 16308936883) (lf 783713204902936606) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 1044920335097200652) (lf 16309215443) (lf 16309215443)) (node (lf 7986896951) (lf 936857584076898324) (lf 7986896951) (lf 7986896951))) (node (node (lf 118208171532435) (lf 918839882200645667) (lf 118208171532435) (lf 118208171532435)) (node (lf 466999) (lf 864785691690139692) (lf 466999) (lf 466999)) (node (lf 680011) (lf 1098968479434702884) (lf 680011) (lf 680011)) (node (lf 3178773) (lf 13960249412) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 8560181064089500958776) (lf 4630683653)) (node (lf 12282355879) (lf 7822194185559232315408) (lf 12282355879) (lf 12282355879)) (node (lf 8412634141899923931268) (lf 12080234548) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258181) (lf 13959757832) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217707533) (lf 3383707) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060967) (lf 7896017197248293535772) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724082829) (lf 14227767374) (lf 114912724082829) (lf 114912724082829)) (node (lf 13429788191944845590572) (lf 936857583540027404) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 114910844559501) (lf 107212987924510) (lf 114910844559501) (lf 114910844559501)) (node (lf 93091568025198314593337364) (lf 864777995108745246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 1062934733740933134) (lf 117112149942421) (lf 117112149942421)) (node (lf 206715971502136) (lf 134150485868566) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 153933104447496) (lf 954875276826345539) (lf 153933104447496) (lf 153933104447496)) (node (lf 516139) (lf 116559775957036) (lf 516139) (lf 516139)) (node (lf 6510321693) (lf 1062946279485440048) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 16510484598) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 1071971073677705284) (lf 2617319431)) (node (lf 15637733513) (lf 810727106085814288) (lf 15637733513) (lf 15637733513)) (node (lf 8486466154191170060422) (lf 918834384776822838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 7231952413996934955016) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552868493) (lf 954842291477438480) (lf 112711552868493) (lf 112711552868493)) (node (lf 792729753094504590) (lf 109961632350236) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8707800064226900869260) (lf 91269867986982) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040911023) (lf 135249460641806) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 13087637548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 10603839518) (lf 1499191) (lf 1499191)) (node (lf 12617996332616565440534) (lf 747682760361295894) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17248821441) (lf 108862657576996) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478164998020038606868) (lf 1597518) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4094009373) (lf 819750794927980590) (lf 4094009373) (lf 4094009373)) (node (lf 6510338127) (lf 1098986071620747332) (lf 6510338127) (lf 6510338127)) (node (lf 3391789) (lf 1153018272636338212) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 1062977069367787624) (lf 13355901063)) (node (lf 1044936280432214152) (lf 954842291477528592) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13490512009) (lf 918839885421969472) (lf 13490512009) (lf 13490512009)) (node (lf 15638257863) (lf 140751448113160) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863667727) (lf 900805692213452828) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524526737) (lf 6641602572536254922782) (lf 97318524526737) (lf 97318524526737)) (node (lf 123709085556881) (lf 891797947497889800) (lf 123709085556881) (lf 123709085556881)) (node (lf 64329148440629) (lf 1153052356020912142) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 810733704834072708) (lf 12080021539) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669463) (lf 8264925065921484406828) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150857) (lf 1704059) (lf 14430150857) (lf 14430150857)) (node (lf 3178761) (lf 107763951239216) (lf 3178761) (lf 3178761))) (node (node (lf 122056462254222) (lf 15033720928) (lf 122056462254222) (lf 122056462254222)) (node (lf 141300197695665) (lf 7896125293534955274286) (lf 141300197695665) (lf 141300197695665)) (node (lf 23623114846) (lf 17181573243) (lf 23623114846) (lf 23623114846)) (node (lf 3424567) (lf 1153030367398641702) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 140751448358950) (lf 90119)) (node (lf 417827) (lf 1015875) (lf 417827) (lf 417827)) (node (lf 140750441873584) (lf 11677581358) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101305041) (lf 140753058881640) (lf 15101305041) (lf 15101305041))) (node (node (lf 4899020807) (lf 3178861) (lf 140753327751276) (lf 4899020807)) (node (lf 11611234443) (lf 117657408552976) (lf 11611234443) (lf 11611234443)) (node (lf 13490495625) (lf 116561118134336) (lf 13490495625) (lf 13490495625)) (node (lf 16577781959) (lf 1153055654153191432) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365063) (lf 954848888547205148) (lf 87420906365063) (lf 87420906365063)) (node (lf 11879686289) (lf 7895981169550786134046) (lf 11879686289) (lf 11879686289)) (node (lf 123159329702032) (lf 698136016963354636) (lf 123159329702032) (lf 123159329702032)) (node (lf 68727329169461) (lf 107762072190996) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 98964368547892) (lf 1237015) (lf 1237015)) (node (lf 828762948696850582) (lf 7527082324569524437036) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14363033800) (lf 16510050422) (lf 14363033800) (lf 14363033800)) (node (lf 3522827) (lf 130853695766576) (lf 3522827) (lf 3522827)))) (node (node (node (lf 1597587) (lf 3227975) (lf 140751448440880) (lf 1597587)) (node (lf 99517413499013) (lf 7526983229984559317008) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943859833552900) (lf 105565196386356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 6124985639985762959368) (lf 1892547) (lf 1892547))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 94568469331996) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710789) (lf 13422788680) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 7231862344203410636812) (lf 16040943787) (lf 16040943787))) (node (node (lf 1224988445433233416) (lf 86866653634590) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1482805) (lf 7822230222052832739358) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 140747891376140) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 140751448211476) (lf 16577880247) (lf 16577880247))) (node (node (lf 118209782145159) (lf 105561438314560) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 8265042159511796252716) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810587) (lf 891803996086911014) (lf 1810587) (lf 1810587)) (node (lf 3490073) (lf 17181474884) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 1071971072872398904) (lf 13221568645)) (node (lf 15503515783) (lf 7084333429808762830864) (lf 15503515783) (lf 15503515783)) (node (lf 56630151028807) (lf 8265105214304626065460) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852564549) (lf 6125057697579801018376) (lf 7852564549) (lf 7852564549))) (node (node (lf 86321394720907) (lf 711647910458277904) (lf 86321394720907) (lf 86321394720907)) (node (lf 91276186993368266130636814) (lf 7896026204447548293148) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323589) (lf 1015886) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307833233580) (lf 140751448145932) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936845489248256140) (lf 900827139401121836) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 99517816152213) (lf 8265042151815214858270) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295802005) (lf 738675560972320788) (lf 14295802005) (lf 14295802005)) (node (lf 14020088513050675347516) (lf 9002839852772854530070) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 237595) (lf 1008918479804039244) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 1008900882853265452) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 891813891691561016) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 17181769832) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617434119) (lf 3490139) (lf 1153052359644790852) (lf 2617434119)) (node (lf 15637880997) (lf 7379562399781945344016) (lf 15637880997) (lf 15637880997)) (node (lf 57729259986953) (lf 100063880265782) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 936856483759947784) (lf 7986815079) (lf 7986815079))) (node (node (lf 6346382602072256233604) (lf 13087408144) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 963856087936253980) (lf 1450033) (lf 1450033)) (node (lf 43435743043599) (lf 130852286586990) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 936845489046159374) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704491029) (lf 95668451000366) (lf 5704491029) (lf 5704491029)) (node (lf 30239992635415) (lf 117658348077086) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650899) (lf 1044920335768289302) (lf 16577650899) (lf 16577650899)) (node (lf 3219847) (lf 135250937036836) (lf 3219847) (lf 3219847))) (node (node (lf 120956816408724) (lf 14227767363) (lf 120956816408724) (lf 120956816408724)) (node (lf 4362592287) (lf 819750798014988334) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 1062958374113345606) (lf 15101321431) (lf 15101321431)) (node (lf 3457327) (lf 1153049058962374692) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1153052357631524902) (lf 1138821)) (node (lf 1466531) (lf 6420169578360718196752) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 954858786836348974) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 140753327317100) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 9731907719) (lf 3162479) (lf 1153055660595642472) (lf 9731907719)) (node (lf 8633859947400709554314) (lf 6641539521041959993372) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 963875881695756352) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274569) (lf 1152999579327774732) (lf 7047274569) (lf 7047274569))) (node (node (lf 96217938911367) (lf 10469269532) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 6641611579735509680158) (lf 1466419) (lf 1466419)) (node (lf 7718215763) (lf 738675560435449868) (lf 7718215763) (lf 7718215763)) (node (lf 134706416615636) (lf 134150351650836) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 5838659591) (lf 12215148598) (lf 5838659591) (lf 5838659591)) (node (lf 1107986125593821334) (lf 810742499248603180) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761939) (lf 792723704772952100) (lf 761939) (lf 761939)) (node (lf 3244303) (lf 13960151096) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3408201) (lf 1153052358302613552) (lf 1409359877)) (node (lf 30239724199943) (lf 711647914283483152) (lf 30239724199943) (lf 30239724199943)) (node (lf 125908377215173) (lf 109963242962996) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 8781316786604770230280) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 792728653582860428) (lf 7822203199355556839452) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12249052438445024641036) (lf 8265096220299510841420) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792478797) (lf 9002758782482003574796) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 79724190736521) (lf 963857187447791646) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538930286629) (lf 7527091324072197799966) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308438262509879316) (lf 738675560569667598) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1112522164304265398) (lf 1153055654958497812) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870385950048390) (lf 109956397858883) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532897460) (lf 112161729380396) (lf 105565532897460) (lf 105565532897460)) (node (lf 1728667) (lf 1071947981182058534) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 134153707094086) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074183301) (lf 3473749) (lf 1153051259327840312) (lf 11074183301)) (node (lf 11208532105) (lf 95667175669776) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821732469624815622) (lf 12080611380) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 1153011673687425032) (lf 16443580645) (lf 16443580645))) (node (node (lf 112710479093899) (lf 878297594512916496) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403519221931) (lf 7822284264148849655836) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306155323533) (lf 14228095060) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307430383788) (lf 101164599672846) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1543675923) (lf 107213927071788) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 7822338308443889827870) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 891797948303196180) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249001695) (lf 9002902903167637831702) (lf 17249001695) (lf 17249001695))) (node (node (lf 1302683) (lf 13691805772) (lf 1302683) (lf 1302683)) (node (lf 4362575925) (lf 7527082325669036064814) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 1107986673805738040) (lf 15101304989) (lf 15101304989)) (node (lf 3162407) (lf 17181802604) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 1071971073811923014) (lf 10134560903)) (node (lf 15637815433) (lf 105562780467216) (lf 15637815433) (lf 15637815433)) (node (lf 13490512069) (lf 1008906380411404342) (lf 13490512069) (lf 13490512069)) (node (lf 7449927751) (lf 9002902895471056437256) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980775231620) (lf 878288799225069596) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416605713) (lf 116558702215196) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322920488879339946054) (lf 698139315229851656) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880243) (lf 1153029266276384782) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626131) (lf 13087653934) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 6641611587432091074604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967038103) (lf 11812429872) (lf 14967038103) (lf 14967038103)) (node (lf 3350935) (lf 108862791794726) (lf 3350935) (lf 3350935))) (node (node (lf 10551816850382935736334) (lf 116561319788628) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 7527172397661583638574) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 127557308735592) (lf 14967038111) (lf 14967038111)) (node (lf 3244337) (lf 1153018272770555942) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 936856486444302384) (lf 1138823)) (node (lf 10773348923200854310916) (lf 85771570872336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 11677958190) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 140753864188020) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 3482023) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055082509) (lf 7895918118056491204636) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 954873077803106376) (lf 5302231115) (lf 5302231115)) (node (lf 128108541542600) (lf 96766418878476) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 783713206245908618) (lf 85770229014556) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 92487031301390908245950482) (lf 7895990176750040891422) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430150867) (lf 882790748511567884) (lf 14430150867) (lf 14430150867)) (node (lf 134705476960436) (lf 9002803822876323872788) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 47832446984211) (lf 100063880175670) (lf 47832446984211) (lf 47832446984211)) (node (lf 3825655861) (lf 100067101294636) (lf 3825655861) (lf 3825655861)) (node (lf 778315) (lf 1044925283906158628) (lf 778315) (lf 778315)) (node (lf 3457297) (lf 135252279214136) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 9002893914660080746552) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 7379472327789397770256) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111747289221) (lf 112162266251316) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 101164197019656) (lf 1876069) (lf 1876069))) (node (node (lf 42333143932939) (lf 3473789) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062946280693858444) (lf 7379508363183486566428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12249124504285601103884) (lf 963882478765523020) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 68726792429613) (lf 1153018271025725452) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 114908697059465) (lf 13087522846) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987297813) (lf 100066161770526) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443416787) (lf 891797947900542990) (lf 16443416787) (lf 16443416787)) (node (lf 7852597305) (lf 108861718052886) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825393685) (lf 13423370312) (lf 3825393685) (lf 3825393685)) (node (lf 499739) (lf 11543363628) (lf 499739) (lf 499739)) (node (lf 6510321749) (lf 891809493645049904) (lf 6510321749) (lf 6510321749)) (node (lf 3359007) (lf 15839395948) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3424599) (lf 1153030369411907652) (lf 1105927)) (node (lf 15637815463) (lf 810727102998806544) (lf 15637815463) (lf 15637815463)) (node (lf 1035945575462789314) (lf 8265006136212335362102) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 1153012773199069192) (lf 15906676933) (lf 15906676933))) (node (node (lf 112709673787525) (lf 918841536031588368) (lf 112709673787525) (lf 112709673787525)) (node (lf 131403384971431) (lf 864776898684125212) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306960629901) (lf 85221547401228) (lf 130306960629901) (lf 130306960629901)) (node (lf 1648378493627318318) (lf 127552879132686) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14161191059) (lf 11543085091) (lf 14161191059) (lf 14161191059)) (node (lf 1098979476296319124) (lf 954849988058923038) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232641372183) (lf 1071941933398343700) (lf 52232641372183) (lf 52232641372183)) (node (lf 17181884638) (lf 140751448227862) (lf 17181884638) (lf 17181884638))) (node (node (lf 51129237020685) (lf 117653516173379) (lf 51129237020685) (lf 51129237020685)) (node (lf 4094074925) (lf 810743598760230958) (lf 4094074925) (lf 4094074925)) (node (lf 1008927826794610844) (lf 1044942876092203076) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3309863) (lf 17181868148) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 1153049061244076102) (lf 11208351879)) (node (lf 1044931881714614408) (lf 918813494055895056) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107132035271) (lf 7822338327135587500096) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 1071971069651173384) (lf 6912794663) (lf 6912794663))) (node (node (lf 25840603766799) (lf 810737553593761820) (lf 25840603766799) (lf 25840603766799)) (node (lf 1369129474381414416) (lf 123155772080156) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 100949364644899552838074382) (lf 792718755695558664) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566579) (lf 1071971070053826574) (lf 8389566579) (lf 8389566579))) (node (node (lf 117108525670533) (lf 954862087988478004) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669491) (lf 783720898397323308) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 13288824902) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 130853024677926) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572064459407374) (lf 14362894422) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047702576) (lf 900815591307804718) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 193520556818524) (lf 135253890130038) (lf 193520556818524) (lf 193520556818524)) (node (lf 3391797) (lf 1153029267886997542) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1062963873080770608) (lf 1204363)) (node (lf 11611185285) (lf 6641539514444890226704) (lf 11611185285) (lf 11611185285)) (node (lf 42336097181701) (lf 7896026217641687826484) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876163) (lf 78074452492296) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3277175) (lf 1006739467) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 6641602571436743295004) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13758980235) (lf 954873080487510088) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 127552744914956) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 878296495940796446) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388627) (lf 6715425577628246376478) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1062934733606715404) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 1153030366190682132) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 954868679756505152) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543157) (lf 7896071249239915102252) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 1107975678689460260) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3277077) (lf 127556503011396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 9076689898154307928120) (lf 4630814725)) (node (lf 11745419399) (lf 94567664025616) (lf 11745419399) (lf 11745419399)) (node (lf 8412670170696942895236) (lf 98964368638004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258149) (lf 127552476479496) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932933) (lf 112163272884259) (lf 42333143932933) (lf 42333143932933)) (node (lf 61026184060943) (lf 98966515908636) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 1008923970718318670) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429720636300764741676) (lf 9002902897670079692812) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114910844559497) (lf 783720904101576748) (lf 114910844559497) (lf 114910844559497)) (node (lf 93091568007182266614972436) (lf 7896071241543333707806) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832804037) (lf 1071941932995690510) (lf 14832804037) (lf 14832804037)) (node (lf 1024123) (lf 135249997512726) (lf 1024123) (lf 1024123))) (node (node (lf 153935386165268) (lf 954875284275494988) (lf 153935386165268) (lf 153935386165268)) (node (lf 516123) (lf 954857687324721196) (lf 516123) (lf 516123)) (node (lf 6241820749) (lf 1071953478740197424) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 2097360) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 1098992671441977412) (lf 4764803079)) (node (lf 12416589989) (lf 7084369458605781860368) (lf 12416589989) (lf 12416589989)) (node (lf 1035945575395639430) (lf 7896125297933001785398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 7305739390291907379208) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 1008913528579162128) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071953480082866342) (lf 900805695703154716) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8707854109071898132620) (lf 96767426125872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 131407344877742) (lf 17181032462) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1220629) (lf 94566322036780) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 86869740732446) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104422856248672278) (lf 792718756635082774) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248813248) (lf 13959987236) (lf 17248813248) (lf 17248813248))) (node (node (lf 10478164998020038606860) (lf 8322138179) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389107757) (lf 7822239238048180518958) (lf 8389107757) (lf 8389107757)) (node (lf 6510338079) (lf 1107993270875504708) (lf 6510338079) (lf 6510338079)) (node (lf 3457325) (lf 1153022670682914852) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 1099005866386817128) (lf 13356032135)) (node (lf 1400875) (lf 9664315408) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 954868679756595264) (lf 14027399365) (lf 14027399365)) (node (lf 15638257831) (lf 8781713103371979554824) (lf 15638257831) (lf 15638257831))) (node (node (lf 81604190059559036492267526) (lf 918841536836894748) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953460911) (lf 6715389548831227346974) (lf 12953460911) (lf 12953460911)) (node (lf 123709085524113) (lf 114359612276744) (lf 123709085524113) (lf 123709085524113)) (node (lf 8389566565) (lf 1153055654555844622) (lf 8389566565) (lf 8389566565))) (node (node (lf 954848892909928580) (lf 12080930868) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 95669054717996) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101255881) (lf 15570526312) (lf 15101255881) (lf 15101255881)) (node (lf 3211529) (lf 108863462883376) (lf 3211529) (lf 3211529))) (node (node (lf 999886538786652302) (lf 15033172035) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953518256) (lf 112161863598126) (lf 12953518256) (lf 12953518256)) (node (lf 23623114844) (lf 1062977065811017832) (lf 23623114844) (lf 23623114844)) (node (lf 3522871) (lf 1062963872409681958) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548871) (lf 3350935) (lf 1153049059096592422) (lf 548871)) (node (lf 1351843) (lf 1597564) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 95665833754670) (lf 1597507) (lf 1597507)) (node (lf 17248821469) (lf 1071986464089030764) (lf 17248821469) (lf 17248821469))) (node (node (lf 1140924421) (lf 3195245) (lf 1108016364176457838) (lf 1140924421)) (node (lf 15772000427) (lf 123154966773776) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 954868682440998976) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 78074720927756) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387271) (lf 954870333855924252) (lf 96216999387271) (lf 96216999387271)) (node (lf 106114751766673) (lf 8264916051025648255006) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 698139315498287116) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 112434676543674628493180980) (lf 13959856148) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 2080563219) (lf 107214464319540) (lf 2080563219) (lf 2080563219)) (node (lf 1107986675685277862) (lf 7822230229749414133804) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15034138824) (lf 16509788278) (lf 15034138824) (lf 15034138824)) (node (lf 3195149) (lf 135251742343216) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 1153049059767681072) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 711647911196475408) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 900818886755680308) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 7305577260705321746440) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577771) (lf 774704906136551452) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 963882476215320652) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 936838891842076684) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225005488064806924) (lf 107212987547678) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 31339638579237) (lf 7896017198347805163550) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 698139315632504846) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 1153049057888632852) (lf 16577781975) (lf 16577781975))) (node (node (lf 819742003734659206) (lf 107215269625920) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416639157) (lf 109962706092076) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 114360350629926) (lf 1827019) (lf 1827019)) (node (lf 3522841) (lf 13960265798) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000375941) (lf 3375445) (lf 1098992670636671032) (lf 10000375941)) (node (lf 100617059360903) (lf 7379481334988652527632) (lf 100617059360903) (lf 100617059360903)) (node (lf 56630687948871) (lf 117659824472116) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564517) (lf 7305649318299359805448) (lf 7852564517) (lf 7852564517))) (node (node (lf 95117487743115) (lf 878288798419763216) (lf 95117487743115) (lf 95117487743115)) (node (lf 91277957943850287122169894) (lf 100066027552796) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724033677) (lf 117661971955796) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 936831195394785294) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 936845489248256136) (lf 918828892922937388) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 134702322573477) (lf 109961766567966) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443416725) (lf 747682760227078164) (lf 16443416725) (lf 16443416725)) (node (lf 14020088513050675216444) (lf 1153022669743390742) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 253979) (lf 13690830883) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 11543740460) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 114361558589496) (lf 8389369885) (lf 8389369885)) (node (lf 3260709) (lf 130857722298476) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 1153055658179723332) (lf 4764917767)) (node (lf 15637717129) (lf 7527136352371890192400) (lf 15637717129) (lf 15637717129)) (node (lf 57729259970569) (lf 116560447045686) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274567) (lf 1153029265873731592) (lf 7047274567) (lf 7047274567))) (node (node (lf 7526974222789667537028) (lf 79173159247888) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416622125) (lf 1008892084881047580) (lf 35737416622125) (lf 35737416622125)) (node (lf 61029271330887) (lf 135250333098102) (lf 61029271330887) (lf 61029271330887)) (node (lf 16443662547) (lf 1153018271159943182) (lf 16443662547) (lf 16443662547))) (node (node (lf 5704687637) (lf 107214061289518) (lf 5704687637) (lf 5704687637)) (node (lf 65424633258023) (lf 963857189998084126) (lf 65424633258023) (lf 65424633258023)) (node (lf 14430134423) (lf 1071941933532561430) (lf 14430134423) (lf 14430134423)) (node (lf 3260675) (lf 17181212708) (lf 3260675) (lf 3260675))) (node (node (lf 120956816408716) (lf 14228676692) (lf 120956816408716) (lf 120956816408716)) (node (lf 4228309039) (lf 864786791201767470) (lf 4228309039) (lf 4228309039)) (node (lf 1843423) (lf 1071965573368102982) (lf 1843423) (lf 1843423)) (node (lf 3506479) (lf 9003074047650059616292) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 7305739412282139934768) (lf 1204357)) (node (lf 1351717) (lf 6641530507245635469328) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 117659421818926) (lf 680003) (lf 680003)) (node (lf 843877) (lf 1099009161364930670) (lf 843877) (lf 843877))) (node (node (lf 110510650499207) (lf 3244399) (lf 9003083094431732973676) (lf 110510650499207)) (node (lf 1417261) (lf 7084261378811794538524) (lf 1417261) (lf 1417261)) (node (lf 15638012041) (lf 123158187999296) (lf 15638012041) (lf 15638012041)) (node (lf 1621353597059760200) (lf 81373255860236) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 6420178585566483398790) (lf 10940022812) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 7084333437505344225310) (lf 3691421747) (lf 3691421747)) (node (lf 7718232147) (lf 747682759690207244) (lf 7718232147) (lf 7718232147)) (node (lf 134706416615604) (lf 135249863294996) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5838921751) (lf 12214362166) (lf 5838921751) (lf 5838921751)) (node (lf 1515577) (lf 7527091331768779194412) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 828752501791981604) (lf 761931) (lf 761931)) (node (lf 3326223) (lf 127555697705016) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 7305793459875714990136) (lf 2483101701)) (node (lf 56628540203047) (lf 6420241635954756255760) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111478853765) (lf 900818889842688052) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 936831194992132104) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062946280693907620) (lf 7895990175650529263644) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124496039062568972) (lf 116561923440716) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 68726792478765) (lf 1153012773467504652) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 97316511015053) (lf 963877533244899358) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339638464533) (lf 819741998834958366) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308434414017740820) (lf 747682759824424974) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986913385) (lf 90170020102166) (lf 7986913385) (lf 7986913385))) (node (node (lf 963870386419851398) (lf 954873077803057219) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 516157) (lf 918828890305691692) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 1107976778201088038) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 135253218738246) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221666949) (lf 3539285) (lf 1153055657374416952) (lf 13221666949)) (node (lf 15637733541) (lf 783705508321542160) (lf 15637733541) (lf 15637733541)) (node (lf 98531217821735768159698950) (lf 7527136373262611120182) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 936839991085285384) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 864770297789153296) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221927) (lf 7896071240443822080028) (lf 131403519221927) (lf 131403519221927)) (node (lf 130306960629957) (lf 123159664394326) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 107761669537806) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 954870334929666092) (lf 3422724115) (lf 3422724115)) (node (lf 134702322458773) (lf 7896125284738862252062) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 114359612375060) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248936159) (lf 1062963871335940118) (lf 17248936159) (lf 17248936159))) (node (node (lf 1269907) (lf 112158508154947) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 7822230230848925761582) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 140749837656120) (lf 14832804045) (lf 14832804045)) (node (lf 3211559) (lf 135255903092846) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3473761) (lf 1098992671576195142) (lf 11208302727)) (node (lf 15637880969) (lf 900799095546380304) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147973) (lf 12214829110) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1153030365385375752) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980976582788) (lf 774704902311346204) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11215908654132681342992) (lf 954848891231698972) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12322848423038629232654) (lf 10402988040) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16309182643) (lf 936857583674245134) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108525670547) (lf 107214061666350) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104703966975552176150) (lf 6715398563727063498796) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16577650887) (lf 12349300792) (lf 16577650887) (lf 16577650887)) (node (lf 3416479) (lf 13960003622) (lf 3416479) (lf 3416479))) (node (node (lf 10551960965571011592206) (lf 14362001443) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806208975238779568176) (lf 900815588220796974) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1826975) (lf 129756331991148) (lf 1826975) (lf 1826975)) (node (lf 3277107) (lf 936849888703348774) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1153029268558086192) (lf 1204359)) (node (lf 10773348927598900822020) (lf 702640715028725776) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1728707) (lf 7084369478396991160372) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 76974940848136) (lf 1892581) (lf 1892581))) (node (node (lf 13490004101) (lf 3539315) (lf 13490004101) (lf 13490004101)) (node (lf 59926672416805) (lf 8264852999531353325596) (lf 59926672416805) (lf 59926672416805)) (node (lf 5167996939) (lf 963880277192065096) (lf 5167996939) (lf 5167996939)) (node (lf 1925227) (lf 107761535320076) (lf 1925227) (lf 1925227))) (node (node (lf 783713206245908614) (lf 107212853706780) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 12282405043) (lf 8264925058224903012382) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 891797947766325260) (lf 16309199059) (lf 16309199059)) (node (lf 2023543) (lf 1153018271562596372) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 107214598537270) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543159) (lf 819749698503360556) (lf 4362543159) (lf 4362543159)) (node (lf 1007711) (lf 1062939682415673380) (lf 1007711) (lf 1007711)) (node (lf 3490065) (lf 17181376568) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630618117) (lf 3440973) (lf 1153029269094957112) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 7527046280379342618640) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172896167502018) (lf 918833288352202804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315726437) (lf 107761266884616) (lf 7315726437) (lf 7315726437))) (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 7527082315773431414812) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 123158993305676) (lf 114912724082885) (lf 114912724082885)) (node (lf 59930162339885) (lf 936849886958518284) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 114910844559503) (lf 89620801880094) (lf 114910844559503) (lf 114910844559503)) (node (lf 93089501971846011145191444) (lf 819742001921966110) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916693) (lf 114359612325902) (lf 14295916693) (lf 14295916693)) (node (lf 206716105818168) (lf 13959872534) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 3825393673) (lf 109959484866627) (lf 3825393673) (lf 3825393673)) (node (lf 1007677) (lf 94566322126892) (lf 1007677) (lf 1007677)) (node (lf 6510321741) (lf 114361021718576) (lf 6510321741) (lf 6510321741)) (node (lf 3408159) (lf 15973613678) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006706695) (lf 3473751) (lf 1044949475913433156) (lf 1006706695)) (node (lf 12416508041) (lf 7822230214356251344912) (lf 12416508041) (lf 12416508041)) (node (lf 963880284776317062) (lf 105565330604086) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 936845488643506184) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293082253) (lf 79170072240144) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971407) (lf 7822320292945868685340) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 85221681618958) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13503516619794991923246) (lf 129751902421006) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013723795) (lf 11544059948) (lf 12013723795) (lf 12013723795)) (node (lf 1098977826827436180) (lf 963857187447881758) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426780905495) (lf 10403102742) (lf 65426780905495) (lf 65426780905495)) (node (lf 17181819102) (lf 96768029491236) (lf 17181819102) (lf 17181819102))) (node (node (lf 10478020865789331144716) (lf 1335374) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 7379517380278345973806) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 1062957274601717828) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 17181884534) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 1153051260267364422) (lf 13355835527)) (node (lf 1044936279761125512) (lf 112159850332176) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912455614601) (lf 7896125303430559924288) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 1098992667415445512) (lf 16040927463) (lf 16040927463))) (node (node (lf 43432789811215) (lf 878301993364799516) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702701) (lf 1008892086760243228) (lf 11879702701) (lf 11879702701)) (node (lf 123709085556937) (lf 828747552714588168) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679253) (lf 140751448162318) (lf 7852679253) (lf 7852679253))) (node (node (lf 117110136348821) (lf 954870335466537012) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 7822203208151649861676) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 1703963) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 135251071254566) (lf 3547567) (lf 3547567))) (node (node (lf 87421510402190) (lf 117656066375747) (lf 87421510402190) (lf 87421510402190)) (node (lf 1441187619047669808) (lf 918829986730311726) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 193520556818524) (lf 17181573147) (lf 193520556818524) (lf 193520556818524)) (node (lf 3424565) (lf 936857585284857894) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 1071971072335527984) (lf 1335435)) (node (lf 15369347237) (lf 6715326490739862650896) (lf 15369347237) (lf 15369347237)) (node (lf 97926090784102505085681668) (lf 100067638165556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876131) (lf 936826796945555464) (lf 1876131) (lf 1876131))) (node (node (lf 5033271307) (lf 3375481) (lf 5033271307) (lf 5033271307)) (node (lf 90673421238059478307651620) (lf 6715389547731715719196) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772246155) (lf 117661166649416) (lf 15772246155) (lf 15772246155)) (node (lf 15906726091) (lf 129751768203276) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 878300893987373086) (lf 26939175854093) (lf 26939175854093)) (node (lf 16308953267) (lf 7379508364282998194206) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 1071941932861472780) (lf 16309182611) (lf 16309182611)) (node (lf 7986667575) (lf 1044949472692207636) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488007) (lf 12886237248) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543157) (lf 8265006130714777223212) (lf 4362543157) (lf 4362543157)) (node (lf 1827037) (lf 140748495478820) (lf 1827037) (lf 1827037)) (node (lf 3375385) (lf 129755526299716) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9463472261) (lf 3408207) (lf 1153030368606601272) (lf 9463472261)) (node (lf 15503581351) (lf 774698309066784784) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 8265096207105371308084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852630117) (lf 129751499767816) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217805837) (lf 123158389325859) (lf 42334217805837) (lf 42334217805837)) (node (lf 25841409253391) (lf 810733703155580956) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 14362001486) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307900154029) (lf 1153030365653811212) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 792713258540826760) (lf 878297596391964716) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 101716973740197) (lf 8265006123018195828766) (lf 101716973740197) (lf 101716973740197)) (node (lf 16443482325) (lf 1107970730014720014) (lf 16443482325) (lf 16443482325)) (node (lf 1007731) (lf 17181098006) (lf 1007731) (lf 1007731))) (node (node (lf 153935386165256) (lf 963882476215304259) (lf 153935386165256) (lf 153935386165256)) (node (lf 1007679) (lf 117659287601196) (lf 1007679) (lf 1007679)) (node (lf 8389369941) (lf 140749299908635) (lf 8389369941) (lf 8389369941)) (node (lf 3522847) (lf 129757942218856) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543626759) (lf 3391835) (lf 1107999870696734788) (lf 1543626759)) (node (lf 11879620745) (lf 7527091316375616405520) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 112162400469046) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 936849886690082824) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479093893) (lf 9663963152) (lf 112710479093893) (lf 112710479093893)) (node (lf 1071953480082866318) (lf 7896125283639350624284) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8707854107422429315212) (lf 107762542403652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1990771) (lf 1153011674090078222) (lf 1990771) (lf 1990771))) (node (node (lf 1946329107) (lf 107213927448620) (lf 1946329107) (lf 1946329107)) (node (lf 31339772698647) (lf 116558836432926) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 882790749182656534) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162371) (lf 127554355527716) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663780156267462668) (lf 13087244366) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107741) (lf 7896026214343152943150) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 140750642962500) (lf 6376054863) (lf 6376054863)) (node (lf 3506477) (lf 1153029267752779812) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 140753059315816) (lf 7305658333200028598407)) (node (lf 3154485291) (lf 79173159338000) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035269) (lf 963875879145553984) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577847527) (lf 9003074032256896827400) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723237347941498886) (lf 85767142006812) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879702673) (lf 7084324430306089467934) (lf 11879702673) (lf 11879702673)) (node (lf 123159329734856) (lf 1062934733338279944) (lf 123159329734856) (lf 123159329734856)) (node (lf 8389566549) (lf 1153056754067488782) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087519248530) (lf 12080144436) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135801968418983) (lf 783720901484331052) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101239497) (lf 15838961772) (lf 15101239497) (lf 15101239497)) (node (lf 3227913) (lf 13960085552) (lf 3227913) (lf 3227913))) (node (node (lf 303139) (lf 15033983072) (lf 303139) (lf 303139)) (node (lf 140750441873584) (lf 918829989817319470) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101321425) (lf 1071984265065775208) (lf 15101321425) (lf 15101321425)) (node (lf 3359035) (lf 1071971071664439334) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p35055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47660e881cb01cd475e28b86f0a3ab028c08851d384160a1401351af80ba46ba8e8c361046d473e00c8632a39b19d422551cb8d061b72225c40b0895472620580690899471e02d80691cd922664488898a38b0c5c1e551c387920ab28e0c2090d0618ca8dfc1170ef546f613182aca37746ec52d86ff14ad46ee3808703150546e604587c38f8646de455877c8fdb226c3f651b58a6616c28d9c68f046a46c608b887c8fd322a43f451af8816112c0458821904222a43bd51ad802e007408851ab85060b6a8d1c52922ff22cc425c8a510951ba62088485008a10f229cc6330dd616c2153c6530d860a9c26986c50a72150c38a870d0c461ba417b86dc8edf120c34a46e9879243421a3c04f02f90a9e32986c30d8a427437986ab0e9e1d2c8bf9197068e0a9c87083cb0dd21c34387853f06860c5c46986330db61a04181875d0af215fc3b7903d87460e6c62b476f8ede2b1c5788adb15d2110c38f903ca33f0e6c7ca43478ca61b0c8bf91970e961b1484e86f30d560d1c1e2828305521b7431186810e1a1c3c2a383512346467a10cc1ff21f608628d4c3e307e1468e85091a2a34b21ac2fb51a3871e1d742bc857f074e1dbe8d1876f115e46946528cc519a231bc221871f1f5d46962e38742a347202c4508737234a1c7c62b91a317c5469e1f183f2a34b303c64591a387c646861e883f2a33f0e3c85083a70eba15e45638af1233e1c7c451c8b30e6e1dc63b888a2a33f2be4569919d87a61d128cdc5b90e8510862048420a33322a441051978b4a16bc26c4347a2fe194c3628347055946560ff8214868f194c1e586e9068e1c3a8c9c87f0d1d1d1639e8744a32301b404d518f84e609ec11e809aa31b06cc79e517f8e9e194c36184c109aa35e42d8917f0a6a1c328c5c2db0db91d0e39e8742a31308f436e51878e7a0f643a251858cee1a528c1cd4319de06cc6ab51818f121f12373d0c10db914e632984bd099e1d3c2d886e70a721c328bfc6e70b6145f6197863d0072085a8bdc2830152043a8bcc15102f945de24a85b7095903be2f7875681d703ac00680eea2eb17ac3958754a2e7071c1f4818903e145c60e383eb01f607ca8b7c3e3229945b61ee86b90e9145ae2fc83f522d321c44398810a2cf07340fc51638bce458a25ac28305f20b7a257c4af0b1e12d28b2c5b50be5458e3ad8756a2c317840e3818b03de060e2ae91010f7105fe0bf800f03051d9602784388ec700243b28762a2bf1a8c250515d814e12ec074445d80f611728adc2f907f91e8e45287a288bb104c2ba868508b945663278436a2af18f410a512b882644aa8aac56f08b5152629c85490b61454e18f83caa2a30c5c1c3514f809e06028a6c3d307e9452e00e81a8a2930a3c185514782a206b2898c413226145162399126a28710441038051004d450628a85b0a27f11bc896513d898a1402446c8a9111944ee69e85b0a27344d443f51378cba014421d481d90ce207289ac8ab0f8544ce372872ca26315c42398456a25f11d4896c67b224d44ae2b8847308b51f2e0a983ca869f01341a781808edb1db43e540af83a202ba894c41308ad449e2098458a24b1a2416e51218826448288cc21d004d1dde3df85f90eee21d23dad1190f69448e12486830d0e1d62890c68908b1447e1048248a23b055c0d3511b8b9a079a88cc8bb10d1445e0ba816f004d4456342911388261172888d1030bf143fe0e590fea21f08243448248a21b206c3c4c89b0f11442e65b875b18f144260e581e6907b22ec41e479d91221e72444c89b1111441e372870ca20b172c26c400791562062000c0070002190435e84211112226c40d485191762142420c7ab10d51dce3b988408fb722c43ed5103a15221aa42cc87310b144063b88854a1ff174c0f350fd85fa0ffa87dc81d10ce1f2284ec5d3213943e63fb88a50f5943de0e681d1022143d638083d90e8d43ce34e86c4a1e31fdc45288b2a1df0a0c16e50ed8cf21a52875c2830d82087c15750e98f6222da873c0b10d564372872d0a921af0f5c86b42e3871a0f1417150e381be079a870c20b21bf08341e550dd85060ac286dc7cd1152205a86cc49d0b6142d639e90b48ef31de43fc836ca1af1cf42e387010e8d42de1f090b6a1ab42ec1f950d390161eae45887aa8f2f42ec1f847758eea1e5a868c21b0559433e1e983cf175107ee08681faa19b05640fc47f591621fd2469c415082e16c2468c8d311a2009a865c50b0a594326285855ca18f038411282b2a18b0cfc86050c3862e430256ec3d307a22b72860c283079542fe0e285c703b542f639e839f0e020fc43a290bba152202a537c5090b61288e53780fb144542e63bc88510ab90f0616483c106d942de187836ca16b171c3a350b38cee42c63268694a15f196421e48778f82045e45487cc822b045400a811690271ddc40947618ec221dc30a47e5912a1f923f0c8bb0fc142b60a88026a15707340fd50a9916222ba853c809214b22ec3da47bd90e61ef2851c0b1056142861d583fca13f185443e88a910ed42760e580e303cd426e1f183d1038a0b9c1fa80b7102207743d8c7750f611e460e280b703ba049c3d588b10f210fe62ed85f883cb072c0f243f787f20ebc1fb5099838a16ec1e881da8bfb071c2ee83e503e117ee2fe858b0bf5425e1cb83e107ed425635483c90b61) (ReplayFast.packedGroup 6 0x448a44bc4112569225602b92949123016c91b487b8822486243cc06924b521ce205921490e301a4937486783fe455a431c73d22d9076e0e281da83db071c0f641f3838e07ca430c5d321c5084e0ff8212842307fc108421783fe085a0eec1c503b9077e0e281de83af07140eb41d9838a076220fc409083d1096204842490bf0e4485b41f5838e07d20f8c1c703e107be0e381ee8473080411c4231840208c2226c40b089908d6100823484670804119485d85ee43aa40ac73d21e91d1e39e8746889f102c22747498e7a1d22050c81501411ff640a87fc8f7f20543df47b3902a1eca3d3c8150f4d1e6640a8798907721cc438480790e620ea3d2c8730f491dae403876a8f1f201c3c74783900e1e0a3b4c8670ed1209e43388269073225441c4831912a20c23cac8950f2920be452882e8fef22943fb478591621e121e1c8b1078520d645888348fdf22ec3f747f991761fe2289c8910a251d9e4488766908b224444e478791561e1a3afc8a90ebd1b8e44b86e28c2b21ec30a480190f218522cec8610b391fc6431859c8fdf21742ce478590be1672289c8450a250f0e40083c2862b1fc418a47678fde0c52050c785014100263b380088ebf1d7c00447698ed200223b5c76b001148863299220a57318a436241e38396078a95bc68108a949ce0319272a47b01a491e52138826484a902c413240922be10388ae842b190c10a51cd80d247328afc41522bd45c62f191708ecb10443b2513180f644c28acc41122b144ae03d912aa237072c88d415b839e056a146c20b0519128620a84a083c3072c0f041e9839607a2114c207045110e62088438887f104421f445b8826116a191c20d0645148620b852083fb07340fe41f7839a07da85ac3df216910ee208843a886f104421b45758d0a15d2887c07d221d44de2089136a56b131c21d52b3878a0e1a22bc06d082611ec2b8845690cb040401348038b3a0f0c4018864a56301c4957c681224d4ab623d92ab882615bc90952578caa495a401c87310054aa619281808faf201c3eb52a7893a13728d9c201057646ca42ac59d10aa1572952c00d0225079e2e981e6a4071a1490152a390d6212645888488a97434c1f7453b8a9614ea950c201058608d2211c409084508de1008236a4d308043349268a53f18ec3475233840249cc1619232a53b0474045424980f208241c18248a537194c88352238402488a94cc5450b094a5e2ce885590aa229443052958cd248da949c07722254a4631d928f8cc61a3a927c6e50cb2493a946c69d0d8547c68f88782a5171f5c30a880710f5483603d920c8a6f14dc2d84575882601ec2ba845aa51319ec22cc41300e2116244dc6990dad221e45588868f1722a43c5488f9136223a943c2990c8212ac93252858f9a0bca941c01d02314a062a18584a473193c91c527f88be1a5293ec5e70c1948e62a29238a4f719f434a47ff91761ffc1e1476f8c9e1dba923c67b248d48de1009236a4f3038c0be52778dba18a439652758c964922939c66d09d6112a938c6290db949be1af923ca4db010404d526b8a8e162221ec41108791e3607f878d1049078e2e881e28fd3186436e47cd8fd21f32934c35f046d495e208804b24ad499e1a083caa3a308048e852658d321af2906c67b082611e490652638a3216c2930c6250c4e009a92fc2b7022549768a58110a4b7102c1b49215247a48969128826a4b3104c325804b08de495e269843aa4ab134425f85b0a48f193c92352538ae606b28aac4130cf211e48aa52518bd61d5a1bfc37f0795493e2a6834d0e254936051812f0225492e100805b23a319cc8e852498d3a1b1a923c46f0d29491620480310845490e34e86dca483488414190d10d9948e62089238a43f487c36151b78f561eda40cd1b7103148fe33d841308f2116291cc04f247148f61008675046d48ee2f78754a473120c21e5237857208d291ac2b7023148ce4139225046945e60239178a46321f4347522f8bde459a916c00b003619642a1843ca45715140be48838f06201c441868e854b0a941e55229800e208a913c72d0cfe458a912c8670fa915b62b685678ace16c2911c2bb04694886362921f8c521c3290ec6d90c65486e03e9120a4331b9432c86328dd319642a186e8a15f1044857521786d2481a753c02f00563a9a90ac6710aae11323c0c8670f01484e342807108b545f60ff917ca40f0804903521184020ae411a80fd241f1f443c6c89b0f1948362b8845aa417003c00581a6a413002c0d452078cd2019411b445588261152902c07708b1480e2b78454a40311fc3278694835f0f4c1e683cf171906ae0d78017035547fe7ea8f67066a3c4238ac3e50bba45aa388c15102f51b3638a861b0e21079e06681e68d931b3430c86c8a3fb13dc2e584e0a3f71cf42e180bb22da1ae415088b50fbb22543ee51f984fe0b22457c65d045114ee29d85b08fc70b2445788b10fc547de37286590e1d0dd61ba83caa3eb18c401351f382a206a28f8c807110508560ff8035053608520fcc1cd214207e48f7c151030147b60bb8354a3d7028c08751e9814603a2866c1cd219a16c28f3c16f23bd1a1e10482498d0e09228f2c113050a028c15951e3882217242e5843ea3c30c0c20148058786205440247fb914a1fea8efc5d103c9477615782b5050a039a8edc0a301cd)) (q (ReplayFast.packedGroup 6 0xc423386670d1e21fc00384230a4606e40be8d06927b073c0e8893f127a009aa16c2971a1950ae0e881cf228634543318209284e009c2098d1708c249cc126868f1a0a33a4440803100ba1e040459429823643daa13c043009a33a468381b90496344aa12c18b03dd508e05f81dca8431fec406541f8d4616c2a0ec5bb2745506e0cd81a1004d427e2bb85150b111c6e2db84b08def1c6c37b87368d6f1adc358909ea83317b40d191668e27188c30b8712a82f16ec83454158ee6215aa09c19f03ed50462ed940f8b7641a4a06c8410bf1502e07b81f30f6b1ed42fd54098bf6049ca03c79910e9501606f81e8a8071ddc0f9506987b602dc0ee50578a0a136a738d0571ce2118c834509fa13e1a3aa00c69f09414ffe04682ff028d4ff62b285b0a7f717ac3aa48638b6e444443153f984760e2a9fbc65104514fd606c81e8a7e71f8416253f18b7220529f7c27f05d222929eed3dd11654fb618083fca76705749d946eb82aa1bac29053eb8dda4d529f4c8a3216949f636791628fbf1d6c93e41df8fbe1ec40ef53e781b243fa9f2c5c310c54f8e1f883b9067512c624a84b0a7c3179430653df8bce1d629eec84b0a594f6e3b48800a7b322e49ca53d787520ff29eac4ff02914f4606993d0a7a7086c1a853d1818e009a9e7c77309e14f3632a843ca7971c7c42f47978f2e1d1a9e4c30f0e0a1fda9bdc5bf0e6e4dec3a353c7a1761d229e2c5ab09b94f0e18787f787b21fda9e0c7fb0f714efe3d9884e914f204c45353bda1521d1a9ddc5cd26dd07d62f180fb03e91fde19d87f711661d1a9dcc3df0b8e1aac3a453b784360d4a9dac2f908054ece3798354a763125427853af80ea009a9d6c61b26cd4eae0358118a75316fc40a53a78d0a11529d2c30726f94e8e0b181daa743192c361939f8c421a52878d0f106754e768548814a7370d5c9ccc3c5055d4e5e2df86ff0e8d4e5637f90b4a4e3458c2bc85e70eaa489c33f9270a72705dc0f253919816106c5f9538f8d722be29c6c3ab08014e2e4258528a7130c0420145358a6a16c29c3c4430ac14e162e681e4a707063c1b65381821247ea9bfc30926fb1d6c201537b8ee222ca9bcc60b0805201e40388b6a6ef22cc3b8873aa6eb0f6440a8163116e1ec40ed5373894216c29b8c8b5107212c29b7c0d722114db6156936b850e1b0a9b4c04f24214d9e31486c2a6cb0e941fe53638a8e1b329b0cb09017e2a629afc23b05b54d7603d9128a6b7192497d50ad80e642b29acc67504694d5e97d812323714d560a98322a6a701d48f9434f8a8e0d3a941c073250606c29a8c02f024646e499c534f8c7a1a3a9a6c5e70ea94d2e03b92aea5a3149c96847f1800e016c10080310c761d8c2118421093216f427887730fe14d2631e802f0cd2015c3be877b226a045c4338217112a48cc11b830f07aa0afc16087ff0fb20a829a3c62324e14d162448694a6870cbc10853298cba4ca29a0c7d508be1e0404544e18c92138299fc5ed21554cf60258438a677182c09f8502a67318f497d53378cba014421f5335814e457a999c66708ca00bc998c63d264d4cbe352828ca51f18f494751938c7a198c8c992faa53b00ac02b929ca65b05441a48180a65715c423690eaa653014421e53279106022a992c5690ac616c2991c46b112d4c8631d9318a63f15143b2531d8cba11f444b531b8c9e11fc44b454d809e153244bc04b112d4c6621184210b7a142c98bc4b110721fc2911c66f24454c563378890a6230cc4988512d80f644b2989c64908414c1633d9304a61319bc015811d26114c4632382168d53126c354530f862e0e22986c67b24094c2e3378234a6130b0c983c08b237e08d2982c47524094c0e09b811285470a8c1e5530180c221dc91b52ff80d604b4051925ea5fb01ac096809aa5f700d414a9194a5f300ec1978216a5ef01941af8236a5eb182c28252f3903e1db410b52f180d219d491152ef80860ad2976d19310cd061e0c3875ea5d718f48c9d13523254aa6251850089c300f421182170a464aa226dc4db0b461382969c11724be48f400e92d2a4bf19d4034811724be08d28f9c2d90d06447a432c15110ca47ca29bc5410a6d4ba62fb878510d51e360319273057a1e328a7c151229d4b9e18b835085170a2c31952e58c421b0a052c6a5014a0a32971c67724854436320809d006e0a64061910d08414b862e981e4a5bf17c42c152dd8f56426296dc06d23e50dce1b981aca4d3019493452d98d02444a96bc5ef21554b562e584d690f71a7443d52d386b606b20adc17102b54b463228422a59f063c22652cd8c7622aa965c0452593193c21d52c7862e0d4a8b6c2b922d948761af921ca58b0c640ad52c394aa0e7c53452c18ba607a295fd229089942be2f481fc8a9b153485752bd80e244a295dc49d015d4ad66c985b0a52b1da43ea526f90fe4a7a8d8d1b1253d496e94f863b007621fc0038422a483018494a52338cd208d2912c68108b548768e69219a44a48f290ac64b0d29455e03186750572455c8e652118caa10ea907c0c5004d47ee2f490aaa36717340f4516d81fe483c11a515790521f5c11a51238be2161a87ac35b035543ae344845aa1c7194c92050b78b7617da45dc67f243922c603092108f230f6c3c848ab8cd246ca454c66d246522961ee91fa854f1a74153489d8412) (q (ReplayFast.packedGroup 6 0x28da000c3c9065e0b7415b88d5005200044d58cff0c8646543e287ed05e60f24a1482de80030f2419782dd05be235415885af039e16940e881cd2286137c0008d1d82360442000c04d03a2073c8a182b7005207340008d1d1ab2365c14c82f30fd6221c9438d4b036606e46ddcd5f1b8636ae1bb920a9b2f34542318d969ab307440e7914301161dec3bf91990fda0bcc14c8d150c8250ac1278d1a9a3b347c6ec82990956088411d824b170a2e3c1ca8dca800307440e791431a3a016402e81d1039e450c0e68d59000206a40d38dab06ee35340dc8dc49b5701642b880018d3234246af8299095600026accd550372092c6e54d1d80ba117c6cb8d591a3a379a6cbc45f1a3a345a6acc29905e61fac44392871ba23476344920499ff26ac6868d9902460bcc3f58887250e36440278d450daf073c0e681b90366363c6ac8377034d0cbe36b832f1ad12dce2ee9402928306e40db8d451ab2013c9068d9108c6364a197c32f0dae36044d582150f8a1fb449e81d1039a04646954919928e04fa197c91907920ac446a86d71b0226ac2d285a90b5e16b484a80291a1a33a432191950f82045c1978d0f0cd7016c911432f8d3234343218029232a44d443f87c103fe004400983c716e6346c33e8259223e344c1978d15081219ac3b086df0c661934690835306622e2a335c66b0cda348c8aa8d16865f344c68681ff0022004c1e3804f0c9e341c1a88633065e1b7c4a087610cd61c946914b738cc61a3c23384651a2a345c027932b1a0e06cc68449199232342a4b1c1d1039a382248cc5a50b5e235402284df07920ac436b8d810d3226ac0e881cd1232190c10a87c511121fb494386bd1c1624f47048d32927b0af408f82f2923301140e881cd1b2212ac5b982bd0126043c696488b82be1da236bcd810b4a16bc0e881cf2286137c46a83c90562013402181d1039e450c01482210dae0a644458cf91a96048c48c8da3057619bc02d82f30f9a08d248cc1d1039e450c12581b91b85222e14c81cb095619049438b7315422e1444582bb103a108421281691a8e33b412784671aa11b5e34c804d008633a468386d7284e343a36bc1d1039a0aec337805b046a1f4444786d7023234142758d17036634648988d0891ab0f2415881cf03a2246449e8207041e450c46a80272862258c14c942f1a3e343c16e82bb12d9258e20985a50b5e137c1e481cb1a3a381c6eb8de519fe0b746d582bb12c602fc4794cff8cda00dc126824f19fe37f409184631a770174671c08b127f47c494f493d92320f2415881cf03a224fc67189ab127a0b741049234927b26ac0e781d1039a24f46dd8dc91c0e365c15d82bd006a36ac69d8209021e009c08d94329b9324f40e881cd0232073c0e8894b0412009c2088dee9b7724f40e881cd1a3e0af408c8d04935726aca168d1c99c724fc48c83c9056216bc0e785a503a2137c208802704120b744a3894b127a26ac6e48d1c93570a5414c8d969297252c15e82b91b59252e2d785a90b4a16b469782bb2275251e0e881cd023124fe48c83c9056216bc0e785a503a207346dd8d111b7a36344a3829b09be1044013820905ba368449e82c3023234c248cc3c9056216bc0e785a503a2073449f8dbb1a2223546c6829b128e137c20880270412189c48c8da119c608546da87c10cea01a408b8235056e04644a580fb1a61251e6c6829b039e07444a384ab1b6e36cc20880270412187c21d848108fe09d246acd111b760f2415885af039e072c2d281d1040e450c01384df1b66104c2558641006e36d44a488fd016e2354a1d89ab0842026440f8cf50f0650d2a1dc46108c636e41338cf49b93343c6828d0d05720a5c49e493f927e0f241588dc90b5e073c2d281d128620a5c14c8d0d040e450c01384df2876382c4e6543b8532104c68b81d1039e0a5c68691431a2a343ca1d80690cea354c674803108c650e2a1dc62b0c4a0f248c5543983a2073408c90f7056e046c9835437a37e022aa18c3c90562073c0e88957246b256c0134e0d87ca0fca4a3c1cf03a2251c4a480269c1734642558dd29bdf07344a68949123a03ec69984ab1a09354e09a90f6927f073c0e88d1d127e009c1038d97052a0f24158895699c7449c238846f04e924fe1e482b11b9236ac68e86cf03a2073420884131bae379401b867500d224fc6cb82950c92465467187c0927f36ac2098de500d219d42088dd7006e18740e881cd045224fc6fe826719fe048c231808b0ef6338e08b9237046a48d469d493f9b56104c6f280690cea10446eb803719c60f240e181cb08c218ec6a98def103a209c2118421089611342de84a70a16177c3c2883f09e203c415c82db11e602fc49f4def80d219d40e881cd0faa490411a8d3b056e37bc704c135021d354e2088dd708263794230868b1b5601a401b8cff04f2048c1a4834b0116354c704877d000e4b426e4c5af039e16940e88209004e104426f94311a3a50dc6cb824b049e37246fe87331c1a1d2c70554378822375c01b81cb052a252447880b9286750dc6fe84111bae192401b84131bca096c67f8463286550de46584131bca10446eb846110ce25143e480990f0233fca1ac05d011550c6a18942ea86701749ab5431852e256aa17c413082250bc14c895aa85f073c0e58d151a2e3434320824b049a093c6898ce91a36) (ReplayFast.packedGroup 6 0x336e6778d6d1a7634fc091802b03a2073c8a1866700ba022c3bd91991bfa154466d81cf039a377c3a58ddd10e606a46af4cdb99de35b43328d3b1a7e048c0158667235e0174045877b233237f42ef877d000e18ec21184210b7a142c25184a719b64cec6c44cdb8d9e070c0e881cd01e20464a1c84f105b220fc66d87849a7f35b469f91c09b3719547034d3b8cca35b4677868b000234ec01581231b36464c239910da24209d26cdc66700ba2994045878111021a3c94f86350c7236446cd8e1588fa1314704c543086d34ee6b68d0d0c7a00bc69d8e151a7f046c87b8e109a771e1c68f8a350cc6046c34791f1228919966b68cef216634ec88691c11a1a18f401791450f02220434786610cca382469f4d3b9ada33bc8f98d3b19de48d48f951f59a9606cc6e18d5ea3e735b467790b323e6464c8fa8d68a3e701749a88f5ca3271a2c2d785a90b4a16b495a93512326016c02b80591bce369469a8d6123e64cce1bb827aa53737445328d909a7742cc0e781d12286374c0158de10cce34ea930c0b30ebd48d620992350366370c6b15235839e07441038027009a353a8fac29526724d443e2805700b21fb417982b71b86251c6945145811601648a251c1a21a104c0e781d1040e009c02691559a0e06cc8a2cdc31a1144360e781d11a2e3854333805d228634540188ce2a167048c68c50958246342a70acd0d1a2e299602e9332946b43dc2398d6d07920f1c16f8e11148e252c344911f21d644ac2b7838904960ea41568a6505ce28d2708c12102463412707c0691155382e04e811f0f1b13ac3c64e098ade444a703c4c5249134fe6918d9d26a2464c02d80571c2236bc67f8d3e9bfb01742264dcf8e96373a6f9c1cf039601340be4def9bde383c709874b1c2937be329929b251a38426f2c69d2381375e32a88d49b9318843634dc3839e07342b881a89b1f18ec31e8db300a236326a4c22505592e1e0e781d10c5e47d251bc65508fa2356262843a8fd70cbc000476f839e0744930432f8c964d12000cd6d000235fa002c09d023e030a000c3c905622354000800519de0cbc0228d730b4a16bc02284df05321dba237cd7508c235f2197c0290b5e16941e38ce9008a010c02084df1a2a26ac686846f1a360cbc3f58e0b04de344c1a883a117091fae33b848d21610cbe6838d0d1a2a16941e385ad1a420d5c2a7832e88df1904433913510fe346424592af1a2e1184333868e800b001468540c18cea50e2002c00111aa00a41e482b10246001423787eb00ba03044a08d39128e0adc16c8da90cea08d4a1c87cf08c644d46ea821500a236524a0c05d0c6e1194441c667264d030602e840b02460a64014809d110625046ea8051009e36546a881ff042a1f043e2875f0f12057c06049418246118c5c348838c6e1194333888325391fae014878702460a646f189410f9e1fac17982b7146e013c6a689471a6a49046d281b303721a0c88f8d6117570ddc6e24a378b5e169426f876f1ba1250631b85af039e16a42d285ad03a2001c89a8215256a450c6e884ab08ce10823c3c68122891dbe2558bac88df00140918299010223541e482b10b5e169426e846f1c1637b40288f5d03fe4ce43e087c50fda0bcc15b8947028634dc02b894088df16bc2d284dd02460a6404083c90562052451b40058532000446a802907920ac42d781cb0b4a0f1c3c3820f03fe190c97d87c117561dbc26e8005081601749ab84631ba637cc02783571a9e0cd454e8b85016a057c3af40058b5e169426e8bab0c864bec3e081ff0cee048c14c808100520f24158800508be11bc4a081432696363a4a0c029039628dc50588c91c1602d4027875f02be353a237c0571a91001632192fb0f921e043e2878902460a649ab929d000a030c7058d371bc211bc9a5476f8f0e190c97d87c90f02000446a802903a20734897876f26ae4a7402e805b1a6a25046d2476f975619dc22f8d8f08c6169433b85af0ede137c6ef860b09fd363e32192fb0f92207414c802907920ac46f485af0b4a1dbc26f8dd10956109437f8bae9757190c97d87c50f12048c14c80291756030c002935708be42ca5d5c64300522eac6c7845f08fe11bc9ab805d1bc1363e251854322b1352669b934b1bc1347633b9200975712ac32686430cee382c34a845f08ea4d5c02e8dd08f0f000433b829911aa0f2415885af039e16940e887871756450c02686510442099426f8d1d268a382a68ecb851a3a0e846a44d1d8396058c5504bab853200a41e482b11b16016c6c78d9b1a3a19dc04085af0b4a370c5d5920109bd2eae5d792010e021bfc0298b8502f22eaa6e1c5af0b4a370a6c7c12305320f2415885af0b4a193468e8d8f1b8713745d64d8f8cee480434a8d9108be19042108d599032022a68ec677095636449008f5c8f0f0004127878719ff07440e6894185b204623c3ccff02460a6446a80291a5a3d7404e89410efa1e1c06184ab1b2211fc68e494180ae00a44a0808a9a3b0204251813f0a0133fe12782591b1d2e1e255910c865f149c19a8b8680030f2419782df056e235415881d1039a000468e802919fe35646748045008634544d58d0d0c820bcc8ca8d97a26a1faa6acc29905e61fac4439135250e08546ac8051008a33c26acccf90086364267fc5af0b4a347c6808299008a137c6ec84ab0126)))) (q (q (ReplayFast.packedGroup 6 0x73c0e8896108de23424b0c3c9026a34ac16d846f1ad60ae45f9493d800203046bc84811ae635b40608d79030e342c25180371ad20a549ad87c50f1200146a98d2a91ab0ff468141878182061c6bc80930a01061e0e781d1030e1f3630e861f004d061e00080c10792073c0e888d5004e18ac3e68267030d1f360e881cf11aa009c31580010d8e342c0e881cf11aa009c209876f000203046bc84811ada0f2414782ad049a25843e68dd11b46371c16e8dd912c60aec49e8d3292c30f2467984131bc636a41e482dd1bfe258c15d8d39127b13ac4b347cd88260f2470482dd12c6252c4b084611b4a34d46f392410f9a24f2704c76f1b8f0f24679cd5305b6490a46ac0010792081c316818689031954022848111a911be2378d7299e34bac99c4ced8b5e16a42d285ad1a2e0a5495a4ceb9b160ae469648c9839e07442088045004d19961e48cec830f0ab436340c19ada0f240e881cd0cca232467e8de1216603046f8818705ba369c08c82bb028634dc2758a4a830f199467e88c91bc201747048d6d216634640c38ded039e07441048e111eba09646e38ceb19e2009c2088dd308c633ca678c05d19e2013c2318dd299e30a5404593570efa192489a8dd3268633c2708c665030e093c6f64d019a9e06cc6b140c19c22000434e81870cca23246f686770dba33f46f0805d1c120f2468082db0182369a680c001030e19946f683c91a02093c1564d018c9649d468091969c2319940c38ded0002117c51a4e09839e074466d9143123134062088677039e0744104802708561a5220fc819083d33ee04591bf244533c60278d4e99d7353c0dc8dc6919348fc4644ce9a41a356a332c1870cca35f237cc1cf039601341a4817a8d2f11f470446658cca35b400083c90c961a5c15686f919d234047088cf119f6093c16e927f1c16251c6754e11843a1dba702c6790eb134fe6878dad1b4a382c6974cf1840e073c0e8841322311be61e48697055a19946b686f9049e252c70882df040e073c0e8821d004e04fc4664ced85ba251a48cc02b0062345237cc3c90d2e0ab433281d10792073408c824f05b91a5e0008d6d0df21a5c84a866500021be434b8cf119da192c1e4891924f60b7267bcd7308c635d248cc66500021be434b8cf119da33dc48c93790a0933de4a38d6d027e340a676cd6d079213e467682df1c2233dc681ca4d14da33e61738a3c99ef35b470883c905be29344a5825907f933c62448cf099e719249ab4cf180022f3e325939f0d8d1be632584c50d8e188490046978cca34046748d6d07921a5c67982dd0cde251c675809d023e01848b684eb225e33ea34bcd6d0cca00043258ce90d921b1434b81d1039e18b431580270df233e45e781d1039e000432586c50c5a18ac0138629049e014c87181790e1d2f3e2518037128e093c6758cf1013a047c14a864925f62db68c080c28df333e468083c9179e1be467582df057a2db237cc4a3260a33ec33682590df133b627c90f68df3093c67b8d030c8a00dc20483c719e20d4c0ff829506624bec5c687c10f921d8440e86f908492db668183c7049e09646788cf706a60a541988b6c979f33e468186451a020f242d283c70b5a33cc16e82bb128e33ac0308d3f009a0994676854f06aa2f3c67b4d3f99e633c497d887724452f3e2938333179d343643b82348ccb19944644cdb805e00ac6864a358c964612464c1871af91fae3a58e048ccb19dc3f5418780020f240e781d10cca28d40c388c922860ab46cd48c988be4abc464846708ca381a464ccfb08c233e20c3ccfd079207440e786651a76450c1568a3508be35b40e68465216634647538f5d1bc207fc14a9339269648943e081431a6e15c44648a19013a015c0c38d62946b19940e781d1146a336c8a18d3b99fa119c6e94cdb946a19946b68cfd039e074423384652166374c68c8df11eba3784208829526721f143f682f30576369c104932b004e358c0278bab8366353a51ac66508be35b40008a351756119c2328cdb1a2a345c262936922a9336e124868b2219092609185af0b5216942d692b51ba2379c14a93390caa28dc262804f086e1f146a685430fda37a417981b30e5e0adc15d8d611bd609246d24bab879228d4156866508be35b400083c719d23404678829526721f143f6893d19d6336c67d846119f2195451b84c5009e10dc67685431a060d5c19a8b8a946b199422f8d6d0792073c0e891431756340467c846119f6336c67582df057a07440e782070826009c0268ced039628d25d5c1d1039e450c103845f1ada119c2328dd10826009c5d58cdb879207440e68119224a48125d5c04d1a9637641e481cb05be34cc15e8a35956208840b18bd28ccb35b40e781d119de34ec8a18d3f0056048c66d8665175601740458781110228d2890d29124e634ca51acd81252235ca332ccdb19de19941e481d1039a11cc51a91270d120b7408c813e9be7015c02c912b1a512eae091802b03a2073c8a181cd1bce3744948863b10fe220400387810846022c291805b00b237cc6d28d611a9a069c0dc8baa99b719940e881cf1a76450c66d8e0719de35b469f81230056000432b8787224219843418da500b650e40458d350ef6045c44a51218c761a7401586dd22421df4003842109461b0a890c02b253a022c69a805b05b23692703c7871ba1) (ReplayFast.packedGroup 6 0xb46888d171a12091468f8d071c1e06dc31c8d13249e34820cac6690002015400580c11afe022c3bd8781022e22049198195057636dc51b929f1b65065600080550cd20304045877b022e08dc8cc877d079201d416e807301e2002c0408d7f038607346f38d6719ca102c8d7844d0bbe154c0ca8115029228dc3f88dd88df3000402a80c11b72346c6d48dff005633ea124c0010016092437c8d9b1bc51be62328cd486972eac000800b1afe0d2c37c8249240233546f146f980fe35fc34e800100e601d45d5805501821be443c8d171b4a3584015808b0ef6045c9199217056e438c6f548798182000402a8bab00fe01d40398d7f0d3a0d2c37c800b10f209143a58d2490f3199c078802b011646bc3be877b022e46646ab8667089a177c2058d7f0d3a1b3c0e188730aa61fac919923d056e06548718ce70fe228dc6ee47eb9b5e1d2c6d846f99bc6346c6d48d65005619d443c808b1c061dec85990e2869735fc34e800100fe01cc03a8bab0fd61be41a58de31b52359443c90e31c050d2e5d587eb0002015400580c106961f543c0808b123200ac016893d1a0d0d2e5d5807f0fd61be46bf869d000201cc03a924321c60d2c6d28d61242e37aa1a5c00100fe01cc03a8055001603041a546f9800201cc03a8055056e041c37c8de31b4a336c91946f980020154060840b0df2346c6d4802b0cea4c1a37cc00100aa030404081cb19b648cc6d08d0f1ab64d440158d8b11be285404582790ef61dfc37c87ed1a8e0bcc0a6926099b7000402a80c10faa1e04045802b1a151fae6f684651bc10d2e6bf824500560d2c6cd8da91aca21e4701434b8cc21194532808b0ef61e048cc88810d1e4a7c31c8d6310e636746ee8e13036e150c6e6834b0e25091668d8d091a1e348c232887880ff2eac122807f1bc634d46da8d171afe335494e877b022e49046d28001001633b43f54cd599aa37823f5cd171a6a35fc6f38de10fd6335622f8467098a37423f5cd7f253a1e044409291146e374203fcd7f048a195c5d5800100aa002c06087eb08ca199c03f8cd50056022c8d7877d0ef61e0400391991102341466d8d371a7a28dc8904cdb80f234a43678cda9a0b000403c8d7f09d6336c6b38ced8d3a1a0c8c44cdb80aa21cc66d8ced1be237d43a58df899db002c6bf8a371bb237743a58dde99b718ec21084230946148c676824b19b533b66bf87351bdd336e6e58dcf1b99335633384651afe070c66a8d0523261df43bd80072332112c22684e509d2346451b89192642345203fc001001635fc03f8919005628dc68c407f8102000403f866708ca015406081cd01161dec08b9199089a154466d8ced1a5d336e232866700020154060808b0ef646642268551022e1df4003808100fe002c0e68cdb1b4233b687a923c99b711946bf92411a7e369c34e8a370d86368c25189618c7610823f5c00100aa002c0608d7f1b72346c69c802b1b36022c3bd81170fd6359403c8da910f719d444847eb9afe36e469c8d1b0002002c6cd8e0b1bfe030402a802b01161dec8cc88730fd6380a122cbab000201540608d7f0792336c124808b0efa44d443d8245047a0b6a43dcde31b6a33b44338d92848b00040408275048a030402a8cdb1afe2eac124808b0ef6466443d896114ca47ca4b0d2431afd21ee000808104ea091403c80c100aa336c6bf8bab0492022c3bd91990efa44d400c8db91b2a346c69c8d6526b64d5c70588731baa191c6ff8e0310f63802124d1c30002002c4b0824908ca366e9008dec8493117c6f18d1708ce37846e88d9b049148062328463146e37528f9cd2d24e636628f8c9611b6a34c46dc8dbd0cc6470627591ae97570004040807d175609d28dcc46b1bad357e6dc84671b6535463379223046a0b0c6984bab800201dc1e4807d05b601ec02a80811afe09e45d584a71abe35446de8db31b4234c46dc8d1108ce4c226a8cd51237234f469c8d2f259a34ca8dcd1930ef61e0408b8881232e225498a8dfea32f36a46d692911b45357e23584c49aa335fc22f84c51aa2119c6af86f90366352a5d5c081000201f413c807b001603046db919708be02046bf8d511a76358c9e68545175535466b286f9036635428cbc05500fa425603d80771a6e358c68c8da7232600ac04e82b92129464e94e8d0aa22344443a444c5898a44da8c0cd3f1b4145b608c8140a2ab013c49e438d8e560e328a2c6832485449626691d88f9b073c0e887cca21b073c0e8862b0c5a009a871c67f0db942ce15b81170469425607e877a8d2f196434b4ea790ee4652708c04b098e4762704c3c90396074407380eb00920aba3c5c4630895184e0e781d1041201f401341918c9200f48dc919481fb08043c58117046a08c407e861303221d7a6e3c76f224d354e08d8114928f01dc4a349ab93560a6c6c64cf38c6e1a3a671cd3b19c6374a5c3cdb71be2488c6d349998b8e0f7c3a44963a14e0fca4b0cdb908ca36d24a2c5c70e9124f60e781cb2455234615d92852445129e3409242830f129c3f740c1800235b4685811f024634ac0358cee800335e4060848b000203046bc848107922344156821d0ede087c1038b87030e1afc319841304ce11bc4da48d1800203046bc84811ada073c0e8893d040e195c021824d04ce08a4013841311a24284237899905da2512468c4130902)) (q (ReplayFast.packedGroup 6 0x35fc0e581d10c2644940768da302620a3c15586691a663644448802f10ee219a0cac2070092009a001cd7d00fe02046bf81cb03a2000c209834b005200c4017802d0c2609140ca80ed112a1e321a5c00300fe35fc2d485af0dae0d2c2d784130882184c0258e071ba51b5e03f80030b52104c36b86130096011c02487408daf01fc00185a90b5e35fc0e781d10dae450c44a8f5d1be236dc6d3863d0f851b5e6d186d700b636cc69981210fe2022a44ac65526451fc66d9894b0fe116be6bf82450162070c0e581d10016015403e807701da476444a82ab023646e46c8808b19be368c9a48d328b53000c03f8d7f0792072c0e884190b5e16a4005805500ee0b6c44a84cd094e4494076811b051e0aac04581911b1a33ac3f848959b6e22546d345a98b5e000c03f8d7f0b520d2e1a58da700b622a21a5c3c9094e0d2c16d48a98cd222a244acd37024250dc44a48a99afe0f24253943905b516a62d7863b0832000c209807f010216a46d08db700b622a40248274915335fc26681cf03960744892802701da046c103828f032236322d4c6d7129616a402b87f110f3048404547f18ef61e0408b88812466465a2d4cd2f0b521f0e02d88aa8daf020407890f70b52046c09886631b4e016c67145af8006104c03f807d0c26011c2d7811b1ada048436b90f71a4d1b5e3f884130c26012403e863b024216a43e1866310fe496c89a86d68fe301f467f87871b6e1be60908d368b5f01fc00184130c260124023807d0c761be42d78d4f25221e1c6aa45af800601fc31d85af0efa001c89a842300fa104c30980490c761b5a2d7c4130c26011c024863b0df21a2403e808b00ae16bc67f87c3a52216a22d7c0571be634da2d4c5af0b5216942d6913b069637c237cc00b10fe220400391350f02108c04580590dae370c6a046d78df21b5a3a0c1cd1b22352c31e8dd90cc61a3c43f913522fa06cc6dd46f982ce085a0cacd911a96195c1558229069209e2001c07f1afe000c0ca86f9005200c4017802d048a072c0e880ed055636446a286550a8a10fa37ccd7f039607443a086f90236039c89280e50fe20a3c155881f11523d7237cc7411afe1f0c02e808b0efa001c37c87f18946237a37cc05d01161df489a80071afe02c40e581d101da0a3c15588670df23d7451b8d908f8735fc0e581d11bc21334892813101da34d414782ab00ae364c04587c310cd1d066bf869d0016011c43c8741094603543f8800711bf258412248798092011c005828f01a61fc489a88671ad11fc63f881cf039a1df4411808b024235d4333844d0aa243dc0d48d27036634a23f8c1d1039a017402d80571b4a34d416c810e8e830124023804b0162072c0e680eb02361d043be808b00ba016c02c8d4d1b4a35840dc8dab1b891d066bf91350e82352c6c8863d042e1b1c19a86531bb51d060038d7f0df235349688de90ca61b1a37cc63b0812070c02e8667011646bc3bd9199089a24f439f874119b207fc3b041959afe36d402e86f90fe2022c3be913510f2065436448799afe0a3c15588671b191fc60e581d110f11be602e8d7f0396074408d86f9005200c407384d31b651be608d8d7f0df21fc2454c76d10cd1be608d866719ba02c40e181cb009601246c78db31b1a1be4075828f10ce1f043e49199103a112c2268421092a177c99046f99afe06562668db6800701fc6bf8003023606546da8dbd00ba1fc401486f88fe344946db46f98cce33740588d7f0386072c02580491b6636346db84cd01d60a3c43387c10f92466440e844b089a139c2719320832b046c6bf85af0b5216942d68121032a1be489d8df1224a002c87b46f98cce35fc0e586f9048a47640758029009601241478d910c7a4bb237cc66700ba02c40e181cd00624a4431d887f10fa001c8cc84210896113425184e709c64764990800b23aa335a0cacd7f0396379c6f084cd224a38440758029009237441478d93252244e4433400380fe073c0e581cd032a082437c80031152379c33187f1252218ec43f8881000e1e04211808b0a46015402c8d61034e0ddc6e281b922f235323f8cd7f039e07446e884110096009c3f88055266122a60588d7f0386072c0e8805d0cce46bc045877d0ef61e0400391352332220422688a919ca2eac49e8dd911be134c4338cd5851e03b249ec5df0c7624f42104bab99ca177c05881c3009601246ec8d990c764c4c49ec495263122a66bf84eb25222994454804b00924a6a454c2450396074445480e701da04c43c6c2ab1eb9000e1048d7f039e072c0e88029000600c401788df0fe21e344548075004e104494d82ab01da13346e947f18b5e072c2d485a50b5a074495a87f11ba1237e0e581d11bb21fc46cc48a98396074469987f11a591be60ca807f1afe072c0e886f923e221e601488788df301d46db834b826243da0cac07f07920b740ca805b069636d46de88a90df234c243cc031005e36cc6c687f189a60aac07646f9839a36dc09881148697065403f8d8100b635fc0e581d1244622ac46887d50c760a3c3c0808b005209260768245899a134c6e9419580fe35fc0e581d11b4a29946c582ab009203b42668da680ff35fc00080c1001601545d5807f00ea0d2c12481951a1e00ac0458da70f02220451b9196832b000403f8075069635fc5d582490df201cc0ca89190056) (q (ReplayFast.packedGroup 6 0x13ac33682bd113521860e5886083f707340fd44bd8cae12f2243c4872595335e03e90ea915f01444574cd58db608fc8774bab83d2153482b4b878b8a508a588c5c50a96508a523c5bb146b0f5c2fb8841283928be89b92570559288e0f291090146445a120c24100d609d2507c17503d1252e1ef85c70f5642a40ed93b32169251e2df816507be076a49ec23b070924661e782ed07dd1b5e2e286d691bf06242fe48d58eba03ba44ac5d9216d22461d183f68fe30fa41cd818903da1eec3dc87e50ff60f020c1c18303e11fae2f0818b03e11f0e18384028f1b0f1410d82ae8eff0b7416f80a3275d1dbe9cc83528e830f4c9cb46f98b8e0772343c0750d0d14ee027853b27991b5e05c81dc899f2fcc63882eb14e112f602482ab04510dc625e84cf0b610dbe1b883b906dd199602d923289c3001c89a84e08c27121c944460f807a1924211448f80da451a0cac1cf03a2065223ac335042d113e9169126865f195470a424984ba0d520e1c073023100ae324832e8007070c001807108f611d46e34003800633bc0158d78848b288c523402b88ea113c0158d7f079212041248245000201bc03582db0c1e123c6b6460f80d634aa247c06f08de35ac15c808d148d113e01581c3090a122c23a844f1bd911d6005803f0001113e22780991afe072c0e8847505560392227c44f08eb0244000444f88be02640e581d101ce128c072828f1ba618ec7ae832f807a2242015c0030056123c6774059807a192498984230946148c90f402b9afe192c93d8d7f0c9646146bf864b00060f2416e802b00b2070c035894b065e113c04680c1079228bc13382ac889f0304147808d04de2352197c0590016070c0e581d1065e0a3c04680e4865f35fc02c800b00aa070c1249257011a35fc0e581d101ca0aac7ae8dd302861f0c3e04249827244920e1c00319dd050e01e8649232901660018d7f0002016401f832f19f901666bf864b00b100ae1e482dd19ea36d46d0893d0056000401f80598ede1a52015cdb500d236f40e6806b00da34c46a88d5d09d60b0c3ea8b11104e062c22740039afe00ac00180590cfa199202ccd7f000600ac22f8a351afe11d40158059049235b40e182bb028509266d284631b4628dc6d341439afe11d4015805903860f2416e845f00060204124878d24ae48e400080c10c1e050c0398d008c1f073408a8a4b1a6e13ac6f042499afe11d4015805900061d0467b42458236449406041c39bce118c6ec8a371be101fe03b90f680b300ac22f8d7f000619ec90a402b9afe000c3258059005619ec03f405980b200ae0158d7480b3070c6b68475000635fc209861324b21be412490f7023601646b984130c2607440e78027040e09140e5803101161df43bf80070fda50e44a3860f056e108425180ed051e0bca122c2451b45016602d805919d1092620984750c26092402d80571a5d092620984750c260f2416d8d6d0df244340e180031afe496433d86dd049109160e581d11b16091436b81908df3070c0018d7f24b2104c23a86131ada0f2402a807705b6092433d924284931be46e98b87006250da122cd8b1b4600bc6ac9312838700ac6b684750002030402a801b1bc2184c84a402b8006070c015802d048a246491c8d06848b35fc00181c3005e00c41228d910906495a122cd7f08ea070c01881cb03a20aac12441c380ba11d40018d7f039607443f5824503861d042669125026203b408d828f0556022c3bd919923e6064469992731bb1070e12287eb00ba35b423a80030fe2070c37c808b0ef6466469b92731be1070e12782090162073c0e881cd00ea4754013811b08220174045877b23321df400381c31be233846e98f5d0cda4c4c32491af089a125427393188fe301741e481cd05ba1fc408a811b01161dec08b88948fe334dc3f88da6848b1fac6b68d7f0006192c34e86c30d8a133414782ab1eba35fc26984cd0cee1a7436e82b7048a0b6437c88de848b35fc26684a300ba369c122935921b64c4a46fc05d0322374a454c01b239d1fae0008d7f000622a446f807300ea19dc34e805d0182022c3bd9199022e1b7415b93591ab621cc3f548df8cee1a741e4918b0cee1a748c48000915322a402e80c101161dec8cc81171ada000c50788df1756183c3368d1f26ae093c8f94baba35e2eac2448df0975713ac2448d36941f000403a81cd07920b7408a80810912052249ec66d0cea36b2454cd7f000628d402e80c101161dec08b8d6d0c9622a493d88df888246044a5935891530174060808b0ef6045c0008075112b36049118d6a9123108487d91948e8311fc6eb46d789463352332c64b24fd11d66b6800308ea002c000804704b2350c0dc8d6e88eb1d0423a800b000235fc001864b0dae002c000804b1b46369423180291b5a19943368d2f024247023a0c475001600046bf80030c961d0419788910daf1a7436b4891845600a400586651a6e1fc602d822b0242022c3bd87c3822e2e1a197c00b0002192c2668489065d1d0600580010096192c22f878d099a0cbe19786210d8e034c3a0478d9ba6118c6f04741899a140236bc6c301c21b1223ac475000516be32492f88b53059c0b28a0e88eb002c91f434b8cf6192c03fc4750d29000e0408d7f00fe000c22f92571abe35f423284671a7609146e8834b0016011c8fa434b8826) (ReplayFast.packedGroup 6 0x53c14183c1064a3454108838f04360bdc15790fb145e1aac69b8d8a8423046c1928d15029e0a0c1e0821b05ee0abc86880e301ba4e848c7414f87820c9468a821b029e0c5c1d393b706a205dc6d783d30236084445c88131121084637987470e8a16cc2e185bf0d5632b40718baa829f364c5f08daf07a60fbc405821b064a345439e83c103a60a3c651875d1b7e3f6c2c485230ba233ec0bb8ced1e2e037401c82110f8e1e740b5814f078609f46c59211055d328e1928d1521b609a4651875d1c85328e0448ca2a1f737e407183490559362e15786ab07a60fdc40590a91b161d142e881770de6153c28a85869b170ab415780e30d56362c3a450f781ba0ab2703c18503f90e260d183889a4706241b64ced8ba2348a1e0c3c105ca36bc6768cd315ea0a0c86886ab07a6381a87ac3e1072e0fca875d0bf216a05746be41a1834207f21e0c3c121cf1d747c443c185ee0f0286dcd930eba3e5a6d8c5ef1b61356618c815106a1254e1e2835687831d746ac875d1f12086c7b3828f064a254c1c7825104d60e9c13483f71ef23f145f08e43101218f4334805b0fc21fe410987c1022e08d411b85ef01de48ec8b390ab0d9e1c5c0c280f1078143161e98746a17b1cac3ac4d598236356285bc80907ed42ce2828ed29b1b1b6c36c8d8c858b429407a82c50b2e07ca6decdbd0dad425611083509a1b0194686505787ca34b2573c3d307ca0fd4404880b214a1eac6968ae69d9b16842d584de9beb1eac1768df49c2b083c1ac4e13841a363a708c4ab2061382e2f788d505a242aa703c5c70162380e3a490e90df1380685487ab0b8e1be487387489bff0a1c1e542c5838e42943f082c50ffd1dd63ba81289acf0f4c6b383f49bf3038c9604df590160fd26f9c71724752ece07892d696b318743864b45968a2d642218b62952f2c1c67b8a9695cf2ecc67b8ae69be3110c2774def929637b618687fe9bd70fac0f94de9839e0c648604de78b8e0f7c6ec81da9b3704346cd4de38eba48ea6f0c72b0711377e37f937a900f4f944038d129bbb05cca024ddb81ee3202683c0f507d6341a6ecd0e92169375e3ee87ae9bab04547664dd3a156028c6a34dd187c645bc13f93f31011373e85580a91a8d373638683549b971f843d44dc782da05cc0134dc58e1a0d626e1c3c505b936f686983f49b770f941d189630fd536e685381f29a27170c35c8d129b6f506c8b34db58d3a0aba6d9c49d1a8d36c644e807525ad36be1758c128fd3185c3f44dad831e06f26d5c04724f136a65f08d010d9e2f0c609827f198603e416487e5101e364c48c4da787960a1c36e4da580e649726d1c117046536861e283c9051536761e283529b37042c0134d99a2ce43340d64d1586ca254e3ae8d1492a325444a986329b2b06f43d2c7a51021364e1cb8c6a9b2327fc4fd86329b1f0c640134d8da182438418d86329b17170c2df8cac9b0317ac2c1436580563122162c2c506ca07b26bec6f306ad345e3948d169aeb174c43081e503f6079c6b7c16d004d1dd63ba88109ad71ca4392828a9acb07946b291088517438414583ca96670f941f08b3296f70bac1768b7a97c30f8c5f04d67901642a43a04d65808e03a26b1d0d307ed0eee17683ba9ac317ac6a84be187c22f826afc02102250cfe1e5833f0559357618d83ca9ab7186c30b872c99e733cc1ab4d59822a355e6018edc9aab0f2c87082870c65353e08a8d4e9aa301e444e4d4f9d96300e6a78c0301ee2c5a6a7c0f501f22d626a6c96322e5352e14281129a8f459c8558d4580e6044a6a1d0a707dd3506025843e9a7f00740d6402b8056323a69ed0e3247534ee2818fbc9a7313342814d3380d607da015c38f07a600ac3558d391a020fdc40590a90e92171c2df8d329a731aac1e9838f1a6e0fdc40590a90e92170c2e38cb7213a2bd269bc3d3071e0b941758c13074e31ac69c83e101620fcc40587ab21521be43a485c31a6d34e61418003218a0ab269bccb701c62bd2015c75d005534d61858f8880570e3c0158d0107ee202c85487ab07a62f0c67b93971a672bd466e8cc89a6302a41464d2d81ee178c0f94d0185da2f0a015c38f19da0fdc404880b214a1eac8548d2d074e086c14783d308be304c63583e31a024e5c5b48cc9247603bc33f8d31196e109c7d2802b1ecd34c69cb8cc90b861b5c3a38af50de605dc1ab831b0af61cb2697c225056934b614182f71b8234a61578d27867e0f2a676c2e505d6304c10d8cec9a4b17bc3ac4d2382ee07a2690c3490569347e36d86329a370cfc1594d1985d645ba68bc7250c65288e2e88a229a2b0e8c7cb4d13817612c2354c2870d5134461f090d49a1f204c1f94d0986f6459a683c5e103e5341607890aa9a0303d40c481ec87770f4c9f288a511720eec40983f499ff065c2f081f099fb16ac26b4cfb82ee038c0f44cf9844609ea67bc5c720d133d636782c68cbf10a432f4cf3878a0aca676c283055d33ae3348cf299d3176ca0544758c8e11d2673c2eb19f11e2e02e878a99cb041c9ff4ce38bc2509239fc3d727450dce0ab83728dc7018491b4513881e144a18ac2050629072639f86e2814307240504767840a1d9a66ac2f719a92e1e1ed8b868df30f7c37c4ce1807a4c4a66fc06926b133762e8939299b701ec99548738826480a033c06710e533661e990bc9137))))) (q (q (q (ReplayFast.packedGroup 6 0x3400e818086530ea4200429f8fb60f0c194829ea7e71b247e6927999a649e45e153db873a358c39f53d996d2330c1f289631a594f06873942106dd4da610e9368a1cb0f5c87253998b9e137c9cc84dca7670ab434e86570d852e961eb8ba524fd006600f8019021d4ebe38f87369b2b36541fb53a382c606f29cfc01d002e044a9ccc4270a094e4e17c93d6a4f70ea493d538387260db29bcd37915e94dee2e785b1097e153a665c70319954de6669802b252231229bac6ab05694da607082ac8ddf1bbc28e8322a6b30c7c1c34339861e0ce29a8c2f7047643ba9a4c4770135147e28f86f0a68b14147de5343a0fe1cd4844533b86420f2a998c01d001e039a997c7050b7e059c3fb532b85d636f61e88dbca6470e748f8873e9b5f36bc6474ba582d22e92990c21d01c20ad298cc03f01cd364e6c98c6aa52b102c94a5315831606f26edc39118d52cfe6ed8b3ea62703dc671530981de0b4496b52f987520ffa684cd251a120eb2171c23b05c54bae11d935f05c248fe1e2923ea52b01a494a8cde9b8707bc0c293f9127a1d2c6e152d187d21fe4852836b03da08ac07882da858b0b143d650e5a1ca202c966c39f07e54b2e168830aa56b0f2c6f6c2d71bd94a6e18e83caa523171c9ba52898ca20ad2942c5c70e7d49fe1eb85c102d2076a87cc80b21cf0f841f94d9396d242546614cff87d233fa68fc6170e1d34561f986f3243d32063d581da98ab065c2f0836d278207c25d2d0f906752e7e2e387f6849309241ab4b458db2347a3cec14f0f3a03a2599c00b02f92b661aa804d06a508be16f82dd00ea47520a7c015001603a2015c22f0056053c96b8ad91a02235416890e695b30eac56c4a97a5ae2a5c2014129811204a2583c5cf09be16ac2a74ad999a608bc015814f064a046c93f8d0125ae2b6468a85051efe2b9e16888d495b349fc6474a9785a203ba1b2c39b1b2500ae669802b074e0d94117802b062e0c9411d893d070e1cac22e875d1f622a5c59f8d1516892a5e0a78a9715a333742c14a979a022b9c647491988be33821b2c22f00560bf49b2402b98d6320462a802b06ca33742c4436598aa32041c7814f064a0d945838ad1167e2a5c59990d312312b4656883e91232202c40687ab0f4633dc56c818919592c1e5cf8b07174a0f4c59981890f4b0fcc3d281be99030eac62acc6b24fe1d741cd8f9695a32b4462a814f19022e7a93fc22f24f70bf41fe4d939b263152640cc8119ed49e635c8cb6a4eb16342ae527387c20fba3a2c2910e8934066808c8ea4c318a4310872ca47f1d2c91f525d85ae0f2a92dc20b04120b7292cc5eb0eb1493e11f82e0a47f0b541c352378c421b1291ac19f0332009a901c07905b542561f48d2c9c2b011c02483588fb3011c84a422f829e08bc3ec811b1c2a480618590e6a283173c8a051f58016044a70ac3ab045d381e2f78d469bdb02a499747d987561f626f0ce571dca04747584ddd81e2381a6ebc6f50ec136a6699809a9adf174c6ee4d4f8e3e4e0a636c51d0b612dee1e783f4845f2dec3ae822f19a522963dc82c58f4606f2117c22f039643845bd83ed029e304c8fa920304fe229416285ef1a9e44e48858c038396174c43081e71add0b16901814f182647d413f83dd045e337439e8b691806332463683eb038e429416287ff1a0e07b4635830d199e06146f04d6f9ade07924e2c6f302ba432a4e1c9c3138a009a6a7c1cb11a6174c4e24c6d915a4e5a5bdc401029e1f645bd811b061631b4077923b045e072c87186a507960c5c6d44c6d8236353a5f4c3510cb60d525bdc401191d1f665bd87d917d12f161ee939695ef09cc13d806f223d1f76020817c8fb30bac1748b9e845f08bc57a429d8cae43ca117c1c52402053c60991f5045e2f1457b83db04fe375c14e830d062e1f64636422f829e304c8fa9201240602dc13f87dd062e375a116c22f045a4f6a6b8c073034d1f661f3839b1ae21ffa14ec3db0f521f640eb8e150539375e1ed835306aa083c0ae8dd68fbb09fc05b83db029e47d40e2873d19ee1ea43d787dd053a083c635835307ce37b26ebcdd703ad38560ae8e14a467177c41e885109e2166c2ae522ba1760fd290fd0bb21690e2618b8388974b02245d2510d82ca443290ac5ed034607f2900c6f3240648046695203829e2f0a900cdd915e947d61748bc29bb3376467b4dd79bae0a7257bcbc5016e2bda8f9c5ef11a5381633b8e04a3e3434c1f951d98e3e473e28581838bc2060a8e1c28305ee0aba640c3e91901464e2e09192a32f17041e8919382ca076a8c7c06b00de0b6a8c5c165219546261128baaa30b004c012817ca30302e40ec4c818f524294640517987be1b5a85fc3df217d32066968c80a28711847344e0187be380289dc317070932b604481be829f053c6564d3380da34ca875c3df21d5380e1ef85c71c050aa615483caa273459c03990aa829f0eac0a74f8582e603740f04d4b9a960ab27b4cf691d960b0c7c25121a2fe1d0a69bc3c50559053e0a78d372241449601f809aa2430ff46474cfb8ba233ea886c3df217e43ee3d993d8a1b70d141e54fdb86320f2a78bc7f90f5136fe92191e49b1708940b983509a6f0c0c656c14f191d328e290941e97c301b40d64bab807e0ab23b7c2270edd1e7600781ac87830c0c850421180820d620a7c3ed19a6) (ReplayFast.packedGroup 6 0x12ac21054ab8ae24d72a54c6750dc621dc0a154a7852e4652a52c0150941528e3d99178a9431814992437786ee459aa4fca890d7229da9aac34526a952761f283cd061e0fbc0f68808a93705941629192a93303dc6e6549782ca42fca4ac8411129524e2f49166a92306248b983931149523e01886410845086632482189b4f43046d3548d8dc600143c487d0a91701ac04d5489805e022aa43c05b0115472633a91c8a90b19b43b0548386624172a40d3810db951fe86990bea8fb173c26f547b97761ae4657421984321092a3ccf5d21120cc48255477827a1012599c017166551d68268fe90662424aa39d40d03b151c60c4946f87d24f62679c21b19e5346e1e28d1aa36f171c2f991032169228e85f91b703e11fbe45190c4894b1bfc2e1873d0a1617648b2886910d6212485485290e8e1d0c1da84a50fdd51b61f9946ba2d217eaa34c67b08a9519e2dd8a14a59b0f3496653dda7521c149ee51818b8a46020f3c1cb03cd11d601c8474a83b0f5ca0e451f8642147a969c3c900061aac158525b805e3d723bfc07325a5194e92d877e81fb017c07e40598ca60162432c07310c92c461ed8b10a8bf0f44a2f533b839e4cea3b7c64d0edd40ee2b8903aa8cb0f743a3546387b60772a30c015001603b2a2fd1f103b9517607a8ecaa86f43a49f2540b87ca1faa851c94b0df20f1485151a187ca46826f5c0f51bd538666f08121023e386281dc07b08b53a1e2ee940c823b0474a058e1d02463a1a6a0c4d31a813976a1b8ed29cb7396c2308e5ca06740cc231903a8b4716ac2d1943da87a153aa2dc5fb22d20fdaa2cc4ab1d35515e0aa817ca897081ca25545581520f2a0adc51902b51c2618d8708a8a707348e254519b8e0792a27c94b10d551361e881dca897082c15754498b7216d44f64e159c2a47a2a23c6ab00053b0e14b82951d85321e2dc85b5190d51168538b7aa88705940de5375a6ea3dfaa20ce1306aa0d4c1038dc6a87f174c26b543da26e0d62a1dc22100a51f663ec80ec81ab0354013415b8632056aa1cc5dd0eee07baa1bcf7f024238eaa1acfb31f721cd47c651d78b7216ec2db8ae28e131c248eb54338b7216dc53c410f801a002c08745358a7e14d22bacd250aea459aa18c5b90b7616d45774e119c22410a5fcc74117f137461738dd0a85f1cf43c2542b8caa10da6a0c6551a814d663929358a817048408f8e16a80700042d853f387a20f3c1e98aa6a7b317743bb81f09b730f946dc53798bb217da9bace9b024638ea85bd0a5216d4c26039807522754a2e2dc85b716a549d62dc85b718f548ae2858bbca3ef42948b94d8fa1c2363c1e550f780e2051a7bac2bd05723dd27ead0bb07ed3bfe1e9922b21893bf63a083d321a93bb6051803f01d118a60e586291a623572765c3eb16e5376e1f1916f16f62c2a658c5b90b6e16d46584dcd8bba0f94a014dbf86aa1b945f4cbe91b9936be41d85fa9b270f3c1e98a3e8eeb1dd41fb4d3f802a34fa6a9c21b1ab1340631786250e59332e2e8936e83db0fac0e381ec974b0fac3f54b9fa4ea20524a2c1cd1c6607f219bc3df0f5642a437c894501624dd2168c70317490afe3808b9e83db42943fc87ff03da0afc1b542a580560b446a98daf26f2072c680828307960c341528b6919960b946248dbf0eaa1d4c2eb86cf191e364c6618ddb079a1edc3dd80f70fea1dcc19b93b1196d36fe6d781cb1a020a0c1e5811b16d250948d68cc301ee36fa6a9c2d105ca100a665c2d105ca4be4680937902364a2a168c2d11f112cfe1cd81be85a300ac7ea82a51aa60adc17b82fd0ea60b3c1688ccb071e097413582691d962cfc0d782a527b22cfa765cecb1dfe3b8c76f8ef91c42117c397863d0cca3bf43e786cd000e150c29192451dd93f5601590f71aa60bf41d682f704d209ac12e825106b60dec79f8f791c863d9c7e293f3240e00bc31e84a30f9e001c89a821723ee3f543808cd2a3ef1b348fb8523084a3e9287bc02b1997354c17e940a8cb7196c3874c4b8dca1c3c30b9132987f30fc6658c4a987f1c0461f4d578ba244226a9cd53054a355a454c3a907560c8a00cc019115218ca765c11b0a0a3bda6a9c2a51aa538ce76583ca9b7f046c84e942a854b17bc8b392d726f20a9420180ef2476072c6df8daf1a021b6416b909d21c20f2c76581571f0a1e34a14861d0d8536fe1528f8884e7192c1394365843a43da152ce33247603bc33f85ef26f2046c98482f725ae44e415283651b7e2d661d68f96854b17bc8b392d70396438491d872506f60e041e582a5015244242e8940b1b164edc5ac9234a817502c7cb53099c66046c984542786f60eb2765c381284d38ce9bc8401075648ec20085ef22ce0dec96b80ef0396509c1e583031bd936fe10d8dbe823b3a54719811d1d9547d600691f4a85b003400581108a73234c29c542b8a063b4a454c8a90042043aa14cd9b21c54c26984830aa84f055ca12540ba816323aa12c6ed064531561f48c54a84742ec8d447e384fe1f8a6dbc5ed1b6d4b460c492d0941f174406e8a0ea84301e488e4c3f8dfe30fa7f6c2c31fd9502e1cf8c48a80b0f3419d433781c637e4156815d041e0cda945d09d1a7508ce100928b0465376e6ed8c48a7ff0f4c3a44db3829e44922d3c5a71b654fe60b390ca9a470c3c1c98d2295ef185c32b8af68fb7)) (q (ReplayFast.packedGroup 6 0x50de08492d692ef25dc84c53f5a81627d68538e0c9317062c79f45a58c5600842d285d507963e04146492187a2526a45fc8bf1316062c4904777926a268c4fa8a070b721dda9e9c5bb07a21c524b7c7b122e223ce479800512dd27e600289f8920f16ec2da890691d30014474539d88ca39923bbc777281547ce8b483f2a06707348f948eda06623b295fc5f3256b4e7443547918b761e42929c5b90b6e2742680c5eb1a0146162ed85dd124d27b607c93b0930f277c4cb898713da24ec2ed81672921450e0e585d311a543a62e7854ea1a70e942005033800a24ea730d27f277e14b272dce5b20663982817c1a70aed3eb61cf870107a620543fb88b90772343a7c0c02500263e027c7c32325693e0606b8ccb030207827b8c0d919d93db618490a09ed742ec7064405875610127afc8a70e753d6e1d283fe9eb3009400d837b24a53c262e993f49cb7396c2328467205d315618783950e3e31523cbc3d30f2d3c163c693b69d8b434c0ed48cd8dfe23326cbd06109563b1247ec317074a0d52478c8fd122e23c46c8cd7327c9270e1e990f4870b0c5c1d28384938300144e8895f29962e1a4bbc00502ca27b2485c90b031623b2466c70112ed231e46388d922e223324dec16528e526e60c281b303fa03c40924981822212d204fc1cb013d25e617c90dc92db24d407a896c9127273435c895a8f1f133436342ef852a0bbc9ad40ff813a224c3c780fe92a30a5c0a1492f852e52a2480c59f03c9237633792f685df365c17748bf8312063c497488b8bd616c210cc03d0431206e4f68703130d1ec64ef800512011e2618383fc8e674afc4b0453f800a244a203c5cb01cd027e2e694c2800b14fc04f845f082610444a880051f323e6c7ce84651c6e534439985fb10d61eac85f80330822104c7cc84070036004c04d813d026a3dec7678063013a206c445820103fe1e22399d4d1000a10442098f99013e25447ce84651c6e3e6c20388bf0e66237409e81351ef63b3c031809d10361ec4782803311151ec604f8411000a104c7cc89511f3a119471b873311ba3e6c09e897929a202c40e991850a8e1ec240dc7d50f92490499c87899ed609347ac4733800a10440e983250e66058c7824733804a004c0bd4005813e254422f801b0e66118c2308fb31c7a26047c78005016204e437c926d0f561ecc784886b117217ec85a833311b9001604f873308c2254422f84631c7a006c009809b013e254439984611d3a118c71e8fb30c56187409e8f81000a0a3c14c86c51f7d001604f873308c225442318e3d1f6604d476a813d1f023a744dc80370c56189430e862f000a1e2440d89bd10d617ec6c849bda152531485a8645084926e6315861d094612ac3618fbe9303006c009809b027a04e409a826304ae3e0474e8ed51ebe3dc414a94a88e67027c4a8845f0826006c0098fa71f52119c31d8e390e663e2c04d813d027204d413182571efa3a647688f5b1eda490443b92fa8e67027c20989511f523ec4208846f0c3a105431789810e1a14d4399874d1f5d260604f841312a23ea439a8fac92e721dc988495188be189430e86949293119c8a147b18c56189430e80250036004c31780211292270c4b988b70f6242fc5c3815d12a2086c4a990d092e718ac312861d0c5e26649f286ab018625424a4c4150822105c2e7854f09be057435590e9217d22f618b93d28c1350dc5c3409f813e180ea63853fa98235e4a648fbc831b0c5c1d2894a81870c1410d82b4813f17ec061809f0a7e104443587ab2152531485f86f9216a26640ae80b10de61aac58389e6818714fc2fd886b0f5642a437c84ab1331027e2fd88bd0a7e26d42e3840710d221ac41e88510f5642a4a6290bf0df242d44cc89bd007652b437986450d56205c40d857b11121e2440a86f5138225cc0af85d90c0626e40c680c3013a027c93284f08c0742fc37c80b102ba33dc67989488a7f10447cd8603298e26d41ef85c7004a006ca5f860929a602c429f84f90eba273405f895b13b60c1c2ed90dd0bf225b4434886b214a42a48b89397102a24d44f389810bde459c9b2857b0359534e30194d1a98e532c37c453f91ca02c430194c70c1202e405b853e8c13171c315861d0d56266436188b7099220ec2fc85d70bba176c46981cd124d14fe30194c70c1214fc2e785fb07be21ac85494cfa72e279a29fc603298e18244da81d30baa25242bd85411382176429f8a4719e625ca304c4150822137c304815d217e532e3d58daf90d617ea304c6091ae736bc45b460987be104420b90b5272e1bcc2a789bc8c07532ca5f84110c0618246b988d2a99b057485f54cb88223e6aa64c6070c02234aa63c62b0c4a18743178d90a34f0e8c8d3418d81661abc3af8761031a112438e856091bb23740158978a1d343a44cc54c58f5642a485f85272169379e379815d1bcd530e2f388d2a983182c6c485ff0c0a234aa5fc4111f4952ee31d846729764912350c69d0d420b7a6e4c6171b9152b632094aca94f190ca5354bd8aa2046c3bf4dd79bae221286ac3df21aa2662a5dc819290d4c1e091805b260d52b601b94aca9730d6c2a8848ea96f12542de8854a52b080494a54b584021b841b486150fae08e2996c04d265952ce31d84672489486690c91c8a96304bc8f454af8cd2016c43e92cf822e4664967923ca95b) (q (ReplayFast.packedGroup 6 0xf414b92ec8eef04e4892475182aa07922b3c1cd0b9a159c8b3474d87a216ec74381dc8e1f0e749fa46cb82ca0762363c00505620abc0519118832b0a0c9af83cb127a000c03986ab032a0aba317c3c506a1035600280c901a918ae00280d1241d187600286571bc9065600281950001107e018841f0115180e007920889ab00149ac8b4488270f4487a401b909620da002c603000a268c2f8801b0bf621d440983a308260f4c503446f87ca33a220acfb711e23e9a209ce0d1269101e96e886a86ff0a0c17d82de822317b4076409f8bce1d4200dc09f003503a60db8f3c804b06dc7c640218be21d7200dc0ef000a1d72009c0f1080d0016002801301d223344ff85b30b7216ec9b78916800b23344ff801b000a177401088ec800b006c010800511d900860748013060e18ac30e80d727ce0ff47c081e10d863482002c8cd13fe17e443490a50036027ca38802501e200842f587590e56265c00288f6804b03a404f84b512dd0086a1c8ce313f2242a00dc0e900260c1c1fe809f0829004e472801301d2006c01092d7022611bc8ad40138026027c07480210036044425a88cd082642742818ed31f6e206c7d340138d8e4b5c04f86c7039a349481980130036357a009c0e9013e0094009862f05f212d4141841707960dfc19190d10f1a13548ed46c781d2027c00d8021130223344ff88ed11e61ec41f58ce88a7f0e948a844d79dce3fb4816441785f243ba208cf771f9e0b0c76d44079eea3da2194c0d7055903a619480e9119a27fc29f88c3122e257ca0889de865323344ff8407065216ec315861d0d8a00144af94cb170e518c4e880b1082d101e0748912865303a44898329119a1622194c8cd13fe104407489e7120e13e4194800512bd0ca646689ff13b627342ed832886830f6c8c94329817e26f2171c3a5261d03a617188cd01d236048a140e981d22334281841081d30c2446689ff01d2101c9f384d705c61874317870d0c561b147e4832926ca1dda074c40727ce072c208809f0c560094317802107fa50dc2f78d2525ae0a348b380e907960dec0f083410645101e04f840707fa10562f789871a49101e17188cd13fe17ec434886b214a42a420388cb12be24744a79397075e34b44a64407919a27fc17185fb10d642a450383dd299d0ca6a2485fb10d642a44c894711256247449d86ff28c90b8e2e882e306523374208910901d2105422f84d7002618741148139023618ac3658489013e104c7df8e3f1f8e3b5c7b08fab0cc600bc8e0432985c617440108d6485c70b8c19486c685c7004c30e8cdd045217440f2815d221202c49f381cb11a6175c46689ff013e009400d862f0e1e40cc2f5874d23aa06a42fd886910da42943d1840707520b8c1fe88c705ca25b4a044407880e22fca688f3b06623cba461c8e9118523662ee940e8d8f027c3ab8d010ea5105620888cd09fd10464ad86c711b2247c009802101ca105436384111eb250fa48fc0b10d8e23344ff93e71226276c2dd85db281a518a478c4eb1da523662088f5909b5224e14d829520391b1e315861d0d8e224a074c013004204c407448cd813e458a40dc4eb124e259c07a88d88c4b16fc285816727b9169694b90c888df0734012862f050622a41e54407923e45cc4b842cd9a86502a0d3d4cb283903b608490aa813f40bca638013082a104401081a7013e169407280ed09f64b520d3d459034e101c166902f298e18948a185d70bd611ba3bbc8cd103511be3bb89fe880f0b3481781a7298e17bc20389ff08de450c312c4d71f9911be2fd886b0f5640cc47885cf0a7e245c4bb89a6880f40cca63862b0c4a004c010809f2902101c2d242cda05e069ca63874f059a181c3ae42cd91a635fc26b81cb059a11bc4da502fa98e3d66315861d0d89261e7ac91668b4b18ac30e86c50bce16942e586051127135c7da45a58c56187436284150822234c26f84d71afd069e0d3945889af224c5034417882a1044a3e42cd80261054208802109ae137c27c80e4834f531c315861d082a104481781a70d8a50fa0d3c09f034e162404f81cb0ba2234c2f58586834f072c3158625034e0b342e888d30e9e4e2436e42cda05e027c0d381cb0b0617ac46981cb004a18bc184809907fa42840a388a924ba16920d3c1cb28e60f2c8c280210c56531c14682d725ae0b3416a902f013e27fc20980250036105c2c185eb130e1d2c2bb81a707524aca4c3c62b0c3a1b1c8ba83ff0756261c4499084a30b027c4ff80210c56531c0e5947307960a3416b92d7230a0b3400980e90ba215ec46981e90e9e057497c83ff071e494c2fa886d0f46534645f81bca8e751cc315862505fa1b72a39c0250c5e22a41fe502f813e072c31586250826009400d84170dba53448a188d30a061744a39938927da1d2c1d4902f0b05534631586250dba0bf43a78402a98f5164a63862b0c4a1b740e582830796009431788a922b5531ea2c94d1013e18ac31286dd298e4dbc84e8502a98f072c315861d0ba6140c36182fb298d5346a2c809f29931d747de54738c561894a3954c785060f2c012862f05620abc09882db0476086c19154c587c60fd2a2cc913000a281a4e0cf9b28b23ed2478c9c111e1530e0ae80b103b146ae8d5825722b511be312861d0826104434a846ea9830f6c14c81dca97f0be48d554738dba) (ReplayFast.packedGroup 6 0x4ea485d92cc91eb05940b388f49ec717840c58a069eb316f424a93169e770f5c991419585ee06524b2c0f501ee2592797c0f91da53b5e10581cb21bd363e6c783f69d4f1c047b14e899a564382743ce611ec20a547c14e6185360a647ab4e1f9ad20a6c6bf498393061c0c4f4461d8dfe25d218fc30f27050b7e14182df03960f2c18e831f0c3a032c06e80269c33247c96b4e13847645426f0cde11c32387c0918e889bd7527c51e49ab80061aac4d54de58b722be247bc2df11ee0b6a6b2c0150016039a68bc2c5217d258e4b181f09447171405c945e931b1cf42df878489e7177c22184f2894b0f8c6f24127824e12946ab8c66894b129462b8a2318d6318c2ed916510d642a468b478d83164f62093cd65166a049c5f194370f1a288c6358d65166a02c453192d701e250223c6cd65166a049c5f18c630162288c63584a518ae072c4c682e51bd6298c1768b95213a0a0c62f85b707f20f2c435883521521c6c355878d183e31bc9d485ef1b8e319a6f5cd65166a049c6f2d43717c5049e2528c57024e0bac1738a6301ae2e52093c12714c6359459a92d7026204bc7bf4127894a315c1f18d65166a02c496b80f1024e1e54637880f229935ae35c8d809acb129462b8d6b0ba631bc62f8e1314c6035c5ca86b91aca318a6b5cdeb1bca298c06c8c5f094a315c5ca83cf1cc221d44098d6a9cc3288c63585b70bba17e26f2cb95094a315c17683cf07ca37941fa4deb944631ac84e8c5f0b6e4dbc6f58a629c27288c63585b71bd7129462b949918c5379640490a51a5a318a6d0d0a722e1355604d8e34944731bc2528c5707a635545118c669ad70e8c7064a23894a315c3a088b910260f4c5118a630b9a26341d18efd1c1a34641dc8b3517c647ec99785e903f6042c4b68c1e9aab288c53184a518ae15e42bf8c6918b20e8c04493f5166a17a466e83ad1c6a2f848b34a23894a315c4c693bb172a0f3c2f38c6f0746288c6338cdd0af215fc60f83ad18d231643878b3527024b5c8b3913917c60404631935d035a0b9c4788443001e078c78494b1201d288e1d183cf1aaa1d0459a88b92702204c5f185f385ce46a2252c4a5166a17cc2e685d30ba231ac6378c5f18ce17748b2886b21524f945ca8c6f18d6129459a85dd22ca21ac85493a9183e1bfc9cb919b075e1aac5118a6319d2318a511c0d7060e078469083fc8be7129459a8da118d617cc53193e726de317c5ca85b70bba17dc43590a927ca31ba2f9c4a5166a368463585f318d235ac0c58a23287117ce2528b351b4231ac2ee81e502ba17ec434886b214a42a46f58be30be637d46f28c1e9beb0bf48504de598ce4ea463745f390da1e8c66e8c1f074207042bd85f29b431d6c2528da118d6173488d81e526fe298c59a898d18c603dc76e91d500ea26f403580771ef23cfc7218fb10316022490c4da198c6129459a85dd0bf621a443590a5107a42a48b88be31b424e245314da1894a2cd40e580f71a5a338c1d78c690bd61d5c36793b109e231bc62f8493272e174c2d8851518cd17ce0448c58894b129453193e718be26344308c6b1b42319c2f9886b215231bc4c693a927ca307c5ca936f01ae3e142cf81e12156459c403c101000912966d08c67131a218463585f310d642a463793a9183e201c08d85b503961bfc2f792d728ca1d0c89c9167172a1aac4958f8518be1294634819b12de23a40658d5d079647949aa81e090c3173488d8d8d03c9201e6d08c67100e31a42f78a972272459c3ad8c6b18de12940d68c5f02a24b82403cc63131a4cfc085896f10c231bc62f8807172a0be414183649b4326342f78dc68be726346d08c671b8e175c6b585f29b8f42ac89c89069b6f17648b24da1a2ca176c6314d9b8e4e1c8c3194d8fa2d217da5f0cbe1001e46426c6d493137a47ea6c0c3d3278e0fd26bac3d1016e37d4a314d6b8b7231ba4edd0cb13b61faa6b2c5b30b9a31ac63785db07a6444230ec2830c390dfe141837f05f6187616d90dd0c3a0ab26afc3a3293535561f283a31dfa31ba68bc74118dd34062f3875b0ea9300e2f481fa968b17a48fd800522cd288e07b8c62940f0f94452c8a503e127fe1d183d327e927e61e883a313cf47c48c941698b8205a473049df8316473a4edc84b0f712746017805b1d4e08da410c6751bfa2084a4349cd806e108a4dec0a3008e00124dac2ed1ac641a243cc05710f1269e03b91289347136c4578f5c932f10ac06f84d893230f4c9cb90bb1385261e2e584fb0c191bee32284090286085c37d86b6930304c48f44977a38a1cb24b8c69f014e1282002c005215925be0028db692db0014a284967800a51024afc0051aa9256e0028e12929f0014a14494d800a363a49ec0051b8d24ee0029234926b00145a2492b800a300a493c0051ae9247e0028d9a923b00146c6428b800a0a2a48bc0051b41244e0028d16921700146b54907800a288a329c0050ca523de0028de491e70014a0d48f1800a445a476c00527a1219600288649177001445d48e9800a474a319c0050c65009e002802691cb102ca4247e587c61f9440783f08d2f11f434b9281098612dc2b648d38a8a453a466c5bf27b9232e022843889c3054402084e0918f31345c586b91869230e02d9488917f176c523483780b600bc332948910ce0adc08d91489037199c9a747b18c82)))) (q (q (ReplayFast.packedGroup 6 0x6cc5328f3d19b63eba23fd21b1f5d0bc6787847f005a0bc223fc47f05e339041318f9508ee0bc47e1447f8cba014423b8fc31e1e361409081b903663e5479e824b1eee49043ea8781290e3eec22f8465222e3ebc2b4935c88ef3c3c23b8faf0c26390489f807b231911de2438f8708ee3b6c7878fbb26363a8401984a726363a8423f8675006a3d9426291371f96128c14c948c88ef3c3c23b807300d63cf40d98e4088ef12347b2826704ca11dc720448d891a129e7bb825b1c82096423b448d891a129c7d7448d806a3e1c3278d851f7604dc98d847f1d4212347e582150f82045c66f82b70a0a044c2ff800d222d123623f81372279121e1368e4104d611de7ca81b924723c3a238cf9505e31ba414ac7351fa503f6022847100e2026a01acfbb01fa390401a8faf052a3e8c3098fc30c7a3bec2408fcf1f960aec14b869908ee3b6c92087cf0fa2221c89a87ed24ca1aeca53821305e2170c01c8fac88ef03f472080351f5e0a547d1804508e201c409a809a852b03f472084771db63eec09a84771db600f407e8e41006a3ebc9828efb1f860a5443387c1022e279c22bc4571e790a561478297052a3f2c75084cd1dd911de7dd80fd1c82121c75080351f5e01c423b8776890f018407e8e41006a3ebc9ad87c1022e488c7dd834b9df63f3a07ec0351f5e00bc2438fa3091a3f0c33d8fbb22564c1479e8edb0696048407e8ea089973b6c253d3051f7512362438fa30c92016c01a8faf0cd2119c3d8848d11563f2c15b84a71f9d121e02d80351f5e121c7e186690996488c9208fcf1db64d2c2358fba899700bc3e78117226a16bc99c94a708be3a8492b8fca890f00d49238fae86970ae401a8faf090e529c7e5848d1f860d2c7dd448d8cd2119c33281170b5d0d2e01a834b1f5d121e15c805b1b0a1f043e481170f02488c11a88791f9e198422f8fbb2232115499294a1099613fa07ec03d05724d6c04e80fd0f8100d60348487091a00d472084631f763e8c98d8ea1052a048c68e88d11f9d00d6246845f090e19d403484e11f4600f43248fbb006a09bc7ca86430f9e44d497d94a702864c447508fcb051e3f4c2668dc92161190e11a86e325ee0adc76d8f3d00d64a948c844e1890e19d403486e924723f4c78784750f82045c11b826f233d123624382e5041e190c7208fbb091a13847d1848126363f2c15a8e61174d138624386431c823eec24684411eb213841378f948c87121c33a8069005e3eec43d8ea11db2048c983864322920adc7e592e31f9d21ee017848726363e8c324887b0f82205ca53919519c23f2c14784a30d9121ee33a8069022e08d437182b71db604c4051811524be01cc91744879f8621ec33a8fbb19e2121a43dcfc30cea117c23284611c823eec7d18035090e011404d933900d61f0476d81170dc5121e7e18ea1090e117c23284611c823e8c01a803f098e026c6b2933d0ba215140f244879d4219d403484871c8216bc08b887b0cca3b6c15b81310146044c03992cf1e7916be31e9230890f18f433a9231022e4bfc9208eda806b19d409c81351d423b6c14a80350dc65234a5487cf09463e8c89a848710ce3f0a270c4e11e1e16bc3e087c9233220748e4860f0aa2148c2c244e18cea01a427087cf104608dca5c91c89eb33ebc1378f3d0c92360c6c38f9510e248741af87cf2432001c89a85530aaa183c670895125f63d628a4c8c3237e19aa8a1c7351f29446605384bb22bd445e21d843d2223130c25b91b48b0316c499285ff0b0143e6007800b0359437e30584890b0d42ee0e788ed25a5403ea4a941ca01b0a0c16d8247201a23b40e7929aa01b0a0c969837fa2a60dfa758c3d122d5224e4498eb0932f174c4cb4fed87d23fb2387c3cd0e1d1b2e2e086ca9f8f07348604f698c6e49924d5c0b113552b1e1e886d692e3049c56344c1898225c2354c6bf0d513bee23b92b0853f0f5414f422d840208b26ccd1391b311e7669f879c95ef192c57b4d4f8736353a6d6c39b1b5937c62ef8df09db300d49ab45758bde15d23b7c64b0edd348e1f48d229d9317ac6cd87549b8b1d748ba4807a45e201c96b4d0fa3e617da4c1c2e513063bec15c900c96db0e3c68749f1832e3cfa4f4c03516da4652009c0131ed23b6415d8ec893cf01949118fcf242e3f024c9c5c528bd1e4617480f90f2125964b2893087af0f5c36b493789b6128247ac2ed1d6918762f3875683b70f442e281da8047004401189f10af205f449b88f50af2187430f86310e1a3c3249bc90f126e403c4f8493793e215e44f3838f121e24dc4c949e78c3e00440118631040e05f46e2499393ce27a249bc3e507c224dc7e38992a01f15e488689e293e3243c80783a307a227c49fa89309c270e9c7094de786a6379c1a850ad8b7e1bfc3f74f6b87a60e7c7b588149d2b440c9bc4e938d564ffa743ce871d3e39867308e93052e3a527bacf7507724cba819c30f265d40be2dc90c4a05b487c1f9500f839a43827f6c19723b1279e1e889e69f8f082410681a307193b8e2ee89758b7217da481c2c3057a3faa453c737114e0fda47ac8f5120625d26b4c3f3114e1ce24c1c6cf09ae0af415d8ee28417255c7e3820b041a0f2c1038d69052e35b230ec9830e0218727e3c00321c13e16105820d2896511c1e5490382c6240a7c0c33721f125964b288e09eeb) (ReplayFast.packedGroup 6 0x3d9402180e91f8619a40288fa30c761a3c43f887d000e045ca568ea104be3e1c92092fd1db504f60748fc30cd201447d1813d24dd01660748fc300a23e8c8be87c9103a016209ec17d1f5e01447d1803d01d23f0c003913512c2219c251828f036e21f408b813d1f9637247dd822b1df6481476d806108d504f60748fc300a23e8c31d803d226a085c43380070c1e258401a8f870cd2080404084090d6e12ac37d8fbb0a1a0c440e4813d0f3204ac53841b781d23f0c3348051253e3e8a0bec0351f0e01447d1803d01d23f0c31d82691f2a05f44118829226a1f5c10b8395247905f601a8f8702fa04f47dd417da39215440748fc3006a3e1c0288fa304d23e5433491b101d23f0c91e926906b62f8479e40e981d2390410a817d1eed03a60748f95042a3ddc0db8f65006a09ac7c341b781d209947ca40e9842a3ddc0288fa30062360c6c382911eca093c07487cf0faa001c41381b9036e3c3c79e8151241a0d3c7d78fd32392473432285df0842491424a85bd0a4a1692074c2151eee016c0288fa3006203a440b881f23321e0c04581b70236098479e920d1f5e47242a8877e81d303a41488f65042a3ddc02d80511f4600c46c2887119be3cf415b829510521e0c0dc808b1e1e046c0268151069e3f4c32292450a4606041a282c104c30a447b28edb024209847c342c180e60bc214ac2151eee48f41ad8cdf056e21c479e91c9239a154414a8fcb25c610446929282852b177c0288fa30062360c6c38641291e108428594b6852308547bb805b00a23e8c0188d831b0e192412782950efa1dec0039135022e4664670860f0286085c98885bd064e0cb47dd8291260a3ebc66f923d2392473413f835d0a16177c24a880285233f4c326828f00a23e8c67084a30c1e466408b82151eee00d47c38649040210246c18d871db611ac9248fcb295a0a443588ea10276053c8978faf0cea337c8e487610582142c40281c888d73ddc7e7841126150a5610a8f7700b601447d1824f03723c3c018808b02363eec0288fa30c92122414a821726220c947e990b10a8e1c4a14ac7c9103a4aa4670424f80a2093c7d142558c16046c282421580a23e8c12d82591c823e5410a824f88c603a67d7920d01d1085614a8f0f00a23e8c1278f650c92096c72082591f2a09547c3820908d63ebc02e8ed91d4208543be913508ee3eea10ac0511f4600c443c81b7042911de0288fa3049e3d9432482551f0e096c720846b1f5e017476c8ea10062529c0a18fcb051e1334364446b80a23e8c12d8e41006209647ca82551f0e093c7b2846b0efa001c89a860f294e050c98885231f960a3c9108fd288d701447d1825b1c8200c412a8f8710f2132a14ac25b1c820964270417d84da099c7c380351ec90146028817d24723f0a0bec68902f9085679e89bd1db505f6028854d1fa61cd4028817d1eca1514994417d9f2a01442a68fd30c72013c0be82151eee094412b8f871c8200bc2a28765279a128c7e594a7052e1f1489a888910fe1af4308868e842b3e5401a8f8704d2390402d866902fa01440278d850a8a1d949e682151f9505f60288d85052a3ddc01a8f8704d239042328faf1f7615140be876502aa12dc2618580852b095c720846508fd08567dd817d098e12dc26181551d42160410a8faf0f824b3c0a88f3c82fb013c2a2876502fa131c261910880a301447ca84771f860a540288f951e1e1ba40dc8e4080a301447c384771f86129c0288f87090e3c3c2698f6508d616bc720805b0cca0034005804b1d421a5c7e984750f821f2408b8781046a230c94e82b70236044c76d46978b5e39047878d8503663eec34b8f3c8ccb134c7b2846b0b5e39043328fd30cb2150c21e868988fa3eea332cf0f08ea1f243c088c302363eec23e8643a5ea3f5a2d7c05104d23e1a235c4d31eca01447c3846b04d23902235c45f08ee3f0c11580511f0e016c2328faf1f7611ac006800b00961e1c75085af0f82045c11a82b7260610422d7cf0f08ea08547e9832f1f9511ae0288f871b0a46e47e5846b051e0a6c7508897098e04ec30b933d029e457429e932508b511ae8dc8fcb08ee3f0c78780390456361443387c10f8a045c4448235056e16bc7e784111ed211ac25186138c2e10ea2d7c6810dba115430c8569222d134e028825d1f0d129e334848784a23dda238d21b1eed014623b8fc300a21ba47e984711eca098c8a142f1a8aa044a028c4711eca0bc476d84771e1e3614720802d090e129c7d7805108be4ca489b8fbb0a7a12dc99289a680a33ddc7208fc31f7611ac02886811f9d129e7208fbb08ee3f0c787802d08e23d942538fcb1282048c2d740518cd2016c02882bb11564c1c31b8ea11f96134c15589808b5f4c7475044e183723e52235c46b2409131616c9144894f014451b448788e23d9478781b904963e52238c2f11db611dc7e18f0f007211c42628fcb090e21fc89a933910ce3a84147804b09a626047dd44879c823f0c243848d1f5d121e01a8f771f861a2425384870d120b6492144c59c8200d47bb8fc30072083c17294a7226a21fc2468faf0d12129c9a781b30cc63cf47e7933326a5129e22f9204891b119440d4471806a11c47bb4487a51e3f3a178c2f11eca00d47bb848d1c820484243448d88ee11c67e1825708e1121e23b8fc305e23d9478780351eee)) (q (ReplayFast.packedGroup 6 0x171c204840f0dfe14a239acd010e2e189c204840f081624e4a4987df0afe06142d989eb0afa27dc2af816510a6212429546338c66251a389c5c70812103c9ca86ff234516062c088528df710842bf89048d8f214442346c593421d6c204840b08fa11cc82a401185f60042298c5e128161ee488085308d770e8c35bc3d31c191a5e0e3840f081a17843c288530a611a263ad89a08ccb0e8c77e46438dfe3bfa31dc40b081a49f427646398eb623e2319d38b0f5918c6204840f0dfe16fc8d187408b3b16fc2ce462d82ca14aa313c57d0afe189c424862d0bc214c442d87bf281618c42d9863913d626742e18633137518e62d981c7081e10344c685bd134a273c319c4f70fbd18c62f0853110b61efc0e38581077e1faa316c409081e27844fb862b8dfe16fc29446278afe15f442986270b1614c44f085bf13ed189e2bf857d0c4e178c2f089d48c4f214c0e3853113c227dc2cec409081e103439e86ff27161672298c40f0816062c2ad452f8a5e1634298461f8c3e03e407a8b5a8c3f301407b8b188c230da44e8460f8de651922d7c2ab03f916961cf8f7483df03dc3da81ee863f1cfc78b831e8b031034207878483af47c40eb454da752233445b85931076459229cc3d31a224312292c39522111436761889289d30bdc9af44e78bd20c9c8b34209807a0822272c1cb0ea216c2271d4cb128d13861f182eb22d5135669292590c05134e013817b0302032c6ab44cb8996058c0b38ad689972ad40b28c288023004480644c5802242ea261c0111d91129e0088806890f00444de447f8022366a23bc011168911c60088d8c85bf004416f446b8022386222bc0111b8d10860088860882300443634395802218aa06ac01101a90df600884d4800b0044002435d802225ba1a7c01112d90d2e008894e868b004429c432d802224f2193c01112750c46008893485e3004449542d38022249a155c011123d0a56008891285230044483428b80222322130c01111e5094600888f0849f0044476421580222192106c0111175082e0088632804f004401342098c1e19249794207892a37c20e4c5b90bb64afa008c0111f0a082a0c9c5c90b09008e09992d68023004418481930c5a189c00882ff0dba267c07780230eb9064e00882ff12d2280c4eb899f05ca24c40becda122dd04c62db946e8047004401192d70b9a04bc88440e5813a27a200fc5b907f100662218e388023280c00883df1dae243a008ca0305ca05f44fd8011133e008c2e681e502ba006484e89c90b863eb44be8cdd13c60e8c7ea8740803305f44fd80110616267c0988022802318b4313861f0c6243840e6801105f200644b28e888023072c316861f0022081c00f86c501ca255c70f8d0a82fb3b5c0be899f0606243c4708011003e03944ab80b71a1643820beca030b720b940be83f5102220ec1fc89d682fb0fb42f883e307ca25a470589308263072c098413d873e0f4c66c9187077243c2098c6270c3e18c4106828a82270e7c3cb40e98b72360203ac21f2385019e112895a80b30df41e54051a452019a024c14d00be1d7a01ac0e91f8601447d1803508ce39047dd84611f5e117c77d9259257900d67dd80351f0e04f472080e91f8601d40988817103e045c3b68fd700923e5412883fb1eee20dc12e8f64809304f472080491f5e03a47e186670262205c8cc8dfd0aa2016408984f70b0606e439a8f0f0a8e3f4a098c0e91f8604f472080511f4600c44b084a3022704f472080491f5e01740288fa3006201d4045811b0392140a03ac0e91f8601247d7866700a224fc7d1404988e6016201acfbb006a3ddc09e8e4100a23e8c018819311021e0443c8edb00ea03a47e1887f000e25842519135041236140be94ad12a23a847b280a3026247540248113123e476c16981578796055c0a981b79202459a0becfcb006a3ddc09e8e4100a23e8c018819311021e0443c8edb01d23f0c43f800712c252cc43e919900b2360c6c384c51f9e198c0be85bd006201743c58dfd0116139c271850b02464c5a0c9c0e91f8601447d180590c761a3c3338faf08e63eea01ac0591f7600d40bec4731f5d00d609e8e4100b603a47e1866900a23e8c018803510fa2204a57811723321e0479e92411bfa022ca5e8eda806b00d47b2813d1c8203a47e18fbb19d63f2c0be812302423a8476d8049055613344c0417d81d23f0c09e8e4100a23e8c0188fbb1fae182ca5d88210a4615442c1413d80b2122c7dd40599f7603a47e180591c8201447d1813d000e52cc2918fd70c16162209ecfd710fe1df40288fa301d23f0c31d868f0cce198c7d78fcf00a23e8c02c8e4100624d2c76d8057011609547dd4059827a3ddc0be8faf03263e1c0748fc30cce01447d1824d1eca1ec47e582571f2a1cd47e98fd71f76182c02c926b1e1d064e09e82531eed05f6238813d827a3d940288fa301d23f0c31d8d831b0e05f47e5825f0cae3e1c0db8faf1c1e3f3c34e8fbb042a3b6c0c98ea105561e3a0c9c63b248201a433487d5104e11343e7800722ae139427482b9006e027408f89cd12c24a5445885bd0a16064c42a42159f7604d432141c98c163f5a0dbc13d1eca097c7c381c9036e3b6a0e4c0511f4603a47e1863b00c23eec455834a836f04f47b2825f1f0e03a47e180511f4618ec9a58fcf1156019422b417d827a) (q (ReplayFast.packedGroup 6 0x333a43cc15d23bd215642a8b6505fa33442dc947127ae31a2432c5b915e238048d24861977e503c5784859902a2aea42aca8519a22d9460785b928b9213e18b894a909b2b1439f8c1c908f08ec97580f11b8520de40a8c46906316e495a8ee2905f20545e846eb8dfe4ddc9ca41138e02044a204d385223617340e585e722c634043ef911908121bac2d8482d8b9a446c0f280471057139c05191fa9053086c18b8de6904f47141d28295044e3672410c3a328b5206e1d18d0e900f4e5c8819164900701e40d647d78cfe438c6d3831724c1117618b83a5289d103e077923b081b19fc93b440b8d0a117200dca050036102c2dd840f081a1cf40e292e90bb627623eac72b05c5196632c843688bb444c22e87d180ee07da259c4b30f5d1efe31d90aa832f0f440cb85e112c51ec639287588c57349428a85ef0c551e661f1932a854b1d74152478b8bda1e2c99f479384c207f2066c0cd01be009a2d9c5b321fd1e3e2f5851504c23494315c1fd0aee15ec9a5440b881624443158a048f17121c8b3462b8c5627ca3a8c5db10c518ae00d862b0b721cf43a8462b803624cc2f5862b08ae2792315c62b109236ba344c689245d0e2639583888f0f374c87f4751881e10340e385dd25d11c4e9f282e728451b1628e819b02da4b1234bc5db09dd1a262b9923a8c77041408080268c5b0aac0fb45818ab217440fb81990a49156608294128817102c0c58529126514de2dc8e95102914c62f784568817102c00d452f8a5e4b5a205c40b081e17642ad910110da17ea128c25103c514be08285808037006c4fe4529830a48ba00dc531134214bc00d840f081610348b18d010d9e1c5c29481c70ab2178c29b84ed121227dc41f85c7285d1566294801b13ba1cf44ea88ff0b8e1a5a294c01b13e6340438b91630d9e14a429bc40f081610342ef84ed282a1562294cd010e2e2494294840f0816524c0c2855f10ae20c44d6875126fe235a297c01b0a5216142e687df081317fc2e681e52236072c8b191190a6d006e344862d003610240b285790a5d189e1839364881315e4204852f925215e4344840b1a021d6c8ba85730ade26240c48f348813006c31385c50812103c295884f0f661a24297801b128e0d049d2895c8a5f006c31385c50a5e15e4204840f0c76236a313c01b0a5e15e4204840f0c4e236c2e0863b82ca14ac42787b3128e239a316d4930ae63402313c01b0af21794313898713761704204840f02ca14ac42787b3128e273a00dc62d122214bc2bc8409081e10342e6911b03ca02c40ae863b11b616f4256801b0a5518ee9bf86888c5b24444e5852f27ce238a297c5790a5e1b1431689bb0ea220b4424862b139d18b63628579081210343168751105a20d431d8905223602c425685c313d518ee204840d01721714256462d8812103c2de8713109a14ac0ae93850c5a18ea389c6c510621d42362c52f0af214a4204840d135226bc2de89b70e2618ac47d884d0f0e446a297c57913ca14bc3898a048c5b1704204840f0c5914be297852911f61d4441688490c772454315c409081e18aa297c78b0d12172c0f2815d223602c421085290812103c31d852b0a5e162c49c89b70e061d44362898510560b94852936522e6265231dc847107a1a2421089dd1272178c31d478b8b9607940ae909d0812103c2df852b109622cc5e289588f0f20e405884ac8d1314c44d046278d1214c6298862713951e0632786fb9c0a1a522bad2d7269615d22c0c10104a23c22298c7870a5210242058a050b0215e44f98531126648bc96b818500e61e044c781990df6238c080935d004e10d47cc46fb8bce046c37d89d88f0f14a44d94783a82a13d237dc8e313e6177c207840b081a1d44415883d10a213bc6ee855a8c4f189c2f386fb13e6244450283d10a620e8c94889330c1225fc0e6922f227225640c28d1702ba1e044c791c5062e430c0cc88e912d608941f18d1506ad1e06207840b0e3e270c318855e8ea31024205808908d11cd60e581e522124cd429b46278bce1bec4f985311266459c31391fa8df715e42c046c581121024205812b08d220bc3c946398b9a446c06581e501ba11da319c3d1073a152c39f463190b220422c0c5811409189e2e6911b0b67121c0f241698e0605a2294c529140916761d88d4e8a5315fc29485818c622792294c5b30b02239c294857f0e26236a2c0c6330a5213f431385c70e7a1674362857f292606140e2840f0816274c680857d0e2e27842af85df0b0118ce27e86270dfe14a42e08409081e18ca313c6c50e6a14a22cec529038a189c49c857f0afa24a4496859d0bbe2492294c6270a5224e421089148a53189c2d98409081a14a446288eb0b9a4eec88493e7123602c449185c327ca1ae445a84b3907212ca294c6c50b661024207842111821bec2df86ff0a52212c45994650c721f0c47746c58b66102420788cf0afe267436288f92776250c4d285bf07ba1bfc8d193968d8b26942bf8713133916ce36289a10c4e1024207840b1a021c5c3a887df0afe16cc2e689050afa23ac4849493030a157c42889150dfe211c294477fa77e464a3a8c7351a021c5c31387df0afe172c2be877f030a48bc49489230ea2528c427477f881e102c3bf8751137627842af88530f5645e23bfc40f0816211c42788510f66157c8bc89be8ea3) (ReplayFast.packedGroup 6 0x2606328869492ff17c428294c892fb17c42c44977a8320eb44998f9692db01149084969839e31b2492c925019e009a2d4c5a91426058c52b492b92de25a42fb886910d621d485290a9102624ac4b683990d6e29fc8b88a4e92df17742ed8a2692db29148b88a6892d70a1c158496994c229745218a1f01f637324b2d09d12711b9e39186e7064637fc23f46e78c2e186c30c83230dcd25760c48a0692b3045430f8ed292af1a8c4a7c0ab094124f68ba893d12670e8c1cd893292930bac58c494396261d0458d493f8be21d7449ed17516b124ee2ee8b4a927317c449849358be23712499c3a1182d24c63ae8d3a925b0e9c987492b945228843a08a2c925329fc52a854d14f51afe36086bf041524964928026924f16e42da8a828a770a0c17b82ac89b3136429d84dc8a5b1bfc2964053891611f402949239ce225249ce90528197032c491454d82ce1532378c901273e1bc2492c8e92575248e06e826086cb0a0c17b8364923f486c9a590ee8de34a940c0451b8a361bc248dc01d0a3a4dca48ad2cd187923e606588f8922701c49a449118136464403581fc921f17b4855916703360aaa484c2ad056a192c9b54907872640ca482c701073e413a480c0170016060247fc311045d23ee1d18d63232d0b461dc82d08ec31d8443e48f981ba009a479c3d1079a2aea478c23b227523be0b381bc91db1c4478148e78e06059ca0248e387323e02470c61b257123366b291d491771aac766487b8bb632fa432c42b09b521662ee887a878f1da440042d38f56428a0cac3dd100d03360668cd08227427469a40cd832a22ec54280cd177e0bb44488809214a2d941f288ec819b13841e38195022622ec5428bbf019a0b4c40587ab19ee2bc2169c2ed112103365428bbf05da17a42e581fb245e06141698199019a46cc0ae83a31b290b4e91781fb039a0b4c1f68d99035a43e41d183ad02a24b048ae8f8c878f065445d88e11509065645d811310ca0a0c54288e3213a23bc42c88e715e20f1c46683a703292166471909d11e22a141e983f51012202c85287ab215223cc37c90bf216a26642e380b102ba1bcc3558cf310b123ce54a8d2d15c923be3a683d3074623bc1f948e38506073484e88e711c60f846348283039a471484e88cd15e1239e1e988e691c70bdc1e983f5101642747008af090b30f4c1fa880b2152233442c48659176219454283d3197e2d941f288e291e30f945b248ef90124294476474d87ca1d32476ccbf1a5a2d92432c4e1022622ec31c81cd05062a141e9886511cf0b9457888cd0746471410d8f8118d121960e6828315e2171c9ed886507c20e8c1fb880b0f562b1c61991c518b921966de8cb2822722ec0898c0f11da2a12089cc0f10ca22ec08984e1150a0bac68c880b101e1eac3ca88ef197e03e40948af10b8e426c473857f174523be2f4878690cb044c45d886509c123b61758cbf02fa2d92432cc0f150a42745788d1910161eac8cb88650afe331a432ca85213a2bc468c880b0f5642fc0ae85c7289a02c4407879505d60f8c77f86f31b021aac67983e305d618cc4328c2b01f204a2024cd1b1b4d006e00d804891d7006ca5a4233803608ca116c01b0459002600d80088ed7006c3b5475f80361d7a400c01b1001185600d86148ec3006c3b0476980361da23b1c01b0ec5238e69683a313e9044e45d811309c1238665983bb177d04ae1f18b7882272a1447188e107a623ac5788cb3181e170c17583a302260fd477e8c47101e331c6768795016204ac2bf8c9e91d70f941f18b1491c72a146598799181d23864718af11966303c2e182eb0746044c77e88e1188d238e1f183e1155e20b45ef48bb9176238c64548e799ee251c5dc48e389c22bc43ad938d1199236e6079171197d04ae044812a917713842048c8a90c30c0c9eb48558c961bea3b2d33d0eca46ca41bc60b1f4913862708861054a2a1214fd0a90e7a4ffc8ce8591053d138646d8a851192334446d85b9117621542708cbf177e007c43588752152204c4e18127050607348e2883689c32a142dc83d3197e303c2ed84e091c3337466348db90c2322a256c0b1083212b2464c2ed104122ee6688a8510aa07342f7922f227222ec57888db11ae232246dccbf28222efa46bcde9218606b245dc86110aa334457888bb1915234614a8d2491774b5c91785ef0b7207345428d47015234fc8e28865003e21ac43a87ab1026507468c8bd090cb300461c83e31e752186667885519a222ec2f788cf10c20be465f85db10c921865428cbf0bb6218245dccd110aa17bc45d88cf88ae160a466d291188d232665f801f10d6224e3d5889291772bc45428cbf003e21ac3d590a90df2251c85f9179216a2664058815d0de61aac45d8c0911862fea45dc01b150a007c43590a9216a266431f86ab0f561be40589179128e22ec14788c90da21b4c4f78dd724c9232654280f9003e21a441e85db09e2124c6639399196523163d590a90df242fc85a89990162057437986ab11872c1c460c4270b0d22ee5428cbf0f222efa458cd5d12ed22ae9488c329127311ca0e8af0910304ac15e812490ab2a1442a888119122d8c0158c4507ca4b3440490a51a5a32f2440ca8519a216e45b28881293232fa443c3971a99220642a8c8a90f7176c5ab474d87c22cc208fc74d27a6047c6e6485590aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x472c7b745079482286ca488a4288df46ec7864245804201fc18180490be206142818ed31efe04c415c8d611edd04c65248a1b0262290a087c05700fe012414785f10a0e3b4c71d8589021e3cdc12281b31e0e151c2a28fb91f36191423384631f663e9c12c82650ade3dbc7ae803505df19cc308410f9da615c47d3824508ca118c7d992c91f35015e010807f060601241f685f1021e087402b809704ae00fc02285071ede3a6c7cd8f7f1eba3b4c15c82ee80af01fc905821d021e012414785f108de117c2818f5d1da63cdc71d8057032206cc7cd804f1e0d11be010807f075601242f885fb0b1221a44358a0f214a1eac237941d14b101fe010830300fe0ff2139c21d1b6209cc138407fa67e00842f681cd0606459c89c819b00fe10446e9865707964d9c45442c19f4e46bc71d407f8bda459c99f83c5039a0b02024c02100fe4ed402446df8aee15ec48f424b85f20a0c9b4885d096a52fc36f868304964cec1a1820a8dcf39ec7aa81b31e49135e4c184d68d3b1d543738756885710ac248404980fe01249284663a672198c15d8d0c85bf176c9d8404985be008408a85ed039a4e7c03f82cf22ea1d54393869d0dce07342008dd3009123fe8bd91eb055911ce397908886870a1c6da43218be2427c0c293d885bf01fc99f892a859f438c9fd423985064da4141885d047a0c4499d8924845f17ac3a58576823b0be4a5f824705bd03062dc947080ff008408e9393047217ac010811d05f20a0c1a182cf03a216b40e78d6d018208bc070874b004e463c67781211a5601fc0398576859f0be48ad834305060b3c6948d271aba1b0447f82ac859f430417c83430bd60a0c167885d26d2047c92c831106421b7c4e58577123e01dc239847b23aa4dd236fd4bf047a24921a1c28326d2243a191c85d023d08e6010811d2726008408e82f9137643042f88503056e15448ad89bf139246b44e58f37139a00d492c82d91ede01941b4867304721f4c42287210dbe1b8419183431f71273639188a8939701cc88e49c985f246ac72e49bfa18217ac17c81fb22ce066c85089bda67e0be41418323275a10424ddc003018226de3558e089367091ca5f49af8e062d8219ec9af16562d841d081670e060cf24d7c81523361bfc59249ad8e5614fa4d4c64b25111cce9218732933f17ac85e49899dd240440908e5e823b0084181811d07f926168f388f886c70d8c5ed4981843a2eaa4b5c5fb280e0492399c96b0db909ce01f800b043a227415a82730e6525fe58d93f1161925962f58d5104f23814228493995662054554465fa436197a474c2b10cae1b0a32fc4510cf609e2264caf72519114613c898104e1047608e857b0be214142288958890b118c7cd4451823a15ec01083030bda4cfc8b38dd323ea46449ba411d890a00842f8858909160c0c28184c9022a047469c85eb0be216242518489075611443668759023e087c32f44518aa21d2c01a861f08a113262f6933f2272459c0cd8dd323ea23a442084c9056112160108303090a47d408a939f0bda44e46e988e9237a4dd2242c0210be21624181828f1cba095c131847b090a3dfc7698f6f1eba3e9ca548f9a9257187c76e48e793321d24447c3d9157921062f681cd22ce0d74055856c904b2dac4cc8a989047185c97246a1850625e432b86a10d851f2e0e787ca8e674db415a46ef8436367486846578562195c15642d1a2a61afa167c6ef07950ace2dc85b717fd04364c48fc48043043401082d1127225fc6c485eb05661d5a086c10d14da00840868689022a0b3c76e46d5904a223c36a4671a2ca21044a3445188be122c239847d091238747688ecf1daa017433880310e650b3e167898516750b3e07b80f9161d04360109251021a00841688d8912720fe4159c91d05060a3c31a82270d820abc86382b3019e3d9c22f8d89064a1544167894d1ef211447d891c9104644d410946a98b4233f2237ca11141a45c4504410d92ca0434a33802107f215ec8ba868912550fe62f89344823f1d2c237410d9352043435485bb023e17ec43590a916be1d045b5410d8d52267c2dd83f910d61eaca2680b1135a0b442f88283039a4b5c860810d0216019c47349ad8d520f442dd899f07f221d4409899d283243d45f149a58732318a4d0c3e107c62f6a4cfd4190d520f444cf90f518c5267e354880b0f560f448c98cba8d5325944cf86a915da16d4a4c8a988d5324e416885f10d520a0c0e692d7218237a4086810b0556019c07088e795ce0ab2354c99f0bb60b444b2847f15da459443a881307ee0e3c1cc838912e111fe1758ab088df1aa423f42d188de0b4453643b98bb6125427742d19352259423782d10bb626841dc88e710d61eac93f8a8091cf176c8b28a8087730f34a338a13073e4594687886b07721fd447349a188de2962168ca1114f6295493f87ab10164b0c16892cc88df25fc2bd89a108de25944d288bf12ca11bc56949a598fa269456549a188de30924cec2eb298911be4bf8965134211bc4d6857b0b76047c4ce89a516a926b62dd811f07a22c8c1fc886b0f5615ec8c98b2488df11bc1e6839f28d6383454c446f957211bc54649a98af625fa4d2d4cb24fd26862f8875d12ed267e4b28ae8933b176c51a49959532069c594498f8b7216ec56a498d8b7616d4566498988c23ec24c2c0f517cd) (ReplayFast.packedGroup 6 0x29c0ddc9cd0941068e4be85150bf621ac8548869107a00842f885eb02360c240dd81cd034613fc99f857522ce42846d880f102023e9c49c89e91ede098433a86cf12ae00a404982df0b620b0471d853d090906ee010830912fa14542fd886d0f4617c427f82450d0e3db439981bb071e0c84040808d255e08bc0c281be864305240a380a326960464039822e83771d2c18485fb10da1e8c43590a90bd616dc32f822f064206144b289e7010227ac0df81bb06660e6c58e4733804225f4343874b048a0c2428a85eb0b6e0ea432f822f064206940ce89e5049e1ccc30b86210d061b0c95982b08d0f09142f884ff00420c242f5899f0eb23dfc7db89e9057a1a1c76946a58bf621a4852917128e22b0c60d929118c9091601083090bf621ac85489e284870eac12281a5135a0c5c12186dd0d4a47144f9c1d10fb2000232fc3090cbe023495592af24b127ae85a874707b22a324f4cf7f1f6e0aec7b749e79656069c54d49e58bf6274e43587ab13a5278e85089398b6e24e40d38bd293c32c045c38a9293bb17c427f8fbc93b325c45c38b9486430fac19049d787424e8a4eaca15170e28f24e9cb09170e2a624e7cc3b034e2ba24e6c6a70795272e2ed8322937f407c7ff82b91de926f6a388be291d73ef42018137267d101e0da8406832f0fa40cb43238b6e17e2032c06511d5092e191811b049518f631e82169377012406644e9850613a219fd15b05060be4969833e936f0e44a4e49a187a240b24b1c3e512c5159e2f2856691d719cc475498387364eba4b7c3e307c22f62495c3e307ca2c62252c3e1094924562dc89149253176c5a88cb9124b0e8c1f285b907a6343a48fd47118c524561e9881a91ff0f4440d48df8b760f44687484196821efea3881268b2b058c45143c781f62dca159c6f9133202f405a86ad0d660f1a010c595004217743df82b30bf221a485288df07ca21042f88dc517c91efe2ca8021122a0f9447f85b923ae32c441082eb05ce1efca198baf079a035c6768c36922b16dc47fc59500420f942ee85f910d242940f8818510ea204c6e680fb11fe1cac420892d122923fe2ee85f910d2429446f88751026373407d86bb18c922a62ee87b522e500860108b190b2a0084389485d90822c2a074c3e301d11c4e1f186c590822daa322c5db16b518ae1428287094116565f580210b2a31cc59c87b522e1165601085b70b2a17e443490a5168245c46414245874e086c8a88243048916562ed85dd167515de8548e92835f218c9f286b90b2a4dc2010c0210c5606bc5ff82b317ee176c2fc886b10ea42a440989c317b2068c5fc41af804218ac1f1884119710086010862b0e2606bc2bb8b75180e0eec9f28a4b117216a44099419134223fa2bbc5b70bb617e44348875107a204c2bb864510c622a2322cb7f0c8a2f920d7c0210c561c4c1f181af10821b145db41af8b6e176c42e85f907a60f3c0d7886910ea16a441e8813147e15dc1759097172d03a617386b901d1008631580210e2523fe9668bc913862f52454c9c316dd21761f185b70f27176c40d47138e2630141f1879315d621061e987bf874651b23c9c3d10f1f51ac8d34727871e0b9408747138b6e176c2fc8869107a15dc43a88130e261c9c2098be28e4f2acc4e18aaa8e2716dc2ed85f910ea204c1f183a307e60f4c36fc3d115f11b1617388208d3b0f8c1738b7a8c8b0f3c87a4021839a17c4010462b990631e493a862a8c5f034c063835c8aef17b485e92150d9e15da315c5db0be21d7407785f90d9e21a441e8bb305bd008631580208be70f3c2f9462ba45e066c2f685a928321d7434e461187a61c4a2d4c5ed0d8a16a406880c50c761e4a2d4c5ed0d8a12d43df457781e20b7a25ac17303c10c8e5f582e91741092e67382ed16f9015e0d78d0e8093008402b93b50092008402b81fb85f24282024c04900424e4c02b41a383461cac3154049896a07ec024802100ae0be42f885eb22b6092c191857b0a0a247c6bc909f1396430225ac1fb0092008402b85f10a06145417c85eb22b635e486084b5235a272c4e686de896b33542f58515096a52fc3a5823d284215dc2bd912683f70124010805703f6173c0e6851505f20a0c445849d06464da43c741fb8bda073402b80212182243c0fd800f1379151e00189b725a50126010805705f242840248507924e24a42ed807f8bee21ac854807e821f42a4087446f949e4fc45204343943a4fc4516404380860104317918885a7298ca388a2a821f4ee4169407f94b22054544405780424784010807f00ae043c01083ab0685043e02b810f12fa173c8fa88410229043e02b810f00420c0c8508343868615ec3664343a13a01242bd85a902fe11ba087c02106064f5c087804900ae25f41a1825904ae443c2f885eb1aa2427c08f84330a0a248c538434380420c0c9eb802106060ff402b8021060601242f883ab213a4cfc4b785051da63dfc7b782b90a0e28340b18a4080af008418193d700ad09161a186dc826344dc51782ae80af015c087c02100ff0c0c1fe405780fe0084181805704c6043c03588fe821f015c12b802100fe0c0c02485f10a063b4c7bf8f6f0572286c52181890261015e03f811500ae00841d5807f060601242f8810f048a25bc2818ed31c763dfc79b81b31e0e15ec0c087cb050e141c15e82b91f6e)) (q (ReplayFast.packedGroup 6 0x1a5c1d28317129632e234bcae1034e30d2336cc19283a2b021bfca910e7e2c820d1d0a9175e2a849f8884f170902ee1c988ee80b30dfc024805900420adc2a892d701e2068c36485f10a063ed46f586b10d7202ec662896b011219b20d1c0490bda459c2fd8573176a21a40d187588d0f0e5c9e0466d892a176c2fd8869107a1a5c9d8896b0cda1b546fe438d81764e3c74f437f80b217b40768020867b21ac4e543298132052216fc3ab21f901f658486b916d5016616f807d00b2012458480bb035e2daa16fc07d00b228aa03ec32900b201242db85dd0bf221a441e807d133e1b3c16f8bb510c6331216fc0f705bd0ca602c85dd0b6e17e4024822790d642a4399420d9616205457d40598d0e0164113419181ae0bec86e833d0d85016643a88130f7e0e34343819100b200842f5882105ca17c43ae92510eaa1c8c1068329067b0a0c06b865686530ca41f083a321ce0f3c42e432995fa2cdc3a88b2e85532454585420f83960a0c06b82fb065243741bf820f05521aac081810721860c3418e8027141e0cf23dfc68700b22d023a1c103020e009a343c5b70bba17dc0c8838d0bba21a48529173024d0dfe0e5828301ae0dfa32fc863174119565a18e01151d064602c8191071a19544e9865f0f56202c54c8b4108262cd232fc3230bb6278232ac5dd0646177403e42278c8a0c8a0c8c0590be200843ae85eb05f60a0c147811b1b1224f43ab8de9123a195c113824f055e3d9c02a918f0c9619547218fc51f4a119c0c8438d926a01660108059071a194c343454d96522dac2a68b5e871b01641c685b70f7d0e363a18020848f0c0432f8247034a041c16d83c50719194e0e583010506035c32990c106521a840f08153043a041c269474386024f5a32fcd5723ce0e52329c0d7067d0b5639f8b87171901f6434886b214a1eac8b989d880b301f45b5807d15f2177403e8021060216dc329805928e217dc43587ab13b101662ee85b70cbe17dc43587ab170e2e344cf87d5135a0c5c1d2807905aa27cc02c46538042194c2db947118dd194e11786528cbf177452346538bba16dc2fb886b0f561cfc626459583120fa42ca44038c122c240c6d2910c1216dc771947110d62e2c0c68b94845f0e948ad407d804201f4180874310d221ac85287ab21524f949f8822f15162a742ee917326ca2a7a117c6f913324d8446385dd22e64d944ec407d8602456c20182830be21d0c434886b214a20d48548e0127e22af49b2833f1bd202c4069824f0ca6041c8c794bf028e01e403e84ff045e15ec2d6865f1a5217748b986ab0e362b0a3a1c5b70bee3b8c32246f7a6ee2052378caf9090b2ba43a88aa4878f16dc59a8b290736241c187870116be21e43fb419d99ba2d32054c09304e900860ce8bfd004216e40ce8cb8804306740108049078e17c428184850bda073436486f72156115c6e98d4728323a6c7da81e101521bc486d92671eba3e3414d839b171d1bde0248ca914ee2eb43c88ae0890b04545a58f2f14490f1e010819d07d62dcca2e80fb14e900860ce8bfd033a00841b5c5b919710086010819d06d632e46548b510bb617dc43590a910da1e8c9f887ab0be24cfc2f69167030a506462f8c35073616a40df88eb15c2020488686f9195e02c41e3813707f63e321e3c57b27a90dae1f5836b078e32aa1b5c3eb078e3b8ca3893d910d6316c0c290a90e560b8c9f88c30833b0dac242819d017630540d7c5b7035d0676242836b033a3644527448586d606740248b7c86d70674447836b01760ba42db945d281203c407c933f09090dae4478049178e240c2db85fb10d221ac43687f921521e8c3b889390bda115c8b39419030a25545dd8127272e1bfc1f3839b07621d0c39d8cad0dee0dac35986ad0cd21d8434749398b6e517458449038bf621ac3d591791549223e4478d911511223e0248a3c8e672a249f28a3c8d4b47bc0f04485a7de2d720d1c6cf0e6506760ce8021090a0c1c36481a30d4a17b499f91390202459c09b924d04c2270402781e08d4b0c1c343c5fb10d642a4217cb6b27ca2c220d1c021060e1b240ce81a30be227940e685ed267e44e40809167026e493413089c1085e1a92242c1a300421214343888f0bda4cfc080916708ae0ff4130809501a236c40f08149265a122413a488f80421a1c0ce81a30af62dac1fe85fb10d642a42db93e516be2c249f886ff01ae2ca43a181e10d563482399c83d05bd1a1e0ce81a3004217c42f58687039a4cfc08091670af61a962ea85730ada457c92c4687a142265232fca9909c62d7a242d3d700410cce5e9941d15610676010830906660674121c5b7137906760108333133e1b3c2db85dd0bf221ac8548869107a068c602849505be13b40788441090a06940ce8243072a1a1a121c72b133e00841218938890b45d4395899f05c608bc49c857b0b42147488481e512020e52199c021090a0c1c2ee85b70bf221a4852917106662ed2242c1a300424f5c2db85dd0bf221a4852917110d642a432f93e5090a42841f58b7301e21a9406b8687813204fa32fd47118c91216a388b90866721ac85493e519890c8666293e517690b061ef888e8347068c4ee4245937e240c77282bb1dc1068e2f885eb03460b042f5899f0eb2162466e8244858316242e88734848b072c2c485650ba2479c4459109284a) (q (ReplayFast.packedGroup 6 0x17bc0e6943725ae48bc89c8101080643e44a68d3108df37b405d4403a5ae0404364922f286e17bc0e68317074a514c9b283270fb234c46f6813715b2135430c86a71382152488342d5804217c456887be831b06bc008818d05a90cf60c7818b143d0636139818c86470bf442390fc831b16dc2ec85f710d642a40c6834308062daa0c6c5b70bb217dc43587ab031a2e1c4318af8831b2a940c68bc685ab06bc00880210be22b4442c832310d61eac85482d5067a2e1c9f28af2867b2a8c0c68bc085ab2a545c38b04845f05740ba816f037a06142d74227973a31fc3a88c8c835f089c008822f035e176432f8c90844f0084008822f191606be01085f108de00840d78a850b6e176411385f6835f0b5419e93ed071e16dc2ec85f710da1e8c43590a9085e0c840e3878d262a12541df815d25d207940f0850b0ba202c466681af17750cf62db85d90bee21ac854842f080e30544318b7c85ab008442c832310d642a43588cd0845f00442db8021045e17642fb886b0f5642a416a81a6845f224c19e822e85ab0b5439f88c713310d0e54593e5153508be5d88cc10c122b920d3c86b00ff42a43d5852b27e22af2008c01100fe069c117834314d9103e28484ac8687008406b8343078f48bc96b90f9042a07821a1c5b7108108be008807f034e16dc010822f14ba51c451081cd0bde48bc89c8d3f11ae351a117c305045e07340108343050604243fb81f6868708bc01085f10eba103a169d1331a4908be01085f103560b4c17d822f0bf621ac3ae898b0ca90b4e413822e834f00842f88ad1034d09ce01081fb8be22b420d3c1fb034d090e3eb923a834f00847b68243060617bc1d5821b04e6477457b86c3099202ee9308d2480ff00442db802100fe069c1a185d90bee21b43d182d314ba29440c79471017628842988a6a85a716dc1698c5728e22d021a1c1a7150a08bc169c0d7245e332c87c86a4845f16dc43c41a78b6e069c2ec85f710d61eac49a407f802201fc11786530a0e090e2db82d2845f08bc49d94370b6e17642fb886b0f5621a485282f904861e34a388ce3075e03c435080b103ba25c2117c021150a50dc42c86530b6e0c8c434886b214a1eac42691730e6501fe0088021045e01fc1e385b70be20d0c237c5ef119d0f1e2db85d90bee21b43d1878910ba035c1c781e102ba4c540de818f078e2cda117c021002201fc49d802100fe0c1c2db85d90bee21b43d1886b0f5617c41178243039a36c42f787c325ae48bc89c83fd066606141b9838f037a06fc1e5802d0c5636642ea846f0a573134a0e8af888df16dc2ec85f710d642a447386b30a4603c42db85d90bee21a441e89cf092a0ee4278844708861124367808b264e27a43be90df0a7a001c9228f9c848716dc2ec85f710d61eac494422f8b6e101c121407f8b6e2a1403f885d0a5501fe449886b0646176c61c8cc125222b92008c07f08de08bc53690c305f613140838010927b008496f446f88de01fc0108c8b062e17c441381cd1bfe23543ae8d3c90c342a43d590ea904f16dc5f58627880e2d02237c07f062e0e94430862703961e246c583cb050a11bc49e8a2a85c70c5c0e583cb050a37fc1d28d8b104e259c171807922a1189e03f88610c4e0e942db85d90bee21ac18b8a891296285249ec5b7080e2932430c07f0042189c54245078bde115c28346cb849e131418e90c080ff008403f86cb10c217c449c83a114a1153606980c708df0c9c917407f8d96008449e854d0b6e176403f43438bb217dc43590a90686101c237454d8b6e17642fb886d0f46035c6ab81e102ba4c540de8185245e153249ec5f1150a24e606b8d570b051b2e01089390d9624ee2db85d90bee21ac3d58a59283a14dc50b493592763092365c935127a30920c3c1c50a16464c3658165030d24f62db85d90bee21ac3d5893ba83a2b4a49cca85126a069e56781a7184524d618393d692532a6439f8b28923b19fc45844ad8ba207a4256854e86a30c5c1d3821b06a227149db490386ca0aac27448ef8bb223ae1f1881a86ab0f141aa452b98d251c45b240f3850203cc05041878a560edc0c3438d871a2a9a447c18f0e3e157243ccb3d28e2314a42ec0d726de167e0f0859f2272451c8b3484f96fa4f9460a46efa7ca2efa1acc21b0dde530c1ac47f7a406235a3dfccd115e218245df4733952a1cfc59346d58de6260a358d3e527e22e22203c3eb0f1901662ed893a8043101c02c802100921b5441085fb10ea204c35890f5079e2eb2358ca5f05da2e3a010c0210222016420386d50e462d442ee86b08e470f841f28b2c8dab065449a46b1925224546554407832a016463c41a5a4ea51c462741a387a216ec2ee83e50bee343c20393d8832b00840d18059022201242f68bad1952176c12384571972065465741a380b22d4402c81a3009206940e585dd19722eb42f585b91dc60f74403947110d632bc62f90a90a2a17444cf86b10b624cd4676424795c229dca078bac834b01640d241a3804201640d1865316a2177465c8bad0b720f74a388807024e091c65746b199724fc461a41a380420c0402c8b5123ae51c462f805916a2177401091d70bee21ac5708a47034630d20d2c5dd23ae17e4434886b214a45cc3588c5e8347475c1178f5b074a1eac0d1899f0faa518c91f81a5016200048e246b195c2) (ReplayFast.packedGroup 6 0x92e12587a88707297c05b8b8e86eb2ebc8348a7886972b8c29b8ab686870e5c4ae43338fc247e2162c6310ac10aa685385f2850f0e749d1424b90a24322107c8b1078a369a106cc072626293a0edc61f1499069e0b182c4832324cc1d68f32825717742ca40ed8ab20a442c040e9872e0dba041c2eb151101fe1258d0280af0e9c89d4011802216dc010808300ae01fc2f780e90bb217dc43588752152204c9f2869d07460fdc17690a9151217bc076884e81d30f3c2db80cd01da03a46608c110bb623aa074c0e90ea2300203fc5b700fe17642fb886910d64294854940b085d01fe1e785b710b2206c1f28b570ea22d9a02bc08300fe072c00883ed0b6e00842f881910bde04ac2ec85f710d221ac43a87f91026015c0d386c90eba2df4077923b0db203b414a85031bf637dc84285830b0e2ed42e8842d092a365c3c2933514dd069e0d38321172d069e85488350bb216dc39e83d30a6e201c81789c3122a2e4c3798b8117220ef40bb8495081e1e1202bc5b70bb217dc1f1886b0746245440d8057176e0edc1da8cdd092a48ac3c2412b819a2f045d883d30bb650dc095881a832316dc0c885d90bee21a443590a5106a42a4a05820d05522c2c58083af077a0efc403902f092a2c0c379878502ee103a0c8cbc1160a2164492408380fe072c00883ed004217c4041875d01de48ec33f89390a06160c0d38a0f07da17c43ae80ef247619fc0e58cdd03221b7414383a306ea412a0c8c5ef0506430436c8945063a0d2a041c083002216dc2ec85f710d24294a05886b21521fd403f83ed004217c43ae871303b624c410781910db249843a941db928633744bf408380fe00842f88939019901fe03f86f1002201fc01080830f7e16dc2ec85f710d61eac0ed815f0b6e17642fb886b0f5642a4434883d0bde2e1c2ec83ed0be21d745e38955176a1d5c81786f5092a1b3c15984ec810701fc00885b70042020c2ec85f710d221ac85287ab2152502c1a18b871611020e041885910c62494582432187c2167487a42d5862e086c1ab418d839a0a0c6f482fb0212430c0fb880305b501fe0108011031a16dc2ec85f710d24294a05887510260fb42f8875d00fe0c840e680ef247619fc199828311620b52199c01107da17c43ae8021031a16dc2ec85f710d621d44098869214a502c03f8321247603bc33f81cd0f564d1c871872d050e4714295432187da17c43ae89951536362438984131636430c59a407f87da17c43ae818d0b6e17642fb8869214a502c43a881310d61eac4e183b3039a03bc91d86cf0cfe0c841998283116216dc2ec85f710d642a49ff902f0f5621a441e807f2132513439f89cf02be12a44bd838309d90cce871833317c60a1ca2943b387da17c43ae85b70d8a24a459a8d89218624aa1c1c6f505650c862db83d311dd063606683ed0be206340e6875d24761c5c190828305f604240fb82db030a01e4115838311ae31a44798686864316dc19082e510410c8619085db198230041e9878e864317e44358321122a23fc5794321a1520f8c5578c11105e06be10d8336831b2bc40d18b6481072d9c0d18af2802306342f780210be2233c0418011023603ac2db81af0bb217d443587ab0d920c84a079179178d0e3687186dd0d0614fa190c4850719081e2f78dce835f046c0d741fb830e351a041c083002217c408d8930834f498439690e30dda43020c3c285238a34fa041c18d0bde00842f888cf031a073404190c1061a004408d85f10042140c17c82830b6e26ec2ec85f510da1e8c437879510d6212441a87ab10d217bc93d8187034e456c69382ad1aca235c91741a78b6e17640d385f4830f0be414187f9039a02e436b918122f20f5c0c389b9075e07ec8ad838f1a52349c65686ab1eba082425741fb9a9e3082041c18d0bde00842f888cf002206342db811b137617640fd8495040e0ebc1db83b1076a4ba42858083156216dc08d89bb0bb217d443487f9107a21ac0e689ed00fe2bb43678d4f1a4a25c43948725062e089c385895e8107046c4dd8207076e176424a85b7076a4ba4288850f07620ebc1d985f510d61eac43487f9230245e40ae83210106353c5f2833f84360e9497340838b6e17642fa886b106a02e48bb871b0c821eac8c0816122f21254437879510d220f443a89ed01f2280436886d31102028430a80830ed50c862db85d90bea0b5643587ab0a55081e2db811b137617642fa886d0ee221ac85487ab10d220f436b8ab113da03e457c890d00fe1b3c36886d30772081c3a487471a4a1acc37986f50e2e239443e822712e20e6c3478738844f086c1d292c683f72ba408d89bb0bb216dc2fa886b0f5645e4662418d8022046c0c681af168216dc2ec85f510d242949898c82835f0084066418d831a16dc08d8021019a17642fa886b215210bc2db85d90bea21ac8548869214a4c4c190418d831a046c01085f10a063ef42c18d57130a07ec0d7823d082d07ee2e8874f0e6906be08d8958831b063408d85f10a0606bc76989c90c3d06bea16811523b60cfa0c6c11b0b6e26ec2ec85f510d61eac43490a5132a1e3467183af01ee1b5c5744011802200840d7818d044e07ec2db85d90bee21ac3d582d517410ace224844705650b565c38ad2831b06bc008818d004217c456882d50bb2008420185b70bee21ac3d589d48807)))) (q (q (ReplayFast.packedGroup 6 0x141c17384ed1471141e2dc864319ba29ec276c5db122913566c983e314fe176c40d8cdd124d007e25a84d507c6007c4dd85d907a6519c40d401f99ce13541e9946707c60fd4408883b0c86519c9bc80cd0bda073401092d71a8e02ac8a0801f14f51356a3383e3142e29fc1e885db010645aa264c5ef03f707ec91744b585d62082257d3f3286245aa256c5bb1d61121636791f8825707341b9812b07950b361f282cc88bb0734077923b25ae117491743d58b8e18ca19cc7010e6e227c450885121522e7a0fac3eb03e9091e18783d51016091c3fa833888df245c16e42478e7a202440587ff21521d1204ac30901290816921861721e502566478c4919a60c141ce8205012a50dc17283f7101642a49d482470a5e3322123c3f7101642a43d588090e7a0f345e18c1315ea0f8c13f81c5216a091c85f420585fe0e741e68204853f0a7c4054137826e4b5a22ecded1c6502561848094838701cc8a581c2812b0c1493c845d0eba3f32047c095011e009a102cc13040a2da222ec3050d910d1e0a883468893034c6974447825e4b5a216d0f90e2105ee005817a85a71b741694205840a330a20bc96901a9102606a83b280b3058c0de808700b21e7a201c3b10ef10f5e0c4839b29350efe2f183b987c2221a1dad3470f610ece26d84dd086a1274013438387463d8a102cda104090c6e1e2831b11ed0aa6154917086ff490c3ac4375861a35f20cbc399032d081670683f307c62c5a0b4c50b02d1080e10182050ffd0d66285852c86971d9c004432b92ae3492190c7570eaa4d1c33f90e30e5a1594a0f424f849e0ad2139d42d2915091e19587fe834f07940b68524823b170c08e41a5862e0d5a0c6d127240a43da0b5cd010bce458c0e585cd223610243ef911927f9049e0d589f0823b0b9c1f18d6a81e70e0448540e78726021e0d3873e80b3163485c401180b2004401085f1023a138412380e7024e021c63d85fb10d221d43fc88130641021e2f88021023a138400880590182091c07381270b724de443a88131386299c2dc937910da1e8c43a88131386266c3b8886910a21fe40c781d30bb20c9438f839b1b5a260c37f855d0ac21ce41b781bf18ea166c288805d0cd2021c676816b01621e6c08b875f01e608d2073c011023a091c2f8802109c2030402c91d726f221a44358875214a1eac8548813031a4b5c9178d3f21f20014073834b034a17644e18a671592503c4cc90b504e62e621a5d1d718c2313c56093ff205e1be435586f319e60e0a123c0c10be2008456885f10042047427080c100b200448eb937910d621b43d587710696091c571837507560c0c1ac424780222b8400880c1023a17c401084e123ae4de443590a9216a1bcc4cc86ab0f5642fc0ae86f90162176467982468697475c9bc886b21521eac2ec8c611582297ca0786f9217e266485a8b8f051b02c40ae82738d561bcc67941a595c6104c63d418d834a0dfc1df85fd13862cb2095c46f0519047608e82730181047608d80590022008408e812b031a0e6c0c791d726f221d4409886d0ee21e8c43488510ff217640de81bf005a260c190871f18f6158439c836f0dfa0f5a0c6c01100b2475c08e8021018204ac1a5937910d642a43d585d918c2313c56093ff0746237c1de896f298206345c7434ba6f221a485285d9077e06941e98723103504ae62e8adf18ee0e6c1f083b911bd04767b680c1880603042f7811c8183008409580cd00b2004406083b318aa0ed20c1c1830b1a51c2095c059004204ac1a5922f1a7e105a05dc28d014a02ea20bd2d70bde0164010893d0ba20dae6cc8957017612821a5c059002200848eb811b06d617649bc886910d621b43fc88510f5642a43d1877106961cfc60c8c37031e36b438f839b130626640df816106de158439c863f07af11941dbc06911050dfe0c7818b1659030660c8b21018230da0d2c1a5167104ae0958059004206ac008842d0bb20ecc0c5893d0ba2074c9b781e50d92057479c88c7292225c2095c059002200848eb812b26f221ac3d5837f28e219b2095ccb518ba2b7c5a7812b18650dae65a88ab15bd0c8e917855925ae06641ca84b50c7506760e590c1063a240a02cc0590bde0edc08ec45712790166191811d076e004402c836b16722d4c1e9880703390dae008811d00b2008419183b706d63374658878d075e0f9463d880718e90dae65a892518ed0c8e0088b51002204741d283d706d621a485287eb07d617641918bfc86d70dac9bc43d780220084659411d876e0044010811d1966105c0108011076e32cc1eb811d885a0dac9bc886b215221a485285d907661e342038ce3075e03c408e8bff085f0ea4191411d8e9214dc463811d179910b665a8b4f106230ca20bc5b9251649d43878c3687670ecc590440380221a5a1dcc5db194d0ede0088ae123ae008400883b719664de42ec83b9197221ac85487ab1332100c63c83bd29822eb2207c37b245d100e18b821b10c10ee68eb8021002232cc9bc886b0f560ee21ebd37910d242945a8940b18f10efe5a9940b18f50ef61d18d8e876f008400883b7077a0e9418b91d726f221ac65c894b15c10ef68eb802100220edc9bc886b0f56475c1a583b98e7e30d21dbd1d7196a2b7c65392910bb617dc22e8c3286b31b541ac418387d21c7c0c143b58a6e31821d9c53716a5) (ReplayFast.packedGroup 6 0x47e5a082e7161101fe066804900fd03061e983e50bba16e42fb871511be1c9c43540a597a6007c06080a500222c649f3811e814b00440528b19023f30542dc8ee328e221ac5f18317074a252c55840a5814a26ec67d8df90bb2047c0ae85f710d221ac85288492152060c67f8195023e1e341d781dd0de60b8a0eed0cb0e8e30320cacbe506b22f720c1cb1b06b22c4a052cb190bba17c40ca8177014a13840c5818317c623f437981dd0b72293c0f78c0683bb17742fb878d10d60ebc85487471829060e0c58182814b2c6405288a917c5065658c85dd0be2047ca3885f717c621a485280a509c21fac1d78195100e302a0cac5f1041a1382052c1cb238a267c05290fe823f16e42da8c0c8183007c08f801127ce2fac0608b18823f17c403f8049051e1d7489192df0a46004425184271f4a086410d8f668183068c558407f8be201fa00fc0c1003e047c5e98f6d17d5047e0608bd3023e030400885f1032a13842ec852d03ba07ec2dc937910d221ac43688510f56212485487a30ee2089c37c90bf13320a3485a42278bde07341678aad055a089c55542cf8a160d64447815d067e2aaa0fdc5d90bde07342f88ab30b762254434886b10da214442487a30ee207ec1568be5044f0c5c1138dff0e160e3446842ad8b9e223c6d689830a120574379820f840e16c20fdcc0d0a7a462c6d686f3044e2f920eeca4d0be213842ec8c150b722ac49bc9497281e21ac4628b76832b01242928a4d0bf621ac3d58ab1282e2df208fc0c1003e2faa060c11f0182047c10781dd25ae48bc0c293e70bde0b3c18382d3157a0ff41c781010be2313462381fb112a345c2e782ad10d605741da83270f5642a419b8435032a196c2a742d381b60c1c96b81010bde50641ae8db12642024c10e86c1029209d427c86fa859f07749f3811f157a0b3c1ab42ad8b9e48bc2f7842d1b320ab424d82d30c46347a1abc5bb0be23134623937903f621ac1b384f90b0d0b3e08f81dd27ce2af4917818525ae0404a0c835d0b7630ec6268c1f1716176c1cd85f71a2e141c435815d0b9e145421a90a90c1e153a156c5ef0b9e081c6cc42a7971630d49f28c4c8487356c69241dd83ba047c112c2251376090c43590a90f56313400880490be22af485f86f9133242d40ae80b10d561bcc461850684874de444a85b9157d089684e80c083bb047c52c8225023e0772112c5ef023e1e1c060420f823e007c61241fb957a083c62641dd98762af43c88b8a830f47d4a45412b88164b64692411f803e061c7b6812b023e17c43ae8242823f4b5c08085ef039a0084344862f0a220d74183822508920ab436083c5023e34949a381dd228205e425c82a706ad07762f8870d06ae01040a484f90b1104ae7b681dd0256004491792d70be21d7407782cf040a066426a9122825707740fd92d7020217bc89c812a83bb3db41c480210b5217c40ee875d059d07764c68ad3077a2e6c62881dd18f90b3e2f781cd01de48ec167840c877b2e842ed85f710d61eac1a08c8483f72b4c0fd8c9086cf173c3d590a9217e1be485a899902ba02c437986ab09ba081e2d5820683f7320c1de8c8483bb0e6c0ee41958df2266405888ba830f061c2f781cd032a01240fd42078b9e23042a741958a5a17bc0e692d7245e081c6a391c5015634fc0ca9141271a0d9c0e68207238a17bc6e9922f0a9214fc1fd8d271d0e08142b98d248a93282c51d910d147d14fea338a3d14c62a2450a8a7d04fe0f741f3873d038a176c2fb88691bde21aa1b3c53f06ce33143c88af886cf14fc174836709c61e4465d43678a7e0f7413f897106ce2bb229fcaa5178e44345dd452d8bde073496b852d245e44e4103939f238a06b20c3c5ef039a17c49178d47030e01fe03f92008487073412180ee830f01240c3436787ce1cf41cd88071bbe4e5c2cc8717115a22e44028d250fc20d9c67a452d832a14962e981e50f1644220eec3db0682526c3d5818510d6459c2eb916482a323f46cc401f83ba2f4c0ee80c10a4a17bc0ee801f07da07342f88abd1e1214bc2e9922f0eba14b40a880ef247619fc9a38ca30db914b61f685f10eba14b2292c1dd0a4a30ea25ac399096914b61f689768a0f30ec1de8c40841f311ca4b8c4083bb007c107801127ce2ac429683d107da17c43ae81dd0a0e21ac3d590a9213214f43a08c0a83bb03bc91d867f0bde16ec0e685cf21c6490c28386a3283e21ac3d581dd016214cc26f453d82ca3032296c3890bda0fb40e685f10eba03bc167852d221a302a296cc0d17ca0f844fc45078b7617dc44a85db1801083e00f80110a0e14b410744af862e369a107d3e707da17c43ae80ef247619fc0e6820f07c6143c25789150bb22bc2296c3ed0a2317c43ae86888a0f14b41f185070a2114b61e883e3071214442ed89a528d904ae191832d0bde44e491790f912b64b5c66e862902562fa2295c093029114961f185db0a2316ec47f42cfa282126c16744af95e61764257852f15f1143e1738aa48a0f176443d44ed85ce2f1a26ac4f9020a18ec06a886487130e9c1c443bd8bb619c200fc01f17a60ef41f6807f104112d638f90ac803f007c25a8a5b07a616e41f1879314a913262dc85bb157d0ef602481cd0991007e25a801f09aa012406685d907c6245402480cd0bb2004467d892701060ef226ac4d507c6)) (q (ReplayFast.packedGroup 6 0xb440e690c10bde48bc89c837322b500861688021076600440ee81ee876700c40108a5885a3008414485b90062007c59485dd1dc651c443483b3183d07be0188c3b157a50445c54021804200440e481dda5ae174c2d9922e839310241fd4021839226ec29b801f0392004401089bb201e077454d85fb1bf2038c436815d0f4636b459b80a599aa02920eed00f0022062c84e81ef15d5008601089ba8393072416883c503ba2daa1e2c1d303ba177400f8cc519d217ec1f4886912e20ece852842e85a3101c54441c9876603ee9488428814b0a0c17c897925a60b42010c5371511007e01083c50392007c052801127ce132459483eb01f507261e2841f081a00449f381c8885320c454c441fa522103600883c508174f9c1fdcaf9117e33121e2c3fb003e0f14204cd7327e10f1600883fb0bde1e1c204840b13760f12205c01107f617bc3c3801f201e2be2204ca8907f6007c0088537019a14941fc43fb87f602940108c4d0b722964a2e8b2887f70fec0eed3f1116e20ec77181dc880f20c451543fb982a2dac54483eb19d233121fcd29114290ece5e38af916d62364544439187220eca1e2caf9178e33143c88c14877b01b40d443b3879a49ca1d8c3a100b10e36894935d0fa10df630b929286cf4af4894835980ee04fa0e4c1c915d10d5e2ec91650b6a1c0c95193f881f72dcc07d8c3a867f30942098c1e865b173c1d9431b8b9e1022183c5df270d0bee1f283ee85d316fc1ac42e38b7e4f2209ec70102790b662e0918a8307034c0c14021864a008211cc2d904710b4e0e7891a83df17640f742cf8a1a3d72158c7010ded0a260188c4c84bb0574970423f8e063332104c5dd059e17da0fdc6b91921068e8218297202105e63088bba82e34d1c7c7415b8a1e2ac208fc6ab00060dc208ac53306e101466f482fb01b6014496990c080a30a0c17d80db0206060c158865702f2009a018c011022a0c9401082ff03463ef401881a30412448c2f88115064a00842c485150b9e362408182b7026a04e476e8ea3013a023408f814b02b605c489885730ada3c447d88709093612dc01992950a9e3de4385823f041500c60d18fbd064a008408a81a30412448c2f885890062041c72185cf0a463624081811b0946047c0ad91310ada3ec425b805d1f4a118c20f40319c86173c2918d8903f6051c09f8fcd0976131c8a0856d264a3e942b58f3f1f6200c4320803508c601442114209822a068c27c8fbc82070a24081849d019202ba0bcc1070635047e06a8027086a05e4049943a822b068c08a832500420fe42138fa508be3624291811f05a60ba4171823b1c260e9c9ac872904123d9c111891704b90ba6192802107f2117c291811f04123d9c11182e30476384c1d3935906fa1ca423742e3819a06ac79f82d7831e062c59a42d38af60fe208ac3250042068c96f92510bd61b643aa84c307f210a47d292df0aa2128c2f8856f1f621a4c1118fc51ece199c01e81151f790b3e640886a851b16849e242118442084212ec32504123d9c12f825d21b6390c1468f96844f3d5482581b51e49047e192802103464b5c08f8551044d0ab634886930415089e0e6822701dd0a360dc8f10844f48ec16b86db1161068e2f881a30eb907ee0a384cd027d047e08f81a3864a37d4010418385f60a0c6a4407b80f604aa08fc11f064a50dc010411f8a22033208ac505091211f422f848b1f8a3e947218961245237f2087c32d03c10086010810f014a007c08a83eb0f6a1faa08ac11516d616e49bc811f062e21ac1d2894b002242a40c18cfb1531060e54c83170b7247b437994651611047e2a881ab0306004467d8551035616e49bc886d0ee21e8c43590a90f5621a442887f90bb22cd454c818f0736047c37c81bf02460f9c0c7839b0e3e353c6d681bf0ac21ce41d8802d12821d2208fc18f0736047a0c1ccdd161216e49bc886b21521eac59a8a99104a063c1cd94c1023f3cfc79983fb1e61043e01080a5003e047c1468183021e101c0d18de4821f0f8c113937910ea204c0fd8a9916d60b94087428d8306263c3134183a13a004208fc021014a007c0c1811f0b7216ec113898f154e13b41f594452815047e203811e8307060c66e83eb0fd642944348809080e36dc2dc8c870d3a2ef20c1c11f19ba060a08fc11f26f221d44098ddb168104562a892de8043007c052802116ca004408a85bb07d62dcc07d8cbe822b03349f38af080ff1824584402180fe0ab408a80a500424f9c14683eb059e03ec2dc93d9030a1f5448f42cf8b723b2a146c28d0b762be2146c3eb27b22dcca38818501f61f546324115814a007c08a419585d247e208ac195059e17c408a828d0af642ca167c2cf032b16e41f5819516e50b3e1f585dd051a07cc852886922ca3332156c07f003e3db402482ad161228ac54c94cb282d0ab60248b0919ba2dac5ad83dd0bb6201c5af410f87a621ac43a8b6d021d0a3607d80f514fd089e2dc85bb153508360a293ab029107ee1f183f522de1b7a0cac61f01f629f20c1c5b90b6a2d82060c0db056901fe05281fb00fe06540c183eb0bba08342dd84ad1b9a0b9c07d8cc501822ed2106c91515f1060e0528c910b720fac0c141fb803e2d9400f807f032a17c43ae8b4115322dac8ba8b350826204441d81dd8c8a25d20cad3e70021060e5b980fb1905) (q (ReplayFast.packedGroup 6 0x47ec2f4916728324e0427d808f0b0907be6ef8403113d077e0c48391136e20242cb91f6836f0e9c478419fa8f62ef20b8c15d05c504461ed81df054104260e682cb1fb60aaa05dc2fd0176037a065c617246d02ee17e8c1505fa0c24526830316fa1d6c0b5938d156206543808dd880fb01f45a8404d954a4e3c570403f8b164ef2018c0cb017600c42f691670336115c89c933f0a4a506421081cb08921b2408481110b5218ec1ca8011007e07840a4804d09fe05c422f8d5108de1b347f39029211e39fc8a49008821302ec06dc42101f5032e06d80310bda459c06581e108ae1494a0c830307fa07e499683651212354413a40db806217b48b380cb03c2066c89c803f0782134a05dc0310bda459c06d80bb0196078408d819b22724cfc21091f50056134a06dc0310bda459c05d80cb02361494210890f05f2140c01f9374817700c4210852508921b2408d85031f6900fe020803f03c100c605d8109006248bc69f8e06806304240cf8283036e037406d862d11f20aac018419f8212067c0dbc59f2211067e0db8047033e05b4235419f833e06de08480bb03ca06dc2e9879c833f011c29891ef245d0426917810925ad055e7c88e3f03723c2a084c19f052210842c140bb884202ec076858281774b5c1e3885d02120344062863b0176036e0e5815681a70e8c06740678796253403380d31a6d030606d84db265203020cacc4d003307bc0ca8b290032108455e401983a607bc10e8c2500323104366817f0dfe05943ad8f2c80330a8c0ca8b29064e006442990a9054e10440f74019832a2ca4151801922020c9a151c1ef00431c5c680401983de06545949493054606642bf8c2d23f601cc2e38409188e22cc3d689990d560c6c52c906901122e2c010818718760e3400c42a383de065459485e90b9247eca49807303a610246238c1f085a06b46cc871f073614649f486f321d212dc3ef421d8b8e0f7c2048c47032a2ca40e683ed07464434620821d183e0eb419f83e10a72063c38f8809101a517c86a86f31a2e1a1c6b487f90f4602c4355815d04561a2c6a781bf061a020413c8277054622bc58388c6843b443462081951652102462383a30b8e07bc2f4897b245e4b5c89c8185033203c468b815f043a2024405880d107a1eac85487a3289a266485a86ab0dea0cdc52c8c3b0bbe0c6c61a84a9056613ba18dc4fb06350cde1d181ef195a15fc616421d832a2ca49178199030a443462083a30b8e0f7c0f783f307ee0f8c1728bd3270211ac52c89b5171608742bf8337185a1e84656440983de1024291840b08fa2af40bf81650d9a1bfc796447d832a2ca421081ee8817065459481ef0eb630942058c412832264460f440b8af207ba0cac195081510361e88dba832b103452c937f03dd025607a83eb20d2372c0ca401180220252237c011187d1126008927880570044015442f8022442a215c011199d10a60088cb6883f0044664440d802231248b186cf189a34043ad840d17161046181937c881b30ec008840d157a171c83487af10721ea441e90a51892179c07b90951a26307c61a872b0b96311c30684f309ee30b2206c011189205ac205cc25189a0f941d18efd188200446248c4d07a636ec2bc8c46881315e46204327802231242bc8c47292615fc0c28c3b060e30b2188c10b064d090610f8490820f041c9a882f707f5087e2bf9336833b390c0d98f10820f041c14181cb22a6035c17b935109d20c440ce91d5043e01d43258240880f161c0c9c5e7032618321fcc3f914b104b6051812d2631041e17b935109d208ec1418407020e1b2a203c0a31aca4cc48ed931908220874946864b04e90fee14193b321b90f1679b94ab1f4d023e080807b039a0ed40cc83270a42023c26a842b0b621a7c15643b38bc2062c4ef89db0e6222921abc3d10a96465a1a2c01115e90c0603b92d885a32bb425a897085830b0459286ff16550b0638089ae854b131c99e429d97e22f2c5eb82e317e9020e0418a4e840f081c5e2422587c20892144c5c31ed5091e0088bc2845f0044669422587b20fc43cb8591048d08260088b68840f45fc17441ef802231220eec011054907260088c6a81f7004454340e185d60f8c6a18d0681bf004460940cf8022323a018c079297d00860e6828312f20f2c07080cf063a0aac4d98026802300c4008401f8436335435f91c28023004406f801f004250dc5944021802230ec2ed8021124a313206fc0210022296406f80110449037e4648b8a804300440108c2480a70bb4584404995020bb45dd4011881200441d08325004224fa008c1c90022012407d80cd06ae33340088049039203ec20685f10042378c06685ef07421d7407786d90db617ec38b85d90022174c0e585f110d221b442887a30ee208bc39b8df90de6081c2d883450a121464219855d030a161c2d780df132e2c1c14e805281f717c4297858280930124052cb6b0e1e3342024cc910043007c0108011286e4f9c07d80db00a2029402484c9165251c460f40fb80420044024803127ce132407d8031004200449f3801f286e0c042f88b29157a2e2c16085dd1dc6082427191b710d6057462086f30f5642a42e794630e9202c4355829b160e268c45784270a6612dc4d5888b0b0d03ee14480498042004400f93e7286e03ec010840b002100860108049003e) (ReplayFast.packedGroup 6 0x2d42075ccaf132232e205bccb9016e10a48868579195d02de05b8cb3081a2d4421485e70746066c0108cb92522171c0ca89b5175a03ac3ac871727d21bcc0778c5f24c2356c1f0818f0d86517c68b80b102ba33ca077c1cd07a2066c01090c305aa2ff40ae947f133903ae6598cb9252206543a580eb030a063c4968c5e81d70e8c659819b004232e42e389b5175a4a440ca840d16a2073468b815d006a1c7c62f82d521861bcc5fe83e3134102de659840d16a207341d1819b004203bc91d867f0e2e02dc02c81951972171c68b93e9136a05743798bad1162086c4a940b7881a2d4491d80ef0cfe10a40e685e7030a063c0fe8c5f016e32e494884af032902de0e9819b00420fb45d680eb259602dc47a419b8852066c1e882ab195e15e465982a708520aac65783a30afe324c2bc8cb303360f449c0922f17fa32a465c818507c6110c94883f3032a202442883070e3e07e462f42ab8336465c3d988b90e8232e20cdc11b07da10a457093bb175a036c1d18cb30afa15e46578cb90e8222e440985f303361adc5a842a79b762d42150c209221a4a445af81950af215fc5b28b5b168e0e8c2a885df088607e459a82d708261c7c16241f9874e3e2ca558cd7227507a608d80da82b7046c06d840d007f07a40ad803f16be2a648cb81650f5a212c1748b6a807f056c08d9381007e2bb460583a307a20f8c9178cbb199a06142ef90e51342345c86a83f3032a1bcc37e815d02c2202440687f910a21e8c0df81f918ce1c7c1b78d69060e0edc2b041f985aa51ec2e5808e807f046c01f852903f107a60ad8345083e0f441178179a72e1bfc459884b05b1056e08d80ed83a6036e01f80db041227fc11740db807e008406d93bb0b9a4f9c0f2911b02ba02c41c18b0916d601f45a885c327ca22d441c84b116b503a6a0f84a081b72a641d1940b010f42944048086817b06540b38aec810f1adc57c403f804200fc0438551017a333457c80ed01b502f61d1803f2702021c91780e9033202f42e693bb01da023c6058179195d02f6917818525ae03c42f4913907a607345768ae9017a17242ef815b0b6214242ad885301f642a42c784950e9207a4570415b95d2177c917818525ae03c42f49139092603ec2ad85610b1a1c5c69286cf12ae13d418d8577107d03ee42b877309dd03a601f922f030a4b5c07883d3074617a49c080870aa225c438f80db05a22ac457480bd0b92177c2b08d9910ae216c249877310261ff427a91a9057603a206dd22f21f2129c96b81010bd21734784836a817b2ba457684430afe2b6a01fc0870aa20fb41a2841f01a61d7466e80ed045e06544b883ad0e0200fa043c3ed010e034c3ae822f24761c5c8564087a702021c06d8323032a0e7405e40db95620f8c1d18af90b7e1bfc3a086250f2e22cc0ca815b10960d4205ed4930332148c2a885e927020ed429091fb0c7615640e685cd27760c8c1ca808f0b62065436691b30d92255c381804f1a4a0dec3128fc91d7240d42558cb8810f15444b884b50bd24e0429192d7245e44e408090f915f2305423b85cd2776069c27691b3032a1b3422381670e063c52010c0211511016602c858b010d00fe38f90511896413a010c0bd007e2a041538a6d07a6008451583a31be6377a01fc0fb004228ac2bc857f150a29c42ba803f1f6102f61538a6d004228ac96b922f030a036c53182ab14ee0acc0ca82a1150a1c7c25a8a8119ba28542e182a714da0e641f083d3004228ac0e690e70a7218244c990d510121bf437a8a3d017a02d435687f906de0db41868313218208b452642a1854e29b41cc83e101f63bf415042b394ee170c0c282a714da008451581cd01f6241c40a8a81115a17243fc93cb10be2a1438b85150656222a155c2a714da036c5318399004228ac91781850556065438082b3150a1c7c19c858b0fdd0ace07d80db14c60aac0ca890705410aae1538a6d01b6298c1cc83e10566008451582a7245e4b5c03982f1142a29b406d8a63030a03ec2bf8a7114fa104c40488510af22a1438f830681b7008451582a7245e061496b8a6d01f60e8c06d86f30e021bfc0ca8a81105a28542e38d1702ba0b5451e860914ee0aac35593ff1c06435445980b107c61e8c52681bf0622020421a943a855703ec0108a2b245e06642f481cd055620ac9bd804b0c161aa2155c021145648bc96b807301f6182c19640db8556285401080db14550aae1538a6d0746074c9f483f913421c5c1f18e1314990a9e07d875b054e065438083a1004228ac0188a1502c6171c15593c314c50aae0108a2b01f6524c680837b080100fe2218a7c80430aac5448021150a062c1718a6d073a00fa171c021150a062c2f082ab01f605ac6808a150e2e0ec2010c0fb05c629b4010816b1429008617e8a6303120fa41718a6d15120aac07d85c700420c7a17ec0fb05c629b417cc75b22e90b8e07d8a890556169415042c9831200fe38083d30d6e258c01f880a85673bf454042ab832a0aac1538a6c85572a241f280fb07a60e8c6dd8efd05422a12153c0fb05471d6c9c642a18af22a0214ec3a323410a4609a92d6843b1f9416441e98d560c6a0cdc5e9270250646d892d702020d74917819b0aea44e42e685a9072a24cc1d681e902ba013c020829d1cb638142288695026e186432589370acd07e61e88d5e811f))))) (q (q (q (ReplayFast.packedGroup 6 0x6140c594931691065e008875b064a07bc0b8817f0022065c78841a18f6622e40b890d715b505f63ad801082e3044c638811d82d60042089c1a117e632941f68011023a06bc0b881a1099e044c305817d0396179c2e593850b4e374c26c411387da04740d781a1099e044c0b841af83422fcc1f18adb023a06841f684cf14e2082465285c71a3235d477f8d810556202c5d386f30d5605743d586f9016233ca0b8c171035e2b6c0088421168d05c60b8811d004106be08e8021035e31640d08059158e1ebc3d9883911721e645fa8bef21ae2f2c0ef8d1316e106be1e883e1073206bc1cc83e10342288c5f641af85d60fbc40587ab158e016208ec1af219e07740d081ed194a0fd4405880d0f462fcc4d88ba7023a0164116817d968e05f464c422d8746004413f90a90f561cf4a4993e723f6061456d80f11a2e0a1c0df81c50df2266485a8dd10066057c1e180b30d5e1ad437a805b045a0d2a117c3a306ad07b60d083e317e506be00893bb15ba2b6c18281dd03422fcc65283e304120fd40d7880a83bb0b940d08bf305ce2e9c00893bb15b60f440d08bf307c6329410481df0436238c62c41a183da07741e78dbb194a0e8c00881ed07ca3bf40d041ed968e07b456d820f884200420f6c01103ba4e040108ca50b8e0e8c4da41dd83da07740b88b46841332948728c2c83df15e400841ed83da2e9c00893bb004107b60f6880b03ba2d1c14e8ada83db2b6c0ee80110f5607b45398ba916920144617927f193a1c3c2bc8ca083db07742e38021174e2d1c0288f6b185907760e682b703da2b6c5d381ef03ba2b6c62c8413101642a440487f907c2004465293951f8e06841868d4e83df4a4465241ed802218e45d341df874e20a20eecba7032a430c5f941c98aca16120d0cc9f0af2326a0cbc15d270a132a0b8c3e50236004465283a31dfa27fc64d85790199042608482cb28a643e2082c39b0dfe07bc39b40d585fe035207ac5cb09f61f7a076c5e9039a172c3ad8a970641037e2bc843881af074c26590bf185d02be4c183751a9d019e11f819480a3060c6f4874305060c1416d8051015e08f42628066819f48bc03992d6818750dc6d840ad815a0f2a05dc5ed020a0682015c1d302c623b2008c0110392035c104818907d2071c061802b07260c3c117873d07b2033c3ff81ed04fa037c05d92d0819f00ac00881c9045e0f6438080cf068a0e4c18787f3115a0cec40a825d01e9033e067802a81af00ac0618031068a033e0b1801103920e4c18782bf045d030e06180df03ba0084a1b822f0056033c00881c907260b2410440c38186033c06b82eb004208bc00881c907c200ac1c990e502e1035e06180110392033c1f0802b07260774010822f07aa05c2061c0cf002207240158247072617cc40487e1019e00440e4802b048e0b9c0ef82090bde0f840618d0523f1030e36788d480570654061802b1eda0082061c19501da10ac0158021045e033c1e9801103920e5c1f0873d01ae0d140e285c70eba43d486a89a128be202c35586f301621eac06190bf048e057414c829307860c341248f8881af00440e480cf072e0f840158021045e065c06b8ced1dfa107a0cbc02b004216a4104822f019e0f4c00881c9132243d41dc841f1016162c7b890a908924ffa076c1950056033c0768195045e033c1e980110392063c2a8839707c20d142e3949b083e065c3ae90d51342517c1048d170d561bcc05881cd11aa17bc91d815d19e619fc39684490a2e173c1074171868a08bc00881c901ae332c0f08171083d03d62e1805880330e840ca4011845e004406783d30eba034c7cb801904124fd48ba842a8033103c91d4011845e004400c802b26ca0c240104011845e0c941d09291068a00c410483a907fa02ec00882b7004203d46ea41038eb64e2206ac10319ca0354295802685bf13ec2a284da847f1c0411f42d58a36147c0d442d18cde4a8205ec19502c602f2162d12525dd0ace302856c85570f44762899c853f0f8c13f829f0be50a9e27c8328852b0e9c45e4285843e2ba2121c295070d087e49583d107de202440590a50f56465c5af8c0b22e232ea0cdc47b257904a63f48242821715141a340ef9e7238fc0d98f0a81d7443464840e7843e44da070c873256e027a063c63b215d02be14280c7015e127c474409595a607a45784059812a01640ca40b78d8e432204ac0b718f210bc9c64059816e31e42148095292606140b58ae11972171c02c80e718bd016605b8c7908520254a49818502d62b84680871705f232cc1d08058812b10a405b8c7902d62b84680871719722d4404a8195250a1ea43fc8d2318be0be465985e103160ec204ac429016e31e404a937f0041025605b8c79085e025416f8bfc812b2d4407080f5085202dc63c8d010e2e179c21787570d9e02543f88c5e81c302dc63c842f05ca101204ac429016e31e40b58ae11972171c2f3842f0eae1b3c04a8bad06063d6a05bc4290336008405b8ae101d632cc0778bfd074610845a880e107a632e2077c429016e2b8465c83d301d632cc2e6819b0042271c1d18dbb16a218e491792d718062eb40c280f1021632a4176834f0bbe0fdc0ca83391016203c40687010e321c7485487950ee21cec8ce81290c6e1a3c357876081d710a42bc80eb18be0e8c6578cb90b4a3bf40ca83e50712) (ReplayFast.packedGroup 6 0x43e44e08129087d001609b803f021e0c1402c8447000a15648948e9b017e2ed41958bbe800b48bc08790f9017600140ca8019005502ee69f90f9088e00fc00885e904d609a40a089a7024e161421d85c906ae3662002cd3f21f2111c01f80110bd216142e480bb0282269c0028d990b46150c38586fb024d02ee00885e90266097c046848f0361023e087803f00b202fc2e2943706120b945f58c85069e09fc088403f843a00442f484fb021e50dc184830505ca023c01f857d017615e401192d7245e111c44e80f1030a15cc3ac86cf0fd2081437d84db265209dc1c780fb1922315c5f58c85178a0f9c3f140fb87b650dc25283f5124220241998c0a807f00fc047810f043a0f6c00885e909f6172ca1b8309060a0b9406792d7245e111c03d80f104a2061426d84dd0f02124c2c2831b029605e41c780fb094a0fd440687a3037a06fc19380b303aa0f6c1fa880d0f4606fc04281bd02c22024428830f0212318c0b883c4861f0f6c1fa88090fc2303c4f78cbf19a20dd48fc87691dfe1bf437a82470da22002084c71f1ad20a1c08440fb98ae322c64181710e3e177c07d810882f300442f4803f011e50dc27d830504a2111c26d87810b0a150ca1a403f811e043c10e83db002207ac18482e50afe05e425283f510161eac8cb803f198d05e66488c8502f2322a128c8e101961cb41bf408f802213ec2e59419033247ec099810109ce09442bf808e84a317a41c68585086a2154093419986d6066210ec011021e074ca1b8309060a0b945d08b7d27e60f8c9178bb5030a2f1c117830f17761aac2bc857f177e06640b883391729043e182810f041e2a920ccc5e90ab2459c2c281990635043e008821d0afe15f4184801125ae040409b8447245e008c067830500f602542e6810f2366234c00c9147024e023c13586c906da016210ec447245e008c09b801104a20e2436792d701e250dc18482e515a60e8c1e78ab104fe0f8c10e4389802204dc223922f00460c24692871704a202545698af9074615e48568aec84a315d496b8101019e17a408782512366234c2c281270ae6159c70287590d4652021bac3d107c60e8c1f88d6910121c5c3f084850eb10dc61438e3a86db384475b436b8bd247ec8b3819909a90d5e30c843309410d4602784a6869f0c2418281fb974207ec02c42d185a21d5206fc46d01be116a196c32d1c750c560b2816715190a4e57781630407310c0b28abe838b41ac81d8f4e80bf4cf44658148803736e48d0400980be07541f9880b1012071439e90d51342080c31f86f500361da40048885062a144c3ff87850d360a4c25486bc869705c40844225811206fa095c701044901ee03d87d102550d1e80b901b04fa39621a2cfa71f3609747d9433f9cf609f4839433b8e020e7c7af83f6838713ec0e1814686730e6438f91a90c62042200fc2831aba007a19bc64b024d0836953820c8647417c838827d1cf1029e0538322865b3ecc1518f9a86530ca471b8e3d04ba38e2195c1711f4d0ca61948f9d04fa3ea2194c28705463e62193ce99050e3a72191c4bb09410c8627b8010863f15f400843138c160042188d2bd134e051a187c5c71b01075e1e881d6860f059417442fd87be0f74552411182ca0442171c3cf05990b4648e87568597179c008408b88be022a164c45f08450afe22f844c8557117c22540d788d2035a151c46701ad0a7620e80d6810b021406b428788ca035a13ec46301ad097623080d68497111406b42478d1a035a11cc2f70471030618280c080c30184168423f95e242fc668417b802e05ea116c6030e2106c66ac92e7215606c2104c47f15a506ee0dd85b08113022406b41ed8b960042091d0110246397a0eec093011a009a0d4c06d23f606a20ecc74305c106be0558144803b007400b81188327171425981d8821b035c0868fa482e3110c06b412382463ada0a8c3712421049e248892301ad044e20d80d6821315842c9855e81db092c8c940d7822631c400881930af200440c985c901ae47eca4985e901da05c456d81af194a42fc0ae81a1024e05442d3810926f905460e6853502a1049e0ca817115b603b409341af994a03b40d0817115b600848bc8c9283434dfc008419381da05c456d8ca5128e326a06bc0ed02e22b6c06b8127a50a329206bc1270022035c9bf8a5281af049c0b88adb01da004406b85791856309c0c985e1002203dc98987bb0ee634048b187170d9e45842cd84f081eb03d40084127824e064c0b88adb01da329485f815d0022068462c8317074a36fc68041a187d205c456d80ed194a42fc0ae8011128e06241cd8d010e2e06848b987b90ff60db418683ab1b7d06862f18c94824f049c0cbc17d21a5049e00881970eb631640c98579024e03320cbc75b271249c20c9c01101da05c456d8b49250a0a8c58f40ed80221d6c0768b4703261ea485281a1032e4e2406693130041065e3d490a50bc645cc62c9171032e434c5e541a1832e1ea48528c27192e33fc8698c58832700442bc80ed032e1eb43d181a1185e434c2008c59071e064a0d0cc9b02e243ec56d419382e22b6c5a48c9d0312510a076c1970f520044a498d0101da15cc3ad819326fe1402076d1630d9e340438b875b23f603c4a49818501ea15cc0669233184e434c0764197832e1eb43d181a1002205c456d8ca113ae)) (q (ReplayFast.packedGroup 6 0x2d44d484a30a02185c2e68d65224e03ec34984a300a21404137861704d626a46b291270ca23d7414781430f82045c12c864b01ab032c03a87e88197032c7348e4f25e239d2065c27d021219ac7fb40b58ca2128c2808f5d0226192c30b80b5094614040898deb0196035414b80fb9cae09f480c40d5894637ac2808bb5033e15e40668171011239a2065d205224e053c6f040b5a03a39cc03f9469240a449c2bc8ef3029e04841678a3a814b185c0c6407fa0d609f473940679c7609f47d3405180224dfc008869302260e3c3458051074e065403380b5019615e403f80a481972d7c1448ccc816b324403fc5c30561019e2f386190c2e52046844051816a1a4c137864f0c2e186c03380cb0e5a00449a680511916315c38f860b06450146a1b8011071e01440048af119a21d3406a4051a86e0e3c0f483d100a24fd45b5405187a250dc1c783ad27ea014403f40cb80ce50dc0088693022615e46428c6716be33341e983bf1975019e05a864d0c9e1a4c137829d0226032c07086511eba00441c786170c3618d403385790e5a0eb4191832519ba1b8410b80950f8e226438380fb19161c7c62b40fb81aa129449540d5a1aa12ac4c94067990a319c60583e1002209ac1c786510c96193466680670c222eec9dd89a927362bb4058815d03ad032e008860b0fd2031e30e8010817f3f8413e8e4a816b00443498113053a128c135826f071e194430c8617016a12ac065937f225e11548968015002e002c2bc84a1018e32145af83e501aa02fc3058d9f294103563058dc12941032e9028146817f004408d8297294e2eec3e293bb0fda2bb44c982f4816b128c3258d7f0d26004430c8617016a44bc22a80150942528205ac26b031902ce05e80671e51023e3058344801310840b585cd26de00146458bbf19a200240ca93e719ba446c0f28173022205b402c86c90d723e0c1738c0f0e863394046823d05c213f415292b7011d00260b58c8b16ca334400480b305120162059c00509f6036478482a701aa05bc2c24009873e17349b78bbf000a303c173829f0c221aac02c84fb01b20832002c305017e043c9f980fb07460b9406580b5000a2d9417d880b0f5620248528af102520f942918cd1047e439437c815f02c202cc65f85e303e245cc00481f282530c1405a80cb177d043e05f83a305ca02fc1fb880b2152004407d8cdd016a032c002830519a22d940ca86ef07ca3364087805881f7032c05a8309191603ec05a80cb198e0f9405a80cb060a0b941d18d6717820bfc05a80cb05ca0f3c17d8809214a236a07dc0b5019600145b240bf816a032c1848c8a816b00442be8579016a13ec09d911b05fe001418480fb00b20c14172815b0282125405f40b581f63e3400880b5026e4f9c1848579000a0c1417282ff074e04a40a0c14102b504a65a08ba1190a2b4c0948c5682b70a146414141843e2a9454c82a9156104de00880b50af204dc06c81e71e121b3403389011f26001413482ff22d904de0088579026d02d607d8f8d04d202d47c6801104d615f4196413782fe04ce05e8f06817f0c241828ba1190a2b4c1a78113017e05940c940b580b200442be8579086e50ac0999329263e0c943b286170c6a10e4014933d22b20c147838f5d026e02140d982170f8244d443f8141091a3b0405a907a8283071405a8e910ae23aea05ac1ff05362a9405a815f0ebd04de4658e3a826700442be85790eca02f498f8f06825f40c472f82a3208104a61ed83d681f70e840ca83a301960c24645839b07460c2407d8c56821309f483640fb862e0bfc1d1838f0e56267c1c3930f045603ec08441118b9a069a084c309060a2e8207dc18507460c24367800505ca2d045f583eb04fe0b1c3f387bd0265032e002830901f62d0407d80cb000a2dac1508a9881f7032c18282e501f60e8c9f982cc81f7032c184830519220bf407d92911742065417f873d031617840e38beb07d609fc5d288a30f6e057485483c3216a0c34379824881f7032c18485510129032e09782e502120444094818b01f600442e681cb0aa20c241828c910e02189464285e70afe04dc27d80d91e1213649b1816f02ea151464180bb093a009c065817100da3d3209bc30919221c041a79187115a429417f8beb026707d4641412f81f60652094c3a305c5044608480fb06120c14172811117060e8c85b940a82230424184830505ca0e845d083cd059904260e981e90211043e35580d905be3c22084c309000a2d0207dc0050022337407d8b5f270a05740ad800506120c1457f8207192103ee07d8011270a057466e83090706324408486ff05d216fc89041098612321207dd3e7000a0c1403e8011270a05749f38383069d032e26d91050196238424d8455066e082a070d06f1cee09f482e40bba56e4e9c3ac40ad81c20042047ce3f1f3e09f47d5403f9c863e94015c27d1f61008e05685b080333d7492d803d1cc900160088005283200fc087830505ca04dc01184470af201643648019094a27041a8802b017e2c4470b81b91d1d00ae1178bba80330044002857906120c140474005807e043c0e980110bd250dc182800509fa15fc00c91fb025e040427386c9076a00aa047c08f174100ae02c89c1266e0d44218870d034a02f40338f0c803300fc02c9437002200142bf84fd0bd20c14917844704a2) (q (ReplayFast.packedGroup 6 0x3963f4874b056e3dbc66f907120721cc483740d58156084ca41903081a70adc3f49080806f00ac3278693002200dc12d921b017f0cfc8304037805600ec3498036816b3fac09d826d1c9d02ae01e814303464c448108297210502167ae801901c24c4403ad0312072014613e8e5e806f19447ae864f0c9a18d4830900528f200f410b87c1022e4d3430e87e9056e337c4399072805700ac0288020805700ac0be802b0c161d72015c02b026a01d430b869308b2096c136803b0ca2193ca3b803701a6404c81b80bf207d00de015803b04da04e44d4813500ea185c349845904b60144328864f0c9a18d427d8085015602d401b8f571d6a3b9c255829b01c900de05f80d51fb23aac76f867509560a6401b948c81ab0cc414b821300b22ed43e084ab0496045c75786e31d1902fe7f88fdd125e3baa05ac05909563afa055c4fb0272405c82a80ab052e0a6475240ab976a05c45df85790156067a042c05920ce12ac7568e8b1d7a3acc4978ea880eb192c326801100ea182c84940758c9600ec00880750c16413203ac64b005609b412d80110c1601d4805902b056e0aec3f4909080eb1a4c325864f0ca200ac12d861708b2402c83190771fd2021466f402b8022182c01586932436193c03a40ab8dfe2f1a015c03b0d26185c22880050a0a182c30b803b0d26114400285050a02172c328864f0c96193405a9205015603540158e671cde398c7268e55007a4c443e0811710e2337c0878e30816b185c01d869308a2001428286510c9e193405f80b501ab042474240b58056399c7378e631c9a388472a803d262202d406a40bf8c2e00ec3498451000a03ec28240518c9e1a4c02880bf0226046c2828f79243601d2089c0bf00a2096c7bc40518d26046c282860b00a1043e15b8d44815702ac05184de8213419c13e907881ab398c7418e851cce39340308085807a25ca028c051010a09b47c440cb8c064642042c693023614149a6864f0236141443980759c8600ae015883680a308ac02886930236192c32680bf0076194417282711dba01aca45827304220b1422e405184560ae4042805101e21a4c01d865105ca046c280864b0c9a02fc06587e900ea0b6c87e8d9d178e2e84482819481970ae407882e504560b845be8c1513521dbc1ff80e3032a4a4410440bf8d260952028c0f100761944172869302361414326829705da014416d8d9d032a182c87e8ea71921021615c80f10d2608ac01d865105ca046c282864b0c9a014416d8d9d032a182ca3a405181e2046c8fd81da8077021401d864f0c9a1a4c089912e807700ec1898084807700ec137864f1cce4154325864f0076014483140b58f82045c0944051807619443278fdf0c9e0484042803b00a200bca5387c1022e337c33582b70fd24192028c25906263fd201dc03b0d2609f404283131f6100ee13786510076391c090864b1cd625443e4881d007a0214028860b1cdd014604286930c6a014201dc0850242096413786510c961a4c31a803b017e3914728803d12a21f2440e805104de0964042860b1ca901462c485230a0a0144212403b902e1f0401d8085024209bc328864b0d26186431a80b5019600f44a8821725f610941928e1b0a4624040bf87db008e029c2c285890b9a009c2ff8968819709bc008860b1c9902fe328826f024201a408b8cdf24460adc3f48e49007a0214090826f0c961a4c31a87e91cfa25443e4881d016a109429185890c163a0a01dc12104b209bc328864b0c9a1a4c06a803b019602fc7368e531cfe529c8e387c1022e337c91182b70fd23a0206ace271c4a388c7158069007a529c3e0811719be488c15b87e91c59032e06a8527010a048413786510c961a4c7238e6b066a0a5c065821881ab149c01d812104b209bc3288635016a109440b881f022e1db423a8e4500d2337c91182b70fd23922065c4a300a21402042c12104b209bc328864f0c961a4c7ae8019019601fca5387c1022e0212065c0cb04de193c90680d51cca3c640d98f4881ab1104065864b0d26185c08480d5038a06cc79040d584b2483408480cb0ca209bc32780191eba048432686930c6a529c14b87c9103a02d421285230b0a15bc087852701a9043e7898f0105de3c8a084c0cb0ca209bc7ae81210c9619347398e771c520a5c19a8527043202d605a80108197043c3288f5d024209bc32780190d26192c03f94a70f82045c065407f80fe4162065c12104b209bc3278693010b032c349826f0c9e048412c8085027619ac08487e9056e08d43398137064504ee7f9827d1fed04de33581090fd21d2c15b8cdf20e50426084905a819739947348e4f019604a666f82b70fd1043e3498129241a1944137864f1eba0484135864b0d26185c08784db240a51a48938011002e011c0ae8579166636ac0c080d9215e0e9c1d58fb51cba0a5c51c8a19146628c42f18342821f35e4349810e825315042c486071f7904861358f7f0d26193432781210c2e449c089d4690ad2158c43981130a0a13fc3aa875d07564f9c2c4817b21d10486135826f0c9e1a4c008860b068d044e30580fb90e64d3206ac1b31ea102d602884a304b209ac13786510c961a4c2808f5d016a0a3c2a381430f82045c07d811301aa043e30c8617021d044e30c86171cae09f480c810fa8d2449ca52932481f71a4c137826b00a2) (ReplayFast.packedGroup 6 0x4e84093404382fa004ca5583130026002c006806712da0d1432590ed179e015433e826f04da3e34021893325662602033cfa71c76019c1438f9b1f66039ca158543179e015433e8f5d03de3ee414786611ede191c87c835b13a1023e0cf863b0779004e0de8137022a0c4c00993a1034d004e4b681bd037e004c047806b24da04545e7826704da0794096853b1a95004e0de83131e6e070c4b683450c9643b402d8bcf00aa19f4137826d006a004c20a80e507160d8c7c641c380ce38ec7cd931f03663c1a0d3c127263e50ac90891830a6600340d341af800a13040d79400837f4e840de831303760d120dec1bd104611520dec31303de50ac0de807108a6015419641bd9046449a0ddc0932421010e0218d53004d0066111801904ed06c633d8054835307b40e890d8834f50042d840df800a093a05dc2cb0175004606f801083330664008400980120042047c08f002101a603480108347070c008419f835200420cdc2b30021040e081801081cf039c0084193a7c200420c6c2f90021061e18d801082f709040084179a74a00420bac837002105ce4158010813f027c008416f9a0200420b6c471002105ae4c3801082c34df4008415fa69a00420add3bb0021053e91380108287478c0084141a3fa004209dc5e5002104de3008010826317fc008412f8b920042091c5e9002104863068010822b181c00841118c0a0042083c5cd00210406002819b0602051a074d3df0021033e00885e7016900ae48c8819005502de08a93cc8153035402d8d2480f7324405480111906322c03d92d701e248bc0c280cf286e315c5f583e7000a02dc6928717035a04141cd8c850afe041c0b8834b10b61ff41b782bb1ef902de00886cf25ae0404067922f0bd2073487c8215035a02dc0ac8ad30b9a3c2407484e481530044a1b8db118ae32442bc801107364b5c080922f04c2033c0028c85120e06540888ad30dd61a2c11080a8816f48bc0678c57191606b464185df25ae03c491781850e3e041c64280b7060d041e00885df0bd217242bf90cd02e20d2c249878281f73efc74e84ab1f39037600885cd03ca004407d81cb2182179c06e823d05ee08ec14187cb27d623e41fd875881f700440e590c10bce037411d82391bf24fac3ac40dd8022048c9dd813701f6047431c8933075a03740838e35011212240904107802206ac06683ad1266182c19e8f4681bb00449dd80fb023a0eb449985cd0246442406e81e50c1615e42be86cd1202041c8dd904e824700442e681e500224eec07d811d075a24cc17b81370c7204bc2be857f019a2404098812323aa2622098c6cd035646ec19e8f44825f03ec08e83ad12660bdc09b8283213a04c4097805b05b904de0088365026e15fc14181290f96060209bc01105ee0d949dd828329160b6a094d3850021048617b8278822715fc008410f8d02042689380d3800a01c41ac4093800a024c0694107823602246aa40fba13a041a072c2f7249d020e04182eb182903860e881cf004d035600c90ec81a7012c0a440b580321bea055c4eb1f4209747e0408583122cfa03fc00503b101de1e687a10f461fd440693e280eb01dc09340698b9215fc2a285330a8650f2011c0230375019688d801080c318e4008405b8cee015600c869480a313ec008403d89fa004201dcf9f1f7e09747d5403789a2105a017c005029100ae017808a803300ac32786930032486c12d80671f35006601b865100563d7401d864f0c96193434986170032410c82c90831ffa00f498887c1022e014422c92051ce63bcc92580610e963f2a028c03b0056192c00c90430c9a420c3288f5d0c9e416401e93110f82045c7fe869300fe41ac136806919be03ec91180d2803300dc015803b0ca2193c326869301aa016c3f4874b056e00640288055016901468089031207209b4028405580aa0194136808506461f041b086731b450196398902280ab408413680e08033016c3f482b7006e1d2c328802b1eba00ec327864d0d26185c31a845928d2449c89680190aa2015408780650f9e1f4c89a8845042e01d48238f43209219cc37083690e41019611882350ce641241af8f5280b70354328802b1eba00ec327864d0d26185c31a805b08b24814896801900ca02ac0308ee91dea237476340ab9fde4004439810880c3018473a9045249621cc84340658f9e44d410b8075208e3fbc8228ee91e861a64161806510e6412203ac3311f71016e3288f5d0076193c325864d0d26016c3e79135010a09b4055901480b700ec327869301f609b4072805b00e9039609d8e4e80b7044c734906d00b6492c337823706464bdc1ad80e51e95044e0348871247a47441ad83231ab615cc717827d1e9103ee8088feb203201a4438923d23a23d041ad902301cb15cc6ad40d5806e19440158f5d0076193c325864d0d26185c31a82e5052e09c422c80d50f82045c07d811b01ca044c15b81870489044e172829701aa1f0408b81131fde337c81c411382360b9414b80d50f8a22243e0888d022e044c66f905320de41b41988061250e499477781951d76128c7828e148227046c8008ff71ffe0cc444d8ee1032a0844a4540e58c2e1164072410f9fde4004084c731200503ee31a864d0c96193c01d802b0ca23d74172829701aa1f143f687c1022e185c349827108b200dc07289e905e5)))) (q (q (ReplayFast.packedGroup 6 0x13c01f8039008a03f404d948b00de01a4134826f00d600ec033931e80d700fc022922d013500ee0358fe31e3a3fec778907920ea00ec80d406b80d63bdc792900521123d74812803b80764902035d08d1df2401c7f28f27204e11d433a930080d301a401c822680d34c7c01c806783da064c94c404f807e098c01f826700721ba49a1904a807300fc24080451e7e04c407e804f014e019c05a92c90872033400580390316478403e406782be362425b8111026244440e485b0807f019c034806b1f8a06c401f406b80ce390c151817480d3013c0ce8f3e80cf01a4345806700d601d473d409d8a86196203ac2a320c221cc845872f089e4222035c0690d16019c3428e7b0546418484584730c2e188c2a1870c80d341fc03492390dcd01a60d880be806b01ac03a4033808a36a200ac77f05b1002e01980e5002a01fc0498585001e04bc2a28533016635e42d88151012a00d4005819502c63c1a005c08d0a8a150c1d381a500d2093432e81870936002a01ac1ab01563cda019c0e5002a01fc0498585001e04bc2a2853303963c240f185b1087603141ab401581ca35e47de81370b0a04bc072812100fe033405980cb008a026c00a80e71e6e15142a1853326f600d4a45809b00de1d2c7d38f6f1e0e3b4c74d8fb7029a00cc04e82c32529039e2c2812f0a6610ec7de8d790c3204dc9b940e58b0a01fc000813106263624888850081bf1b940a7407f80fe0d12021c0430b09036e1ef8c9081ab178407b931322c21eec2cd93ce813f0c0c0b0405b81aa016c04f40d383da0b2c090400980120332068c107090e442200bc1232916026c0fe8017033d004e28e8012816b07bc46540438002010a025cd410226495a01bc037063e008c05a8005009610fc0a184bf01a206ac1d382790476068a068c1230332366205ac0050c2e088c67c8275074e01e40d59437223d00de00085850ae2049c01b933c81673e9c1b88fb2809f455402740ad862a2d7a055c2d718d206245b240a7808a244201ac0351e6e155c7d340a384060c940b38292801b3c7c0068f1a806f12fc002813b028e01cc01b408f85960b42033d07f20e60a1c73d406383de0c42007c001001d015600080930879008e04c8022805f00140008147005e05fc0ad80d927ee08a41be817a804700040178055022605fc06c815b063e00240e980230236036c08e81fa80ab04a408980010265009e78381b91f19008e7e68027022624040bf8099000200bc1ca815302aa03640838d7f026e008a013c099000200bc031805502261b3404c8d7f063e0004002814702ae03bc05183ad284e01cc1b9802702e60b540ac8fcd022a04dc2d887590d464b644ab82ad24aa049a02ac099063e044c002817d00aa03bc97c81aa80c7034408986cd01650156366816d006202ca028c0511f69013e0888131263e151426384b7009e16c2028c3131f99013e027910928ad00f60008500807721dc23a403980723ed41898f2a807303bc08981ef1e7206d47c882691f063ed4000826f019a3efc0c7825704c63dcc7b0920700721f3c89a933910ce3a7c1478db2802301c40228010801f04dc021400d850e38a2005c31d0485000e0e7851924a90006005805500a200f4001803d0016014400088cb052200140068055226e0ad4743808f1611000602a8005027e0004028803d001644dc0078131062609d413d935306f21d52005c001007a016c000800d007a015402880590626002c056400f807a016c000400d80a21b2402880011046490c02a800507f5002e02a803d021d000e98f81e08003019c031800b00a200f489b8055000a00040068045009e04fc0f0803b0232000c00786c91d0d003e0d0800517422ed458493f304ea08ec2f183b91729000e02a8005008a04fc006800b0232013c0078051007a44dc0c180df032a000c19791fe8077018c0008005007a019c01d8051226e01140059437024609d413d8377223d000602a800500c6002c0008051007a44dc21d84392422186409782b51d0e029c584812325ae253c931863a814f0014028803d00c644dc02a9211056a3a1c21c8065011f06845d093f31b7607bc5df400b807a01440058439025e005421d835702620c4c2998d890b61018e01d8067007a018c03fc3130219018e02a803d021100ee028805900aa00f40028621022204c418980a7016a00ec90d836701a6158c1698001011e16c403f894f09ae4e447d2403b822201444118005007a015409880a700ce016402a80fb007a001408d8329007604d4072825d01563b3c7bd8e971f420af403180ff1135039674c84ab1f3102ae12e80ab1d9d02d602a8005007a07bc1b38051022204c405383131046019c02c80ad81f63ec412e8fa4811f04c4088808e814f188430b8437087614cc047c00d00161284a01406781ce19e4189809e80ab04c4088803d015a029c310831300aa019c09c803d1f8a023c72140ad815a00f405a40ad81ca16b40338139007a0c4c19493250159039e01e805481cb16c41898d88811f0a8c7d2406780a200f40028897267a44dc02592570c3204bc05381310a6616c40e583c90f9a0abca304043822607bc20340118c260042009c5190b09000e3558313022a04dc00980432422019c00288232742000c81d8127035e16c42b68159011d019e00994ab0086004c8c892110626) (ReplayFast.packedGroup 6 0xda00bc3a30b82465c3d988b90e8200dc5e34015801203ac6424011802a00240e983a30022065405e929100e633340b4806880230e8c00480110006465c3d988b90e822dac0e687ab101623ec209804d218631ba008c03f199a171c0ef8c6707c200448734015800600fc00487a10f461eac406919300522d7c6428ccd00b207348d392911122302c0ca801f00910026089800300120e8c029801700b200f400e80350f5e1eb43ca87a3002a00cc078818503ee006c5ad4017804207bc0e6838d015201fc21a801700a202ca010c02103de0032010c009083207bc0018b5b00a60e8c01d817101ae20cc3d3803303820b5c0b181f90329006e0f78e3b00764af419540098006044c0f7803b1682320c0b8800906260e347d84009807605c400492bd1f4d00260298e3a8007010c016801b0006044c6424003805a002400180688037002401380210bc60e8c00d402d805a014c02f802d004e00840f5804f00e9010e0be802d8012074c0f58045008e0c84016804300b200747514047804e008476980d303d600240e980590086007474d404580a6009c01081eb1c86013c76e402d804e008476e400d819e02ec03f40098012009c0068ad3008a0e8c043400d805a00240c6816f15f225c438b8189001a07bc576402d807600240138047214a2024016817d15a61aec57c402d804e062c01081eb1e7e015476e4009805a00240c5806300ba009c01081eb00d6015403a4063805a00240138067008e4294404811d12e23fb40314067805a019c0f5807100aa009c010805d00eb0c4c76940718012062c79f806b86263cda033c02d001204740f581ab031633740c8402d805a009c01081eb063e014c769804f1c7500b6189802c80c732144e18ccc805b009c01081eb00ba3b74016831f1ae200e202ec02722ea057c06380090e2e1b3c02e405f862638ea013c02715d2047464183e5198a199402f4027998a01ac033806325222ed40ca80270f5a1e8c0898053010a065c631406b80c632ec038806b068101ce02981c080e344345db406b8f6622e466283df272e32ea034c31f0075019e0348067007501a60f78c8307ca27e465d4067881a320a031c063013e320a031ccc5221a017e4ff8cbb03de00ea003c42702810016003800480bb03540024033844a0012000c0010065005e000801680b70004065405580023692029c089000901461659110809f0004139404d8002020a025c053000901260008048808f4c4c0024045a0ae0012021c001119901064a48004807700040664037936a001201acac7000900be72e8004805b00048d6402b87760012014c6d70009009e67b8004804b00048ae402385da0012010c0f70009007605c8004802b0494002401380020c2a008c53921aa517c40586f30d5602c43d594cd19e500361cd800c801f05f49c6400d820a0ebc6ef400b801a0c9400580a30d9a05fc3818f0c801b3334005d29115da1c140b383250d9a05fc0be8f2c800f03e43ba400580020082001c5e1031605942e083b3075e0054a4d873101d900060058081000600042368006800300140008147001a000c18f8127006a040488a80e8801b000c23c8007800e002e00580990005002e0008e3a800f002c0018001000a020400781130292001c0068127009600da006c003063e09641328001010200140a481471ede19d41008073016203c402e80030236496c045800d0efa1dec1ad8117233206b466f82bf0556052c2ef876309320a04050884309e21b3c4f44007800e0042006c05d0006046c006401180023cda007c00700023cdc0408001000a051c0a48487004d001e0008007004900369a0923c800f0004003802924b600b40408003063e044c00180011e0e0d2401740078102000400281490366002c0008f070162000c089831f00ba046c045877d226a001c0008047001a008c0bf81810d56350425e8009029635dc6bd8f9b1eba15542a98649005607fc16485bd0ec6125c98b400d80060004192834d06923d7431e82170c92191c83e848320b9002e0008fa68007000c046800b255e00140008311255a4962001c00300020cb4005800500024c340a3400b819e00041a28003801a000c98f81290015003600180010375002e0019137013a4c7c0678005002607bc007827504f6003466b939b02f20ad41d6854d0015003e009853303de04bc00180cf001e00ec0228011011a05f421d828b001618642d8894f25ad003600981ef000644dc98f80cf0002001413a827b00a2335c026800d02c6231c1d583a70186002a009c0030002001402f4003801e00040498043000616b400980b7051a03240ee4003801e000404981a9000616141ae81ed003a0364884401d801e0004002811f00064ca407a80c11af23ed492a8e6117762e845848aa507ca27e2001c005001e06a402181dd000615140f7811f0082033c00e94370206002a00ec005000205147848081001e05ac00e819902fa48bc0c2807b012a40f41e884a50f49010e0008041019e02ca007c13b001e1612020c001000a018c0008005014a015201fc3d101b500e602d8fbd007200fc79f804104d2098c12b810d1df601c43bb8fc51ef23e247b38fd10cc63a8a020c05b1f7a00ec01c803f00860104489810c80873cfc7cb81b51e2100ee0008fbc807300fc01c8043027607bc0b588ca8073)) (q (ReplayFast.packedGroup 4 0x5402c8b6b00122a641d18013032a1c04003804b16120fdc095880b101a25c485487a3230e1ad4357811300a600cc453833b0e2e091c0f7800500762c6438c855701d208ec119800d0db611549408ff8800b000c0028b5a800f000c38083a301c637e406e815d008201dc09e80730d56001a00ac00316d6002454c83a30056170c5848015032a0374380804112561e5a00ac00300122a645b5802b1612004c0bb801512e20f844e18809101a07bc3fc87710076086c05740158006004c0048a9902ee2dac01582951611004e0018009002a2d7c009801b00322a645b58059002e072c332802b062e24ac8608b088037000c00a801a8027000c00a801300372d7c00c800316d616940ca4019800600545a04013800600540048a99213a000c00a800915320bc4009806d00de015c001801516be002400bc003002d004e001801516be0024009801796d62d044c88970802704a41788d6f002e072c00d80d100f200bc0098e1301e60e9c00c401b80360bc401783a72611006e0db8012802f072c19083130b0a00e4032802503350056107801500122a940048ad315da2be41d180231faa2f1200ac015001201840e68aed15f219942d2899107c606544b890c315610056004806115a5004602f8e428013002400a83a30022005c6668bbb0b8e) (q (ReplayFast.packedGroup 3 0x14000800b0012024404b80e10026005408e800f015900561d5835502fa023a009c005023a003c005801302fe1f7418c835302fa097c1ff4013801e00141d5811d02fd003e08980088017002418f80090226001400580df0d9a003c1c283a502fa094c1ff400f800a002c36680df0dca00041c092db06f62fa2005c16f000900260008005001207bc02d817d00710026002811d000600045af800300022a648868b6a80030014917803102de15cc00080078016003c0ca400182260002002c0130226001400380530022000606780011a6601fc91292131a49001e0f78012800b000c5a0800300122a640098cdd0006) (ReplayFast.packedGroup 2 0x40898005000604a400340018002014c0084003800a05f4001800902fe002c917811303de042c006400b800600240bf811300060024005822d0071002e001800903de05fa004c11d0009000e9c680048003002418f80030002003c0048091012e0384002800b002600541608f0d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35055 : (runProg 6 (evenMask 217) (s35055,get4 s35055 0) p35055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h40 h56 h60 h64 h76 h80 h84 h94 h95 h103 h108 h120 h124 h126 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s35055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R Z7609 u40 40),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4713 u56 56) u120 120) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u95 95),(R Z5560 u103 103),(R (R (R Z1655 u80 80) u94 94) u95 95),(R (R (R Z1655 u80 80) u94 94) u95 95)⟩,⟨(R u108 Z2467 108),Z6662,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z141,Z3799,(R Z7808 u40 40),Z141⟩,⟨(R u29 Z1056 29),(R (R Z4885 u56 56) u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1857,(R Z5727 u103 103),Z1857,Z1857⟩,⟨(R u113 Z2613 113),Z6878,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z328,(R Z4160 u103 103),Z328,Z328⟩,⟨Z1235,(R Z5214 u103 103),Z1235,Z1235⟩,⟨(R (R Z2079 u103 103) u120 120),Z6014,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u60 Z2959 60),(R Z7180 u40 40),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4456 u56 56) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1402,Z5431,Z1402,Z1402⟩,⟨(R u108 (R Z2290 u76 76) 108),(R (R Z6334 u16 16) u80 80),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3357,(R (R Z7428 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R Z7664 u40 40),(R u65 Z30 65)⟩,⟨(R u84 Z923 84),Z4773,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1735,(R Z5596 u126 126),Z1735,Z1735⟩,⟨(R u113 Z2511 113),(R Z6747 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z218,Z3859,Z218,Z218⟩,⟨Z1119,Z5093,Z1119,Z1119⟩,⟨(R Z1920 u103 103),(R Z5777 u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2714 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z359,Z4208,Z359,Z359⟩,⟨(R u93 Z1299 93),Z5238,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,Z6090,Z2133,Z2133⟩,⟨(R Z3025 u63 63),(R Z7267 u40 40),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z556,(R (R Z4539 u56 56) u120 120),Z556,Z556⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z5460 u56 56) u120 120),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2314 109),Z6402,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3433,(R (R Z7449 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R Z7706 u40 40),(R u65 Z63 65)⟩,⟨(R u84 Z970 84),Z4813,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1765,(R (R Z5634 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2528 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z268,Z3979,Z268,Z268⟩,⟨Z1165,Z5129,Z1165,Z1165⟩,⟨Z1960,(R (R Z5826 u103 103) u126 126),Z1960,Z1960⟩,⟨Z2779,(R Z7010 u40 40),Z2779,Z2779⟩⟩,⟨⟨(R Z401 u80 80),Z4319,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1336,(R (R Z5264 u56 56) u120 120),Z1336,Z1336⟩,⟨(R u108 Z2175 108),Z6170,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7335 u40 40),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4600,(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1477 29),(R Z5497 u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2336 45),(R Z6490 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3488,(R (R Z7475 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R (R Z7747 u40 40) u64 64),(R u1 Z100 1)⟩,⟨(R u84 Z1028 84),(R Z4841 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1821,(R Z5678 u126 126),Z1821,Z1821⟩,⟨Z2575,Z6833,Z2575,Z2575⟩⟩,⟨⟨Z292,(R (R Z4034 u56 56) u120 120),Z292,Z292⟩,⟨(R Z1199 u95 95),(R (R Z5161 u56 56) u120 120),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z1976,(R Z5923 u40 40),Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R Z7099 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z470 12),Z4384,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1369,(R Z5296 u126 126),Z1369,Z1369⟩,⟨(R Z2214 u44 44),Z6258,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3318,(R (R Z7406 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4651,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R u29 Z1554 29),Z5527,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2395 45),(R Z6570 u40 40),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3536,Z7536,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z7624,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4751,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5566,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2475,Z6678,Z2475,Z2475⟩⟩,⟨⟨(R u12 Z159 12),Z3813,(R (R Z7816 u40 40) u64 64),(R u12 Z159 12)⟩,⟨(R u93 Z1082 93),(R (R (R Z4899 u56 56) u120 120) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1861 108),Z5738,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2617 113),(R Z6893 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z334,Z4167,Z334,Z334⟩,⟨(R u84 Z1244 84),(R (R Z5218 u56 56) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2083,Z6038,Z2083,Z2083⟩,⟨Z2982,(R (R Z7196 u16 16) u80 80),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z518 12),Z4487,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1409 u95 95),Z5437,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨Z3375,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z7679,Z35⟩,⟨Z934,Z4777,Z934,Z934⟩,⟨Z1750,Z5610,Z1750,Z1750⟩,⟨(R u113 Z2515 113),(R Z6756 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1128,Z5102,Z1128,Z1128⟩,⟨Z1934,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1934,Z1934⟩,⟨(R Z2731 u125 125),Z6956,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4227,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1316,(R (R Z5243 u56 56) u120 120),Z1316,Z1316⟩,⟨(R Z2157 u44 44),Z6106,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3043 127),Z7284,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z560 u76 76),Z4555,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u84 Z1444 84),(R Z5471 u126 126),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2321 109),Z6426,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3451,(R (R Z7455 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R Z7710 u40 40),(R u65 Z67 65)⟩,⟨Z988,Z4817,Z988,Z988⟩,⟨Z1783,(R (R Z5643 u56 56) u120 120),Z1783,Z1783⟩,⟨(R u49 Z2532 49),Z6802,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z277,Z3991,Z277,Z277⟩,⟨Z1172,Z5139,Z1172,Z1172⟩,⟨Z1964,(R (R Z5843 u56 56) u120 120),Z1964,Z1964⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7069 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z405 u80 80),Z4336,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1347,(R Z5275 u126 126),Z1347,Z1347⟩,⟨Z2179,Z6190,Z2179,Z2179⟩,⟨(R Z3182 u64 64),(R Z7354 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4606 u56 56) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1496 93),Z5509,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2356 109),Z6514,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3495,(R (R Z7480 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R Z7770 u40 40),(R u1 Z104 1)⟩,⟨(R u84 Z1032 84),(R Z4851 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5694 u56 56) u120 120),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2579 49),(R Z6848 u40 40),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z296,(R Z4044 u126 126),Z296,Z296⟩,⟨Z1204,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1204,Z1204⟩,⟨Z1995,Z5954,Z1995,Z1995⟩,⟨(R u113 Z2928 113),(R Z7120 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,(R (R Z4406 u56 56) u120 120),Z478,Z478⟩,⟨Z1380,(R (R Z5303 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u108 Z2220 108),(R (R Z6294 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3325,(R (R Z7411 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z722 u94 94),(R Z4666 u126 126),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u29 Z1565 29),Z5537,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z6590,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3545,(R Z7560 u64 64),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R Z7635 u40 40),(R u65 Z22 65)⟩,⟨(R Z904 u20 20),(R Z4760 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5575 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2495 49),Z6694,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3823,(R Z7845 u64 64),(R u84 Z177 84)⟩,⟨Z1102,Z5064,Z1102,Z1102⟩,⟨Z1867,(R (R (R Z5748 u56 56) u120 120) u126 126),Z1867,Z1867⟩,⟨(R u84 Z2664 84),(R Z6924 u40 40),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4175 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1261 29),(R Z5227 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2096 45),Z6054,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z524,(R (R Z4500 u56 56) u120 120),Z524,Z524⟩,⟨Z1414,(R Z5446 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2301 45),Z6362,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3393,(R (R Z7439 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R Z7689 u40 40),(R u1 Z39 1)⟩,⟨(R Z957 u20 20),Z4801,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1754,(R Z5617 u103 103),Z1754,Z1754⟩,⟨(R u113 Z2519 113),(R Z6778 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R Z1145 u94 94),(R (R Z5111 u56 56) u120 120),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z1948 u40 40),(R Z5800 u126 126),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2744,(R Z6974 u40 40),Z2744,Z2744⟩⟩,⟨⟨Z383,(R (R Z4238 u56 56) u120 120),Z383,Z383⟩,⟨Z1322,Z5252,Z1322,Z1322⟩,⟨(R Z2162 u44 44),Z6122,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z3056 60),(R (R Z7295 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z564,(R (R Z4573 u56 56) u120 120),Z564,Z564⟩,⟨(R u29 Z1469 29),(R Z5482 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6446 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3456,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R Z7732 u64 64),(R u65 Z71 65)⟩,⟨(R u84 Z1020 84),Z4827,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1800,(R Z5655 u103 103),Z1800,Z1800⟩,⟨(R u113 Z2552 113),Z6813,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z284,Z4010,Z284,Z284⟩,⟨Z1184,Z5143,Z1184,Z1184⟩,⟨Z1968,(R (R (R Z5858 u56 56) u120 120) u126 126),Z1968,Z1968⟩,⟨Z2803,(R (R Z7073 u16 16) u80 80),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z434 65),Z4350,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1354 u94 94),(R (R Z5281 u56 56) u120 120),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7374 u40 40),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4616 u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),Z5515,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6534,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3501,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3762,(R Z7774 u40 40),(R u65 Z118 65)⟩,⟨(R u84 Z1036 84),(R (R Z4864 u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1848,(R (R Z5713 u56 56) u120 120),Z1848,Z1848⟩,⟨(R u49 Z2589 49),(R Z6857 u40 40),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z300,Z4132,Z300,Z300⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z5179 u56 56) u120 120),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R Z2001 u40 40),Z5974,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2942 u125 125),(R Z7144 u64 64),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z495,Z4424,Z495,Z495⟩,⟨Z1385,Z5421,Z1385,Z1385⟩,⟨(R u108 Z2224 108),(R (R Z6307 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3333,(R (R Z7417 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4678 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1628 u64 64),Z5544,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2435,(R Z6614 u40 40),Z2435,Z2435⟩,⟨Z3560,(R Z7587 u64 64),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R Z7652 u40 40),(R u65 Z26 65)⟩,⟨Z908,Z4769,Z908,Z908⟩,⟨Z1712,Z5589,Z1712,Z1712⟩,⟨(R u113 Z2507 113),(R Z6723 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3847,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1111,(R (R Z5069 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u45 Z1886 45),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2682 49),(R (R Z6937 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4194,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R Z6070 u40 40),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3002 60),(R Z7249 u40 40),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z550,Z4516,Z550,Z550⟩,⟨(R u60 Z1420 60),Z5455,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2305 45),Z6386,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3399,(R (R Z7444 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R Z7697 u40 40),(R u1 Z43 1)⟩,⟨Z962,(R Z4805 u103 103),Z962,Z962⟩,⟨Z1760,(R Z5626 u103 103),Z1760,Z1760⟩,⟨(R u49 Z2524 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z262,Z3879,Z262,Z262⟩,⟨Z1154,(R Z5119 u103 103),Z1154,Z1154⟩,⟨Z1953,(R (R (R Z5812 u56 56) u120 120) u126 126),Z1953,Z1953⟩,⟨Z2754,Z6989,Z2754,Z2754⟩⟩,⟨⟨Z392,(R Z4247 u126 126),Z392,Z392⟩,⟨Z1329,Z5259,Z1329,Z1329⟩,⟨Z2170,Z6146,Z2170,Z2170⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R Z7302 u16 16) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4592 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1473 29),Z5488,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2332 45),Z6470,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3463,(R (R (R Z7465 u16 16) u40 40) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,(R Z7743 u40 40),(R u1 Z90 1)⟩,⟨(R u84 Z1024 84),(R (R Z4834 u56 56) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1814 u103 103),(R (R Z5668 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),(R Z6828 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z288,(R Z4020 u103 103),Z288,Z288⟩,⟨Z1193,Z5152,Z1193,Z1193⟩,⟨Z1972,Z5899,Z1972,Z1972⟩,⟨(R u127 Z2828 127),(R (R Z7078 u16 16) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4355 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1359 u94 94),(R Z5287 u103 103),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R Z2210 u44 44),Z6238,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 (R (R Z3263 u95 95) u125 125) 127),(R (R Z7401 u16 16) u80 80),(R u127 (R (R Z3263 u95 95) u125 125) 127),(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1507 29),Z5523,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2383 45),Z6554,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3527,(R Z7500 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7795 u64 64),(R u65 Z128 65)⟩,⟨(R u84 Z1040 84),(R Z4874 u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u108 Z1852 108),(R (R Z5721 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2603 113),(R Z6861 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z310,Z4147,Z310,Z310⟩,⟨Z1229,(R (R (R Z5188 u56 56) u120 120) u126 126),Z1229,Z1229⟩,⟨Z2069,Z5990,Z2069,Z2069⟩,⟨Z2952,(R Z7162 u64 64),Z2952,Z2952⟩⟩,⟨⟨Z505,Z4452,Z505,Z505⟩,⟨Z1395,Z5425,Z1395,Z1395⟩,⟨(R u108 Z2269 108),(R (R (R Z6318 u16 16) u40 40) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3341,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R Z4688 u126 126),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5552,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z6626 u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3572,Z7602,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,(R Z7610 u40 40),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4714 u56 56) u120 120) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u95 95),(R Z5561 u103 103),(R (R (R Z1656 u80 80) u94 94) u95 95),(R (R (R Z1656 u80 80) u94 94) u95 95)⟩,⟨Z2469,Z6666,Z2469,Z2469⟩⟩,⟨⟨(R u12 Z146 12),Z3800,(R Z7809 u40 40),(R u12 Z146 12)⟩,⟨(R u93 Z1070 93),(R Z4887 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1858 108),(R (R (R Z5728 u56 56) u103 103) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2614 113),(R Z6880 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z329,Z4162,Z329,Z329⟩,⟨(R u84 Z1238 84),Z5215,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6018,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u60 Z2962 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4462 u126 126),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1406,Z5432,Z1406,Z1406⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R Z6341 u16 16) u80 80),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨Z3359,(R (R Z7429 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3644,(R Z7665 u40 40),(R u65 Z31 65)⟩,⟨(R u84 Z924 84),Z4774,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1736,Z5602,Z1736,Z1736⟩,⟨(R u113 Z2512 113),Z6750,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,Z5096,Z1122,Z1122⟩,⟨Z1924,(R (R Z5779 u56 56) u120 120),Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z365,Z4219,Z365,Z365⟩,⟨Z1304,(R Z5239 u103 103),Z1304,Z1304⟩,⟨Z2136,Z6094,Z2136,Z2136⟩,⟨(R u127 Z3037 127),(R Z7270 u40 40),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z557,(R (R Z4540 u56 56) u120 120),Z557,Z557⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5467,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2315 109),Z6410,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3434,(R (R Z7451 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3688,(R Z7707 u40 40),(R u65 Z64 65)⟩,⟨(R u84 Z971 84),Z4814,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1770,(R Z5636 u126 126),Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3980,Z270,Z270⟩,⟨Z1167,(R Z5130 u103 103),Z1167,Z1167⟩,⟨Z1961,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1961,Z1961⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z7011 u40 40),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z402,Z4327,Z402,Z402⟩,⟨Z1337,(R Z5266 u126 126),Z1337,Z1337⟩,⟨(R u108 Z2176 108),(R (R Z6174 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3179 u64 64),(R Z7345 u40 40),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z618,Z4602,Z618,Z618⟩,⟨(R u29 Z1483 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6494,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3489,(R (R Z7477 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3738,(R Z7762 u64 64),(R u1 Z101 1)⟩,⟨(R u84 Z1029 84),(R (R Z4845 u56 56) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1822,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R Z6838 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z293,(R (R Z4035 u56 56) u120 120),Z293,Z293⟩,⟨(R Z1200 u95 95),(R Z5163 u126 126),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z1989,Z5935,Z1989,Z1989⟩,⟨Z2916,(R Z7106 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u12 Z471 12),Z4388,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1370,Z5298,Z1370,Z1370⟩,⟨(R u108 Z2217 108),(R Z6262 u40 40),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3319,(R (R Z7408 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4658 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2397 45),Z6578,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3538,(R Z7538 u64 64),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R Z7626 u64 64),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4753,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5568 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u108 Z2478 108),Z6682,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R Z164 u20 20),Z3816,(R (R Z7817 u40 40) u64 64),(R Z164 u20 20)⟩,⟨(R u93 Z1083 93),Z5058,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1862 108),(R (R Z5739 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2628,Z6898,Z2628,Z2628⟩⟩,⟨⟨Z340,Z4168,Z340,Z340⟩,⟨(R Z1251 u120 120),(R Z5220 u126 126),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u45 Z2084 45),(R (R Z6042 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2992,(R (R Z7197 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z519 12),Z4492,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1411 u95 95),(R (R Z5439 u56 56) u120 120),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u45 Z2297 45),Z6350,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3382,(R (R Z7435 u16 16) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,(R Z7681 u64 64),(R u1 Z36 1)⟩,⟨Z936,(R (R Z4780 u56 56) u120 120),Z936,Z936⟩,⟨Z1751,Z5611,Z1751,Z1751⟩,⟨(R u113 Z2516 113),Z6759,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,Z5103,Z1140,Z1140⟩,⟨Z1943,(R (R Z5794 u103 103) u126 126),Z1943,Z1943⟩,⟨Z2734,(R Z6958 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4228,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1317,(R Z5245 u126 126),Z1317,Z1317⟩,⟨(R Z2158 u44 44),(R (R Z6110 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3044 127),(R Z7286 u64 64),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z561 u76 76),Z4556,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u84 Z1450 84),Z5474,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2322 109),Z6430,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,(R (R Z7456 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R (R Z7711 u40 40) u64 64),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),(R Z4818 u103 103),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1788,(R Z5645 u126 126),Z1788,Z1788⟩,⟨(R u113 Z2549 113),Z6803,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z281,Z3992,Z281,Z281⟩,⟨Z1177,(R Z5140 u103 103),Z1177,Z1177⟩,⟨Z1965,(R Z5845 u126 126),Z1965,Z1965⟩,⟨(R Z2785 u126 126),(R (R Z7070 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z406,(R Z4338 u103 103),Z406,Z406⟩,⟨Z1348,(R Z5277 u103 103),Z1348,Z1348⟩,⟨Z2180,Z6194,Z2180,Z2180⟩,⟨(R u127 Z3242 127),(R Z7362 u40 40),(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4607 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125),Z5511,(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1499 93) u94 94) u95 95) u125 125)⟩,⟨(R u109 Z2357 109),Z6518,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3496,(R (R Z7481 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R Z7771 u40 40),(R u65 Z115 65)⟩,⟨(R u84 Z1033 84),Z4852,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1845,(R (R Z5698 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u49 Z2586 49),Z6851,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z297,Z4123,Z297,Z297⟩,⟨Z1209,(R (R Z5170 u103 103) u126 126),Z1209,Z1209⟩,⟨Z1996,Z5958,Z1996,Z1996⟩,⟨(R u113 Z2933 113),(R Z7127 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z484,(R (R Z4407 u56 56) u120 120),Z484,Z484⟩,⟨Z1381,(R (R (R Z5308 u56 56) u120 120) u126 126),Z1381,Z1381⟩,⟨(R u108 Z2221 108),(R (R Z6298 u16 16) u80 80),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3327,(R (R Z7413 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z724,(R Z4667 u126 126),Z724,Z724⟩,⟨(R u29 Z1567 29),(R (R Z5538 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6594,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3546,(R Z7570 u40 40),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R Z7642 u64 64),(R u65 Z23 65)⟩,⟨(R Z905 u20 20),Z4761,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5577 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2497 49),Z6702,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3825,(R Z7847 u64 64),(R u84 Z179 84)⟩,⟨Z1105,(R Z5065 u103 103),Z1105,Z1105⟩,⟨Z1871,(R (R Z5757 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u84 Z2670 84),(R (R Z6932 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4176 u56 56) u120 120),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1266 29),Z5228,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2107,Z6058,Z2107,Z2107⟩,⟨(R Z2996 u124 124),(R Z7219 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z525,(R Z4506 u126 126),Z525,Z525⟩,⟨(R u12 Z1416 12),Z5447,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2302 45),Z6366,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3394,(R (R Z7441 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3660,Z7691,(R u1 Z40 1)⟩,⟨(R Z958 u20 20),Z4802,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1755,Z5619,Z1755,Z1755⟩,⟨(R u113 Z2521 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z255,Z3876,Z255,Z255⟩,⟨(R Z1146 u94 94),(R Z5113 u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1949,(R (R Z5803 u56 56) u120 120),Z1949,Z1949⟩,⟨Z2751,Z6979,Z2751,Z2751⟩⟩,⟨⟨Z385,(R (R Z4239 u56 56) u120 120),Z385,Z385⟩,⟨Z1323,Z5253,Z1323,Z1323⟩,⟨(R u108 Z2164 108),Z6130,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u60 Z3061 60),(R (R Z7296 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4575 u56 56) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1470 29),(R Z5483 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,Z6454,Z2329,Z2329⟩,⟨Z3458,(R (R (R Z7462 u16 16) u40 40) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z87,Z3718,(R Z7733 u40 40),Z87⟩,⟨(R u84 Z1021 84),Z4828,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1811,Z5657,Z1811,Z1811⟩,⟨(R u113 Z2553 113),Z6815,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z285,Z4012,Z285,Z285⟩,⟨Z1186,(R (R Z5144 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1969,(R (R (R Z5864 u56 56) u120 120) u126 126),Z1969,Z1969⟩,⟨Z2806,(R (R (R Z7074 u16 16) u40 40) u80 80),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z440 65),Z4352,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1355 u94 94),(R Z5283 u126 126),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2204,Z6214,Z2204,Z2204⟩,⟨(R u127 (R (R Z3259 u95 95) u125 125) 127),(R Z7375 u40 40),(R u127 (R (R Z3259 u95 95) u125 125) 127),(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩⟩,⟨⟨Z671,(R Z4623 u103 103),Z671,Z671⟩,⟨(R u29 Z1504 29),(R (R Z5517 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2364 109),(R Z6538 u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3503,(R (R Z7486 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3763,(R (R Z7775 u40 40) u64 64),(R u65 Z125 65)⟩,⟨(R u84 Z1037 84),(R Z4866 u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u108 Z1849 108),(R Z5717 u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2590 49),(R Z6858 u40 40),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z303,Z4136,Z303,Z303⟩,⟨(R (R Z1224 u20 20) u56 56),(R Z5181 u126 126),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R Z2002 u40 40),Z5978,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2946,(R Z7147 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z502,Z4436,Z502,Z502⟩,⟨Z1389,Z5422,Z1389,Z1389⟩,⟨(R u108 Z2225 108),(R (R Z6310 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3335,(R (R Z7418 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4679 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5547 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6618 u40 40),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3563,(R Z7589 u40 40),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R Z7659 u64 64),(R u65 Z27 65)⟩,⟨(R u84 Z920 84),Z4770,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1723,(R Z5590 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2508 113),Z6726,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3854,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1114,(R Z5071 u126 126),Z1114,Z1114⟩,⟨(R u109 Z1905 109),(R (R Z5770 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2688 49),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z353,Z4195,Z353,Z353⟩,⟨(R u93 Z1287 93),(R Z5233 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6078,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3003 60),(R Z7257 u40 40),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z551,Z4517,Z551,Z551⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5456 u103 103),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2306 45),Z6390,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3412,(R (R (R Z7445 u16 16) u40 40) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,Z7699,(R u1 Z44 1)⟩,⟨(R u84 Z967 84),Z4806,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1761,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2525 49),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z263,Z3881,Z263,Z263⟩,⟨Z1155,Z5121,Z1155,Z1155⟩,⟨Z1954,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1954,Z1954⟩,⟨(R Z2756 u56 56),(R Z7001 u40 40),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z395,(R Z4248 u126 126),Z395,Z395⟩,⟨Z1330,(R Z5260 u103 103),Z1330,Z1330⟩,⟨Z2171,Z6150,Z2171,Z2171⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7304 u16 16) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4595,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1474 29),(R (R Z5490 u56 56) u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2333 45),Z6474,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,(R (R (R Z7466 u16 16) u40 40) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,(R Z7744 u40 40),(R u1 Z91 1)⟩,⟨(R u84 Z1025 84),(R Z4836 u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1815,(R Z5672 u103 103),Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z6829,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z289,Z4023,Z289,Z289⟩,⟨(R Z1195 u95 95),(R (R Z5153 u56 56) u120 120),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1973,Z5903,Z1973,Z1973⟩,⟨(R u127 Z2831 127),(R (R Z7080 u16 16) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z455,(R (R Z4356 u56 56) u120 120),Z455,Z455⟩,⟨Z1360,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1360,Z1360⟩,⟨(R Z2211 u44 44),Z6242,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3300 127),(R (R Z7402 u16 16) u80 80),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4636 u56 56) u103 103) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5524 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2384 45),Z6558,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3528,(R Z7511 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,(R Z7803 u40 40),(R u65 Z129 65)⟩,⟨(R u84 Z1041 84),(R Z4876 u103 103),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u108 Z1853 108),(R Z5723 u126 126),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2604 113),(R (R Z6862 u40 40) u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z320,Z4151,Z320,Z320⟩,⟨Z1230,Z5209,Z1230,Z1230⟩,⟨Z2071,Z5994,Z2071,Z2071⟩,⟨Z2956,(R Z7169 u64 64),Z2956,Z2956⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4453 u56 56) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1396,Z5426,Z1396,Z1396⟩,⟨(R u108 Z2270 108),(R (R (R Z6319 u16 16) u40 40) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3351,(R (R Z7424 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(R (R Z4694 u56 56) u120 120),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1650,Z5553,Z1650,Z1650⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z6627 u40 40) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3575,(R Z7604 u64 64),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R (R Z7611 u40 40) u64 64),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4715 u56 56) u120 120) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R (R Z5562 u56 56) u103 103) u120 120),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u108 Z2472 108),(R Z6670 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R u12 Z150 12),Z3810,(R (R Z7811 u40 40) u64 64),(R u12 Z150 12)⟩,⟨(R u93 Z1076 93),(R (R Z4890 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1859 108),(R (R Z5734 u56 56) u120 120),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2615 113),(R Z6882 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z331,Z4163,Z331,Z331⟩,⟨(R u84 Z1239 84),Z5216,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6030,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2965,(R (R Z7192 u16 16) u80 80),Z2965,Z2965⟩⟩,⟨⟨Z512,(R Z4463 u126 126),Z512,Z512⟩,⟨(R Z1407 u95 95),Z5434,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R Z6342 u16 16) u80 80),(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨Z3370,(R (R Z7430 u16 16) u80 80),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3645,(R (R Z7666 u40 40) u64 64),(R u65 Z32 65)⟩,⟨Z926,Z4775,Z926,Z926⟩,⟨Z1737,(R (R Z5604 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u113 Z2513 113),Z6751,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1124,(R (R Z5098 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1930,(R (R (R Z5784 u56 56) u120 120) u126 126),Z1930,Z1930⟩,⟨(R u113 Z2720 113),Z6949,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4223 u103 103),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1307,Z5240,Z1307,Z1307⟩,⟨Z2144,(R Z6098 u64 64),Z2144,Z2144⟩,⟨(R u127 Z3038 127),(R (R Z7271 u40 40) u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z558,(R Z4547 u126 126),Z558,Z558⟩,⟨Z1440,Z5468,Z1440,Z1440⟩,⟨(R u109 Z2317 109),Z6414,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3437,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R Z7708 u40 40),(R u65 Z65 65)⟩,⟨(R u84 Z972 84),Z4815,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1771,Z5638,Z1771,Z1771⟩,⟨(R u49 Z2530 49),Z6793,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z275,Z3983,Z275,Z275⟩,⟨Z1169,Z5132,Z1169,Z1169⟩,⟨Z1962,(R (R (R (R Z5833 u56 56) u103 103) u120 120) u126 126),Z1962,Z1962⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7015 u40 40) u64 64),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z403 u80 80),Z4332,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1341,Z5272,Z1341,Z1341⟩,⟨(R u108 Z2177 108),Z6178,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3180 u64 64),Z7350,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4604,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5501 u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6498,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3491,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3739,(R Z7765 u64 64),(R u1 Z102 1)⟩,⟨(R u84 Z1030 84),Z4849,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1828,(R (R Z5685 u103 103) u126 126),Z1828,Z1828⟩,⟨(R u49 Z2577 49),(R Z6840 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z294,(R (R Z4036 u56 56) u120 120),Z294,Z294⟩,⟨Z1201,(R Z5166 u103 103),Z1201,Z1201⟩,⟨Z1990,Z5939,Z1990,Z1990⟩,⟨(R u113 Z2921 113),(R Z7110 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4390 u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1374,(R (R Z5299 u56 56) u120 120),Z1374,Z1374⟩,⟨(R u108 Z2218 108),Z6270,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3320,(R (R Z7409 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R (R Z4659 u56 56) u120 120),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨(R u29 Z1556 29),(R Z5530 u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z6582,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3540,(R Z7556 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R Z7629 u64 64),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4754,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5570 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2485 u80 80),(R Z6686 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u84 Z173 84),Z3818,(R Z7841 u64 64),(R u84 Z173 84)⟩,⟨Z1091,Z5060,Z1091,Z1091⟩,⟨Z1863,(R Z5741 u126 126),Z1863,Z1863⟩,⟨(R u60 Z2636 60),(R Z6900 u64 64),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z343,(R (R Z4173 u56 56) u120 120),Z343,Z343⟩,⟨Z1254,Z5222,Z1254,Z1254⟩,⟨(R u45 Z2089 45),Z6046,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7199 u16 16) u80 80),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z4498 u56 56) u120 120),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1412 u95 95),(R Z5441 u126 126),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2298 45),Z6354,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3385,(R (R (R Z7436 u16 16) u40 40) u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3653,(R Z7684 u64 64),(R u1 Z37 1)⟩,⟨Z953,(R Z4782 u126 126),Z953,Z953⟩,⟨Z1752,(R (R Z5613 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u113 Z2517 113),Z6760,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1142 u94 94),Z5108,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1946 u40 40),Z5797,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2742,Z6968,Z2742,Z2742⟩⟩,⟨⟨Z380,Z4231,Z380,Z380⟩,⟨Z1318,Z5249,Z1318,Z1318⟩,⟨(R Z2159 u44 44),Z6114,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3049 u124 124),(R Z7291 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4559 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5477 u56 56) u120 120),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2324 109),Z6434,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,(R (R Z7458 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R Z7726 u64 64),(R u65 Z69 65)⟩,⟨(R u84 Z1018 84),(R (R Z4822 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1789,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2550 113),(R Z6805 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z282,Z3996,Z282,Z282⟩,⟨Z1178,Z5141,Z1178,Z1178⟩,⟨Z1966,(R (R (R Z5848 u56 56) u120 120) u126 126),Z1966,Z1966⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7071 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4340 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z5278,Z1349,Z1349⟩,⟨Z2182,Z6198,Z2182,Z2182⟩,⟨(R u127 Z3243 127),Z7367,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4608 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),Z5512,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z6526,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3498,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R Z7772 u40 40),(R u65 Z116 65)⟩,⟨(R u84 Z1034 84),(R (R Z4855 u56 56) u120 120),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u108 Z1846 108),(R Z5700 u126 126),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2587 49),Z6853,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z298,Z4124,Z298,Z298⟩,⟨Z1215,(R (R Z5174 u56 56) u120 120),Z1215,Z1215⟩,⟨(R Z1998 u40 40),Z5962,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2934 113),(R Z7136 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z491,(R (R Z4408 u56 56) u120 120),Z491,Z491⟩,⟨Z1383,Z5418,Z1383,Z1383⟩,⟨(R u108 Z2222 108),(R (R Z6302 u16 16) u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3328,(R (R Z7414 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z745 u16 16),(R Z4668 u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,Z5542,Z1606,Z1606⟩,⟨(R u109 Z2421 109),(R Z6606 u40 40),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3547,(R Z7577 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R Z7644 u40 40),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),(R (R Z4764 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5582 u56 56) u120 120) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6706 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z180,Z3830,Z180,Z180⟩,⟨Z1107,Z5067,Z1107,Z1107⟩,⟨(R u45 Z1873 45),(R Z5761 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6934 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4183 u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1278,Z5229,Z1278,Z1278⟩,⟨(R u109 Z2110 109),Z6062,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7235,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z528,(R Z4507 u126 126),Z528,Z528⟩,⟨(R u60 Z1417 60),(R (R Z5450 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2303 45),Z6378,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3395,(R (R Z7442 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,Z7694,(R u1 Z41 1)⟩,⟨(R Z959 u20 20),Z4803,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1756,(R (R Z5621 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2522,(R (R Z6782 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z256,Z3877,Z256,Z256⟩,⟨(R Z1147 u94 94),Z5117,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z1950 u40 40),(R Z5805 u126 126),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2752,(R Z6981 u64 64),Z2752,Z2752⟩⟩,⟨⟨Z386,(R (R Z4240 u56 56) u120 120),Z386,Z386⟩,⟨Z1327,(R (R Z5254 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u108 Z2165 108),Z6134,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u60 Z3067 60),(R (R Z7298 u16 16) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4576 u56 56) u120 120),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1471 29),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2330 45),Z6458,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3460,(R (R (R Z7463 u16 16) u40 40) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7740 u64 64),Z88⟩,⟨(R u84 Z1022 84),(R Z4830 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1812 u103 103),Z5658,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),(R Z6817 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z286,Z4016,Z286,Z286⟩,⟨Z1187,(R Z5146 u126 126),Z1187,Z1187⟩,⟨Z1970,Z5879,Z1970,Z1970⟩,⟨(R (R Z2809 u56 56) u63 63),(R (R Z7076 u16 16) u80 80),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4353 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1356 u94 94),(R Z5285 u103 103),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2207,Z6218,Z2207,Z2207⟩,⟨(R u127 (R (R Z3260 u95 95) u125 125) 127),(R (R Z7376 u40 40) u64 64),(R u127 (R (R Z3260 u95 95) u125 125) 127),(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩⟩,⟨⟨Z689,(R Z4627 u103 103),Z689,Z689⟩,⟨(R u29 Z1505 29),(R Z5519 u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2381 u126 126),Z6546,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3505,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,(R Z7786 u64 64),(R u65 Z126 65)⟩,⟨(R u84 Z1038 84),(R Z4868 u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1850,Z5718,Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R Z6859 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z308,Z4138,Z308,Z308⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5183 u56 56) u120 120),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2003,Z5982,Z2003,Z2003⟩,⟨(R u60 Z2947 60),(R Z7148 u40 40),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z503,Z4442,Z503,Z503⟩,⟨Z1390,(R Z5423 u103 103),Z1390,Z1390⟩,⟨Z2235,(R (R Z6314 u16 16) u80 80),Z2235,Z2235⟩,⟨Z3337,(R (R Z7419 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z750,(R (R Z4680 u56 56) u120 120),Z750,Z750⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5549 u126 126),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R Z6622 u40 40),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3564,(R Z7596 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7662 u40 40),(R u65 Z28 65)⟩,⟨(R u84 Z921 84),Z4771,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1725,Z5592,Z1725,Z1725⟩,⟨(R u113 Z2509 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3855,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1116,Z5089,Z1116,Z1116⟩,⟨(R u109 Z1906 109),(R Z5772 u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2708 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,Z4196,Z354,Z354⟩,⟨(R u93 Z1292 93),Z5235,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6082,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3007 60),(R Z7264 u64 64),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z554,Z4527,Z554,Z554⟩,⟨(R u12 Z1425 12),Z5458,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2312 45),Z6394,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3417,(R (R Z7447 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,Z7703,(R u1 Z45 1)⟩,⟨(R u84 Z968 84),(R (R Z4809 u56 56) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1762,(R (R Z5630 u103 103) u126 126),Z1762,Z1762⟩,⟨(R u49 Z2526 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z265,Z3938,Z265,Z265⟩,⟨Z1158,(R (R Z5123 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1956,(R Z5823 u103 103),Z1956,Z1956⟩,⟨(R Z2757 u56 56),Z7006,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z398,Z4314,Z398,Z398⟩,⟨Z1331,Z5262,Z1331,Z1331⟩,⟨(R u108 Z2173 108),Z6154,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7305 u16 16) u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4596,(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1475 29),(R Z5492 u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2334 45),Z6478,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R Z7745 u40 40),(R u1 Z92 1)⟩,⟨(R u84 Z1026 84),Z4838,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1817 u103 103),Z5674,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),Z6830,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,Z4032,Z290,Z290⟩,⟨(R Z1196 u95 95),(R Z5155 u126 126),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1974,Z5907,Z1974,Z1974⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z459,(R Z4363 u126 126),Z459,Z459⟩,⟨Z1365,(R (R Z5290 u103 103) u126 126),Z1365,Z1365⟩,⟨(R Z2212 u44 44),Z6246,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z7403 u16 16) u40 40) u80 80),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4643 u103 103) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1509 29),Z5525,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2386 45),Z6562,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3531,(R Z7521 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R Z7805 u40 40),(R u65 Z130 65)⟩,⟨Z1042,(R (R (R Z4879 u56 56) u103 103) u120 120),Z1042,Z1042⟩,⟨(R u108 Z1855 108),(R Z5725 u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2605 113),Z6874,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z321,Z4156,Z321,Z321⟩,⟨(R u84 Z1232 84),Z5210,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2074,(R Z5998 u40 40),Z2074,Z2074⟩,⟨(R u60 Z2957 60),(R Z7171 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4454 u56 56) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1400,(R (R Z5427 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u108 Z2273 108),(R (R Z6326 u16 16) u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3352,(R (R Z7425 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z776 u95 95),(R (R Z4695 u56 56) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R Z5555 u56 56) u120 120),(R (R (R Z1653 u80 80) u94 94) u95 95),(R (R (R Z1653 u80 80) u94 94) u95 95)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),Z6654,(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3579,(R Z7607 u40 40),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7622 u64 64),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4716 u56 56) u120 120) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1659,(R (R Z5564 u103 103) u126 126),Z1659,Z1659⟩,⟨(R u108 Z2473 108),Z6674,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u12 Z152 12),Z3811,(R Z7813 u40 40),(R u12 Z152 12)⟩,⟨(R u93 Z1077 93),(R (R Z4894 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,(R Z5736 u126 126),Z1860,Z1860⟩,⟨(R u113 Z2616 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z332,Z4164,Z332,Z332⟩,⟨Z1241,Z5217,Z1241,Z1241⟩,⟨(R Z2082 u120 120),Z6034,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z2971,(R (R (R Z7194 u16 16) u40 40) u80 80),Z2971,Z2971⟩⟩,⟨⟨(R u12 Z513 12),(R Z4464 u126 126),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1408 u95 95),Z5436,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R Z6343 u16 16) u80 80),(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨Z3373,(R (R Z7432 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R Z7677 u64 64),(R u65 Z34 65)⟩,⟨Z927,(R Z4776 u103 103),Z927,Z927⟩,⟨Z1749,(R Z5609 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2514 113),Z6755,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1125,(R Z5100 u126 126),Z1125,Z1125⟩,⟨Z1931,(R Z5790 u103 103),Z1931,Z1931⟩,⟨(R u113 Z2726 113),(R Z6951 u40 40),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4224 u103 103),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1309,Z5241,Z1309,Z1309⟩,⟨Z2156,Z6102,Z2156,Z2156⟩,⟨(R u127 Z3042 127),(R Z7282 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4548 u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u84 Z1441 84),(R (R Z5469 u56 56) u120 120),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),(R Z6418 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3439,(R (R (R Z7453 u16 16) u40 40) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R Z7709 u40 40),(R u65 Z66 65)⟩,⟨Z979,Z4816,Z979,Z979⟩,⟨Z1782,(R (R Z5639 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2531 49),Z6797,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z276,Z3984,Z276,Z276⟩,⟨Z1170,(R (R Z5134 u56 56) u120 120),Z1170,Z1170⟩,⟨Z1963,(R (R Z5839 u56 56) u120 120),Z1963,Z1963⟩,⟨(R Z2783 u120 120),(R Z7060 u40 40),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z404 u80 80),Z4334,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1342,(R (R Z5273 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u108 Z2178 108),Z6182,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3181 u64 64),(R Z7352 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4605 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),(R (R (R Z5504 u56 56) u120 120) u126 126),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),(R Z6502 u40 40),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3493,(R (R Z7479 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R Z7767 u64 64),(R u1 Z103 1)⟩,⟨(R u84 Z1031 84),Z4850,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1834,(R (R Z5689 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u49 Z2578 49),(R Z6847 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z295,(R Z4043 u126 126),Z295,Z295⟩,⟨Z1203,(R Z5167 u103 103),Z1203,Z1203⟩,⟨Z1994,Z5947,Z1994,Z1994⟩,⟨(R u113 Z2927 113),(R Z7117 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4392 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1375,(R Z5301 u126 126),Z1375,Z1375⟩,⟨(R u108 Z2219 108),Z6278,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3323,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R (R Z4660 u56 56) u120 120),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u29 Z1564 29),(R Z5534 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6586,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3542,Z7558,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z7634,(R u65 Z21 65)⟩,⟨Z883,Z4755,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5573 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),Z6690,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z174,Z3821,Z7843,Z174⟩,⟨Z1095,Z5062,Z1095,Z1095⟩,⟨(R u108 Z1864 108),(R (R Z5743 u56 56) u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z6902 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z347,(R (R Z4174 u56 56) u120 120),Z347,Z347⟩,⟨(R u29 Z1255 29),Z5224,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2095 45),Z6050,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7200 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4499 u56 56) u120 120),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1413,Z5445,Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z6358,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3390,(R (R Z7438 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,Z7688,(R u1 Z38 1)⟩,⟨Z954,Z4799,Z954,Z954⟩,⟨Z1753,(R Z5615 u126 126),Z1753,Z1753⟩,⟨(R u113 Z2518 113),(R Z6771 u40 40),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨(R Z1143 u94 94),Z5109,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1947 u40 40),(R (R Z5798 u56 56) u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2743,(R Z6970 u64 64),Z2743,Z2743⟩⟩,⟨⟨Z382,Z4232,Z382,Z382⟩,⟨Z1321,(R Z5250 u103 103),Z1321,Z1321⟩,⟨(R Z2160 u44 44),Z6118,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z3054 60),(R (R Z7293 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z563 u76 76),Z4563,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1468 29),(R Z5479 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z6442,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,(R (R Z7459 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R Z7731 u64 64),(R u65 Z70 65)⟩,⟨(R u84 Z1019 84),(R Z4824 u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1791,Z5654,Z1791,Z1791⟩,⟨(R u113 Z2551 113),(R Z6810 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,Z4007,Z283,Z283⟩,⟨Z1181,Z5142,Z1181,Z1181⟩,⟨Z1967,(R (R Z5853 u56 56) u120 120),Z1967,Z1967⟩,⟨Z2787,(R (R Z7072 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z414 1),Z4344,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1353,Z5279,Z1353,Z1353⟩,⟨Z2187,(R Z6202 u40 40),Z2187,Z2187⟩,⟨(R u127 Z3245 127),(R Z7372 u40 40),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4615 u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z5514,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),(R Z6530 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3500,(R (R Z7484 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R Z7773 u40 40),(R u65 Z117 65)⟩,⟨(R u84 Z1035 84),(R Z4860 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1847,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1847,Z1847⟩,⟨(R u49 Z2588 49),(R Z6855 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z299,Z4131,Z299,Z299⟩,⟨(R Z1222 u20 20),(R Z5176 u126 126),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R Z1999 u40 40),(R (R Z5970 u16 16) u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2939 113),(R Z7137 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z492,(R Z4416 u126 126),Z492,Z492⟩,⟨Z1384,Z5419,Z1384,Z1384⟩,⟨(R u108 Z2223 108),(R (R Z6306 u16 16) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3331,(R (R (R Z7415 u16 16) u40 40) u80 80),Z3331,Z3331⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4677 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1627 u16 16),(R Z5543 u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R Z6610 u40 40),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3559,(R Z7580 u40 40),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R Z7651 u64 64),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),(R Z4766 u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5587,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3841,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1108,Z5068,Z1108,Z1108⟩,⟨(R u45 Z1880 45),(R Z5762 u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2681,(R (R Z6936 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R Z351 u103 103),(R Z4184 u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1281 93),Z5230,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z6066,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2999,(R Z7237 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z531,(R Z4508 u126 126),Z531,Z531⟩,⟨(R u12 Z1419 12),(R Z5452 u126 126),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2304 45),Z6382,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3397,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3674,(R Z7696 u64 64),(R u1 Z42 1)⟩,⟨(R Z960 u20 20),Z4804,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1759,(R Z5623 u126 126),Z1759,Z1759⟩,⟨(R u49 Z2523 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z261,Z3878,Z261,Z261⟩,⟨Z1148,Z5118,Z1148,Z1148⟩,⟨Z1951,(R (R Z5807 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2753,(R Z6984 u40 40),Z2753,Z2753⟩⟩,⟨⟨Z389,(R Z4246 u126 126),Z389,Z389⟩,⟨Z1328,(R Z5256 u126 126),Z1328,Z1328⟩,⟨(R u108 Z2166 108),(R Z6138 u40 40),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z7299 u16 16) u40 40) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4583 u126 126),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1472 29),(R (R Z5486 u103 103) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2331 45),(R Z6462 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3462,(R (R (R Z7464 u16 16) u40 40) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3721,(R Z7742 u40 40),(R u1 Z89 1)⟩,⟨(R u84 Z1023 84),Z4831,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R Z1813 u103 103),(R (R Z5659 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),(R Z6821 u40 40),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z287,(R Z4019 u103 103),Z287,Z287⟩,⟨Z1190,Z5150,Z1190,Z1190⟩,⟨Z1971,Z5883,Z1971,Z1971⟩,⟨(R Z2810 u56 56),(R (R Z7077 u16 16) u80 80),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4354 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1358 u94 94),(R Z5286 u103 103),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2209,(R (R Z6234 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),(R (R Z7399 u16 16) u80 80),(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4634 u56 56) u103 103) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),Z5522,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2382,Z6550,Z2382,Z2382⟩,⟨Z3506,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R Z7790 u64 64),(R u65 Z127 65)⟩,⟨(R u84 Z1039 84),(R (R Z4872 u56 56) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1851,Z5719,Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R Z6860 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z309,Z4144,Z309,Z309⟩,⟨(R u84 Z1228 84),(R Z5185 u126 126),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2067,Z5986,Z2067,Z2067⟩,⟨(R u60 Z2949 60),(R (R Z7151 u40 40) u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z504,Z4444,Z504,Z504⟩,⟨Z1394,Z5424,Z1394,Z1394⟩,⟨Z2241,(R (R (R Z6317 u16 16) u40 40) u80 80),Z2241,Z2241⟩,⟨Z3339,(R (R Z7421 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R (R Z771 u80 80) u95 95),(R Z4687 u126 126),(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5551 u103 103),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6625 u40 40) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3566,(R Z7597 u40 40),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7663 u40 40),(R u65 Z29 65)⟩,⟨(R u84 Z922 84),Z4772,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1734,(R (R Z5594 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u113 Z2510 113),(R Z6740 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3858,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1117,Z5090,Z1117,Z1117⟩,⟨(R u109 Z1917 109),(R (R Z5775 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2713 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z356,Z4204,Z356,Z356⟩,⟨(R u93 Z1293 93),Z5237,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z6086,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3009 60),(R Z7266 u40 40),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z555,(R (R Z4538 u56 56) u120 120),Z555,Z555⟩,⟨(R u60 Z1426 60),Z5459,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2313 109),(R Z6398 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3432,(R (R Z7448 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3682,(R Z7704 u64 64),(R u65 Z62 65)⟩,⟨(R u84 Z969 84),(R Z4811 u126 126),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1763,Z5633,Z1763,Z1763⟩,⟨(R u49 Z2527 49),(R (R Z6788 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z267,Z3954,Z267,Z267⟩,⟨Z1160,(R Z5125 u126 126),Z1160,Z1160⟩,⟨Z1957,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1957,Z1957⟩,⟨Z2770,(R Z7008 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z400 u80 80),Z4316,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1335,Z5263,Z1335,Z1335⟩,⟨(R u108 Z2174 108),Z6162,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4599,(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1476 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2335 45),(R Z6489 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3467,(R (R Z7474 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,(R Z7746 u40 40),(R u1 Z99 1)⟩,⟨(R u84 Z1027 84),Z4840,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1818,(R (R Z5676 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2574,(R Z6831 u40 40),Z2574,Z2574⟩⟩,⟨⟨Z291,(R (R Z4033 u56 56) u120 120),Z291,Z291⟩,⟨(R Z1198 u95 95),Z5159,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z1975,Z5915,Z1975,Z1975⟩,⟨Z2893,(R Z7094 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z460 12),(R Z4364 u126 126),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1368,(R (R Z5294 u56 56) u120 120),Z1368,Z1368⟩,⟨(R Z2213 u44 44),Z6254,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3317,(R (R Z7405 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z696,(R (R Z4644 u103 103) u126 126),Z696,Z696⟩,⟨(R u29 Z1510 29),Z5526,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2393 45),(R Z6566 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3533,(R Z7530 u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R (R Z7807 u40 40) u64 64),Z139⟩,⟨(R u29 Z1044 29),(R (R Z4881 u103 103) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1856,(R Z5726 u103 103),Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z6875,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z323,(R Z4159 u103 103),Z323,Z323⟩,⟨(R u84 Z1233 84),Z5211,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R Z2077 u103 103) u120 120),Z6010,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u60 Z2958 60),(R Z7172 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4455 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1401,(R Z5429 u126 126),Z1401,Z1401⟩,⟨(R u108 Z2279 108),(R (R Z6330 u16 16) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3353,(R (R (R Z7426 u16 16) u40 40) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4696 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5557 u126 126),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u108 Z2466 108),Z6658,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3589,(R Z7608 u40 40),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35055 ok35055)
