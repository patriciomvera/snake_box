import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s31639 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539285) (lf 101166076067876) (lf 57349)) (node (lf 1368103) (lf 900812289282998288) (lf 1368103) (lf 1368103)) (node (lf 1035945575462789314) (lf 9298167914032467279916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798631) (lf 138003206160422) (lf 7986798631) (lf 7986798631))) (node (node (lf 22541666230281) (lf 94562496643088) (lf 6789149506826970382372) (lf 22541666230281)) (node (lf 26941055082509) (lf 7084306412609045069848) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104501263) (lf 16912449614) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958121) (lf 140754334302278) (lf 1958121) (lf 1958121))) (node (node (lf 26939175854093) (lf 864783498371137576) (lf 1071975471724216388) (lf 26939175854093)) (node (lf 101716973625493) (lf 774706002561171486) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804250415303) (lf 16845471756) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304224719085) (lf 8560117987306438590472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1261021641035644936) (lf 15033172035) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953559213) (lf 7379508369780556333096) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1130538756333289492) (lf 15101321431) (lf 15101321431)) (node (lf 3309861) (lf 1153051256375050252) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3195235) (lf 12348489776) (lf 1335443)) (node (lf 1384489) (lf 864786790262095888) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 8265006131814288850990) (lf 14564270279) (lf 14564270279)) (node (lf 15638257833) (lf 14496784432) (lf 15638257833) (lf 15638257833))) (node (node (lf 900803497552822404) (lf 5234778128) (lf 1062968270321975332) (lf 900803497552822404)) (node (lf 61026184060971) (lf 95667712540696) (lf 61026184060971) (lf 61026184060971)) (node (lf 14295916691) (lf 9298113881832055013440) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056519836713138) (lf 1130538761970434152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 864785697394393132) (lf 140753327816812) (lf 14161207443)) (node (lf 3825639449) (lf 810734799580200990) (lf 3825639449) (lf 3825639449)) (node (lf 119311441764505) (lf 1062934733606715404) (lf 119311441764505) (lf 119311441764505)) (node (lf 3162371) (lf 639588116121894924) (lf 3162371) (lf 3162371))) (node (node (lf 972878684850667656) (lf 918844288233209928) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1581121) (lf 9298059825442386935848) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 1130534358420930582) (lf 876645) (lf 876645)) (node (lf 3211569) (lf 738668407435853838) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074084997) (lf 3211631) (lf 135252279214136) (lf 11074084997)) (node (lf 57727112224777) (lf 14227767312) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 117659824472116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 1130531062167699512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167489035) (lf 878300893584719896) (lf 1071975469710950438) (lf 5167489035)) (node (lf 26941189365801) (lf 123155503644696) (lf 26941189365801) (lf 26941189365801)) (node (lf 117112149942421) (lf 698136016694919176) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135041812513980628) (lf 78074452492296) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117108257235077) (lf 864786790463569966) (lf 117108257235077) (lf 117108257235077)) (node (lf 516157) (lf 9298023791147809767454) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 85221681004558) (lf 1827037) (lf 1827037)) (node (lf 3178765) (lf 127552744914956) (lf 3178765) (lf 3178765))) (node (node (lf 999886538786652302) (lf 117660831105102) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 565315) (lf 98967589650476) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 15570526312) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 1071975468100337678) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 16376332404) (lf 4764852231)) (node (lf 1044936279962468516) (lf 1008918473160097808) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758980293) (lf 116561118134336) (lf 13758980293) (lf 13758980293)) (node (lf 139104127393965) (lf 1130537660042870852) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43432789811215) (lf 774708756708950046) (lf 17181638704) (lf 43432789811215)) (node (lf 1089970077883973778) (lf 6420223629252828135454) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1761367) (lf 1130512367248523272) (lf 1761367) (lf 1761367)) (node (lf 135805928259798) (lf 14496628744) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10256777027746147745798) (lf 954862087988478004) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1400987) (lf 7084324435803647606824) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 16845537300) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 118756651433996) (lf 3522841) (lf 3522841))) (node (node (lf 88255274378863047984037892) (lf 756691601501437968) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 7896071249239915102252) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 1130511269615927332) (lf 16443613413) (lf 16443613413)) (node (lf 3391821) (lf 9002839851673342902292) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 134151425392676) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1134999473395925008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575395639430) (lf 105564793733166) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 1130533259983028262) (lf 15638257863) (lf 15638257863))) (node (node (lf 79790579942186610048679940) (lf 98966985670672) (lf 1153012775078117412) (lf 79790579942186610048679940)) (node (lf 90671650296583557193433100) (lf 7895963151853741735960) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12322920480632667160590) (lf 138552827412566) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2105581) (lf 130856380489838) (lf 2105581) (lf 2105581))) (node (node (lf 1224988445433233416) (lf 92364211552291) (lf 1153049061109858372) (lf 1224988445433233416)) (node (lf 6936804533563976614036) (lf 9297933719155262193694) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 85221546786828) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345000124) (lf 972885280778911752) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 84122774184073) (lf 16913031292) (lf 84122774184073) (lf 84122774184073)) (node (lf 16980091053) (lf 105564391079976) (lf 16980091053) (lf 16980091053)) (node (lf 23623114846) (lf 738675561106538518) (lf 23623114846) (lf 23623114846)) (node (lf 3227943) (lf 91268994875406) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3342691) (lf 15570108464) (lf 872488965)) (node (lf 57727112241189) (lf 1135002771930857488) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 963865983540903982) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 129752774836272) (lf 7449976939) (lf 7449976939))) (node (node (lf 900812294652502148) (lf 116553870237712) (lf 1153055656032239652) (lf 900812294652502148)) (node (lf 61026049777679) (lf 8264925054926368129048) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 1135017065582280776) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 1130537662727225452) (lf 8389566549) (lf 8389566549))) (node (node (lf 5704425491) (lf 918841537910636588) (lf 140753998905462) (lf 5704425491)) (node (lf 3825541145) (lf 9297969747952281223198) (lf 3825541145) (lf 3825541145)) (node (lf 123709622493337) (lf 1098963530625744908) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227907) (lf 1152999579327774732) (lf 3227907) (lf 3227907))) (node (node (lf 1269899) (lf 963880284506996808) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702576) (lf 9298113868637915480104) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 11141341222) (lf 1892581) (lf 1892581)) (node (lf 3277107) (lf 1153012773601722382) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 127556503011396) (lf 13221601413)) (node (lf 57728185999369) (lf 900825483422728208) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772262603) (lf 7822284277342989189172) (lf 15772262603) (lf 15772262603)) (node (lf 13429788191944845393964) (lf 1130538758749208632) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 5167751181) (lf 878307490654584856) (lf 1153052357631524902) (lf 5167751181)) (node (lf 26941189333009) (lf 7822284261949826400280) (lf 26941189333009) (lf 26941189333009)) (node (lf 134704738771141) (lf 10402988040) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135041811574325428) (lf 8559928836122088685576) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 954846693886673028) (lf 963865983540813870) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1564861) (lf 918821190637289502) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 891797947900542990) (lf 1810587) (lf 1810587)) (node (lf 3211535) (lf 17181016076) (lf 3211535) (lf 3211535))) (node (node (lf 303139) (lf 1135023667417153620) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 7896017206044386557996) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 15973179502) (lf 7852597349) (lf 7852597349)) (node (lf 3260741) (lf 90169885884436) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 130857453863016) (lf 9597689991)) (node (lf 1400875) (lf 1135023662652096528) (lf 1400875) (lf 1400875)) (node (lf 14832738501) (lf 112163608428616) (lf 14832738501) (lf 14832738501)) (node (lf 7449960495) (lf 118760544624710) (lf 7449960495) (lf 7449960495))) (node (node (lf 43433863667727) (lf 13087522846) (lf 972885284000137272) (lf 43433863667727)) (node (lf 64325255864357) (lf 7379454321087469649950) (lf 64325255864357) (lf 64325255864357)) (node (lf 65427317907527) (lf 1130531058946473992) (lf 65427317907527) (lf 65427317907527)) (node (lf 7852597305) (lf 17180983304) (lf 7852597305) (lf 7852597305))) (node (node (lf 118208171532435) (lf 12886237248) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 8264916056523206393896) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 137998641790996) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 8707691942095406694412) (lf 3473693) (lf 3473693))) (node (node (lf 95119098552453) (lf 10603446288) (lf 95119098552453) (lf 95119098552453)) (node (lf 7822338331541218279556) (lf 900814488709169196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 1044925283906158628) (lf 16443547813) (lf 16443547813)) (node (lf 3539277) (lf 108861718052886) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 101166210285606) (lf 1597573)) (node (lf 127005338443943) (lf 864785690750451728) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259986953) (lf 116559910174766) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1130538757541249062) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869320014209030) (lf 1597456) (lf 1098968476816900132) (lf 79791760605869320014209030)) (node (lf 846771849111306380) (lf 6641602569237720039448) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1843405) (lf 7896125303430559924288) (lf 1843405) (lf 1843405)) (node (lf 7986913395) (lf 17181925592) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 1134999476013858856) (lf 1108004268877463622) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 7379481342685233922078) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571270) (lf 882790748511567884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640521278) (lf 1044953869933412360) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 119309428007063) (lf 105564055650368) (lf 119309428007063) (lf 119309428007063)) (node (lf 532543) (lf 117659019165736) (lf 532543) (lf 532543)) (node (lf 2883681) (lf 882790749182656534) (lf 2883681) (lf 2883681)) (node (lf 3326251) (lf 108861181181966) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3309929) (lf 16509747248) (lf 1409392645)) (node (lf 31338833174537) (lf 918833285130780688) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490495625) (lf 8265105211006091182126) (lf 13490495625) (lf 13490495625)) (node (lf 16040943819) (lf 138005084799024) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 123158389325840) (lf 1098969576328527910) (lf 11476770955)) (node (lf 131403384938639) (lf 810731501045317656) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 8265105227498765598796) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 140754334629998) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801155093) (lf 963864884029186092) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973658265) (lf 117658348077086) (lf 101716973658265) (lf 101716973658265)) (node (lf 1008925627905638552) (lf 140754333827084) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3482023) (lf 7305577262904345001996) (lf 3482023) (lf 3482023))) (node (node (lf 19059408908) (lf 112163272900684) (lf 19059408908) (lf 19059408908)) (node (lf 141300197728441) (lf 95669054717996) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 12349300792) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 1044913185855242254) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7231862348606289805445) (lf 3449251) (lf 14497136710) (lf 7231862348606289805445)) (node (lf 101716168335497) (lf 1008911876090232848) (lf 101716168335497) (lf 101716168335497)) (node (lf 1679437) (lf 7896125296833490157620) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 118760410406980) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 94567463469188) (lf 918817891968114712) (lf 1062950674377408560) (lf 94567463469188)) (node (lf 35737416605713) (lf 918817892102406168) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330671253) (lf 747682759421771784) (lf 121510330671253) (lf 121510330671253)) (node (lf 974935) (lf 972858892499451912) (lf 974935) (lf 974935))) (node (node (lf 954862087250813060) (lf 12080930868) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056381) (lf 963857187447881758) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 1130531059349127182) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 8707601870102859120652) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 774702701744422928) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 112161729380396) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 16510050422) (lf 7315693637) (lf 7315693637)) (node (lf 3227975) (lf 108861583835156) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10134610055) (lf 109964249595939) (lf 135255768875116) (lf 10134610055)) (node (lf 11611234443) (lf 7084261376612771282968) (lf 11611234443) (lf 11611234443)) (node (lf 15906480269) (lf 138551887888456) (lf 15906480269) (lf 15906480269)) (node (lf 13503516619794991923246) (lf 1062958374113345606) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 96217938911367) (lf 954852741804097566) (lf 1071975470918910008) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 7895963155152276619294) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12617996332616565440534) (lf 1130537656016338952) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2056435) (lf 7231871349203642138632) (lf 2056435) (lf 2056435))) (node (node (lf 963857191877664914) (lf 13690830915) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389140541) (lf 7084333443002902364200) (lf 8389140541) (lf 8389140541)) (node (lf 794719) (lf 891797948303196180) (lf 794719) (lf 794719)) (node (lf 3408159) (lf 1153029266142167052) (lf 3408159) (lf 3408159))) (node (node (lf 125905424130181) (lf 86866653331472) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 8265060173910305767468) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 91269867372582) (lf 7449944167) (lf 7449944167)) (node (lf 3539279) (lf 17181098006) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597575) (lf 3490145) (lf 130853024677926) (lf 1597575)) (node (lf 1035923583082487970) (lf 954857684640038928) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 13490512069) (lf 7379562416274619760686) (lf 13490512069) (lf 13490512069)) (node (lf 9076870068535266164902) (lf 107762541953072) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92919001325701) (lf 109962102112272) (lf 9076626836764408348708) (lf 92919001325701)) (node (lf 8707709974640019669132) (lf 774702704026288152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7718215763) (lf 1008911876090347584) (lf 7718215763) (lf 7718215763)) (node (lf 16443662547) (lf 1130534363923857512) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570224147) (lf 878297596391964716) (lf 1071984269159415912) (lf 5570224147)) (node (lf 35737953542169) (lf 98966650126366) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002144061472918) (lf 118757658820620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249050817) (lf 1153055654153191432) (lf 17249050817) (lf 17249050817))) (node (node (lf 119309428007049) (lf 1008911880586788928) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575599) (lf 7896071247040891846696) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 138003206029334) (lf 17248821469) (lf 17248821469)) (node (lf 3359023) (lf 130851414065166) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 3244397) (lf 14497022008) (lf 4630683653)) (node (lf 26940786647049) (lf 12885426192) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638143177) (lf 109963242962996) (lf 15638143177) (lf 15638143177)) (node (lf 68726792478797) (lf 1130511270958104632) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7453250302387237781643) (lf 756694357796782104) (lf 972885282792177702) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 112160387203096) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 119311307530437) (lf 1135030259721961550) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664461525) (lf 5460866824533992112136) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 99516071190675) (lf 810743593928343587) (lf 99516071190675) (lf 99516071190675)) (node (lf 105565532881048) (lf 864777995108745246) (lf 105565532881048) (lf 105565532881048)) (node (lf 778323) (lf 10403037198) (lf 778323) (lf 778323)) (node (lf 3211529) (lf 101164465455116) (lf 3211529) (lf 3211529))) (node (node (lf 1288081174635470862) (lf 963882483530252364) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 140750441922748) (lf 7822203208151649861676) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892515) (lf 13288824902) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 972885281181564942) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3391869) (lf 17181491270) (lf 2617319431)) (node (lf 128105521160357) (lf 954873077803057168) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 9298122882434240004148) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484301) (lf 1062957274601717828) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891447050372) (lf 1008913529116033048) (lf 127557845188656) (lf 918828891447050372)) (node (lf 1466419) (lf 1134990677303214104) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834406036) (lf 1130504670667014152) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577872102) (lf 9127198728) (lf 16577872102) (lf 16577872102))) (node (node (lf 47830836387863) (lf 878307492533633076) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056383) (lf 8265105202209998159902) (lf 2056383) (lf 2056383)) (node (lf 2056395) (lf 140747891392526) (lf 2056395) (lf 2056395)) (node (lf 3211543) (lf 972868788372684812) (lf 3211543) (lf 3211543))) (node (node (lf 1351717) (lf 864774695634010128) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 138550008840236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778560549) (lf 747687708499165220) (lf 6778560549) (lf 6778560549)) (node (lf 3457353) (lf 134150351650836) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355901063) (lf 107212584452112) (lf 135256305746036) (lf 13355901063)) (node (lf 15771984011) (lf 8264852997332330070040) (lf 15771984011) (lf 15771984011)) (node (lf 61028197556295) (lf 123158993305676) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040960233) (lf 1098987171132375110) (lf 16040960233) (lf 16040960233))) (node (node (lf 95668115988618) (lf 783718705078321192) (lf 972886384317087812) (lf 95668115988618)) (node (lf 134702322573461) (lf 6641602572536254922782) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441748119) (lf 698139315498287116) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436585663037500) (lf 118756382998536) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 13745439023113) (lf 14227767363) (lf 13745439023113) (lf 13745439023113)) (node (lf 499757) (lf 7895990182247599030312) (lf 499757) (lf 499757)) (node (lf 6376054815) (lf 1130531059751780372) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 1062968268711362572) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113757855906) (lf 783718697226534928) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217785703672605851654) (lf 1135001672419491884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986864231) (lf 1130511269750145062) (lf 7986864231) (lf 7986864231)) (node (lf 3375445) (lf 1044953870872936470) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90117) (lf 3359063) (lf 14496858148) (lf 90117)) (node (lf 56627600613383) (lf 918826688060915728) (lf 56627600613383) (lf 56627600613383)) (node (lf 963880284776317062) (lf 98967723868206) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6912794663) (lf 1044926383417786406) (lf 6912794663) (lf 6912794663))) (node (node (lf 40133852274697) (lf 107213926793232) (lf 8560036937906308562980) (lf 40133852274697)) (node (lf 59926672416805) (lf 7379454317788934766616) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197523471) (lf 123159530176596) (lf 61028197523471) (lf 61028197523471)) (node (lf 2105583) (lf 127557845606504) (lf 2105583) (lf 2105583))) (node (node (lf 26939175854089) (lf 900827139132686376) (lf 1098997069488488516) (lf 26939175854089)) (node (lf 134702591025317) (lf 7822194193255813709854) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311441649815) (lf 738675560435449868) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304224719037) (lf 9002839845076273135624) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1261038683667218452) (lf 15033983072) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 16980123837) (lf 7822230227550390878248) (lf 16980123837) (lf 16980123837)) (node (lf 15101321375) (lf 140754333892628) (lf 15101321375) (lf 15101321375)) (node (lf 3326245) (lf 1153056753933271052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3228003) (lf 13153894448) (lf 1597587)) (node (lf 26940786663461) (lf 900815587817930768) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012103) (lf 900815588220796974) (lf 15638012103) (lf 15638012103)) (node (lf 15638241449) (lf 16846094384) (lf 15638241449) (lf 15638241449))) (node (node (lf 900812293645844612) (lf 10939383824) (lf 1108004266595762212) (lf 900812293645844612)) (node (lf 26941189316623) (lf 7084333434206809341976) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309215443) (lf 8265105220901695832128) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 140754334580840) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 878307491996762156) (lf 140753462034542) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 7822230222052832739358) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622509721) (lf 1130533258238197772) (lf 123709622509721) (lf 123709622509721)) (node (lf 3187075) (lf 7305550241306580729868) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850651272) (lf 109964249645128) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11806208975238779568176) (lf 8265060171711282511912) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 1130537656955863062) (lf 876647) (lf 876647)) (node (lf 3244337) (lf 747675606690611214) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221568645) (lf 3244399) (lf 17181376568) (lf 13221568645)) (node (lf 31339370061833) (lf 14362001424) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663051) (lf 123157382692916) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590604) (lf 1130533261190987832) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3020038157) (lf 10200834072) (lf 1108004266729979942) (lf 3020038157)) (node (lf 35737416622125) (lf 138548666662936) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510599237829) (lf 1130481580922486792) (lf 121510599237829) (lf 121510599237829)) (node (lf 1135041812513980596) (lf 6124958618387998687240) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136316053) (lf 900827139535339566) (lf 117110136316053) (lf 117110136316053)) (node (lf 516147) (lf 900806792127774750) (lf 516147) (lf 516147)) (node (lf 1810643) (lf 1130504671069667342) (lf 1810643) (lf 1810643)) (node (lf 3195149) (lf 129751768203276) (lf 3195149) (lf 3195149))) (node (node (lf 999903581552459926) (lf 138546787237955) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 581699) (lf 7084360466799689891884) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 16846225512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 1153052356020912142) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 16510550134) (lf 2617434119)) (node (lf 1044928033423917192) (lf 1135019264605519888) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906480331) (lf 117660629778496) (lf 15906480331) (lf 15906480331)) (node (lf 9298226494919463764140) (lf 1130538759554515012) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 43433863553039) (lf 878296495940796446) (lf 140753058463792) (lf 43433863553039)) (node (lf 1482805) (lf 6641584558137745408030) (lf 1482805) (lf 1482805)) (node (lf 65426781003847) (lf 118757658787848) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986913385) (lf 127552476479496) (lf 7986913385) (lf 7986913385))) (node (node (lf 118207768879251) (lf 1008905283517022260) (lf 118207768879251) (lf 118207768879251)) (node (lf 2056363) (lf 7527046293573482151976) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 747682760227078164) (lf 16980386013) (lf 16980386013)) (node (lf 3375389) (lf 1044912086343614476) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414891845003001860) (lf 774706000279355408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377247941) (lf 8265006130714777223212) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 891802896575283236) (lf 15906676933) (lf 15906676933)) (node (lf 3440973) (lf 9002893894868871446548) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 135250937036836) (lf 1138821)) (node (lf 10847144904496058220550) (lf 783720896249823248) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1646665) (lf 109962840309806) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1071947981182058534) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760533807327459983364) (lf 107214463729680) (lf 828752495148138532) (lf 79791760533807327459983364)) (node (lf 90673421238059478307651596) (lf 8264898033328603856920) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920488879339945998) (lf 138553498501216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2105577) (lf 138004682965102) (lf 2105577) (lf 2105577))) (node (node (lf 1225005488064806924) (lf 92369916117032) (lf 1044953874094161990) (lf 1225005488064806924)) (node (lf 9002857885867424759972) (lf 6641611579735509680158) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 137998104920076) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513899808129212) (lf 1153029265873731592) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101715094462613) (lf 900825483422752832) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 109962437656616) (lf 1564735) (lf 1564735)) (node (lf 23623114846) (lf 85222217875478) (lf 23623114846) (lf 23623114846)) (node (lf 3260711) (lf 9529851918) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 15838576688) (lf 1409359877)) (node (lf 31339370061863) (lf 12080021520) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 1008901980485697582) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742763) (lf 138004547862576) (lf 7315742763) (lf 7315742763))) (node (node (lf 1006739467) (lf 116561319460880) (lf 828753594659766310) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 9297942723055982067736) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135158341) (lf 954875276826361932) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389566517) (lf 140754334613612) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677893637) (lf 94568939372588) (lf 1153055660595642472) (lf 1677893637)) (node (lf 11511056563710483300376) (lf 105563719991326) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 119311307448473) (lf 1130537656284774412) (lf 119311307448473) (lf 119311307448473)) (node (lf 3260675) (lf 81373255860236) (lf 3260675) (lf 3260675))) (node (node (lf 156134677839884) (lf 1008916280780783688) (lf 156134677839884) (lf 156134677839884)) (node (lf 1441187619047669808) (lf 9298122875837170237480) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 16845684774) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 882783596853985294) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3277173) (lf 134153572876356) (lf 11074183301)) (node (lf 101716168335525) (lf 918839882200645648) (lf 101716168335525) (lf 101716168335525)) (node (lf 13758980235) (lf 7896071253637961613364) (lf 13758980235) (lf 13758980235)) (node (lf 13429788191944442740780) (lf 140754334187576) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 81000834017446539126980612) (lf 900803493190197272) (lf 882806686598234160) (lf 81000834017446539126980612)) (node (lf 35737416622097) (lf 7896071238244798824472) (lf 35737416622097) (lf 35737416622097)) (node (lf 119311307415701) (lf 16845438984) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 81372987424776) (lf 2023543) (lf 2023543))) (node (node (lf 954862087250813074) (lf 1008913530592428078) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1548467) (lf 7822338308443889827870) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 1130512367651176462) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 6789140486433576091660) (lf 3244303) (lf 3244303))) (node (node (lf 319523) (lf 1135024762163740739) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 9297969755648862617644) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 16846274670) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 9932505108) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 135255500439656) (lf 10134560903)) (node (lf 3154485291) (lf 6346391613663047041048) (lf 3154485291) (lf 3154485291)) (node (lf 15906480325) (lf 13422411848) (lf 15906480325) (lf 15906480325)) (node (lf 7449927759) (lf 138003206422598) (lf 7449927759) (lf 7449927759))) (node (node (lf 81604190059559036492267526) (lf 864777994370547742) (lf 1153029269094957112) (lf 81604190059559036492267526)) (node (lf 64325255864341) (lf 7527028273677414498334) (lf 64325255864341) (lf 64325255864341)) (node (lf 52232641372183) (lf 1062934733338279944) (lf 52232641372183) (lf 52232641372183)) (node (lf 206716105818168) (lf 6789140484234552836104) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 118208171532423) (lf 12885450816) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 9297933724652820332584) (lf 4362575925) (lf 4362575925)) (node (lf 1135030266232471756) (lf 1130504671472320532) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3490077) (lf 9076626823570268815372) (lf 3490077) (lf 3490077))) (node (node (lf 125905692598437) (lf 864777994168942608) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 918828887218683948) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1062939682415673380) (lf 15369543845) (lf 15369543845)) (node (lf 3359055) (lf 14496743446) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 14496874534) (lf 1138823)) (node (lf 127004935774343) (lf 900814488306286608) (lf 127004935774343) (lf 127004935774343)) (node (lf 57729259970569) (lf 117659421818926) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 140754334040102) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760605869320014209028) (lf 105564055535632) (lf 140748494602276) (lf 79791760605869320014209028)) (node (lf 1062952877763674276) (lf 94568200896536) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1843401) (lf 9298077853035035983936) (lf 1843401) (lf 1843401)) (node (lf 7852679251) (lf 1062977065811017832) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 783720896249823267) (lf 140751985492038) (lf 3422724115)) (node (lf 9002857885867424645268) (lf 783713201815928862) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8191327264458147414166) (lf 1130511268005314572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014103650366) (lf 1108004264716713992) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 101715094446217) (lf 105558351306816) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228243487) (lf 123156577386536) (lf 4228243487) (lf 4228243487)) (node (lf 15101321433) (lf 1130511268676403222) (lf 15101321433) (lf 15101321433)) (node (lf 3375405) (lf 14496677902) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2483134469) (lf 3342697) (lf 2097200) (lf 2483134469)) (node (lf 57728185999399) (lf 98961281417232) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 9298122879135705120814) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 138005219033136) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 138549404860432) (lf 140748628820006) (lf 13624254603)) (node (lf 131404458745999) (lf 7896017195049270280216) (lf 131404458745999) (lf 131404458745999)) (node (lf 1531287650685304900) (lf 9298122895628379537484) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 139104664576213) (lf 1130538762775740532) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704425477) (lf 1008900885470511148) (lf 5704425477) (lf 5704425477)) (node (lf 106115288604825) (lf 123155906297886) (lf 106115288604825) (lf 106115288604825)) (node (lf 977398781112287384) (lf 698139315632504846) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3514795) (lf 90169349013516) (lf 3514795) (lf 3514795))) (node (node (lf 156134677839884) (lf 954875276826345539) (lf 156134677839884) (lf 156134677839884)) (node (lf 106115624304824) (lf 7084333445201925619756) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925351) (lf 16845832248) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 1062927584633159694) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3187075) (lf 127556637229126) (lf 1105927)) (node (lf 128105521160359) (lf 1135012667535654928) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551710789) (lf 963869282075787316) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 138003206406212) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112159649513604) (lf 918841536568459288) (lf 1098979471933243440) (lf 112159649513604)) (node (lf 35737416572945) (lf 7896125281440327368728) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 1130494775062216712) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798679) (lf 82472499068936) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 1008893184392675358) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 1062934733740933134) (lf 1728715) (lf 1728715)) (node (lf 3522833) (lf 9002749775282748817420) (lf 3522833) (lf 3522833))) (node (node (lf 1368227) (lf 783709901133381648) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 116559775957036) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 16846340214) (lf 7315693605) (lf 7315693605)) (node (lf 3293511) (lf 14496727060) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11208351879) (lf 112163272884259) (lf 17181802604) (lf 11208351879)) (node (lf 15772000427) (lf 711652309242986520) (lf 15772000427) (lf 15772000427)) (node (lf 121509793800333) (lf 13690847308) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943791) (lf 1130533262130511942) (lf 16040943791) (lf 16040943791))) (node (node (lf 783713206178758790) (lf 963857187447791646) (lf 1153049060304551992) (lf 783713206178758790)) (node (lf 101716973740197) (lf 8264898036627138740254) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248573974) (lf 1130538755527983112) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056427) (lf 9002758780282980319240) (lf 2056427) (lf 2056427))) (node (node (lf 963853893275631750) (lf 639011) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094074925) (lf 7379481348182792060968) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 1130512368053829652) (lf 6510338079) (lf 6510338079)) (node (lf 3473695) (lf 972886380558991372) (lf 3473695) (lf 3473695))) (node (node (lf 99517413499013) (lf 954849988058529808) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 954857684640317484) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986815079) (lf 137999849750566) (lf 7986815079) (lf 7986815079)) (node (lf 3162451) (lf 972867689532129302) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204363) (lf 3514795) (lf 134151559610406) (lf 1204363)) (node (lf 8486285992611741450374) (lf 1135001672419213328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119310502125765) (lf 864786791201767470) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 138001863180336) (lf 1908841) (lf 1908841))) (node (node (lf 110512261111941) (lf 109964249595920) (lf 972885282657959972) (lf 110512261111941)) (node (lf 1062952877763625100) (lf 7895981166252251250712) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 102158438002440724053245970) (lf 1135012667535769664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 1099005862830047336) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 810742501865848876) (lf 1099005866923688040) (lf 10134659219)) (node (lf 4362543157) (lf 7084360459103108497438) (lf 4362543157) (lf 4362543157)) (node (lf 9076798001593970114710) (lf 138003205947404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224555201) (lf 1153056753664835592) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 828746454143238280) (lf 1135012667535654947) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575583) (lf 8265006128515753967656) (lf 12953575583) (lf 12953575583)) (node (lf 17248821465) (lf 1044920335768289302) (lf 17248821465) (lf 17248821465)) (node (lf 3457327) (lf 134149948997646) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630814725) (lf 3309933) (lf 127555697705016) (lf 4630814725)) (node (lf 57727649128485) (lf 13422362640) (lf 57727649128485) (lf 57727649128485)) (node (lf 14564270217) (lf 112162266251316) (lf 14564270217) (lf 14564270217)) (node (lf 68726792478765) (lf 1130512370469748792) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 774708756306296856) (lf 972886382303821862) (lf 1155085)) (node (lf 1071961176664260750) (lf 10201186328) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771155) (lf 9298167937122211463254) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664461493) (lf 76974940848136) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 117108257235091) (lf 810743601377476654) (lf 117108257235091) (lf 117108257235091)) (node (lf 101716906541208) (lf 7822284265248361283614) (lf 101716906541208) (lf 101716906541208)) (node (lf 778315) (lf 16845488142) (lf 778315) (lf 778315)) (node (lf 3227913) (lf 107761535320076) (lf 3227913) (lf 3227913))) (node (node (lf 105014031999119) (lf 1008918477656555596) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441922744) (lf 7895990184446622285868) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 16845946950) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 972886380693209102) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764803079) (lf 3416479) (lf 15571026024) (lf 4764803079)) (node (lf 128104447385737) (lf 1135017065582231568) (lf 128104447385737) (lf 128104447385737)) (node (lf 1495254455082893380) (lf 109964048269376) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16980484269) (lf 1130533261996294212) (lf 16980484269) (lf 16980484269))) (node (node (lf 112161729912964) (lf 1134996726496591896) (lf 129756868476976) (lf 112161729912964)) (node (lf 11289920812058490978322) (lf 8265105198911463276568) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9002984002601856041108) (lf 882790748243132424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577872086) (lf 101164197019656) (lf 16577872086) (lf 16577872086))) (node (node (lf 47830433718279) (lf 900827139937992756) (lf 47830433718279) (lf 47830433718279)) (node (lf 1466539) (lf 9298122870339612098590) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 698140415546802196) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 8707610877302113878028) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 918817891967762448) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681079912863791333380) (lf 7527136367765052981292) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443580645) (lf 90170355744804) (lf 16443580645) (lf 16443580645)) (node (lf 3162443) (lf 135249863294996) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 89620801110032) (lf 17181868148) (lf 13356032135)) (node (lf 1417261) (lf 9297870665461944008728) (lf 1417261) (lf 1417261)) (node (lf 43435743043599) (lf 138552156323916) (lf 43435743043599) (lf 43435743043599)) (node (lf 17248936173) (lf 1130537660177088582) (lf 17248936173) (lf 17248936173))) (node (node (lf 95668115988614) (lf 810740302842593320) (lf 1153030369411907652) (lf 95668115988614)) (node (lf 103916265447589) (lf 94568603549726) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610110881991) (lf 1130484879725854732) (lf 122610110881991) (lf 122610110881991)) (node (lf 208915598835772) (lf 1044909887320358920) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 31337759301653) (lf 14228676692) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107757) (lf 8264925063722461151272) (lf 8389107757) (lf 8389107757)) (node (lf 778319) (lf 1130533258775068692) (lf 778319) (lf 778319)) (node (lf 3195173) (lf 1071975467966119948) (lf 3195173) (lf 3195173))) (node (node (lf 8412490009117514285188) (lf 810740295393411088) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 8265096202707324796972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 891803996086911014) (lf 7449927751) (lf 7449927751)) (node (lf 3391829) (lf 1098997066401480726) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 127554355527716) (lf 155653)) (node (lf 10846892702916925472774) (lf 92364211552272) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1035937878814244998) (lf 7527082325669036064814) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040927463) (lf 1130531060959739942) (lf 16040927463) (lf 16040927463))) (node (node (lf 40134926016521) (lf 95668450738192) (lf 8781397866791225835556) (lf 40134926016521)) (node (lf 59926672416781) (lf 756688305516773400) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920488879339946054) (lf 138552693194836) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17248919785) (lf 138004280311912) (lf 17248919785) (lf 17248919785))) (node (node (lf 26939175837705) (lf 918826693899681832) (lf 1108004268743245892) (lf 26939175837705)) (node (lf 134702591025301) (lf 7895981169550786134046) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415255) (lf 1130493675819008012) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345131228) (lf 9076626821371245559816) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1261038683667218440) (lf 16912449571) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12685058221) (lf 8264952085320225423400) (lf 12685058221) (lf 12685058221)) (node (lf 14967038111) (lf 10403102742) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 1153002877996924942) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 13288128560) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 918829986595848208) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512009) (lf 7896125293534955274286) (lf 13490512009) (lf 13490512009)) (node (lf 15638012073) (lf 127553751547952) (lf 15638012073) (lf 15638012073))) (node (node (lf 7379454317793297612932) (lf 13086867472) (lf 140751985213476) (lf 7379454317793297612932)) (node (lf 61026184060967) (lf 783709903281045528) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 9298122889031309770816) (lf 14430134419) (lf 14430134419)) (node (lf 8389566579) (lf 1071986464089030764) (lf 8389566579) (lf 8389566579))) (node (node (lf 1220629) (lf 900827139401121836) (lf 1108019663248212084) (lf 1220629)) (node (lf 4362543145) (lf 7896017198347805163550) (lf 4362543145) (lf 4362543145)) (node (lf 119311441666201) (lf 1071941932861472780) (lf 119311441666201) (lf 119311441666201)) (node (lf 3195139) (lf 972855594232954892) (lf 3195139) (lf 3195139))) (node (node (lf 1302683) (lf 954873077803057219) (lf 1302683) (lf 1302683)) (node (lf 11806208975238779568176) (lf 963862685006020648) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843811) (lf 11007123492) (lf 843811) (lf 843811)) (node (lf 3326257) (lf 972868788506902542) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 108864805060676) (lf 10000375941)) (node (lf 57728186064937) (lf 15033171984) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302231115) (lf 138550545711156) (lf 5302231115) (lf 5302231115)) (node (lf 13429788191944845590572) (lf 1130534360702631992) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5167521805) (lf 10939990040) (lf 140751985229862) (lf 5167521805)) (node (lf 26941189365777) (lf 7527136356769936703512) (lf 26941189365777) (lf 26941189365777)) (node (lf 134705007239381) (lf 698139315229851656) (lf 134705007239381) (lf 134705007239381)) (node (lf 1135041812513849524) (lf 639585917098639368) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117110136283269) (lf 918829992434565166) (lf 117110136283269) (lf 117110136283269)) (node (lf 516139) (lf 7822320294045380313118) (lf 516139) (lf 516139)) (node (lf 1810635) (lf 882790748645785614) (lf 1810635) (lf 1810635)) (node (lf 3244301) (lf 134149814779916) (lf 3244301) (lf 3244301))) (node (node (lf 999903581552459918) (lf 1008922877850550356) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 614467) (lf 7527082324569524437036) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 15838961772) (lf 1876069) (lf 1876069)) (node (lf 3195205) (lf 1153055654555844622) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764917767) (lf 3359103) (lf 2097368) (lf 4764917767)) (node (lf 1044936279962468488) (lf 116553870327824) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980237) (lf 123158187999296) (lf 13758980237) (lf 13758980237)) (node (lf 1957999) (lf 140750642962500) (lf 1957999) (lf 1957999))) (node (node (lf 43432789794827) (lf 810737553727979550) (lf 140753461166128) (lf 43432789794827)) (node (lf 31339638579221) (lf 92369580261406) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 138003205914632) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986913337) (lf 134149546344456) (lf 7986913337) (lf 7986913337))) (node (node (lf 118208171548823) (lf 1008913530995081268) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056347) (lf 774711500119310376) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 1130494775867523092) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 1098955282677366796) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414894044026257412) (lf 783713199668314128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 9298023798844391161900) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 1130512369127571492) (lf 15906676901) (lf 15906676901)) (node (lf 3457357) (lf 1153055654958497812) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3539291) (lf 17181212708) (lf 1204357)) (node (lf 10847144907794593103878) (lf 810742494416699408) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 112161863598126) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 1130534359494672422) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605864921497911300) (lf 286736) (lf 118758262046756) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 9297915701458217795608) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322920488879339913230) (lf 918839882334961728) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 140753462198504) (lf 138005085618292) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1225005488064806920) (lf 1008898681950502947) (lf 1062968272603676742) (lf 1225005488064806920)) (node (lf 9002857885867424759956) (lf 95668115193886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 828747552983023628) (lf 135804653068487) (lf 135804653068487)) (node (lf 9335178535360133824700) (lf 972886380290555912) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 101715094462601) (lf 918839888039215168) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592303) (lf 11274928168) (lf 4362592303) (lf 4362592303)) (node (lf 23623114846) (lf 137998776008726) (lf 23623114846) (lf 23623114846)) (node (lf 3309863) (lf 101164599672846) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 15972810800) (lf 2483101701)) (node (lf 26940786663433) (lf 864790088797028368) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270277) (lf 1135002771931119662) (lf 14564270277) (lf 14564270277)) (node (lf 16040960235) (lf 130852286480432) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 117653516083216) (lf 118758396264486) (lf 5033271307)) (node (lf 91277957943850287122169870) (lf 98966247473176) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 1135019264605536332) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 1130537662861443182) (lf 7852433461) (lf 7852433461))) (node (node (lf 3556974613) (lf 107213927071788) (lf 1153056760107286632) (lf 3556974613)) (node (lf 106115288703145) (lf 109961766567966) (lf 106115288703145) (lf 106115288703145)) (node (lf 123709622395033) (lf 1107970729880502284) (lf 123709622395033) (lf 123709622395033)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935))) (node (node (lf 19059081228) (lf 1135017065582231619) (lf 19059081228) (lf 19059081228)) (node (lf 1441187618913452080) (lf 9298167911833444024360) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1990885) (lf 1269808) (lf 1990885) (lf 1990885)) (node (lf 3277113) (lf 891790796242944014) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 135253084520516) (lf 13221666949)) (node (lf 92919941079177) (lf 105558351282192) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246155) (lf 9298023803242437673012) (lf 15772246155) (lf 15772246155)) (node (lf 16980484331) (lf 891820488761327684) (lf 16980484331) (lf 16980484331))) (node (node (lf 112711552835723) (lf 900827138058944536) (lf 118759604289584) (lf 112711552835723)) (node (lf 35737416605737) (lf 8265006119719660945432) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704738771093) (lf 738675560167014408) (lf 134704738771093) (lf 134704738771093)) (node (lf 974963) (lf 6051198663690790535176) (lf 974963) (lf 974963))) (node (node (lf 7822230218758660702340) (lf 1135002774548742190) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548459) (lf 9298077834343338311710) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 118757658837006) (lf 1827019) (lf 1827019)) (node (lf 3375377) (lf 7231862344203410636812) (lf 3375377) (lf 3375377))) (node (node (lf 352291) (lf 1135030262339436640) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 105564659515436) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 16375832692) (lf 7047258149) (lf 7047258149)) (node (lf 3162439) (lf 101165002326036) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 17181769832) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 6420178589958019465240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758931085) (lf 117661166649416) (lf 13758931085) (lf 13758931085)) (node (lf 7449927727) (lf 1044943975603830854) (lf 7449927727) (lf 7449927727))) (node (node (lf 81605370723237347941498886) (lf 900827138461597726) (lf 1153030368606601272) (lf 81605370723237347941498886)) (node (lf 64324987297813) (lf 756691604051656734) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1130533257969762312) (lf 65426780905495) (lf 65426780905495)) (node (lf 206715971502136) (lf 9002749773083725561864) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 711652314142883974) (lf 13087801408) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362575917) (lf 6641611585233067819048) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 882790749048438804) (lf 6510338135) (lf 6510338135)) (node (lf 3522845) (lf 972885281047347212) (lf 3522845) (lf 3522845))) (node (node (lf 99517145063557) (lf 900806791724777488) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670170696942895236) (lf 7822338316140471222316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9003074085041038983332) (lf 1130533259848810532) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408207) (lf 127553416003606) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 127554489745446) (lf 1204359)) (node (lf 127005338427527) (lf 918828887084204048) (lf 127005338427527) (lf 127005338427527)) (node (lf 1477237857281687620) (lf 123156980039726) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16577781927) (lf 101165472088112) (lf 16577781927) (lf 16577781927))) (node (node (lf 92919001325703) (lf 105557613084688) (lf 8560118002699601379364) (lf 92919001325703)) (node (lf 1062944631225090188) (lf 7084324427007554584600) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15034056904) (lf 954868679756595264) (lf 15034056904) (lf 15034056904)) (node (lf 7986896979) (lf 1130533264412213352) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570207763) (lf 783720904101576748) (lf 1153049061244076102) (lf 5570207763)) (node (lf 1515577) (lf 7895990176750040891422) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 891797947766325260) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720439936224313406) (lf 140751984984072) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 119307280490633) (lf 954868685058244672) (lf 119307280490633) (lf 119307280490633)) (node (lf 516143) (lf 138549740404776) (lf 516143) (lf 516143)) (node (lf 17248821471) (lf 891797948437413910) (lf 17248821471) (lf 17248821471)) (node (lf 3457325) (lf 127552879132686) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3178861) (lf 107764488110136) (lf 4630618117)) (node (lf 57727112241161) (lf 954862082686615568) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502109321) (lf 9298167915131978907694) (lf 119310502109321) (lf 119310502109321)) (node (lf 9224444023324234301610) (lf 17181925424) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 138546787147792) (lf 972878685722312742) (lf 11476787339)) (node (lf 855780147877691534) (lf 105563317338136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1531270608053633044) (lf 1008923970718318670) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 139104664576181) (lf 140754334679156) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5704687637) (lf 1135001675037114412) (lf 5704687637) (lf 5704687637)) (node (lf 864792845361676440) (lf 138549069316126) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1008925627905540248) (lf 698140415144149006) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3547567) (lf 91268860657676) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 954875284275494988) (lf 1302559) (lf 1302559)) (node (lf 1153027620231151800) (lf 7527055302971760164908) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 13154607172) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 140747018207246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 134153707094086) (lf 1006706695)) (node (lf 128104447402121) (lf 918844280247222288) (lf 128104447402121) (lf 128104447402121)) (node (lf 42336231399437) (lf 9298113875234985246772) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484325) (lf 1044942876092203076) (lf 16980484325) (lf 16980484325))) (node (node (lf 918828891447050372) (lf 954852741401444376) (lf 118760409694256) (lf 918828891447050372)) (node (lf 11215908654132681343016) (lf 8265060162915189489688) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9003002018649834406084) (lf 85221278351368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986896983) (lf 90169080578056) (lf 7986896983) (lf 7986896983))) (node (node (lf 17044108140563) (lf 864790088797028387) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564843) (lf 1134993975838097438) (lf 1564843) (lf 1564843)) (node (lf 2056403) (lf 1071941932995690510) (lf 2056403) (lf 2056403)) (node (lf 3195157) (lf 1153011673955860492) (lf 3195157) (lf 3195157))) (node (node (lf 1400995) (lf 810731499300257808) (lf 1400995) (lf 1400995)) (node (lf 42336097181701) (lf 117659287601196) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852564549) (lf 2097307) (lf 7852564549) (lf 7852564549)) (node (lf 3342663) (lf 127553281785876) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13355835527) (lf 83565232717840) (lf 135255903092846) (lf 13355835527)) (node (lf 11745452171) (lf 7822131139562495524888) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 116561923440716) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 1071965573368102982) (lf 16040911023) (lf 16040911023))) (node (node (lf 86871016292486) (lf 963877533244899358) (lf 1153055657374416952) (lf 86871016292486)) (node (lf 101716973740181) (lf 9297915704756752678942) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748167) (lf 140754333794312) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 1153012773199069192) (lf 2072701) (lf 2072701))) (node (node (lf 963857191877664902) (lf 1335374) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 499765) (lf 7527055300772736909352) (lf 499765) (lf 499765)) (node (lf 6376054863) (lf 138003206012948) (lf 6376054863) (lf 6376054863)) (node (lf 3490079) (lf 1153030365653811212) (lf 3490079) (lf 3490079))) (node (node (lf 125906229502117) (lf 1134993975837704208) (lf 125906229502117) (lf 125906229502117)) (node (lf 43435608825863) (lf 963864884029276204) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274567) (lf 1130504672680280102) (lf 7047274567) (lf 7047274567)) (node (lf 3277139) (lf 972868789043773462) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 135251071254566) (lf 1335435)) (node (lf 1035920284480454790) (lf 810743593928343568) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595147973) (lf 7822284274044454305838) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047028777) (lf 108862053597232) (lf 7047028777) (lf 7047028777))) (node (node (lf 110512261243017) (lf 112155286855696) (lf 972886382169604132) (lf 110512261243017)) (node (lf 1433647) (lf 8264916047727113371672) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 7896161332227578953792) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 1130537662458789992) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 810742495423397932) (lf 1108013066178445416) (lf 12013707411)) (node (lf 31339638497305) (lf 7379508364282998194206) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509781) (lf 1044920335097200652) (lf 123709622509781) (lf 123709622509781)) (node (lf 17248821441) (lf 78074720927756) (lf 17248821441) (lf 17248821441))) (node (node (lf 972861642219094152) (lf 1135012670153392192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819226783) (lf 900812289685913640) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942040) (lf 1130531059885998102) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522863) (lf 135249460641806) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9463472261) (lf 3342701) (lf 129754720993336) (lf 9463472261)) (node (lf 31338833158153) (lf 13690830864) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638012041) (lf 12080234548) (lf 15638012041) (lf 15638012041)) (node (lf 68726792429645) (lf 138003206307896) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1140957195) (lf 783709901133471768) (lf 1044953871946678310) (lf 1140957195)) (node (lf 1071961176664227982) (lf 116558433779736) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307530389) (lf 698134917183275016) (lf 119311307530389) (lf 119311307530389)) (node (lf 139104664330421) (lf 972854494452875272) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136283283) (lf 11678277678) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565532782744) (lf 7896071241543333707806) (lf 105565532782744) (lf 105565532782744)) (node (lf 680011) (lf 738675560569667598) (lf 680011) (lf 680011)) (node (lf 3293449) (lf 108861046964236) (lf 3293449) (lf 3293449))) (node (node (lf 122606218043535) (lf 1008918479804039244) (lf 122606218043535) (lf 122606218043535)) (node (lf 140750441906360) (lf 8264925065921484406828) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 1769627) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 1044953870336065550) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543626759) (lf 3441021) (lf 15839461484) (lf 1543626759)) (node (lf 128105521160329) (lf 112155421147152) (lf 128105521160329) (lf 128105521160329)) (node (lf 1495237412451287052) (lf 112163071557696) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906480301) (lf 1071964473856475204) (lf 15906480301) (lf 15906480301))) (node (node (lf 1171471) (lf 1134990677303123992) (lf 130856380121136) (lf 1171471)) (node (lf 12148170899) (lf 9298122867041077215256) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 1130511267736879112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 135805928259798) (lf 107761266884616) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47830836371475) (lf 918833290969448500) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466523) (lf 6420241649148895789096) (lf 1466523) (lf 1466523)) (node (lf 9224371956932425629850) (lf 1130485979774369812) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408153) (lf 1153012773467504652) (lf 3408153) (lf 3408153))) (node (node (lf 88253503491431971867082756) (lf 83568118398992) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 864785691690139692) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 137999715532836) (lf 15638241477) (lf 15638241477)) (node (lf 3244363) (lf 17181081620) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 92369915805712) (lf 17181884534) (lf 1122313)) (node (lf 26941055131661) (lf 6641584554839210524696) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556239) (lf 14362001486) (lf 61028197556239) (lf 61028197556239)) (node (lf 1958125) (lf 1107994370387132486) (lf 1958125) (lf 1958125))) (node (node (lf 783713206178758790) (lf 11274616867) (lf 1044953873959944260) (lf 783713206178758790)) (node (lf 103916265447573) (lf 7084324430306089467934) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653084887) (lf 698140415009931276) (lf 135804653084887) (lf 135804653084887)) (node (lf 208915598770236) (lf 1098953083654111240) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 31337759301641) (lf 14362632278) (lf 31337759301641) (lf 31337759301641)) (node (lf 1024061) (lf 9297942731852075089960) (lf 1024061) (lf 1024061)) (node (lf 6375989279) (lf 1130534358286712852) (lf 6375989279) (lf 6375989279)) (node (lf 3227941) (lf 140751985016844) (lf 3227941) (lf 3227941))) (node (node (lf 8412526037914533249156) (lf 11274616848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118210990497927) (lf 8265105209906579554348) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 1130512369261789222) (lf 7449927719) (lf 7449927719)) (node (lf 3424597) (lf 91270471270436) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 129753378816036) (lf 77978150488493595035746308)) (node (lf 10847144907794660253730) (lf 1008898681950502928) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 8486466154191170060422) (lf 7896017207143898185774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577798375) (lf 1062940781927301158) (lf 16577798375) (lf 16577798375))) (node (node (lf 40134926082057) (lf 107214061027344) (lf 9002758795676143108132) (lf 40134926082057)) (node (lf 59926403915789) (lf 7822176175558769311768) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322848423038629232654) (lf 123159664394326) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1941737) (lf 138004548747372) (lf 1941737) (lf 1941737))) (node (node (lf 10035244958226898321416) (lf 918841537642201128) (lf 140751985475652) (lf 10035244958226898321416)) (node (lf 134702322458773) (lf 8264916051025648255006) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116164807) (lf 747682759690207244) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131196) (lf 1153022668803866632) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1261038683667202056) (lf 16912769148) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 16980091061) (lf 9297969753449839362088) (lf 16980091061) (lf 16980091061)) (node (lf 1843297) (lf 16845553686) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 90169483231246) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3309923) (lf 1769520) (lf 1089541)) (node (lf 22542605918217) (lf 1008901980485435408) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 9298077843139431333934) (lf 128107668906183) (lf 128107668906183)) (node (lf 1049465172316979368) (lf 138004279394352) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 900812294652502150) (lf 116559171977232) (lf 1153049058962374692) (lf 900812294652502150)) (node (lf 61026184060943) (lf 7895990173451506008088) (lf 61026184060943) (lf 61026184060943)) (node (lf 8929188018558074372242) (lf 9298167925027583557696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566565) (lf 1130534364192292972) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677893651) (lf 918828892922937388) (lf 140753864687732) (lf 1677893651)) (node (lf 4362543129) (lf 8264952079822667284510) (lf 4362543129) (lf 4362543129)) (node (lf 123709622493385) (lf 1130534357749841932) (lf 123709622493385) (lf 123709622493385)) (node (lf 3219847) (lf 8707502790911056789516) (lf 3219847) (lf 3219847))) (node (node (lf 1269907) (lf 954873085252239432) (lf 1269907) (lf 1269907)) (node (lf 1441187619047702584) (lf 1008898681950814248) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 16845668388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195187) (lf 8560036925811680657422) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 14497120324) (lf 11074117765)) (node (lf 57727649128457) (lf 16912449552) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291179273090748661770) (lf 864790089736650804) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429720636300764741676) (lf 1130537659237564472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 42334217707533) (lf 864774695835664408) (lf 1153049059096592422) (lf 42334217707533)) (node (lf 35737416622121) (lf 864774696573861912) (lf 35737416622121) (lf 35737416622121)) (node (lf 121510599237781) (lf 1130484879457419272) (lf 121510599237781) (lf 121510599237781)) (node (lf 1103514964915290292) (lf 972855593964519432) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 810731505810817156) (lf 918841538044854318) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1414164371881738282) (lf 9298059819944828796958) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 2056413) (lf 1130511268139532302) (lf 2056413) (lf 2056413)) (node (lf 3162383) (lf 135249326424076) (lf 3162383) (lf 3162383))) (node (node (lf 8191210140077751713934) (lf 1135023665269669972) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 680003) (lf 7822230229749414133804) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 16846258284) (lf 7315726437) (lf 7315726437)) (node (lf 3227973) (lf 82473304375316) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 129757942218856) (lf 4765048839)) (node (lf 1044936279962452104) (lf 138546787237904) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 112713566560397) (lf 138551351017536) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449960527) (lf 140754334285892) (lf 7449960527) (lf 7449960527))) (node (node (lf 43432789794823) (lf 10940039198) (lf 140753863868464) (lf 43432789794823)) (node (lf 31339638464533) (lf 7084306415907579953182) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003799) (lf 1044920334828765192) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986815033) (lf 135249057988616) (lf 7986815033) (lf 7986815033))) (node (node (lf 118207768879239) (lf 1135006073083625524) (lf 118207768879239) (lf 118207768879239)) (node (lf 9224227824150015983770) (lf 7895981175048344272936) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 85222083657748) (lf 16980353237) (lf 16980353237)) (node (lf 3440925) (lf 140746883989516) (lf 3440925) (lf 3440925))) (node (node (lf 99517413531813) (lf 810734797835190288) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670172896167502018) (lf 7527172396562072010796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 138003206144036) (lf 16443547845) (lf 16443547845)) (node (lf 3490125) (lf 101165136543766) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 11140464678) (lf 1335429)) (node (lf 96218610196615) (lf 11543085072) (lf 96218610196615) (lf 96218610196615)) (node (lf 40136939708425) (lf 11677581358) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1130537658029604902) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605869319544422404) (lf 548880) (lf 1044925280483147812) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 6420241640352802766872) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679561) (lf 7822338327135587500096) (lf 1679561) (lf 1679561)) (node (lf 1990771) (lf 138005219836022) (lf 1990771) (lf 1990771))) (node (node (lf 1225005488064790536) (lf 1008898686447255592) (lf 1098997069622706246) (lf 1225005488064790536)) (node (lf 9002839869819446395028) (lf 7084333437505344225310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 1130504670935449612) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652382) (lf 1153030365385375752) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 119307280507017) (lf 918839882200670272) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592287) (lf 116559507521576) (lf 4362592287) (lf 4362592287)) (node (lf 23623114846) (lf 1130504671606538262) (lf 23623114846) (lf 23623114846)) (node (lf 3326247) (lf 107761669537806) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3228009) (lf 16375513136) (lf 4630585349)) (node (lf 57727649128487) (lf 900818886352863248) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638012101) (lf 8265096203806836424750) (lf 15638012101) (lf 15638012101)) (node (lf 15906726091) (lf 138004682096688) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 117660831105040) (lf 1044926379994775590) (lf 9597722763)) (node (lf 131404458746023) (lf 7084360455804573614104) (lf 131404458746023) (lf 131404458746023)) (node (lf 64327135158293) (lf 8265096220299510841420) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 1130538762373087342) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5704458261) (lf 954857689941966892) (lf 1153056760912593012) (lf 5704458261)) (node (lf 106115288703129) (lf 10603839518) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008925627905638600) (lf 140747891376140) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3449251) (lf 666609713886167052) (lf 3449251) (lf 3449251))) (node (node (lf 19059408916) (lf 1135017070347386952) (lf 19059408916) (lf 19059408916)) (node (lf 141300197744825) (lf 6641611587432091074604) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 2056240) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 118756785651726) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221798021) (lf 3424633) (lf 17181474884) (lf 13221798021)) (node (lf 128104447402149) (lf 954868679756480528) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053954476615417994) (lf 7822338320538517733428) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726061) (lf 1130512371275055172) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552835717) (lf 918823944382414872) (lf 1044936275599491120) (lf 112711552835717)) (node (lf 26941055115281) (lf 9298023787849274884120) (lf 26941055115281) (lf 26941055115281)) (node (lf 134705007206597) (lf 1130493675550572552) (lf 134705007206597) (lf 134705007206597)) (node (lf 974951) (lf 6124985639985762959368) (lf 974951) (lf 974951))) (node (node (lf 954862087049461892) (lf 1135014320159031342) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 954849988058923038) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 1044920335231418382) (lf 2056415) (lf 2056415)) (node (lf 3408145) (lf 972867688861040652) (lf 3408145) (lf 3408145))) (node (node (lf 417827) (lf 711652306021711888) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 109962706092076) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 16846323828) (lf 7852630117) (lf 7852630117)) (node (lf 3211591) (lf 107762072190996) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 134156257230956) (lf 13355786375)) (node (lf 11745468587) (lf 86871619387416) (lf 11745468587) (lf 11745468587)) (node (lf 14832738445) (lf 123158724870216) (lf 14832738445) (lf 14832738445)) (node (lf 7449731119) (lf 1130531063107223622) (lf 7449731119) (lf 7449731119))) (node (node (lf 96217938911371) (lf 107212987547678) (lf 1044953873154637880) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 7822176178857304195102) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672326) (lf 1130534357481406472) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2072827) (lf 1153011673687425032) (lf 2072827) (lf 2072827))) (node (node (lf 7895918115861830975622) (lf 13423370312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 532541) (lf 95668786282536) (lf 532541) (lf 532541)) (node (lf 6510338127) (lf 1130511268542185492) (lf 6510338127) (lf 6510338127)) (node (lf 3359007) (lf 8707745985290935238668) (lf 3359007) (lf 3359007))) (node (node (lf 125906229469349) (lf 918821190502694928) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670172895966150788) (lf 7896125292435443646508) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1071946881670430756) (lf 1892455) (lf 1892455)) (node (lf 3457359) (lf 135249997512726) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 129753513033766) (lf 1335431)) (node (lf 783718705347707014) (lf 94563234840592) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1477220814650114056) (lf 138550143057966) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15503777959) (lf 138001057775664) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370119) (lf 107215269134352) (lf 8707691955289546227748) (lf 110511187370119)) (node (lf 1062952877763674252) (lf 7527046284777389129752) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 963875879145553984) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1071984265065775208) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422740499) (lf 783720897659125804) (lf 1062977069904658536) (lf 3422740499)) (node (lf 35737953542185) (lf 8264925058224903012382) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076770979996205891734) (lf 1130512367516958732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17249050849) (lf 1153049057083326472) (lf 17249050849) (lf 17249050849))) (node (node (lf 119309428007061) (lf 963875879145439267) (lf 119309428007061) (lf 119309428007061)) (node (lf 516127) (lf 864783492666884136) (lf 516127) (lf 516127)) (node (lf 15101305049) (lf 1130512368188047382) (lf 15101305049) (lf 15101305049)) (node (lf 3506477) (lf 129751902421006) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483200005) (lf 3195245) (lf 108863999754296) (lf 2483200005)) (node (lf 31339370061861) (lf 1135006070465789968) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595131529) (lf 105565196386356) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 882806692436803640) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 138551552344080) (lf 8560118003799113007142) (lf 13624270987)) (node (lf 1071961176664260774) (lf 109961363914776) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1531287650685304852) (lf 1135024762163740750) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 134706483601589) (lf 140754334695542) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 83418980840614172431630340) (lf 1135014320024813612) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532881064) (lf 7527136360068471586846) (lf 105565532881064) (lf 105565532881064)) (node (lf 1008925627771322520) (lf 1130485979371716622) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3178761) (lf 9395634188) (lf 3178761) (lf 3178761))) (node (node (lf 1288081174635470870) (lf 963882476215304259) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1153027620231151800) (lf 783720898397323308) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 16845930564) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 972878684111699982) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 3375485) (lf 135253218738246) (lf 1543577607)) (node (lf 101716168319113) (lf 109956397858832) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710733) (lf 8265105214304626065460) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676909) (lf 1130531062973005892) (lf 15906676909) (lf 15906676909))) (node (node (lf 112161729912970) (lf 954846689523949592) (lf 118760543928368) (lf 112161729912970)) (node (lf 11215841098488869093392) (lf 963853888912998424) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8117540287063797563540) (lf 137997836484616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805928259798) (lf 91268592222216) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 17044108140551) (lf 864790095440904244) (lf 17044108140551) (lf 17044108140551)) (node (lf 1564827) (lf 9298113863140357341214) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1130534357884059662) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 7305658327697637818380) (lf 3277077) (lf 3277077))) (node (node (lf 1466531) (lf 10200743952) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 123156845821996) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564517) (lf 2097403) (lf 7852564517) (lf 7852564517)) (node (lf 3408201) (lf 129752305074196) (lf 3408201) (lf 3408201)))) (node (node (node (lf 11208417415) (lf 83567380201488) (lf 17181818990) (lf 11208417415)) (node (lf 15772016811) (lf 7895918115857467949080) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 117661435084876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 131407344877742) (lf 1130534361642156102) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95667109314694) (lf 774711505823563816) (lf 1153056756886061112) (lf 95667109314694)) (node (lf 134702322573477) (lf 6420241643651337650206) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415315) (lf 698136016963354636) (lf 135804250415315) (lf 135804250415315)) (node (lf 208915598835820) (lf 828737101985349640) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1253401) (lf 1597518) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 783718699374067752) (lf 8389107765) (lf 8389107765)) (node (lf 778327) (lf 1044920335634071572) (lf 778327) (lf 778327)) (node (lf 3522847) (lf 1044953870201847820) (lf 3522847) (lf 3522847))) (node (node (lf 6641602578041397330052) (lf 774711497837576208) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 47834057990151) (lf 1008900880974069804) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 882796796832153638) (lf 7047274535) (lf 7047274535)) (node (lf 3293523) (lf 118757322522646) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 17181229094) (lf 1597579)) (node (lf 1035923583015338118) (lf 11677319184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 7896071250339426730030) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 138001997414448) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 756688309476966532) (lf 112163272884240) (lf 1044953871812460580) (lf 756688309476966532)) (node (lf 26941189349415) (lf 6641611576436974796824) (lf 26941189349415) (lf 26941189349415)) (node (lf 16309199059) (lf 8265096213702441074752) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 1108013062084804712) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 11544059948) (lf 140753059381352) (lf 14161191059)) (node (lf 3825639465) (lf 7527082316872943042590) (lf 3825639465) (lf 3825639465)) (node (lf 119311441764553) (lf 1130531059214909452) (lf 119311441764553) (lf 119311441764553)) (node (lf 141304157438144) (lf 6051171644292049518604) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 972878684850667668) (lf 918844280247222339) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 105565935485086) (lf 7822320299542938452008) (lf 105565935485086) (lf 105565935485086)) (node (lf 843877) (lf 1130533258909286422) (lf 843877) (lf 843877)) (node (lf 3178801) (lf 17181032462) (lf 3178801) (lf 3178801)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 130854232637496) (lf 10000343173)) (node (lf 57728185999397) (lf 638992) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107668906121) (lf 116560312827956) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792429613) (lf 1044936279022436408) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3020005387) (lf 810737553325326360) (lf 1062968270456193062) (lf 3020005387)) (node (lf 8781505959233624260750) (lf 117657945423896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470319301) (lf 1130480481410842632) (lf 134704470319301) (lf 134704470319301)) (node (lf 134705544077493) (lf 1152998479547695112) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99516071190661) (lf 864786796906020910) (lf 99516071190661) (lf 99516071190661)) (node (lf 864792845361676440) (lf 8265006123018195828766) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 190221820510282) (lf 747682759824424974) (lf 190221820510282) (lf 190221820510282)) (node (lf 3326217) (lf 14496661516) (lf 3326217) (lf 3326217))) (node (node (lf 855771350710796430) (lf 117653516173379) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1597507) (lf 9297942734051098345516) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 2056408) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 1062968268845580302) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617368583) (lf 3473789) (lf 15973679214) (lf 2617368583)) (node (lf 828755251310133384) (lf 954875276826345488) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1495254455082893324) (lf 12885540928) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 139104127590573) (lf 1130534361507938372) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 25840603766799) (lf 1135014318682636312) (lf 135254426697776) (lf 25840603766799)) (node (lf 16308936883) (lf 6346436652957855711262) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834291348) (lf 891797947497889800) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577773782) (lf 108860778528776) (lf 16577773782) (lf 16577773782))) (node (node (lf 10256524826167014998022) (lf 918841538447507508) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 2056371) (lf 94569274638376) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 10403086356) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 828739301008605196) (lf 3424537) (lf 3424537))) (node (node (lf 88255274414894044227608610) (lf 954846689523597328) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943859833552900) (lf 7822284272944942678060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241445) (lf 882795697320525860) (lf 15638241445) (lf 15638241445)) (node (lf 3375437) (lf 828743699055116308) (lf 3375437) (lf 3375437)))) (node (node (node (lf 22541666164743) (lf 94568939094032) (lf 747687701318516772) (lf 22541666164743)) (node (lf 59926403964941) (lf 92369177608216) (lf 59926403964941) (lf 59926403964941)) (node (lf 61029271330887) (lf 15033172046) (lf 61029271330887) (lf 61029271330887)) (node (lf 17248936169) (lf 1130538759688732742) (lf 17248936169) (lf 17248936169))) (node (node (lf 9346855575561) (lf 11275624488) (lf 1062968272469459012) (lf 9346855575561)) (node (lf 134702859493557) (lf 7527046288075924013086) (lf 134702859493557) (lf 134702859493557)) (node (lf 122610110881943) (lf 10403020812) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436585663037500) (lf 140746615554056) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 31337759285257) (lf 14362894422) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 7084360464600666636328) (lf 12953559221) (lf 12953559221)) (node (lf 778271) (lf 1130537656821645332) (lf 778271) (lf 778271)) (node (lf 3260709) (lf 1153049057351761932) (lf 3260709) (lf 3260709))) (node (node (lf 8412526040113556504708) (lf 864783491727163408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044231) (lf 9298122878036193493036) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 118758397141030) (lf 7986798663) (lf 7986798663)) (node (lf 3473749) (lf 11006246948) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p31639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ec33b44ff89fe13e42ae529fa43a20aa912c2a5041114661e5841f2449145e28b854b0a31472603d91c8a53b148494dc49d0a294a6634b85e70b85489e2f384c9244d45761e4915ca52f17fc27683faa52b20c4047873d901e1cf2949c18f00d60292948c61300de101a947c03d24cd4a362ed8626a4230724908528783964a1a3a5c84d0e954a2e006800902d94a26004816ea50f17dc031820a88030f2c2005285839604440bd820b02c21e2c3adc8450eb54a0e12e843f014d0c4e03a8404861f0c4c1a5830ea36301ec8d8528182ca161428a527f8a02100293ed27d189a0dec5e1527d86e20dac1b68bca82eb40e40bf8fd282e305d400a81709fbb41ec80682ed1fb949ee7658ee505da3b5293cc1d1008e07da93bc38f0ae61c2a93ac329064a2aba364c11b028d1b1636485ad0d89217e06392070c820a2c42f879590921e52939c6ab0d5a3282938c5eb03fd1306260855ca4df02bc068526d8d2e1b0a0e2c34f0692160c0e248338f6a20ca0f0c1c900660a1c0f0526b815e03da934c0af01e5499e05780d48dbf1bbc38f46db8db616d436f516b834a45ac2ae421f83a6185410f52658732471a931c0f704e202bc14c526186aa0a4a92fc34d06aa0ee292ec293053609c4069525b815e034a92cc1a901a5495e05780f485eb0bd40a3525583aa09c4012523180b648c2929d1450666051a928c3990765493e00b85c2a49b180c1fcc3c307f1492e1e1806707f5212e422884aa4930d3c1b08290a48f074c30885c2a48b082c921c0fb0e6d490609084f9094d48fe128861100da086a91ec257052148ee91d8a370d5228d291dc6ab0d5a29a291cc08d0ef71dec91bc8550e711e8e42687a2a46b187c104923381f620aa3cfc8530f3d48c61e183f9011a48be3e688530e6d48b63718dcea457005400d80f4a45312cc42e87fd90a21ff2913c3c9086a489602183eca447170c378869d0ab948861938c5aa43f07248d581e4909f204c2c646eb90ba1bac397c72f109d0f6e1e083daa43b214c3e65005a43a487c80a82232009487e11d822f1ff948767ff90290452403a90dc1c903c1486603580a0a42f0ddc37c52138de2484a90ac7450ef9484e34c855ca4230b9c2e6803703c5483e35e8708a41b111422e40db82ca16140e340d781ae002c06d520b872603a40dc51f5871a47d2904c6b90d66170a903c37b0c821bf2385c58f07520ef640c881b0f79070e0d281c282a315a4385414b829600340a843bb83a201042f4830304ae07f2054c3bd06920eea053c0a90012029a902c04d07d11c9e2528023002a1454289861308091c9600387270e49480e318844e881301e420452018b1e1c4c8ffc86510211d7e428875e88130f2c2878613081147f62ee83e6a3f7074c129821ca3e3016c08291f1204947e62e681e0a3e3041402c805323e147761e591dca3e3403c30b91f0899f140420344bf897e133c2ae51f78c1608728fac37107511eb642287ac88070f2c20151f3883247528f8d1d50842409a8f7c3c903a2013c01251ed893a15728f5c41d23bd47a613782908eab21543aa483f90a620fa6abcd571aaa15728f3d1e3105947962f5804f07d51f2e40787caa3c721543bd46dd8d2e1b72201c5030842100a8f0c42323bf18248ea51dd8a06108420351db8236012c183814c8f07140436e472d8e5a1e0a05cc1a90171476605b80f4a3af0f2c20151d5879610128e9c60f239f185c15b51c98796473a3bbc1e900491cd63bb858f0e6a20723b7d1c90edd474633282baa2b71cc43b947efa2b61fba8e7c6170809473630a821ca397074c10f51c990ce20428e3c26f057547162b284d6a38746b42c751c183a6185c10f51bf893a13728dec7c70e8b21343a251bb87060ee23f5c8670fd51f2609b87c90eaf21143ab4839909a20e28dcc6970d8146de2b18387236b1bbc38551b390aa1f128d8c6170439200e4338802a35f1d9440947318e621fba8d6c859102546ae3e5880f0f0146a62b48476a34f0e048c151a58f5621443b351a382ca06828d0c7c510aa20b28cfc1a5035203d28cec26f056d466e2d486d8a333416c3749038a32f1ccc430519583621bf48c9c0bb0c6e460a8c8c60d0db1463e0408ed8a31b0e5c596518b90b245e28c4c381076545e61ba9178a30f0ccc1d95143865e450a8c2c1d503ae0d9a8c0d181074d460e1378296a30344fc389517f8dde0e24330870ca2fb1b8c82d517b80d2028c00580f4a2f31aac37d5177a2be0e9a8bac7310ea2042a8b9c7b90ecb216c3b25171867240828b7c1e7070a0a428b6c0f1038945ae09081c2a2d30f341e7855ca2cf125c25b5165819e07cc14c5163835e1bec09286a309b14586137838506cd457e42c87b8a2bb179c1f6481f8ef203ee429878481f303e400980fa8f7f1cd43df479d8e6a1e72391c723103e169a8adc84910d51e6e38982ad10d621243cd51598afe1c4a3ccc8670f31455e08d8024a2ab033c14b5153834a07128a8c49d09b1216642d8858a29f1edc8a6c8670edd452e0dc914990da1dd640d877490cb219c432514781760a5a8a2c32d22870dfc1d95141870a0a4a89fc86510ce1eda89ec38d06de0b0c89dc3a9018644e63de876b83621cce399876a875b15bc2c743ab875a0d041d5513786de06ba89ac573071e06da899c09d034544c631a83610ab9) (ReplayFast.packedGroup 6 0x4cee0208294a357176490d91ab07b94ce62f581fca66f0e041d9933586aa0a5a999c0430862028a998c5eb03f54cbe035818d013d10ae037842aa60700ec1ee81e309524c0a996c5f7046a0822995c01b02e54ae6301806701f64ae410453298562428e30891ca90cf0ac44334ff3a1463fca25ec4c709791b7630a86dca64f1634992c7b310251e7e03092c9054e1e7a991c2770b8546f62e880ab006a0a1406591bd07b54c8626a814ca5db018c976531f860a135298ec7db0ec54c6e1cc83b6a633157c26b531788a20f5a407c62d101d4c562ea83dca627172c426531185460822394c72901d94c3602192ff8bba0faa977c6070c4d428e27690a2a5cf02cc06952c18c0e4b0284aca330636293283fd07f212a4204117908a8e531d2c39452ab8b060702269c4d322b94a9e03791d68173112c05c52a39bc637942ae5299a46a172c01c882d23660f7294bc5f507f1491602f82a30bee082291ac5cb0c3d483e92685078a0e4aba8fcc27d05ca1e42841d083249946662f183eaa2db1a842e151318e3a02a2847c58322a5420e3ea878f041141fe83f908f0456420a83fc233048a41fa433c6110435217e3ab800690b7185c2034855a2d24bba429c6150db121461189244909b17dc91a48498b8e4bfa422c5fb254d20a61bd885e904f1bcc8984825a3324182411c3c92619206e02a92e690330164955480f87924a62406c0672545202e1e1929685eb047417a4809839247e2403c6ef241d077e0e481de83cb07240f241dd839207720f1c1c903c50f5e1e083d687b30f041ec43df87820f7a106c1cb041908160e5820487f70f0c1fd420983960822103c1cb040d1f061ce916c8edb1f043b647618f821d823a9c7c10ea51f9e40d88188f6b206c3f3426d8f6a09b23d2c7b50f491cfe3da873e8f63203c3d847d3901e1f4a3f2c8490fc91f6642487d88ea321243a847ab90a21eaa3d9c85b0f651e4642d87908fc3216c3f047db90ce1f6a3d4c8450f511cae422872a888f213422342db90aa0b6a3a1c8550e85126e429849a8f4f214c3d3472190a61c822d3c8290b4d1fde41385a68feb20942d347f39046169a29fc80d0a7d1f76405853e8fb7201c29f47b3901214fa24dc7f309351ec63fb849a8f531fd424d44478fba111a3d3c7db088d0d1e3d983468f231ec41a342db8f4e0b6a395c7a905b509b63c8826c800f1cac00347298e52001a390c721000d4b2603092c8a507066494152af80ce4aba189c3cb062549c60e89270a47f074c91f41e18ba60782920c3cf24814936033924c81b7069406d5203879a480a0a8c6ef02a1482e2be920aa42308fc9085205879248128c4c3992311100e03c8402a3fb0f248fe51dd80f24772091c1a702451a8637886a08437074c10d421983a60862227c3cd089d07fe0e881fe83fb07440fe41f983a207e20fdc1d103f5085e0e9821687d30f241f443ef87920fba31ac6f30c691c2637787088e0f1bbc38347058dde1c12203c3cb080d0b860eb82e0894f0f3c25341f783a207da0e0c1a50381071e0d281c6837f06940df470d8dde1c32987c37d0df50fae1e483ea87cf0f241f352dd8c264b728fdc07723f5470603d91c0a3cb0f248f2517f8ad245fa986c46d07d54c2e01285b704350a6e24e8510852b0a541a6829aa613107c8ea5235845e48d2983c06f260b183c8ea529188520f2c280929088e7178c239530385c60532980c06d04a247323c7c7b50f1d4bfe122861ea5db08cc97652fd8a861442950c60d2542464291ac1cb054a48d2919d2330c3d4bee05b80f6a40315c490052f9813e4bde00580f6a5eb074c30a8218a39b074c8e6527f8c2649fa3fdc85b0ff54bce1718136a5e345cc1d152efa426157409084a689a3047c2ae44c189a213021eec3c107b9082e0e5820aa5db072c2fb820aa54f072c96482a9254d4bae07f808ca5d301dc10f522583964892973c5f725554b962e585f10c3d4ac6082808c8d2f1a5c2f392b0a5c7185436b48338e7e20cc30f52e190661cfa3e2c7c5011d4b3e0c992ce8a1b490c04444cf8a1a133a96fc78f0b4e1ed441444bd897a157296ec3cb00f2143c203528580c64a1296dc56509b14b663048405879601bc20252d78c5219c241bc855106d1d1e42987469087213442152d5850a174422c92bca5a71e1416b52d1832a4b3e01f80a4908f19c43c787b5108d4ab62ee84cb25591ebe43387af068d4b361c28310a557072c11692aaa59718a432252c98bf6120c1fc52c7832a4b1601f80a0a3ef1a5c36c442b879618242158404a363074c8d844df83a647da26dc4db0a86137a1f6c3c907d94b0e1fc879f81da1d2c3e847858f3e1e12960c6270b5a1b5a95fc60b04aa4ade21b92b688e70f240248472a57b18a432352bb8b6e16e401252b9853a03da951c3c3252e4abc283d2a30fa511ce23a83ea88cf11cc233855c899f141c2ae44278796181c21384ce9043215441085a6843b074c10e52b78bba189a958c4d3060a1b1a049c1cb00b24ac2048c0910002024a95ac3c1005e0f72956c3c9255948de3b287708f8b48dc3e252b383964ac6300820aa55b013495652af8396180c10551fb8c1647ea956c43307d949160e5817d248a0242955c2a304114aa614e80fca54f1f4c9518208a54b138436d47cd8f9a05f44298737011d4a8e407878ca543)) (q (ReplayFast.packedGroup 6 0xa042ec822324364aa43bc44559c0e0f2c73880670c060f2472c80350b5e06a40d281fb04421154749825b19d60414207808d0e6e4aa607d8919a6224aa222ac2211c0e0f2c73880670c060f2472c803506c20d5c20685cb292e1f2c3e983dd07b60fe41fd8455092e15d43d987ed0916037415182b501922462a4bc0670c0606a40d2878d248a4aa610492a91aa539962ad81a70a9206a40e9802507920f2c2d784771cca348472c8e71006a525c6f581fb044209341278ceb1d260414209805b0bea52662e59386a92f0a04a4754958d023a4a732c5490ab60f2423b83cb29160a0c2e989291cca344468a803b0d0234742fa840d292708eca48d3411011399622c83c90d063992a45c5af07960f24a458285291f24a4a46c0c51105522e0d38d111a2a340c2e881fb0442092c126824f1a1a32f468e802f0826016c2fa861f105a20c48d9873d07ba023c254817702fe052467c5481869e0d8414b8d211a12069c0d48d252912074ca408025044208ec2d781fb1a0552266928d210b8e0d3c1b082971a12069c1ab81a91a0e0adc15294870506340c0e891ef004a34441e58d1500ce10344265487834e06a448c8915004952062f885c7034e06a40e9802507920f2c6888d15081a187c415921d290152161418d02a90706a40d391ef1a22009c020804b197a33e420992990c3e12c44188d290e7a17a4a41817f1a1a092c0fc5483835206949dd80f519ed52061e58d15081a4b248cf8cf6900f159c1c3880683f30c0c0fc547f819206c29edc0c903624f6c22f547da2ee1bf2a3dc2110c3151e637986310ab951de0ea81d3056951d60b4816b004951ce2b887b2a8e3127428f84d68cab0c1c15e464d8caa19342e1546f8d6a1aec2e1546da3fe1632a35c2cf0102043a3cdc26b01c61e6aa34c5b50b521b1aa33c58502ca0702a32c58502ca070a3cdc2c5072a19bc3cd54638cb211daa30c56f28bf5154a2ed1af0b1d516e07094568ea71d4c40e54598aa6153428a54578e6a06e2a2ac379018606c2a29c62f089d0af62f481fe85730af41aa82b8a8a3470c903544f863630e2a26d13f0e2150fe2b1943ea8970e6415b54498732461aa23c383236951161c1871b07710ede1bf832f076d50d6039821690bb50d442e5159872e4562a21c5e503f51e76156879d0915504e0929412a8830e648a1543f8e3646d234ec69d094d50f61bf93ec8dd71bac98751d181ba4742a1dc5e503f11fc62af87f0a42f1aac90b54398e3202a2a1bc32f0151117e222845ea86b1ff425b54338cae193c2e154218aee5082a18c6d1285f0e44388542d90c64fc22bcc57910ca0e5ca1054238712508aa15c5e307d9506e222845a86ef0ddca0d54238ac6508aa14c5e707d5509e03982baa84b1db440054238e2e5012a10c6d10e21507e148941d8bca07f2a0dc2ef0f56217437d541983ce50643808292a833079c185541787024fb2a0ac49d0a25504e351830c98db1b4463654118b02148c2ce540f888a122aa06c125061d502e1be86fca81301cc0125407812a099aa02c65b23694f6612b93d8a2b7456c2455403872e452c38854018c2610029ffc57b088a1fba9fed2130d8d4fee3378712a7f304b40d753f7a46e06ba3f7c7130fde122a9fac31106b60a4a9f9c6a90df54fc6354930ea7df1ff425953ed87320ee29f5c39905754fa625d855c8fe316043f853e7a7b611729f2c13503654f8e2af859ca7c30ccc05453dfa7b606ca3f8c51d0b391e763ce87f0a7bb117c9edc7e50ed14f6602080a4a7af184c20253d58f6a21829e9c5e903f14f461bb9179025a218439981aea79f113c2ae475d8eca1d729e6c04b03ed4f2e2ef81f8a79301e48eb53c78ea21dca9e2c5d926b54f0e4ee89d301d2273a9e0c5df277f01040fd53bd846e4d6a9ddc055020602228abc07122ad4ee63018208a4734d6c0829238a65301cc99453b7805a041491c939aa76b023c8f88090a767173430f53b180ea4c1298ac4b126294ebe2f5842d1045219e0398866a75b1cdc9d5c0fb04154ea617381dca71317ac9c4537980964de2981c5d926054e9e2c29152a74b00240fe53a38d360b829d0c07704394e7e02585e9060e07f29cec04907d14e6e2e6935aa73317ac02783eea72f1ee41d353958bea104401693938b9a4e1a9c8c02f011d4e3e2dd85ab0d8d4e362e685f126824d6a975c02900aa4baa9c5c24b2361216e281841b10b54e2602783eca70f20cc04644f589f613d42ae53858832208a9c1c46d24b54e062e5937aa6ff132c902537d8bba10bc41144d3809a134a411c04910454dee1ee83db092e1f7622f87e50fb9137e12784dea44b17f4912537984b2177c9bbc30103f94dd603d91ea903317f440c537380f2477a9b8c5d907b5108e3048422a6db17f401480ff26d9112622486348eaf1d5c3c5536f8bba10cc313536d855202349b5d24304114da62ef86268847108c18953678c16189a9b2c07709bd4d8e30b821aa45f0154964922f01154d8603680a4a6bf4bdc0505219831e48629aec069015e4ae29adc0330502486a9acc03905ce078a9abc43f0082096c949535580c6082a9a9c503254d4d462f481fca69f150428a534d8b5247529a5c38523054d260a19150a68f058c09153458bbe07ea9a1c39922894d068f1933f905a187a984c61726114cf603386032449) (ReplayFast.packedGroup 6 0xfc020834f06ba026412e8a97061204b45e248e1804e32f402180411a2237ac68188e10d023472470c5d1047620248f1882d1a3210ec9828d15081a17d430f483399fe086c22a8027069e0d8414b8105129e2384419892d233e353a496c05b0b8e091c20885f5270d20ce02d83c3020a009c0558833125a3954027804d1bd235dc0e4823903c21de43c087210e7a049c044492d820a103c49648338b8e091c20885f510664baa470c02711c204141428e6d048e2ebc3c387a105ae0a747148d49248a428c6fd4baf8b8e156c0d385510a92155c0d491b323c6078495191ef1c9a116420983da91c304142ad85490c1e47542058419084211dc5d7919f050a23846a24baf820a24b47284a158352069415880fc929f1a0410d492d88b246f248ec83b0f960f6a471d1e30f41238622c8a1484370d841ab821b233e0aea413d28b1b211a3e0d381a502ee05e40b68d888437238410d8da4884f15cca2b421b91c623842138221199a08e411d821b0c16339a213c42711c237246f581e10efa1e8c4a181a9034a03f469c442791c60d3c1b0829708aa23846e48deb0a9215442ad8557104e009c6818cbd0ba608e490d877901f624b42138d0700b24892213c6291a06174c01382392436478c41687790392003c008894f1a3a182c129891d1a220f0421387230d1e188c2e144278bf217ec6968d15084e346248ecd0d1a0607240078011069e0d7402685dd19f20c242e182e70d1e24745d7866d0e45253e2f8861f0822470468a492d869e0d8414b81a9034a52145ae48e399fe15242ad8455008611dc1a78361052e23846e48deb03520694471892d03c21df441c87a325aa250c0798d4492870a9c08082d6925b010c0d481a51bbe11645da82a701e634f2471c04311c6253c6ef48e38442010c11d82231286116472a88e31bed23864708dc891c7182c10d48e18a92156c0d481a723de11dc22a804b0082009c1a78361052e18a4471892d1a2232f467c85d111c2341c10d85ef0c163474123948291c308b4470492d850a24b44a7c45912872ed43378bea925b0a1466d8105125a37dc10d860b1caa091c4fb492d854a08b45ae48e3809601040d481a723de009c11081ed11c60a144968cdb1ada04144a18df7054a17f402c82d7128f1e141044943844206a40d391ef0496093c71b8e5502fe17c44a1884925c24ed24a1c41123823932496c28508b2174496a8bb5178a20ec15287cb07b60f7c09a8d63198a093c2098d7691c70884314804b008206a40d391ef004e344465e8cf90ba22384683824f1a3a17c4a4148e18352069415285fd00b208243c4878d10861cf43388d1901fa33dc24193bb1a2a05e42018cfc88ab0d3c1b082970ab6069c1ab85490352115447081d103b247bc48c894f004a11dc1e588e3125a0a14a458d251a2234546839489056e0a9468e825b0c4a32f42078942925b0f2c2a4855b08ee0d841ab8d211d4a3964738892d056e381c15280c9128d24b62fd8035044209341278ceb1d260414207805b2931238e6e2834f06c20a5c2a4855b0352069c47091ef08ee0744012894f03b211541ab948b056e238a470c455069e0d8414b81a706ae06a4470892d1bd633446a982b703a60094a43948d290234743458d2ea91b0f2422c8db4a90f37aca468d209aa737ac0d481a5290e238c75282a701e6354a471d4870352069407e81a703524aa40e980250792238aa42c2a701fa33da6f5cdeb290a3482496c8e108aa0d3c1b082970ab6069c1ab8549035211dc1e4802503a60adc71492a9290e37ac4968d209bd70a041428deaa5534aa415382a31c154aa62ad85510a92155c69f8e65854a355a714c1a9034a03f2470c455069e0d8414b855b034e0d5c2a481a9034a38a46848e2d1bb639941438477079200940e982b71be2521c15480fd1a8111561a78361052e156c0d385490352069422a8e291a12253c6ed82871cca11dc1e4802503a616e44708df125520884a4b81e11c3a1de4301806701f6082414e80fd125603a46a052a983a637c447b82290d023892732cddb050e069c0d48cd108b238641e4802503a616c46f883eb086210bc66a8263044e23da4a7cd091c520d3c1b082970ab6069c2a481a903a247bc01284771c32116449480c3113d24b66838cf71a060a8c14194869233069c0d4892c88ab11541a78361052e39940d381a912320a0c1428d0303a2009414281a9034e0a0c68191ef0a92156c23b8d0706c20d5c8cf82b519ee253c1518641128d253e6838361069e0d5c2a482b519ee0a8c34191b5129d24b60fd81d10b5e009248cc34f06c20a5c7328455123215242ad8477233e24b26acc38f074d33460d381a9124e24a4012492d86c2069c1ab81a9034a0ad4a4388e3004a24ac4708cd1124d238e0d2892d1252238c668c0e91a8a116467b4ccd999a088c11c8cd0999b37641168ccc92330d3c1b082970352069c1e48025034a23844958357233e51dca43868301d2356222ac34f06c20a5c73281a7035234847038455004a07442dc8deb0502088c47b92a91cb2525c73889190f0e478c9cd9494a92f475420f841d04c54aa61a78361052e07446f58d210502156c2a483d108ee249c062887e923306a40d2860300ce246222ac34f06c20a5c7328e071a4219940d481a507920f2c72c8e71006a180c03384551bd6))) (q (q (ReplayFast.packedGroup 6 0x22c738480f9cda38749ca88091bc5084e10d8cd12912014c0458cdf1b8a17f46b3808d0e6e487410980ed1ce22462109c21b00fa098c10980772912014c0458cdf1b8a17f46b3808d0e6e487439c91e3002e38946f48d1d1a9e366c9e292391c6e202c72a85d71d2e3a7c4078e9a9acf086c00494a31a42102c7368d15082619f46b84cd199be49242fe821b001252240458dc5034a03b439d8cd11a424e546a4949716b93486208840f1d06331472a4cd1811652242fe8cdf01da156c2a8821b00a615242ab808d0e6e48744fc8cd112324a8a668d48919be1cec924821b00a652240d28e93276e0a04a4b8d4e923334f49648dee8e77528c70e8d411c4a38b42f88483246117f603e821b00f61cec131835700ea0d8415a80530012022c6e2867d19a217f47018dd91be2341c48c8df699a3106469045fd8436014c2fe8e2d1d2e37bc6928e5d1233104c9db45fd99be492410d8053291217f43c6873d011a33441548b5d10364c7c20993a8903738942098e188bfb17f4912820910330aa46a0473b843601d403d807900a6522403e808b1b8a1cec132867d19aa20647168e191be235047128d0908264db240cc08b123220646aa8d4f1a7e4c4c6a248198e961cdc39e80fb1062339c40d88191d2d339e7018e0b25ca37da66ac41908a924660458dc50816115490a8cd11232104ca508df71b224aec40d8d6d0f1a1cf44194919a42a366c7019387123133466a784131a892466a558e830e6e4aec4198d768e974bac67f47498b92187a39dc73b1c4a342410d80751a8201ec6f88053011637143a4936d01da38b23a4c40b0826115470c473b84360d5c03a836100f60ad4a44808b01da4aa44fc45a5a3861bf222ac46b23c903b6a4d8dc481173714110868701da527422a8db1043601ec110868701da11546d8821b293a01cc03b83610aa20d5c2ab85a5048e39b46cd8d4f0e76022c66a82bb1d2e146c74f82a729811cee73684830d4319f474b45a58d0e03b4a4e822108aa36c410d807300ee38746a08cd1090619f4716445588aa38941208dda88ab091c11c8de881db2464664408b8c5a1a1c110835d0aae52743088e152742334412382391cda353c6cd8de90786016c08185e51b62086c68e8019001200a4055924703fa07ec180830304f635dc350817902224bd414e80ed0e921d2c3a187250fa21cec22a85a5296a022c2288e5508164792668c6870442528c6c58e1d1c4a339c12085f51bb60fe42f28db10faa086ca448d090e7e0024014808b19a205e46b34e159c7e09241238e149c7f38fc7124db1808e36c266ac36106ae4bd4a1391cc999b33346f88ddb044e33526d8c5e5051e07ea48ccdb11b5201b4a5f82211b5a086c48c939a9b6352fc6d8822b1b5952fea5f81991b79531e2389258a98b0aa42418c0e92330a3c48c54bfa97e530e004803d043553062768c28a97f0884053809f087610f40368dff1d0608bc71054bd845a0a8c0be93bb24860812a5dca0d019228c28dec5e7237952e6024846d24b152de1b0834f0352034c06b8047052552d620783f8a96700f405154b1834e06a40e9807b004952be113808ca95b0c0426c54ab81f60812a54c52d0a4610024a7c94f23a9529e2bf81b8a94b171c11a861ea94738942088e1ca943104c728536380f64d8aa4fccc91b5a091c6e0549da93a37c41238e02a93b08b411a8e24a93719ec6ea4e939d263472a4cce0711c7238c16b549795be03a45b2549588b22ed2a46c2a525a64892a45c22b16dd217e42f8136a913086c6d68cff0202041469c80691991521e7288e83081a39a210dc21b290b1a246ea4cbd8bc6010c2188cbc975f2ebc6da54838bea48d2a40ce070b9a4d0248cc04112314ea668e82811bd14c7e98f8d10a737369411b8db0a72b156c2a885490aae345414092a2a70f353c1518e02a6cf280c06489f6a63f0a046ef408981124ea2974c33104bd4b8604692432449143602c850d24494aee0d3804b0602065c0a34e3f848638fa8dec42d23794856014802f1a2139f690a80ca9cf3207c9124cdf805a00a468146558096195266dc40b260a336c20984112575336e66f840d19b535c60828029048e156c2a885490aae4a8c7268e751cd20a049cd85e3198a11ac02683e70efa1e046b884c90f461cf473c82d710661b8c14e82a51b2a39f49748dfaa39f032450540fd86c20d5c0d481a501fa473c18952c3a5ca4b246a24d3580aa015c6a691dd1a694aee72888e11c9946f626483e682df05bc6c850a39c9a39c46ef4ea5805e5262749cd031a2a39c602d93949cb3019c4264e37815604043cfc4830f3d38a603092c29c0f08ec9cd4deb80b60fea6b1c62d248d354e0d385490aae052498f81469a43178c65e416f834e0694281816e99d707cc1484ce780b6016470e91b11be133461108249048238549bb8dda998b178c2168cbd88d60faa4a7c1a703524aea3bdc5dd08664d9a044c77b0111086e6d6821b1b89238621093049067015c0bc80888437086c6de445581560404065421b869e0d8414b8455043620cc66488e1008636d42a4855b008611dc01f828508b2253c22c85490ab611dc21d930517ce35c420686811aed253e21d930517ce253c5d7cdb9081a37024a7c043008200fc5d78605129e4a325d7c34f0a920d742ab831109ba2f1409a8bec929f) (ReplayFast.packedGroup 6 0x19d48ce4d0790221632681c56d0b1933fe19383aa99fb346c68c855c99f30d5467bc3490525339e0dc93c70219217e055803110bd337e38c91ba99b71634668d1ff0e2114fe222853e86970d6c1a581e70525285615b82bb015e50224a7c37127e5246632e829691fb19840a848e1818a06c2428c1e704cd2116023828f03fd17862f08d62823b04749d1482780b24cb240dc425296520668d991e32605203e21b92d8901b00ec2ec83dc8f3f01ac08d818902e51d2e3a5879f048e08d47d1479f9f6208b47d3474b9d863b141178ec88e8f0b247d08fa3044e3b1239dc5010db51cde67f80ff1a711a5e17681e28d1f48cc104416f8666097a045cdbd0d1e022c03784292986253a0aec0a101460664130408b81163324a61869702ba37141b08357197a531c0b7821b00da01a415a873b0e6e36b239dc0691a711cde0368baf1b520a8c51140ed80ce03b2350c06710891a5e21d868f811633222a8c03b0bb2486a23dc65d01a505bea6394888117022c0aecdc50d0a375207ec019249d03b6301908281d717649ac4091826a04bc4ea408b80fa022c6e2836106ae03ac048840b08e6206c6e0841108265284726868f0012009c0228cdb1ada397407e82bb1a8a040c076850d238237da076c17702f205ba048cdc101d601f46e2815d07960244013802f005a00aca5886a108f502466e2867d01d6057404880ed0796022c2a894b1009201140238e190d2e040c8cf8d448aa303ac0ae809101da022c6e286a11bee467c02c8e191a8a040c2a8808c8d43178c9c245519c324aa42a840ed81da3712048c0eb1b8a0244076c009298d02466e2867d0122172c1e8815d01d601f4045836106ae0adc0768df11c5a1a3c02382631c42108407e881916e51a3ea638dc481db467c95480ed00aa15442adc1030119154639b873d01f620c49968ce681db34fc2a88059109902460ae83cb01d601eca588045012236b408180ed233e34ca076c0ed079652c4023861700f6172c04581030aa2156c2f8882d10624a648f1873d0d1e023c8cf8d3481db01ec50a88e11a9a040c7104091811605741e594b101d6011402385cb012203b403d836106ae1a8415d91c08d4303742add2e50aa3156c2a885490aae467c6ab40918012069441688312366478c39e83dd011a024402b81770d1e4a2c6ad468f8b3e1a3a34bc1a51bbe35b42e68e5d0be2187c418873d012220cc0bb88268b3f04c40f144818b9617dc30f447b9bbe35b42f28db1051e07fc180826482bb03b40758dc502ba11ec70e8e2d00b6531c01385f50176022c6e28049008e38646ed847101ae09ec40487790f0248743e5848088f737142ad85510a92155c081847b0b3e355ca6385fd8012467a2cfc5f5011637142cf847124b2035c0138049008e09ec6ef85cd2921167e2fa805b0176022c01792e5105a20ac8d9921d09030fe41fd847f08f24e0223dc08b1b8a39d423894c72972035c01380471c9a09ec6f192e523ce20220aec0eb0116069c0d2847b03a612040ae859f1cea17c42fe92e510621cf4046809100a6015c0bb816d1b2917f60458dc5034e06a472683c9009200942fe80532725167e05d808b1b8a06a402d85f52462023439c87370e7a46cc8f1921d10620fec2cf873b0d42397434b8475101209ec06c46a18aea172c35083da8e7715d405d8049008e39746f785cb26e21a86222937a8b3f022c6e292e5298e012402390a282bb074c0458dc5034e06a40138003005e00b434b85fd0f3e167c03980250792428c147815c8bfb156c2a885490aae06a495185fd1c991a5e0d48e5d0bfa37ba2cfc1a91a8a17f469e448188f603ac0458dc50352120439d80270d2d1206039919e88f7022c1b08357056e11ec02c84811c3a38b4422859f1a811a5e017802d1c32376c2fec475051e03622cfc1a501f1120623d80eb1b9201640458dc503524894a46878d04f61cf4046802702b911ee075808b1b8a06a46fd8e711bb20a3c023815d88e20362075c08b1b8a086ca44800900a617f4075807301da11ec0ae8d070052023439e883119ce33146ff415d8116086c075807301da37142fe847b090201c402994890bee167c90a80290056342468a8cfd02ba349467c8e5910a2172468686971a51167e10d8053011617dca4493ad0119120610d80532912389468e8e031d2e00a4970447b843600246b3847b1a4239b223dc4110901057668e8cfd1a0e34b4208880c81d717f4075815d1cda086c00480ed1a2a35246e28e7508f61206205841308aa393223dcdc501164bac39e883125ca39346628e6882bb371410d805300125224045815d082217d423d8029011a48c439b873d243a20c42cf8d4d0902355466292c289031994240459f8436120c240cdc50902167c33e8e888b3f00246e28cc50cfa3972240c5f5011648d223dc5f50822022c6e28cf70e961ce439b91b3243a0fe41fd847b09023464662921527023442109c4510393172c1ed415d9b8a38946a78d1d043600246908e370d4103ae2fe821b00a652240458dc506c20d5c0d2924919be359c04687390e6e478c90e880f0786084c14e82b500ee083c0758e251bd234746a78d9b039248e414080ab0e4a167c56f815d07f503ae1e194890436014c0458cdf011a1cdc3a3921d0bea0fec48c8d3d1a06362405580eb02ba23f43904919a912)) (q (ReplayFast.packedGroup 6 0x19cc33a94091c29504e10b943500ee06faa04c6f12591501e7b08ef901fe3eba9fdc01301a54cb61d0932c9c43195c71053a9a5ea470410b80770a2d4cb6645932d04de1eec1c2810d06e20e449d4829303ce51f498a9396a7530dc431b865d0dfa2184399937aa65b1eec1658c14a577049495d4ce781c215f467351f586de0ea2851c3710df52e8e36f8dd692972c1c8ff8bbc8c9709bc1c3865b0e1a19261818292821b0434a04810d06de0e448fa410d821a0e1c1c8864905a6192c18a83311d9209bc32d836f05260e9c18187b922fe1d94851464b8c9204341c3864b11fa52449d4464b85a60e444a5949117460dbc32588e09297196c165838722fe4cb40f3834b29560a4c1849419019e03340ea82730272252ca3780250c42501a996c65b07223b249a5836f017606c4325c7650f72504a324c6490c960c541d587b90eca0dbc9bd464b821a196c324917f06060c541d587b90eca0dbc14a80bb0361192608693fb0cb604941c88649295602ec1b7932303551926996812507561ee43b291368b43192c2d08648a7f74fec137810d070e0e44a6081e7052619841b7949aa9834cb481053fb821a0e1c9fd81e706120d2e32d834aa97f1d94a5ec36f03614fee99683ab0f6e21941c893faa96b05940cf54b182860c3a712c3851c4a0c22a55c1e705295296168913a821b0434645541984de0e1ca0c54a3a6462382a50d23711c152760618f36a9374c8c9bd5497813a1252a48c38703ce196c92e834b28ff04fc18441518cb20542a35c36f11c14fee60a8c7f04db15ec9fd410d84da0c541b88391074e1ee4198810d28d651f61b893f9254551ae37a87bb8e3e40ca086c315066251ac1b88391074e1eec3a887b910b21d9492386f9021a19749bd410d9d920dc4086546b862a0dc41c883a70f721d94247937a95e72dec06f8af2a8c701a4038819ca8b706440e153b7871e3a6a136c26d28124edaa1fd389284f150c2a98476a76f0e449db540985a22f5a315c1d9061d09b6136862aa3a345648e894a684db09bc1c2837104da079c8b79409052509b61c8829d06e209b4a09d32d074d502631b80bb28071bf48cb8d8aa7f321643b28d8b0dfa02ec31b934aa7b7197492d53d58de609cc1b353c18f362d4a8ffc57f23fd18ae315924524924ede1b891f587521ee43b286f88c5730541b882cb23ea1ee43b2930d059647d43dc885906e218ac9db53b980d2028a315c38503ce18aa9dbc6f50e3e4ea6996904284db1ee413693a8a2eb45d43b953b5a8aa2ef237cd45517ad18ae184830f06961a8c31b86f884db1ee442c8765070a09ec9878d8b11c24ed435380bd0c5609b441e8646821b31bc98781af021a1a8c09280851c9a2e4a9dac7b90f6e34a416c87aea75b0e4c0dc53a990b21bf29cdc1a705ba45829cac37d270e06ba96cc0f125b14e4e0f9813f061d4e3690393d51ce14e1e8cb930ea7031e543b4537b91c231e29b8c1f324b54db68a980af1f454d961b39359a2a602d47d15331864e2b02996c32517254c8e8b983a8a63f2a741938f38a62b0c941938a8a9ce319047385311871a0e3c58b530d824a06ba981d47503854bae1938aa8a5c301140a4527186b60d341b09270a5b303bc012516b838645ac0b952d785ba0092964c38522c2461416f85c2a5870deca2a91970df94aee3518310a553083c07882b8a5470b4c1688b68a4ff0adc91c82baa4e346149918366a49f0e3c599524985960b445de524798fe038c60a5245871a305291cc073043948ce168945522e60eaa1a2c2d10689485616f8366a3ff037c0dc516d83a20c0c0fa916c995f238465751e79c4a0c428e6c8390ef93a5e1c28e96a357420c61580e1162d428e4708ba2a107037c0718b529f4f09c407b4fa38386454c03880f69f4301241f74ec985a60b2c5bd4ec39db2403c74fc06d042d3a6e070857d03713a5e1498e9385e60d9a744c2cb23e939d619390429ce3031c22f47b58c821ed2736c273089139a63df83a69cbb4c3c09286a309b520a61c781b8868b0dc4903882910c60d1472ac7bf075139361c281e706960c4271fce150d1938b613791409c4b0d6c14c47b5818e0a2a3cbc7b50f2d38861c281f51c3b09bc1494e19818e51aa70ac6730cea170a705c23924711436116850c9c070164a5e4dff8bee52926fdc37128f937de2b7945a9be30de49ed4def84764eda6f4c24f26c91a5e2eb86969bc7016ca5a479b8af61e6a419c02b1065377e2b494629bb715fca014dd986ea4fe26e4c0292769371611d938c9b5309047384d9b807646aa6cac05f26211ec61e387b089370f1c24d47a9878e1ea2395c1cf0e550b6e0e782da84db07341364447878a111a3d3c3c50f4d36461bc947e9a5b15fc6964d8b86fa06c240dc06f1035362601d93709aef019c9dc4d7180d2467a0fcc5e903f135b601c93148dbb141436e485b80f2216a6b3c22f2489356e1e5927e901701944054d578736423a422c4830bf60a9c96b47c1834a1f0217cc5e51089047617c811c9aab013c9984d4f870650fa6a6c25b2781352621b930c9a8b013c9384d418736519269fc5830a52167269ec3a722e651fa69ac3750b1a46bc9fc4d33a3ca11cc1484d2d872e1c42694c37d0eca21640d79413261d34960978d2186fa06ba68ac5710b19343668485c30de20b7c8b04d098422) (ReplayFast.packedGroup 6 0x37c1ca8e4d17261d34040810683570e5c74d410d95aa0aac144810d02461e641c382d903560ab216cc56905b11e6616582c517c5043656a81231842043492492eb20410b6632c870c83570de4061826b03560b64579479390ca34b2144c2890f2644f41448793024649241c6836f05164e1c3db479382461e62145c39107510a2609182e30512329c6108be306fa030c145462b80e205b2144cbfb191506ae1bc87630f2606ac315828897f730541bf82ab06fa4e0406182c504d651543b187690f2a0a240ec830b05b30b641ca87ae830f0ca404081868c5704943154af386f20c2c18681d9262a4c32156c12301ae2f8c5f8810d018a4c7a155c2ad0d7a2b5409182e3186a2fec5798cb901860de41554cb9986a038c64c838d01864cc45664af381860de4171810d05175154579828a97f7048c61a8be317f604341b79249071a2a741d4917326b130d66108799977a0dbc924839122750ab656a86a30246504c61a8cb901860de417182aba8aa0a2e1ca826b058a1d8c3b487990ea21e5415682ab020e0a2c144866d00b2089c2e9802d03c64eac3bc4cb982461a8c56a8c352826038c65c541397c630045de836f24920e34a04c3a92807457c98753f9825e50b29eac329030932e69968cb8a76b184c36c538790ca09b45fb4ad586fe51f49c08ad5072a51543b18e4d16654e060918bd6a65b4e1ca2a5315a7020a22970c39b228542be11f90ae8dff1db437f4c35986a4e1c9da4ad582462b52583c0c3160d49ae2a084d6a35715542a384d695ab2c5c1cb8ad4a2731d8c7e4c3951c9b45348ff4c9fa98e3b6c808823520752b5658b93b50ec645348d594a68c93192416282c916d119265bd82cf177909ce0c38aa88217038c08541238246196c98a8273024645fc0f383851c9a4f54a5542738246196c1c2931503ce38743248273248a0c54a5580bb159b0dbc1a5d139074d09ce0918385262a079c70e8ad524d61af40f38385069652ac1848293019e4b840ea827300460054a37862104ce123c0504649870a4c540f38e1d15aa114409186bd0c9249ac11086f504f60b8c5668c9f060a3f5c7e485d303be1df441c85a0993f0e1498a81e7193d2b5699693f9248a0c5409186bd24d60dbc56a93fba2e60e9a9fcc123262a079c1c2834b29560c249eac04524b9327e1498355299d2b3664f8acca743537401e93fa995f32bc56653158c924c54935833c995f0c1435e8fcb193f04bc64f47ef8af61fba56ac36f195e06bc470812f15a94dee2e386450c3e20e4417536586de4d6609781aea62b49ac996931520420b4c5c9532d8c923192935c649248f043463242f786b60bdc1494ec99d922e6c1648c20a1073bfc8598227212519263248cdf02451926841812306aa0ebc32d83850c921c1a8b0c58502d6071a32fc3850d76197c3835083a872048a179c0c50359048e996812305e60e646324fa786fa2382675c66f1f312bce0718c9885e70bcc7d34a798d0a02a2179c12307360e2c1aa8c8b070a305459991ff0ee21d941be8d8b26f602ec48c412382463e9a0dfcf1704763bba091c1bf15e60cb41979083024609bc64591610c220854305926519d603745c98a79010233241794a79a48e29e28b0c38502462bcc1dc832d2106074c137821d24fe00640368b93281219fca4f41bf8246420c579832d034a0cbc1378b93037e08543058ceb05e6020456042f39db2332c771916104760bcc76a4ceb870a537467541bfa74248e40df52698da2321a923c397294e45b43b8518f9dea3bfc1178f16a2db0df49fc4ceb99d6027a841c123233a0e14761c68307712bce8c48123a65a534c0918c6504020cbc196943528263054a6a8ec31f162bcc06f808114f1048e0918fa7a65a31923a3c37d28051bfe43186fe8247534c0918747065a0cbc60a94d524d601a48418f8a8e8f0e141dc832d065e3e9c8b6926929ba1d1c60a4fa7870a0cbc19683b903e6027c9ac4747a31e53545798f8a8247534c196832f0246491c3a382f31f4d491e97c8b93231e30523a3c06b00e230545c992470e8d45b634482949f4f06f41c281a527aa161436d854b065a260c1dc832f22da3e9c97c9359a6ca49ae5c9918f8592463c5604fa780f21a2c341861888f711ec14841bd838601c48a94123870a048c0de81bf24d63e9c14841bd982a048ca69832d065e06f4a6a900f1db23ffc1138b92837b0e1404f94dd001a0a440b9858526b1048ea6f81a529a60cb44c1838507720cbc0f98301013e4d94a70836724aa06f4091854b038506f61c294d307720cb419781f3013e4d940de868329aa538e8078f8b055240b29b2cb7b1552020476b8ed9045e1a2c77141bd837a537c0d2838507724d94a70cdaf1b560a943418dcaa9bf534c1c2832f06b60b74179829129be49ae93581bea9bf05cc2c2936ca9bb00f404f54dba9b233641228ce8a9b3335c70b82491c4d535e360830aa9ab0b245c954d3a65a533aa68c71f20c9533e1c283b318c9530601e80a0a65f4be4997806b00160034a608172a99b01a4a64809ea997181c36c542d86fa06bc3b6942ca993002c079423da99208f41188ffca9933b5c1128ed4a98f531c11982311dc5531e80a82491dad530e1ca9420a98316147d152f9837e01a497c549b80d605caa48c03d052151f61cd83b2a83301b410e54099c42)))) (q (q (q (ReplayFast.packedGroup 6 0x15c466d51338662050c899555baab6278aaa8c1d12aa155768f2830eaab736444f7555983da014243fd559110a0b0c43f555985a20b2c48a53bf8b6216f433153478bca4efa16ec2dd268d554e8f29552aaaf1afc185555593c60b34a94555389ae0c1c26a53e9898a4fa2aa8c1d304bd4fd61c293f4aa9f178c1f34fa18bc63e82aa6c35306920c42aa5c03f06215526595832515c9551e08181011d755516a5b821aaa8701bcaa0c041014554fe2b98735036d54f6061953b819227ba749c04127710bee17d8e92aa732f34a2f8a38aa6f067418081a0aa6b0e14024804d23cd54ce1ad834d062154c62da84a68def1aa437b552582ca149428952ef8bbe4bba56fc2d115bd54861128ffeaa3b0b1460f4b61aa3a2d8296bd18525ae0d9aa8dc5030a5d2ece15382a320312dc63f3858e96c32dc4a8d952516c12dc65d98b71059e2882860c2a705464302a8ed5212a39437615490dcaa5f16d42d486c0a9af07440eb94d6a5d301a403992e8a8130dc4a04552d8c3a1bb2974c1e725d12b9ea968ae705960b4c570552d93ca27ac16389e095cf2c3c1648ae6a9af17042d894d6a2ef253c1b89176aa5754ac57b82cb13c554ae16182d113c942367b08287211954a65738afd059e27aaa93c393084d549616082c513fd515e2b9838f28ad0c8e19189fcaa471f9c2c8551daa3a282c16689f8aa430b4416582d316b9547e1b683711435105e0418416a657004c995551d85860b1c4fb551b85920b045085519802a00240a751739b2245cc57955178b7e16bc36354f386fa1d9442c8d8b0dfa02eca7942ef8d5a0bbaa8ac5e90d85532603494c9014103ce079862aa34b46945c955139e6e3b6407f8f8aaa2300f492d410d80160432a87c00b001203d2079c01b002a03caa86c69f05c153e62bd80e329f1542e2b391b4a7cb0dd49f2550982ce01a40d053038b0a4c0a988c38107324c42a83c235216547fe1ca91fea7a7161494d5279a7a650ec93c8d45279a048aa82d00d2a074f4ca1d8706aa0300540a654ff855242ca96fc1cb25be081aa7ec3710df9488e3099222a9f70ccca1c54f98cde503a47ec38911f95286a508e9a953b007400b8a9ca26714ac89954f787120d9a998c3752661462e8c587b906360eaa0f5c1eb05290bbe1ba82ef25d553d600d801501ed53ce31b8294a9e3196c8a58706a9df310c18d8c64a9db19f414a518187224602a75c425014153a6a3286daa9cf041477454e58d561bfaa70d0331f3e040c77454df8036003406954dd8036034a8e8d14d10ca4742a6ac36b2859528e1b794a2a9a74c3497554cf86324fec6ec54cd83d2026413354c7a32e3e9aa53c1d103a60982177c13505dd527e0f480cf052951fe01e80d2a30f0e6c8c3547d873651de1c083b8a85b0e4499754138cb21c12a06c86528414f061e483cd195e377a9c3c34d19714e0630485c2a6730e6c66f4ad595aa1d9a998d18b0f724cbe18d83a6a5f30df497c532d808a49ba0c0c08303014c7e1498047262b177c0fe531184de4654434877123a14c363b6886322f14be63b28859035e0bac98752398c1648e2975c375026a06ba8cac37d0eca21648ca51d1872e4742924c6ab2659491e354932ca48b16a43615215a4b60a42909c765035d47d60279338a3db176c36151a598860c5c63242efa34a0bba8a7c00d002a027a37fc37d0dfe362a8a5c297052644f60239350a277007400780d28df3035c7a44107820e1be23c9c7930f6d39361cc8cde876f0e6438c83b699ff2194a174cb985760adc0399256995f007c00880d0994f07b4a3f4c358afe0e5c0db4bbd870e1af42b3870c92970e5ca53475d87ca05148e241238aca11dc2a984dc820f041c196832f02462f5c5de875d1db2252ca4e4107820e1be60918bd70df231941c8876505a21ee48fa4107820e30be1bf925098031a8ca064bfb8cca037415c4bbd97260b3c5eb43e18a3e12741f091c497370b3c5cd4b7b80ee0ae25b4c1d503a60ada583d0d121160a1c7af4aa9a2b20e5c2bf914a953b03d4a3b479984220ae2324c6f124290ab615d82b50557184410e42738aca47b2086c00901ed041e0868273248e041c1c38123055a0aac79b8aa905b219641818caf20563ffc143879917790aae091810d055a02ec1398107248e0e1c18a80d705b232bc9228acc84e7041c38c810d065a0cbc083838702460ab440382ab04e652743244273862a09cc1558a9c9553030c0628bf0953b0ee476c8f3707362c1c06f94cd1f150aae0a880d6820f048c08682ad0f760aac091810d055a0cbc19681071e6e2a740618648953b0e6c9978ed8820f048c08380c317ad0aae091810d055a0aac3dd494ba9ba00f400980d08c932a740408b68855702ec1558bfb021a0cb41cd864902460ab476c875d958202045c94649a5f201aca6e42ab82460434156810718ca4c444a582aa820f048c08682ad065e0cb460a8ac1020e2cca156c649065a0ab2139cbbd15522dec6178081025e51543ae827297f70434197924697ef12942ae47998f322a72579c36d07512b563af81828f3b0c343ce92130d8126f64dd89bd0049252e988836d07521edc60a8e4d27811e7618485e906191e661c88bf719fe44fc1364715872a038c337857b088a1e72156d2490f323082155cbe318020dc4145914f12950a264368714820f) (ReplayFast.packedGroup 6 0x4b943748e4f1cf6489c7354be78bea2f9c72288491d4e1a247584be78bea4b9430f85c50b8e17245f38d1b9cb61a247334be78de61bc41e485c30c322f9c03392250f1a1f4c68cd2a52495344665e8e42983332f47434be79c1e489c70048679cde395c2078ce8903f172c2e48e608fd3180c1118d95103e15423cec3832b1d06ce24886830d02035c0d98f7e8cab01b412880a2836706cc24880d70d063afc24880d70caa1a0433e868309264c1c4338be71f02035c3f48d710b8e3dd47ae8067045e1a3c14e80f90b063df42cb8069258e17d4033861f0d1e20ac14e921d257203e4925800b003602dc27093b90142057490c82570a52070c1a9834906b246d43ce855d03fe16b425347e980d21fa460c4be98506486a3f4d1e500860fac1f493330fd202842f3855f04c2064cac984d897cf219c24993070922035c32a867d0d062fa45f34c199eea10347b84be9a60e3dd42068f3b00860fac1f485ab0abe34c46978f7d0b261fa425c855d0026113a5f3c49101ae124c60c823b0b9a34442fb8be90c3e3c9c416828323c62f9a688c5cd04763d6c7ab82830bea4d045f34c198922124c60c8f5b1e4e3d445f491e50b963dba60cc5c718323d5c7918be980be2fa260ccf290b8e01847ae8be9845e0a8c347486789264c1c24880d70caa19f43418a1310ce3dd47aa85f501ae08ec2e6861f105a478c5f382831f012f9e5f38be903be486c2a8844506ea00dc9ef845c90cf3dd420688671ef929261418f4e942701b4020824d0145219e43380431ee1219e03680a10a520fa47b847e98086028429483e88cab1a0c7b341b38922035c3418f6710ce124406b86810cfa1a0c24986650caa016c5248c19048e17d40d981031e86344479a41b38bea091c02d807d01ae284c52b8a55140211141bc826323ca3a9422e8f6f0fd224b43b6802b036534462e38dff0d1e20ac162921d17d23d349254c1989221a0c34080d71efd29262088f7e8cab124406b86810d06124c32a8f750c1e4c1420080130012480c5248d1f1a3a3ddc52cc59709e929262098a490b2e14741f48d131a2213d2524c5811eda346c68c83e907d6130444cc5e722a11956433807d0922035c340867d0d06124c60c88991136284c52a8f810c82296c2b191b51a9e1c141a4834d070e292451782cd0586280451182630ce619d415a865524124ec4798813514b130660818f3d27623c72433c49101ae1a0c24991c91eea124434180d71ece124c24886830cfa1a0406b95ad1efe10442fa805b0cca3cb408188671e86171c30f882b243a4a5c6f58f4d05a20b1478e8493056244c460c48679e86040c20885f500b619942e3861f1056487494b8deb1e9a3c7c12588671e393d362ba8be7088a503c3f687650fc21ecc179845d092e4a6278fc28326523c7a796c4111b5228045098a552b5e092c7a8892d0c8200bc0158a5b1e9a3cb42b184d30e0956be03e826723ca3e04496802f1ee156b67bf82471e6d1a3e2fb868e851315fc1ca920b0cde1dd414455ab825e2b549ac558d87225632ad4c3812329569e0709456ab4b2dc43de55a38b060e6c0e15317805e17441ee521f8bb2487a89ec30322794a5601782490bea4a5491a452f8a5e12542549316ab43444c78a840f220d566603382a5244a1e163c282d49077566441d52b180d20282014c029045a4ac2a57c02d295d567e02c822d0119492e301924a923b116401a891d25a951368009011044e3b6a0f2c03b03c94c8e991913685170e442bb944d051556762af84d4ab371604a0a557faafe52caaccc7cb07bd565e2b284d4a43f487c1ef53f786fa4fdaacac3550769564e2a5859cab230e0c383530387364c0aac7c71b0e1145462af851d22a1479e1c281e723cd46b62c491ad261d56361b88d1519b6204c40e88590f7e428c37283a6ab170e9c1dec3bd0b2156261c1871902a150b630484008ca316441de942c88931944224532f86d64cbaac3c0e922b521768bc86af10b956161ba81aea74b0e5466d50dd8432085c2d493a484db0e541364d3f8abe34fa34bc0370d2d43061b0808b0c6e0d3c14b4a1596d228527d7d0c11f4a3f041528faea183430486e90acab07006c0a4558186f206c2985c1d326150d2e6c88bcc85bb0dbc1c8834a827304e416e552781be549a8a3d197240d34a66948d8b06b6451a9d6c0df275955fe009800901a155f630b85c2aa8f15cca2e5513aa26551c76081051e3955ee02483eaa80f501cabd8ec7020a3c927d0c4751f4109e613c8634aa6b54d41f44f11aa523c32385c36f0e153c367848f0d1e215576aae84dcaaf704040818ebcaaf315c4a174b6b96d60b4450455778ae20e44385411f823e0522aaac1d12aa94dc61c2829326e20a5aabac2351be5536e1c89200a9b3536ca6c40b5816a0d9aab9c459134140a676c9029046a403a69ec3791a7955c632d8bbca9b7536c12182471c8155be69488128e6b1cd44a553938526011c06942f7870a07cc9c982f7061155b61e785bf0b6e1b6428d556b817652f2a94d52921fa103c885555583aa0a4a786c40d1e1954a6208841321f12b7ea948adf05a65552145c37105152b7e56f89e0aad3179433142dd894a0b72ab3c2cb17695596aa483aaaac70cb438f5561a35a1beaa9ac04f2a690bde1c282f6aabf23dc1688900a8df0e1ca37870c99b7)) (q (ReplayFast.packedGroup 6 0x36021fcc6f10dde545217cc1831cc20be40bb817f02fa394c6b78d93099a476a17cc1831cc2386c20885f500b6088417c83f91bd50be63ea87d30e7e20c40478dc9109200ac6898e5b1ade0c1c17c43f989c200a47938f22830700a412581830dd238e20c1c2210052092c68e841100b600bc72781c91ada12aca41882b10621cf46b984110bea016c90e83f91bd615d42708f270dd2392429f880b0ec2060a793c6f125c5347620885f50de21f0c90e8deb0dc61ba427092e31c91345e70093411c1e33f43718e1099fb1bc43c147498dc6383a014c0291b551cee37893b4841710346b64029841620ac07d81ff1e4e00a466b929104424d0467886e319e63394378873b2322338499e8cee841707fc79380290dde082c66e8ce519ea166cab19352841707fc01492910bee082c6788ce50de21b8c6798749081a33843c1c6130f051d26110923484174d0479340299e4e4d04948820b01f620ac68b8411044200a42fb881f0c3d00a69488d170822082c07d882b0bee3c9c110934100521d247184029a522082c3c6873d01f620ac68b84110fa6492c2708059005237fc2ac854f0a8e155468e93531d0e0be467e4d1d9ae20fc49488f2704b24c8436d86e30c3219f48384d17841603ec41592911e4e088468b8d1d0bee394c20992349c9f172c20992b49a3b1bc437793051a3a33547354d1d9a3a102c20c8dff1ce534762f5836306a2151c2aa93891046136414b92b89a2f4a4479382592682345c0278d7126a610b4662832d23ca3474959860d2701345e7939341041603ec415878d0e7a1e1c8d9805925221bcc37793910816108470f8e4f005237fc01781c91a2e39cc22885e5051e198a9c8c81f04424e4420992b51ae612a40bb853727bf166c6eb53919c9e3984371873b1cc54e0673d86e31cfd4d4e6a29285809e0d8c1a89284a6831bc43779304a64317ac37986ef0606079c7548d2b08ea198a982c3032a29082e11092910bee016410552b986023512959c6f306c60d6430793b1056a19da948cf2704b2370a942d3af198a0a5a910c5eb24424e1468f52219ae2183c74c827b00b2389c7b8c10529193c9e79381ff04c93c9e3108f26956f488455b4f2783a2177c7b68f270de61bc46b885c31ee23dfe3458e809ee33dc42078f7e9f031b442834f7f8c4a25ba7bac6f10db1141e283924a9ee31a2c7334f279e4e07fc6748f6f8d1633d27b6c6f30de20f2c9c04f5d8de615641b2854f0a8e398c72783cb24451f163e292b49eb71ba47464f5782fe35d27a8c5eb0de21bbc6bf4f4f8dd233c279dc60d19dd3cc63738cf29e5b1bbc3718df31c8e1324a974f2783fe186c13243db88b20f6a6cbc6e51d3a3a146bfc4c90d8135ce20993909acb10442098e4e97cf3a142088ce492ff1b4460942079cce103c67a42058da225fa0ffc221049a095c102840b040e2f9c6b293d703fe153c2aa8d118a261b6a0ffc40b00820d441af92911ae617ac9c4922709960c340ff92911ae6132c9138eb108160d8c1a886db09c235fc6888637081135fe3748e0f1afe4a146d14d739d6235cc2068d931bf238e437886ef0dd21b6436d8e610b5213843609285099a35ba6b9ceb10de21bbc71d8dfd1b2e1b6c27092851ae61ba436c8e7b0b5213343604d8d8a2a4a9a6b2c20704ae36cc3738dd29a6f392c3738eb69a63140c9e44d1d89221b7c3464be7840a36fc205804124311b86735840d1ca510264118296840f096c6e1420584b6081c20482051cdd1026103825b04423c9c07d824d255e3812102c20704b6088479380fb049a381471382051b3a1bc42048d5100be365495985ef0dc23a82204c25b049a081c71382211e4e03ec70282051b3a01041b183591e760adc79842058de6018c9aa92250bde081468e8e98840f3c9c07d8257049a08846c684091aca081c9438d98840f359c2fb92871a6e4abc1038d97054a10a49d88da08813088412d824d04ae3c9c6c68be7105a46cc20485ef0bee34c4758440984423c9c07d840904163592370c50f0dc135961268daa9a6309341e580410de61bc42a3855503a235c42e18df90bd207bc7078d6d1aca1e7c0c4811b0a064c82204cd31081209347a74d31849a095c7968f4d1a62019c3738e7e9e9f36ec0338daa9e9b38ec0338df49e7710949d84f3180d6109407c80a128ca4f22796c24d04423c9c07d8f2d040e36aa796c24d04ae3c9c6c686f3053a3cb470882a51d5e183c33b4f2d84ae38cc6f9c6e71c79363607d8d8d1be538ce21493529b1b385c9768d8d0dce38cc71185050db53c9e12b825b0dde1f0c7938e271c2e1ba471885e90dce38cc71192271c3646e42e584a907ba133401c8d689e4f096c126822104ae20ac5f38dc29e3f16a436b4d718de61bc40e883c90bd6170a68ec29d0ced2f9e379855906ca153c2a381d117ce0f2c24085eb24463472240cd711bea120471c4d7187961bcc2ac86f106ca153c2a381d11ae2488c2e1860f1e3e3c8e3738e629e3f4b943738eae9d4b3a9c9728e5a9ae317942f48d710bee1ba47074d7190921ba47544be783a22f9c6b88eb11d4a48d471c4eb18bea17dc6fe4ea5909248d472d867b1ccd35c637986f103a20f242f585c30c1a3472698c6e71c21347668e8e3d1c92489c3718e469a3b1ba468e86e71d1d347691386e71d652f9e5f38e3b1cee) (ReplayFast.packedGroup 6 0x207c0fa80290f5a1a0c3e988491cb23dd472f85a904161d846be48498052386c1058d6910171d842d48f748fa717d48d9882d0c3e08bc6d747ada68207d43e98d190f9e46cc3d647d59ada1f0c90e8f750c2a346470247d380520c040cb833a89d310ec053414d849e08c41f88e851d1e17d49a08e8d1ca63a140fa814d0fa61f546ba84e919c91f4e37887d310a63802274c1f50052151c3778555273e0c0426a8e8d09d21abe5d08b9f0d5e2e023eace5303ea00a42a3855500820eec98084d51d1a38043e98d75259e0c040c99500829b394c74281f50052151c2aa844107764c0426a8e8d1c0205346ba87d389624a641178e22829b01041808193229e053236ac1071709093e12782311b864d0491644e9848e388a127c231049e37cc74242079d1a17a410344e3923a347a127c24f04620fe4751424f8faa08c427186e7049e172c0fa86831c2e53647228e590876284c6fa44e38b9617fc1e181f5005248d4416882b2366487440586e71b1e1f4c66c802f1bd6378c0e484e909c611143ed88110b161b5472586890d06166c7218e45121a18a441047d584621f3472b47d3808210ec949424f8d96093c9a08d368f5b3ad4733820b1b051d860259376849f3a8c3718eb484631d8421c824f0bbe07d411882071ca63a343d68d7526f21b9471e47ad8bfe016c6b687c3243a1b441fd47838d0e41c2118c6f129961a2c75b40938462024a103c0290de21bbc9cf82068ec3093c3b080290bbe1a040fa86f306c61bc41ac81d10d161e0c48185c31c6a182c15b832b1c251e0e34587ad0c16384c1168e348ec31a046e5432b854a2dca127cf6f00520d8c1ac843d0d023a4c50982bf0f05081e8d586c083eb102c0fa832b0ec24794103824e8f5b00a49b4424f849e3dfc195476186561eb49be87608f5b0cac1278f7f03ea0cac103c68b040d1d8601485590a8e1d846aa868708ed1d861b1835112310cae1958dc2899b3594670840d19b90cae12781f51b76104466541f5849e102c0148041099a07d498a91f50ec239bc37080a700da01ac6fe80691a96153c1ac8199065638ea3b0c02903ea47d40209315099a01a4036840b014e36dc1ac8363056a10347138d511c0a3a1415181990ec107d6205802903ea029a1afc029250a35520fac359099a01a42a7806b038e01b4127836303ea352c6fe82b51c3e0a8c6078a1f01c22c32195c1c7046627f457280e1171907d6266817705c60d64034854f00d6071c036802906c61bbc0fa840d0fa60c54433823306be4abc424878b13fa1eb415a832b05962dba1afc35106be36643ea8d9290cf0d441af8e011bf21f560ca87d4909308cc9768b9515ca1e2c37383970f5a34b4195886f06e239523e9c35106be1f4c0cc81951c721f56913830c8fa7093c20585470aaa1b8471e9389077652b20fac4cd06b201a40368363056a07d46e186050f0736ac69d94c51b951d86702948b1c8107d61ac8363099a01a403682b5003200a437986f103a2170c2ef81f51c4e450c5b044cd881600a4aa0424f8816093c3b084cc849f093c17c87831cae0be40e885eb03fe38140148d551c4e08b49104783849e00a43c18d551ae21f4c37386e31e5a4d049428e8c8fa7153c1e581d10a8e1bcc2ac83650bd6488c0148d55250a3a3a3c1c6f11ca61f343c18e628f9b1b9c3718e39268239823c7c6e31d5913361278cdd081613322d3c6e319e113360148d550bd60d8c1a88cd50811093e266841303a2169c0ff840b0ec21bc437983cb0b86183c0148cef19a60d8c1ac82b719ae08bc12747618052550a39fc05f2919169e2668413081608362f485e50b52172c1e08313269a014c03d806f19a633946768cf1198617dc9598cef0c520aa41068cfd19e508360e586910b4e1e3c10644cd9b860be60e885df1ed9093e1528b6e83071a0c7404029830600a4125824f03a207fc2f482f880af015c0be8d7285f3370c6e786e91b65060e0c18dba83ff1bcc37883cb2af9060e0c181ff099a337417c8029049e33a42fa824b19b2088437886ef0e7e1ba467895150d820c1c2549299198d1cfe014824f03fe060c674824b19b217a47a744cd8052093c0ff818319d2092c66c8d710c2a3cc217cc029049e07fc0c18ce904960d441af840b081a337467284cd2711060e1f880290496093c0ff835106be060c17c840b10ce4e2474284cd8992132c186935287f30d441ac859b07661b7a1ecc6831d450be6014824f03061bc417c85ef0bfe1b6475042f98052093c12581831c82016c11082f90bd217ac74e8e570dca00bc7508e851e4e13842828deb0f9a367217cc029049e092c0c18e4100b61bc417c8e5707b23a7437288531d410f660178029049e092c72082210de61bc437795150d82079c18384a91af205fc047873923664c5c1ec8e9508a2198a17cc029049e092c72086f10dde35c430a8d971d41060e01481831ae2185417c86e90dce3a3c7a88eb285f300a40c18d710c2a092c7968e48830710442fa805b0052092c110818305f2385c71c8e4707f207b40f39235005e20b441891b30e7a07240468451020a040c68792671a850be60c1802905f21334746873f02fa368c3738eb30a0a3c9a39fc41100b64a52266c05b0052088437886ef0bd20fe418384cd1ae61ce48d986c10952393a266c17f02fa35d46ae86dd0dce))) (q (q (ReplayFast.packedGroup 6 0xc0440985650eca269c2588d2087af166c2c985971bae45a21afc549060226ac2cd8dd486030f241e7858d235a204c35187651a42049425884dd134d048e09189ab05f3166c15f4123879216448d688130d461d9442c8d211b16502c09280bb0c6e048c35489a685af18dc05d8746857f0f2482742a9a1be13b47fb423580da4b3a106c5d3106e478c32281df0dea0b8c361420b893a49aca0a42078b0616720ffd0271dc2040c7c941f98ba2081a0fac4d7285213620e3d05b204e091481c41838dd241520a6c03b07b9023e2b1879c80530a0c11b921a800300a40008d55038e00a40c1939f029a35d400091f5060638f46b885ef03ea4794218842f083233947428e6b1eae00ac124805b011e1cf4418861f0b8e3a1c3448e90838f0d8c1a8846d08d60a5a0c1c14d005200042f585470aaa060c3b084d92712123c9cc4183829a38f40008183085e05347ad814d1d09060e014800106a217ac6aa836308aa10220a6c35f000101ee0cc80a4800300040fa8029029a01ec0c181c71cde395c67485d11b5e206c27181f8838f0be4670843d0d02071c73b418380f600040c18e6f00023dfa0c1c07b03fe0be471381831d3207d4014836306b214bc70282b7054a2dcc2108e8483ff0be4713822d0a5e38120c1c07b05f20f6203dc07b0306397c3418e66830701ec0c181ff03f233bc3418cf483f310949838dca830701ec0fc8001030639da0fcc07b029a171c0fa802903f24d041068ead0dde46c470682351bfe20b474591b30842082c98b420d8de6183c33b829d0a5e08341239574841b07d468b80590d1d07e603d81f9084207dc21081f5005239141248b8a83f301ec74586831d2101ee03d8dae838f010433281f500520d8c2a7835914264ee40518dfd1a960afc03582a91846288c0e380e1162101ee01481ff080607fc2f8814d0b8e07d40fc8cdd048e187c41580fb041a37e430b807b23aa1084729420d854a209a0fcc1ff029a171c0fa8029123a0b5c0fc8cbf227a33c410691b3105a4b9410986e30f5a33ca106c1f5005235b4663876119ca108410641f983ea171c48e86370052091c972882d23664c5c25481f9227a373c0fa8d6d1ac207d401486ef06021abc2108dbe83f307d4014836306a20a5c0fc8d2b1ada33ec18093cc85af0b5c0fa861b29b24b9441787a3105620fc41691b303fe17c40a686290cca171c014836306b2151c377855507ae4c5c94c8453198e19c49cf849909d2108426a44998c6e2ea45cf86410d1a124c16a83a10e3d0b5e0fa861b29b24b94415883f03fe17c40a6862900520d8c1ac82d708a619c4274842119c9114e14e82a526c6334a16bc6ef005207d40a692e5105e1e8c41691b3005e07240ff82d70206114c41583c10be218a42e3800109320d8c1ac8b9d09d3199433791c9056e2dca24cc6ef092612642bd848709d21cc45d688170b1d12664848ba70e4615c42c78499264913a62bd84870fda1cc442c881722f2163c36a42d794121904502866f05ad07fe0008dba829b00040a681ff1ce512063718e7a83ff1a24740414d83ea00a437986f103a20f2c17c814d1cae3a546d885e51a3e07fc2e18e27006a38142f7860f1d320a941ed8ce908071094aa143db845a041402c936b2b3d05361e586f30de207440a6860f0b8617943418eaa83ef4724959414d83a207dc1ed81ff0bca4724212814c87b736bc109c22f1b5507de240840303ee38ac27491a1042507de0fa802903ee3a9c6d8934707b6349c677848f020a28020fbc1f500524b94416883123661cf410981f7005e00d4676881b1a4507de10985cb03ea00a41ee86dd03f607dc2d485e91d5235b46bd8e87060210848ee8e43041a015c6cf46dd83ea0104025804719da35ec691812f1b91084e0fa802928860f6c0138212890300040e88e5b0bca1f347ae4403879607d4379855906ca153c2a381d1080613a475292e50bca07fc91184811d5e4d043c744e983ea4b947174403880638ac3448e34880720ac07d81d109d23a9c2f281ff1c1a4a1c6d084031d1513a641580fb09d214be01491b089d300a41b1835106b20adc2748689052e382440d82a5104e33b2274c1f50052384c152882716e6109467a43db8de61bbcab4424f8cf6375a105c6a91741081e01a83da829b33b41238e2a80030534000820704161ba471e423189c21e7a105c20700020534105814d07f1082e3748e4a840f08c46e140018462370c00085cb0b8e346a000c20b105a20ac41891b30e7a081c6e7921d029a093c0fa802903a217a49cf86dd0002398c71c8d6f09d210ec66e805b005605fc04744e9a43a03ec37986f11206170c30a860d1bf2397c926866f1aed0006014939f0bd217d40fa86f10dde1b0425483dd1c9e000401c83fb198e138421d852f0a5213a2105c2070bea05340fa820b0c3e1b76014939f0bd217d40a6824f03ea1bc437787d31c9238e46b580390d8212a41ee87c3243a1f5436e8f271b1e138403283fa8fab17d41f881f51e9a4a941fd47d3848a36ba105c1f51c8e187c1228e30829b093c11881f52682053474e8eb30bea207c3d68e0f041620ac30f822f1c61082e3d68e0f00ce17d4378921d07f6138436b860d1d5a3964718414d849e374c0a6823103ea00a410587d3101635e23e9c7d51cad082e1058dab0f5b1bc4429420ba682) (ReplayFast.packedGroup 6 0xfdc22b80190a5608841e49107224200a43bc80fb244a1a0489144c787ee0c0422b801904aa4312229d0e107ef1a2c00c40298506154200cc52b098a115c11083010792006429790fd1f7a445c2e884f30d06446486c85fb0c52120c15388450932131c42090bd07aa478c128824d21de00a484f43f58b0615720c1c39d28c90066008840b00320c04050852b098a115c11083c9003e060c228849101ea03dc14e83f5081a435487f85c707ee1a34880845304a20934874909b05064af441e872d0f4a077c18d82d488a7440431485c70bea0a741ce822121720adc0338209069a1e1c8c388370c861bd438f43f78d06441a1fac01f003203dc26283f50bf6180c88c82b121790fd6295801f0032060c07b80f507ea1a0c88f43f5879243f488b85d121b20a741ce84510022102c18084c508ae088488c84c707ea0fdc50990bd233a08243c3883724de4b547bb43f7a22e174484f845307ee1542263d1170c52088424c8671217a2104126883708a64af20c1c40b098e0f241e5948709e6060c24a44998bf61262297c4c5081a0f24823452b8d0e1a24279d11f098a10341e49106898f0f2c1e486e11d0913161e5905088af0f2c828840b0b6e16bc31383c920b610348234453a13e0a0c88b43d985023de2180c3c907960c04a94868b2b410c06180868b07b10f7e01d921e87b30f2c1e48f0c86030f2c1e495a080ff411c828840f1dc1008e03f8023014b115c18080a506be36f2180c3cb1b7610342628dc2814b02940c1c3cd079e16542cc855c814b0d7c832402380fe102c1e583c9098a0294822904908223b7482380230b22204c42c930f0306066437490348307006400880a080470f6405283c90796411403f84c52092411c2088edd0dea0b8c0118fcf025a060c46c81992069008e0118011032a051a0c1c2e30b5e16fc1e482eb0d86412a052c07f098a102c00c8183081e103482d8ee308a640ec05280bb1b164b1c3b2876d1faa204c4318591261e0bac1ec40a580fe060c20684c50816416c2078ee308a640ec83680230032004400f8f41006a131c963921901423f547f6817702220c04409859107b226f417194d3014a2712180c30125f21f2442c8301261e17541ef44c788b21a24833445380320044229418380fe131420583cb0032004482984131dbe41440c1903708a70664050418380fe0f2c262905320a236ec1e48baf0dea16bc1e685bf03061b049f486e720ae13f4229418380fe0f2c262818320a513161e584c50d164162262c4c50816103c3458ee90b5e16dc81986270d0e088412e825b04aa1a048399043201a407c83b85d10076019c73c8028898b0f24345904e8933019c152884724490fde8e692bc814b1bd42d785bf0d860f341e483cf0aca137423b81250c6e029469043bfa28e364215fc2f91f4d073e0e681cf0f210306432826c80ff02b403f80c1138a534c1ec415b895a1f6a03fc49300fd030603f815b0a4e0302101c39d0385056e4c180ad82b602b4247807e82b70afc2c888130eca21646c58459281502b62c88873057e01fc1df83c91022204c40a87eb10061d9442c83010ebe34846c5930f281626d401c81f90d46175431b82030f861f1c295851f10721d148bc86a511a626e44af81270ada056c4d883f7019602ac05692bd0915056e69081271b1602ec0928873077e515405e89290e42479c8f8815b27aa241a17cc0c527cd0afe15f845705f213a46c542bf88ae0be415f868900fe0df41e480bb0932123c44f88a50ade163c408881310ca1d9442c8d21261e4fcc09286a31156136c28f88af098a514444144c590b245e4445934b2986221a24cc0bb057e1a2406280c300fe123c22b82f9093201fc37a83c90ad624a42c88813040610ec295851f098e234c4dc856d09e6131469a890723ce257a279c0811db912661e683c908ee12640928d2109d31d941eb44998932138ea91886089330df41e483cf261e4fcc35184dd1369115e15f83c90b2a16646db8db522d10be617c86f50b5e16fc1e488b107b2041ca6991790d86271443084db0e66049469042f980fe1bd42d785bf05f222c41ec81070d561b0c22b94d30a56271222bc02300220f2446c812d028e3f8a229c5b70b7e1b5a204c37f07710fde05f863b0e421c8c0ad83f70da613ca201c391074d0f66458810712c9080e3b288591cba348203fc3d900fe269a052d197281501fe03f83c9208e080c409876510b202946c5940b0aca55ca101c2030b2226aa1ecc203135601fc1e4904706020f5e409859086031d9442c8d2109624c3a101c07f0182269c354807f01821bd42d785bf0d824182060c3c9079e157c06084d702471a8c092939481830f241e7959c80ff0df4008801f0246268403f889b01a6031447087651026340c4d5859b1a5e0f5a052c3c9079e1d9442c8d21261e049435184dc80ff048c4d0830110e20efc011801900220f2400f89a907b226ac2c688130eca21646908d8b1b224c3ca058125006202ec22b80c1124a1a8c31b84590c7a18e43d984af0d2604543d489a70fea001c29088cd1bb2256c8f3934b12064c2c052807f04063bc2180c40313520f6418044038aea268a1ecc5230a3a23349fc89a686bf166c6ea83d68247048c1af88ed034a0f5c180435f8afa268a180c9ab0ade268a091c12306be0f5c4d5858d235a)) (q (ReplayFast.packedGroup 6 0x52ba0fbc4811bae1cdc6d7819103ee14141b18359056e084c000835119a6098c67782a50d120a4c3f18b5c8a0b06446d7854f0aaa4f5c282818d03323632282c36306b207dc15b850500de53040008dab1a02369c69d887906bd1416037935e8903169c6e98dd7090236bc0c882131b761a0c20687370de21b6436d85a90c1a14145f386e100d6063402180a08c1b0d8c1ac82b70a9e15540e185130b361a2436f83a10c1a06646e58dab00ce566491287770f12208c42194c91cb621146a3460d99a633bc3f195988b4f375c6d7848110160644758821300020d8c1ac85a70c1a1d246f285cd0f5a1a0c34482b71cee39cc31482a5122e1b3496f47ad8002379414186891ce51d263658daf1bae153c2aa87490f5a166c0cc88868f5b00046f382830f59202e1a886891015221e34485350eee146c03594c08f5b30643704749881a375c6d781910c1a084c3718dbf0b361a0c36f83a12b323ab44438e5e8c1b37f42068e01099b37e44438748890336bc0c884811b7636ac6d7819104263e02240c0010902334c6678cf319c217347ba8e591e7512060008dd31b5612042e685cb0b8e378465e8dec890336ec7ba8e590c1a372a0c8c8af1996472445787ad0902375c3d684cd09c2374c6dd8dbf09da166c6c381910a6913366d788af11821eb40008da71ba636ec2f993b3253e37aa240c411099a39ac73f88870901169e2668ce5110e169a460c0010476091c66748af84a2029c0cc8dbe91571a0c15d489780023772443c6f10dde179c6bf432b9b560cac6e547d98fb2372c6e18dc51a0121e62ac854f0a8e15541518e648ffb17d49d947e38002333c1418cec8eef00043f187771bd91f8e14182811a451f660008da68f1f174401d828329251dde1428d048e6f1a2c6eb45b784462d721afc10106bd165601f806b031202822a4c36f2a8e06c220ac49d0a3a13520d6c12f03590f2e0088297052602bc3bb420d850608321afc23b05025262102cfe71db605e47e640ad815a2a0418d8a7c815b0c841938b7e800738a40019230803f00349444019a0520064771822d20290066123822f1dad00462ca854912320d7c4c187370022515c1c8801f0f1e163440e87bf102e1f644098765102248041e5896f12f625dc89b88d908fa120c37387db095a1052008c20507960d7c4c180110a42050c00c85b701591cde39b89528f2309b48a4920a8e6f0d7c4c189190ca30dac3284205840a16561af8983123213ce1c88cda87eb0c941e7c2d307550f2e1af89831232007c3c780110796163c4088865079e14942798548879f24641af89832af20f3c1fa88af2b4e27022a4c01f11d10fd648c835f1306007c3c79430879f007c36888f4814b13b4828402385a22bca00fc01f1306004439b89190722233200fc01f00460fd405289ae803f007c00843cd8ffa1f8a00fc52d003d0f26344907c8023221c1e6801107921644409876528aa1e442a488c911da44dc4608125079d15260088dd911de248cab88958879b004444b88ef10f10f2648c836f1a2a204c3b28549079221e49ac88aa87930dbc0d880bb035e0f341e488e11bbe165248cc01112d924361b5890c89e74534432913509e650ba486c319074d24261ca89078cde4802481d45724ee0a9c90048ef864e23b668a88df903a1efc46cc36f080523064608011064e0c844ac48c18022232418d88c08f3b03743ce489f9f6a53fc8724891873246723cecbb329c50046008879180462622008c7910022196cac487192b221e741c0925d060602a23cfc37926b1089683f8225046e08ec11190b6844b227c11290ae8f230d7c4c187910ae21e7a3c8ccaf0e321e4444888d3291e3d22469c0c31e911e7e011945d0f3d23361028cda916f06640c68516916315c4a2f47ef872a19bc07187ee90170d8c40548a5a102422c1168eea913f42ac11490ce913703141c8888b864e2b32443c98306bf0d7c00f4883a126429c117908890e74984a3b487189d23762417cf0b105e3c3a433c381230d214e06e8aa890931d94ac04847908e212489686e521e5212637186e921ed211e87a912f0dce44aa417c40d1e2d02b605689ae903f0e341d4480b80020a4a401d45d1b211f561bc828503611f4e000836306a20a4a2a4c549226d1f361b795aa8f930dbc93b47c7a8ba4baa3d2c2cd15e51e7e45b9455126d1e761c485af0cb6542ca8b479191fa4f023c7c56f0ae623ba3a2d1c322f11cde1e5858502ca55b2390c6ad22cd1c1e1c494048dff0dbc0d787650f72100a25bd2eb284a12da1bbc31b0d560dc48bc837710c60d0c73446f38ace1b7638c865b288d1b5632d8e1c8da71c6440344dda2be35621e7c3c9079e1af42b384dc8d5f40dc76d841120751a3e2078ee28bf74244843822d1dd9179636c90308bab13b47fd45bf8b0a54922dbc3c9079e159c26b45af8712196c3834595936a04bc46945498046272409788de8a5f0e54900452ba81e1fac3b144f382a61b2c28b423d847a5132263c25b03f90fd62b186ef079a0f3c1fa44c5a33e1cdc66443f5834a0fd200fc01f0e2e124c00c84c4803f006424884931342226c00f80c51e91007e248801e898b008c4d742a98552435a22bc5810a25114e1cd93a6803f004400f80d287ef174c5f4430185021bfa00cc3f708ae0c0400c825b214a1314263806708a6) (q (ReplayFast.packedGroup 6 0x3520b7c09f06a21a241dc409f801e075400b81d7003a027c1c183670436562406c409f8b62170404f816f047a247c174837f07621b0c00781d1003a089c160800f002e1dac05084310876136a1d8c16f047a0ba41bf82c1123e027c2dc85b103a617040e8819906661b0c1d889bd0ed6136c95b9004876316c42e086c3001e074400e822781a2089a174c91f013e07540eb836703a236941418dac8583003c0108193028d08f648f83b306fe027c0e981d50b82074411e8225015247b433f82b705d2259c4a681db05820c7c84542e985d224ec16089a285d30744007801d01a21aac113423d813e16c42e081d106d20dfc11e83b111f61b0c4de917905d2089a1d8c5c1294e47b489881d10762258c2b889af0b1a46bc6c543b1801e074400e80d1044e2dfc0618a14847b44c44e6857128be22ca113c227050e0a1484842279ea60a0c7b2416f813e08f42fd80a906fe05bc1d885b103a617040e886c3044e23dc873828321510ec60e981d1140226f484182831dde08b4844416f8b62003c01085c103a205bc92986c307622804819828320190ec60e890e721520ec47f245fb847a0ee21d8c283134d08f604f81d503ae08f41b3823d076607440e98ccd0b62003c01085c11b4a36b414188f7228a05bc9298a010d86269c7ec423d86fe0ec4aa8823d138a074c0e8868b044908f61d885fb03a2074c11e476b93561aac4d445fb8762554443e42e981761dac43042278bf62da485882271df9027e0459185013e0ba2441c1d303a2220a180d09721a20a047b442e986fe0c0417447e3914a3bdc11390aa8603074c0ea81d1200a0c0448d87e3200e3ffc33c82c1056e24ea3f1c91b03a2074c802800f03aa00844d0822305020b0480b8f35127619e43f149a183a2074c802902b0d0a40ca180c1d103a640142d881d50b821b0c18086ab1402076c8038fff0cf20b0415b894c8603074c0e8901b205e088c80442e986fe16c42e081d105d223ec48888f70d861aac18042e986fe2684007801d05d2529a4d0c37f001e00841d8925313422222180d02f060240224d0c5b10b821b0c0e88fdc813f022c8c2837f001e008400e80d1136a027c5ca8147174e2e744d088fb139222e25cec09f001e007406881d303a2097c131868717392e9e010800f028e074c0e882cf1176269c0408ecd04463b3a5cac1d303aa07440b78bad059e0b2448a82b70d0240120b7c1d303a205ba04fc9b506fe074c0e88b95013e2e9c1128bad934223eca728910974f003c00e82e981a20ba204fc00f002e027c1bf85b10b8207441d881930d8627141678fdd12352716007801d01a226844e242e981521a141744b95801e0074068837f172a2e74a5382e98b8207447a1903d200e26c48f6891b05d241ba5cec37f001e00840e8833324a63d0c7eb89b1134d2e560078017277e1a1c24780a10666529a4dad02b136a0ec481949b5801e007406889b51e6e268c4d04b8d801e005c00e80d104352e160ea81d707025554a42836696ff22cc35588888cc319841c4955496d308e41118ef295cb04d445f4ad588f65552554c5b9002e47ca540c577285e53cc4344a7d9fe6427253cc4450fb9288e1418f36942b3ccc1748f38927f3cd478e8f3710fe0a8c49f4a0192361aac49a49a7923604b445d49a39346269a4e4c12d1e55271647d89110b62170436186ab1e8927060688f36937b23ec35589109373074c0ea94a70cf20ada4daca79294d26c64d79007050240aa4d7c287050a3ffa4d5c9670d5a271a4d4c6a912c1269e0e981d12002404411190209347074c0e89521201d268606188f68d7b1af49a447ad85761eb415a4989ab52204a4c1c2bb16d221e24bdc0130012034a4bbcad51a4125be1cd944492db0934a0c4965818a2b3229ec45d0a7a12d24afc38d058645ca436c39d211d14ae29588e08aeb15d41f9848c8eeb0e3c1b7886910da21bc3b287750f7e06c44a581010751112613b844882b30564a9f45db8bb646e23b7c1ab0ede0eb24adc391064e508489f88d892b3526c006921892a70dbca5249378ae21d122d2c3710b4924a609287651a4124961c8892386d6533a48ec76510b2458a48cc3870e11245eac3920a91eb4fec9ac44b7826a12da474c22d2449032e14280ca802302bc02280108bc309bc67b919c8b3f178431686b30cc5053601b91b323c6167c0a6455b80aa156a466c07523ad23266b3924327750b6e08b82db0eb2058242fcd2110be362a14dc5810535004600891569183004498148af802251ba443c01125ad21e600892d890330044964480b802249c23f1c01114291f660088d0c8f5b00446b145e1802217823bbc01128651d260088e148e77004471f4737802251d2326c0110c991bc600892548dc3004490445c38022170a012c01100491b7e12c92ee8c1b47542d9844e898f0104263460b8ae2336c2c683412ac1169e2b885a487f31f646d741919bae06441fc8dbe8a0b010c1f4411b8236062401f8818899b153c2aa873b1a210cae294923a842700043bb8ddd1a160a1c71541f78c160954a0c419183221cdc6e141918e6e375c0008daf032207dc03e8263099a1a0c109836306b20adc19544cd8822104c6df86830d1236ec1b18359056e084c67e8505099a3842282c505054a372a282c00106c60d441498b5d1b4e0a0c6e3448180b2) (ReplayFast.packedGroup 6 0x39a211bc91f046e093c0ea81d11126084c4ce82dd052a450405d895707474c346c542dd912607540e886370cba263416e913b05210b76109899d06d2531c37e424f923e074c44886ff049e1f4a11bc91f046e0b7400781d503a200741d1838508f6450216ec00f03aa074400e82dd06922b5216ec1d303aa0adc29581d10cba0a5405d82dc8a57074489d94ec846f08dc48f42e986d61ac211bc23703a607540e8830b05d214ac32e85e12282199438986610d02529a389d4db121d19864a882e9074216c42e081d10e3e1b0c7ee819720c914ae0e8830b06de16c40e981d50b8244ec14a82910c6e0d241c282b7056a2a744a886650cf619e406e852b062a198413181930d863f72330c911072237ea295d4a70cc221f4482857b0a5519861ce89b9121508de0e981d503a20b4c18588b306e20e4411b887b073a0adc45186650af61c4c43787bf0cc20e9a11bc1d303a2214c3588349062a08ac11b9555044a1a1484446b18d623562429c1d303aa0adc15a866510a5212e4a582a722b11dae0198e7d24351b560319225250e41a2363c1d311061b1c859822921c51b1e111823b218d198611b822b1ff9119e5c2809e8533196caaa421388ce084c00781d1003a0a6418580d10daa198447d8f3703a2003c00e80d111f63ccc36382d1050626346f889908d8f249c49084e928d51986233829903a20c2c007801d01a20a7437a85b903a6005c22886590ed6198411086c71e6a3d0c46a85a1106a123c07d91d51aee3cf23b5c1d105320c2c32c821308ce1b543b589b112421dfe1b795768ed7003c00e81d105320c2c4e046d5801e0074068899912660b44a4e430b87121b5214cc00f003a0c2c14c897501c624f214cc299002e00743b588fb01ee3c723b5c2990b7a16e400b81d1003a196407b8f971f0e3c741438677122a33ac495429983aa07441c4865b05311bfe1cc8b8485ff031417f46c78186247a360c37511c11986aaf82d3059e2482182c3050671136e25c924087470c9c18d88be86af148ca5a421388ce508c1d1800f00420d5c33084db028e084c19c8f391f9a030c4d346618e2e158c1a491b503a6003c00b81d109261a1c050900504c622e4480833d1ce90d5e233871728460e8c2b183570d821c1432c81d303aa005c00e867d056e03dc33046c18746119c1ab84db0e2e508c2d881d3002e170400e86c71a7e124407a8a9d0cc323ec49f44dba8461bbc00781d5002e00741c38b8d110d0d5e38b85630dde16f40e98017003a0d248da870902a2113c1ab839d01ea0e7e33e82b886af0d5c00b801d01ee0e7c95594670b0634fc42a4467874607540e883830522027a1d1c00f003a0c2e068866101a50bfe8ff80df22e9048e47b812306fe2482145c7b710ca55e2113c2e9044e261c14581d110960bf619388c48517261c174828b0b62003c01085c10d86051c8a8876b11e9089e18a82e9051616c400780210b82089c14582e9118a0c541c888d9114a1ee43b28859130e229c18582fd05fe45443bf430b862a229ca2a838505fa0bfc8a8892e85831a8c16042278d86051c8a882270dfd0ba614585b90b82148c174830b0746157c24e814309ae1b642918aa905350e8e14582e906160e8c18a836f0b6217043608467074e1ee43b28859035e049445d892f12a61dfa233c5b10b821b0414582e906160e8c18a836f074e1ee43b281af024a22ec233893512a622ca233c28b05d20c548bb83a38716519426d430b862a16c42e086c306161dac1b783a3138e233c1c5838f28ca23c21d1c36f0746259c97582ef0eca0d0c9cb43a386de233ca69838b071e5194472430b8a4616042af841522a2062c554941485d316c42e0830b0d860a2c174852320c10ba6145830b05d20e8c2d885c10d86160400781d1003a1dac2af849d082a45440928d210eda218ca05863710fe280414a9555069e0d4423380d290ff0b445bf43a38b621704361896706360e441b7887f074d0ba61c885b10b821b0c1b782e912ce0c6c1d1887f8f721d9497589c722a20494ac242e9872216c42e086c306de0ea4a0487b90ed61d94174430b930e0c2c14585e50692519426d81d110fd0c2e14585e5069251941c2830a90ff0dbc1d4887f281123ee06180c5124d23de1c2812291eb089c9ca48bb83ae0744966487f8d461ee4494830e86172a7443f412383ae074418581230611212e1c8836f1095229e1c8836f03ae074446792bb0dfd212e4678c010dfd17960eb81d10bc90a2e2e085b90dae0e440e8898712fa1b44a10828b150221a448f876520160a046c5477f91664fc445346b18f6e4534432867e8bcb0c240a194d689bb0dc418d84dd22f1175e0eb81d1024a0c441c388f506620c5417182211ffe40bc1d586970f721dfc3b28859109622ec81781d11ffe175c2dc85c1025e247c47b940b0d621a442f248f7801e074400e80d111a922ee0e888bb11b6362c4d7940a91eb40cc34594a691cf26c47a188d5935e288c79948cfa8060e9a452c36f11e919fe4a58bfb22b117eead283a689b70e3c47343b18ae61632174cd21058304948a8423d919e37644ae4227844e2b9446a4227825e04b44b0421392a225a418c88c482df21943d782a10e25027e04f839b11ce027c1cc893d0f2225d206ac665113e0a9c1528fa8813f003c00e809f123e06440b78213091e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x415c308806120ea120c509840b252e38dc3e88f47108636c4422907080ef000c77385eb00ce41ac80e8d670f0e1d0c2188cbd23ca208c83884511e8e040405580ca800717ac027806720d63f6c6e88dd30206091c044817f02f241047f79063000640746b3878d0e7a567c20584110e66415c27d93c88007092c9c58077042e087482b829d0bde18442088003090641d2044c089026e415c20d9062826f02242058103125a48bc1514089848e232480e810323ca472482b892d08d641c2033cfdb00ce3e74818808920ae10744078ee70056040c9ba901d006608b4805804f23d64e2403c84a91fde05e40888e031066410439c82590eaa4bcc98a4089a062019c7ce8fdb26fa10bc7a380310402407409b91e50112402a09bd37d1e8e02ac080845108d604dc8384201a6fa3d1c0558101085e00cc805845523ca41c4228813781961d0441f8681108a41d2033cfdb00ce01c403480731fde3b9c80e815d201640c4015811102f2014c004822d20c610cc9c484a90402410412c936f262a18141719075026e1d5c91240679fb6082480584df203a40c4033825b04b23b9c8208201805608049be8f47020a143428340678412402c0279063086640c426f901d23d6415c033934504f60ddc83a820d26fa4ee47a38f711dcd0836115822d04190dde302936e841b3b9c03dc07b208108267ed815d203a40c49be84231e8e415c044d063050200dc95f8ee70472041402d877b04a64104044820182fe418c9568fda82bb00cc818403b80764102075d063244e00ee3749078806703ac773803320ae00ec826880f20d617341118425197a41d483882a5050618a40ae8f9d1ace1e1c3c4883723c61e8c32283f703be0b5401b837682bb03ac773803320ae109483a803b209a32f48388629101e010c20f806f0446076410093b9062609840ae80a1254e16d42d48193031a14641f58fef093a1b5496d820d0f0d00ee1048f9d007603ac773803320ae088c211842520d611c4404877901f61b54240cfef1c66418a238c27b05060a048388f4708e24a3a104c03b01d63b9c1048f4700be00cc82b8223084a41d4912878723c60fdc2a8907104f611c406b420980be03ac773803320ae088c9e2877901f648940f0c42520e903ae240906b01d64134016803320ae0784104448181d641342ec80590bee104c3c7884d054741c4118c67d20e903ae02c803320ae088c075906b0bee08c49128d6720ea3e7420c93b0846300b43c380fb23c608c470383f708163d1c23990708413108c7ce41e18546088c0f083f720e20824343906a8413088c2fb8413104e03ec11841e180b21de407d92251ace41d4340906a81d700cc82b84231f3a088c407937d2a263d1c140873f0a0d00ce111806709d600cc0758ee7081e41349be8f4705020414340948d20e903ae019840b09d6180c033822301d6413401d906303c21e1c8f183f70f0507861048d9526aa0a747ce8fef00d24bdc90c40eb89d6019c11181e0806713ac033822300663b9c075904d03c332f49be90711e8e0784295877881d713ac0198ee7087a0fc411184e501d6410412e818d014d00ce27580670d7a3d1c01981050ba61204838867920e91af601684eb04464df482685d90d7a1de43e1921b1b1209ec22880d68d7b019c295c0fb244a141e340907489d741ac28386030d7a13aa283d06b0c06088c0ec8201081610442068ee7209a418c275804302ba381c03487791f3a03ec6ca44eba0d607641008f4709d6102c208840d1dce4134831803d08da25ec0ae44eb8c06019c11193ab04631734415861e823703ec9ae8d671f3903ae08d8fdb01d61de43c09063243a1f2c925880d09c212a40c785328237046c3e782312495139682b84e52506418a272cfef0bb2088c82092af241e1e1c28391b323c613942758d8900524ef453c44818902490c29547c58dd241023dac0b308ca480a399c3eb07da11a6234846109721572390c02f0f891c4e006800902e51bfe02093608d7b08eca4046b19bb246bc6814653871e15cc2c6953f10261d94329866186de17ea329c17b226d179629086bc8bbf04d439040578492015a2bcc5c7257914ae02c88e88537147414d44158abe105211ac251046907962ec81e484bf0d5412f44c78bbe131a23dc6531cd910962129306874706f48b542f79c421f6209fc13f05ed0d8eaa7953485f70dec3da40338066382a14fc00105f50a661988ca684bf0d8c405424f8b2215e440842378e3a51f20ebc3890531005e48f80170702555432d81d681ab03547e182a32191075e1c095550c6e07540e8829101761d1c4c34017846e247c0ea81d1002e555414a9141071202ec4a881d7074626720ebc9510176075c1c6831b1599075e1d1894c802f08dc48f896903ae0d241c581d10c6e074c00780170cb6093c4a6888506e21bf4169886311f21efc1d3831504be529c312831b0142179449d424f83a6003c00b81d105960b1c459887d06e21bf412788630f7e0e9c18a825f01420c6c2f2888883af18dc0eb81d501160b9c32e847b05960a7c459447b83ae075404582e708f62512173c6ef29ed0a7e1c6836f0c6e074c0e8940b1bf6215c43083150e6623dc690895105ca0b9c3d7829f0542422433d908488f7253444282dd818a1d1a127c2cb058e22cc43e83710c4a1bf4a538863062a) (ReplayFast.packedGroup 6 0x1bca608f47206200b48358003209a00a42098ee7081a415c21290750816172c0174033805a41ac001904d0052104c773840d20ae109483a806f20c6102c2e58199298240c47a393d9201600be9ad803305021df480e87a30c2e250c1898f9c805340c402b80551dce000c826802f011220c439e855b1f3a00b4835882d2366072422891e3009e07e40148f472016016e023925a809f015c02a8ee700064134017808910621cf4016906b105a46cc0e48e4f1056487402790710cfa41d42f88067005e016c6f18deb011a11fc23c8497020a1f72044d06300ae00b48358003209a013c2e5861f0bea108482b4067a0ae10848314057805a41ac81882471dce0156027843b20c5013e0278ee700064134016906b0b9601548d98e4f0952019c82b807b016a41e41e4907103f23d1c065861f10621cf4044904100ae418c83e8fef0b36546a044c06720ae01ec001904d005a41ac1e490710112402c3c790308113019c82b807b00064134016906b0b96013c77380b520f201548d983c920e207e47a380cb0c3e20c439e8e4f095200bc18194690111032e016906b044209241209041227a402a05ac02d20d6013c7738003209a01548d98e4f09521ba46b69063208241f47ed859b032e14da044c3132062156c7ce407b805a41ac2fb802a80cf40c4016906b0bea000c826804f1dce01548d98e4f0952091c83192350bea016c4158831243a1cf46f58d7309c205dc2994055a06220b43e78739000641340278ee7005e00b4835824725ca156c83a8f9d2762415c02d85f520c60fec6b984e102ee14d42cd907c809f000c826802d20d6013c80e806d00ce015403d882d25ca0aac83a407b80064134831804f203a01b402a92d11fb600e4033802d20d6172c41b91b323c60f746b684a920f201ec820819907762a0c0a6900a80f701b4001904d005a41ac2e59211201641f402085e903f6087413d86112a5e41d437a8701259641c202ac04f203a015482b9031005a41ac2fa8003209a0934805878f079241c2033c02d20d6019c805823b2061019e027901d00da00b48358041206201ec8314061847601ec020900a80ab00ac027c02d20d6013c1179030809f000c826802d20d6172c02790712062015482b8e5904610156818806100aa3e72030c003209a00b483585cb00be21340f04055a06200b48358003209a172c9d89075109a018c240404f82ba402c020802d20d617dc001904d0b96187c416882b236603ec0fc8f47009e415c40d825720824bb47f7921920c5013e001904d005a41ac2fb85cb0c3e20b48d981f91e8e20ac08d90308077063c4ac403780e200ec079402d8d1641f2001c003005a41ac9569062805b00b42169062805b000c26990790dd2000c016900b2712132c831402da08200dc00184d320f217240268055009e057480e825120623b9c016906309964814a15845120e20fdc141877d23c620e441686470b46187a027c055009e09440308ee680ab0154773815d203a019c030c41100c1019e0ae901d03a600dc00184d320f201340339063099648141f6942b173e16a42d585370ac21aa43568ba1115e2e02033c19720c501560018235009f057480e40378006088401b9041009e402c12082291dce08d480e404f8bd61d8201bc22100060134124823f04663b9c805901d0dfe17ac9c4814303f9000e00190308057472480e4003805600dc805804f00063e74033906b20c610d4913907900aa4ee203dc221048a01ea02ac2570f8900ee07b81bb016900ae01b900b00063e740338fdb1ba2374c773802b0076032c82b805508164e248f290630986118427a88cc80ab4074773906b00aa0224307907481973b9c033906b082200ec80e8fdb005600dc80580031f3a022483a867d019641c2044c5f700b2013c152884d07b6171c7a3907108ea0a3c933403b80ce41ac7ed802b006e402c01d90710112415c065c92d020a3d1c9d790628113000c7ce861700ab1064189403b806e402c0278cc520c500de0018f9d00ce41ac7ed8037047600ec075907100aa20b48f18e0710123d1c13d804908ea499a02acee720d608ec044805520ad0226019901d20d608ec30b80cb0112185c158862d0ced03ae7738033203a41ac11d803707ee478c416805520ae185c06593b30be24ca483a40cb88160c4a02ac4110ff900ee019901d20d608ec021803b23c620b402a90570bea03ac9d99041081609449dc405580e64c2201dc23b1c0e20241fb8f4704f641c423a928e800700ec00184311dcd000e01d840b0006402c019901d00ce41ac11d8fdb006e0154081855b1bde032c39c873d1e8e41c48f188310bc611d47d088090d2e09ec83c859f011341d42f893b28077000c8058033203a019c8358fdb006e00ec14e82a720ea022483881371dce040c065413780ce41ac91f80eb2081032e033906b0006402c11d8fdb006e0fdc3c0873d006640744198da91fde415c42d90628113000c8058033203a019c8358fdb006e00ec15390750c220a7411d85cd0bc611cc7a3810101560a043b5845107d600248e5403b80763b9c081808920e211cc1af8f46811308ec03bc3f70506238a01dc35f00763d1a030d1c920ad00ee0218033203a208c32a85e70075000e7ed85eb000600c40158f471dce10c4411400380ce41ac0018ee700ee093403691b1043a)) (q (ReplayFast.packedGroup 6 0x20743df94d4847b03e47cf4235811232e2113c71d206508762f383e6811f023c1e383c50ae24c9a100c56700ae1c120fdc6591779023e047898083c302bc0ce9463007a005a0cac73110d609b20afc56f28a1023e0af808f032a12444db4195840207840fd815f043a0654100421d811e0f1c1e183c511e615fc3d989bf0fda121c24280dd01d21994932894883f7023c0af893083c3023c1e383c5032a057c0fd88f282bf0f1c1e183c50aee057a0cac08f2b46054c0ca88ad12de0afc4e541958aee0652047c23d0a3a25e411e852307820f1c04781e1025e12d43fc83c7078a1f6c2bd821d1385078610e88dc811f023c0f08201047a148c28e83c1078e22744548877025e12d4400876d1a4a1e7c45a88810e3623f2104c45d079a12d20f0c23d0a46147424881e1041226cc468824d0fae1fec113420983c208f4291851d046a235c12687d70fc20f041e28208846b08d43ff8227844e0db211ac3c1078a1f9410441e1892208f4291851d0926267c46589a5011e07844d6408f84020f041e383c51a9e023c31b86a304690db6100823d0a460f041e384b5096604bc351808f11b90806100896a847b0db4100837711d6124c4c583c51326225411e87ef118e060c4a0437786da08041bb8491131d0dde1b6857f078e0f143ed87df04020f041e2845d018a225215fc3c1078a0afa1b6c71d20c908f61e083c302ee08f20cac3c707860652100c49104010b0642c87651a420b04987402d8b0200b2100c20112e10d7e0c8855c85fb10048eb85a900120faa17cc3eb08290bde03c91d485db519c0b2929d093a0b3628982ab8c260c4a100c201111d0a3e2b1828e847b020c7709047047a41420fdc57f03f50a8e3569060851f1c5c2ce424d87820f0c20b42498b56113a122c6db005108fe1f3954f0bce1c1211ec04300de028211ac45b079a12ca118c00b07d508ae3db94d4832b065440284f083c30f041e381e084531d947d3422787820f1c35484b283c31aa40f08d24843b0f041e393f10d5248a2109c0c50e3a51dc37c420d8e3a51da104c0c508b908061e083c505f251aa0fdd31d1b2107e619388d883c70dc46ac41e1a7de1d9a0ebc37103ab428c3728d5882bf1ecc402815e83a71614a0a41d1851a0a7a0e5c1cb2212103c88a41cb8826104487d41c9a29a219442541979a2a46bc3604195878a0f1c3d9415f8da213ba0aed17910ba218429c8b70829b40d481d840d206d011602294dd029104de235954e824719748d3411b86da55da079c26b058a1c52075c2c504d639c43cb82fa81b3096c74940118476078a007c00f0021034600783ca8197003c46040b5801e21e204fc00f05ed023600787768113003c3a4407b801e1cea033c00f0e6d018e007864c80af003c3704025801e170a00bc025001f005c34581d1001e074c802404f8ad2504a01cc2391de900861168eee802f008404f827b002e40ca010c021001e005c16689688043003c0e981d121061b1c11085b90b62189c21f90e0803b15bc3a2400f91fe074c0e8800f013e0e0413d9555002e36bc8198467075e1a14130400f92d223fc02b804f003a00e417e836f00ce0ea43dc876503ae003c01081d100f6051c7e589a722e6018c11e407b80ce0dbc1d487b90eca40cc0eb807b0e02175c991407b83ae003c01081d1177a05247e594bd118a04bc4d8892e80cf074400b82fd1a7a018c47689ba80c72b3432c89b0807325a447f8057009e007438f81d12066403400b828105061d1c44588da803b018c4498213133a0df4248898d003a44ec47091970071013e033804f00c7089c38b807a809f018c47f81d1133a0df402780bb1b161db44319179261e4fcc4a886a3132a0cc4a58404f933a07440278331024623549618892809f26742d885c103a2255c36186ab205e40247a28281002d00e60ea81d122de0a544ab8637242d00762de85b1001e007449080d90072198c0278f4280cf015c47f896900ce075c48f807b06de02d404483a910921ee2044c07b016a075c044808c816b074434489b0811b003c0e8801d01a23cca044c07b03ae003c00e8281050602240688f4281131a145668315294d01ee0eb800f03a20074819900d002e0a041418f4920e6196406c406783a21c7c4c39033201a005c14082830e8d018e0eb809f0426224a030c68b1a7d015e02b8391013e25a202bc8ff072225a40eb827b071616c400780210b82119c8a283810766494c36180171ad238c444b82ed12a1015606087b6809f2674320898c80732484064898c80671b5c017c6d1005100b624e851d0a2900ae02e80ab0e5100a68188003805600b48358003209a00a42098ee7081a415c037906308160182015c02d20d6000c826802908263b9c2069057084a41d4205807b00de418c1e0802b20160104818802f0f0e1e243c5883710861d6c83e868920e218a496a8f472966530412692c7243205dc80e8fdb1fde072c152806300720444338815f0e4a03946ed402f805a41ac001904d0052104c773840d20ae00ac8059031084a418c01785031fde1b5480e861712d900be016906b0006413401484131dce103482b840b254d00ae01990410052102c001904d005a41ac206905700f6418c2098ee7005e063c0ca8fef1fb648443bc80fb26aa00aa017c0290816000c826802d20d6103482b84131dce) (ReplayFast.packedGroup 6 0x318a0ebc2d703ae0f1c20ec39904190f1e16b8227000a075c36d8a430e3a4f84001c3c90005075e63183c714860e44598841718fa3a6c3b8914d10b21edc0eb43c7800a0b5c1e3839d29d2318c113800309220e4452183f718ed105e3ba8d2c87ef51ac4b2876d0dca218c85143c7844e290c36d8c6300060b2c4bf43c5878a2e641658b78878b0b4c1648c1e85af290c16b841d1486001411383c705ae119c1e28bfd058a30c21e2c4eb082e0f141cd914509e20b1423c42d7990e0f1c1fb838105ae31f21fbc3c7044e00145218433084a0fda238c1e7180d10ce43383c90db6000a212c5732a8e362c0808734879325fc1648b90878f089c52183c7079214ac1688b05084a2ff21e4c3c7044e290c21983c908e22d6465a8107071e315c74d8771229a1edc1b892f91ab111c61698471085a551c6c5447195e22d441d684c310250f266518c97075a204c42c9195070a0f22219ca4308e2328c60f8433167911c61658c31162a10962168548878f089c52183c7084a14ac168847117f9023e2e7808e8a57328c27dcbe128c2325a212c4252b1a321a212cca3192e0eb440987651f4e13ec64843c7884a0f1c5dd82cb17c10f1e29582cb05a630c45bc8c29075a204c42c83c729e514ae60f82c91732328c64b83ad10262164a7981e7079108ae0d5914d0455089e1138c888a0f0dd40d844e592f6495a113c4e5044e141a28cc0d70a1b02f47a4450789ca290c63183912946124463b408f811e4af2272c4e50f76321c002841b1486119e1cc91431a2a204c3b2885928aa119a281c26f0d061a2493f82930b5207f227dc181192e007462544f19776492460344d38ae6517a20bc41709a513be3b28d2889cb139464344eb9776518461444e58db600a44bf890918f9105e2b9841689a7163ca2f88111f922c121e3c1e7078d130e42c94f322f2079c59244b586f60db223ac37b0ae20db21fdd1391f4d08a668a8229102502f606280c317dd001605e84910009084e0708474800b001456e8a430426329444d8cb28427001465984b5017a290c1fd839904250fee1fd8b5a896b001465980bd14860e6c1094005957e02f424880048967079c8a04005800a290c44d8c768957199c33586a70d4a191c047c839092d00ae047802a8937023c42f4007811e001a24bc08f0fe5121604787f687bb023c41043cb811e1fd2075c08f0e4901561c682cb00aa0ea2002c0bd092203ac0028acb017a290c5698399041a2b5c9c68a9a81d7001456580bd0922290c5538ad3079629dc1cd820d153603ac56b43cb86fa0e4ca508ad6800b00141e5849101790f2e05e871d07960f749e8943d18a10f7605e83cb14863e9c3b1914d07ba117622e8b3087bb290c7d387690fca0e6438e95a302a651dc9f6913106fe0c541ee812d12ed0f766298e7117910f2e63b8a431f4e1d8c8a687eb090a0f2c1ee44858b060e6cad1932b1f4511760d58c7c87bb2c54a7c8b50800b001405e42fb858a09ac17d4005892200120c0c39d034a19741c2826f1c424d2c32487d3019e02249cd8982800b290c6488c97011e3e9c3b68863261e03143a386390c7a1d9c3af87690fca1d8c3f58865132e15ec222853f07b6117434987f50e4612ac3e187a9000a049c08c818107b912064a593c7021111d68ba894a88d7413c22ac59b208d02f605e846a87b719ac38785ff09090f268bc8c4a817b11d405e8a4307b62b2c1e48aa715ae51841d68a9b102621648ca9179070a2aca1e4ce890f7a1f9c1e443db88ea02f452183db0902069424b839d08aa249424d82d309660eb44099195070a3102259cc53174a027e1c2809f03ce193c70e44558ae2325ca2e83ad1bb211544094497ab1a125a24dc37d2aed125e60f8909192d12065ea9461192e11fe1c8895288f324245fa4475817a0f6c6528a4306de2b740d2839112a6248c5ff8c59070a11cc619839d04de3884324957701120b4c8ce8bab0422079c0468e1c88e70dbc1659576817b02f4235c46b197506560ca94f888d7290c56d810727a2315a16bd19510260eb205ec0bd1912290c16b8ad728c20eb44c48a9a85af02f464483db14860e6c0d282d708d6106e1c0841a88d711aca3093d117910b5e1bf847104de30bc14f829305ae0a42238c46b28c22f52235c8b117e910fe1968850817b322452180bd087e2a9a233d179179102f62338c1304f615c42c7881310b21d944088865072a242490087110cd23e9c6c58d251a424c3ca0580bd024e173c3488647106a1e9c24d87da88cf15c4233945f1775119e2b8890928be2fd221fc90915ad0f6e52183db087e2b6c6518b59020e315c1c7890d0f6e453474d8cb488ab45b4625443f991256341ed8c62886747fc8a68811075a325a217c5490f9210b6080945687ef0fdc58a442585a254721fbc90916a10f6e52183db07ee32ec5ac9311197610765fe81072492315a1fbc3f718610f6e52183db083a2cc2210c531204d10761cc841d04de15cc8e88d06883b15cca2f8bd4883746541eb4417962a2c143cd8b5087b7290c1ed8b3087f730cc3c88cb687ef2d643c88cb487b70f2c1e6d14d10220ec21e5d1ff18250f261d68ad6878f45e460343c5878a2eec1678b78878b0b141648b66878719bc9ff43c18ae20eee222920b01d219bc8ad43778cde46021b6d1c327e50afe33794da849b))) (q (q (ReplayFast.packedGroup 6 0x4941e283e10ca230ea1e2c4c3075a2044432815d081609ec29586f5078a123c02d861e8a57161c38f86c50c6214944768611224d130e2b8858f103a1efc26144e389c64fc21e2c6310d121a2c34183210672408481f903b207a0b4c31485f126f505762c3815d078a28b452683750ade163c4088813229a1d9442c81b125d602ec527917914a60e2429589eb095a178a295c1910d0911de0cf89d4878b19440ae8a2a85d712b450e415d878a05742b984770b1e2044409914d0eca47fc1758375036202ec3b78389095a306a175c15d078a0baa23bc5730b1e204c42c82eb22f21dbc64d42eb8ede311a0aec3c505d6057459c8b1b0ade34d41ba859114e2204c290876510b241940d885c10d121a0c05d83892306417c3378b0e878b10bc0ae83c507120dbc2c888130eca06c405d84ad0ca210b6590890916150f16175858702ba16444098765226e1c7c8328521078a04b4ac68a7a878b563459442eb82ba0bac2c88811102645343b2842d035614c464a42eb885e0bac0ae865b07120dbc68a8813103a1d943df946b297a0f1405d856922fe460ca3480f90c8e0a5c14a951304e24e242f4804108ee07f42a68391074e0c840b1809523aa14aa216cb3b25d62c6a1e2cb4b25d62c7a175c5870d8a19342c3815d0e3e345440e87bf05d6569c26142eb9a2a20743df88130eca161c24a865d0d8a41ec1e294bd226e10b405d85f5052a410c9c482eb209e12c431c43c58d8a0f145ab82a316510f1636283c520c114c69758c46885b1644409876529b618143bf86650a6210b4a5e45318596161c24a865d297a44dc05d8105052a4e24349826f23060d2415d919d0a62284c774868b0bed1a4e585812d14d91a3e20690588b932cec3b78c948b47037c60d415d8b4612740c885870d0a172429082cd2502036c365839d02b91a1624e8585034a159c2ae83890cb6161424a846505ce112c14b865586aa3e8a2e4c71f0c61168e2d185c900b61954331cc5f1212302232ac5a30b92016c30f917f0ad20e2432d8585034a19541aa94648cab0a4c14b85e908ca4ff230fc59110261d9430f405b87120e74173830b095a016c06d45a38b0e1b142d1864d8b3e1c7c83d45a38b22204c40e88590f7e168a2e4c5870a6e1722323d43f052919162c281c122a605a40b5834906aa455405c42cd82ca161416692808c73563462a463186720c84821462d8d82561409a8c8e8c3f19441b7946b2aee0b2c60246118dca55e22d1c3910b46253c9978c448b4732142d190a282bb13cc2b8815c8c0b0dbc302842f168d18161c885710c0a534cad28b1d084a0ea2302cb45084a1f22301cc8f045232822ffd46b169905762c7815d19a117de2fb85ff081a1a3a2ffd05308263b7a2fbd0452092104476e45f5862a0664a7383aa8bdf069c5fb45eb8d5e010c0a640b98172033400b40918122277c0968a348bc728849058a4c8bb31a2c64f45d7947e28e450f89e901d2515a2e5c3271471172619c83212071170e31885b1816e113a190c5b10641170658d9179168116f619c90428b7315cc5a445b1864e0c6c55645a3a2f21aa461f4321956a0c8461b459fa4e631343548c488aef5354519455b8f22299a2a8c543269d152651c958d148d14fe29b90648a6b15c45268343144102e605c801682bb0e54604413182620572087c5910ea6043a0e9d3d303a61acc9da41cb839620ba05cc6f1017114c68e493b1233914ae27d851a89d7161407784eb016913ee36584f289e3006c275c4a5279d130e1c8932f1879058e0b38162895b196c8c1447980de53aa238c44f0b7616cc36c445d8a3e1252210c355037a1bc21e3c585073a454c0e1816901690f1635486ab1645058e0b18016868751b413642ff80ea005a115d3d7253500e601c908880070bbc00280550706196c2d783c50006460c98d913d0615000e00282ef11fa290c1158a4305de001447e8343078a000c02a8383065e0ed41c583c705fe31da1e3c3c919b50bfe60982ff1661000e2c386db078a001402a86dd0ace290c0018420878b001402a82ef0cb623f41c18a4328ee0d5414981e7045708ac63b434380aa0bbca3e422b84563452177c0050e320152115c8130eca1b0462040bd8422098a02ac055092201545218005284602f406b87171e91084e0638212844f0d0c1774055844e328c0028a43020e315c1e28cb500aa08ac5ac4055996a041c62b805518620b9c5fe831b246501560838c5706d601521e2c2271946290c658946b0eca1ee408394d518ad0b5e26f82b8844f0b5c1138a430efe0b445ea42d7800a0f1c1138a4305ae0b9c22e42d78cb21dfc16583c518520eb4409881d0eca1efca5e94d501760b5a173d17f061617a41c486592306011c13781a503020e749a882e71a121a6c044847b00490f1e1138a43078e02f4233cd15297e204a1e3c227000a290c1c4865b1a2a204c3b283c70efe0b2ca358c2488bb290c68a8811229a11721e3d56b23050b5e2388294844f00145218227192213ec32c8389192e24241d68c1f1022204c8c1914d0eca02ec0d581b1167a0dd40c08c4a844f290c0028c97075a204440987650fc215bc06286c105e6117c9068445189618dc3ed8bbd095a32720ebc1610eb6001a002cc89044e001452182d703ae0f1c898833317aa0b3c5c84433866644c21e3cbd505a2) (ReplayFast.packedGroup 6 0xa2c1378e21073a1924044815d03e646720c0d03316561094633415b819a00040ad8a4f030223f42718a528303056c0008a4f019a016c2718a530cb6197c2d786b50a6a02240ae415b819a00040ad88fd030207943b78c5e8303056c0b1c00100b60604331415b819a056c0e9903305e63ba421d906482b70004066805b070a0694145826f1c420e74324808902ba18dc32d85710c06163c40988590dee319a09cc68f20d903f607c80931f3d033602d85870646000451c828b04de000402d85871c42056c32e8181269612cc07e9141019a1c7c2b4917f0c961ad4183808908f632e4012838b091e161c2c88811229a0abc29b813902c6005c0cd821527720ae2157d0390d1655240e38e9b172d056e145826f0002016c1c285870e3e0c2c256865b03ce25ec9b882ad07160e742b8858f1022204c8a687650fc2317c2e48e9b02b62cda145c0010cc507965a084e3167507762c691af1a49036e21380e9149902e62b385e48127024c2d18b38812703840718b0e8003016c04980010cba0f12000c0930172016c000815d0cb6036a000c0b9012640cc02d8e211bae375414e800104f619cc33a881905660abc7cf901f03ba19e48368d67045e4b4a0eec093078a016a0aec26f070a4d2c14993710d1a25ec16b40fd870a459205cc09300b6161c38f838502ba12b2049c0010bae02e406d87070a8223f432d80930002016c0ee81d30a4a0a2a06dc0010a9102e6049800100b6161c06d8ba30e3e07942eb852522fe1aec35a85692ae219740d2858528ce059405c81dd09e60434a1a86cb22ba146ca1380cd0d161a0c07b847b0c3203f20f2c0db0b0e1c7c02d95710126077e247853683bb52ac259835526d9036e00085d70b0e1c7c32d805b070a161406d94f5021a496c07dc421052d036e000858500b6454c1aa84b306c5024e832805b0126077400085870e3e175c8bf86b52ae2059427986cb0a2e516424780da81270774228800100b60b8c13d858720ca197438f86f522fe1a8c82e85a1107a1cb4049857101f216347c98815103a4f0c39787bf064e1bb481c83ab0b8e0c0c801823b03bd024e02d81dd20ca161c38f95710dea09ec228865d20ba168441e872d106a03ec8bf84f3091e0b8c13d83df021a457482381e52006079c1818e93275240e4770809320250f7e32e864487af181c8fb4323aae21c7a145c33d20860c8c4eb41dda0ca016c0ee95710515077627d800120ca074c02d858700521c7c32d905d06c6102c11081e70c4a0774801905b23c6174c2f9933e83bb0b8c13d822103ce400c0f281df03ba411c2e2802707dd0f46220868927320a54024925c8173197427a83d107fe112c07b80b881b745fc35d865d07a20ffc05c810d01ee0fb406691a8817304e41c280db01720d548b243d1804a1a0c23d436391da0c944fe424d87ce179c1b1400180b6093432e8001078b4d2c0aec0bb08cd000602d8001049a161c1e2957101f21c7c7cf848f08a212a4171827b20ca1484819810102063d24774846d014e413c0f3815c80f31274288807925350f162c3805b174619742b2849d070a06942c281810aba112c7d1835508ca0a5a179c103020a3e7c2728f48849b000412682eb8a3e074a145c5870e3d09362c3805b000255c4a6841f3811a185430b845d0a21074e2c3849482bb0f7c806400180b60e14217800102ba09bc0e9865d269607cc14941d382ba016c1c28001085e074c18584ad03e7079c05d83912a922b320e9c42f1a2a204c3b291950bfd0576000842f06de0ef42618b0c8003016c1c28587034a05741d688130eca52f405d81d304de0e7432481811c42460c25691e90c9e1eb42b5800103e613aa0e9c36f02ba0eb440e87bf0986204c3b29137024a52f405d946b00b6303432e94ab03a60b4c5b741d389860eac18a8e2507ea079c5b7415d834a016c1c281d304de0e740c08e210c92022415d93710cb605741eb41d386de0e441de83a90596303a0aec76510b251ac655894f1959016e0ae82f300b628b45268375049a293c24e851f075a2044409914d0eca1f8442c95851bb206c409289d901760f84525844522f2294c1c4856709b251c41e8845b0c6e074c4f591830bc5074e28f816503a509362b787c680b7016c12683ad0515089e2b78445090d016e145815d044e147c179836f00b6279c1d68811102620748a687650f7e44d489b8d5902a6049418a832708ed016e179828b0ade563451b858f057e207450e87bf00b607e44ea428b85e628cc1b59095051615c44f895a51ab10a2e1798a3302ba089c28f849d0ae234d44ee92810d960a2c2bb422785e6089c175824d07590bae179836f146a089c2b7836d0b1228dc4088813071221943b294bd017609b4175422794ca28cc97587650f724254113932e85e705741e282f30a5614c42df83ad10261d943609585024a0f843b78b368b7f2ce42b9945d0d825614646812507c114c60ae852b0a3e127417983c50a620eb4409876510b21b04ac28dd9024a0f8456285bf2502184c8bc8c930ace136435986d88a630f140ae82f3032e123c646452b85e60f140ae852b075a204c3b2848f0c5914ae64a84b7a5d61d94409858d0d5a14e425b42f3878a30da0adc56f018a1114179815b2419130e165881e878b0f14328842f16310f160ae84c3075a204c3b2946b226e)) (q (ReplayFast.packedGroup 6 0x3b40874181830203e400c94e081ab035444f4185865a56548b74181803207ca068c00100320e041dc839b01520344819907703024f8407c81d31f3e102c292810102064ea47a48ee9203e206c105843d20b240143504181803240cc000838107720e6c09180f91f3e04040818f4927423ba2091c0d1003241dc819800107020ee41cd80a9074209ec11e8221054e040c774825d04a241b480f85f10f0a365202fc05f0a2d04763118024821f02a41c0820b10e503fe3e983811d2e0ed2068c00100321994a3b838b2401033e12b925f0521014e7d88efb01fe3d8a00cc001003209bc1cc80531a82033c0688122819f000400c80fb00a651046a0839904de0e04a2480cf2a1e48ac0c08cb9021e0b842d681fd0cf60a4a067c381289251041378399055a0024281405380a6000400c865d234e033c1378399078e03463418cb880a7000400c80fb073209bc1c0918900a6034414f86491c4208d48f440d1a3120e641c0833b01a2092c341889081a309bc8f48e1d0cf632e2029c019000209bc22980530d124dc2029c5850732070c0b484530f82462413783810676034433d80531121043e1cc826f07020d9c33d87d281f7022ca4480d38c6e52da029c24b0d12387200dc6ad16ad0066000801b00a600646a085250e321a2434593a9043e034a066c76f181d02060718aec8033006c00083810d121f4c00c80f929ea04340d285850736043c2108e970765006600d80010e32014c247845301f61a2400c93a9042e086474f851f001254bca898591010249644088815075e0cec0e8914d0ebe4fd4092818714de03344a5401980360004029848f08a603ec345821f087610e400c40819a2a20543af86830d16102c12180810652061408e843108763a7c1178fb721d243c485a90ef00ba4c4a08ec68b0bb24bd410c952f023903360668aa0823b02041948f01023a3c12121caa12a4e29ba08ec6e31e0503f654693f1150d03ee07e811c80a700041c0858700a603e4a7a810d0b0a0e6c24a865d26da03ea10ac0b728a5043e1cd8d4106760eca029c01b00020e042c3805300fa029c6a084950cba1c6434580ed1d3e034c802820b07664cdc1c580bb021e0b245868df7181d082e020832f116e07f40f3c5ad2335034e1c080d3065e079a029c01b0002161c2299513092a1194237846d0d161a0c029801926c617dc10582c92a4e40b47c5902509062d0a105cc230ede2c42029c45303220e8413d80530bee082c0ff41e78ae2034c08e858f2a4e204c2778af4823b2ddc3b78ae081db206caa1829481a715c42c7881310b2034c8bc8b7d2a4e2bd2069cb6d2a4e2b8a029cb732a4e2ba200dc0010702006c1d9835501a6000400d838107660d54a1c8689052e02ec02940d383ce1a248a0406583d2524202fc4a30db1016e24e805b00b2028202dc043007e135a02cc06b00de5052029c59110261d94283811c803700041108381074209ec2c38333075e006c02d84a9093a147c0c886890d161a0c2c888170ea2125406984510aca527c07c805900fa094412b80a1052a0a4c02980bb08ca0d84084810f0aba1e7427e82d500521e8407688372032405c2bc901480b30644110951308ca11b410585f7231a336c02c824b00bd016602c8064841714048e084f5005201646d6405f80be082c6cd8edd02063e3a105ced502063e1a02fd0231b363ffa02cc05f1d823e2402c80ec80bf040c76b805f01d904766c58c4480b700041d7832d0666164440988590e321a24069805b2a4e10b48bc89091901034e1c0858508a606f40e18169021a026e37880d0806f3e6c81781031dc9006e00083af0702161c12186890d1600dc247809b003603e408682a480371f4c24e832d06660e042299513296e25ec10a815b04c607a414680d306ce006c17a950d2746154426c403786660e0408e80f90fa606942c281bd038605a4068835b006d04763e98381065a0ccc24a949f023a095c0508295002a01ac037846d24a6082a08ec49d2a2611b4acb91c5023a1b246a9814706ce0054146815b04c5090e00083810d121a2c121848f01360f448e083fd04c607a40ff80f929ea1614145409b8136095c92e424380020ebc34483810b0e1254a4f824301f20a96a7a8585037a0a2e21080d0848700043448587092a527c199827b03fe094412b80a1052a01bc2369051204e3e4c80190130fd2411a10ad28b12f60852076c60101da251c16a40ed8f3a0a947cc4065a9c6403c81690251f16120c076405b80ca016a119d31f052d08be86690d9046642b210fd05b202608bc8134215a9ba05b20f9d47d000107969b9851082fb05f476540cb873616140d281c3019602dc27f418184de0e04a0f91a682eb05d477041639fa64184258904682b7470410f8516826325eca6040fd8ae2162c40887eb2a4e2bb4a7c8aea819b037c0718a7280cb300c6088131182d016e54f8937155500060328001019a016c0ad880714a60e14526856f0b1e204440988650eca21641368d8b2816464c510406582b6127425480cd0002016c1c281810cba15946eb8dd520e6058c07e826f230612cc8198293091e11b4232904f0ba2079429084ff09ea0cf40538ff120b2410c7748065048605f4207872083cb565c18391c482c7058c0c0c0cd00b6056c40380010302056c24e80cd00b60e142c381a50b0a) (q (ReplayFast.packedGroup 6 0x517c9d28bdd0da2000a093c451072a15c490093a50b1a19a433688130eca216416b800308e627744508a67142e0df42d381dd1b16348437d863f017e049c34883cb092e1ea4223932688e715c42c6881310b21d94a2f844b06fa1bec348808f8ae21634409885924020df42d386fb039e023a233c6db12fe00a2089c1130f5d03060608467143d11be3ea94fc88cf0304233847f176103062398467071a15c4385858d058620440608a1688bb0e8422e44678742000422ec32300a9116e2b8870a889b1644a068810889751545fc443da8764f2c346443b809a0faa21cc17722e10f462b383d0885b1c64a1b44258a42127424782cc883b0f048ea43fb8f2623621ddc57f07750fd66108b3f0f2232620ebc12903ad0b361669466876b1b6c934802885b721943d78d2d0d9a0b6a18bc36f062d06569f294250bbd001e395800682172b0408583b5083a2ae411b9423032a0e5c561837d07ea2a94a5089d287eb0fec1fa4421a46e4eb20caca6d14e606544e743b582162b0406b871d076a2a5c46989da876b042c1da8ac08817035c20543b58e3a0ed2205c71d1e910ffe3688a9a87ef1b4456e410b9582042c55a8ab907fe275c1c88abb0af651ac1fb8cff0ec50ffea118ac287fb0df448e43f58f222772085cac102162b141c88a9712a6276a1f7c63727b9042e1fa8a9507de042a1fcd50f25610fd654983ef07ea0b444eb43f587222bcc3dc8859240e2b0a1f7c7170769018e35a8062878b0f142004317a5d60c5c97843df8672099a1dac3b50df10f6e014917d20c10f461c4870d177a452a1e2c8cd07810f0e5648135155d0f0630791c905710ed606280c913a10ece088849a875f054c0164367825a04bc6274363947a030c5e8427584ea005a1a5cd911431092e125941c86830d6c1a6830c867f1cac1e543238da213ca18ecd9114210bd61a088e085e70bcc08a82ea85e7045452182ef00061462175c6db005d05661cb815885c31b6c2b8858d102221940178c1304da31f216bc6d127490afe2b785b8822b15c40008035147a517c5e8410b958e27649c68ace806b00d40008a93021615bc401410b89d20afa01ac8ef0216000401a8e4d0229042e00085710b1e204c3b28d910216283a13bc5c304ee113a16ac57310050ace33a8798851703244f1427784ee0ada116cb55077e2c02056c33f208602b418e927483a315c4a36870e81971e4452e4035806a303401a8395240219bc6394035806a000406581d1043f15c4a2f8bb083a308b4514410b84522f62065c1d10002035c01a810b08a604342c8881110ca032c79f826d018a28fa065c4530002035c2c382eb0a6e15ac20580cb1bae1a2c34183f883a300042c88811102621943b281d104da087a0e8c5732a4e163c40983c105a90726a9381d0835b1644408886504da2cba01ac1ad021600d438c85872672419429b86f30b22204c3b2881110ca09b40e4821f9b222c020e4c1c9206500d608581ad2672164440987e10eca20444328719070613842b882d70952159c36986f3236a0acc1458637088a117ca0d803505c20bcc1cb8d2d084e54fc99386950156039c0aa821e85e721c458542e190e224e216bc5870a7d0b563b282d4857f364454c421f8f52001a0d6c2bf0002042c2b8858f10261d943f082d705160acc164845f0c6e511c2b3821f28aa06b45dc42d78ae2163c40987651022219400080d704da0b5406282d7058a3d9a16bca99035a3df428f8bf285ab364450b42c9818a473a15fc71902150ace6c88bb6855f0e541e140118b9a0042152c3890959000e000800281b310f406c42a1865a1b1213cc36f1205090e2c387ba848336445ee423d8ade2c4a116ca0b045a28920fcc0c9142104562c888130eca0d2c62e410b8216198c08a81f92b1a309a0fcc38d03f224241528cac822b042c08a8662845b15c4a28411589c2045412182af056615bc2c7881310b21d9440887eb10ca11146c8913726ca2efc489812729b613cca3983db29fa199c34a87b1045904562708241022a08f41c882a5185908f62b78278822b22f45528aab0ade1114a6d84f30b1e199c335881110261f6c3b288590d2a44dca7e90a3022a18f4257823c848309041c682bf05422b642b886370b490ace5db83bf18590abe54783bf15550a961b883272b15042e331810b181a09040fcc2bf15a1042e331810b04860a942b7858f102620743b287bf03f20a2e6c88a8e84870afc47782428217198c1458391054a196c08582a186de15c4a6d95770b1e0a841638811102620743d78a850eca1efc89b94bd074e02ec17294ab15610a964778aa484f309e42c7428b8cc615bc2c7881d0f7e0afc0fc8aa084f30c9c46f424392be2a62120c38d02170c9c2c8881d06de39a2063c0c7058a042a11ec7b1090908d64848c5e845f04bc624422d8c7a121210fcd911415086652e8641142d082e226827883e30dd493e41d383e217b402182628033098413280410141000600081d3282e000400c81d30e320e042b8858f1026465452340d38116034c86041fd8f2228fa0f9c9f90cde28120e9c01903a315c42c6881110ca287c1368a3e830f0df42b9836c830309048494123a3ca34cc14940d1a4763f6200cc0010032505c068410f848e08b486340ed848e08e485340d181a2123c0c0812301a2006400080a70cba) (ReplayFast.packedGroup 6 0x4cc0ab81c7147104ce0ab8027038e05f409941c7a882001a0dfc02711622bea0d6c2d305a22d920abc36f035a06fc2b9927702ae1634409876510b20c94504846f13ed06fe1d0802715be278419283bd075506b621785710742009c56f858d103a1efcab24181818a030c57f417d8ae654e20abc5730b1a20743df81570756078c5b5417b8ada05eca9c856d071e19820bdcadf0b1a20743df83ab15fa517c4f541578ae6163440e87bf071e17ec1e7951e82ab1c6498d414580e22dea095c34b14bd009e013839d000e0466a3280e585d60152047c31d1495009e1ce9143000d00460628362800f001c0658002800f0bcc0138011000e07ec25482e3072e230c1358ac28023001c04780e505c600d414e801104f215c42c68813072e21649008cdb2a7e109c2fc83f707fe0dec2d386fb039e18ec2e78691090a0f74420867108fa4c9c08c84e727e61ec2072c08f000e004407285730b1a204c3b28811229a138461a894b00ba2af446180bf1525039653d84e314e9023e003808f01962afa047c4e105c600d4ac48007053a2ad4047842f10ea00ac4ef408f802229ba003c08f02560ec4408839719b654fc0aa88132402001cac682e310b21d945e680e51b1609fca05412b8256194c047412b811e15cc003812b03f62f94a2f8a528257023c2b980070b1a204c3b2823482272bf423a8b3a811f023c00385710b1a204c3b286f50022161cac6871f15fa0dec2d387d52065023e0038011011e07ec4778b40811f15c42c688130eca23bc047400785c600d41cc80070226009a072c5f901c9044e2b9858d1022219469691590bf2453461a815523a209a41cb881301cb1b3442c837d28164c3c0e787af0b9e18a419f4027802215c44f4945f15f5001e0a2958917b20b8c01a9589073215cc2c68c81130a2044409837923a20e5c3b282692a7e109c66d802702261ebc0ab80e50d9a04ac0034145ab12004459a413d8ade2c02087c281200503f6065800481e3484c40940ed81e203b40df40f1a1c6060477f40ef8082552a073d18f021e541c87140db82f605f2008c01101971384175406784ea0ab2028c35b03de097a013c379035d0046171803500220dfc9f682ef00220b8c01a9343022a0b8c01a80db01de009c07880cb0022029c0d28585032209cc2b2839d08c211940e180ef06fe019c928814500a246fa013c01105c600d41bf93ed05c600d400893430022000408a95890b0e123c3458537014e009c257905b048e3b82065c51f07c2032c07340278b22204c42c8765004e03f2073c13d002d036e229801080bf017c289405186060142013c027025e2e3a013c1af06f22d7a008c05501b6161c1718035022a16141ce9153078e1f0407780111746009c06e81a50e3e41942c888111026123c3f588590a6e2aec25482730aca05141f2856f088646fc827848b0d464c3c1c640118b0e045432c82e3006a07ec1c382d90d761ad404481df09861bd4006845120ba417c07386290c8620f4396802705c61a2c82d90270022400c18181ed038e29fa06dc0550b0e0b8c01a811501b62e8c1e380270b0a069438f81ad095209cc2b2814507ca46fc82786a30d7e1adc04490770ae246b41c6c451071a118c839438d8ba218a441d8642835b161c38f906503be045206dc2e3006a0f1c08a838705b20b8c01a86bb0d6a02242c381fb0cb2130c37a80da81cf17442e9904723de400a06dc02708a20b8c247868b0a6e409c82d905d20be171c3148643107a1cb4008900306060c1c0208174819712743ae4035806a0b5c11e408f95fa1e7c59d4035806a036c047842d0009023e06d8035000a5624179403581b6023c2288035065e08f406080cb072610b407385210286067c0a9953e8197114401a832f06fe032c1d99142830f517c4fa40cb88a210b401a408f811e08f40d680db030e549c0654187800215ccac48187093a15942908791071a0ff4427438d8ae6156c210844a830f5624073c3932a4e109c074838d030e2992047c23d01b606b408a9589072615cc1e584270b1a03a4409885912e6039c987852f274a1a44334866d011d0f2e1c9838d084d039e1bd80e687670d4c59a85712ade1632007c00f034106b611e80c1035909e65358a7b08ea29d2135c37d0ae6109ca9f858d235e0eca08bc4272a7e1634409876506fa138c0e783b281cf09ac1c985730b1a54fc66d92010b4e204436786cd0cd218fc3d783cb022e1caa06dc0db01ce09e411e438d81d2037c5334279872609e206dc0e7047a0e4ca9380da81cf08f406080e700a9075e4f5813391622bf2073c0e7071a0004a95845a81cf14bc3378b3880570dbc1c785730b1200aca2b953f1026039c072876503ae06c2094c05d017d00ae1c785731022204c8a68765226a06e489b94bd026604a401544d9849e000a1d9c05d076606ba05fc3792b0202fc0ebc1af0062075a11ec0c1019b08f40668a1e847b279411e945f15ee000423344c3870e0542257c1df204d087e2768028818303042338001043e287a256c5b52489126e1c19186818303042b883431879125e17582ee890f03140618bc489075184623447b85ae000a23bd45f179511ce08692b0846b2f343cf8c6083df07bcaab4127a8be2fca060c0c1024e4b8411a44478da2318a0eed45f17b9049e48482f3018215c40939589149a))))) (q (q (q (ReplayFast.packedGroup 6 0xbb2018c0310196023c088817700ba15cc08b405d80ba2f64047c08f01d60e0c05f856700ba009c7268cdf0e320e2c8da93e12066109c087867d0d0e41dc83682a704762d72075c03100ba023c580856f0686393457b40cb817e1594018805d019603ac002849d0a42046c2b8858d1022204c8a683fd01e1032e018805d004e03ac12780ca81e3286c0d58bf881d75624047405d81e215cca2f80f101d6049402e893705aa298a092c0f10ae6517c05f80f101d6023c2b38719288e18dc09282d514b904966f88a3c81d7123c05f80eb01e215cc013808f28be15cc51781290e8a0492094c7192b12159ca238a550c6e37c452b412594b6518465440eb81e203ac2b98177022f1d1408b40eb81e215cca2f80eb0256291a075c0f10ae6517c52380f10ae6517c04780bf0062009c1c187192b12159c38486a305aa04a42c68a0301d62052087c3830e325412078c027006203c40878125025753ec047410f804e00c4078810f024b15c449b8186821f023c018802707061c64ac4950301ae54f47aa81db11622782078c8b113cd03ae39780f0817f02fc5e984b7017e03aa078c31f2a5902fe05f803101e2134c0138031011e02fc0788a35021e56240928a68821f15cca2e812a81e327cca308b4e817f02fc087813301e204d429280270d8a0a8a09ac031248e009c594857308ed03c608780f08267043c002856d28be15b401384b7096a28da087c1350266043a09ac08f2b12035c38c88d3017e043c047958901ae1c64018953b1efa06542928a42821f023cac48031004e043c09495271c9a08f2087c027021e279a05fc8b1017e03c6018802706f204d42b980f106da28da09ac9e713ea00744f840bf8062009c05f88b113da28bc099c37901e102fe458808f2b1200c4013812906e602fc078c13501e102fea9d89ef026a02fa094c9e705aa28c2093c127211a0a145244127a1420f6486d400f801e068a078c57301e2163208bc397022d04968bc85732385046e01380cb95f22c2400e8b00817f0f4c05f88130b1214ec29c8208817f1f843fd853c81570d249c3408f819600c405f857103ae163c4098765011e1dbc05541138192283a028c02700a1043e0138af928c22c82065c031017e15c40eb80cb0ede0772065c03103ae15c40138a2d14220e5c1b9945d25d606c40d78a4f024a159422680550a42127426b8d45021e409a05fc031004e02fc2b88afb071e10bc0658a0c817f044c2b98027017e10bc515411388fe00c4013865113cd04460138111022608b41d688130eca21646c891791611044e15f8745169902fe2c78813103a1efc05f411195f22c7c1df8b28817f1d94a5e80bf226d03ae0138bc081970c6c33040b9829e069c26840ab84823232018c0cb022200c46a080d714860bbc28640318062032c02a858502ca4a7408880eb01721b2c2b8858f09e6204c3b2945f015502e6088803101960154075802703e216140b2929d0d96148424e851307e215c4a3380dd28ca060c1c580b90e2221a443588590e621bf410c848d0cde089c51240eb8062032c02a80eb022304441cd80cb1a820bbc8dd8004822300c4065842500a903ae2c28165253a0694290849d0a26159c37784cf0c261b642dd844f016e519a05fc3730722046c8fc84028173299c51482af14c501760138a0d146628c40af8a36806301746a0803101d602fc23f8bd280bb00c405c80eb11620172075c031148102e601880b90ae2049ca308bd2817f2f7ca308c94817311740188027146a293c49b8e4d14d102561758a4280bb2ee44848bf2806315c43e3803080a3120c5e14031804e28ac2b8802728be2f02015c25f0c69009e1718035004e00ac0948afa805700ac018805d00a20f340039133071e0e8419885730286161c89a81b902a603740cf819b0566148404a8407000a1c7c36d821f20b101461d88573102254e40158007066200c40a1839906fe21948a691d10cfe084402840ab97ca28447d38bda80a3014435b834080bb001c05c8031817e05ec05f81130ae616344098765102245341718007076e05dc099813d071e0dbca2b9135226e52f402e8111006202ac22680ea827b093c5f041338ae616344098765102245341718007076e05dc2708bcd071e0dbca2b9135226e52f402e8111006202ac075c1610eb203ac0e682da817f02fc094c0270ae2517c4f440bf827a044c05f8007076e318205fc113072e001c1db817719b6111c27085730b1a204c3b28379084e54fc02e81cf017d044e013811302522c0c0138132825304a4089958d06fa15cc003944106da2f7a094cbd902270554ac68007288205540948027022505560948027166904a6003812928820de42b9858d10261d9442c86fd0faa090a094c007288204f40948ca0827b15cc2c688130eca56041bc8811229a0b8c0038177071e49dca2b913504fa0174432942105b504a600394410ae616344098765102221948a6817713360e5c61a894b284204a208bc573022d04ce584837d027a0db2015c007026600ac05cc0b9092e201a015c13300560edc003402b82aa009c0be815709c20a74003817714722904446802a82af15cc2c6881d0f7e055c51c89fd071e1e920bec155004e27a20aac00702fa0cbc099838702a905f60df8573085e54e20bdc02715f5055e02a817b0ae62d7c19295388267) (ReplayFast.packedGroup 6 0xad4107848f047a045408882512a26045c2fb4111829a17ac8ae40e383a206dc017958901f200747c5810f004f0b2c013401d803a0734071817a805f07440db824329f6049401782a50222065a092c1d1036e090ca7d8125005f07a4017412583a2035c0db865b071225ec1219257024a38740aa8257092a14940ff4125a9f604944bd925703ba3e348108103292e3b6a092c125054a03e4a4b9512824b53ec0ee80d7024a3ce2121c1b703a2126c08781e9872207744b281b883b304d415a40c783a20764063810f020e06fc0838319087107660db80c704be044408782d3059604f401380bf061607a41e38154838f090c0c14111821e0b440cd40cd822203320cbc0d71e6e049606281c7032d031e12781b703c6031c1c1817701520c54379814b0b5e1a8cac48e4d0cb607440dc81bf004e1b0409683750ece1eac17881d9052a25ec0c1926301c63e12063d58901ae07440bb81b9037e066c00886c1025a0dd43b487670ea21f943d5818308be38640638637017e009cac880a9024a1a8c18a814b05e20a0c797425f84be06dc0e88e4d2b1206e401391ff0ee61cc4a7c818284bf097c087817703a2041c0df83190b79097e0da824f021e07440eb8107037e24343db914d276e060a127c719036d091e905812d27ed090e136802684830f04202423da3a647520bccfe902f23f42111c14b097a4f8a01cc5ad1e3d008607393cb0072420c1118020846b12b4946413382662c1a0e3c0c30192071a117c2f9082a01348a8422d9ee6443422c90f88453032450c4227a9824cea08ec6210239073e97e859c82c31b140a581608393035c0a5800106420ce47ef8f5f012203141b3417d87220e540be4039807242ca0c3c1db0392073c1638186843f06fc18b81b0843310a49534213864e2e22108d0bb218613b47fa42099fda05e47ea41fd9fa63b840bc8fea83f7256c00041ef8ac624620d4c50b08e215720d3c4591ef905fe1028ed302fe3f1a039c3990352069c1b085fd002e01cc0f782b683e3357c66481791b0907be1cc834f1d8507ae38e93ec83bb07740f1c10703a1077e0eb81dd074d042e21b804307d90006000810a83bb0004a7741db80023b220ebc001249d07460008a44839f000451341cd80022c5a0e4c00114a1071e0008a60837f000462141b9800231e20dbc001191506c60008c82835f000459341ab80022b020cdc00117ad065e0008bf0832b000454541878002281a0c1c00118fd05f60008c2082f700045a9416f872e15fc16088690ee234b40db86cb075d058691d80911fc9057e32b81ea82b30bd474d415792f652ca09fc0c3018a2d8a09ac3492669041e0008106811b023409a826f04e253d49748016811b0e1419894cd027e0a6431082df0119055600083b4827b0004599413589664f6c8b7413386020a0c1428f4a814b0294014412b85a2084a094c57f1051006e00d8b230d522ca200dc6ab0035045e236939c822b0004637411180024a8a087c00118c903360008be317362942065c001234903060608ba90d562e0a060c6a90d5a2e1a05fc0011725014600082e9188500d62bd8376805f00041fa402780023052011c2c517b5007600080e101be30aa003c00124d1000e38c842d017d000600180270002001a001c5710196517c00180231781000e00180350046000c00e8e4d1889000e0178003019a56340284003805e563413d8003005e032c114837d0181032e0118a2a805f00bc01180cb019a043c47780cb019a01460118050821f2abc23f8a90819700bc011801d0006032c1918aaf189a0564173815e8197000c017802301960c8c55740cd805e008c09488ef145903060118955188e1b442d3860b09560742018c16d00bd008e01180310ae21634409876510b237648bc8ac28063007401881331a06204c3b285070176030401a91a7148e197409540c1926e04cc681881d0f7e044201ac41b003900be018800180021b6c01781328047008c726801c804703042b880350b1a204c40e87650f7e37640668023026903362b8858d10261d94ac285071bb220743df87e706ea27444ec839111da2bcc172827d068d00d62b88035003903062b8801d006200d62c688130eca141c05d82a480470e4401194d5152100762b8810f019a00d4060813d02662a945538115022e562400e8aaa822f033409e813315460e4408b8003151e0ef4011413d89c20b8208bc0cd0266274a066c0cd0ae2043e01a8d350181033601a80c1019a043c484813d032e2b44ac48116827b03340188003006a3504175410f82ae0e5448389dc819b00d4060810f0ae203342c7410f872a055c4838ac6819b0dac1ca8811102620743b287bf2b0a0ea408783a6806b03340aa8157006a15c40b082d7000604f42748dd928aa2be209ed45f027905862b889cf1a6a279a0afca710d622c6a0abc47b006105562b9815502ae07240af80030ede517c5db415f8ede0564552415782aa15cc0fe823d1a6a274a0aac4d9006104f60188a6a826b00c4a2f8a948267000c018412b8d8231ea094c00713a902fea3b93e106aa02fa092c5670e0a125435c86b30c4a01ea08dc3c3025a08ba08bc93715b1043e172810e82235354633410f872a05ba078d537228103ae2be891680bb161402e403585c600d2065c17705e502fe1c494f0811f069c278405d8a42)) (q (ReplayFast.packedGroup 6 0x519c0b285230b0654241ab81a1002e02bc04e80b722de071c02e80b882330e74a3281191c9a03f208cc39d023107a60f490490336414a0f4c1a3003a41120f2c465089d04b68fd812c815f02bc92b83c701ed077e2d4840483b702740c941d781f203dc03895a283ab00241f6415982b2443a0cac085010606520e6c493010905de0bb80a701063aea0d8c135238d064e0018493014905662ea9124818f035423340a5814a0cbc0c98003031a066438e849103964a9c0ac859d0db6152c0dc9319018e353c34381ce818f4a9c24881572b4645ec00286c5018d056605280030332063438e81cb254e12440ab95a322f60cbc2b1855f000a1b140ac80c7818e1a1c34081f7098e0ae453e82950552049c1088faf0b6d031e38e80c682b306640c680a500061c740e586da814b000c0c981bf014a056424881d482b306fc0e640a58326066400181bf03b606c40ac81d70149076e2af93190a9612742ce92a70d16073a0ebc28f28461534abf8adf1bbe019c79b40a5837e06c40ac8003031a06640c981df03ca0294a0881db0922055c344934b03ad07960cc81bf000606340e380a580aa4a9c36d80a483bf1b140b18b3b15de27cc5ab8b2305a6462a0d8c003031a4aac0d88493277107762a8941083b72b9c81341d780ce035c79f41cf839e416a0acc1db037e05640c6819903ae4a9c96080a483b706fc0ac92a7000606340cc81d720b602940e78043092200e41f541d780aa05660ac81bf036a000c0c68199038e12440ab941122f61a2c7c981d7172e32345268187018a3d020ebc0e113fe061c82d41d58086009a0acc1bf036a45ec0ac41cfa0a2065c8234159837e05640e6d2a70db606340cc80a500a905660df8003031a06642488157038e504434481590a2e01bcaa1841d204e0a545b04159862a05620e5d411038f150c2a893d708ad056636583fa8213031407081090e9a1d3c8a6876502b106fe24980028373010c1f481b78abe07d2017c545005d06c60c680030b06070c1ce810d25550076209801c810b021400e41af87aa00720d1c4110039066e207801c832f103400e41878c3a00720aac1552215042e2ee810a830707bc0f14181816e09da0bfc5dd087505f6246853b091105ee94d849d03c905d61778055288e00120aacff909da4472052c0a51fd502060aa808115c1055606f80e116ed05462c081ce8107020c00e414d8aea007209ec0c3018a2ed209cc2d12acd04be16782d317b504b60d18175000101460ce805080ff01fc00e412b803a04e4827412987e60072092c39d23a608f41e2831322c10456096812f178d04463688a42821f19d4310947a820f041c19483251569041e1098a7e81ff172c4eb40ed803a072c8f280ec810f021c00e40f39e220072075c3d30039038e05b82fe81b754bc06340cd866a3b6a065c10d2771031e893911f0dc644a205fc71d0fe1026e24394ba811b43547d78127292a436a033c181051627ba02bc0c501862fb2028c1fd0001013e10280db02fd00be2a6859c803b04540178c712846007462d802f18e228ec5e78e4d2b12302c63480f318d5011e22280ea805f0df400e8c5b147604540178c6911c21d8c3b4876d229a1e54431871d008e302c1cc80fb22f2481c16e8c39179e18dc13780fe808f007462d8a3b022a0bec5e78237165a482c635401d803a00be2488114803b011c63883a1147631a41a28bcf072200bc5968965156e513c1928b8b011a519c00e4047822a011ca118bce808f28ec16890330e2e0452017c39118d600bc51d8c711d3603841b88771229a376c42c87b703a900be08a8491284631a46358a3b02562f3a013c3eb11320fa200ecc6d0489000e00e81d1020e06fc001802f004e06aa001c107037e043c1c89331000500be6a08154804f4f44001401d827a07440838397037e060c74d877110b245e400140078a460672001c0c7035606dc0e88027000e007400181d1036e009c0038107003a032c0178187054a0c2c05d897b29be011c92d806707162b34087402f804e02fc01381d1036e001c08380cb003a196c0278295005e47d419b90d1219611640dc404f8196196c1c4897b29be013c1858293042e09c4a3f83370fc5013e065865b23ea011c146935107a2053c19b8fdf2196434c25881b0805f0cdc7af401d833602fc1678196800f009c0db958903a2001c08380cb009e0cdc0aa802f03ae007405f82d3043d00768bf81070a421274028830b01f200747c64051a3ea4e7c8e2404f83a206dc0139589020e032c19b80cd2041001e0839589000e00bc1c8805705ce076c10f80be800f00bcac48107019619642128337000e1b6c838804f091e49e484c819b022a0a1c7b5957f017e0214782404fab12032c17381db00a20eaa017d589021d009e0db81d1005e013cac4802705ce043c02bc47f0335009eac4810f004e0dbc0be81dd074a01463db8865038d013e0e881b7005e5624083865901c6013c06e950f00ae014447e811080a3543c91581dd020e1c0c08781110136083c02882e90279014602881ae822349bc15e88e70335015e083958905b20da408781df0f6e4534094813c809f015c16c804f06920d344554057856656240ee81250d16123c3418115057211248e4805702220944a89846d0bed0496159958903ba19640a88349069a0aec33982010d02) (ReplayFast.packedGroup 6 0xc24880d5008e039ca558687087d01ce1c080030e3a06d498d91830cfa01ca073c0032846124400b800101ce052a023ca03140a27e40f9804681cf28fc1dd8a1e81ab06fc0018491002e000404380c98e3a3ba2029c003092200860898a3c802f000c24891310866064c00b8053004203549b380e7000644c42198193002e008406a84910e3a014c197809b037e1a1c9e58d4f046a27f406486ab1e32439c11c90a881ab037405d95128043000c24880170e3a014c898843303260cbc0df80d50d0e353c11a8011013627f406486ab004248e47e240d58006124400b8053086606fc06a936701cf06fc00184910e3a44c4219819301cd032653180c9143503568988433032600b409f81cd030e3bea029c0170176000c898843303260cbc38e8491036a06fc1068381282e062c1aa812301f20a4486e80d50e9627f401680531d8a00747d540d5800610cc898871d282e0cbc00b80bb070208341aa829121ba04d433e81b501f2062c0c98491037e056c07380d513f1005e00191310866064c197871d092206fc00b81050316039c4fe418b8d0e0782082c0030e3a44c4219849101ae064c75f8003226210cc38e849101ae0cbc0d9843d1e6e005c799823913f9005e0018491005a041400b815b81c2037c38e9417181d04160019131005a10cc0c9871d092206d40df815b041a0e04a0b8355024603e47d581051d8a3c8400e897b23c23ec20adc003005a1c7424880d71ecd04be035812e829729745188a25048e298a09dd1c9027505060438ed51dc608ec76c40ed87d6058a073c0ed2392039a09dd1e501e5030687680c121d5040e88381031e2904e62af8527099612e4264955c804704e4011412f8abe0284389851d00b5046e12a82b6823311641438bd0820f43fc850910d1f7e1fa485f41059d8a3eac0cd8fac8207066c88940818102435a046c08d1ec103f62cc835e806716a42d6803281b710ec26085a901b6004c8ea40f19dd2413c0cd905881d7046c0a5859f1fc100d6193803481b716ac1f1844e819b477c06d91d48183066c7834093800212440d54073873209bc1c09265112232e4039950f23060a4414f824a81033be40cd90d4802f035c79b400f8006124c007833d002d01b621186810571005e00b806d001e020400080831db502060368017001e12440ca81e3019901b60078106802f029c007c0170196003c05c403d81d63c2200bc01722f6032c001802d001e00f40368b61020a0904081406d8006124400b917b0326032c016800f007a01b433e8687012604bc74f8081044a03f479240938d0e45ecaa18a13073e0204060406d802e45ec0658295142603c40408f92807b00f48bd806c807b124408c8adf007a024a08cc11909220a540ad9198825f47a41a491c680db32f4999806d020a0a5408cc49123c904165b08adf0572124401e813f0365040e0fb81ce81fb2e2416580c516e903c61cf826f03b1024e56f8b8905a20e440d6836f29422d8a01ec2d3059e04bc042810917b9003e00b809309ca024c00b950f0126032c01e800f0126005c065803d24ae03e4016926f04de01c419b865d01e100f601e93b88127000c08c809281833ee47dd81971f79024e06080cb02063b82040c08105a6024a060c00301963b04248897b017f02fc7dc801d03363ef48ef8fba817f4df441185a923aa3ef40d18fba805b000c2198003005a032c00b9131032603e40ff402d800600b48984037805240e4373905a805b000c1cc820d00060e6401680bf0006511407e402d805a0ccc0c98003073251148a186c50182032c00b8ee5006e0414a3192571e8900b6199819300060e64a229143031607a401686c51dca00dc082932d1e8900b60c583330326000c1cc94452286032c09d814101fa160401681e7099a49b46e680af006d07a6199819300060e64a2280cb0d46030407e8581005a1054a0a841903ce184c9c283132a2503061998193000651148a180c10e3a124c0428ee883cb14b400140cb8006148c06582eb05de001405486db288a0ccc014839907910786a3b838106aa08ca0c1c2530305076e05981e4830709642f0416383d2058a031c0630305071e0249382833b3e440d18f9482c73b7477181971dbd056ea879512823312440ab40cb8006148c07240178232000c0ce80170a5a148c01d95a301c5005e0ce80030232005c6ab84930866032a034d11d032e441200bc0e50006067408c9467021a01a400b84930145005e001819d002e015c1ab81650232519c034815b013a072c3458261060e20920a7c14f05a20b2c5dc414f97be0b1460e40578662064a00bc1a50006160c0b29467023253d4a328359021a02bc0ce84912a220a3c0a783570326076c00b83e90d8a058c02b8f3e833b000c2c18119034a071c0fa81ef06620784a32816528ce0d640ce810d29ea02bc0a741e183ea07bc001843303c107d60e380030b060464291945b0736038a0f7c1c70006046424881ef0e3a2d8419b80e3070a51940b2946706aa54dc086921483df000c24881190926081c2a182cd01c608dc06b80b8838f000c89881c703c3046407141c78a46468a071c6db08ce00a4165844681733b840828f3e802f160c0d2852328ca0594a33810d29ea0d241aa8359002e0cc4057814f033a078491e40af8abe1274a0a80e30ab9005ea32835906aa))) (q (q (ReplayFast.packedGroup 6 0x5340a5849d09aa06fc0c3807907ae05ea03cc14d037e061c07381f300f1039e10f82110b2a032203cc14d043e050c0a5849d09aa12b40df8187080a475409c801302ce01e408484cd24da092426740cb827e4d9a063c1e502c2053406381d103aa475ca1681750b66004c0b8818501d2042410240c781e6031c0f28dd50469031e07981e501e2031c0a6821902c2042407380f303ca065c08480f31e92413c83984592066032c51e401b803641ea0cbc6870255034e08480670365031e0a68161021203a40c280f30332079406b94df28fe02cc069835f094e1a7434c80c70d02211a063c19703ca04240a681572a2203cc34682550572031a0cbc18501d20794084814d01ae034ca3f80b306be537c0b084a70d321a7407981990d0e211a031c063042d05e60bc81a3041105c66e08db5032e00746dc82191991056e12a83f9057104e66718e83003a394204dcd3101bd02160b0817d02b604e404d80290222020c04286d11511026e04d816102b6029c0be92c11ab6058a09cc16102b6029c056c0f31dd1026e0798093821205840be80ad0126132c0ad80a70272026c1cd833b02e2013a04dc13902b647940c284cb015a058404984b90992029c0a581f50772035c1a7835f0146239c507808302ee49ec04d413982b6479405684cb0992553420440ad82c204e419e80ac8273033c0c28dd508d102b60b08001027202b211bc30d061e0e146a64235821203a40c2814d02c20f9c1f485ad0b56002c006844f094e0d7a039c07313e908be117905c824f049c507422f81e641ca115c0e9030a15740c784db0b5a0f9a111c0e9030a0fa41f3800b0b5a16ac26d8205889e0d7a06dc2fd030e036c013800b0012475430685a907ce12fc10240db81b648120eac14d02c207448eb85a903a905d68eb8401002a54c2073c4350a0901a603491108147028c6624005800a039c0ba40e1829603849ce418f8296061425c835e8243063c27c81212935086e8e4840504c5081e1f480de83ef3e440cb8f9483bf061c0a5849d06bd067e0c280e900160024227821b06bd064e770905b003a411a085cf15223e007488340fd8aae155407e40dfa0b2037c0cb81a31e1503f625d885481bf3c5c0cd9108814b128429940a38016514a04ec1a50356070c03a88cd073a4bec27a4099a1b23be40d190d6812f3c4c88e81a32221022606f90d8803f007c028405b9dc2416c00e81f680b33b840d1905080af049c14a8bd0807f061c0a5805a806f0ccc052402b80560fc40e7402b821200dc015809d013205341f583e903be03f201bc03f0056027402c93d7029a022404e8405006e0f6c02b9468811302740a68187093a081c0c4822a80b300fc015809d029a073a01fc68b08564162015c059007d009601280890055016602c814d00d601bc04b8223039d00fe0a68193014600fc0cf810b0a1e10ac01b410b829a4142051c1bf014501660c3814d02160164999410b821608bc0c990368217042c0a6822f0086442c218915d0dd2443a117c04300de107c05142259f7a10ac7dd42238a2e181c0c3805e843f127410341b791ce283a058c0d70162450207ec211093a06240db400381fa000a10bd1b7000504be0978002800f001c00141398272000a0e5c1cb0005084e21980028423566c00141dd83ba000a106c457000506de0db8002837306e40014207a632000a057c0af0005075e0eb8002805f00bc001415182a2000a013c0270005081611780028403088c001416f82de000a0ffc237000507f6235800283ef115400141f5841a000a0f9c28f00050186030800283df0a6c00141eb90da000a0f4c415000506ce0d9800283c7568c00141e194b2000a0eccd5700050746a548002839b353c00141c5a846000a0dad08f000506b63f8800283574aac0014195a262000a0c5c1c50005061e2c08002830b164c001417d8a3a000a0b0c5290005056e2938002829b148c001414b8abe000a09ac7170005048e2c1800282271c7400141098922000a082c59d000503ce2cd800281d3165c00140e78ac6000a070c5610005037e86a801d1df1037630491c906260ae2010c00f00410356001854f06ca15642aa8547019e16740df80fc819f4f7c00140c9888203ca00dc01b0b3e105c91d40c3a206443c0cb911a80e7004403981d122620cbc18a871d03a2030c08886db22520cac37540c39a8227a2039c01100e6074438e89e907361fc4204816080e7074438e8a3d02221b6c4f4823701ae044c7c14017818a030c5f54011837e000c248871d002e011c03980dd0192033c06a80a701be00440d940dfa7d60ae41a68251263503560018491019e035c023807301ba544a067c003008e056c03940c981c2037c6074073837e000c24880170002011c04184810192000c2488047017601cc00840c9837e000c24880170002011c04184810022508c06480c518e503264a587730e621dc43b280830212303463d866f051234940be814d0d9631d41f8829b18ed014e51f80e9143d011e029804700061244205404780061c74a0b81bf0006124400b800101ce011c04380cf01aa0322073c003070244c40f5832d01cd035624881bf0261033e1c0801700061c740df807301aa048c0534053802e000c0df80bb020a029c06780528247061407340cf87021c740679130820b02ec02980d580e6) (ReplayFast.packedGroup 6 0xd7c027800f23b2007c8ea82b30679007e00e8185004e06fc0748007000a0424000801703e20d7c8ec804f003e0034007816300631a0434382b909be00b200bc027003a03a40c28017001a001c0078109037e34c40b186810d0e0514aa2835f23b20ae46f492e7005b544c0d881b6804f001400e800d000e003c0df80270a66128c920800f0aa600740678557000a06fc003800d004e14cc0f084f70946058c343802d0212000419e804e805b043c01640278aa603a406781bf010a127c01381630d0e1884016c623004900ae25280a4804f155c2a984f50789007e00e80f3002e0034003800f021206fc92d80d7083a058c3408687030601e200ec01d000a007c915862a803f00740078007001a007c0a28109037e0ae420e812d0191007e0df86810cea0bdc064401d800e04240284017800a4a2c003800502120004027950f00120034003800f021206fc002833d067207b4aac841d01ae058c3438e2c801b001c08481bf002e18dc8cc81370116002c0069453031d005e00281bf02124794003800f0002005c00f802b07d20fac0a580850b5600740c380270322050404781471c5a035c06588e702ee27da00ec2fd003900ae0038005002e007c0df810923ca0004004804d0092003407980e9010a46f41f3823f0b524754015822302f23ba2015c35d069e13146e68311247500360268009001a0014084816d00a1007e08481bf000a1a2c8fe817f25fe024c0d6801e802f06fc08491e5000e005c9be92ff052a239ca879513141d005e00781bf000e08bc002810923ca02f413382630436083caa2801d01e646f49bf83390d1a55341588016803b016482d40178d06003c002800702120ce404f806301ae544c02e4007800a04240df8007008600ac1f5803300a9001e00b800701e6003c00281bf07f209040954017800a06fc053800f0d02056a003c00f000a06fc1fc82410212001c021802b07d6028402a85e7007201ac0ac80290dc60552003c00f000a06fc1fc8241000e015436d86d100d1001e0078005037e029c1fc82410566005c050800d000d005e0df8005030e029c12082b300d6017a007c00f002e014c00b801d13d60dbc002810913e2279401a8000803b042400b8073021228f44f88445038a073403383ef2ab5005e0df800502120004041800f002e03cc774800f000a04240df801701e604c47a4800f002e03cc0809032802f06fc00281090002020c77081311e7e0404813400f81f200140848001037e005c00780831a7634e47608479254e01bc0058f930c1a0782007c01701f204240df80051a7634e406d8f8f005a3c744bd813123c2003c00e8f94805b06fc69c81091a76036c7c78a3d08b23e5c3448f9e802f00c400b802d0212004403381c500e500b600b802d01f2001408481bf1f2200dc5218129149a042400281fa806f00ac760819d23fa05f47c9402b8a0a008e0be803e802f00c405d802d000a042400081bf010600ac053804307d6057c033801700460e5c6734031805a03e408481bf00623c744bd8117297255ec2d581db031e02fc7634031821206fc00281311e3900b601680f9021206fc0028f1d1f223e3c098819b1d8100b607c8109006203e40df802b005a07dc7c74031947a06fc7c7845903ee1a1c7cb40238212008c0338a3d008e07e416482c30776285a016c005037e029c084813101f21a1c345825b052a00b479480238212019c062813d0022008a016c29502123c847d58fb302323ffa015c1bf000a0424000808301f23b02007ccc1198606fc8ea91d70b66076c0f08ec6800f061c0184005837e031c003802b0d0e001401586870212003c8f2937d015600ac084800f25fe002c8fe8061001203d49be8d49280d003e04b802d00ee003c046402d800e00aca168037005a020204bc077000e00aca1686870d16042451e8103220e44840ab81a680ef001c015942d0d0e1a2c0848221012e28f4058829d0206441c89090e104b606bc03b90a48163025c003802b285a1a2c0818109042600ac340868704b6095405580d728fe54440e28cf9016206d47d78a1d1452279426e8a2081570a5409340978442001c015942d0d021a1c084809704b6095406e80d700ae03141168f611ef23dec0558f5881bb00ac04b825504b60884003942d0d021a1c345861b021209ec14a951121c2041c06e81fd222642943f490c481bb3f041128fa5015718a40948498812f001c015942d0d16040a046c02b0d16438203cc0d704de05740558232805701e4003802b2802042417e92a70da24474882801d1e2501e6084800700560bf49538055148600b4044402b8056073a01bc037032900ae08480070056010c1f585e700720f6a015c00700f200ac02a802d013101e60038a43005700ac368809680571b6c003c109037e001c01583e703ce001c0df802b043a47f40a683da80bb28f45078641148d00ae0d681bf026a00ac02e89e902de291a015c1bf0322001c0a68187029603ec06d821103de006e0f382310351001e00d81bf000e05340c9401b800e05340df802a800f01e40df814d0d16001c21581cb02a205940c4818d0c0e1b640ca818703e610ac0a885db0d961a7c11b801a800f05340df868b020605340df868b0d021a1c08480792392108c8f0937301ba25ec0ee800703421b7ca8c832f06620a545b0808c80f3)) (q (ReplayFast.packedGroup 6 0x52c362809101a100260df8005021200040018083010e01f4089868b067200244ff892513f50026133813b04c9000e0058109037e003c0018009254e0bf40c94009837e00140848003001e002c00381230012052c0828689002e005402181ce802b048c95880a103820054a4d4017800e048c08481bf000a032404c91e5002e071ca6f897b02e6070200bc0b9015500267708505039d000e0058007024607cc0d28109037e005c00c850902d64b7400491d5031616cc001401981aa001c09181a5021206fc00281ab04061c9c1558473021a02bc28a811f00a1002600b81bf000e0694084800b024607cc284816b25ba47542d98009000716c400181df0199002600b81bf000e05ac8ea85b30a12069408480d501b6003c005812303e6002400281b506aa00640a58023043e06b40ef81e901121a240ed84ad060a3af414b955304ce008200cc007036a0d4c0df91d5034a042406a80db2392003c005812303e60024002952f0326029c23c801901de0ce200bc00f001604240df8017003a006e0038123034a04240df814b03be07bca0a85590035007610e83e70b5a16a436c83da802f06fc0e7400f8016001c09181f3001200140848001037e1a04343868b020a150c0a5800f002208340a8816b02d2181c2ed81e70db2189c34f801d0376007c05a8f152a22036412e92c5044e046ca998016803f11cc78a401d824604140a5800103163c5409880a100820974962822701de005e4738321022a3f32008c007037e4dcc21181aa801f0424004800b000e1a2c34390e1001e3c54a8880d900ae02ac0628f3e801f07ac36d802901c60442005c0070246069408481bf000a033c074800b06be003c00b81c1024234c41159241010a00743408687002100760df8162802f03a40038123037e0694005835f01e6033c00480050026005c00e867d003e11cc0868cc5004a13d406f4025803a0024005801301d2001c09181bf034a0d7c00b867d003e0434662800508e603cc46680de803f001c00281bf01d2048c0d2835f0056033c954820309fe05ca00ec00901d2001c09181bf034a002c1af801700260014007802b01e6033c346801d040601ec05a82b109fe03f40e9401d837e03cc004800b00261a349d8800501d2001c09181a506be0424239810d040e12e406f4017800a06fc007802b000e048c0848001014e005a009c005037e03a40038123034a0d7c007802b019e042400086810d0e004c0088017810a4904101833d021a05240274011800a003c09186210c46004408e863504161952007c4a3001d004609181a5000a0042009c123034a001405384730c42188c008c203004a13fc007c49f0a65002e0798007021206fc002800b016e16c42e194530b5616cc319868d0c4e02b4239839d0235002e00785530012001c0918109038206d40f5818b06a60d5400586870022544c06b80b32725004607980e90d0e46d40a98007024600140848001037e029c0989283243216549ab8065025e067c18481c9271e053c19087cd01d5002e0df80070246070469880f30212004434680a328a6058c00592188023001c0df8123038234c40f5855301d20694084800528f21ed49018677033e004c2d480a101d9003e2a980e901e600240038123034a04240df8005001e07040f58d310022005ca3c87b5240619dc0cf80130b5202841f580de802f06fc0848007001203cc0078011000a1a34a29800b0026028405640118012001400381b501fe0d540c58123038204240df8687015a04c4941921926ae04cc5078065014d003e2a98123000a02dc2d885c328a616ec2d585b30d1a0c4c313800f01ee11cc03886d90a36044478d400f8b6218cc2e1839d0302046c12980ff1e0d00260038123021206fc08980a903b20e6c1dc834d06a20024007800d016e16c42e18fa328a616ac2d9944b0d1a094c313400f8736044c1dc8351069a10240ff80d7267207640548123034a0014082802f0a86052c1008091001e04340928ed1014e06e412e82a12476030a007ca3d25620fa475c803d04510026003839b02260ee41a8834d024606f408481d903c602a400281bf00121a049b991fb289603dc239810d016e4bfc03f800d800e0e6c0f18123034a001407484ff07450026003839b02260ee41a8834d081204240ff81d903c602a40d281bf000a00240748d31001a058c053847304a200ec0c084fe801b001c1cd811307720d440ec81e3034a04240df822b0146170c346400981ae048c0d28105005e150c100800901723be2004c473037204940e74007801e001c1cc8011022600140848001037e505c72693ed01ae019c0698073069a020c15d83f91d7d001e004800d000e005c064868b037e003400380090206005e004800d000e003c0df8193037e47240364009803a002400280e9030a033c00b800d000e003c08481bf0a6601142f781492a1e012c00f81630d021a1c016401f800a06fc29980f3019e37540f04009800a002400b800d000e003c08481bf23b20074022803102c618340059582803b03cc0d680e4801303cc00b800f037e001400a8009003a05240d683c4803b03cc0068007037e03c200bc00d000e003c0028109000206fc00e80f3030a03a4013801703e20d7c00f8013240603c48e480750571007e00e8185004e06fc0748007000a0424000801703e2) (q (ReplayFast.packedGroup 4 0x436d92a102fa00443464001800e0e740d5810d002600240df8005021200040018083024600a4088817d0a360fa42a9800e8027002407480d5000e048c0df8d31013900463438007001203cc08481bf000601f40918137001e085404d81c0801f002400281bf0a6603a406a800300fa001c0d284f502c500360038109036a004410a8009000e03cc00681bf0246070c69880d50212000c03e81a5001d004600681bf0012001c09181c31a6206d407980d50212000c03e81a50d1a170c007c22b01bd00360df8009000e048c0e18d31037a06d400580f3000a04240008003010601f434080130b6202dc2d585b30c6603dc31382b704a6172c00691fd018100360048005021200040df8003010605f404a400b801203cc06a8007021202a40f181d9073600341dc85c30b6202dc1a6862f03ae1a348fd944a801306fc0848007000600240028001010601f4005800f0d12004406491e5002a006c08b824d024d005600881bf0212001c00180090016003c344807d002d00460df8109000e000c06a80090016003c03e81a501b6016a007c12300fa0414085814b000a000404191e501c20934aa78126801706fc08480070006048c03e868b002204140a591fd02050026003812303e603540df8005021200040018083034a0024082802f0402) (ReplayFast.packedGroup 2 0x4c00480f3037e000c03e800f01be003c0008007001a002c004800300fa069408481bf000a47948de937f044655341ef8084801f00040048005021206fc001801301e601f407891fd25fe05f43894001800e00341ce8013001203cc08481bf000601f40d5810d00024bfc0784001800e00341ce800901e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31639 : (runProg 6 (evenMask 217) (s31639,get4 s31639 0) p31639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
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
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h27 h44 h46 h60 h63 h64 h72 h78 h80 h88 h91 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31639 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3715,(R (R Z7400 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z936,(R Z4789 u72 72),Z936,Z936⟩,⟨(R Z1812 u103 103),Z5501,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2590 49),(R Z6424 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z158,(R Z3991 u72 72),Z7490,Z158⟩,⟨Z1107,Z4941,Z1107,Z1107⟩,⟨Z1995,(R (R (R Z5685 u27 27) u91 91) u103 103),Z1995,Z1995⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z6600 u64 64),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨Z356,Z4270,(R Z7750 u44 44),Z356⟩,⟨Z1347,(R Z5214 u103 103),Z1347,Z1347⟩,⟨Z2223,(R (R Z6044 u16 16) u80 80),Z2223,Z2223⟩,⟨Z3195,Z6833,Z3195,Z3195⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4495 u27 27) u91 91),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u93 Z1528 93),Z5342,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z6228,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3495,(R Z7030 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3767,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z31 65)⟩,⟨Z989,(R Z4815 u72 72),Z989,Z989⟩,⟨(R u104 Z1849 104),Z5537,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u120 Z2661 120),(R (R Z6466 u44 44) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4017 u72 72) u103 103),(R Z7547 u44 44),(R Z189 u72 72)⟩,⟨Z1152,(R (R Z4967 u27 27) u91 91),Z1152,Z1152⟩,⟨(R u109 Z2116 109),Z5736,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2942,Z6668,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R (R Z7826 u44 44) u64 64),(R u65 Z447 65)⟩,⟨(R u60 Z1429 60),(R Z5239 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2272,Z6082,Z2272,Z2272⟩,⟨Z3317,(R Z6889 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z616 u80 80),Z4556,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1606,Z5380,Z1606,Z1606⟩,⟨(R u49 Z2491 49),Z6280,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3546,(R Z7083 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R (R Z7442 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z1005,(R (R (R Z4842 u27 27) u72 72) u91 91),Z1005,Z1005⟩,⟨Z1868,(R (R Z5592 u27 27) u91 91),Z1868,Z1868⟩,⟨Z2754,Z6512,Z2754,Z2754⟩⟩,⟨⟨(R u14 Z256 14),Z4072,(R Z7614 u44 44),(R u14 Z256 14)⟩,⟨Z1202,(R (R Z4997 u27 27) u91 91),Z1202,Z1202⟩,⟨Z2171,Z5958,Z2171,Z2171⟩,⟨(R Z2993 u124 124),(R (R Z6733 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z500,Z4379,Z500,Z500⟩,⟨(R u29 Z1468 29),Z5266,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),(R Z6122 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3372,(R (R Z6940 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z772 u80 80),(R Z4628 u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5431 u27 27) u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,(R Z7154 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u1 Z101 1)⟩,⟨(R Z1037 u88 88),(R Z4871 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1951 104),(R (R Z5656 u27 27) u91 91),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2780,Z6560,Z2780,Z2780⟩⟩,⟨⟨Z309,Z4194,(R (R (R Z7672 u44 44) u64 64) u88 88),Z309⟩,⟨(R Z1304 u91 91),Z5194,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R (R Z6786 u16 16) u44 44) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R Z536 u27 27),Z4442,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1496 93),Z5316,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3439,(R (R Z6975 u44 44) u88 88),Z3439,Z3439⟩⟩,⟨⟨Z906,(R Z4768 u72 72),Z906,Z906⟩,⟨Z1749,Z5458,Z1749,Z1749⟩,⟨(R u113 Z2553 113),Z6364,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3672,Z7245,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R (R Z7408 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z959,(R Z4797 u72 72),Z959,Z959⟩,⟨(R Z1817 u103 103),(R (R Z5521 u27 27) u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2604 113),Z6432,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z162,(R Z3998 u72 72),(R Z7500 u64 64),Z162⟩,⟨Z1116,Z4946,Z1116,Z1116⟩,⟨(R Z2000 u40 40),(R (R Z5696 u27 27) u91 91),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R Z6638 u44 44),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4281 u103 103),(R Z7758 u64 64),(R (R Z375 u16 16) u40 40)⟩,⟨Z1354,Z5220,Z1354,Z1354⟩,⟨Z2230,(R Z6054 u88 88),Z2230,Z2230⟩,⟨Z3207,(R Z6841 u44 44),Z3207,Z3207⟩⟩,⟨⟨Z593,(R (R Z4508 u27 27) u91 91),Z593,Z593⟩,⟨(R u93 Z1535 93),(R (R Z5352 u27 27) u91 91),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R (R Z2456 u40 40) u44 44) u46 46) u64 64),Z6238,(R (R (R (R Z2456 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2456 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3501,(R (R Z7069 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3774,(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z36 1)⟩,⟨Z993,(R Z4824 u72 72),Z993,Z993⟩,⟨Z1853,(R Z5560 u103 103),Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R Z6474 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4023 u72 72),(R Z7565 u64 64),(R Z193 u72 72)⟩,⟨Z1167,Z4974,Z1167,Z1167⟩,⟨Z2136,(R Z5766 u103 103),Z2136,Z2136⟩,⟨(R u60 Z2958 60),Z6680,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u14 Z466 14),Z4336,(R (R Z7832 u44 44) u64 64),(R u14 Z466 14)⟩,⟨(R u60 Z1433 60),Z5245,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2281,Z6090,Z2281,Z2281⟩,⟨Z3321,(R Z6900 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4568,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5401,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3559,(R Z7106 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R (R Z7447 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z1009,(R Z4849 u72 72),Z1009,Z1009⟩,⟨(R u109 Z1905 109),Z5601,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2758 u56 56),Z6528,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u14 Z267 14),Z4080,(R Z7629 u64 64),(R u14 Z267 14)⟩,⟨Z1207,Z5005,Z1207,Z1207⟩,⟨Z2176,(R (R Z5970 u16 16) u80 80),Z2176,Z2176⟩,⟨(R Z2998 u124 124),Z6742,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4399,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1484 93),(R Z5277 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),Z6134,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3384,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4668,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5437,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3637,(R (R Z7188 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R (R Z7475 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1042,(R Z4887 u72 72),Z1042,Z1042⟩,⟨(R u104 Z1961 104),(R (R Z5663 u27 27) u91 91),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u63 Z2802 63),(R Z6574 u44 44),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z320,(R (R Z4208 u27 27) u91 91),(R Z7690 u44 44),Z320⟩,⟨Z1322,Z5198,Z1322,Z1322⟩,⟨Z2206,Z6008,Z2206,Z2206⟩,⟨(R u60 Z3067 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z551,(R (R Z4470 u27 27) u91 91),Z551,Z551⟩,⟨Z1500,Z5322,Z1500,Z1500⟩,⟨(R u109 Z2363 109),(R Z6188 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3455,Z6987,Z3455,Z3455⟩⟩,⟨⟨Z921,(R (R (R Z4772 u27 27) u72 72) u91 91),Z921,Z921⟩,⟨Z1760,(R Z5465 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2557 113),Z6378,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3679,(R (R Z7298 u16 16) u80 80),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R (R Z7412 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z969,(R Z4802 u72 72),Z969,Z969⟩,⟨Z1828,(R (R Z5525 u27 27) u91 91),Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6444,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z166,(R (R (R Z4004 u27 27) u72 72) u91 91),(R Z7509 u88 88),Z166⟩,⟨(R Z1142 u88 88),Z4953,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5719,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u49 Z2895 49),(R (R Z6652 u44 44) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4306,(R Z7780 u44 44),(R u1 Z408 1)⟩,⟨Z1358,Z5225,Z1358,Z1358⟩,⟨Z2236,Z6062,Z2236,Z2236⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6863 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z601,(R Z4522 u103 103),Z601,Z601⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5357 u27 27) u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R (R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46) u64 64),Z6254,(R (R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46) u64 64),(R (R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3525,(R (R Z7073 u16 16) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3799,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u1 Z40 1)⟩,⟨Z997,(R Z4829 u72 72),Z997,Z997⟩,⟨(R u104 Z1857 104),Z5572,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2719 113),(R Z6484 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4032 u72 72),(R Z7575 u88 88),(R u65 Z226 65)⟩,⟨Z1193,(R Z4983 u103 103),Z1193,Z1193⟩,⟨Z2156,Z5802,Z2156,Z2156⟩,⟨Z2971,(R Z6700 u64 64),Z2971,Z2971⟩⟩,⟨⟨Z475,Z4347,Z475,Z475⟩,⟨Z1453,(R (R Z5252 u27 27) u91 91),Z1453,Z1453⟩,⟨(R Z2291 u124 124),(R Z6100 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3335,Z6908,Z3335,Z3335⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z4592 u103 103),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1645,(R (R Z5419 u27 27) u91 91),Z1645,Z1645⟩,⟨(R u113 Z2510 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,(R Z7112 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z87,Z3861,(R (R (R Z7454 u16 16) u44 44) u80 80),Z87⟩,⟨Z1023,(R Z4854 u72 72),Z1023,Z1023⟩,⟨Z1924,Z5619,Z1924,Z1924⟩,⟨Z2768,(R Z6542 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4087,(R Z7638 u88 88),(R (R Z294 u72 72) u78 78)⟩,⟨Z1215,(R Z5021 u103 103),Z1215,Z1215⟩,⟨Z2180,Z5978,Z2180,Z2180⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6757 u44 44),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4422 u27 27) u91 91),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1488 93),(R Z5286 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),Z6148,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,Z6954,Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4736 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,(R (R Z5445 u27 27) u91 91),Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3645,(R (R Z7193 u16 16) u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3934,(R (R Z7481 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),Z4926,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1966 104),(R (R Z5670 u27 27) u91 91),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z2810 u56 56),Z6582,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z343,Z4226,(R Z7714 u44 44),Z343⟩,⟨Z1333,Z5202,Z1333,Z1333⟩,⟨(R Z2211 u44 44),Z6020,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6808,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z561 u91 91),(R (R Z4479 u27 27) u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1504 29),Z5329,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6198,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3462,(R Z7000 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z925,(R (R Z4776 u72 72) u103 103),Z925,Z925⟩,⟨Z1765,Z5476,Z1765,Z1765⟩,⟨(R u49 Z2576 49),(R Z6402 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3688,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3762,(R (R Z7419 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z984 u91 91),(R Z4806 u72 72),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u104 Z1845 104),Z5532,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2626,(R Z6454 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z181,(R Z4010 u72 72),Z7520,Z181⟩,⟨Z1146,(R Z4958 u103 103),Z1146,Z1146⟩,⟨(R u45 Z2089 45),(R Z5727 u103 103),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2927 113),Z6660,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4316,(R Z7819 u44 44),(R u1 Z421 1)⟩,⟨Z1425,(R (R Z5235 u27 27) u91 91),Z1425,Z1425⟩,⟨Z2240,(R Z6074 u44 44),Z2240,Z2240⟩,⟨(R u120 Z3305 120),(R Z6882 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z611,Z4534,Z611,Z611⟩,⟨(R u93 Z1581 93),Z5367,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u104 Z2475 104),(R Z6268 u44 44),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3536,(R (R Z7078 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3813,(R (R (R Z7437 u16 16) u44 44) u80 80),(R u1 Z44 1)⟩,⟨Z1001,(R (R (R Z4838 u27 27) u72 72) u91 91),Z1001,Z1001⟩,⟨(R u104 Z1861 104),(R (R Z5588 u27 27) u91 91),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2742,Z6496,Z2742,Z2742⟩⟩,⟨⟨Z244,Z4058,(R Z7590 u44 44),Z244⟩,⟨(R Z1197 u88 88),(R (R Z4993 u27 27) u91 91),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2164,(R Z5830 u103 103),Z2164,Z2164⟩,⟨Z2989,Z6714,Z2989,Z2989⟩⟩,⟨⟨Z488,Z4369,Z488,Z488⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5260 u103 103),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2302 45),(R (R Z6110 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3352,(R (R Z6935 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4600,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5424,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,(R Z7130 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z1030,(R Z4861 u72 72),Z1030,Z1030⟩,⟨Z1943,Z5641,Z1943,Z1943⟩,⟨(R u120 Z2774 120),Z6550,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4104,(R (R Z7667 u44 44) u88 88),(R Z298 u78 78)⟩,⟨Z1254,(R Z5034 u103 103),Z1254,Z1254⟩,⟨Z2185,Z5988,Z2185,Z2185⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z519,Z4428,Z519,Z519⟩,⟨(R u93 Z1492 93),Z5298,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2325 109),(R Z6166 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3424,(R Z6964 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z883,(R Z4740 u72 72),Z883,Z883⟩,⟨Z1734,(R (R Z5452 u27 27) u91 91),Z1734,Z1734⟩,⟨(R u49 Z2532 49),Z6350,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3656,(R (R Z7199 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3976 u72 72),(R (R Z7486 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R u93 Z1088 93),Z4932,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1989,(R (R Z5675 u27 27) u91 91),Z1989,Z1989⟩,⟨(R u120 Z2867 120),Z6590,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4258,(R Z7734 u44 44),(R (R Z350 u72 72) u103 103)⟩,⟨Z1343,Z5209,Z1343,Z1343⟩,⟨Z2219,Z6034,Z2219,Z2219⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z6822 u44 44) u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z567,(R (R Z4487 u27 27) u91 91),Z567,Z567⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5334,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2395 45),Z6212,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3488,(R Z7017 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z931,(R Z4785 u72 72),Z931,Z931⟩,⟨Z1788,(R Z5486 u103 103),Z1788,Z1788⟩,⟨(R u49 Z2586 49),Z6412,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3707,(R Z7377 u44 44),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3716,(R (R (R Z7404 u16 16) u44 44) u80 80),(R u1 Z4 1)⟩,⟨Z946,(R Z4790 u72 72),Z946,Z946⟩,⟨(R Z1813 u103 103),(R (R Z5509 u27 27) u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2591 49),Z6426,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z159,(R Z3992 u72 72),Z7495,Z159⟩,⟨Z1108,Z4942,Z1108,Z1108⟩,⟨Z1996,(R (R Z5688 u27 27) u91 91),Z1996,Z1996⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z6630 u44 44),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨Z359,Z4276,(R Z7751 u44 44),Z359⟩,⟨Z1348,Z5215,Z1348,Z1348⟩,⟨Z2224,Z6046,Z2224,Z2224⟩,⟨Z3197,Z6836,Z3197,Z3197⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4496 u27 27) u91 91),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1530 93),Z5345,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2412 109),(R Z6232 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3496,(R Z7036 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3769,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z32 65)⟩,⟨Z990,(R Z4816 u72 72),Z990,Z990⟩,⟨(R u104 Z1850 104),(R Z5543 u103 103),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u120 Z2667 120),(R (R Z6468 u44 44) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z4018 u72 72) u103 103),(R Z7550 u44 44),(R Z190 u72 72)⟩,⟨Z1154,Z4968,Z1154,Z1154⟩,⟨(R u109 Z2121 109),Z5738,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2946,(R Z6672 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z455,Z4328,(R (R Z7829 u44 44) u64 64),Z455⟩,⟨Z1430,Z5240,Z1430,Z1430⟩,⟨Z2275,Z6084,Z2275,Z2275⟩,⟨Z3318,Z6892,Z3318,Z3318⟩⟩,⟨⟨(R Z617 u80 80),(R Z4560 u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1627 u16 16),Z5385,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2495 49),Z6284,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3547,(R Z7095 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨Z1006,(R (R (R Z4843 u27 27) u72 72) u91 91),Z1006,Z1006⟩,⟨Z1871,(R (R Z5593 u27 27) u91 91),Z1871,Z1871⟩,⟨(R Z2755 u56 56),Z6516,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u14 Z261 14),(R (R Z4073 u27 27) u91 91),(R Z7616 u44 44),(R u14 Z261 14)⟩,⟨Z1203,(R (R Z5000 u27 27) u91 91),Z1203,Z1203⟩,⟨Z2173,Z5960,Z2173,Z2173⟩,⟨(R Z2994 u124 124),Z6735,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z501,Z4384,Z501,Z501⟩,⟨(R u29 Z1473 29),(R Z5269 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2314 109),Z6128,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3373,(R (R Z6941 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R Z773 u80 80),(R Z4643 u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5432,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3632,(R Z7169 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R (R (R Z7472 u16 16) u44 44) u80 80),(R u1 Z102 1)⟩,⟨(R Z1038 u88 88),(R Z4874 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1953 104),(R (R Z5657 u27 27) u91 91),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2785,Z6564,Z2785,Z2785⟩⟩,⟨⟨Z310,Z4196,(R (R Z7677 u64 64) u88 88),Z310⟩,⟨Z1307,Z5195,Z1307,Z1307⟩,⟨Z2203,(R Z6002 u44 44),Z2203,Z2203⟩,⟨(R u60 Z3054 60),(R (R Z6787 u16 16) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z542,Z4450,Z542,Z542⟩,⟨(R u93 Z1497 93),Z5318,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z6182,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3451,(R Z6976 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z907,(R Z4769 u72 72),Z907,Z907⟩,⟨Z1755,Z5459,Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z6366,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3674,Z7254,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R (R Z7409 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z960 u27 27),(R Z4799 u72 72),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1818,(R (R Z5522 u27 27) u91 91),Z1818,Z1818⟩,⟨(R u113 Z2605 113),Z6434,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z163,(R Z4000 u72 72),(R Z7501 u88 88),Z163⟩,⟨Z1119,Z4947,Z1119,Z1119⟩,⟨(R Z2001 u40 40),(R (R Z5700 u27 27) u91 91),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u120 (R u104 Z2883 104) 120),(R Z6640 u44 44),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4282 u103 103),(R Z7776 u44 44),(R (R Z377 u16 16) u40 40)⟩,⟨Z1355,Z5222,Z1355,Z1355⟩,⟨Z2231,(R Z6056 u88 88),Z2231,Z2231⟩,⟨Z3208,(R Z6847 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z594,Z4515,Z594,Z594⟩,⟨Z1553,(R (R Z5353 u27 27) u91 91),Z1553,Z1553⟩,⟨(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46),(R Z6246 u88 88),(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46),(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46)⟩,⟨Z3503,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z37 1)⟩,⟨Z994,(R (R (R Z4826 u27 27) u72 72) u91 91),Z994,Z994⟩,⟨Z1854,(R Z5561 u103 103),Z1854,Z1854⟩,⟨(R u49 Z2688 49),(R Z6476 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4024 u72 72),(R Z7567 u88 88),(R u1 Z195 1)⟩,⟨Z1169,Z4977,Z1169,Z1169⟩,⟨Z2144,(R Z5789 u103 103),Z2144,Z2144⟩,⟨(R u60 Z2959 60),(R Z6688 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u14 Z470 14),(R Z4338 u103 103),(R Z7841 u64 64),(R u14 Z470 14)⟩,⟨(R Z1434 u27 27),(R (R Z5247 u27 27) u91 91),(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨Z2283,Z6092,Z2283,Z2283⟩,⟨Z3323,(R (R Z6902 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4572,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5406,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,(R Z7108 u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3847,(R (R Z7450 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z1017,(R Z4850 u72 72),Z1017,Z1017⟩,⟨(R u109 Z1906 109),Z5602,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2760 u56 56),(R Z6532 u64 64),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z270,Z4083,(R Z7633 u88 88),Z270⟩,⟨Z1209,Z5006,Z1209,Z1209⟩,⟨Z2177,(R (R Z5972 u16 16) u80 80),Z2177,Z2177⟩,⟨Z2999,(R (R Z6749 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z508 u78 78),Z4404,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1485 93),Z5278,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),Z6136,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,Z6948,Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4687,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5441,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3639,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R (R Z7477 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z4922,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1962 104),(R (R (R Z5664 u27 27) u91 91) u103 103),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z2804 63),(R Z6576 u44 44),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z321,Z4211,(R Z7696 u64 64),Z321⟩,⟨Z1323,Z5199,Z1323,Z1323⟩,⟨Z2207,Z6010,Z2207,Z2207⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6795,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z556,(R (R Z4471 u27 27) u91 91),Z556,Z556⟩,⟨(R u29 Z1501 29),Z5325,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2381 u78 78),Z6192,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3456,Z6990,Z3456,Z3456⟩⟩,⟨⟨Z922,(R Z4773 u72 72),Z922,Z922⟩,⟨Z1761,(R Z5473 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2558 113),Z6382,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3680,(R (R (R Z7300 u16 16) u44 44) u80 80),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R (R (R Z7416 u16 16) u44 44) u80 80),(R u65 Z24 65)⟩,⟨Z972,(R Z4803 u72 72),Z972,Z972⟩,⟨Z1834,(R (R Z5526 u27 27) u91 91),Z1834,Z1834⟩,⟨(R u113 Z2615 113),(R Z6448 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z167,(R Z4006 u72 72),(R (R Z7511 u64 64) u88 88),Z167⟩,⟨(R Z1143 u88 88),(R (R Z4954 u27 27) u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5723,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u49 Z2901 49),Z6654,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4313,(R (R Z7781 u44 44) u64 64),(R u1 Z414 1)⟩,⟨Z1359,(R Z5227 u103 103),Z1359,Z1359⟩,⟨Z2237,Z6064,Z2237,Z2237⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6867 u44 44),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z605,(R Z4523 u103 103),Z605,Z605⟩,⟨(R u29 Z1567 29),(R (R Z5358 u27 27) u91 91),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u104 Z2466 104),Z6256,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3527,(R (R (R Z7075 u16 16) u44 44) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3800,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u1 Z41 1)⟩,⟨Z998,(R (R Z4830 u72 72) u103 103),Z998,Z998⟩,⟨Z1858,Z5575,Z1858,Z1858⟩,⟨(R u113 Z2726 113),(R Z6488 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4042 u72 72),(R (R Z7577 u64 64) u88 88),(R u65 Z227 65)⟩,⟨Z1194,Z4985,Z1194,Z1194⟩,⟨(R (R Z2157 u44 44) u46 46),Z5805,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2978,Z6704,Z2978,Z2978⟩⟩,⟨⟨(R u14 Z477 14),Z4350,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1456,(R (R Z5253 u27 27) u91 91),Z1456,Z1456⟩,⟨(R Z2292 u124 124),Z6102,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3337,(R (R Z6932 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4595,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5420,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2511 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3595,(R Z7113 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R (R Z7455 u16 16) u80 80),Z88⟩,⟨Z1024,(R Z4857 u72 72),Z1024,Z1024⟩,⟨Z1930,(R Z5626 u103 103),Z1930,Z1930⟩,⟨Z2770,(R Z6544 u44 44),Z2770,Z2770⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4088,(R Z7640 u88 88),(R (R Z295 u72 72) u78 78)⟩,⟨Z1218,Z5023,Z1218,Z1218⟩,⟨Z2182,Z5980,Z2182,Z2182⟩,⟨(R u60 Z3007 60),(R (R Z6764 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z512,(R (R Z4424 u27 27) u91 91),Z512,Z512⟩,⟨(R u93 Z1489 93),(R Z5287 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),Z6150,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3399,Z6956,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4737 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,(R (R Z5447 u27 27) u91 91),Z1723,Z1723⟩,⟨(R u49 Z2529 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3649,(R (R (R Z7195 u16 16) u44 44) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3938,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z126 65)⟩,⟨(R u93 Z1077 93),(R Z4929 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1968,(R (R (R Z5672 u27 27) u91 91) u103 103),Z1968,Z1968⟩,⟨(R u120 Z2817 120),Z6584,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4231,(R Z7722 u64 64),(R Z347 u72 72)⟩,⟨Z1335,Z5203,Z1335,Z1335⟩,⟨(R Z2214 u44 44),Z6024,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6815,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z562 u91 91),(R (R (R Z4481 u27 27) u91 91) u103 103),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1505 29),Z5330,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6200,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3464,(R Z7002 u44 44),Z3464,Z3464⟩⟩,⟨⟨Z926,(R Z4777 u72 72),Z926,Z926⟩,⟨Z1770,(R Z5481 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2577 49),(R Z6404 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3697,(R Z7313 u44 44),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3763,(R (R Z7420 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z985,(R Z4811 u72 72),Z985,Z985⟩,⟨Z1846,(R Z5534 u103 103),Z1846,Z1846⟩,⟨Z2628,(R Z6456 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z183,(R Z4012 u72 72),(R Z7524 u44 44),Z183⟩,⟨(R Z1147 u88 88),Z4960,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2107,(R Z5730 u103 103),Z2107,Z2107⟩,⟨(R u113 Z2928 113),Z6662,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4318,(R Z7820 u44 44),(R u65 Z434 65)⟩,⟨(R u60 Z1426 60),Z5236,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2241,(R Z6076 u44 44),Z2241,Z2241⟩,⟨Z3306,(R Z6883 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R Z612 u80 80),Z4545,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1582 93),Z5368,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u104 Z2478 104),Z6270,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3540,(R (R Z7079 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3816,(R (R Z7438 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z1002,(R (R (R Z4839 u27 27) u72 72) u91 91),Z1002,Z1002⟩,⟨(R u104 Z1862 104),(R (R Z5589 u27 27) u91 91),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2743,Z6500,Z2743,Z2743⟩⟩,⟨⟨Z247,Z4062,(R Z7598 u44 44),Z247⟩,⟨(R Z1198 u88 88),(R (R (R Z4994 u27 27) u91 91) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2165,Z5855,Z2165,Z2165⟩,⟨Z2990,(R (R Z6716 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨Z489,Z4370,Z489,Z489⟩,⟨(R (R Z1463 u91 91) u124 124),Z5261,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2303 45),(R (R Z6112 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3353,(R (R Z6936 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z767,Z4602,Z767,Z767⟩,⟨(R (R Z1657 u80 80) u88 88),Z5425,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3617,(R Z7138 u44 44),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u1 Z92 1)⟩,⟨Z1031,(R Z4866 u72 72),Z1031,Z1031⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5653 u27 27) u91 91),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u120 Z2775 120),Z6552,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4114,(R (R Z7668 u44 44) u88 88),(R (R Z299 u72 72) u78 78)⟩,⟨(R Z1278 u27 27),Z5042,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2186,Z5990,Z2186,Z2186⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z6782 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z521,Z4432,Z521,Z521⟩,⟨(R u93 Z1493 93),Z5301,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6170,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,Z6966,Z3427,Z3427⟩⟩,⟨⟨Z894,(R Z4742 u72 72),Z894,Z894⟩,⟨Z1735,Z5455,Z1735,Z1735⟩,⟨(R u113 Z2550 113),(R Z6354 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3661,(R (R Z7200 u16 16) u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3982 u72 72),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z130 65)⟩,⟨Z1095,Z4935,Z1095,Z1095⟩,⟨Z1990,(R (R Z5678 u27 27) u91 91),Z1990,Z1990⟩,⟨(R u120 Z2868 120),Z6592,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4262,(R Z7740 u64 64),(R (R Z351 u72 72) u103 103)⟩,⟨Z1344,(R (R Z5210 u27 27) u91 91),Z1344,Z1344⟩,⟨Z2220,Z6036,Z2220,Z2220⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R Z6823 u88 88),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z568,(R (R Z4488 u27 27) u91 91),Z568,Z568⟩,⟨(R u29 Z1509 29),Z5335,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6216,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3489,(R Z7018 u44 44),Z3489,Z3489⟩⟩,⟨⟨Z932,(R Z4786 u72 72),Z932,Z932⟩,⟨Z1789,Z5489,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6414,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3708,(R Z7380 u44 44),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R (R Z7405 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R Z957 u27 27),(R (R Z4791 u72 72) u103 103),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R Z1814 u103 103),Z5512,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2602 113),Z6428,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z160,(R Z3994 u72 72),Z7497,Z160⟩,⟨Z1111,(R Z4944 u103 103),Z1111,Z1111⟩,⟨(R Z1998 u40 40),(R (R Z5691 u27 27) u91 91),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u120 Z2877 120),(R Z6632 u44 44),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z365,Z4278,(R Z7752 u44 44),Z365⟩,⟨Z1349,Z5216,Z1349,Z1349⟩,⟨Z2225,Z6048,Z2225,Z2225⟩,⟨Z3205,Z6837,Z3205,Z3205⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4505 u27 27) u91 91),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1531 93),Z5347,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2421 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3498,(R Z7052 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3771,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z34 65)⟩,⟨Z991,(R Z4817 u72 72),Z991,Z991⟩,⟨(R u104 Z1851 104),Z5553,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2673 120),(R Z6470 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z191,(R (R Z4020 u72 72) u103 103),(R (R Z7551 u44 44) u64 64),Z191⟩,⟨Z1155,(R Z4971 u103 103),Z1155,Z1155⟩,⟨(R u109 Z2122 109),Z5741,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2947 60),Z6674,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z459,Z4332,(R Z7830 u44 44),Z459⟩,⟨(R u60 Z1431 60),Z5241,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2277,Z6086,Z2277,Z2277⟩,⟨Z3319,(R Z6894 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4563,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1628 u64 64),(R Z5391 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2498 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3551,(R Z7100 u44 44),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R (R Z7444 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1007,(R (R (R Z4844 u27 27) u72 72) u91 91),Z1007,Z1007⟩,⟨(R u45 Z1873 45),(R (R Z5596 u27 27) u91 91),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2756 u56 56),Z6520,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u14 Z262 14),(R (R Z4074 u27 27) u91 91),(R (R Z7617 u44 44) u64 64),(R u14 Z262 14)⟩,⟨Z1204,Z5003,Z1204,Z1204⟩,⟨Z2174,Z5962,Z2174,Z2174⟩,⟨(R Z2995 u124 124),(R Z6736 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z505,Z4386,Z505,Z505⟩,⟨(R u29 Z1474 29),Z5270,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2315 109),Z6130,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3375,(R (R Z6943 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R Z774 u80 80),Z4656,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5434,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R (R Z6330 u16 16) u80 80),Z2522,Z2522⟩,⟨Z3633,(R Z7171 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u1 Z103 1)⟩,⟨(R Z1040 u88 88),(R (R Z4876 u72 72) u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1954 104),(R (R Z5658 u27 27) u91 91),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2787,(R Z6566 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z315,Z4202,(R (R Z7684 u64 64) u88 88),Z315⟩,⟨Z1310,(R (R Z5196 u27 27) u91 91),Z1310,Z1310⟩,⟨Z2204,(R Z6004 u44 44),Z2204,Z2204⟩,⟨(R u60 Z3056 60),(R (R Z6790 u16 16) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z545,Z4452,Z545,Z545⟩,⟨(R u93 Z1498 93),(R Z5319 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z6184,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3452,(R Z6979 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z908,(R Z4770 u72 72),Z908,Z908⟩,⟨Z1756,Z5462,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6368,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3675,(R Z7291 u64 64),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3741,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R Z962 u27 27),(R Z4800 u72 72),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1821,(R (R Z5523 u27 27) u91 91),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6436,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z164,(R (R (R Z4001 u27 27) u72 72) u91 91),(R (R Z7505 u44 44) u88 88),Z164⟩,⟨Z1127,Z4950,Z1127,Z1127⟩,⟨(R Z2002 u40 40),(R Z5717 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6644 u44 44),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4293,(R Z7777 u44 44),(R (R Z378 u16 16) u40 40)⟩,⟨Z1356,(R (R Z5223 u27 27) u91 91),Z1356,Z1356⟩,⟨Z2232,Z6058,Z2232,Z2232⟩,⟨Z3209,(R Z6849 u44 44),Z3209,Z3209⟩⟩,⟨⟨Z599,Z4518,Z599,Z599⟩,⟨(R u29 Z1555 29),(R (R (R Z5355 u27 27) u91 91) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z6248 u88 88),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3505,(R (R Z7071 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u1 Z38 1)⟩,⟨Z995,(R Z4827 u72 72),Z995,Z995⟩,⟨(R u104 Z1855 104),(R Z5564 u103 103),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2708 113),(R Z6478 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4027 u72 72),(R (R Z7571 u44 44) u88 88),(R u1 Z201 1)⟩,⟨Z1172,(R (R Z4979 u27 27) u91 91),Z1172,Z1172⟩,⟨Z2145,(R Z5794 u103 103),Z2145,Z2145⟩,⟨(R u60 Z2962 60),Z6692,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u14 Z471 14),(R Z4340 u103 103),(R Z7842 u64 64),(R u14 Z471 14)⟩,⟨Z1450,(R (R Z5248 u27 27) u91 91),Z1450,Z1450⟩,⟨Z2286,Z6094,Z2286,Z2286⟩,⟨Z3328,Z6903,Z3328,Z3328⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4583,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5410,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3585,(R Z7109 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R (R Z7451 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z1018,(R (R Z4851 u72 72) u103 103),Z1018,Z1018⟩,⟨(R u109 Z1917 109),Z5606,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2762 120),Z6534,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z283,Z4084,(R (R Z7636 u44 44) u88 88),Z283⟩,⟨Z1212,Z5007,Z1212,Z1212⟩,⟨Z2178,Z5974,Z2178,Z2178⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6750,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z509,Z4414,Z509,Z509⟩,⟨(R u93 Z1486 93),Z5283,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),(R Z6142 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3392,Z6949,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4702,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5443 u27 27) u91 91),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3642,(R (R Z7191 u16 16) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z1065,Z4923,Z1065,Z1065⟩,⟨(R u104 Z1963 104),(R (R Z5666 u27 27) u91 91),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2805 63),Z6578,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z323,Z4216,(R Z7704 u64 64),Z323⟩,⟨Z1327,(R Z5200 u103 103),Z1327,Z1327⟩,⟨Z2209,Z6012,Z2209,Z2209⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6803,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4472 u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1502 29),Z5327,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z6194,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3458,(R Z6994 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z923,(R Z4774 u72 72),Z923,Z923⟩,⟨Z1762,Z5474,Z1762,Z1762⟩,⟨Z2574,Z6384,Z2574,Z2574⟩,⟨Z3682,(R (R Z7301 u16 16) u80 80),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R (R Z7417 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z981,(R Z4804 u72 72),Z981,Z981⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5527 u27 27) u91 91),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2616 113),(R Z6450 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z175,(R Z4007 u72 72),Z7516,Z175⟩,⟨(R Z1144 u88 88),Z4955,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),(R Z5725 u103 103),(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨(R u49 Z2907 49),Z6656,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4314,(R Z7786 u64 64),(R u1 Z415 1)⟩,⟨Z1413,Z5229,Z1413,Z1413⟩,⟨Z2238,Z6066,Z2238,Z2238⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z6868 u44 44) u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z606,Z4526,Z606,Z606⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5361 u27 27) u91 91),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u104 Z2469 104),Z6258,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3531,(R (R Z7076 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3810,(R (R Z7434 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z999,(R Z4831 u72 72),Z999,Z999⟩,⟨Z1859,Z5579,Z1859,Z1859⟩,⟨Z2731,(R (R Z6492 u64 64) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),(R Z4043 u72 72),(R Z7581 u44 44),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R (R Z4991 u27 27) u91 91),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5823 u103 103),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2979,(R Z6708 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z478 14),Z4362,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1460 u91 91),(R (R Z5256 u27 27) u91 91),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R Z2293 u124 124),Z6106,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3339,(R (R Z6933 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z724,Z4596,Z724,Z724⟩,⟨(R Z1654 u88 88),Z5422,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2512 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3613,(R (R Z7117 u64 64) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R (R Z7458 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z1025,(R Z4859 u72 72),Z1025,Z1025⟩,⟨Z1931,Z5636,Z1931,Z1931⟩,⟨(R u120 Z2771 120),Z6546,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4094,(R (R Z7645 u44 44) u88 88),(R Z296 u72 72)⟩,⟨(R Z1223 u56 56),Z5024,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2183,(R Z5982 u88 88),Z2183,Z2183⟩,⟨(R u63 Z3011 63),(R (R Z6779 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z513,Z4425,Z513,Z513⟩,⟨(R u93 Z1490 93),(R Z5290 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2323 109),Z6154,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3413,(R Z6958 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4738 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1725,(R (R Z5448 u27 27) u91 91),Z1725,Z1725⟩,⟨(R u49 Z2530 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3651,(R (R Z7196 u16 16) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3973 u72 72),(R (R Z7484 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u93 Z1082 93),Z4930,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,(R (R Z5673 u27 27) u91 91),Z1969,Z1969⟩,⟨(R u120 Z2820 120),Z6586,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4232,(R Z7731 u64 64),(R (R Z348 u72 72) u103 103)⟩,⟨Z1336,Z5206,Z1336,Z1336⟩,⟨Z2217,(R Z6028 u64 64),Z2217,Z2217⟩,⟨Z3158,(R Z6817 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R Z563 u91 91),(R (R (R Z4482 u27 27) u91 91) u103 103),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5331,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2393 45),(R Z6208 u44 44),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3465,(R Z7008 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z927,(R Z4782 u72 72),Z927,Z927⟩,⟨Z1772,(R Z5482 u103 103),Z1772,Z1772⟩,⟨(R u49 Z2578 49),Z6408,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3703,(R Z7325 u44 44),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R (R Z7421 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z986 u91 91),(R Z4813 u72 72),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1847,Z5535,Z1847,Z1847⟩,⟨(R u60 Z2648 60),(R Z6458 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z187,(R Z4015 u72 72),(R Z7532 u44 44),Z187⟩,⟨Z1148,Z4961,Z1148,Z1148⟩,⟨(R u109 Z2110 109),Z5732,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),Z6664,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4319,(R Z7821 u44 44),(R u65 Z440 65)⟩,⟨Z1427,Z5237,Z1427,Z1427⟩,⟨Z2269,Z6078,Z2269,Z2269⟩,⟨(R u120 Z3310 120),(R (R Z6886 u16 16) u80 80),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R Z613 u80 80),Z4546,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1593 93),(R Z5374 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2484 u80 80),Z6272,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3543,(R (R Z7080 u16 16) u80 80),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,(R (R Z7439 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1003,(R (R (R Z4840 u27 27) u72 72) u91 91),Z1003,Z1003⟩,⟨(R u104 Z1863 104),(R (R (R Z5590 u27 27) u91 91) u103 103),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2751,(R Z6508 u44 44),Z2751,Z2751⟩⟩,⟨⟨(R u14 Z249 14),Z4065,(R Z7612 u44 44),(R u14 Z249 14)⟩,⟨(R Z1199 u88 88),(R (R Z4995 u27 27) u91 91),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2166,Z5954,Z2166,Z2166⟩,⟨Z2991,(R Z6724 u44 44),Z2991,Z2991⟩⟩,⟨⟨Z495,(R (R Z4374 u27 27) u91 91),Z495,Z495⟩,⟨(R (R Z1464 u91 91) u124 124),Z5262,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2306 45),Z6114,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3357,(R (R Z6937 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z768,Z4604,Z768,Z768⟩,⟨(R (R Z1658 u80 80) u88 88),Z5426,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3618,(R Z7152 u44 44),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u1 Z99 1)⟩,⟨Z1035,(R (R Z4868 u72 72) u103 103),Z1035,Z1035⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z5654 u27 27) u91 91),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u120 Z2776 120),Z6554,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z300,Z4115,(R (R Z7669 u44 44) u88 88),Z300⟩,⟨(R u93 Z1286 93),Z5045,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,Z5992,Z2187,Z2187⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R Z6783 u16 16) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z525,Z4434,Z525,Z525⟩,⟨(R u93 Z1494 93),Z5313,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2328 109),Z6172,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3433,(R Z6970 u64 64),Z3433,Z3433⟩⟩,⟨⟨Z904,(R (R Z4743 u72 72) u103 103),Z904,Z904⟩,⟨Z1736,(R Z5456 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2551 113),(R Z6356 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3665,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R Z3986 u72 72),(R (R (R Z7488 u16 16) u64 64) u80 80),Z141⟩,⟨Z1098,Z4939,Z1098,Z1098⟩,⟨Z1993,(R (R (R Z5681 u27 27) u91 91) u103 103),Z1993,Z1993⟩,⟨(R u120 (R u104 Z2869 104) 120),Z6594,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4265 u27 27) u91 91),(R Z7748 u44 44),(R Z352 u103 103)⟩,⟨Z1345,Z5211,Z1345,Z1345⟩,⟨Z2221,Z6038,Z2221,Z2221⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z6826 u88 88),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4490 u27 27) u91 91),Z573,Z573⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5338,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2397 45),Z6220,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3491,(R (R Z7021 u44 44) u64 64),Z3491,Z3491⟩⟩,⟨⟨Z933,(R (R (R Z4787 u27 27) u72 72) u91 91),Z933,Z933⟩,⟨Z1800,Z5494,Z1800,Z1800⟩,⟨(R u49 Z2588 49),Z6416,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3710,(R (R Z7398 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R (R Z7406 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z958 u27 27),(R Z4794 u72 72),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1815,Z5515,Z1815,Z1815⟩,⟨(R u113 Z2603 113),Z6430,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z161,(R Z3996 u72 72),Z7498,Z161⟩,⟨Z1114,Z4945,Z1114,Z1114⟩,⟨(R Z1999 u40 40),(R (R Z5693 u27 27) u91 91),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z6636 u44 44),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4280,(R (R Z7753 u44 44) u64 64),(R Z374 u16 16)⟩,⟨Z1353,Z5217,Z1353,Z1353⟩,⟨Z2229,Z6050,Z2229,Z2229⟩,⟨Z3206,(R Z6838 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4506 u27 27) u91 91),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1533 93),Z5350,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2435,(R (R Z6236 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3500,(R (R Z7068 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3773,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z35⟩,⟨Z992,(R Z4821 u72 72),Z992,Z992⟩,⟨Z1852,Z5557,Z1852,Z1852⟩,⟨(R Z2678 u124 124),(R Z6472 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4022 u72 72),(R Z7556 u64 64),(R Z192 u72 72)⟩,⟨Z1158,Z4973,Z1158,Z1158⟩,⟨Z2133,Z5745,Z2133,Z2133⟩,⟨(R u60 Z2957 60),Z6676,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u14 Z460 14),Z4334,(R (R Z7831 u44 44) u64 64),(R u14 Z460 14)⟩,⟨(R u60 Z1432 60),Z5242,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2279,Z6088,Z2279,Z2279⟩,⟨Z3320,Z6896,Z3320,Z3320⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4564,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5392 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R (R Z6296 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3555,Z7101,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,(R (R (R Z7446 u16 16) u44 44) u80 80),(R u65 Z67 65)⟩,⟨Z1008,(R (R (R Z4847 u27 27) u72 72) u91 91),Z1008,Z1008⟩,⟨Z1894,(R Z5600 u103 103),Z1894,Z1894⟩,⟨(R Z2757 u56 56),Z6524,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z263,Z4079,(R Z7622 u64 64),Z263⟩,⟨Z1206,(R Z5004 u103 103),Z1206,Z1206⟩,⟨Z2175,Z5964,Z2175,Z2175⟩,⟨(R Z2996 u124 124),(R Z6741 u44 44),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z506 u78 78),Z4388,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5275,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u109 Z2316 109),Z6132,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3382,(R (R Z6944 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z776,Z4666,Z776,Z776⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z6332 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3635,(R (R Z7173 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R (R Z7474 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z1041 u88 88),(R (R Z4881 u72 72) u103 103),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1957,(R (R Z5661 u27 27) u91 91),Z1957,Z1957⟩,⟨(R u63 Z2801 63),(R Z6568 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z318,(R (R Z4206 u27 27) u91 91),(R (R Z7686 u64 64) u88 88),Z318⟩,⟨Z1321,Z5197,Z1321,Z1321⟩,⟨Z2205,Z6006,Z2205,Z2205⟩,⟨(R u60 Z3061 60),(R (R Z6791 u16 16) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z547,Z4462,Z547,Z547⟩,⟨(R u93 Z1499 93),Z5321,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),(R Z6186 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3454,(R (R Z6981 u64 64) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z920,(R Z4771 u72 72),Z920,Z920⟩,⟨Z1759,Z5464,Z1759,Z1759⟩,⟨(R u113 Z2556 113),(R Z6376 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3677,(R (R Z7296 u16 16) u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z22 65)⟩,⟨Z968,(R (R (R Z4801 u27 27) u72 72) u91 91),Z968,Z968⟩,⟨Z1822,(R (R (R Z5524 u27 27) u91 91) u103 103),Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6440,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z165,(R (R (R Z4003 u27 27) u72 72) u91 91),(R Z7506 u88 88),Z165⟩,⟨Z1140,Z4952,Z1140,Z1140⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5718,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z2893,(R Z6648 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4294,(R Z7779 u44 44),(R (R Z379 u16 16) u40 40)⟩,⟨Z1357,Z5224,Z1357,Z1357⟩,⟨Z2235,Z6060,Z2235,Z2235⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6855 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z600,Z4519,Z600,Z600⟩,⟨(R u29 Z1556 29),(R (R Z5356 u27 27) u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),Z6252,(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩,⟨Z3506,(R (R Z7072 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3795,(R (R (R Z7431 u16 16) u80 80) u88 88),(R u1 Z39 1)⟩,⟨Z996,(R Z4828 u72 72),Z996,Z996⟩,⟨(R u104 Z1856 104),Z5567,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2713 113),(R Z6480 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4028 u72 72),(R Z7572 u88 88),(R u65 Z221 65)⟩,⟨Z1192,Z4980,Z1192,Z1192⟩,⟨Z2146,Z5797,Z2146,Z2146⟩,⟨Z2965,Z6696,Z2965,Z2965⟩⟩,⟨⟨(R u14 Z472 14),Z4342,(R Z7852 u64 64),(R u14 Z472 14)⟩,⟨Z1451,(R (R (R Z5250 u27 27) u91 91) u103 103),Z1451,Z1451⟩,⟨(R Z2289 u124 124),(R Z6098 u64 64),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3333,(R Z6905 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4584,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨Z1639,Z5418,Z1639,Z1639⟩,⟨(R u113 Z2509 113),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R (R Z7111 u44 44) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z1019,(R Z4852 u72 72),Z1019,Z1019⟩,⟨(R Z1920 u103 103),Z5618,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2764 120),Z6536,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z292,Z4086,(R Z7637 u88 88),Z292⟩,⟨Z1213,Z5010,Z1213,Z1213⟩,⟨Z2179,Z5976,Z2179,Z2179⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6751,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z510 u78 78),Z4416,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1487 93),(R Z5285 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),Z6146,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3393,(R Z6952 u44 44),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4734 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5444 u27 27) u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3644,(R (R Z7192 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R (R Z7480 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),(R (R Z4925 u27 27) u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1965 104),(R (R Z5667 u27 27) u91 91),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u63 Z2807 63),Z6580,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z340,(R Z4224 u103 103),(R Z7712 u44 44),Z340⟩,⟨Z1330,Z5201,Z1330,Z1330⟩,⟨(R Z2210 u44 44),Z6016,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6805 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z560,(R (R Z4476 u27 27) u91 91),Z560,Z560⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5328 u27 27) u91 91),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2384 45),Z6196,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3460,Z6996,Z3460,Z3460⟩⟩,⟨⟨Z924,(R Z4775 u72 72),Z924,Z924⟩,⟨Z1763,Z5475,Z1763,Z1763⟩,⟨Z2575,Z6386,Z2575,Z2575⟩,⟨Z3684,(R (R Z7305 u16 16) u80 80),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R (R Z7418 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z983 u91 91),(R (R Z4805 u72 72) u103 103),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5530 u27 27) u91 91),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2617 113),(R Z6452 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z176,(R Z4008 u72 72),Z7517,Z176⟩,⟨(R Z1145 u88 88),Z4957,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5726 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6658,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4315,(R Z7818 u44 44),(R u1 Z420 1)⟩,⟨Z1424,Z5230,Z1424,Z1424⟩,⟨Z2239,Z6068,Z2239,Z2239⟩,⟨(R u120 Z3304 120),(R Z6873 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z607,Z4529,Z607,Z607⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5365 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u104 Z2472 104),Z6260,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3533,(R (R Z7077 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R (R Z7435 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1000,(R Z4836 u72 72),Z1000,Z1000⟩,⟨Z1860,(R (R Z5587 u27 27) u91 91),Z1860,Z1860⟩,⟨Z2734,Z6494,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),(R Z4044 u72 72),Z7582,(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R (R Z4992 u27 27) u91 91),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5826 u103 103),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2982,(R Z6712 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z483,Z4364,Z483,Z483⟩,⟨(R (R Z1461 u91 91) u124 124),Z5259,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R Z2294 u124 124),Z6108,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3351,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4599,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1655 u80 80),(R Z5423 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2513 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3614,(R Z7121 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R (R Z7459 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z1029,(R (R Z4860 u72 72) u103 103),Z1029,Z1029⟩,⟨Z1934,Z5638,Z1934,Z1934⟩,⟨(R u120 Z2773 120),Z6548,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4095,(R (R Z7653 u44 44) u88 88),(R (R Z297 u72 72) u78 78)⟩,⟨(R Z1224 u56 56),(R Z5030 u103 103),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2184,(R Z5984 u88 88),Z2184,Z2184⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6780 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z517,Z4426,Z517,Z517⟩,⟨(R u93 Z1491 93),Z5296,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6156,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,Z6962,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4739 u27 27) u72 72) u91 91),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,(R (R Z5449 u27 27) u91 91),Z1733,Z1733⟩,⟨(R u49 Z2531 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3653,(R (R Z7197 u16 16) u80 80),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3975 u72 72),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z128 65)⟩,⟨(R u93 Z1083 93),Z4931,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,(R (R Z5674 u27 27) u91 91),Z1975,Z1975⟩,⟨(R (R Z2839 u103 103) u127 127),Z6588,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4254,(R Z7732 u64 64),(R (R Z349 u72 72) u103 103)⟩,⟨Z1342,Z5208,Z1342,Z1342⟩,⟨Z2218,Z6030,Z2218,Z2218⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z6818 u88 88),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z565,(R (R (R Z4484 u27 27) u91 91) u103 103),Z565,Z565⟩,⟨(R u29 Z1507 29),(R Z5332 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6210,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3467,(R Z7016 u44 44),Z3467,Z3467⟩⟩,⟨⟨Z930,(R Z4784 u72 72),Z930,Z930⟩,⟨Z1783,(R Z5483 u103 103),Z1783,Z1783⟩,⟨(R u49 Z2579 49),Z6410,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3704,(R (R Z7336 u44 44) u88 88),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z30 65)⟩,⟨(R Z988 u91 91),(R (R (R Z4814 u27 27) u72 72) u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1848,Z5536,Z1848,Z1848⟩,⟨(R Z2651 u56 56),(R Z6460 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z188 u72 72),(R Z4016 u72 72),(R Z7546 u44 44),(R Z188 u72 72)⟩,⟨Z1149,Z4966,Z1149,Z1149⟩,⟨(R u109 Z2115 109),Z5733,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),Z6666,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4322 u27 27) u91 91),(R (R Z7822 u44 44) u64 64),(R u65 Z441 65)⟩,⟨(R u60 Z1428 60),Z5238,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2270,Z6080,Z2270,Z2270⟩,⟨(R (R Z3313 u124 124) u127 127),Z6887,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z614 u80 80),Z4555,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5375,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2490 49),Z6276,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3545,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,(R (R Z7440 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z1004,(R (R (R (R Z4841 u27 27) u72 72) u91 91) u103 103),Z1004,Z1004⟩,⟨Z1864,(R (R Z5591 u27 27) u91 91),Z1864,Z1864⟩,⟨Z2752,Z6510,Z2752,Z2752⟩⟩,⟨⟨(R u14 Z255 14),Z4070,(R Z7613 u44 44),(R u14 Z255 14)⟩,⟨Z1200,(R (R Z4996 u27 27) u91 91),Z1200,Z1200⟩,⟨Z2170,Z5956,Z2170,Z2170⟩,⟨Z2992,(R Z6730 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z499,Z4378,Z499,Z499⟩,⟨(R Z1465 u124 124),Z5263,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z6118,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3359,(R (R (R Z6939 u16 16) u44 44) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z771 u80 80),(R Z4627 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1659,Z5429,Z1659,Z1659⟩,⟨(R u113 Z2518 113),(R (R (R Z6324 u16 16) u44 44) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,(R Z7153 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3877,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u1 Z100 1)⟩,⟨(R Z1036 u88 88),(R Z4869 u72 72),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R (R Z5655 u27 27) u91 91) u103 103),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2778,Z6556,Z2778,Z2778⟩⟩,⟨⟨Z308,Z4116,(R (R Z7671 u44 44) u88 88),Z308⟩,⟨(R u93 Z1287 93),Z5193,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2188,Z5994,Z2188,Z2188⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z6784 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z533 u27 27),Z4436,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1495 93),(R (R Z5315 u27 27) u91 91),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,(R Z6971 u88 88),Z3434,Z3434⟩⟩,⟨⟨Z905,(R Z4744 u72 72),Z905,Z905⟩,⟨Z1737,Z5457,Z1737,Z1737⟩,⟨(R u113 Z2552 113),Z6362,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3671,(R Z7227 u88 88),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z149,(R Z3990 u72 72),(R Z7489 u88 88),Z149⟩,⟨Z1105,(R (R Z4940 u27 27) u91 91),Z1105,Z1105⟩,⟨Z1994,(R (R (R Z5682 u27 27) u91 91) u103 103),Z1994,Z1994⟩,⟨(R u120 Z2871 120),Z6596,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z354,(R (R Z4266 u27 27) u91 91),(R Z7749 u44 44),Z354⟩,⟨Z1346,Z5213,Z1346,Z1346⟩,⟨Z2222,(R (R Z6042 u16 16) u80 80),Z2222,Z2222⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z6828 u64 64) u88 88),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨Z579,(R (R Z4492 u27 27) u91 91),Z579,Z579⟩,⟨(R u93 Z1527 93),Z5341,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6224,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3493,(R Z7026 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z934,(R Z4788 u72 72),Z934,Z934⟩,⟨Z1811,Z5497,Z1811,Z1811⟩,⟨(R u49 Z2589 49),(R Z6422 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3712,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31639 ok31639)
