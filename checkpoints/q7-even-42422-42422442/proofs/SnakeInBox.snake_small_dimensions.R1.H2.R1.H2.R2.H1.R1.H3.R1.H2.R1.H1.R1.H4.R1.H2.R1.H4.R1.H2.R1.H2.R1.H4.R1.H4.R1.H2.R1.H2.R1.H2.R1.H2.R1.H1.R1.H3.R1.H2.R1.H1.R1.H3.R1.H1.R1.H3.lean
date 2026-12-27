import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s24376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864770297587531792) (lf 57349) (lf 57349)) (node (lf 3825524745) (lf 900825490670485556) (lf 3825524745) (lf 3825524745)) (node (lf 1663115) (lf 6789077433839769534472) (lf 1663115) (lf 1663115)) (node (lf 958521) (lf 17180524592) (lf 958521) (lf 958521))) (node (node (lf 110510650499205) (lf 819738698689249304) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189365777) (lf 1144019866925105216) (lf 26941189365777) (lf 26941189365777)) (node (lf 135804250415303) (lf 76971183046668) (lf 135804250415303) (lf 135804250415303)) (lf 3457327)) (node (node (lf 79724190736521) (lf 1080987066072563736) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655861) (lf 698136016963354636) (lf 3825655861) (lf 3825655861)) (node (lf 8523620447) (lf 747678907372978196) (lf 8523620447) (lf 8523620447)) (lf 3449251)) (node (node (lf 101715094446217) (lf 1008918473160097820) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523341871) (lf 1098969578946330662) (lf 8523341871) (lf 8523341871)) (node (lf 130307497500845) (lf 90165322580004) (lf 130307497500845) (lf 130307497500845)) (lf 810742501865848876))) (node (node (node (lf 7158066364012550996100) (lf 774698309066784784) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 1080981570393391156) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 7305658325498614562824) (lf 130305886822541) (lf 130305886822541)) (node (lf 115457101795695841518534718) (lf 1098979471933440056) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 42333143965709) (lf 1080958478769815576) (lf 42333143965709) (lf 42333143965709)) (node (lf 29140480991253) (lf 139651399532668) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288983) (lf 1098955282677628940) (lf 6510288983) (lf 6510288983)) (lf 3473723)) (node (node (lf 46732801187861) (lf 1144008871808172060) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703129) (lf 1130493675953225742) (lf 106115288703129) (lf 106115288703129)) (node (lf 141302345474265) (lf 1153029266679037972) (lf 141302345474265) (lf 141302345474265)) (lf 3506559)) (node (node (lf 237593) (lf 16107143196) (lf 237593) (lf 237593)) (node (lf 1153027620231151800) (lf 138005084799024) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140203773452463) (lf 9002893903664964468772) (lf 140203773452463) (lf 140203773452463)) (lf 819754099167117364))) (node (node (node (lf 11074117765) (lf 864770298930003984) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 109963377606710) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130856783528078) (lf 9076626821371245559816) (lf 130856783528078) (lf 130856783528078)) (node (lf 141304291655872) (lf 1153056757825585222) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 918828891648401540) (lf 8264961083723387158552) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857885867424759972) (lf 16107143252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 680011) (lf 9002749776382260445198) (lf 680011) (lf 680011)) (lf 3260743)) (node (node (lf 118207768879251) (lf 98961684070428) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564843) (lf 1098963531162615828) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 9076536757075279380502) (lf 1925315) (lf 1925315)) (lf 878307490654584856)) (node (node (lf 6510092305) (lf 918828887621337132) (lf 6510092305) (lf 6510092305)) (node (lf 125907571875973) (lf 1107993270875504708) (lf 125907571875973) (lf 125907571875973)) (node (lf 9224480056519836713138) (lf 828753594659766310) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 107215269298240))) (node (node (node (lf 11208302727) (lf 9371864802941729341456) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060943) (lf 131954818678848) (lf 61026184060943) (lf 61026184060943)) (node (lf 64327403610133) (lf 675616915288408076) (lf 64327403610133) (lf 64327403610133)) (lf 3277079)) (node (node (lf 44531361898509) (lf 1144024266716463128) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107957927) (lf 1130494775062216712) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956932425629850) (lf 6051207677487115059220) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391835)) (node (node (lf 1677910025) (lf 918839882200645660) (lf 1677910025) (lf 1677910025)) (node (lf 8389107765) (lf 972867689868099620) (lf 8389107765) (lf 8389107765)) (node (lf 15503777959) (lf 9002983967960930648086) (lf 15503777959) (lf 15503777959)) (lf 112161125400604)) (node (node (lf 1368103) (lf 9371810776238875213870) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1130537662861443182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140204310421687) (lf 9076861025044543668262) (lf 140204310421687) (lf 140204310421687)) (lf 1144037463741677664)))) (node (node (node (node (lf 1204357) (lf 963849490866077712) (lf 1204357) (lf 1204357)) (node (lf 3288637449) (lf 864790092823658548) (lf 3288637449) (lf 3288637449)) (node (lf 59928551710789) (lf 1153003977105915912) (lf 59928551710789) (lf 59928551710789)) (node (lf 1040507) (lf 1108004263508508720) (lf 1040507) (lf 1040507))) (node (node (lf 7379382255801213173892) (lf 83568521084952) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288702993) (lf 123158724870228) (lf 3288702993) (lf 3288702993)) (node (lf 118211661586583) (lf 140746883989516) (lf 118211661586583) (lf 118211661586583)) (lf 3424565)) (node (node (lf 9731932296) (lf 1144046256949018648) (lf 9731932296) (lf 9731932296)) (node (lf 466999) (lf 1130494775330652172) (lf 466999) (lf 466999)) (node (lf 1040479) (lf 882786895388868628) (lf 1040479) (lf 1040479)) (lf 3375485)) (node (node (lf 828746454143238280) (lf 117653516222492) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114341567) (lf 138001057775664) (lf 17114341567) (lf 17114341567)) (node (lf 1080994218401956012) (lf 140748494602276) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 918828892922937388))) (node (node (node (lf 4630585349) (lf 8264925050528321617936) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 131953475944500) (lf 1417261) (lf 1417261)) (node (lf 1062962225558880396) (lf 1153012773199069192) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141304358887615) (lf 9076861034940148318264) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 81000834017453136398098436) (lf 1080959578281459736) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 93091568025198314593337364) (lf 8265105227498765598796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288921) (lf 9076861010750892507148) (lf 6510288921) (lf 6510288921)) (lf 3408193)) (node (node (lf 810731505810817156) (lf 109962840096796) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105565532881048) (lf 882790748645785614) (lf 105565532881048) (lf 105565532881048)) (node (lf 140752589668568) (lf 140747421122580) (lf 140752589668568) (lf 140752589668568)) (lf 774708755769425936)) (node (node (lf 204817) (lf 8264925065921484406828) (lf 204817) (lf 204817)) (node (lf 140750441906360) (lf 101165472284728) (lf 140750441906360) (lf 140750441906360)) (node (lf 141303419363565) (lf 9076689887159191650340) (lf 141303419363565) (lf 141303419363565)) (lf 1008913530995081268))) (node (node (node (lf 13221798021) (lf 864770301614358544) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 1008906378532257846) (lf 103915460010125) (lf 103915460010125)) (node (lf 184723389906960) (lf 9076861008551869251592) (lf 184723389906960) (lf 184723389906960)) (node (lf 3318163) (lf 140753326932048) (lf 3318163) (lf 3318163))) (node (node (lf 96216999387275) (lf 900825488791437336) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424645268) (lf 1144046261109768278) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810635) (lf 78070694674446) (lf 1810635) (lf 1810635)) (lf 3211601)) (node (node (lf 118209782145171) (lf 98964368424988) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 1107970730551590934) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 8707610882799672016918) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 131954482806808)) (node (node (lf 1400995) (lf 1008900880974118956) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 129752774836304) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852433461) (lf 1107976775717486630) (lf 7852433461) (lf 7852433461)) (lf 1008913531800387648))) (node (node (node (lf 13355835527) (lf 8265105194513416765456) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943849737030778894) (lf 1080976073640476736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726246480931749908) (lf 6125057699778824273932) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3490077)) (node (node (lf 5435957263) (lf 1080976070956122136) (lf 5435957263) (lf 5435957263)) (node (lf 135802102669479) (lf 882790748243132424) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 7969669061156398088212) (lf 8389402717) (lf 8389402717)) (lf 3375457)) (node (node (lf 3825410069) (lf 131954280759324) (lf 3825410069) (lf 3825410069)) (node (lf 12953559221) (lf 91269867372582) (lf 12953559221) (lf 12953559221)) (node (lf 15906726059) (lf 747687701318516772) (lf 15906726059) (lf 15906726059)) (lf 117658683621404)) (node (node (lf 819750800901554310) (lf 131954818531374) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502109321) (lf 630578719991365640) (lf 119310502109321) (lf 119310502109321)) (node (lf 140204310192311) (lf 101160438923312) (lf 140204310192311) (lf 140204310192311)) (lf 7084234350616960499728)))) (node (node (node (node (lf 1204359) (lf 1143993478645252112) (lf 1204359) (lf 1204359)) (node (lf 303113) (lf 131954818580532) (lf 303113) (lf 303113)) (node (lf 44535388872717) (lf 7305649318299359805448) (lf 44535388872717) (lf 44535388872717)) (node (lf 14020088513050675347548) (lf 140753998102576) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 900803498022609028) (lf 83571205439512) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12282405043) (lf 1008923977697722454) (lf 12282405043) (lf 12282405043)) (node (lf 9076798002144061571222) (lf 882782498147827724) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408183)) (node (node (lf 14161191059) (lf 864785690750451740) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 1130511268005314572) (lf 3825639449) (lf 3825639449)) (node (lf 1827031) (lf 1062930883168043028) (lf 1827031) (lf 1827031)) (lf 3473789)) (node (node (lf 972878684850651272) (lf 139646433132572) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1144019871287656622) (lf 138001997414448) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 201219084509290) (lf 7969822192339821985828) (lf 201219084509290) (lf 201219084509290)) (lf 1144008874291871788))) (node (node (node (lf 2483200005) (lf 7896017190651223769104) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 7896071254737473241142) (lf 59926672416805) (lf 59926672416805)) (node (lf 13624729743) (lf 1062924286098276360) (lf 13624729743) (lf 13624729743)) (node (lf 9445881521099197104318) (lf 140750642348100) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 95117487743109) (lf 810731501447970840) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322573477) (lf 9371954907919625748556) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311441666201) (lf 1153003977508569102) (lf 119311441666201) (lf 119311441666201)) (lf 3178821)) (node (node (lf 98966046916740) (lf 1008901980485435420) (lf 98966046916740) (lf 98966046916740)) (node (lf 417835) (lf 698140415546802196) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 1153055654958497812) (lf 1990885) (lf 1990885)) (lf 918841536031588368)) (node (node (lf 794641) (lf 1080962878158569516) (lf 794641) (lf 794641)) (node (lf 1630403) (lf 891820488761327684) (lf 1630403) (lf 1630403)) (node (lf 140753663541484) (lf 1107975676206120996) (lf 140753663541484) (lf 140753663541484)) (lf 864791194952532022))) (node (node (node (lf 4764803079) (lf 963880281084444688) (lf 4764803079) (lf 4764803079)) (node (lf 846771849111306380) (lf 1008906380411404342) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16309215443) (lf 639588116121894924) (lf 16309215443) (lf 16309215443)) (node (lf 3383707) (lf 9076897081329353392216) (lf 3383707) (lf 3383707))) (node (node (lf 11745239183) (lf 1080969473886257176) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508503) (lf 139654083887228) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 8707691943194918322190) (lf 1827019) (lf 1827019)) (lf 3424597)) (node (node (lf 963870386017198226) (lf 918834384642424860) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9224227824150015983770) (lf 90170355744804) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547845) (lf 1107967979624464406) (lf 16443547845) (lf 16443547845)) (lf 95668450738204)) (node (node (lf 10773132750418740527108) (lf 9371954890327439704108) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 179225160597510) (lf 138005219033168) (lf 179225160597510) (lf 179225160597510)) (node (lf 16443654324) (lf 9002839861568947552294) (lf 16443654324) (lf 16443654324)) (lf 1144019869408149568))) (node (node (node (lf 7305658333200028598407) (lf 1080987065535692816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384938639) (lf 105561438453824) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254295) (lf 7969732107153134878732) (lf 65426915254295) (lf 65426915254295)) (lf 3440927)) (node (node (lf 44531361882121) (lf 1008889885857841176) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 85221278613512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241820701) (lf 6125057704176870785044) (lf 6241820701) (lf 6241820701)) (lf 3309933)) (node (node (lf 5973155865) (lf 13422460956) (lf 5973155865) (lf 5973155865)) (node (lf 4362592311) (lf 1130511269750145062) (lf 4362592311) (lf 4362592311)) (node (lf 68726792233005) (lf 747687703466000420) (lf 68726792233005) (lf 68726792233005)) (lf 16107462684)) (node (node (lf 8486322024707295297670) (lf 1080976072432517166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972888033719779464) (lf 6051198663690790535176) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1144050111280234678) (lf 972885277557686320) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 8264825971336519286800)))) (node (node (node (node (lf 1335435) (lf 7527046280379342618640) (lf 1335435) (lf 1335435)) (node (lf 466953) (lf 1008905279020630068) (lf 466953) (lf 466953)) (node (lf 130305886871749) (lf 9076536749378697986056) (lf 130305886871749) (lf 130305886871749)) (node (lf 2089087) (lf 8707755016679445807160) (lf 2089087) (lf 2089087))) (node (node (lf 11476787339) (lf 7527046284777389129752) (lf 11476787339) (lf 11476787339)) (node (lf 16308953267) (lf 123158725099616) (lf 16308953267) (lf 16308953267)) (node (lf 1777753) (lf 1153029266142167052) (lf 1777753) (lf 1777753)) (lf 3522871)) (node (node (lf 1220629) (lf 963864884028997660) (lf 1220629) (lf 1220629)) (node (lf 466969) (lf 1062934733606715404) (lf 466969) (lf 466969)) (node (lf 6510321745) (lf 8707691946493453205524) (lf 6510321745) (lf 6510321745)) (lf 3383707)) (node (node (lf 10478164998020038557708) (lf 1144031961552699420) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11806208975238779568176) (lf 138003205521456) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 17114734831) (lf 1153022670682914852) (lf 17114734831) (lf 17114734831)) (lf 1008913530592428078))) (node (node (node (lf 10000343173) (lf 8264961079325340647440) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307651620) (lf 109963377279030) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845455) (lf 828737103596027912) (lf 16040845455) (lf 16040845455)) (node (lf 141304358772929) (lf 1153055658179723332) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 774698310208405636) (lf 810731504132325400) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702591025317) (lf 131955757334612) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311374549144) (lf 7231862345302922264590) (lf 119311374549144) (lf 119311374549144)) (lf 3342661)) (node (node (lf 5838675991) (lf 819754091852234780) (lf 5838675991) (lf 5838675991)) (node (lf 1548459) (lf 85222083657748) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 7231862349700968775702) (lf 1990887) (lf 1990887)) (lf 774708756306296856)) (node (node (lf 4362313745) (lf 8265006130714777223212) (lf 4362313745) (lf 4362313745)) (node (lf 1459208065340948484) (lf 1062957274601717828) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 16443662547) (lf 1153040262869221412) (lf 16443662547) (lf 16443662547)) (lf 100066497888310))) (node (node (node (lf 4764917767) (lf 1144024266179592208) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763625100) (lf 918844288031883328) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48933972369477) (lf 9002677717688710758412) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326217) (lf 1153056760912593012) (lf 3326217) (lf 3326217))) (node (node (lf 1187857) (lf 109961364013080) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 698140414741495816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056403) (lf 140747018469390) (lf 2056403) (lf 2056403)) (lf 3490135)) (node (node (lf 1677910037) (lf 131953609588764) (lf 1677910037) (lf 1677910037)) (node (lf 4362575901) (lf 891802896575283236) (lf 4362575901) (lf 4362575901)) (node (lf 16040911047) (lf 7969876227838769135638) (lf 16040911047) (lf 16040911047)) (lf 105564055535644)) (node (node (lf 1026919682631049378) (lf 8264961095818015064110) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13490512007) (lf 1130538760896692312) (lf 13490512007) (lf 13490512007)) (node (lf 8523800663) (lf 1153030367398641702) (lf 8523800663) (lf 8523800663)) (lf 1144026468625399884))) (node (node (node (lf 84122371432583) (lf 1144046256412147728) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664260750) (lf 9371909865326282195008) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215052822) (lf 7969741114352389636108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3375405)) (node (node (lf 3288473609) (lf 8265105198911463276568) (lf 3288473609) (lf 3288473609)) (node (lf 9076653868811560468630) (lf 1130533257969762312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 9002749779680795328532) (lf 15101305037) (lf 15101305037)) (lf 3252619)) (node (node (lf 119307280507029) (lf 13422788636) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309039) (lf 972868789379727398) (lf 4228309039) (lf 4228309039)) (node (lf 132507057873069) (lf 1153012775078117412) (lf 132507057873069) (lf 132507057873069)) (lf 139648916504604)) (node (node (lf 319525) (lf 9371954891426951331886) (lf 319525) (lf 319525)) (node (lf 1679563) (lf 8707529810309797806088) (lf 1679563) (lf 1679563)) (node (lf 974937) (lf 1062958370958917680) (lf 974937) (lf 974937)) (lf 774698303697944592))))) (node (node (node (node (node (lf 90119) (lf 109960826683408) (lf 90119) (lf 90119)) (node (lf 466983) (lf 864790090139303988) (lf 466983) (lf 466983)) (node (lf 1679437) (lf 7305586267904576503816) (lf 1679437) (lf 1679437)) (node (lf 729145) (lf 1062968266563715120) (lf 729145) (lf 729145))) (node (node (lf 110511187370117) (lf 864774695634042904) (lf 110511187370117) (lf 110511187370117)) (node (lf 4362477615) (lf 112163608494156) (lf 4362477615) (lf 4362477615)) (node (lf 119311441649815) (lf 972854491231944716) (lf 119311441649815) (lf 119311441649815)) (lf 3522863)) (node (node (lf 79724123619464) (lf 1008889887736987672) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543159) (lf 1130484879725854732) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 7969741118750436147220) (lf 794719) (lf 794719)) (lf 3539321)) (node (node (lf 119307280490633) (lf 131955086163996) (lf 119307280490633) (lf 119307280490633)) (node (lf 1040447) (lf 1130537658029604902) (lf 1040447) (lf 1040447)) (node (lf 1080994218402152652) (lf 972867685371478052) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 819749701120606252))) (node (node (node (lf 1089541) (lf 9371720687753653223440) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 1080987067951611956) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629901) (lf 747672310303211528) (lf 130306960629901) (lf 130306960629901)) (node (lf 141304358953199) (lf 140749837041720) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 42334217707533) (lf 774702707113295896) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412517) (lf 1008918473160163404) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973401625) (lf 1107962482066587660) (lf 5973401625) (lf 5973401625)) (lf 3522875)) (node (node (lf 46732801122309) (lf 810743593928343580) (lf 46732801122309) (lf 46732801122309)) (node (lf 105565532897460) (lf 1130494775464869902) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709958095064) (lf 1153030366190682132) (lf 123709958095064) (lf 123709958095064)) (lf 3539327)) (node (node (lf 237585) (lf 139654083887132) (lf 237585) (lf 237585)) (node (lf 1153027620231151800) (lf 135250333057072) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911023) (lf 891802891542118436) (lf 16040911023) (lf 16040911023)) (lf 864790095440904244))) (node (node (node (lf 13221601413) (lf 7896071233846752313360) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 1144024268729729078) (lf 95119232770189) (lf 95119232770189)) (node (lf 130856783495310) (lf 9076680864566774104072) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303352131776) (lf 1098997064119550032) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1171471) (lf 1080963976328036376) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1080987070233313366) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12765696389844770111562) (lf 9076536752677232869390) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3342663)) (node (node (lf 100615582834823) (lf 963869282075574300) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564827) (lf 1130537656821645332) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 1153011674626949142) (lf 1925283) (lf 1925283)) (lf 918841536568459288)) (node (node (lf 303139) (lf 1080976072298299436) (lf 303139) (lf 303139)) (node (lf 1026932878649893058) (lf 1130538759554515012) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2007157) (lf 91264834207782) (lf 2007157) (lf 2007157)) (lf 963875884313002048))) (node (node (node (lf 13355786375) (lf 963849490866536464) (lf 13355786375) (lf 13355786375)) (node (lf 91276186993368266130636814) (lf 109964048695360) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135043605) (lf 7969669056758351577100) (lf 64327135043605) (lf 64327135043605)) (lf 3408153)) (node (node (lf 26939175854089) (lf 918817892505059352) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015777091751) (lf 85221278351368) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 675621311187435540) (lf 1810525) (lf 1810525)) (lf 3440987)) (node (node (lf 3825410071) (lf 105558753935388) (lf 3825410071) (lf 3825410071)) (node (lf 4094009373) (lf 1062939682415673380) (lf 4094009373) (lf 4094009373)) (node (lf 1108016365720617126) (lf 9076770944255903072278) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 112163272884252)) (node (node (lf 3691372583) (lf 109962840408110) (lf 3691372583) (lf 3691372583)) (node (lf 119310502125765) (lf 1130538762775740532) (lf 119310502125765) (lf 119310502125765)) (node (lf 135805995245751) (lf 9076897053841562697766) (lf 135805995245751) (lf 135805995245751)) (lf 16107462780)))) (node (node (node (node (lf 1335429) (lf 1008885487810871312) (lf 1335429) (lf 1335429)) (node (lf 401445) (lf 109963243061300) (lf 401445) (lf 401445)) (node (lf 42336231399437) (lf 6125057697579801018376) (lf 42336231399437) (lf 42336231399437)) (node (lf 2089211) (lf 1099008059235991600) (lf 2089211) (lf 2089211))) (node (node (lf 900799099506311300) (lf 963853888912588824) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477585) (lf 16107765844) (lf 4362477585) (lf 4362477585)) (node (lf 135804116066455) (lf 7969822179145682452492) (lf 135804116066455) (lf 135804116066455)) (lf 3506485)) (node (node (lf 1204243) (lf 1143997876692549656) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 85221546786828) (lf 3825655833) (lf 3825655833)) (node (lf 15101321431) (lf 891794094777827348) (lf 15101321431) (lf 15101321431)) (lf 3391869)) (node (node (lf 972861642219094152) (lf 123151745450012) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12819292335) (lf 107762541953072) (lf 12819292335) (lf 12819292335)) (node (lf 1067481769849749676) (lf 7231952429390097743908) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 918841537910636588))) (node (node (node (lf 1409392645) (lf 1080959577744588816) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131685) (lf 1144046258828066868) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097464460) (lf 828737101985349640) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9445881521099734106334) (lf 9076897063737167347768) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 95117487743115) (lf 9371729699350954491928) (lf 95117487743115) (lf 95117487743115)) (node (lf 93091568025198314593222676) (lf 1080981572004003916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12691792317210438565912) (lf 1153051256375050252) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3440961)) (node (node (lf 83572884127876) (lf 918829986595848220) (lf 83572884127876) (lf 83572884127876)) (node (lf 499763) (lf 1062934733740933134) (lf 499763) (lf 499763)) (node (lf 140752589652184) (lf 9002983966861419020308) (lf 140752589652184) (lf 140752589652184)) (lf 810737552788455440)) (node (node (lf 532505) (lf 900818893063749676) (lf 532505) (lf 532505)) (node (lf 565315) (lf 138001057972280) (lf 565315) (lf 565315)) (node (lf 140753663541484) (lf 1153030367264423972) (lf 140753663541484) (lf 140753663541484)) (lf 131953476263988))) (node (node (node (lf 7231862348606289805445) (lf 9371810759746200797200) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304812884133) (lf 8265105215404137693238) (lf 130304812884133) (lf 130304812884133)) (node (lf 184724396580880) (lf 1153055654153191432) (lf 184724396580880) (lf 184724396580880)) (node (lf 3449251) (lf 140753863868496) (lf 3449251) (lf 3449251))) (node (node (lf 9731956875) (lf 864774696976515096) (lf 9731956875) (lf 9731956875)) (node (lf 1499191) (lf 131956428734560) (lf 1499191) (lf 1499191)) (node (lf 2056413) (lf 1062927584633159694) (lf 2056413) (lf 2056413)) (lf 3244369)) (node (node (lf 118209782145159) (lf 1144013269854748700) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400987) (lf 1130538756467507222) (lf 1400987) (lf 1400987)) (node (lf 16443613413) (lf 9076545764274534137878) (lf 16443613413) (lf 16443613413)) (lf 89620399226904)) (node (node (lf 1466531) (lf 8265105209906579554348) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 134150821412944) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68727329169461) (lf 140748628820006) (lf 68727329169461) (lf 68727329169461)) (lf 131954281570368))) (node (node (node (lf 11208417415) (lf 1080981567977472016) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 963875879145603136) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 738667307924226060) (lf 1761367) (lf 1761367)) (lf 3522845)) (node (node (lf 44533509398543) (lf 918817895189413912) (lf 44533509398543) (lf 44533509398543)) (node (lf 135802102669463) (lf 1130511267736879112) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321693) (lf 8707538824106122330132) (lf 6510321693) (lf 6510321693)) (lf 3490145)) (node (node (lf 5972893717) (lf 105561438289948) (lf 5972893717) (lf 5972893717)) (node (lf 12953559213) (lf 137999849750566) (lf 12953559213) (lf 12953559213)) (node (lf 16040943819) (lf 6789149506826970382372) (lf 16040943819) (lf 16040943819)) (lf 117660831105052)) (node (node (lf 1035927981531652258) (lf 109962840735790) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 118760746303684) (lf 639585917098639368) (lf 118760746303684) (lf 118760746303684)) (node (lf 135805189939383) (lf 972878680487821360) (lf 135805189939383) (lf 135805189939383)) (lf 7526956208386795044880)))) (node (node (node (node (lf 1335431) (lf 6420241635954756255760) (lf 1335431) (lf 1335431)) (node (lf 3825606665) (lf 109963243388980) (lf 3825606665) (lf 3825606665)) (node (lf 59928820162573) (lf 738665111048454152) (lf 59928820162573) (lf 59928820162573)) (node (lf 14020088513050675216444) (lf 9002893914660080746552) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1006739467) (lf 1143997876691763224) (lf 1006739467) (lf 1006739467)) (node (lf 12148170899) (lf 131955758268502) (lf 12148170899) (lf 12148170899)) (node (lf 9076770979996205891734) (lf 7969876222341210996748) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424567)) (node (node (lf 12013723795) (lf 109962705862684) (lf 12013723795) (lf 12013723795)) (node (lf 466997) (lf 891797947766325260) (lf 466997) (lf 466997)) (node (lf 17114587351) (lf 1098959680723877908) (lf 17114587351) (lf 17114587351)) (lf 3506557)) (node (node (lf 1269907) (lf 1008923970718318620) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 10402529328) (lf 1581121) (lf 1581121)) (node (lf 16175194347) (lf 8707691955289546227748) (lf 16175194347) (lf 16175194347)) (lf 810743601377476654))) (node (node (node (lf 4630683653) (lf 8264952072126085890064) (lf 4630683653) (lf 4630683653)) (node (lf 59926672416781) (lf 8265006136212335362102) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040681615) (lf 1098953083654111240) (lf 16040681615) (lf 16040681615)) (node (lf 9408965512754617893054) (lf 9003074065242245660740) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 112709673787525) (lf 7896017195049270280216) (lf 112709673787525) (lf 112709673787525)) (node (lf 103916265447589) (lf 131955086557260) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622395033) (lf 6125057700878335901710) (lf 123709622395033) (lf 123709622395033)) (lf 3195205)) (node (node (lf 98966248267908) (lf 131953072652316) (lf 98966248267908) (lf 98966248267908)) (node (lf 11585104751533025017898) (lf 738675560972320788) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1876163) (lf 6125057705276382412822) (lf 1876163) (lf 1876163)) (lf 89619862355984)) (node (node (lf 794689) (lf 900819992575393836) (lf 794689) (lf 794689)) (node (lf 1663171) (lf 1130512371275055172) (lf 1663171) (lf 1663171)) (node (lf 17181843694) (lf 140748494864420) (lf 17181843694) (lf 17181843694)) (lf 918841538581725238))) (node (node (node (lf 1543626759) (lf 1008916277358231568) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674276) (lf 9371954895824997842998) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14430134419) (lf 639588118269378572) (lf 14430134419) (lf 14430134419)) (node (lf 3178761) (lf 1153055659521900632) (lf 3178761) (lf 3178761))) (node (node (lf 11745222795) (lf 864774699660869656) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 698134917183275016) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056415) (lf 9002839848374808018958) (lf 2056415) (lf 2056415)) (lf 3539285)) (node (node (lf 963870386017198214) (lf 100061195714588) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1548349) (lf 90168208261156) (lf 1548349) (lf 1548349)) (node (lf 16443547813) (lf 140747555078166) (lf 16443547813) (lf 16443547813)) (lf 98966985670684)) (node (node (lf 99517413499013) (lf 900818893197967406) (lf 99517413499013) (lf 99517413499013)) (node (lf 1468220762288046086) (lf 1130533263338471512) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 134706416615604) (lf 9076626837863919976486) (lf 134706416615604) (lf 134706416615604)) (lf 1144021520621748288))) (node (node (node (lf 1122313) (lf 1008885489690476560) (lf 1122313) (lf 1122313)) (node (lf 855780147877691534) (lf 8265105220901695832128) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426780905495) (lf 1153011673955860492) (lf 65426780905495) (lf 65426780905495)) (lf 3490079)) (node (node (lf 3288473613) (lf 131951596568600) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 137997836746760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8389369933) (lf 738671705970737172) (lf 8389369933) (lf 8389369933)) (lf 3285391)) (node (node (lf 84628054252196339615170568) (lf 117661166649372) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362592303) (lf 1130512369261789222) (lf 4362592303) (lf 4362592303)) (node (lf 1639370194860736556) (lf 7969741127546529169444) (lf 1639370194860736556) (lf 1639370194860736556)) (lf 16107724828)) (node (node (lf 3288653861) (lf 8265105211006091182126) (lf 3288653861) (lf 3288653861)) (node (lf 118760746303624) (lf 666607514862911496) (lf 118760746303624) (lf 118760746303624)) (node (lf 1112522164304265398) (lf 1062957271447273520) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 1080947483116503056)))) (node (node (node (node (lf 1597579) (lf 7895981161854204739600) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 131953475616820) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 1153011673687425032) (lf 130305886871693) (lf 130305886871693)) (node (lf 14093884496544902529086) (lf 9002902921859335503928) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7453250302387237781643) (lf 774702704428941336) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 1144037464077221984) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348821) (lf 9076689873965052117004) (lf 53332287348821) (lf 53332287348821)) (lf 3359035)) (node (node (lf 29139004497941) (lf 1008900880973791260) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719541) (lf 1130537656284774412) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288977) (lf 9002839851673342902292) (lf 6510288977) (lf 6510288977)) (lf 3408255)) (node (node (lf 188431) (lf 131956428505116) (lf 188431) (lf 188431)) (node (lf 141300197744825) (lf 129752774836272) (lf 141300197744825) (lf 141300197744825)) (node (lf 140203907735727) (lf 7305793448880598712356) (lf 140203907735727) (lf 140203907735727)) (lf 131953073610798))) (node (node (node (lf 11074084997) (lf 1080963975791165456) (lf 11074084997) (lf 11074084997)) (node (lf 90673421184014633310388236) (lf 963880283634581558) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130856783528134) (lf 7969822176946659196936) (lf 130856783528134) (lf 130856783528134)) (node (lf 141303419248833) (lf 140750776565830) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 918813498284261508) (lf 9371756720948718764056) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702591025301) (lf 131956428505172) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008925627905540248) (lf 7305649321597894688782) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3162439)) (node (node (lf 5838921751) (lf 864790088797028380) (lf 5838921751) (lf 5838921751)) (node (lf 1548443) (lf 137998641790996) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 738672807629848598) (lf 1892547) (lf 1892547)) (lf 783715955561054232)) (node (node (lf 6509797393) (lf 963880282963492908) (lf 6509797393) (lf 6509797393)) (node (lf 1459212463387459588) (lf 1071964473856475204) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16443662515) (lf 9076861023945032040484) (lf 16443662515) (lf 16443662515)) (lf 1144021519950659638))) (node (node (node (lf 4765048839) (lf 8265060158517142978576) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 109964048367680) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1153002877862707212) (lf 46734814781461) (lf 46734814781461)) (lf 3244301)) (node (node (lf 9346855575561) (lf 1008916277895102488) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 738675560167014408) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 9002983963562884136974) (lf 1728667) (lf 1728667)) (lf 3211609)) (node (node (lf 13745439023113) (lf 100063880069148) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389140541) (lf 1130512369127571492) (lf 8389140541) (lf 8389140541)) (node (lf 16040911015) (lf 1153029266813255702) (lf 16040911015) (lf 16040911015)) (lf 107215269134364)) (node (node (lf 1026915284114751620) (lf 900825490267832366) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023060679) (lf 1130537662727225452) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523800631) (lf 972868784883367974) (lf 8523800631) (lf 8523800631)) (lf 123158389325908))) (node (node (node (lf 110510650499207) (lf 774702701744455704) (lf 110510650499207) (lf 110510650499207)) (node (lf 1071961176664227982) (lf 1080987068756918336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 1153012773467504652) (lf 119311441748167) (lf 119311441748167)) (lf 3391789)) (node (node (lf 5435957257) (lf 1080981568514342936) (lf 5435957257) (lf 5435957257)) (node (lf 1515577) (lf 1130534357481406472) (lf 1515577) (lf 1515577)) (node (lf 15034196172) (lf 9076536755975767752724) (lf 15034196172) (lf 15034196172)) (lf 3375481)) (node (node (lf 101715094462601) (lf 139651399532572) (lf 101715094462601) (lf 101715094462601)) (node (lf 516151) (lf 1130522264866586662) (lf 516151) (lf 516151)) (node (lf 132507057823949) (lf 828752495148138532) (lf 132507057823949) (lf 132507057823949)) (lf 139651063988252)) (node (node (lf 3825606695) (lf 900819993112264756) (lf 3825606695) (lf 3825606695)) (node (lf 15772262603) (lf 9002677715489687502856) (lf 15772262603) (lf 15772262603)) (node (lf 974905) (lf 140750776483888) (lf 974905) (lf 974905)) (lf 783705503086903312))))) (node (node (node (node (node (lf 1106053) (lf 918813493921284112) (lf 1106053) (lf 1106053)) (node (lf 319497) (lf 8265006135112823734324) (lf 319497) (lf 319497)) (node (lf 44535388921925) (lf 9002686722688942260232) (lf 44535388921925) (lf 44535388921925)) (node (lf 1693418338862694456) (lf 1071975465952673840) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 110511187435657) (lf 109961363554328) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288719377) (lf 131955087179852) (lf 3288719377) (lf 3288719377)) (node (lf 135804250415255) (lf 1062926485121531916) (lf 135804250415255) (lf 135804250415255)) (lf 3375413)) (node (node (lf 9731948684) (lf 9371954879332323426328) (lf 9731948684) (lf 9731948684)) (node (lf 4362543159) (lf 738675560435449868) (lf 4362543159) (lf 4362543159)) (node (lf 8523604055) (lf 9002758786880050085908) (lf 8523604055) (lf 8523604055)) (lf 3187075)) (node (node (lf 119309428007061) (lf 112158508154908) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575607) (lf 1130538757541249062) (lf 12953575607) (lf 12953575607)) (node (lf 1080994218402152620) (lf 1098968476816900132) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 864785697394393132))) (node (node (node (lf 872488965) (lf 7084333429808762830864) (lf 872488965) (lf 872488965)) (node (lf 15772016811) (lf 1008905280899776564) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097464516) (lf 7969741112153366380552) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 141304358953151) (lf 9002983986652628320312) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 42334217805837) (lf 9371720692151699734552) (lf 42334217805837) (lf 42334217805837)) (node (lf 93089501971846011145191444) (lf 131955086229580) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6510288981) (lf 9002983962463372509196) (lf 6510288981) (lf 6510288981)) (lf 3350935)) (node (node (lf 99516071190675) (lf 819750793317302300) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717040857240) (lf 85221681004558) (lf 101717040857240) (lf 101717040857240)) (node (lf 1153045214564942040) (lf 1098959680724140052) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 89619861569552)) (node (node (lf 532509) (lf 139646433460252) (lf 532509) (lf 532509)) (node (lf 140750441922748) (lf 138005219033136) (lf 140750441922748) (lf 140750441922748)) (node (lf 17114718383) (lf 7969885242734605287460) (lf 17114718383) (lf 17114718383)) (lf 109963243708468))) (node (node (node (lf 11074183301) (lf 8265006115321614434320) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 8265060179407863906358) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978770662473870) (lf 140746615816200) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 3187075) (lf 1099008059235991632) (lf 3187075) (lf 3187075))) (node (node (lf 3154255887) (lf 819738703387082776) (lf 3154255887) (lf 3154255887)) (node (lf 9002839869819446395028) (lf 1008923972597448790) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827037) (lf 1153011674090078222) (lf 1827037) (lf 1827037)) (lf 3457357)) (node (node (lf 118207768879239) (lf 1008905279020367900) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056383) (lf 85222217875478) (lf 2056383) (lf 2056383)) (node (lf 1990851) (lf 747680004737122326) (lf 1990851) (lf 1990851)) (lf 107212584943640)) (node (node (lf 1351843) (lf 918828890305691692) (lf 1351843) (lf 1351843)) (node (lf 918844288368394372) (lf 138001997496390) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8389566549) (lf 972868784883105830) (lf 8389566549) (lf 8389566549)) (lf 963877535526600768))) (node (node (node (lf 10134610055) (lf 1008885487811330064) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122169894) (lf 1144024269400817728) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400632900) (lf 9076473701182937939980) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3490073)) (node (node (lf 44531361898505) (lf 7896125281440327368728) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015777091735) (lf 137997836484616) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510321749) (lf 6789077440436839301140) (lf 6510321749) (lf 6510321749)) (lf 3490139)) (node (node (lf 5972893719) (lf 963875879145439260) (lf 5972893719) (lf 5972893719)) (node (lf 8389107757) (lf 1098968479434702884) (lf 8389107757) (lf 8389107757)) (node (lf 7449976939) (lf 9076897045045469675542) (lf 7449976939) (lf 7449976939)) (lf 10939432988)) (node (node (lf 100617059360903) (lf 963880283097710638) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 5239505895649074839560) (lf 110514274869385) (lf 110514274869385)) (node (lf 140204310323415) (lf 1153055656166457382) (lf 140204310323415) (lf 140204310323415)) (lf 139648916504700)))) (node (node (node (node (lf 1597573) (lf 131951059238928) (lf 1597573) (lf 1597573)) (node (lf 3825508361) (lf 963880283500363828) (lf 3825508361) (lf 3825508361)) (node (lf 59928551710733) (lf 738665108900970504) (lf 59928551710733) (lf 59928551710733)) (node (lf 2056435) (lf 1108015258624950320) (lf 2056435) (lf 2056435))) (node (node (lf 900803497552822404) (lf 1008889885857382424) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466419) (lf 13422788692) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 9002839847275296391180) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522869)) (node (node (lf 1543675923) (lf 810742494416699420) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 137998104920076) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 81369229557780) (lf 1843423) (lf 1843423)) (lf 3416479)) (node (node (lf 972878684850667668) (lf 16106815516) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17114325175) (lf 138001863180336) (lf 17114325175) (lf 17114325175)) (node (lf 1080994217999302828) (lf 7305739405685070168100) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1008913530458210348))) (node (node (node (lf 2483134469) (lf 7084360451406527102992) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 1144013269855338548) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 74772159791112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9445881521099734106302) (lf 1153030369411907652) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 112709673787531) (lf 7084360455804573614104) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740197) (lf 1080987069562224716) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 6051198666989325418510) (lf 123709622509769) (lf 123709622509769)) (lf 3522881)) (node (node (lf 98966248267922) (lf 95663149137948) (lf 98966248267922) (lf 98966248267922)) (node (lf 499755) (lf 1098963530759962638) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 9076770943156391444500) (lf 1892581) (lf 1892581)) (lf 864780748316999696)) (node (node (lf 794649) (lf 7527082324569524437036) (lf 794649) (lf 794649)) (node (lf 581699) (lf 1130522266074546232) (lf 581699) (lf 581699)) (node (lf 140753663541484) (lf 972867685371740196) (lf 140753663541484) (lf 140753663541484)) (lf 98966986260532))) (node (node (node (lf 1543577607) (lf 918844284810657808) (lf 1543577607) (lf 1543577607)) (node (lf 130303739076749) (lf 1080981570527608886) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513262256791060496) (lf 1153056753664835592) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 3514795) (lf 140753998102608) (lf 3514795) (lf 3514795))) (node (node (lf 96216999387271) (lf 7896071238244798824472) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772698647) (lf 1144046261780856928) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 140747018207246) (lf 1810587) (lf 1810587)) (lf 3375445)) (node (node (lf 819738705199775878) (lf 864791188308672540) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 2056363) (lf 747687708499165220) (lf 2056363) (lf 2056363)) (node (lf 15906676933) (lf 828744798566744086) (lf 15906676933) (lf 15906676933)) (lf 1144003925751349272)) (node (node (lf 1351717) (lf 1080987067414741036) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 138005084799056) (lf 1630279) (lf 1630279)) (node (lf 16443654372) (lf 828753596270444582) (lf 16443654372) (lf 16443654372)) (lf 105564056027200))) (node (node (node (lf 13355901063) (lf 963849493416689680) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 1008911876090396736) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426915254343) (lf 7231862344203410636812) (lf 65426915254343) (lf 65426915254343)) (lf 3359007)) (node (node (lf 1140957193) (lf 9371864807339775852568) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 891797947497889800) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820749) (lf 9002686729286012026900) (lf 6241820749) (lf 6241820749)) (lf 3514795)) (node (node (lf 3825410057) (lf 1144019866924613660) (lf 3825410057) (lf 3825410057)) (node (lf 12685058221) (lf 1130504672680280102) (lf 12685058221) (lf 12685058221)) (node (lf 16040943787) (lf 7231871364596804927524) (lf 16040943787) (lf 16040943787)) (lf 123156241842204)) (node (node (lf 1035923583015338118) (lf 1144024268192858158) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 639585919246123016) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1144050111280365782) (lf 1098979471933243440) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 684626313834856464)))) (node (node (node (node (lf 1597575) (lf 7084324422609508073488) (lf 1597575) (lf 1597575)) (node (lf 466993) (lf 1144024268595511348) (lf 466993) (lf 466993)) (node (lf 59928551661581) (lf 7969732104954111623176) (lf 59928551661581) (lf 59928551661581)) (node (lf 14020088513050138345532) (lf 1153029269094957112) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 9597722763) (lf 6641602569237720039448) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 117661166960726) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061472918) (lf 9002893890470824935436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3473719)) (node (node (lf 14161207443) (lf 918828887084204060) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 85221547048972) (lf 3825639449) (lf 3825639449)) (node (lf 2089183) (lf 1107966880112836628) (lf 2089183) (lf 2089183)) (lf 3539325)) (node (node (lf 1269899) (lf 131955757334556) (lf 1269899) (lf 1269899)) (node (lf 4362575921) (lf 16844980272) (lf 4362575921) (lf 4362575921)) (node (lf 16175194343) (lf 9002839860469435924516) (lf 16175194343) (lf 16175194343)) (lf 819750800632234030))) (node (node (node (lf 4630814725) (lf 7084369458605781860368) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 864791192335286326) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966907023) (lf 1107960283043069960) (lf 14966907023) (lf 14966907023)) (node (lf 141304358904033) (lf 9076861041537218084932) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 112711552868493) (lf 8264952076524132401176) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702859493557) (lf 1144046260438679628) (lf 134702859493557) (lf 134702859493557)) (node (lf 123159866687688) (lf 738668407435853838) (lf 123159866687688) (lf 123159866687688)) (lf 3227973)) (node (node (lf 1237015) (lf 95665833492508) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 747682760227078164) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 738672805482364950) (lf 1876131) (lf 1876131)) (lf 89620398440472)) (node (node (lf 1946361873) (lf 8264961094718503436332) (lf 1946361873) (lf 1946361873)) (node (lf 1728707) (lf 107762542051396) (lf 1728707) (lf 1728707)) (node (lf 17181843692) (lf 9002983975657512042532) (lf 17181843692) (lf 17181843692)) (lf 963877534855512118))) (node (node (node (lf 4764852231) (lf 131954818285584) (lf 4764852231) (lf 4764852231)) (node (lf 1062944631225090188) (lf 1144046258962284598) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309182611) (lf 666609713886167052) (lf 16309182611) (lf 16309182611)) (node (lf 3211529) (lf 9076897092324469669996) (lf 3211529) (lf 3211529))) (node (node (lf 11745222791) (lf 9371810764144247308312) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 698136016694919176) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826971) (lf 9076626824669780443150) (lf 1826971) (lf 1826971)) (lf 3359063)) (node (node (lf 963870385950048390) (lf 963870381587218460) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575925) (lf 137999715532836) (lf 4362575925) (lf 4362575925)) (node (lf 15369543845) (lf 7969822184643240591382) (lf 15369543845) (lf 15369543845)) (lf 100066497314844)) (node (node (lf 125906229502117) (lf 8264952088618760306734) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430052551) (lf 1130534362850115672) (lf 14430052551) (lf 14430052551)) (node (lf 16443539636) (lf 9076680881059448520742) (lf 16443539636) (lf 16443539636)) (lf 112163609403468))) (node (node (node (lf 1677860873) (lf 9371954874934276915216) (lf 1677860873) (lf 1677860873)) (node (lf 1071961176664260774) (lf 1080981571198697536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151174) (lf 7231871351402665394188) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3178789)) (node (node (lf 5435957261) (lf 83571205898264) (lf 5435957261) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 1130522262853320712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241755165) (lf 738671708118220820) (lf 6241755165) (lf 6241755165)) (lf 3309935)) (node (node (lf 84122774184073) (lf 123158724870172) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 91269867634726) (lf 532543) (lf 532543)) (node (lf 1639378441399271468) (lf 9002758795676143108132) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 10939760668)) (node (node (lf 3825524773) (lf 1080987067548958766) (lf 3825524773) (lf 3825524773)) (node (lf 118760746287240) (lf 6789068426640514777096) (lf 118760746287240) (lf 118760746287240)) (node (lf 1144050110474928310) (lf 1098986069003108400) (lf 1144050110474928310) (lf 1144050110474928310)) (lf 684626316519211024)))) (node (node (node (node (lf 1335443) (lf 8264916043329066860560) (lf 1335443) (lf 1335443)) (node (lf 3154485291) (lf 1144013269855010868) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629957) (lf 747672308155727880) (lf 130306960629957) (lf 130306960629957)) (node (lf 14093884496544902398014) (lf 1153030368606601272) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1155085) (lf 7895981166252251250712) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 16107765884) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401685) (lf 1153030365653811212) (lf 5973401685) (lf 5973401685)) (lf 3391803)) (node (node (lf 46731190542357) (lf 131952938418204) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107974297) (lf 1130538755796418572) (lf 101717107974297) (lf 101717107974297)) (node (lf 12986944728738600517712) (lf 7969876226739257507860) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3441023)) (node (node (lf 778263) (lf 123153624596508) (lf 778263) (lf 778263)) (node (lf 141300197728441) (lf 138004682096688) (lf 141300197728441) (lf 141300197728441)) (node (lf 16175194287) (lf 882795692287361060) (lf 16175194287) (lf 16175194287)) (lf 95668451377198))) (node (node (node (lf 13221568645) (lf 900825488254566416) (lf 13221568645) (lf 13221568645)) (node (lf 90673421238059478307651596) (lf 1008916279908368438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 122059348295822) (lf 8707691939896383438856) (lf 122059348295822) (lf 122059348295822)) (node (lf 141304291786976) (lf 9002983994349209714758) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 918828891648401546) (lf 900819991233216536) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702322458773) (lf 123153624596564) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866572952) (lf 738668409583337486) (lf 123159866572952) (lf 123159866572952)) (lf 3211591)) (node (node (lf 84023517546404981246148614) (lf 109963242799132) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 2056381) (lf 1130522263658627092) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 7969732112650693017622) (lf 1892515) (lf 1892515)) (lf 810737553325326360)) (node (node (lf 4362280977) (lf 1008916279237279788) (lf 4362280977) (lf 4362280977)) (node (lf 125907840344261) (lf 1130534361507938372) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577880275) (lf 9076897052742051069988) (lf 16577880275) (lf 16577880275)) (lf 109964049014848))) (node (node (node (lf 9597689991) (lf 1080976070419251216) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 963880284305670208) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327403610181) (lf 6051207673089068548108) (lf 64327403610181) (lf 64327403610181)) (lf 3244303)) (node (node (lf 1140973581) (lf 131954818351128) (lf 1140973581) (lf 1140973581)) (node (lf 93696104703966975552176150) (lf 1130493675550572552) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056395) (lf 9076770939857856561166) (lf 2056395) (lf 2056395)) (lf 3277145)) (node (node (lf 31337759301653) (lf 1144014369366392860) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 90170356006948) (lf 4094074925) (lf 4094074925)) (node (lf 16577781959) (lf 1153030366324899862) (lf 16577781959) (lf 16577781959)) (lf 13423108124)) (node (node (lf 1026919682161262724) (lf 8265006131814288850990) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503909063) (lf 1108015261108060268) (lf 15503909063) (lf 15503909063)) (node (lf 7986667575) (lf 140748629082150) (lf 7986667575) (lf 7986667575)) (lf 10939760724))) (node (node (node (lf 110511187370119) (lf 783709901133414424) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288719405) (lf 1008911877969543232) (lf 3288719405) (lf 3288719405)) (node (lf 119311441748119) (lf 828739301008605196) (lf 119311441748119) (lf 119311441748119)) (lf 3457325)) (node (node (lf 44533509398537) (lf 963853891463200792) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825655861) (lf 1130537656016338952) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1153011674492731412) (lf 1826911) (lf 1826911)) (lf 3408249)) (node (node (lf 119307280507017) (lf 112155823800348) (lf 119307280507017) (lf 119307280507017)) (node (lf 8523341879) (lf 1062940781927301158) (lf 8523341879) (lf 8523341879)) (node (lf 132507057823917) (lf 882795691481890852) (lf 132507057823917) (lf 132507057823917)) (lf 783720904101576748)) (node (node (lf 3288653833) (lf 8264961099116549947444) (lf 3288653833) (lf 3288653833)) (node (lf 13758980235) (lf 1153002877594271752) (lf 13758980235) (lf 13758980235)) (node (lf 7986683961) (lf 118753162035248) (lf 7986683961) (lf 7986683961)) (lf 810727101253779472))))) (node (node (node (node (node (lf 1138821) (lf 79170474573840) (lf 1138821) (lf 1138821)) (node (lf 3825606693) (lf 1080969475765305396) (lf 3825606693) (lf 3825606693)) (node (lf 44535388921869) (lf 9076473698983914684424) (lf 44535388921869) (lf 44535388921869)) (node (lf 1024123) (lf 1098997064119550000) (lf 1024123) (lf 1024123))) (node (node (lf 684626317392527492) (lf 918817891967795224) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4362477613) (lf 117661166649428) (lf 4362477613) (lf 4362477613)) (node (lf 135804116164807) (lf 1107962482066325516) (lf 135804116164807) (lf 135804116164807)) (lf 3391797)) (node (node (lf 9731948680) (lf 131951596896280) (lf 9731948680) (lf 9731948680)) (node (lf 3825655833) (lf 747682759690207244) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 828743699055116308) (lf 778327) (lf 778327)) (lf 3219847)) (node (node (lf 119309428007049) (lf 1144026463994478620) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575599) (lf 101165472088112) (lf 12953575599) (lf 12953575599)) (node (lf 8855504637150434525356) (lf 1107975676205858852) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 109962706837548))) (node (node (node (lf 1409359877) (lf 7895990169053459496976) (lf 1409359877) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 9371954894725486215220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 990904631520952460) (lf 9002758780282980319240) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141304358887647) (lf 9076770962947600744504) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 81000833945388945089052676) (lf 8264925054926368129048) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93091568025198314593337380) (lf 112158508220492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973385241) (lf 9003074034455920082956) (lf 5973385241) (lf 5973385241)) (lf 3375425)) (node (node (lf 99516071190661) (lf 864786790262095900) (lf 99516071190661) (lf 99516071190661)) (node (lf 105565532897432) (lf 137998239137806) (lf 105565532897432) (lf 105565532897432)) (node (lf 140752589668572) (lf 1107966880113098772) (lf 140752589668572) (lf 140752589668572)) (lf 107212047613968)) (node (node (lf 794653) (lf 7084333445201925619756) (lf 794653) (lf 794653)) (node (lf 140750441922744) (lf 1130511270958104632) (lf 140750441922744) (lf 140750441922744)) (node (lf 9372026984762366017710) (lf 9002902910864219226148) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 98966985932852))) (node (node (node (lf 13221666949) (lf 1080969473349386256) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125901) (lf 1080976072969388086) (lf 130303739125901) (lf 130303739125901)) (node (lf 184724396580940) (lf 9003074032256896827400) (lf 184724396580940) (lf 184724396580940)) (node (lf 3252619) (lf 1108015258624950352) (lf 3252619) (lf 3252619))) (node (node (lf 9961448974183116652550) (lf 9371765728147973521432) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857884217955877012) (lf 9371954913417183887446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1810643) (lf 828740400520232974) (lf 1810643) (lf 1810643)) (lf 3178833)) (node (node (lf 118209782161559) (lf 131953475354652) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466539) (lf 1130537656955863062) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 7305658333195195957270) (lf 1990819) (lf 1990819)) (lf 1008913529116033048)) (node (node (lf 1368227) (lf 9371864818334892130348) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 138003205521488) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389566517) (lf 1098969576328527910) (lf 8389566517) (lf 8389566517)) (lf 1008911880586788928))) (node (node (node (lf 11208351879) (lf 131951059697680) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 8265060184905422045248) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762974726248130400632852) (lf 1153003977374351372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3391773)) (node (node (lf 3288473615) (lf 8265060162915189489688) (lf 3288473615) (lf 3288473615)) (node (lf 101717107859607) (lf 1130504670667014152) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321741) (lf 675621313334919188) (lf 6510321741) (lf 6510321741)) (lf 3318163)) (node (node (lf 1677893641) (lf 1008911876090232860) (lf 1677893641) (lf 1677893641)) (node (lf 8389107741) (lf 1130537657895387172) (lf 8389107741) (lf 8389107741)) (node (lf 16040960235) (lf 1153056754604359702) (lf 16040960235) (lf 16040960235)) (lf 13086916636)) (node (node (lf 127005875364007) (lf 1008916279371497518) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125705) (lf 630578717843881992) (lf 119310502125705) (lf 119310502125705)) (node (lf 140204310323383) (lf 891813885987192880) (lf 140204310323383) (lf 140204310323383)) (lf 684626310076760080)))) (node (node (node (node (lf 1138823) (lf 79173158928400) (lf 1138823) (lf 1138823)) (node (lf 466981) (lf 1008916279774150708) (lf 466981) (lf 466981)) (node (lf 59928820162629) (lf 6789140484234552836104) (lf 59928820162629) (lf 59928820162629)) (node (lf 2056427) (lf 140753863868464) (lf 2056427) (lf 2056427))) (node (node (lf 900803498022609030) (lf 131951596109848) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3691421747) (lf 139651399532628) (lf 3691421747) (lf 3691421747)) (node (lf 8191327264458147414166) (lf 1153022669072302092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3359031)) (node (node (lf 10134659219) (lf 819749693805658140) (lf 10134659219) (lf 10134659219)) (node (lf 4362543157) (lf 882790748511567884) (lf 4362543157) (lf 4362543157)) (node (lf 17114603743) (lf 972858889278455828) (lf 17114603743) (lf 17114603743)) (lf 3441021)) (node (node (lf 972878684850667656) (lf 8322187292) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325167) (lf 108862053597232) (lf 17114325167) (lf 17114325167)) (node (lf 1957999) (lf 828752496758816804) (lf 1957999) (lf 1957999)) (lf 94568939749420))) (node (node (node (lf 4630618117) (lf 900818891184701456) (lf 4630618117) (lf 4630618117)) (node (lf 26941055082509) (lf 900825490804703286) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097415308) (lf 972852292208689160) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9445881521099733975230) (lf 1107993268392165444) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 112711552835723) (lf 900818891721572376) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025331) (lf 1008918475039309900) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709622509721) (lf 6051207674188580175886) (lf 123709622509721) (lf 123709622509721)) (lf 3547567)) (node (node (lf 810731505810817156) (lf 963865983540641820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516147) (lf 1130537656418992142) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 9003074038853966594068) (lf 1925349) (lf 1925349)) (lf 878307490117713936)) (node (node (lf 532497) (lf 8264952087519248678956) (lf 532497) (lf 532497)) (node (lf 1614019) (lf 1130537659237564472) (lf 1614019) (lf 1614019)) (node (lf 16175186156) (lf 1098968476817162276) (lf 16175186156) (lf 16175186156)) (lf 1144013272338382900))) (node (node (node (lf 2617319431) (lf 109960827142160) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884109) (lf 1080987068085829686) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167571) (lf 6051171644292049518604) (lf 5839167571) (lf 5839167571)) (node (lf 3547567) (lf 9076861052532334362712) (lf 3547567) (lf 3547567))) (node (node (lf 9731956871) (lf 8265006119719660945432) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508519) (lf 1144037459111149664) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 7969822180245194080270) (lf 1827027) (lf 1827027)) (lf 3391829)) (node (node (lf 963853893275631750) (lf 109963377033244) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056347) (lf 1130494776941264932) (lf 2056347) (lf 2056347)) (node (lf 15906676901) (lf 1098960780235505686) (lf 15906676901) (lf 15906676901)) (lf 94568939094044)) (node (node (lf 3557138469) (lf 1008900882853265452) (lf 3557138469) (lf 3557138469)) (node (lf 179226167271490) (lf 135250333057104) (lf 179226167271490) (lf 179226167271490)) (node (lf 134706416615604) (lf 8707691956389057855526) (lf 134706416615604) (lf 134706416615604)) (lf 107215269625920))) (node (node (node (lf 13356032135) (lf 9371909838938003128336) (lf 13356032135) (lf 13356032135)) (node (lf 131404458746023) (lf 131954280923200) (lf 131404458746023) (lf 131404458746023)) (node (lf 48934106488855) (lf 738667310071709708) (lf 48934106488855) (lf 48934106488855)) (lf 3408159)) (node (node (lf 26939175837705) (lf 963853888913047576) (lf 26939175837705) (lf 26939175837705)) (node (lf 7010591510958326464662) (lf 1130512367248523272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8389369941) (lf 1153003977911222292) (lf 8389369941) (lf 8389369941)) (lf 3195245)) (node (node (lf 5972893705) (lf 112163608428572) (lf 5972893705) (lf 5972893705)) (node (lf 1564735) (lf 882796796832153638) (lf 1564735) (lf 1564735)) (node (lf 1941613) (lf 7305658340891777351716) (lf 1941613) (lf 1941613)) (lf 123158389325852)) (node (node (lf 1035927981061849222) (lf 8265060175009817395246) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514207752328) (lf 1152999579059339272) (lf 110514207752328) (lf 110514207752328)) (node (lf 1144050111280365750) (lf 1107986671322202160) (lf 1144050111280365750) (lf 1144050111280365750)) (lf 7895891089861657165840)))) (node (node (node (node (lf 1204363) (lf 900814493138124816) (lf 1204363) (lf 1204363)) (node (lf 401417) (lf 1080976072835170356) (lf 401417) (lf 401417)) (node (lf 100344827939107644646129676) (lf 9002749773083725561864) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 114852565098911132447113276) (lf 7969885253729721565240) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11476770955) (lf 900814493674995736) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 131956429357152) (lf 12282388627) (lf 12282388627)) (node (lf 9076798001593970114710) (lf 9076680866765797359628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3506487)) (node (node (lf 7748434236364146507923) (lf 94563637493788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532537) (lf 1130522263121756172) (lf 532537) (lf 532537)) (node (lf 1843297) (lf 7969822183543728963604) (lf 1843297) (lf 1843297)) (lf 3359103)) (node (node (lf 1946329101) (lf 117656066375708) (lf 1946329101) (lf 1946329101)) (node (lf 4362543153) (lf 118757658394672) (lf 4362543153) (lf 4362543153)) (node (lf 132507192058031) (lf 9076626836764408348708) (lf 132507192058031) (lf 132507192058031)) (lf 864786796906020910))) (node (node (node (lf 9463472261) (lf 7896026197850478526480) (lf 9463472261) (lf 9463472261)) (node (lf 90671650296583557193433100) (lf 9371810780636921724982) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16040648847) (lf 140746615554056) (lf 16040648847) (lf 16040648847)) (node (lf 141304358904001) (lf 1153051260133146692) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 112711552835717) (lf 1080962876816392216) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716973625493) (lf 1008923970718318676) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687640) (lf 6789140487533087719438) (lf 123159866687640) (lf 123159866687640)) (lf 3293509)) (node (node (lf 3691192343) (lf 1144009971319816220) (lf 3691192343) (lf 3691192343)) (node (lf 1548467) (lf 1130494775867523092) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 6789140491931134230550) (lf 1925351) (lf 1925351)) (lf 107212584484888)) (node (node (lf 4362313753) (lf 900825490133614636) (lf 4362313753) (lf 4362313753)) (node (lf 1613893) (lf 1130522266879852612) (lf 1613893) (lf 1613893)) (node (lf 16577896691) (lf 9076770951952484466724) (lf 16577896691) (lf 16577896691)) (lf 1008913531129298998))) (node (node (node (lf 2617434119) (lf 109960827469840) (lf 2617434119) (lf 2617434119)) (node (lf 1062952877763674252) (lf 1144014369366966326) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1089988771729391762) (lf 666609716033650700) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3293449) (lf 1153055660864077932) (lf 3293449) (lf 3293449))) (node (node (lf 783705509597364358) (lf 918844285347528728) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93694038668630720082395158) (lf 698139315229851656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728715) (lf 1153030365788028942) (lf 1728715) (lf 1728715)) (lf 3424599)) (node (node (lf 1253401) (lf 1008906378532012060) (lf 1253401) (lf 1253401)) (node (lf 4362575917) (lf 882795697320525860) (lf 4362575917) (lf 4362575917)) (node (lf 16577847527) (lf 9076626829067826954262) (lf 16577847527) (lf 16577847527)) (lf 107214597963804)) (node (node (lf 810742502000967812) (lf 900819992709611566) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15503794375) (lf 1130537661385048152) (lf 15503794375) (lf 15503794375)) (node (lf 2023543) (lf 1153029267886997542) (lf 2023543) (lf 2023543)) (lf 963882483530252364))) (node (node (node (lf 9739988966106397196292) (lf 131951060025360) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1071952929991475342) (lf 963875881695756352) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215151126) (lf 747674509326467084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309861)) (node (node (lf 44533509398541) (lf 1143997876692221976) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653869361651826838) (lf 1062934733338279944) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369885) (lf 7969732111551181389844) (lf 8389369885) (lf 8389369885)) (lf 3482023)) (node (node (lf 101715094462613) (lf 16107765788) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523358271) (lf 137999850012710) (lf 8523358271) (lf 8523358271)) (node (lf 132507057873101) (lf 9076545771971115532324) (lf 132507057873101) (lf 132507057873101)) (lf 13087244316)) (node (node (lf 2617548809) (lf 1008901982364893230) (lf 2617548809) (lf 2617548809)) (node (lf 1663051) (lf 7969660047360073564168) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 1107993268392067120) (lf 974965) (lf 974965)) (lf 9371630615761105649680)))) (node (node (node (node (lf 1597587) (lf 1080958478232944656) (lf 1597587) (lf 1597587)) (node (lf 11745468587) (lf 8265105214304626065460) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 6789149491433807593480) (lf 121509793800333) (lf 121509793800333)) (node (lf 14093884496544365527102) (lf 1062950674377605176) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 24740957921293) (lf 8264916047727113371672) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 139654084493438) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 972854491232206860) (lf 48934106603545) (lf 48934106603545)) (lf 3440955)) (node (node (lf 46732801155093) (lf 94566321848348) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719513) (lf 738675560569667598) (lf 106115288719513) (lf 106115288719513)) (node (lf 141302345490649) (lf 9002893894868871446548) (lf 141302345490649) (lf 141302345490649)) (lf 3473791)) (node (node (lf 1288081174635397134) (lf 1144037459110920220) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 106115624304824) (lf 134150821412912) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040943791) (lf 7969876235535350530084) (lf 16040943791) (lf 16040943791)) (lf 1144009973803499566))) (node (node (node (lf 10000375941) (lf 7527136352371890192400) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238057828838834188) (lf 131954818596918) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130855441318030) (lf 9002839845076273135624) (lf 130855441318030) (lf 130855441318030)) (node (lf 141304291786944) (lf 9003074066341757288518) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 918828891447050372) (lf 7896026202248525037592) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 1144037459110920276) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 761939) (lf 7969732108252646506510) (lf 761939) (lf 761939)) (lf 3227975)) (node (node (lf 100615582834835) (lf 918833285130780700) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564851) (lf 1062934734143586324) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 9002749780780306956310) (lf 1990891) (lf 1990891)) (lf 864780748853870616)) (node (node (lf 6509764625) (lf 131954818514988) (lf 6509764625) (lf 6509764625)) (node (lf 112713432342661) (lf 1130537660042870852) (lf 112713432342661) (lf 112713432342661)) (node (lf 16309182643) (lf 1153055656032239652) (lf 16309182643) (lf 16309182643)) (lf 105564055699520))) (node (node (node (lf 10134560903) (lf 918813497142902800) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060967) (lf 1008916280579457088) (lf 61026184060967) (lf 61026184060967)) (node (lf 48933972254741) (lf 7305586270103599759372) (lf 48933972254741) (lf 48933972254741)) (lf 3260687)) (node (node (lf 26939175854093) (lf 109961364340760) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 747682759421771784) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1663131) (lf 9003074035555431710734) (lf 1663131) (lf 1663131)) (lf 3359067)) (node (node (lf 48929945346069) (lf 109964048203804) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074909) (lf 137999715794980) (lf 4094074909) (lf 4094074909)) (node (lf 16577781927) (lf 140747555340310) (lf 16577781927) (lf 16577781927)) (lf 13423370268)) (node (node (lf 8412526040113556504708) (lf 864786794288775214) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14430036103) (lf 1130538762238869612) (lf 14430036103) (lf 14430036103)) (node (lf 69826975031351) (lf 9002983976757023670310) (lf 69826975031351) (lf 69826975031351)) (lf 123158389555296))) (node (node (node (lf 84122371432581) (lf 810731499300290584) (lf 84122371432581) (lf 84122371432581)) (node (lf 35737416622125) (lf 9371954901322555981888) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610110881991) (lf 882782497342357516) (lf 122610110881991) (lf 122610110881991)) (lf 3359023)) (node (node (lf 5436219409) (lf 9371909843336049639448) (lf 5436219409) (lf 5436219409)) (node (lf 31339772813337) (lf 1130538755527983112) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 7231871355800711905300) (lf 6510338135) (lf 6510338135)) (lf 3424633)) (node (node (lf 119309428007063) (lf 963882476215304220) (lf 119309428007063) (lf 119309428007063)) (node (lf 516143) (lf 1130534359494672422) (lf 516143) (lf 516143)) (node (lf 132507057627309) (lf 891802890870849572) (lf 132507057627309) (lf 132507057627309)) (lf 878297596391964716)) (node (node (lf 401447) (lf 1080963978207084596) (lf 401447) (lf 401447)) (node (lf 1925323) (lf 6124994647185017716744) (lf 1925323) (lf 1925323)) (node (lf 958553) (lf 129749620490288) (lf 958553) (lf 958553)) (lf 819734300642738192))))))
set_option maxRecDepth 524288 in
private def p24376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25405d4d0b832a02ea681c0e901ea03fc6284cf1839208840104ce5870e0e7a35dc0cf020d191632286bb07a1325e009854887a30eb41e843c3875e0f0a634cc690c0217fc7134c699c56180c7284c5585220d425d2c04702551c5e0e3855b0a911c16286843c8dff156c03081ec8da30234047805d0209195638386548d9b03fc0798ca08d8f343c36346b78d761c1432946838e2e1c6436646778bee2e9233ac5f717a1196e10f82728c970dac75c464988ca18a638786278e021b4228fc98d0346219a20ec3af07d2106601e83c8836f211c057c1a5101902a62a4860d0b7a1382016c54b0b52160c016841d083210842c280af015218fc30586271daa148c1a5833b075e094402483c907d212cc08481b7192e06f20dbc1b70fe502a631c8edd0a3e17542e685b906860d2c05440af8842152c2d486430c7a0e241b5860b1daa0d2c1cf8251015e071402481dc8563266c0d18870815f0dac76c40a986d63b64740402d8a9616a42c180af19ca196c314862701521614114856f0562072410d8339043e09141fc802c84d30dcc1cc41d18e1e1814018c64b0dfd00b620185c30b1e109c27184f90c8617542e6839f06360a7c15d8e7f0a7207ac25b84bd08d60f5421e80c31a0600b44d089590c22078c1bc87150d0609a2016c02d0062070e67981ff19e100c60cb8c6903fe31aa016c20b038619240e88031005a3152324c6750cee191432486bb0d6e345468583cf875a0f3a68ac19700620ee463f4d0f8e0a1aea681ccfb114e06844984cfb834e06b443e4ce5899a137c21342b1815e196c314860b0a9616a42c18585056233922ddc95f03562212158c54b04960d442dd82b10b9d3396128836b1d66190a64bc1b9036a23420dbc847036e203220dc0ed01f603e4640424f82ce05840b68ce4816f06943f440af8cb6189c2a585a90b06161405a80b7049a106c05784230c8e189c0c985cd0a8a151c010824f18f30174031843c849f093c1ec83ee8c23181c3084b3180ce2f0256bcb3115b2056456b4b3182ce0584598424f849e2e4c1058b5c8cb702a42d4854b0b0a160c31e851f0a42196c0c9819506860d2c26f8427016e173429c85450a8e169c01080d504e62f06037843c849f093c5a8821115c5196e2d4863d0a42147c759854b0836191e2e685b98c1a3b4a127c0ff10a902a62d4854b0b0602a431e84f91db902a62a585a90b06161431386230c5202a426684df0a46109c321824d0baa0cec1cf8e7f0576093c2dc85f9179d16e628d85f919f63b845e0424f96c2082c5cb40a98c52189c30585a90a9616142c180a90836108c123824f0a4613841a886430b720e7c15785ce815318a4311860b0a9616a42c185850452100c76b85390a8e16ec75884f90c8617541b58e6f06a209141cf8e7f05760c6c0f58c971a2a02a468781ff1a0502a605481970c8d02a6054864798f207fc64140a981ea00ac054865b0c8e1ad41dc8df10416367a1dcc3ab077134566ed81ff1bf9325e2fc8e2f0a3633ec0b58ee1111a065c64b4cfb9a2a082c67d4ee182d6117c4784e2f9946349c717819702d6117c4444edf843e0d4276bc54b0b993b562a585a90832107476b8edd0c4e3b5276ec63d1db714342914ed98572094276bc5a91dae147c313863c9daf152c20c841d1dab1734769c5b909c1026610f809901ad0306087812a817b02f400380c09d97182c28985e90c5d3afe1b285710c293826287860b0c7233761c4863087533a5433841bd8352223a099c133111a06e44674133836a06f44b3412d825a002409943a7838a00ec2a982b903b902461d48335074d023e0488005011d1ba673086e899ab158475f8cd519ba333c24582ed0be618042db8cda99ab158430185ff19aa334c2458eca9bd73b4c6f585fb1c113b4e30185f91bdd3b461c786329d9f071c17381ee9d9b0bcc14881309d970bb475a4ec98aba16dc17585f29d8f0a641a84ec585220bc2761c017029d3b0675f8cdd0c06335275fc5f90bf6333a319c60b0c653af61d781c50092008275dc54d083a0f2a75cc21f04a10f1e2aa8049078d3ade37386b69d6b16dc2f9409b832a026a36ec6f30db93ace27c8eb187f2109a757c55f03dd3ab60e381f09d57087c13c4ea98c1614542d286309d4f071c2b081f09d4b18dc53e4ea38d6a3a8637c865a9d3f3a7c31c863514d13a7e556863714cd3a762db85cc8d1b13e4213464f8c9e1a3274dc7070d653a662b081ee8dab1c6436a467b8e1a19ea74bc6d50e321c2236cc6ed0db13a5632586d69d271b6437686969cf70dac73d46db8d661c1c36d462d8c1618b2748c5c706c2184a747c6890e021c3a746c7170e321a12745c52d0bdd3a2632687129d0f39843844e858e361c2c73c4e8383462162740c36b073d39e61af8e789cff0c8472f4e7d8392072c1a84e7b843e095a734c6071cd11946328868f05b539e630384f70b8e184a333c70d0ccd39de73683988d0f1c343434e75893a113c2334e73889e11da738c2911cdd0d661ad835912f139be10f836d06a139b638586a89cd70a3c16d4e6989ee184a356c64f0d591a0e32786829ccf187c38f86818dee1a0233fc7190cfd399608780208e171c34385466d8e3219b2731c7210ce71bb43394e618e321c5a72fc369073d19a61b682528c9b19343344e5d87f6109272dc3ff0875) (q (ReplayFast.packedGroup 6 0x1b8e31a8ea48c2f181c30b43d3875a0f4a30dc6090c35188630486208c3b182430e46af8c0e3a42309c6070c25185630386148c3f182430f46998d5e1a62335c6af0cd51b8637686e08d4b1bb437546658dda199232cc6a50cb11b1637b86c48d131c04344469f8e1a1a7a34ec70d0d391b7e38c86de8d1f1c6434746cb8df21b2a261c6e309851b7e36f84c28dc31b94261469f8dc2130a199c69f06651a8635083328d3b1a741994cf58a7e161217bc3b105ed077e0e281de8dff071c37f4cdd8c163aa265ec05b07a131be1c38e809827182c66e4b5f875e3aea5aec06b1d9d045e0c981168b8318342e042278392089a315c60b0c5518be305862e8c63182c31841ed838e07b20f5c1c703d507760e281dc83b307140ec41db838a076a0f4c1c703d10f161d783c487970ebc1e543e187620f8214ec1cb0539115e1da845683af07140eb46f386ce39a2377c06b1d5d198628a8f188cbf1574377448b871a3b2a1e3c06f1d4d09661d783c682170d1c1a082f080a7042c6098053091609646d6817d1dd5122e60983e71b5a096602986030bf217fc6c78db11b5e09562458ec8827b095419c8258821b132422040538216304c0298d8f021a2d746d6410d80a63c92063c59d0b5d014e6098ef500c234ec3798dad00a6042c06383e716bd014e60986f31b5a061c77a8061038e34ec02c80531b4632f42b083e71e1d031e60986f31b5a061c77a8061038e34ec08583b10ac23a641f381ed05963c4c046808f07c2096c7868cf5006e03642358cbd021a31bc09e80930cc2197c06346f398263bd40978f288cbf1bcc32f4b5f98263c4c7814b5d83de3c721d5c03307550abe068810483df0f9c1d8848105ed042e6c08f431b6235c47798f3d1b1e304c2fb8daf1b66017c085815716be2d740e382e7064e0c940f481ef07360e74157855b1e813d0e79e8d8f182604bc6b84f3d8632042a779c10b1a763c0c6c08ef31ae307fc6b84ef3982608546c7812f1b6217dc6d78ee785761622738c4c51b3b132421e42c9871639c2137c061038e1bfc2ad826d04de3d1a085cc13021636b430185f91b1e36c477a812f80c23be2085cef518263b9c0c180391b4601847798d3b1e7a363c77c8f151b620fa42fb8d9d1b5e0aec192812f0596042c1644ef39e86363c2fd8db10abe12141768ef29e8f07bc7a2c2e106a13cfe0cb80a69e6b0fe42154ee79dce3bd677a8d709e5b155c7964ef583fe360272dc5671cb53b9e79f8c1300c23be46d88f3518263cfc0c380611df236c40e38cf51b462d7c5ae85f71b5e3b9c6ce8f431a76043416482cb03d20c941938369055e0e1c1a8826b1de93d0e60980611df236c42fb8daf030e071c5af8b5d05ce07a40f78325064e156c1b482af070e3d061a8826b087d3abe0e382ed1d5d3cfe6c78f3d842a360279dc4d7092d304e6098d809e730b9c0a84f37838e0ba42af81ea9e6b17e46d64f3387f210ea77cc1c71df13bae24184b88d9f1c3436743ab87563baa798c55f05d23ad2797c11109c10eee1d583ba9e5b188c2f64ef38c023bca795c54b1d393c7e0e38f1e9e5317e46d84f2781a60082792c6031b1d3c8e0e382e91d313c860e382ed1d311b5e26186d70e021b8a78fc2e71d313c762fd8db09827085c6094efd8b6e154477e4ef98abe3be278dc5db11c13c662d28ed09e2706047894707886a1382377c3b100da122c1f044438e0e1bba21fc43f09a2110a78bc233082a15ca78ac1831e2700e40464f118c6a143c2934f0f83da3c36068808e8d371c6434d83329e170e2431b83a49e130db41634f078b6e17b229bc5370b053c160e38e989e07056467a43c9875e0f2232ec3d1018e197435f4f0189ae13442464eff89ae123237ac3f9088115ce2b285728dcf0aec09646578a7614f401045918cae1b9c2c846558caa01da373c6e70de93bf615d85d29df7005c05f45878ace161a77cc2e903dd125624a85828d67034408346558caa1aca77bc1c703dd3bd60cd8cbc9de73ad46d74ef19d361af2777c4d1084907062ab862303823bb629f85a6892b14fc2e6441987620f9420c44938926133c24a4eeb88be0eea164c3ab00b211cc77282c902793ba625e83d5096d3b9e2a8841c85930b243604ee588e60f4a771c17d00be023217bc55d00c60f8217ac2f5067e0bda32ec6f90cb93b86004800502993b76002814e85931bcc33042c585920cdc1624ed98a220f542464e9980de3a6276ac50d0a4d3aa628a85990c5522b61c78ea882a7132c262838d0c5d05460a9801102a117560e2804103ad174618c8317115916361fc843c8b13175429885d08a5f163429785889da71c4433ec6f70cf93aae2e385c914e1077e2aa81de9bb7025405c4cdb87160bba667ccdb199d3296087814e991732946ed8c8a9ccf14b429785a6999f333c2ff8cd299b7180c3008cda9ca3134c21e426784ce18247334ca58c0618046524ddb8bfe3232681cd031bb6314c0798cc88beb025406b45f18be214e42fa41f1838e157c0f84e2f89f23b6a0dec1bd036a068c4474e2b870e3aaa713c4c5099210ea295c3af09f20f2a0ddc1b1037514a629584c50a511a8e39183330d5e1a8a349c7010d2507062ab86230bdd06fe1d78551079506ee0d481a3111904ce09981c1037e06ec4414dfd835e06a40d188829bb7039c06e8c809a2b) (ReplayFast.packedGroup 6 0x59465d82f700a605f43778cbf16b6330a0b2cd3b05ee01842b0802d00560f9c65f8cd5195e05940f68d6d0b3a32d469e88fa9adb32fc0b280530a3604346b688f899ab3c7c66a4d3b85ee01842b0802b03da021401683e7197e34ec6578d8b0b3a32d44358d3d88e2085469e8cc29b17014c65f851b021a21a46b6c4711986180c69ecef9196d34ee0bd8cd49a6f091c699c569012d0e861c283a099ef104477a4ce19d360ee25acc55f03d9089611285488d83045c010402d80a600b45ac86c1030e03a402a8f191d5d1b0601682f70d82066c69e870d82f63ce2360c05301d23aec5ac402d80560bdc5ac8ce107d2014c0748055079a0f4435f86cb0d821c3410a84491b2e362c6cc840f0bee364c6ca802d087d1b0637786c08e1b1c346bd4ce199c236442fd8db70dde3baa670ce990dde180c6d74cbd89aa137c21e4b5b88da146c78e4b5985ee00ac65e8ce11b360edc6998b5916b60fac67b8187025e36a42fb8da71b560ad621f826f056a0e74194456d8ada025e04b82269a670bdc01583e7042a364478f8eea99c30bdc6708f0f0bf204bc6d44ce185ee180c2fc819b19c23c7c0978d4099c33a647908d36997b00ac65e8d7f07ce360a65ec2f70c0617e46bd812f1b0d31c665984111b491c6620286de8dbb180c6bd42f78dba1c6402982f701d231c402a83d10d7e1b2c22585170a3612dc6b94c7183fe1c6402980e905ee31c465e8d8298e33bcc38cc02b0e3235bc1f38ecb033634ca38cc02b0e3231c41f38d3a8e3336740538c7103fe17e42ff8d871d92361217bc05301d2338402a83d10d7e1b2c778871905ed33866d1802b1ade367c1f383e51d9635b40bd8ce09b47029c0bd8da31de60bda6d1c0a7030e34ec053817b19c2368c0ff8d7c9e4b17ec3008cc3198231746624f1d8dd621a278cc517096d3b2e7658d729e1f180c6c64cbd997a1afc36584b70a2e112a781c40f07710bde17b8eea9deb0ee46d2cea30891367e6b783e71ae5366e6cf83e71b35367e6d283e51b3d338602980e90c06014c28d844b0d923a6c1d58ce1030236ba670c19b19c13bce0298cbd0d7e1b2c0748ef180a6112c28d80529d97180c6b54da380560f942fc85ff1b4636a2753c03301d2024c2088f3e9d4b15341e54e918b7a3cb26cdc3e91b35368e6d38dab18ba10fa699cd331ae617e42ff8d771d9235d26b8c5bd0be5197e27c84248057197c030802b011e32e60468037020932ce0178e9098bb16dc796465f8cbe1b7665981ff1969197e32f819b1b1d13462688526805700ac0c386dd18b932b650781a71279317665b821519691b76015865f030e1b060cd8d37042a34d235ec59d03d90bde0c38ea480570bdc015803702ae197c02986bd18ba32bc65f8cbb08de01641e986c10dba146c6d184ab197211742fc86031982330c7988cb698bb1af432f82f700c2014c21f86eb0ab607b42ce819b1ae234f235ec2f7005600dc32f8c5d03023a9c6578cad196632fc65d805b08de0f4c35e8e9b0756368c65c4ea785ee197c7534d8f9b1e34ca753c0530dd63bd46cec19b1b1f07fc69a4c5d85ee197c02986eb1de50bde32f806305ee1bdc62e81871d4a3b2a69cc293022d317632f8c5d05ee066c69c4d3b83fe360a69ccd3d0bf2350262ecf0f197d313e41d813b10d5060e14b8116814f34ec6b581ff1af500ae32f80531b1e00ac0c181871d4e029c6278cb9195a10440cb8e711d6225ba541c4631505029e0298d8f0056367432f81830336317469c8f03012600bc20880a71d421ad41dc4ea780c61bdc7528cb7040632ca752cdaf04063a9a015cd8f0cbe014c0158c4f197232bc65f8f0f19760164237802f1d223bc41e9485389a2148a015c0531b3a00ac4294ea38d961ad2015cd8f0cbe018c17b86f71cd2014c6ce810d0056060417a8ea5033634f46a08d330a360b3c51e402b8336317469e8ce11e0634e404983ab0056104475180a69b4717fc6d14f0f85ee17e466148538cbe1bac08288529e073c0c62e4d819b023642781c19719c13bae0cd8d3c90a7214c0cd851b1a79363e6c78eea9de73bd41018d371b1a3bcc6c84ef59a6635bc6b98ef38a3611bc5484eeb807a39c41e483c51dcb153479a4d8f807a018c6c74e998c063a62767cb5916b61382765ccc30bf632da753c19b1a6536be0cd8d3690a3017c0a7465f90a2017c32f8009029d33de6d78d8c98e335bc0ff8d7e90a33a9c029865f006e00e40be807f1b3a214437588531006213c24d8c71032e33da753c65f0012017c0a7805f1cd21bdc029865f006e05f403f8719021a3674753471982f605f438c8d909d7f3aa465e4e698ab20f8232fce690cbd363e1f0852d0791197e6c7805f00a6197c045808d01b205ec65b8d911b1a3aee02a851b1d5f0f44754c6c708953a9e28d88528cbf363c02f865f1d4a05ec0464ea59b223a662fc8d969d2310441dc4e6982fa12e26d9c4cf09ae10f26d8c401004136be10a8d7e9b5b18ec0484da3879215446604d9d81d203d46274d8f80be014c7718d3b0dee10fc375855b03da16746b88d81842a360a6b8c51b152d34ee10182151ad1043676d850d0219233e2ad81ec8e33080c6b9470d8bf6361a380c50d0b191be646781a511191bde2b083e08ddb03a407f8cb48dd73b6c2868d9c805b159c01643ad875a3b92372c6071d7d))) (q (q (ReplayFast.packedGroup 6 0x1a2c79484fd1e5a3dec531836d1402171c4af83530de61c3c3448a631402171c17d858914b60484155820b0422344c0c08c329ef70db41a982fb034a0dd44bc893d0b8e25dc4b885891ef63d0c38487151cc21ab41cc820b042e3e1c290818718953e1e4bc836d127a171c294863512f6142430f861d0b1e17e42d7824b1b693e164b98f7f828e124227ec68b1e520bec2dd84fd099613342718f7f034a0dd41ac894f12e225e418e893d0b96184c38a86ad07320a0c4bb8929043e0e2c1a882e11f03167413a4f7f85f628bc4af8a5b14c60c741b38a010b12172c0908a611f0214a431a861314ca1c2438783830a123984344861d055617e41058e0689fb1a2c79485bb1efe28bc18e8a0109fa29827c1c1e5019a09ca27ec95f14c6171c27b8f810a5213f431a838314c93e061af8499095e061c52e8a5b02120484227809d08ce0664790c66b0da513f629485230c6a13f42858e7914ca3c8452e4f7f834a0dd44a7831d1ef725e449e85c706aa0bec4b885891e861c2438787151cc200c4356839912ee3d2424c84af030e18144b982170bb2312c31a897a9e9314a4291863509fa142c4bd89731e83176430e4f299e52257c0d989748d170dac3458ef11e162a3654b81a712ed290e16b819b04c51a2e5468f4906d62a847bd8a9b1e823df418f8a4306f60c8450a831f14860a3c17d84f706ce181c1b58e790e121a6c10d868a9efb36b454f468b8d162a3a7bdc1a712f53de615486890e1e184a741ce8312f53dde1b583a49eeb069c4014f738c7a02427adc36b1cc92a365468f491eb60c7c1908f671ede3daa7b8c5c90c093dbe2848e4f0e361c2c7b689751cf2283a7b6c1a709d21abc49e4f5b86d60e7c1c28f671eb63dae54c8f69834e25e27b3ca3d034e253a7adc5091c9e176c38d871d0e1600c47ad8f639ec62a227b2c5c305853d8e0d389709ec3078c16c4f5b8b8a1bcc4ba84a506121812546cf491eb62a3254ac28f0bb6078c16c86930e3a393a546c36b17fe024419085290c3212bc0bf85f10b1229065208a3b9e9e39642ec85db147529065208a13152a2a342ed813b0b9235927adc5091e9218ec7ad831f06423d727afc5c915193d764bb8a9d147e28447428e4e9eb718ec284836b12ee2a741cf8385147e393c38d870b0de617145454f59828e12bc7abc4911eab131c76d4f53895e3b6a7a8c067004136be2988dae9e9f17142e38a0a9e9319947a488dc9e9b1a0434a4f498cca3cf431d852911be0dac31d83a5070a22f424c8dad1e16238428488d905f61d7e2e2875e9e7b236c0d388849e371c4c352851c8ebf238478d8e9b1c9d19960ab81a1035a3cb479e85bb12ee19944ba475d8616176c72785c5094e3a6a332c1571e8218ec1d28e65067e0d041c28f49016202ac31d8529093236b417d850907061d7c3ae8929129e04dc7a586970ce619940cf80c3020e01cc2868ed51ce205cc26384c900c6046422080211cd2120c08b4f4b83c60bec2ed82de9e930414084825100ba36ea7a3c57f016a095a7a1c4ef0d5d3d06778897a9e7b06a40d088029e7318ec76a4f2d86d616ee2dd81a503422322794c1a7034a297a792ced304711a2e1b085cb02420aa434586890c9a1c3c0cc8617013a15bc12b4f218bb2383278ec5c71e3304846984f0f8e361c2c3574ef3858e0d1c1294ef1871218e41d24eeb89de17143094ecb8b8a1bca764c57113413aee74386129d37181474cc0310e3939961c383a49cbf0e1c13c4e558bbe1872727c37d1c8f176c30e4e35851e1a6a276c35d09da0294714c12103313836743861c9bc300c43874dbb807602326dbc6d90e4134760cb8d1c9b5f14fc2c14dab870a0c6c72f4da9862628426d3c04503ad36961c1819f0c3a04d46a3c5d705e5300e0d0897697ff0e1418f83a280af351c02b805b00b22ffa02bcd471842015c6014d47809a013c0288d469b47019473242b580ce0ad21ddc463077500b6033802c9b3f155402481da9b370b6c74984769b3300fc09842c98aaa01241644c498aaa01241e54bdf870a39fa15ec045057a36625eec2b903b911fe2aa8049079111ee23f847b09c11c1e218870696b70adc0ee46ed85220bca124c2491892085c70646d18ac207b235bc6b700ed09265ef8bdd1c1a1bb46cd8e29030e1b4401b8d9f07ce082c0ff8dbb1bc20184043810116b60acc1244d9f8da200dc3768d9b1c52061c706808d00c207fc6f04ca9830e32fa368ce470dda366c7148187195200f41f486d09953383465480f718e238d26cec0f718e1366e10a8e0c8987119c31384c29b33154c0ee4d9385220e2c1794d91898a12426c5c52d03b535b605a84289a7b050408b42498492075a376ce4f1c1a085410586ec85933bdc0f681dd0592076a69dc55503b933161b5839f19870d0412b4cc18076075a65fc3e7011932ee288848c995f021c00380d6964304042fa46ed9b7638a41d385ff1ca910be321863d073618ca214c429099210ba237c56101a207b217bc57f0b5d0ad613881658ab63ab2016c271119d00ae01586ed00a500ae17b802d02ca00ac5908b1f08de32dc0978cc30bee330415a8cc496b709bc21f446f805a0594237402b805a05940158cbf030e32dc237cf25087d00ae0168b5b195e00ac04281651976014c24c851b08de3c7266ac31f073d2d6e016802b010a) (ReplayFast.packedGroup 6 0x3ecc16948598b123652350c5890be2290442c42d391b20b4c19b833506a60da46568f6b0d423d9c18f809111ba140c0d38f6d12ee1c2431b8e6111ae0e0c79e48dd863e2a5c4ba86371cf2235c38483830a123f32350ccad0b8e181c1bd8301051e3dbc46b86a1152e25d40e784f7054e1a14344869b0e1e087430b88dd0ade166c31b85b08d430a3c18085c71f6a3db2169c8d90d163edc1698091074a0bec190836f070e1a8454d8a3d13ce283c2848a948d433f4c7a742d38d160b4c1848f6685a71a2c54c838707363f5c1b78f670d16290c4f18aa113da0d9410e827d03c63a343508dc105a607a40358d4c93c7176c723871b0e163a344f583651dd6278a7ebca9b147a279c7eac5db06123a3613e81e31bde37040f5c55f03d52a66345839f1cfe0bec7a7835d1fa62a6454d8a3d0b8e142414781cf054e3a347274fd39ece3d7c1ae837b051e3e9434286891cc21c3c7238aa11fa313a43574f5f8b8e3d7a7dbc68b07123c2c1cf8e7f152e28fc54e82fb14220d942748fb69f6b073c7da4f4f941e285450989fb0a060d942748e4f1e9e3aea42ac1a310a90aa62e582a89f9f114c08b4f3d8c3a175c2ec8f3c9f9b398430e85d70bb20bcc0a38a90909f14441ef858c909b068c427882f0cd6213242bc857034625e2310c5090706177c3104fcb86d20c841d14fc980ce07a27e3cf05087d3d2e7ab870e9e7b25cc776c14705e53a261c185090c3d300e28686f4937b1a24153496f8e1e1a24470c35d039e0c4c15548df8802026a46ec9e7034e24a246cc9bd034e244a46bc97b034e2a6a45ec3871cfd19ae1b184ed0b9619ac38a8fa2915f14e477646a38c12176c14786a30c39225e25288d8910b1c6c385875f9dd625c22d6c1531e7a1d7c2d688850342225c47083631f5e3c2c78888df11ae0da42718571115e3d3c46c86171d1213b2442c63b0a52244c4bd8e091f5e3c2c78889790b3625bc1a9836909c6181c4948571115e3d3c25c837f043a185c24587091c6a22f23afcc0311b916b6284861902a63cf431d85291b5a126417d8fc709c622141b4831b1cca22f42d688df0ebe23622d6c383034204dc48989791252176c1b285ad1e952216457812d0b1222140d0897912e2171c78ec11f1a61221644288df1e3a23627e3cf391e793f160e886f29cc7181474c861c8c4304ec3108e63033d39662e38e589f870e1c4f44fc180d607a27dfc54f03b13cf679e81a1035a25d245ec8bd0342253a7dec1e30d4122be45781a11279290e304860715411a861bd83330d421a4c3408a429f77078c1314fb989f23b52150c2a103313ede14781cf0b8e1abc7dace8f054d3ece2cc8e089f633e8c74481989f5f13e47884fad86620a9a7d5c0d104f13ea61478301054d3e9e27284a50a39391e2808e469f4b073c1534fa38ae213cc30b4fa189e61b927cec3f9084908ae198822b054d3e662ce80d108813e4624e85c50c093e2e227849d08ed3d0628585268d4f0e643538e611e813d5e313846699b710047cc4cd583ca336a2f0c5e10bce15e62be85790a9128be03f8108940314147a0468b870a3352332c0d104e516b634886930e161c7430a861b0ade163c2d644fd8a02393a0a9c6650d1613f40a98a0111911a0e227849d0bb2119c341861c94033ca44af81a3107a3d5c5318a5b09e212bc52e844f093217147c28ecb14ca1c24387850f0daa189c7c58467145e0464090838d14020db414882c3057e154c2e685b70c660bc4179802d02fa041a7c2c50707061764706ce0d1d953d5e4af8f291f2229847c78a6507061424531836709ee184c3848e610c3a393c2eb85d9145e29740a3850b1ead0e5e27c8522872b02c47ce4359843e03442d2838f04f1054e0a981a512e217144bc4153834a1a2c79485bb06ea3e1424c84af12e625c41ac8395072e25dc4bc84ef0c261c3c01886050bae17742ec894f12f6143c31a81530a4d0d664bc835909de184c38a86ad1f3f0c5c1cc4f9d815600827c2c68b034a16ec7948f9d06ea143476d84c709c625e41ac86130e1239844bb8f8f12f6187472785d70bb23e144a74f9d8a1225ec7cdcf8f12ed3e66065809a9f2b14a4291850f0c7d366e1478d9a9f1b1b7c3138405880a11927bfc5d71efd3de673b861289fb1a2c27e8f289cdf0a3c391c5cb1ef113f634585bb1f1a069427e82fb1f2a0a34195828f127a1c8c26584cd09c625c44bc837b0b8a184c38487151cc21ab41cc8283125239bc1c7897b1f2f1424727472385f60cac4bb89790e463d2624c84af12e625c42ee85c51bc313bc3028de10c251c8e1bd8f8f1e92148c4bd871d0e46142c2ed86930d5a25cc1cc813b03fe0b7a7cacf8d09fa0bec0d28d9b12ee0dec7c7897b06b214242ed8e4f0e3a1c8c34986ad05b207fc1cc4d9b86f61264257897312e2141c09d85dd089e366a7c6c68b1f223e327c9c5c514b53e4652d85c514c53e363458665119213f47948f8d12be1bcc5314f8d8e121b547c58f910a123e327c8c7091cc2393c7c6cf8d14c93e3e31a85289f1b14a431a8a609f1712642578a5d14b6141c09d85dd1ce53de61b08f789f130dec2838f888d7701e435d4f89827617740cf82db1f0f1a4c3384f7b8ab607aa796c13b024233b2401c59b071e09d4033827889fb1a2c40184fd107a068c4af480389fa06940d7880289fb)) (q (ReplayFast.packedGroup 6 0x161a32ac193032a084410c820516a22e1c5b48ebd1e3e01345c58b4502b62e4c65980f10ca91f1e7958b9e8d73000c2a7854b0d710136028804f009a2e3c5b48f1f16891ae65a88b9f041e08440fc8b8715c62da409786b88f1308641088b8716b62d4232bc193032a195c01081c5038e1af65a881f916d11ae62fb8ba28caf2e4c58584df099a0ebc5c5842708221d8c65986b50d96104407a81a7089910b60d287c6841b064c0ca865680071e2435e8003171600f45718049009708445a840038d7a2c2c5cd8789082a012c11a8b51008a2ce401d8ae300460ee435a86b91d42196410680ed00ee000c79f420d808a2ce401d816715c5012e26684df076e10b435e8b0b173610543c4833b0696095c025803b008a2b8c1068219170d08361068b39057227ec4d6420d967227b45cf404b899a137c1db842d0d7a2c2c5cd84150f12008c19d834b04ae26cc571804b041a276c15d89c114162e7a106cae316a208345c349db882a04b40ab8177168a01340768655077126ce48a8039032e2ce240cc0f70822206235ec6bd06760d2c12b878913b62ee410b8af7007600e459f89b3099a137c2168b19179210444f249db809200f44db8b628d7b0cec1a582570f12276c10b8a0f0466137c26686bd08562bc420980f714191af650789e9099a137c01e842d007200ec119841513ca2ccc4e181f3166a156c35e4a0f95a600ec4f34a0d82122062505c5c5138927ee48a8121138127b623189c093d71bc475b83b893d3082c4f48049007a2b6a4f4cae900762d5a4f1c2e71dc1276e4ed89e30416085c56d49e393b6278c4f3c20b1609278e26684df0f1200f4216833b0696095c4ed89b3007a082c4f18b5693cb065c48a49db899a137c0ca81931d7a10b43c4803b06760d2c12b89db042e2b4a4edc23313b6278e20a85af1385276e10b8ae8936f082457b49b3936626dc58c49b3845e08cc5b1478986760d2c12b84df099a26cc5cd8b0b13b610ac5a882350f12104c5c949db86760d2c12b878a93a713544ddc3b108791e2e0c981950f1526ce4d9833b0696095c4dd84df099a10ac4e989d783fe2c1a4e9c193032a08cc3c489d308263af45ba81f300a51e2e0ed81c50a6600823c4c193032a1e243c5802093a7274c209840f161d274e58a8415176926fe10581ff169926ce19d834b04ae26ec0c9819516fa26cc01081c5137d26ce19d834b04ae26ec5be89b3137f07cc5b149bb89be064c2668195038e00841d78533085a26ec58c89bf03b62d8a4dfc3af177208bc3c58411179126ee26684df075e10b41058533075e26ec119878b082a076c5ab49bb83b62c123bfc193032a1dfc3be8020936f08c458249b38a66076a164c56100de0b222bbc5770af61522355c6930d5515ae307856b09c126ae1df83f492eb088c13c43db875e0ecc212432d8a7214b42e9424187b60faa11dc241065a08ea4afc5111e761112494c1b1034e20022ddc0cf07be10fa152c58b0b5d054e15285bb054a054c79448d986721a9a372c35704fe257a155ce8f055509ee289862e84ef09ec1a082768d4f03442ce827885a7139c78d86e482a70a940a986a7034a0b4c4db892909f229645318571014a1324262836311b21c4433e897113b63e64530497184fa257e10e823c92533b6c0d284af14b629745318f8514ca3c4453048d989ee0d8c0d28f930c251a9e15281530d4d221631a88578b361b4a426c5e91dd920f6061819e88b3116436f482f8c3a3a641878f708ebf17647c546d3871e18c2353c95f06ea1a9c369897b0a121d7c3848e610c3a175c2ec8973102f142c7ac475f92be25e448983570ebd1b4e4af897912260d5c3af895f06ea0c5c38a86ad0e1e00c4287895f12f2244c1ab8f9b073212bc13f897112e625dc4948f910b36175c76846a792be25e44898357129e0c143538f9712f63d247cd46a792be25e41ab88848d431c2c765464f8da6193c47045ad8a121a9a169c1a3034a20f2152c1530b5a0b4c1528369135618ec4d9831f12ea14a4417885705f612bc0bf88d90346205c3508faf109920be49e81a3105d25d617d8529095e06140c3817f0b12041c08480c30baa25d44dd8a0b142628344fd85c5027634fc60282091a9d26ee25781cf1ebe236469f8cf9024228e409d8a869367054c2d682a5135636b416949ab86d20b4c4df897714222a7418981cf0b8e26ac5458589024236546d38d1a93570da45088977063e0e7451f8529095e06140bf8a8b0b123cb454942a582a616b416982a5064226ac6d68fc31cfd26ae2d6815305a60a9419089ab0d1636b451f49ab84b616b40a982d3054a237419082cb1b5a3df47ea89be91bb0e2431c8fca90ab18ec2944679895e14a2152c1530b5a0b4c42a82a50c763994778868b1b5a0e9429482fb030a061c0bf836f095e041c08480c3013a17544ba89ab0cf223724d5c9d313ae235c4f24975936626ac4dd88d7851e3e2233cc21d0be209f433c8a15141a27ec2ec813b1aa119e61b181cf16a633cc11b81210cf238d451c42a585a626fc4bb8da914220d8c0e782a50c722a7c284868b1eb90a965ff8e650a5228fc4f484af06f6078c1478a8b1526048409d82a505ae1a3c342485591ae21544bb48d791ae3a0c2d6815305a618ec5ff8529095e17c442b85891475237649e88d99b36253a46bc5ad02a6) (ReplayFast.packedGroup 6 0x274a37bc06f0ded077e02481de947f3eb411b4a3d8706187251dc5051ca928e6287838d0c5d284e7728426941f190c45649fb893639ca4f6c27504f202547a849db86b63baa197c32f088111fe23f84288f13129452d432f8bea01a421d42df871e166c31642dd85be0cbc16e472f807e3bec6cc404d8326065402646c3890217c224ac54b09291ae60d081ad1015196603281548b0f019406b44d5816a160a106c06913b5056e00a8c9681db069c441404d838a0104010404b8a9a010c21083ca8007000c012c04d0e5e012c32a802300de0134025865500461cbc03380248097085c0254025809a137c26a80250889013610686b915c619542c340258e5e156c4f68b5d042e27b45a28b8f009a08445a883d10a9e1954361802301da2c2c32c8005004a01dc3c4815b167127b610c8217170d19560208654875b011c1d649e393c608141088b4c93c72b7c0fc8ada8f8f051c0c6417582ea021a32bc07f004108364f6820c8cab153c12681da841b008c01b87c70326065410689fb004108361a1820d06760e7c26f84d50762278c32b86548d7b1af4505c1a503661dba35ec75b034e1f2232bca0b0879083632b89ed0d7a054c0e38193032a0214041820d00423bdc18f865513c7068c0d7875a82ff06c40bf46bd93da283c1d889e30d79283e4f68193032a283c75e86bc941f195c0c38a0d87d6054a4ddc9bb16c1282e08080228f8f09343e340b79bfa02da32bc657000a00dc01140b7816e1f9a049c193032a024a4ddc1f916f1195e4f689bb010e008c08086bd09be064c26a8195038e195a4fdc1c70d7927b626f84d518f11af64df86bc9377137c26a854f03b609344dd49e7972607fc5ba49bb98f2008a4dbc55317b91f561a5833b032a02ec05e804104a5000e26f84d5136e10f44dd800316321f5402183af0326065403183e5004214d41e449d3832606540e3806f00411f563ea84cd09be10940018b1913a626ee4dd8af693a70d2c19d8195006e094c05f49bb8faa2d8c1048b9a9367094c4d949b797361f545b1800316320d2c19d8253136604044db49b389be13340ca80bd0172010c21247d580062c6426f8193099a065402087d516fa26cc75e84251a162e6c4e981011375274e0018b19032a010426f8193136607144e98020936726cc26f84d5087a2e6c02e8af70faa07f45be49bb83fa2bda4d9c06315ee26ec3eac4df09aa2cc40018b190082071426f819309aa065401083b1087a000c58c81950082137c0c981c500420ec426a802d0875000e04e80031656279c3ea89b315ed279e5be806700451f560018b2b013a1f524f1c193032a278a001c4df013a279c57b84d5018610f4031800293cf030c26f809d09aa26ec5e0802293af011c09849bb96fa26ce0fe8b9a8fab0174001417f8faa05fa494c4f706ce185240cc13b0bbe2d2239fc1a10e7d1b4603786d08fab06940d9880a8e5f081410b8b688d73008c35c8ad500ce2b7c0ff8ae28d73008c35c8aed00da066c56c46b9879a030c65e40ed80461ae458580ed01ba2b8c02e8b248d7303e407980e715a6017458046558e4e0694397417f92522112049c5330a6a0082011c6550faa008c0bf8093042a2ea477c83a7179e17dc5e54093804620640bf402393ce1f54011855b03da096c0bf89b301ee163c32a81c713ae07844dd8bb10d72015404949bb832a064c3ea81c7137600840bf8023005a26cc07b84df099a19544eb84270822041439849bb82fe1f5432a81c713ae26cc07b8c711375279e0bf87d50caa071c4eb8023005a26cc0c981950762008401d8039137632cc35a8ea104162c7c7538b32937700ec4f649b382fe1f54011802d0caa071c26f819309aa06544f3803b0caf26ec01040238caa1f540e3817f0326065401186570762008401d88198416014a011c6550faa071c26f819309aa0654011803b1365008e0bf86550faa008c26f84cd038e275c213834b06760d0c12886570da209e44f389ed01a220624f6c20b16ad26ce010822f876210ea011c2290f8e008c11747c780761e2a011c1c713ae26cc0c981950f8e27b41d880210046279c07b8cf6845f2c541178052936726cc58749ed89be135426684db162608bc76747d58faa26fc0bf49d7832606541d7803d004126ce1178b568fab26cc0ca81931d7a137c26684270caa05fc3ea89d693d31d1c0d0876e8fab06540c981c50076008475e87d503fe2dba3eac0f708221cc43b187d5010a27960d0874293c7071401d802093b70d2c1a1819501ae10dc13a49b396ea07fc0bf49ad8e9e068439c47c7879a195a35ccbbb165200b45b7465d9372069c48840938126197232ac17f042e195235bc3ef02a519560bf865515d22b4c6ce8af08caf137c26a843a8cab05fc0c981951d7a161e1058ada875b064c095417f82fe000c2fc8ba30bfe1f1a0bfcb0b172e195c2c38b8f02fe2b8c01e803b17162d4410781f9170e2da45c98187025e32cc4f18ba30d622d146878059075905fe0118211043208140288b51170e2da40228ef916722e8c32a815702fe2d1407686b707591956028802301da278c5a283ad02b61ada2c3c65700462c2c2c38ae3042219545a880451671161e35c8657172e000c26f834b067613541a184cd007a00ec1f3825116a2083c0fc8b8716d2061c2b0808f03da3c343538441084e)))) (q (q (ReplayFast.packedGroup 6 0x2f3e6b58c2503f208445e74d6b8432080c5e74c25981e08146b54c15982a07e41088c24982b30541028d728bcf166428a8b2b071a0f842f38632983b3f546e0821918393f56102820318553f4e25084a514d53f362bd85ae9f970f8429c84569f8f08343834fa385263e8a7e1c5c51f89121e24387069f47049408b48598ffe16ac3fd48139026216254ece7d153a0d424d3c1910312120c25a485990b2269c144882490270a2c4094f9b8a7214b42e64ae3838a072c2a3853515c53d860e285470a6a2dba11ec5710479304e2548c128be72dd42f9843a954f0de47b047e989d2139c2728aa68267145c09981ad0fd130a60ed8b6e9827129446547e983661fa2222c4d7088916de16185b715b52da625288ee90270a0c143881295b730a456d48ad84fa16aa42cc28504fa205234ac5070276067a2d6c3770b59174e2a285330ba512fe511899b1f4622b44fa851518260dfc1c4862f0bae163c25f8a4f16d20bf41478f610d2a1a041328f771399099613e8264897f3e8c45689f51f360c7c5ff836b1596171c27b83131e7e273413e821d10b22ab425f8fbf814a08f242ccfb710b111de23b86ae9f473e8c5114265843a09927d1cfa3159a266c5278d3f15953ede6cf8fbf0baa10a27d1cfa31f6b0c7c0484fb38342227a7d6c3850749079e0f385a304ed1fc640581a10fe13e8e4cd8f9b834224027c9ce870c293bee1a882e104e53b962c486591c1d3b4e2a985ce8cb319647728a248cb3171c769415b9df6056c2a44011802219625b4cb6913e93e2620d8be901e630b27c3c1a313253df61c48f769ee300ec0434011802e004406b415b82b6006c06b4f6f886e0faa369c5130da53db609a819e9ebf068c4cf4e2986be13c47144f5d9d9e3e827acc1af0346259a736ce6d04d13d460d189309e9f0c840484a9585fa0e0454a4f49840a372a747c11b1d1d3cfe0e789cc9e7b3d0c4e4407187be01c279dc453022e0d2427040a98aba02a2796c4d9022d3ca61bd838314a52cd627986ae85ff0a3c17f8b348c2f0d8430b42a38cf61a741518238897f2b2c25f89cc9e4f04542704f0d8a9e160a77dc0190026035a776c5dd093a181271ac3791c693b962e48abc9da7171450c45bf8b7e114c14e4ecf9d0e3e5a75ec28f054d3abe22a85c0988b336470080e318893a9e306829b06a13a8600b800901753a661ea83f29d1f047c4c54e8d806e02ea741c52d0b4d26f614b82f2866726f41994e738a0e2b1a72ac33705e5391e0f080c304e538962a7803b03b937863848e789b533a1c50042a982420aa26cdc59d0b611c8e27b81210e4536662eb84909a9f07ac7bd86329a7f13dc7878f969a77012469d4303860627f41868a3286070bf41818a049a17010401f82be972f342c5cb8a529a17176c2ee8ac699ef176c74d4cd5858601141604cc987ae0fba544cc8100760afa46dc8db094e2a2225fc571155911de25f847696530f542888b288e073f1c13b46998d321c0a46fc22311bd32be0e481c704e92f2606a8bc8995b144c3194c979f0e0b5a640c2bf1852076a63cced3047d167e2cf85a30a912f2613b897503ca008254cc60d15312e1e5e4827881c3156c77b40db81c22e1c06d80e519012ade2538ab698d316dc74585cc88eb36dc23a4c518e123baa614c2bf0aa60b0a11ec365047a3b4c30b4beb86ca3baa5e5c389179508de10e823697bb0e2431b8fca95db1774227849d027611da2d5c1e315d9152e2a585aa979f307c1078c0a979718dc31845f58bea001468a4bb5976a08141088d689793168c77b82729783050c66a4bbb8bb618125dccc371b9607dc6c44bb5981a07e460e4bb18bb638425d4c3d7087d2e8e1fc8b749737082c60d4b978bb2292a5c9cc2903fe30da5c7c29105dd2e2e01b8086970f2fac62880f119912b9e5be821515cd2df65728219171103865f58be701c230b25bcc1e3061237025bac3d50a2210ea1a3c34704a12dbe2e682c687f714441fd4b6983c6293a5b1c05d195d2d8622b84e096af0e045004b538aae22bc2f74aed86122bb25a6cf7b03d618b2331c6cf0cc52d260308b58968b09e4139855b167f018477b416580c2059259ac13705b52cce2cc85b2966307842eb813505f12cae288838d0bd22c52592cf7b1649257e035895e965336cc2474b25878e3f2421f4b1f868e0b1a58cc35b0c252c562cc86328b4316847684b138afe04f21fdc3fb091d2c3e1ea83ec8c6316643184b0b826a0622583c57f04a52c161ea843e9603072c54e46318a2a18c206ac0d51e4d2bde258818e95e317142538de095db331c7e48dc095d30cc41314ae38b9a0b0256fc4fb09c12b6e2e682c295b3154c2e64ad5824a0082569c2950b812a8616082c3008a076a54fc4f309ee260254ec29300410fee26b843a844f0fec1fe82268be715742f94a9b80860fd2112ce7d044a0d422f0c5990a2a0e342f0863295330a541a84a978a6214b42f9422f876608ba549c04307952a2e0f18dca950f01840f44a659dd623c2530c2ad06a11b9633e86e48b27164c2ca854894bb14442204a5b81d63aba115c35d0455284e1fc8a1293f713fc4fd46b983521ae2426c38d109911be037846e947b142451e4a3b86fa28ea52cc4f91e6905fe28b817e806b00d41dc43bb80660eea521c3651f45290663485f70bf617e471249d38762) (q (ReplayFast.packedGroup 6 0x14fc2bc87e7875e0ec41f7478b953214441178a9d0af20f74312456d834e30ba156c3ff0636011c08380d11f92032c067810907360da404c89a70b5e15b43f382ad1b3e01043c58351017e132c7ce47e793c61f9a4d3c56f1a66000c3f3c657035a069c43d827d10f91b0604c80ec87ff013c28b83ff0c811ae60d381ad0e6d106e2e28dd087ff011c20d80d11b560ffa2b1c5111c0510d621a80be899f0d943094435802e04aa04cc04f0a2e133c04c8435083510867d089108837041c02343b5801e001405f4099809e145c04c8640857f049420d41798d822ed204cc04706d20c840848dab020e02540678099032205e4571856315a902661b4804702120c841cf833f1a16041c0678341012a36ac28b82bf07f23d1c57180990a2212c4117843b15aa269a04cc4b50b5e10841f7809907622b5215fc369008e0424190839f067e342c08380cf012a02fc57185af049a15f43f382bf0b9a151456a40e38ece17143bb404785ee013c28b86410642011c2ce8dab1ef60832023c0e3076a011c28b8ee9087d038e0278517099e013c28b8641008e179c21f86d10419037e06d80e301be03ac5f444cf86421902200c511091d03de07e80f717c90ed617b86b903220494093818f008e013c200859d02fe0da43458ae3099e26ac2888145076a36c421e49ab831e05e4035820c899f0f1c106440185ee1ae40c88125024e063c023843f076201b40bf83690d162b8c2008178888b133c22248ad8ac21522200c0210802297242cc52d07c11f9e19f833505811bd6088812a8d83014c0f98209184510d6016820c854b071421a40478d72011c1528dab056a083235cc2a506420bda32bcbb50566191e572820516d512262448b7c8c4b134c26e843a8bcf0da467245638a2208ba29fc3d70ac5122610b8ae6876b0ed42a2853b0bde1232023c04702a511061da85450a7617bc24b44358392094a218c54f0b15106e229844087ff3f24106c20d18390f060a38b8e840330b41008dc285ef145c1e042958bba358a099c385070e0f1a023c133008e0a541f785af05ee3a921e0c1bb0d72069c3f3432f8bb62552152c04f0a2e190214ac0470266013c28b83ef07e6367c32085af0a9a36ac1e583f916ea12dc1908e7f070e3f245e74099990206241498154808f04cc002804706da074c1f7804301320942023c51702660fbc1f983bf0782011c024817f054a14fc1ff85cd16ea0b1419084b6826704cc21a8431018605fc1b483210d1639fc1c3832f052a0b1e7c4841b01ea03fc5f342959e0a08340d38858841b085c0ff8215183d04ce1ea83d7086a10c41d8851702660da46d58ee91e0a083414a85af07ea15345af83cb058e0bdc0ed86c10256044400e8fc70c1a15da163c29309110a560998dab1e0a083428b8ee906d20f541eb843508620ec42d7829507ea26ac2a68047009213ec32382c6852b002c0048295091215dc27d4565881e3bd2244c349052a2d82243cd0b017d02ce059802088830a4c69e441f82a2045a1d4c007000a035a027cb690a2a16641d486f5019e0fe421d804f0bce3e6406580c3045e18dc20f81010b5e15fc2bd8419084e131c22081b3034e24444a688ad124d11067898441084706cc0d38758883f2da428a859907521bd406783f90876013c7cc8ea7045e18dc3058517021202d42d7856f0846000c31286570e0e18cc19f833509123092027c5150b320ea437a8b6907f210ec23786371f9a03b40428109016602d40ed804f179d05e60c8818f024a0552027c04f0b322da41d48fcd0c6e14541fc843b0dea03b40428109016a02cc06580cf045e182c2d7856f08461084001848707ea1c1c3198185067e0cd47b08c2908aa0082027c59916d20ea47e686190c6e036428a83f908761bd41ea846f01da021408480b50166076c0ab80cb019e3e64117860b05220e343198e9d063a15945c7813f15420084162833b02f21c1c211841f1ae2013c0d9878504fa1e5a58fc4e909d613944c746c1858e16e46144441864e05ec03f8d38875316645b48ef30a2a0ea4220840109ae10fc1178eff00c616bc65c807f1f960db40828655163e0cfc3608ae30be60afa360c17b1e263d843604fcb80fe02fc0824eff8752041c5b44ef396d20ea431b80ed1daf02140834ad5807e2b52753c5e7078d30961f08fcb0a7214b4004811118512a4e0d981a712c1195e2188a9287530ea40a944898ade000c07680cb019e1c1c229848908a2195c76b80ed05820b1c0c08ea68caf071432b8c249d4f06cc3c48c14963f15bc001860b06da2c7c08480b1048e2a7258fc07f163d189630585e7090d0ea6753856f000618dc5b480ed01a2030c28b84fb0b3214543058085021218941f784310da20f5438385650c660dbc1c681b30a06069c4b1894d12ca1a541d48aec9d4f16642d74e0586da3bca701ceff087537c62a38041017e00841b682431d4d35c60d98fd2985f06b439a40ed836606b40764b1f8c1618cc73e8a9d1e5617cc58f4a9388f612d2243c7070aba121c6b846258a9a2a4a2f9c03915aa02322c8c293058d15962cc85150c4a16f42f98457063a04fc5c7404f9c0a380c6e28df1185e1594014804f0b2201da530c4a914c13f5642085c5109135ae031803b01152da631b817e94c312845b442b38566298269ccd39004130960c582b7031d) (ReplayFast.packedGroup 6 0x10c62e48d2a88330e1c32d43db8b3217ba1e0c6b913d10e661b58f0a869f33dc72742e389f20f6a117c50d045d0b2628684e0857b0c741e0427986d20e92130c0371535097e0d68259834e223a101c983034a29a20bac2e31e8904be2b3856904f102a6105820f1bd101262b38e830b0500ce024802f13a60b22017c033005e15541d7860f0c1a106438b802f0aaa00cc20c8625005e1554019841d15be00bc2aa80a904b2097c15e804516c102a6269802f0aaa00cc20c841d09b227ac2ab848d189202a46cf83af0c1a07140ba83a70406164c0974259805e155430684610b9a0962101cb8904062daa12fcb3b03fe2cda12ccba103fe2e0a0bac5ff17b62e842bf812f957207fc2368b72806700cc0ba8a5d005e34ec01981c50aaa22b40974033805e34ec24482b902ea00cc5774175879a183c01783af0c1a155438b8ae704c200ba054c02f13d6155426e84d3038a02a412c8ae504be10ec2ad817484b300bc6cf856f069a0cf412b834f04b200bc4f584dd09a610f42d1805d16410d3e0178d9f0ade0d3419e82570c4a09660178d9f07ca35ac05a82588153054c0548073005e27ac1eb83f2815300bc4f580a90ab6098669d812f80e60d341a783450912085c32b40a9805e054c1f18624805f0714054812f115a154c782802f00e6085c5d0848905d219da097c02f040a2d6a017c02f015304bc5c880a916fa1892054c1ff16e500be0e2802f01522be42a7825f915a2b9a0bac1ff15c102a613083b116be18340e28ad9015217fc2fc8bdb17c62efc218855d0af102a61d8860f09ba0d3c26984cb038a2f4c5eb854f0bee02a45ec402f805e097c0ba8bbd04c20714306860f076215642a48553154105d601d834506920e6478281750893018c1f381ef011a3b8c0c382f282eb07141cc88ad0aa605d45d08be1005a07144568553165e08540cd8baf1e3e2d1a0bac3990892103c2b78b5f08ba16bc0ba8bd488bb19d4231845d167a15cc0c082b7025919d6368859d154915ce5cc821517590e66224840f00760ec45af860f0c1a07141cc85590a92154c2b98b830cea17fc5bd46759706018c1f38f1515062cda2b9c06303fe080c5d08b890bfe32a45cc439996fe07fc5ce426187ce054a12fc02f0762183c30681c515f615642a4855300672bf42fb85ff15fe2b5457a402f805e2b94224802f15d6103c2c7856f16be0d341a2825f0b5e27c41308275091201a477c8a9f15da2bfa017c4490b1e15bc5af803b0ae616bc33a840f005e2a141f382610d6a00cc58b85530bfe2c6a130c58f069a0d1413c86d113e209841cc46758b1e0d341a286750d6a09e436881ff16e119d62b7834d067a095c58884130466270a2b9c44916be15cc2a9858f0ade2e342d78ba1081e2a141f38175173115ce224858f0ade0ec45af860f0c1a07142a48b8d0b5e103c1eb8a84806704bc0e286750076076c11484d307620714265860f09ba0d3c05480630892103c2b986f11d6e32cc7818b1d006617e43dd8b0307ce3c520bac45d1549017e02f817484bf096c12f86d115c1297610b8b908ceb2c8c54c4449825e2f14224812f178a0ec430784dd069e134c26581c50aa602a454f8a5c8863183c2184449979a17dc2ff8bd115aa2f1a097c44916122f345ca8217042a07fc5798bab16ee04bc33a4b09972a085c10a8af3074e2eaa35ac1011a2911265db8b69089210445864449976e2da41e68ba7161232cc35a86cb01ea1122586c3cd09ba134c21e8b09879a00b45848041164e2dac10b821515c22c345b64b2780820f3410281ff04062b945c48b0d80ba04045d98f7096132c340ff8b0887330e645934b7d89ba134c5be4bbf8c1e3c325dbc3cd0c492e9e26e8e5096d32e3410a821703fe2e9c5758b7100c23be45b44bb38116061c1f54b8580aa0f425bec02d08792da65918bc28e2f1c5c3124b618bfe180c5d7446d88da2e125adc21716d501160228b5a8f7717dc3dd8bd696bf137426584270caa10923f8c1bb05ee1fc2591c5fb0bee2e9c54f8bbe95db17dc57e4ae795c207fc5724adf973207fc5bd48ad8c1e18341d888ac95b3183456c4ad58c1a182c2ae84810bd92a865df85ff176d2a7e30682b91da52a6630784dd069e134c2658bc317660ec405447bb8c1a17323dac7bb0bb21ed252ecbd10bf62eaa422c17f1eb221140d2880a8df303b437c81ab0342259a4f5c60f0c1a07141d785550a910e660ff8b22805f105401789eb1e2d0c36186839894b73cfc5114a3f91d22284052888e93db01840f649e783a22c624d5c36b0d1518b61c7862c934f073c02945ad861e16b246fc383140120be7a185cb1e951e2e1c1819e88f3176423c46c18a0e2bb2351c05514b51a561bd86948d0713a454f40d381a6237a2b6c29b1d5d14fe1a580030ade0cec12b44bb8a12369221cccaf13d90ffe1ae8a3e855b1414341424786fa1a8a0eac065194902661bb882e808f1b041ff8099008e0da418d839b0212041c06880cf01963f2415680b5016210e428d856d0d72279c12381d502f1091e2d782470f16298221cc2ad07fe0c6c023810701a23f24084839b06d2026402785170ada02c405a80cb019e12ec2d48433086e10e40a983f307de0ebc1ca819303aa094c1a684b708a62b7a0eac1d51be2164a25dc5af0ade09341238003182a2a643c585f10976))) (q (q (ReplayFast.packedGroup 6 0x71c0e281c30c4a10e408d8728885b071c0e281cf0c49056e0018e7d06d2056c2c2839d085a1cf43bb878f0a6a071c005801d0a8e173c2e38787010a04a41a6878d9a0a07fc689477b83fe35ca395c1c7038a1cac6c241c3838e07140e14777839e1d060e381c50e811cf61b48729010a1e92394c3690ea6068439e442d885a1ca2395c1ff1ae910b639585350a8e07142e781cf085a36fa2c2c1c7038a029a0adc00b0032036405c877b0eee002c00c80d90172150c29a858502b603d40e38dc3038a07e4029415b81b2150c29e8535038e07242a38d030f1a09d40ad478d8b5232223bdc00b0032036405c80f301fe071c0ff8c768eef321407a8dfe8ee7171c3ba476f8016004c00c80b9004500960e481cb06d60a9401283508e671eac2e387e2885b1ccc2e3872a8847108c216876c8ec308240f98c2682df1d840b5816f02e22fd23b0c761187605a45fb476182da059c68b472d9c5e1d8207bc0f7034a06bc39240f78eb2068c39640ef81ee03bc3d640f78b8e03da3a5c7810b8e1e3a21cc73d0b8e1d2a1a6c7810e72046c3a740f78b921f72077c5c50f4d037e2cd863281b7036c06f80f717da03bc62940d78146028449040bb805e0d3406b82510b5210e2007c00f000a02ea3b5c51107aa163234fc13b060217741bd8e6a8b5b181c277869e86ab0d542d6476784fe09a23b1c4050dbd1d6e1ea84008eaf143c31c83890c5d0b462e3830f13cd092e122824b06a10b3616882cd1b910b3e6a882cf1a891d26041807d00411d1e6d98ed88e87111c36383d0801b025401f800c8e6313e42934143827e050c059400d801a368a376c00d16011ba60068a9c8be700342f946b9801a2f222cfc00d0b3d164e006859281ab003406a4225801a08922f0c00d0bc110e600684388af300342bc4577801a15da1cac00d07291ad60068cf08a9300342a44021801a0082325cea9170918c66d489da8bef113c2c5c4ef105d15665ac82f303d115567438a3c8a8b28a44d88571142d15061d78fb3123514ee017820b042e2b72299c1ff005e082c5a744e1806e0232269c1f304122b82236c389195911061b380a51f61109e1d8865d034a246a11dc1cf047502ce00680ad0165093e1278bf502b23002026c00d009a008a1d9c0091db90ec60d381b312210ebe0d381ad10f50b8e18e8d928133176404c42778b8a13bc156426b86ce06620dac385036908be18d8ec4836b0c6c37640a7814e082c107874682eb1abc2508f1a8263034413b400d801a054a071c26b02e9003607183b1001a04c41d786b50d71038e325800d801a08ba06bc34d0dd1007e05a842680373a1c7d0401589de113c08f882e801b18c4098800d09f217dc17185a91da9003627080d70ec617dc31881310c7611b42c783b1003e0054006801b01c6134c26281b5017e3ddc7be83850fb20ecc3d980c30c4211043eb41b58bee18c4098863b012211b4084818713c9038e27080d70e62006c00680bb0ec617dc31881310c7611b404882c7030e06d43a140d781c613842a08533002a006c2fb86310262138431d8f5b0766035c08083b1075e1ada299c015003617dc31881310c763d6c7bb853b1efa0ecc06b80d9070a3ab41a0809106d611b4299801f001a0ebc1288109074e01140c3808d029a12b42c5854518ae32442aa8ca08a8b15140cb8d008a8b065c29d85450bde339c2ac8d268b1718c41d883af0b1610443a48ebf1c591d261d78dd68b1731ec29d85450bde18c41d88ebf18be326c2acc2d50f69150627085410a66162c2fb8631026218ec2da44d38bee18c40988f3909c1038e26985f70c6204c4270863b0a6615141d785cd01c6395c71c840f1c95134e2fb86310262138431d846d0b1e150429983b1003e00542c586f11eee0e1428683b30186134c220c4af029a1102270c5f70b3215643ad8631026211b43e984e1095e1f143e08f850f9d0ece1d883b30e0915663a4858f0ab21c2473081a51d121dea2acc1a50ab11d262cc85f68e8f07e46e0426f86d609ba393c31f18dd18c635c81530e4e18c23a2c1cf1b7d0e861b483a08e83362439bc1ff1af11c5e7c98e888bef11b42fb87170ee606843a44727810a1f9a38bc4b302a51bc61b58ef08bef17dc09846e9805e094a137c41904de31ba35ec02f069a0cf4129464b826218c60d381b10e4d17de0d387728ba7013c31845598eee276c3b344f19b7e383c0f98de48263282c3e481310edd106e27883c18b9239d2098c3c1003e0034098841b07821ea42ac853b0a66005400681dd03da17dc2e98d131a0a07cc67c45f78b921f6a20dc533001a0f040ee87a906be15643ef84f70b8e39e438787130d12193447081990f1a027432543c187820da434580150a7622f40f6879906421f6c1b485330f6e0c240f185f70fbe3a7420d45f78612374c2ed87e107120e7a2acc5f70ab21dba1d0c31b074115761b4855c8bef17dc35e46b5810a0fba33bc5c50ae519d618481e31ba5196e2ec86579d0a28f2312cd851aea07f460b45f78ede04643ed81210f520c841b4854515b60cfc1cf457386b63de22b4c3611cee3d0a2b3c08503211576148831b058515663ed811d0e8d1556231876703421d122a9c6e90a391386270874103421d6a270c1ab034a1cda269c77b0ed618843ab44899d0e276a236c3b1075e283222ec50b091d) (ReplayFast.packedGroup 6 0x92376c13d0f9a14d42a385cf0dda071c0e28d8503f2371a012c53307360092211c63508451cb6143800a8e4b14a476a83e71ce1099e1c082668ddb171c3d145d18626174235cc3651f4215c479246b589d23c6c7a14669862e19da315cebb11bd18962598eda8c270c4c6ca4573861e15ca305cf7b03d618aa0e9c1d30dd9150e0e2802104461ad46c581ec89ab0a5c7e7447989d2171c0e886ae88830c7c2f842e785ce0b8408b442d83260e5429f441b9a7610a2054c0a900a50bfe282847881ef0e2c07b424b805e092a16ac4f508810b3e090841a80bf00e402f40df871e037a117c385045d0b16284878a8567071c45642a9805e2d3a152c02f16cd0a8e0178adc839300bc5aa415b86ba0a8a094c38b1df503de65786b881df0d9c15440bb805e0aca00ec1b11eb1004e1bd82fe801704a400981c7039203dc005833506d63e040ad400b854a15bc005815b01de13c409e87590f9a1f4449482cf0aa9002e005801d058a39941c380bb08590b163a882c503421cea162c2a50ade000c2a1879f0ea21e7434582d50f2a34fc3c940f78252004c30584d501ee0b143cd460b838e072419a836b02b609cc06880f682b704f43cb4129802604a40ad8422839702d4589415b8026056c094813d0a5213c425987bc82b704a40e481c509e2108c0ad8635027a1f443ac87cd0a12072c38d870b125239e42b786690f45072e1c0861d16ae393c2eb87c3102e1ec20adc13d0f9504a61b582a50ade000c29981c70392072c0e2812902b60d422a1c1c90396182c1c483508027004c3c281a50e9d13562a185350392071412884d5054913c609e84f08b9b12cc2944533838e1d0410581f91b9513c639f8758804b009400940ef838e0724077442d870e0092212c3d50e8d0d362568eda859f071c0e585d70bb617643d887c3028e0e2c17c42cd83f23082077c38f01dd0b161c3812b004904f60d2813d03561cd2118c50f110904f609e875506e21dd429a81c70a8e071418282310eca173427785c51ba236540f9857284631dd409e8755060a08c43b485dd0eca0a2e27785c5093a279a118c23103661db2118c775095e08c4279872c846304f43aa83050eea0dc429a8547046217340e381cb038a1d942e28573050e07dc3a781811e1108c609e8393064504f63ba8535038e07242a381c504621da40a38375059a173c3a9830f0ee60b142b9828705060a2c21681f70e9e1d443928771071609cc13a81010b5204f2166c1c7063a2e3c19a8ae284631dd41ad85350a8e0dd4118831d0b9e1d4c3b981b30eda0b3430987091cc210b43b88a010c6a1de2166c775058b13bc3b2423186ea1dd429a81c70a8e071411885cf0ea60c3c3b98dd11b2a1d9418781f30ad108c63ba85350a8e07143b285cd09de113c4ed85c5093a0b1438781191ead0536256852881df166c13a40198a02187a009c23101de00641c3838507120cd429e8013003a151c2f782cf0f221e7c13e82cd029a0b561908ae2859b071c1668321069a1d32167c54700320e241c2853d0bde08c40778387002600741678321029a0b540e381c50bb6109439d8137087335040f98d4a884b071c13e81e30e7204dc6a542d58bb60b521a6c1e3026e351216ac1c71b9235440f181370e750b3e2a3801907120e1429e85ef04620d3421242cd88720b341678d4c859b0b541668dc0887337bc1668d50884b176c1848dee869b00642a38389070a14f42f78231038e07142ed83091ba607cc6cb423180320e143c18385070e1e5413e8231038e07140ad8d8884630e141c3879504fa07e40e381c51b96056e1cd80a681df00641c383850a6a151c0e280ef0b9e056c3c187a10f2a070e13e81cf1b09056e00c83870712070c3d7815b0f21070e29a85470b9e00641c483850a7a17bc0778387038a070c3be8793039e176c6de41c38a6a151c2e781c703c6176c6f1415b8f3e071c0e2827d03c6073c6b44019803204ae0e381c502522d540fc8b6a8253071c29940198b0a00641b4839d0462056c07785350a8e173c2b785b50f56073c39540198b0a070c0ad856f0a6a002c0e48013039600641a884cd09be008c3b780bf084a04ac0948085079104a629a85470b9e15bc26f8013004613340058019017e10941a681290872071c0058013038a02341f489bf137605ac59c412b8a6a002c00e854703960714190812b16dd08c62c28231064226b2118c585038614d40e3800b0392004c2a381cb04620d44011876f0b9e0404139877f0e962e7c5c0825d165904a6005801d030204a2216c1c7038a13c2118c39d0a6a071c2a381c50b9e1d2c27841c382b6070c3128369085a071c0e2874b177208c460d81fd1af118960e183a4869b00740058129038a2e7c5a08b6504620d320e1c1c9039618941a881c5038e278a0adc0031cfa056c0e18625873a16120e1c369038e071404881c3063e1ccc3c0862504162ee2312c7a10a7a071c0e48547038a189413e87ab0f2609d42cd82170f5e17bc39e473381220c7c216874b039e14f40e381c90a8e07142e387b90c4a09f4399879d04ea166c10b85ef0fca1cf62ed8c188c4b071c0e28bb8885b14d42a385cf038e07140fbc6250ec2371c0fb8c3283870da429a85470b9e070c3a9874f0ee610b20e1c1c7038a070c394c20b1769070e1b485350a8e173c00e800b0252)) (q (ReplayFast.packedGroup 6 0x1ec446042398b8e290c387868906ca08e419886e186263e9216fc3850c6e166c37082de8473290c388867d06ca15c411c448989123e5a20fc891110222241a7c5c5069d095e1288109020a095c66d803b00ba36ec0228021095a107a003c1050f46041c1da80070e4a02323d9c4ad0c3d1ec67ae89048f5f171c1898dec84df09bc71547ad8e163bac47142659e9a09923d5c5dd08f110d601f8434846f09f411b46e19cca024419c82e904e9174e3848f8d0e1d03de2ce80f6880b101437041e5871a174a094c36b043e09cc09481e5001516161c685848f4f033c3d347a989161cf43214239839e08e2280c25f0a020bda3d3c07b020d08ee144823a8b2f165c2d945018a021386068859d020e04143d385bb09c11e9e0688b048f4b03442ce87028ec3144c3b047a3820a041c01b80be8f430e1c3cfc21f0d4d140607685010f3b2f2c12f426586f209923cdc3650e8109960f182648a0306b428081a7110d14062808cfa8f33069c43f44d78a220f545ba8b051c4e135a280c1ad0a0115ae0d388928a0315ac28b854109f6069c4488fa10ae21c24001866d1cc2224c28083810a22054c7448a3d0b1e175c3c78b7509ae2c122d5c39d06a115ae0d6856b034e140c448888911261d1c440459386121cd22b5c1ad01da0dac28b83851b560e7c17d84fb0e4e069c281837f1122222443f8893094a3d0c23c87090bae14440a9866d1cc23a242c7878f0b762dd4582800b09af135c0618f6d0ef10c1e18387348a6f0d9c29b455791423e8448340d781ae20440528822895312a444b453f83263cea053c54f014d127e1c28592802b127c00a408987ca0222216c05d08591356637821f070e14fc1b584d484b7096c2d54425960a15ac2ab84248f2f17144b14421884225aa3b3c3570ecd1ce61ad87388af3000c2bc853e8c17144c245860a8f2b08446c4456b87aa32f41ea8511160a08046d9856a88a31624228453b8a762b923c1c3d50f051dd630687748f0f1dcc3ad478389620fca3aac3850ea903ae622878701fa03ac5f745798ade1f5226ac0bb04a113162628eee842714c4745420187aa39c20a4c14909a907e62bc8d8303f237120fdc7830402084c0fd47939b9607e46c44791807a06fa29bc361128d136e296853689b3136c26c412f870e087c1b58e7b04ae04bc2c145a780ea169a2dfc4e909ce23aa1e3c595038d07a61e38fc91ef607a40f5895e8b4f2ed410581ff181507ee0fd8c228ad715ac2d3425784ae153c12844d989b216fc1a8478f89ba2dd40a9475b89621d6a120c241038d12062888cdd0b3212047994395872a0f7479943fb87aa0fea39ec5130e791e2e27584e512c51e1e7008ccd01ca30da3c2ca1512f604845474783987237340fe8de88f031664713477f8296052401045399d5628242e28a02853b0a7429c8ef68efb131c6c8470785220be2233c5c508cd1706383840088a311442e047798e0e125a171c14705c51dce0a287728e4f06c428b8845034e1c9c1cc880c8e4f069c0d88517108a1fc44088779117a1c9c3fe87ff0a92203a3bcc1a70362203c0d381b10ff6204428b88450fe20dac34587ff09fa176c38d871d0e161a4c3bc832b0ef70c2455347799dd6201a3bbc2fd051e078c16b446d9ef607ac2364775838e1af23b9c14100411dc62e484fd0bb60c0474d476f94c22adc47c476d94f2176c51847699592176c52647658a6233d2391c28f0e451d363a681a303b11d363a687510eca1da425989728ed321544ca47658ed21d940ec4769835e07623b2c1a312c91d360ec874d1f0d1d8631b88568eb30e3c2e9432f865e26623aac60d1d8d1d463a881d90346222a30bc4ef0b96185a3a9c6391f711d460d481d88e9f0a3c553474d836207623a4c3e7087d15ce2e385728e7f0a1c2b441d9901207640d2884283b31d2439f8ef11c121d5c378863906d2155c436881b012220c43a6831f152e3ad42e381cf03b221ac6c2823104fa209a39fc80910de21b43a6874f106236ac41b8f970e7e1c6a3a7c7491a7e20dc18f8dad10d51d3640481a10fdd1d2e06184188e9321a40d388088e8f12942e28309069d1d067758e8709f91cfe3858ecb10c51cf62f480de8c67145431946df8c5211a230fc61d0c3e175c2c786de8e7712c40a94733826a0b12009c0130d261cca319c62f0c66166432147399f4209fc736473583c60b72399c71d147919262e586488a97152c74e43c5878a0f0c0028858811300f4031808888eb176423a8a008e5b0a4418e884c8e57131c3ad46ed8c763dda36fc3d51e022dd22f9c6df18a117be04281088bc32dd43118ed88b3f18e4294459386d231522c2c515162915e6105877a8aef090c05d454989d23c3c27e454783fa08246bb453d89de0bf473745358a1a3cca216c1011715002e005842c801b002c006453380161d220a1c00b028502ce00580b289e3002c2f944238016167a1cac00b0b25035600580d483b7002c2f041c7801615e20e2c00b0aed04f600583948257002c2a4402180160082053c24b03b5009641f81a51009002e2c2802509e2071c0e280a7027a00943e5802500160c7409584230a6504ae3d8853d038e151c3e885ef0bb604ac29a81f91b9114d6105812b838e07146c381ff1aed002e01286ed0e5a002c3d181cf0a6a151c2e787a30e5617243df40258256) (ReplayFast.packedGroup 6 0x1e265ee87838e4e20443fc880f06ca201c3c187410ffd1e0e1b48385028e2ffc15e81b51692011a2acc54b0642145c7b9454b871239fa1f6c107020a01e405943c78032069c0d683b1112636ac44888811f2e1c74018888906121f4a1d8c3691e16097a17ac07f078d0036006818e803306cc00c878880e301c42ac40198032145c42281530f061402115c147045500660d980190f11013e10e827d1f7500663eb837f0a061f6428b81a7036605fc37c85110f1625ac240896307da0ec42e28365099e1c24730804f12da1d0400c861d129a163c2eb8147063a0bd2240c0b50bde072a1dfc4b1077d0bd679986d105e9013e027859919ba12042a58e528fb701fc01047d98366069c4b44789834e259221ec0cb08790fb624c8c130f120afc1dfc3d5010a1dac1f680cf01960efa3c1c0850f051f5e3e681a712451f5605a85ee8f9f18dc7da43bf877e00823e6ccfb0f9a1f3c1b481a70d16249473f8389126e3e5c38e8031061224b43e9c4a50b8a2eea3e8c4b10acd1f3e0d981a7124d1f360d389348bd70c740a385eb05ea158424945538aa6237a3b6c8b91d9622c20f5c1e303d51bf62ec876c8c0b0c2c5dd447f8bba295a182c3050c09072e05a857f08fe072a302c5dd0515177e2ef8a3b1b6e27ea20dc0b50afe106c0e542a189ee181c1ae80a50f963e8438487130d36193415044778b8e181437d86fd0daa1c2c23b46998d3e1a6477647cb8ae2029463c8fa08f9318dc2cd862d071e0244785833910063be413a47c58c7a12fa155cf430b96048415547c38276325c34a47c1827e26f23dec009000a05523ddcc3d02ce34623dcc08100f600822acc12900410bbe2ac82ee8f6729ec14189f48c43055c31046d7889e1b5c3604071857e01c403c813c80e302ac15f877303d201c409e47258e3e1a0438e869306f609f439247b18b3a04c23d6c0c912e907ae6e581eb1c211d6e0d289448ea306944c947338b92155a376c5d51982040a373c4a30aad1a8654481888ca30cac328462189461dba171c5d705c516ee2848e728b27021457b45578bb23a6c5ab4545819e0082276c1470eb510962ee830902761b047498734883f38a479082ce87f7189c1678a6c878f01e40104257834a2672038c0cf00e108ae25883fa84430d5c3dc4127824a049c01041298442336a030c9b9014a259a003c22b0b76001c0308129025d018603083c6837b14142ec8f8b1d2e3baa030c12f10aa126412b80610ea21a843768dad070a0bec0de8505083e17647e14061979601821e3c7eb0346221a1d1c38304ed0d3e2e383610c550aee09d888084af1fd40d18890837b1fb40d18888825f06f43f940618fee068c44940078b7608ac0308007025318ec29484ad02a5001e094822b0b76018430c8257000e04ba12bc63b0a5212e43d38ed5098e02441b586ed067e0d041c2825702a217c409e8117025a0aec15b8ad304a60f1c2d940078c76024417d852909320e8c1d085b3000e163c0618509084a23f4477834f117d1096350862111890e8e2a288b911fa228c44883a311e904a62dd8061025208aa1d1c2cf1e4213b2094cbcb11da143431d8ed509923e645e588f7098e242c47f80910a5212e42e287a702520dac376833f06820e1412b81510be2231c09e813b0bba045c3738d64825322ac48588a50ae209f42c940618b7608ac09483a311e6241c2ab8061111e3b2c384866d084a054a2abc3830a1223a42ab87091cc21ecc0a944258c32142c25683d5069a109426380c30e66123a2d1c3d51c4e0d322c9c4f311ee229445588930b8a08747df41298b760e8c3d68129025f239444388eb1f0a238a094c06111f6241c44788a90706176450084f306ce1c7431586930b8e22dc6d588c30276164a030c38718de0344715812f0832041c2d180b1015601845ae8ef7004236ac09482e1025a3cb21c0c38100351eb61d187b111ca2264475836511be1eb438d47b1920e0e8c47d86a18706237c00d871b11361a8443d4545870615146d487b08a8b227444588ef0cd622ca1d1c5bb04560e8c3788908874708ac2dd8907121218e42948499147e23cc3ab85d70c720e2444785c50a5e3f1476582fb0e260e8c32683691c5216242a28e5688cf113c23345f3889e17ca2ddc5bb0ef608ac44187bb0f7e2354469836711963bac3848e610a120e0c3d988c88f7716ec11587bb0ef5006e00d8a008f77233444188d30f7e23547c288ca8b7716ec05b47b189e63e8435788948c630ddc318478f89323b6a2ddc22b0ef61e3c3d887bf0f6a0ddc2dd87bd13b61c247308a0109c21eea3c7c5bb0f7a276c38a86ad06b60a0c3c747bf8c6a2cca3dec1a511111b962b886e51f411eee0d2888a8f730a1c7cf46e58dca1c423dbc4ad07d517861a684ad098e13242f08528880b141c24e844f08091ed60d288928f63069443e478f862e09a23bdc8d1034a223a2ddc1a5112108ae3f886f91202240c1158399120a239c27985bb0f1e23047cb871b0e161c7434985db0ef60cac532478f8f42229a392c30903c61cd43bd819b15d116ee1cc89051b5622d41b085c70d5e18ac38488f90cda398451e8e890bae163c1c18509047f1e3c2dd800b0473135c0a9422b91ce1be4480889f06ca15c439288b50b8e08e4521870f0e221a2433e8313039e08ac11f80a511191c961b48dab1e16))))) (q (q (q (ReplayFast.packedGroup 6 0x3da2152c15b019a0e140918147063e1a2c1a9833705e6175c2678417034e070e4a0894b0aaa3baa066c4cf0b12048c2818427061a03342e38fd10e1219b473081a7038625444ae8571070628f474481cf0006054c2eb858f054a135a0e1cfd10e1e1a242e383ee819b109c18684cf0b12048c7db80cd0b8e069c0e182d2819b03340a085c71fa21c3c344835d039e0c4c47082a702320a347e7430d834e0c32213c4cf082e0d940d3894112961d0449c430d934a263c3b8895a85a724dc4928771125908b60688e5e8247056c2138bcb099e056c2138123034e185428184e7080611e42e382d302a6021476b81090186025405f803f045a26241a78990845b3e8438786270e1219b4389830d08b608b44cc8955058a0c7c58544798a06139c4cb898f134a172430488df0e361c8436786a5080a147222dc6070b8a1012213c123099e146c28181a7131a139c4d082d3061a113c4ca430d9f421c24303871906190ab62e4842712ba155c4924123834e133c0ad85850c2a2c7c091898f1312152c1a789530f9e2642091c4cf02b6161430a85c9024625fc4cb8fd10e1219b473082ad12aa0c7c7da83850d1618dc19b8999147a11e425d42ad88b63f42091c4cf02b6161430a85c90b122c7c06c84fd063e3ed431b8123130e3edc39b86128247113c27f85c90706237c156871b0e42048c36786a508ca3bd47d344fd884e2c7c4ad834f179613f230acb1f034e25244a0894306ca3bac2e2862b0e12252c36a86370d823ed449c4585834e26344ca815b099e146c2c4842712b20c7c2e484cf13060c4c0e78fb71b29146e0d389468983048432782ce88f3030c2eb87c107d9116e387868907dd105e0d3894887fb252c4a0894307fa24e21ffc313039e0a241ff4301862611e2116c4c11f421c44362870f0d121c242b883650c0e0dec180828f1cde3ea434d845b045a105a213c5c906021a62210c21d04fa1d621f7c35d039e3ea2186c6491f41099e143830c848f0c4c15342378962062a0adc1a702b5077e1c1837f13c1056e0bf815b09d606cc213896109ce140c267893b12220d743a3896b0842181c2e387090e1e1c4c31380d1124e0dfc10e869b051e2534595861502ea10144b1415b836625b40d989110e8e0344493821d0a06133c49d835d048e25341c18609084e258406181cf04fa0c4c133858f03be146c0a9822b0c2a28042ab871b02b619ec209823683bf133c0d9893b062624440e7874701a2249c02981df1982054c1f783f507aa126430a85198e66258a213c1b30e8e13ac28c891101a2249c10e84cf12760d74213827d0626146c4b5860708f21d642eb8585129914660d9896d1222133c49d8517084e3edc0e785190a3625ac32086af1b721c2c38b4759851e0bf47de47478e4a05fa39bc1cf12951c9676b81528e2f1c6c46f873b0c29109e30f8517084e3edc4d3461f8366069c49d4615834e06cc4b245f781ae2182150c21d05410ad615a8e268bbf0dcc1bb89368a9712842a545598bb217744ae454b86021eaa27ec999134a25742e583010bba0742274c49b0bed133e58f801884ef146c0bc40c99d2e1b0200cc1b3034e13a413b87d9053e03243e6801903cb258c21281e51299032627480c904ed07460e884ce89d706cc4b444e984ee0a7c1b484e902ca399431b825e89d3152c13b44938b8a18aa066c09b07da0334171c0b3145e008213bc2770366069c4b68517084e25ac1b2829f0c820b8c00c87970c550b8e28b84270366069c4b583650df20b8c38d870b0c2a15bc6cd896885c73e5c46f8a3d129a0b8c4b2432f81861a5213bc369053e145c13b816505ee39946d587a50c7909de1b4851706420cbc3e68493012239fc345833f09d2069c14f87cd00320dfc0238a89084a04644ae827712b5124e14f8517065e00643e68369034e18f45ff849309d3069c48b899109fa254a249c42512b10cbe190832f01210ff609d85de878f0e0c30f43b18b8a254a1a1cf0507e50cbe2f3864084473c141978ef68193145c3ac8a0e815b383c62581fd1bc9026e11180c907fa02b404d432f8abe124a17fc0d10ed50aee3c9873704161e4a12ec25d042e2e6a12ec795186d09665c982171e91059600c87d708d606b419780ed034e224c25088df0bb21c743908e950ce609646d581510be2220415d869505fe359c6a880c304ba0f34023843f02ca352a14ac13b05290cbe1d880ec84733a746b0407189d213ac44840198fae0064038834304720e646d585f1068a0c8404881a7065e25540238a870ce908e611c8bdd1b56069c48c899909fa255211cc3691e1636ac11c4345835a069c4454239835a08e444e88fd117e1e6c477434380e2069c4ca4239835a23fa038c01906d21f5c1e384030a020c842ac8bdd0e4a3d3c5ef839f06860d1403881a706fe140c3c187890472245c3a3890e8473140c27383651f4215c438487170cda39842c78a3d0bae08e23c4c1a7123e13f44ad4783924225740238a8704fa2de2392c4030a022f740d381b10f05156620185010642145c2ac8f7289fb13f42ed87248ab3100c2a5850080e30afc023807f00f201c21e3c0190fae0f1c15f81a70ab22f743c489871e9e2f7c73f895106823e5c2ed81b1034e2014023807f00f2008466d8725027a24523c4c1b1034e0afc3c48f4f07da011c06780cb0fb5) (q (ReplayFast.packedGroup 6 0x141c1aa809904fe01c44964257834a007c07a8257076f12844d1425786ae0dd412b83b700e224da1dbc30f04fe15a44c842578a0e0dd42e3830f0bb218ac73184e30f1d03d607a83b7034a181c1ab8947046218d47888faf0a0e248c271893f0b1225042f986e50b8a101c72540f5876e06941ab894b0bb2070a076c0b514b1007e254801f00321d440d289990f7e265200fc019003e095c00f84a9034a26843df89a4803f007c25480ec80ff01fc25d40ed834a0064076899b1236267c00c841b0d061abc384868f0d3e03d44ab4237931a0c144ac40ed8b12171c0768921123a245c31a8faf0a0e13bc227849d1c9608dc48a40ed861e0dd407683590f7e2634206893281db141c2e389a313221204277844f093a03b44c382371c8612cc3c2401f803e0ede0d28948803f12fc00c875b034a24341ad86070b1225042e284ef1dd60ff4387871307ee189c227849d08ca0edc00f893f080a390c259893c803f13e400f44c380321d6a254c4a9097e18642ec81a512920d6c0e144a98952130c0d289188987141404c81a5122d12a625484c3061e0ddc0d28989132e15a41418071125d130e20d8505013206944c7897d09e60d3a254c4a90943141404c84a0897f06944a144bb827a0422254c1a5132912860d2898c893700644d78f3d139d122e00c8a5e88d300644dc81cf1409116e00c87c4887f381c07f8e42881b0a0c2b4440980323b921fec5070c0e13bc2f943458bb20e0c73142d78d2a391c16b42f7803221ca158c49d0c520ac2153c0191449097e00c8abc83b7006443241b1803229b20d6c0191431069e00c8b9682ff13bc2e5840b081a1b7c30b416589de172c367870b0b5a11a4204861681db113c24e858a815b006453e4047897e00660d381b1008e02b407682f700320ff40ed82a7099d00660d6801881db06b40b2801985ee097c00c834503b605fc4498fd10e123984744858f1746054a056c0ed008f011c39380ac884f11942078610846f181c7a185cb0ba506c60d8880f008e08da17fc0d10d660bfc1698cb888430c5437343bf8efe12420bfc17f077e03b20bfc3bf008e05fa20bc64309150ff60d68798877f1e74023851717960a921d7ce791c6a1c22132c26505fb0bf43a7435d86ba108211bc1ad046d0c0610e869c855b17642ee8a3683cb181c2e584c283670dfc3bb40718f6203442ce843f1dae1bda00cc1ad03b6011c0f281b300e205943cc8019054f02d426a416582ca1e620f2c04708d606cc153863703ca08da153c047054e15ac25085d906010a9e0238237834e22420f2c29f0a2e162453084b70b8e394a0edc04704be076c5e581b283b7076c023825e83b7011c2808345034e011c0d682a703662244449888707060d3c00d887f075e1e840b241b3808e03b2055c0ab077d05d608c823681eb16640ed85ae815700242334047834e02b424d8153010a042405a80470fd20e6405880ab084e119c25281b30a06249c4b2896b03ca258430f8fd102ea1c3c3898627082d011e0a980ad0936021408480b10156109c23384a5016a3b5c06180471256261c4bf837f14021c843398a930d2a26ac4a8404782a602b424d8085021202c4055842708ce12940d982ad0fae03d44d5804707f903d6273896d12ca2d5c07a871b0e421b3c4b5841788b6258a023c0471e9d0ab624d8153010a02b476b80c3094a042405880ab084e119c0d98503095226ac1568937133225740f18416855b0ab44978a9512a90ab61c184a114021c74349869f06260ab44a944a992da249c4b284a10626146220bc28f05fa105a252c21f0b3a0344353838b0e05126e05684eb135625641b589a10c0e126c1c48e7f128e14dc147854b0b8e3f444ca87090e1e1a247d4837b039a1a6c10d84d904a202c4055878712ed126e4d085170c7a268c04885490642251a23cc1290a89119e2298786884f17bc3d3813c8133127404c441786f61f0a1afc6190df90aae1af82aa87ff0d943e542b189de119a152c2a50561013e1bc804e878f14143af430d8952236a0efc37503bd0b4e067884e8597140c2dd42a78b7e001a13bc7d713a9059614f8164825302ac094425b8a221de20adc2cb04b5033606886ec815b033405681a7122d02b625282a7099e1624066815b099e09dc2e481a7123e3d0c3848e6105a624841c4863701223ed472987c9030e2d3405642d3870628047cb8a3d1232243c2eb831f070a1a2c0a38e54854f03340d3891c84ef069c48641238246339207ac5030942154a066c1b1019a03d40d3880681eb06c416980f50962133c2c48417019a056c15382770b963d0c3848e610a06069c2528e530c6e0f1c40840f5819a1d3424d84ff082e109c153830d0b963d0c35a870f0e2203d4344867d07fd109e272815b099e09dc15384e902420d3c5e58810882f0334152430d899e09da169c1b1019a3dd2153c1b1034e203a152c1b1034e203213bc1b1034e1ff2066c15b019a12642678153010a3b5c08482a5063e0d0c2ea8276801b00340c842a5810a00342b3422d810a3b5c0848095017e00fc021818b161e1ef2091c33904590336066815b17960a940ad80cd0246133c28d8fd10e1e1a240d385c706ca073c18983ef054e2564146831f10990a960ad80cd1796069c4d040cd82b6048c066831f028e0e143458593066e0bcc2eb82a50602) (ReplayFast.packedGroup 6 0x33c09e8127031204fc592820c83970c24327414589aa06942e54079810a01e4094814100fe08c4278818b05ea12d40c6813f1ed618442458f67060a3d8a03fc18b03e204a403f41418252072c12b807f828a1dcc0a0807e84af062c0e581f18b26054a0e5c36b03160e7c1c4833f012233944d581cb025218f40d385f1164a07c418486751bde374c27586df09da109c27481fd09ea0d9c69f8c410c5609dc042807909e23d920f8c6490c520ec43938f850c2d062e0e5818b008e07c413489ab06422f2c2208b25034e095c324867b0c521c9c341834e84af095c30785e50b5a34fc2ef425785961cdc09d829b09d61b7c12b842685370bec0f187351a961a5c0bd8673107a041a134c1f1008e062c118831d05f6054c14d82690c9206941d8426984d2069430742698bba069409d86a709d61cd41ad82830d5609a214dc4e50c9e17cc1bc813b0a0e177439a86970ce6067c0618ed684b702140a9424d834a06c20f8c4a5008f062c0f8834905363cdc12d89ab008e3dec126434986b218f4023801f0a3217cc1aa85a10cb612fa14dc1f1053609ce10f80d1083209cc1c5832285372a3417d818b03e2096c4d58ed7018617a426188d70809096e32187430811093631e8515085d07c6190864303e209640428a8c83e30c8418e818b02523c140f882f502f62a1c59f8fa301a2156c22241f18c862c941ac81a70be2313410b8e108317062c0a2817b028212ea0c5c29b0a22072c084810708ce034406784bb00160afc229818b030a3f3c0a485890cb213ec1a4853f04b610cc0f885af049a07da0c5c29b020e033c23384bb08a6002c0e5818b08020f6c1ee877488cf0a6c0948109020e02c4067802108ce2a321edc453030a13ec2e0429b810a04a417a80791e2605242298511030e12447e7829b08020f7454681c707b616ba0e5c7d503962a321a3c337068d12ae25580ac8b1713dc27784fe89570694353440780f207b21d5c3ab0db612aa202ca1b080e10145104407928e069450381a1116e162c2038678880b251c0d088b7034a281c2c584050a5212cc508401980323a3a3a1c0190f65001e00c800680c30064030474180321d0a325c0190c951cfe00c8a5a8cb3006432c473780323ca2181c01906051a8e00c86a28dc70064371473380323a7a393c01914951c6600c889e8e2f006441c4703803220a237ec01913511b9e00c88a68dbf00644fb46cf803221c2362c01915951ad600c8aae8d4f00644ce46a58032216a255c0190955113600c844c88970064225469d8032276234cc01912ad19ee00c89fc8ce30064522464f803228ca324c01914a118a600c8a528c3f0064551461b803223c230bc0191491185600c8abe8c2700644e5461180322a42307c0191325183600c8aa88be7006453945e980322b0a2f2c0191589177e00c8ac68ba7006453345cb803229ea2dfc019135d16ee00c88328b63006445a45ad8032287a2d0c0191409162e00c8a228b0b0064513456b803223e22b4c0191181159e00c89048ab300644804557803222322a9c0191205152e00c881c8a9300644da45458032273a29bc0191399147600c89c88a37006448d45198032259a28bc019133d140e00c89808a0300644a244ff8032262a27ec0191015111e00c844689db00644f744eb803224c2274c01913e5139e00c89f489cb00644ee44d780322ab226ac0191335133e00c8aba8987006452744bf803229fa254c0191599128600c8ab0890300645674465803221d2213c01913f1103600c89d0880f0064511863914561424514850b034222dc2578f531436131c76587091cc2393c51e8f7f13fd101600c8a230c7228a47c28a2a876300643038957080a189c2038955084e2534232863519ba2a5c283852912a60ec474e8faf093213bc4ed844f1c9610344a84465884e2534203895512ba18c44a944278032101c4ab863b1796215400c85f112aa1564726895d0a0a181c202862712ae126476a8fb909c625444a983b1089e109c206c7630e11101e203894f00320d344ab44078032255c26384c909c60ec4203894d16321c24730894f095a0f5476c8b750f02175c2c7859d12ba177c30d44078032255c42a84ad129d1016387895b080e10144a644078032256c387871d12ae256431d8bcb12ba3a242c78953076213bc308856f0b6110164ed895287fb082c1088ae487f706ac4b443f7812a040474643bf86aa21240d1896a876f17a41df435586aa298a1d7c5e50b410d561aa8a71010a041c00c8a7d0212027406780d113be298c1d786250966131c006896b14120c8c20f84ed14ed0ebe00c8a7d0966003418e8a35012a049c0c5813505f6189426383af0ce21a4c39a84250bae3b6453b43af803202540618a7d0966049c006818b063a04d451a82c5084a2a042f08a7686ab234c0d0896a82571834307812a861f0cd466142d780323d7a168c0191ea1095e69f82768463006400f896714e600645028a7d1cf20fec38740f5843a0eba04cc13b0cda1a3c16b401f803e026425f81a506ea265c187873f1311026600f80990986069400c830f133a262c1ba873e8133007c04c81a501ea268431a85cd12f103d607a823106ea03d4187873f131908c618782310c6a3e3c788849909c61abc16887150bae17743568a390ece249204cc01f04ae03d40d283b7134a))) (q (q (ReplayFast.packedGroup 6 0x3bc04d80cd063e154c0ebc1a10d4d03be06680ef13420e1c46c834881df068404d831f03ad033616080ef1b56026c066831f000e3ee42c4812d0cb216c478c861a81df36ac04d8589019a0c7c09682fb07160e7414586590de61c3c34482c10b62186c155812101de073c5a08b43051a3b7c38c42c183420332145c09b019a0c7c0d081d6819b026c18f8dab0582033431d801483af075c0034015928e171c447812d0b12263405784a7002a34ac4ca8521069a25da0ebc0d105fe38bc38086b30516300a066cdab1eb6119c16480cd128e171c2c487448077075c2ea803b02110b0616084d505930e2c46c83a48583135404d82c9063e155c09c82c08593026c1ce8f0b063e0bec6d585570a02145c23b82c189c2183a123cf4309fd026e04d81228217042c31d863915a1042e24086370d89040e05482df0dc21032054c73f048d026e0858407071636ac672833706760cf41b582f105e609c4054809b0582040c3768107020a00dc3bf802b0a82073c28081a10b61040e0a187c105ea040a160c10501660454103c4f907f20b22054c10b080e33941b5838b066e0bc41388107020a00dc6d5838b0dda0bcc05482070582365c0158cb71af6051c351808d1b1a17e41f38d80858336ac1c582f30dda041c10380a9020a00dc06c820b198e37ac32584491bcd081e160802b040e0c646f5817d000d0b060a382c0880f0e2c7c1410b84da042a051c0a30d4a029427e40a38146027c28143b184520ec42fb43fb82ce058467743df97fa056460440af880a046c057430b901e2044403830b0ffd0e562bd839503890f2632c86f2875704740d640a18142028c233430f88be0eaa128c2511c4a0c3a102c211040a35ba1c6c1ab0a710c6e1a683c8860f0f7c1ec84b885830c6400342bd83420fea145c06307ce39a2137c4ef0cd108de36883f2845f052c55c41df83be067a101c4c909a1079600f8538836f132442941b58efa3d4a00dc1b7003606ac0d0896906d20e847328959026e13544ca89330a52142c0f181b507121d5c3788d4f090a0d2c2978d48836f06ac0d08969034213546d58959026e18e40dac98d1342268c253830a803706a401c81ab034200bc0da84d512d204e423581570c7206dc56089a30706176446f801b0e3a1c8425286930ce60b146d580c312b205442f88307020e2d2c40c826f126506de31c8139096a268a0dac1a1131a06ac0d0896903420da41d08e6512b21094499402f930600bc0d9c1a1000d00be10181b5080a260c01781b2836b06d41c98202836b260c26b8a69036a2acc257850b0b3e3d4c55a84c71cf234fc1c185090e12291c73081471b3218720dac98314d22acc555865b156a1ccc55281b5148e2ffc1b589c31566171c2608aaa836b2aac34f86970db21b0455241b389ae237455a8a47154a2acc0bfcecf1d9500be14f898309ae0c7410181a3005e237445e8385156a2acc5528f85155612bc0a385eb057a101c0c7414b829606940d5888e8297055c0d2814a82cb1274227847482972684447831708d6007c2838375046e0c74148898d13b618c414587091346175c336838d05e604d40cf80c30e4902be202811f131900e640684f10fe61b3c0db802f0072076428380af10ee052c27c885d10ce0484227866b02ca207c348836b1eb62ffc415883b189e06ca0a5c4f7015e00e40ec85070d9e00bc1a788790a1e149424c88670242113c20f81e502fe3ee442e40af807207640db802f0d9e18e443c865b10ed00e627887f30d9e06dc017850b095e21dc05785250c7221e469f8e7910761c241c2831f028e1f1c730818f007228f2057c6cf036e13c43f98877095e00bc05786391cf221e43848d3f1cc220ec51e814709d902be01786cf036e13c43f9887710ce13e442e866b103e0dac0908bff0a7a20ea017c0af101a211c27d802f0e361c2c2488876805f141443c840506d20e0c5008f97147a076441d85d705220c6c2ae81b5045e3354160810f02961dfc01781950a86127a27dc8470a0a21e4202853f0a3628f42eb85db107606d40a384fa8a371c6c38585c30a3621da29fc5c30a0a21e40ec88df10ee1c6c385851b8de62032282c405015e211c36788dd09f71fcc278c1a110191246765886686bf2a240c842ad86be0ab453c430b8616124223bc5050bb2128c23b44918bb60df42e2860515e2194437d40398bae00e43e08ecc88cf245c28d8491123a247c31a892108ce2444252887b0912276c318890f0e1224640a38e61095e3d4c51e84ed8bae1df2006c10100191246252887b0922146a25dc139096b237c6db83c6894b06ac488891d08cf119c43d851b0c7612462e6891288cf146c31d8157123e119c5e5892088cf142448b887b0b8a1d74233448b8a1618ec3984467921e0e84486812d0b123c7222bc1a30d4d114e0d18500888b068c28d81cf0a0111060d186988833068c28d440983421b9a1fac47b08ad0f6e27c8f9c8763035c04f8986869724747648982869318ec732404d804601341a5833b000615bc4d942cb87ea054a14dcd1102ce30c2142c49d0c3509a661a81611aa1095e3dd816d02d22fe20f8c36b160d074e10e833283970c5c0e5415b8a9a16d20a0c36d06a21ba40e980b1068d01fe6d5832118de0b440d18699050a03140ad4079828201fc1188079031604a4083810901a2) (ReplayFast.packedGroup 6 0x70e0e181cd9796011a0e1c4eb0812073421384eb1cf21c247308f970d3a0e1418f868b066e196c51e81c309d1073627581a509c906b606c8419001e1fc203fc70b0791003e0d68079013201fc229831306d6011c1cc868b05ae02a4220810b147a14242e383610e362a5434382d1001e3af20d6c0790346026203fc07900fe026617b81cd0e2e0dec3f8884509fa181c1b381ad0612024419085bb1a7e171c232838903a61c0c7ad854b039e00e404c876103b1074e69f84650c0e0d747be854a835b13f40e68717108a011c31b8465035a3e5a0e6c7f1108a13f418f83851b5602441cf85bb066e0bdc3678385063e18dc73c84650e12196c73081d9147a070e0a38d46835b1c6c3858ecb03b5062e31d85cc8137026c202414180d2049c702400b80160502030c0610ba506262f1829908a105161ad83650cb9042e34c85db0a2d02a622b80a8801f087c1c3836b039a3ae40f88ea1001e15e45c383f707fa0d4414e872881eb162432c8d84815312ac17b864903ae154c03c854501ea0a9c05485e5028a1a7c32440a983ae154c32482f701ea011c0c4871d01523e5c08540a98c9202a42eb85db09020e2413d40a9854e192403c8545015205163488687028902a605486488313075c2a9864905ee03d415380790a8a1a240a2c65907dd02a617e80a881eb01e42a288bd1e9e39fc36f810b06de14242ed861d0e361c7438f86671d2a1a040a285e5057e03d41f680c3009d0516360825e81eb1ad419085450d4e0d8c05284f5033204643e88f6a81531e9436f404783120a940d684c303a6101414786c509aa0d9c0c581c30c0e011c0a2838f06f609d410d869b1bc1011e05484e7008e06b426181d3080a1b1426a83670c0e03d20e9c4cf035a130c05483210b960dc432186c509aa13dc0c582fb060a19dc2f487430da605120c5c18b0b4a051204cc28f06660fbc10d80990d09062e0c581d3080a399c45784a90d8a06b4261863d16a6173c2ed8e5883a702a40c584a9035a130c190863d16a61d0c5d8418b89ce163c05481ad0986062c2eb862303a61014190874303d5074e14f80a9035a130c19182651efa14da0c5c1ef035a130c27380a90c861b1419084050b8e0d8414783790c0e0bec0c585370e7e074a0f7c5150c5e0e240f74047808e14da0f7c4e7038606b426187431515070e0f78145015206b479b8f7b038617a4289842f0c15070e0e181ad03de05140f084c308da17a409d824e83df06b40548145044a130c1bd81e105f609b42eb82730642101414782d90d221c2c0f74273941e05120f7c1ef0d8909b628983af16ba3c141c7862f1da2125c321839d04da0c8426c422583c217a4112824f8d8a02a417d81ad098617740a582dd0b961a44190870b03dd08960d6813b0985051625486c5015206b426181450642101469f84d4828b12a436281ad0986172c24484ce8153051411281ad09860e2436284d506ce3a0473f8405051e39e42e3870f0d1202a20f7c1ef080908967b9814483df3d0c26741ad8d8a13540d68145070a06842ac81ef080a0e7c7b98337109a39e42f4870f0c4e0b3c26741ef9b5605120e1c14b0b9506b60a2831f031315640d084d4819b0334003412b843e04aa0b7c5d908fd04c61c383a5067204ae00a838701a22d14359411b8342171c2e4898e820733b40b08bfa819b04b40b74015819a005463781031b5600ec6d6858901360c4c6ca820b1bd9026e2e3812a802b026c6d582e904e60c7c17d80cd0206026c2eb801508ce046c0d081ac8237171c7e284990a5218ec0d088a0802b04c408181c30b8e0c7c17d80cd0136175c6d58007031200bc27981d1093214a408d80148387040c6d580cd0076026c175831f039e06b40e1863b1a8604b40ac8cfc838706844d041899b56033401d809b05d206220d6cdab063e033401d809b05d2241c0c4c63b057504c6066809b01a214343598e2f03de163208dc11b05a904ae2e48ac0820736ac2028103019a026c2eb8dab06920b7c1a981c31291048e09582248207026c081831f0bae36ac0918131031228f438d870b03421db20c4c36305f6175c51688bb15e22872098c103063e033431c850f0e6206ca091c103063e36ac091821f03422252091c09b02060ba40c44103819a36ac6d68404801b12cc2f78085001a041a066c103019a36ac280809b0bae048c2c28a3d0e361c2c76581ac820736ac09881030836048c12780cd0516103428b81cf05561852145c0cd0136175c51e871b0e163d0c27f809b0bae28f438d870b1cf20332081c123019a026c2eb81030a06195c2504103819a2cd409883870f3e1c2473081230136175c0818a3d0819040e09180cd0136175c6d5870f0d121c2473083610b8e28f428b8103039e0cc41ff4131824636ac22d412382460244091809b1eb636ac174825919820aea091c09b0c46048c17481308247026c3118122849f0bec63780cd0136175c6d583130b7e093c2c28a3d0e361c2c5f581ac849f0e1c17d839f0672024404d86231f5503be15481c903fa0a8a066c0ef1b560a9c066836b0a8a073c353809b049e0ba40d08553062635ec10b8f6b010a303a127c0cd067206261c3866481df03341b586a71b560a9c04d8da719820624077820c83130bb417481890aa60c4412740cd8d4e1a2c06640ef863e03360d085528137)) (q (ReplayFast.packedGroup 6 0xfaa071c16b19e501d623580271b06054c25180e30bf217fc3018d871b0a35ec03a80251e6235a4003840300a600ac0728d7f01d3016c3a040e587ca10b47594075804e360c2fc8d870946127403a861a81c7009c6c1846b0bf217fc3018d871b0a35ec7988bb480ef3c8c5da4075804e360c23585ff0c0636146bd8f31004a2ed2028c6c7089500a62a88e9c804f009c0148d7e804f03946068153004e12cc02980510e82100c1e8800700ea1afa014c0e5176a30340718153004e12cc02983e31e3e35f469a802900ee100c1dc8ea3088d03960a983e71afe009c256802b07d235f425980e500a5038e0a98027095a12cc02980e307d20f9c0158d7d1afe039621680e918d5038e6bd8219181901de0b08006804f054c0138d7f07ce303402981c916a22ed410c8d7b00ee32d4072829c80ef3c1417486d1071600b407180470b660e743198640804f009c6be8053079a1adc03b802b01d231ac01b842d020221140078dda81d310440004077804e0f3435b8d7d00a601dc65a80f101d20262078c0d90c9501de0a984b108d610b46358cb30d62343c1e7402782a60fa41f18d7f004e01dc078802d176903c66068053196a0394325407782a60fa460683e31afe014423583d30d7e1b2c02980470b5e112c02580f118d5009e25b815307d230341f18d7f00a2014c0ab84b10372061467980fb004e01da0dccd7b0bf618046c48d871b0a317479581da82f71b1c22640758d9601d4225407780ee1914329411d823a05ea0dac1a1101e119c40287fb070220420cbc4ef0925025e11380970855061e6cf865f0caa1a320c0c3d50f6d05ee1588eea81eb17cc50084be80c305147d085710e221c5433e86ad044213940308970810b0d9c1b2846680fb19742e980610479009607a802502a6062c03e8083064206040bd831f030e055c2cf808508d6065c111809b0b1206d410981dd05d61e3418782ec810b03d40128153010a062c190818700721d3404d8589087e127428f41658682094206ecf851081009607a817b030e054c01280d38e563b6a012c25b004a054c17980f502f60594069874d035e0a8c1df84f301ba25a409dc6350b9903760d7896d11be17641a78721127619cc18e894d0be204ec34a80dd18c9034e012825b10020dd40b2815301ea05ec0c381811db6131c182880f05e214cc13780d30505059612d874d004a0bcc07a818707ee06e4375810d079a0c14407880106ea141c0b2826f0552169414141b984b61d3401280f5030e0bec0d78529060a0bf424e821b12da18d44b44025834600920cec2011db500960d282f3004a0fdc04e825b02a6020c0bd8187030206e4594874d093a107c416831d0556067409d82951ab233a454b84630471065e28583e503c50096179825b02a6020c07a817b030e060401283e51eaa11743a681a3034a065c416831d033b068c155874d03720f2c24e8a970529065e3c881b9093a0484218402584b606e4179825b004a13d40a980f502f6061c0c08197034606940f983bf0c0e0904155831d05fa20b42c481211e8631646768d2b0e12102c0ce8458848306940c383bf0c0e13d40bd82410bc21d32120c49d02760a3c2058c6283e7068c12d82a903e60c7415585db0a120e0c0d28e0d077d07ce0d2825b034620b409082a9032e0bcc0128153030e060419185c903e61d3424e85d904ca34aa0f9c1a5034620b42e48121030e060412080a5082a07cc40a4241834a068c41685c90242162462c41f38b1206246978d31048218fa0f1cf55091d065e0c0818705fe096c0a9807d02f6068c0d2849d0e9a078c090819708c220b464a831d074e088c6368c7503e631fa0f1c25b0302061c17f817b02a612743a681a3034a01f415d831d057e0aac111853319fe078c06988248577096c0c0882d0b92162468f41b983460aea012c02503720a8a182c2bb035e258a17fcd1d19250bf617e81a3034a3f5217ec2fd035e1e5c1df42fd8576171440742f78a1a10f2179c0f5030e38ba178cfa303060c8a152c1af05490a0e14187fa81eb03d418f8153010a2112176cda1041637d2175cdb51bbe07cc70340f581ea0b7e12d809881eb007406c82df05f6003c19080f5051216fc05483610b8e0bac387868904163af2175c00f093503d6190800f19820bac19080f485d70364190800f088a026216fc44101310a3e28386d681af035c14742d987f60f7a0dac4af036905961bb816485af144c1db42d58a220e520d6c1ad00390b460148564859f0d5442442c98b42193c0d887230a310b0614382830df90aee40381a510810aae41a81a50ffd0aa640881a510950a960d189688547068c4b041bb813239fc0dd401383421a64280810b0026145a10fc21f06d60e1c1a8429d820e026214cc52b06350a3e1d889c6851737f40d581a1100109ee2b086b683f705e44db81fa84eb04e453a422f845e29ba139c54d083909b603c80988003111c3a086c9000233820e1c1c30dbd09961968f071a59093e68d8167187d089618684bd0b1204b432c80191a55086e283834483e302844be809f138107be2c286150242145a00cc0190aae16c4090861a803300641d5850083d706844b241d796ba075c2b0855f0ab6158a0edc5af008d0766083884483af3c7c0eb40e18ade3812035c06b01c21bbc3168fc083af1c340e9c3f302a5) (ReplayFast.packedGroup 6 0x29441040c98516001a03ec4ad096602d40038faf01f20324074807d111103a607481a5119503a60038faf01f206947c288d2819302d444581a51199028e3dc81d680fb11ac05a88910c62220a030c1a30039013e00f8bcb009e17cc0d8807d179600740308ecb0192193a00cc659096e028c00c40df976a02b61058d8e81471884142876e80fb013c03e80a9015a1b8c7da80a3016901f6054839300c1013e0278b2b0151013e00e80fd01d2077407e81a50b8a018432781d90df20afc42284f70cba037c2728ecb0e1219fc32e821d04fa013c03e80c307d9037e0ee80fd0b8a076437c82bf108a018427b85130b36037c1c787ad0bae0bd40e581d1093216bc084804b0595077612680fd83b20e2407e41d997962cac181801d034a0b220ebc0b30211073e0ce8f6f0b4507360e6816d02d22fca0e6cc2b02ce341a0e1c1c3101d07260d0834a8387069416741bb836600720dcc2bd000d06b60808cd2833f06ac0f541859c6e104c718417183ca07da0afc1a51311055e16583c503a5052e08789d680ef01dc3b4412f834206ac4b1410b82d205ac0ac8d5481ff03fc6d580610c8103fe1d086f881ef0b04272827d0cb903a642280790df1018600f884501d2018437c8b2b046103a603086f9082e08c2030c04700c21be43968070818b02b476581b080c31be403080790215018637c84e50ba60dfc056807900c21972051c1a10039007e0d2801d803a119c07f807901d1007600e884501d2028c0688ed7018a1a640f3801f0a020c741488bc10452007408281d9006e03dc3d182f502860afc7d183e11b6503de0628699002e03dc02340a3803e1404062869901d208a427580a30a06042e35d810b002e032c1f6410b824e042c09f814305ea0422085c31d05221a8419a82ee8147007405185170a3209fc10e83770d4e3e8439c86e50d721c2404e867f020a030c0fa826281d3007437c40a3803a1464074801d018a1a6442280a309d61ea4038801d0146283c27540a3803a146418b801d0a321a9c0518766803f042c02380c50d32007409784eb0e7a007c422412f803a146413f8373003a1464353858b0ae5042e00e85190a2e0ddc1ab810b0e2a1ab4133410b848e1a9a07fc099003a06bc28c401f853e007428c801f01d306ac2ab40c58d4e007428c8371050e09bc27f40a38d521c2c051401d839a007434c8309003a1a6406286a70656145c2848e4f0e361c2c77584fe818b1a9c28b85090c12007434c80c509d60de40858e4f0e361c7434982db01fe155c0078467010a0c02062c0c5025e145a062c01d0d3203a428086a7018a1c24347869f0c1e1d84023412f803a1a643538ecf018903a61b486a7018a1c24730801d0d323e5c28b8f0b008d0316051846718de0bec0078557003a1a6406283990a2e042c1be80ff1f2e142438e87210d2619cc16e819f03c21d2a062c0a308ce3d6c31e800f06b21fc200ec6a7003a011a051cbeb09fd007600e8015014603a423340a38732145c0078557003a00542758dab0a120dfc280841b0b8e1a0c21086af0c1e1c243368e61147a3a242eb858f047d007604c801d045206b200ec467013200742758281018a052a00ec3850376140423380a301320fe42ce812f0c1e2dd41128589003a0c7c3d740a38132140c0518fa10ae21c4433e823a8297119c275821d1796145c1c185090c120e1404284ff1dd61c243368e610cfe1a6c0cf8a3d04c60a34598412f9796145c1c2801503761404353858b069d03a66d584eb0a0208a401d80e881ff04dc34c40198b1200640968d2a81fb18dc13c40b581fa03fc2b587f1000e155c05a814b0aa6196c46f85b10e4219cc09740ff81fe052e07c8bcb01e504be6d58105065e15a207fc0fd0aa6155c38c83630ad6065c30d40fd800e3ee431d80f281f713e4083810900ca02cc28683f903263c9a077c0ef09a6191a079c007008e03cc07c87530ef503ce09780470a1a23cc07d80f3080a36ac461890702fe223a079c88f11e604840038047072e241c4478e790e26193427b836709f2066404e80f281f71864003804711a213e431f814b1e8223ea07cc0f90f6a2352074c27d01d103e62b3850d000e1cc431d890881e73ac4509841d021103a60e7807481cf03f4168405f81aa081c29a8455084500460738153003a03c471780d90022098468a4011803a03c47aa85cd0c72215402f80ff01e6036416380f9004a03a473f83690bce0cfc00885b71db103a62c4809b0d99017e0a980d901e2007407380e901fe03cc163802500be024431c80f981a6327c63085f10e9a11c465140e9807e38bc68a40e781fe039c07c8bed004a0074048863901ce03c47608c69199d0076074801c81e303640a984b3108a054c25980e9801e0a2420c40e581b2068c18240e3838609da03bc5dd0bb2295203ac153005301d40138d830c0617e46bd8d8700ee009c6c185f91b0e17fc6c2807500520fc2028c05107a101d607280271b06038c0748075004e360c2ff85f91b0a3bf46c340e981ca009c6c181711af503960138d830dba039469a815300ea0f946bf8053004e00940eb80071ad2100c07440e582a601d41f28d7f007a014c0138d8300b217fc6c281bf08061d0203ac0271b0603942ff8d850bf2361c3018d7b00ea35f412a8d3501e23b9c67940f182be0c3a072c153004e)))) (q (q (ReplayFast.packedGroup 6 0x126405580c5005201cc03e80e7013616241f4807b040200d4192803b005e04b405781b1081e347a01dc015070a013c2148d6d03ba397426280b3028a025c26f84dd052e16aa01ac0d91c26388401a840f1b2a00bc6b6803a81cf174411781ab01ce13bc1aa40e7880a08bc08f81ab14ea09d40b98663078100a6055812d040602ac0e680f304020364057802901e608242c480e7013634ec0b34203815607340798203015e162404d8bfa81cf02bc2c481b10136039c68f41cd839a085c103416782ce33e2103c213040d00d62078034840f02ac096820700fa16241c6824f02d22fea103c0ab06510736055812d039900a668682d11a12084469d8028839b16d405580a500fa0ca40e64201815604b41004203815604b2100c07d040e080c1004207840e084e05285b4840f080c055832904ad01f6055807c840702ac1f4820704260f9c2c48203042a026c2da80a50652387c70c86a319a1084e1f380d91bfe37e43258cca840f040410380d91be637fc6388c84840f1624103821503fe026c2d785b5005a02941948dce840f03647228e3318e2329a101ce451c1638fc3518cde840302ac0798201025a085c14d42018b12026c623407d80fa03ca02dc05b00a103c607980f1007107d62978007025a07d40578cea83eb001c0ac8589013634ba0c6c0ab031907ce0038163042a338a0bec17d08fa045442841ef82ce056460241b1813602bc692415d866a05920a3cbb50a8e082c60c40b7851602da071c08300320f3439d80e3036e06c424780ff828e038c03c81b707d603fc109848c80330064071873b04b607ac01281ef1c2e05743c885ff1c3507be30180e30e76096c0f5815d0f22180471e41eb807a018c1f2808a806b113475180348033054c39d801883d317bc04a810683cf3c140e9415f82be29aa007c3db001d06060c0800e80fb01f4007413b8276003a069c0d3001d061e0c3800e8317062c007419d833a003a02fc05f001d078e17b800e81f703ec00741e18916003a0eec65f001d076e382800e83af081c007400d801a003a0e7c299001d05360a6800e8377080c00740ed81da003a0dbcf55001d06ce0db800e8363167c00741a78b46003a0cbc625001d062642a800e82ff14d400741758e02003a0aec397001d05267dc800e828b1cc400741438de2003a09fcf8f001d04967ca800e821b043400741218dd6003a07fc52b001d03e676d800e81ef3acc00740f58d1a003a071c50b001d0316256800e8183143400740ab8966003a054c635001d029631d800e814718e400740998a52003a03fc527001d01e6291800e80c31484007404f89f2003a023c2fb026a04640ae818d000d007e717800e803b00fc0604019839e003a009ced5001f011c02780190152007400f800f0ce212847cb871b0e163b2c30f400f803a068400c80a9001e03e430d817f0ad1003e03c800f00c2004c04c4079803200740d08079001e0da405480610132069c05a83211cfe0cfc03f87090de6170c1618125014501fe73086d5147a18a430a86c10bbd004e15f80a2801f0064054801d00f2004c03f80a5001e10342a48d3f0b7d02960308099000e106c2a0407f803a006405480a500fe39e43848e610242031430b407f803202a400e85850cf63e5c03f871a814b08a405484f700c2026405285850cf63e5c38d86670e1609ac4948235046600ec03a40a58b8e25bc73c40a38d760fb406582e2803f100c00c801d00f2007c00c80a9003a13dc05187130c9a1c2473080a504d6046405580c50cf615243358616818b3e5c0f740a5814a10347cb85488157006403c83690806007403080990342001c1908e7f067e0d7c350817d020e042404a84868147100c00e801901523b2c7d0851d0032007403c801f801e06ca00cc01f1b5602ac00c801f01460074062818905a903160d080b4815702ac051c0190ade018400f8099002a038c02780ff018a007449487091cc203d4051858481eb00740308099002a038c1bf80f71d1228040d0858f0b5a001c1158152818b151400e80f5054d00660278061003e026400a80e306fe03fc00e80c50032028c07b854501eb1ad405281b3063e03d42f2841f04bd03de0d08007063e03d407b82a10cb6183207bc65b0c2503d603080f50131028e1bf8481081a0a84250401981460064055c01f070a018404c8015063e1aec1cf83370156032c171813f05dd02ae082814305dd028e030809905a602ac112812d0ed6052406580a28157018404c80ab02a503d60ee8152818b007415380c50e120f22062c04f0b0a3984744858f03b5007e37c801f009e03dc00e819700c20b3c27b84bf070602640a2809d020e030c06287090e2619b4730864d058a03d4135813502ea054a0cbc06105bd051603082af013103de07f801f009e12fc03082cf028a007407b85f3032e06c207bc01f00c202640a980f70156174a07bc0ff003e1974272821d00c20b3c1ff80f708d103fe0dd81d701fd06ee0eb80610132106c0dd41dd828e164a07bc0610132054c0a3831d0b2501e637c804700f2018404c87a503d2096c320825880f30184320809900f2069c2f88e11008e018404c87a501ed02ae3b580cb015507665438597167d075e030826c81fb00f407e417b82f60f420e8c3c30d6d072e01c81b30132062c0a940fd80860422074c85f101e) (q (ReplayFast.packedGroup 6 0x54c0048069059600ec007856f0006007c1eb801700fa03bc5da80fb03ae082c056803f02b205845f84017803e0b2c01d8307001201a45e7800f0ade000c027814907f203040778bb503ae005c052857f038a0c9c19488130b7216f42b6838b008e1c1a00fc0ff004e05d407f801f00620524012804b021205fc2d4811e804b007c0ba80ff006200241fc8403004a036407680ef01f6061c02b817902f6059a012c17501fe007c018800901de05d400f802502fe052401681d7003e013c79a80430066073c748874d02ea017c04a80ff006200241fc803d1a76061c12180bb073602da01ec167176a051c2398587015900ce1de81528063013c21682731e6900b6060804f005a00ec03c402d82ea064c0ca80030ade003c0278f350086008402e806501aa05fc0a483ad15ae00b405180b503c2399c0e7402d809e000c2b78f3507f2064c0ca800f0086008401880b6804f05d40278eb1085a1ada012c03b0012013c79a842d0419005e5da80390b4e03c2004c02d00de00240c9802301660132004c04f018201e4016806f001200f401986d107f2013c1f1802708f60092004c02d0ac201d478282e10da20e2c060804f001e15bc001807900120acc03f8017014a087c1ce87650245005e02780c100fe00b403780750ac2003c3688ef90cc2005c0e2863e802f013c060802d00de3ac403c803b001e15bc00180090566075c22a80b3016d002600785810af614c40278eb1005a01d4368806f1df2198478282e100660e2c04380170012112405c80150c7e0972043c03b001e15bc001804f1d6200b4019806f07f202cc5c5802707ea075a013c3fd0a76085c0134075806600b4037804f00ea00f475880370122021c0cb808a8123013c016806f007a3ac401b800d197e007a01ec1eb07ca00f4006808c806700b4019806880eb024410a820f00e902460488c0f042e01d2016c175005a05fa048c211041630aa038c11b03ed019e0488067066e0cfc1d2406787ee004404a806706d20dac39783b5017e00240388097029d01c62c48011013a001a033c3f70022025403380bf086a01c41d2409d823607bc081407180220e1477082d9000d019e03383f71eb617d4067813d074a0d04038804b1892094a038c3a5070a050c00984c70132004400383250d6e10dc36185b3013a045c15b809700da058403b807080db04dc036409d8906054204bc14d02a5019e00983f7012a019c04b8f77017a02fc098804304f607b204bc38502660ad2038c5471aa101b62f88077180d01a6007865501ed003601d825b020e054c2f781d3059609840f481b70132004400581250c7e013c62481bf00d2003416b846f02e1003601d800b00220494027806906460032034c03b02a617bc12d810703a60b2c13081e9017e06fc624804b0281009637b817504e205fa008c03b001601b412d8039003e01a4038806d04b6009404880a3017a0dac34585f1002237aa034c06902a502161b5815d073d01a60368071004a02440518069010a17c40088096810b01b40128dab0b12322a034c07100da096c01280910e9a028c005806906d6331434584950be22902034c06901ae07c404283a3037a046409a818c812f321c64185fd18f901b6165806d063e36ac0c8814b031d01b60f381d300da0b2c1908d3b0016162404b406d80e206440c7810f00da0552038c1530e76038c74c400d801a054a01fc1110dea2e9401f80f680d303a403480a1013e2612034c0e901422712023c47d029d0106603854704d100c606781da803302fc1da8ec28017054c09d80310032068c005403181fe01040a9818b0032002c055896d0bb228f44b5871d1d2a00c407283a3078e011c7c84041803206bc005401982a600643a6800d00820c740b9404182a600640c580ab027e057c0208999132e2554244896480831d340d28355055a29e42aa8eca8017054c05580f902a602ac06e825b1dae00340b9831d018606dc2f781e9027e062c00c804f00e208b405883f300d2008409382f1026a002c07087088017027406e817302a602ac027800d063a0064038822d06da17bc0588229031604fc1c8825b03d2010427184cb1dae0d0c2f8817700ca11e400585911a6e170c0df8b1902de09240fd844b0d92110c2ba840f1baa310c0fe8df6813b054c06e85ef0156013c0068173063a08b4058825b013a06fc16540e18cda141c0ef409d82a6062c06e800d02e60c7400c80ab027e0ab41aa825b03d217bc02780710082138c76b8343013a030c11681f70f2e038438d866f147a1a5451b40e186ce199c3858199125204640704041809e133418e8041017e0e442bb417382a602ac12d818b003216240b9804f03ca01c411b81f718920b2a0b9c19702a503760a9818b038603740b981a50c62201a0b9c153031604ec15440dd82a6062c06e813b109503760a9818b01ba20020b3c20502cd03fe01d801e810702942d9401982a602ac74c80ab036e04ec0418019079a03fc2004167859a304209bc139026e29320a2c00702d207ca01ac1bb0069046e08d81a1128217144a4411f858e00e2073c0c1087502a62ce83a8813702a45994097813607da039c0a5029100ee0558152806b04040ed402980520fa41f380ab00fa00d42da80a50b120ca42e8838d01b237b47098e211c3631c435181ad191900d603e8405062a) (ReplayFast.packedGroup 5 0x4e0a9800301fa00241e5815b00c2153406380a51892003400387a7002a04bc25381f8800700240018001020e0424033800d0371000e0098003001a028c00481b88027054c062814d07aa069c069819d036e06cc0e98cbb03c60344040877f0381000e0a987a700060004009810701a200240848067003e005636888cf1c4d000e31f800d0012001c0a987a7000605446528dab002a162400b84db03da046c057878c802f054c060800d000605446d585890f4e053c0c9838502260ecc0048007005201e426580170212074c06680191e3e0e741a8824300e1005e00681511b56054c01481b30b1200543d38ca50012001c08d801700361b4437f80e680371e340b582ea802f054c014800d18920fac36880250f19000e0068009000e054c00e8003002e04b401481b700360c940c187b9025207240fa401b8b1204b4003810b0236051468d4017801a002400d80068007054c00e8009018215bc297849509b636bc001812b025227b42f680490f72005c08080231b560a4c015824b0a9e0e6c2c18e5b07ce2902015c00d0012001c09b8077087200c2011c36b001a05940428e25064a0d1c17c401d8d660034004800702a61e9c00e8f9b0b123c1c6d5813700da01dc756816d1aae0ae4020401d801a0024003801b025a027200bc10702a61d240864001813200340a980c50002005c700801d19b2075403e88511a5205a4711803b03fe377200ec001001a030c082801d02a60fa400b8e311a52030c7008037018a01f40b48e2300461ac41dd8e4b074e082c015402380aa191200bc15307ce00d40a9807b0046000401b83e9018a020400681bb00fa214407a802f001a04140ea811301b2005c0198d2102d2385401d805b1bad00ee08a800d05ce0542019c0d918e1005e006810503aa322462d8169191e082c6398017014d000601b815301b2000402c8051007500be06c85b5005e00cc64c840f195500ee03e8e0100760564694820b00a60adc014854f008900ee0b18e22806f054c1f383e91c7637ec7168d9d193a040466b80370336000201bc15307ce37ec1f48e2d1c76367464e81ff1bb201f4062800d003a05f442886ef1a4639040b48e1d05ce01ac0ec8076806710a4017818518e2105472440019abe02640a9803b006e356c01983e71aba00042088c671aa61a8c2168cb0806f0fa46048149189208446a140339812085c6a9403180ee04dc6a8402d86aa04bc013811d033d009e4b284bb12d9009605780f2803f18fc12c401785ca0542007c03b09710026060801f0012013c0a983e300f1002600f80c1009e3ac40048063006e003c1f38078801f0234006808a8013))) (q (q (ReplayFast.packedGroup 3 0x16542968003175233241d483ca802b00340398003001a054c0008189017a002c0038bcb018a1d3416381b4801b002400a40038002002c5b1808f001a000c1f380c10b1a0056000801380160322006c00100162d8c047800307ce030473880a500fd000e0c480010016023c006808907b22e2c07b8002801b00040058b630241000e06480018002004c0c081528003000c04d800d0012001c0d58001014a04bc0d080268003000c04d800d0012001c00081070212019c1aa802d06ce009c4b14013800600240a980c10f4e03f462481bf0796024c2a685af002601e41f48029020e04240658433004202fc35e8f2f1c09) (ReplayFast.packedGroup 2 0x1405483b303da036c0034019802e031400680a5002a0dac00580191f5a054200cc001002610dc3688017018a1d340078015001a02942da81c709321664005800301d6001e000857906d6001c09c80df048a1d540e5830a802f062400640138002020c009400f800614b400b81d107ba003c0ab40178002)) (q (ReplayFast.packedGroup 1 0x401c80038002002c001859d010602da001c00902a6000400a800d014a16d42be800f038e005c24c80130b32000c00580c50e9a006435b804b0796) (ReplayFast.packedGroup 0 0x5000600440004003800603ca000c00100060a92002c1a90003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24376 : (runProg 6 (evenMask 217) (s24376,get4 s24376 0) p24376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h52 h60 h64 h78 h79 h80 h84 h88 h103 h104 h106 h116 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u60 (R u52 (R u20 Z2637 20) 52) 60)
  have u50 := (R u60 (R u52 (R u20 Z2643 20) 52) 60)
  have u56 := (R u60 (R u52 (R u20 Z2646 20) 52) 60)
  have u36 := (R u60 (R u52 (R u20 Z2648 20) 52) 60)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s24376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4757 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z997 20),(R Z5598 u36 36),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6768,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u60 (R u52 Z3067 52) 60),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u60 (R u52 Z3067 52) 60),(R u60 (R u52 Z3067 52) 60)⟩⟩,⟨⟨Z180,(R Z4909 u78 78),Z180,Z180⟩,⟨Z1204,(R Z5752 u126 126),Z1204,Z1204⟩,⟨Z2223,(R (R Z6974 u88 88) u104 104),Z2223,Z2223⟩,Z3540⟩,⟨⟨Z380,(R Z5047 u56 56),Z380,Z380⟩,⟨(R u60 Z1417 60),Z6030,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2385 45),(R Z7219 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3861⟩,⟨⟨Z605,(R Z5160 u78 78),Z605,Z605⟩,⟨(R u29 Z1568 29),Z6438,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2779,(R (R Z7504 u88 88) u104 104),Z2779,Z2779⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4811 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R Z5639 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1969,Z6809,Z1969,Z1969⟩,⟨Z3237,(R Z7709 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z262,(R Z4962 u56 56),Z262,Z262⟩,⟨Z1315,(R (R Z5788 u36 36) u126 126),Z1315,Z1315⟩,⟨(R u60 Z2248 60),(R Z7013 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3594⟩,⟨⟨Z478,(R Z5101 u78 78),Z478,Z478⟩,⟨Z1451,Z6116,Z1451,Z1451⟩,⟨Z2473,(R Z7256 u64 64),Z2473,Z2473⟩,Z3885⟩,⟨⟨(R u16 (R u15 Z778 15) 16),(R (R (R Z5188 u56 56) u78 78) u126 126),(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R Z1654 u88 88),(R Z6484 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2831,Z7528,Z2831,Z2831⟩,Z4422⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4852 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,(R (R Z5670 u36 36) u126 126),Z1121,Z1121⟩,⟨(R (R u103 Z2027 103) u104 104),Z6837,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7796 u64 64),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R Z299 u78 78),Z4997,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1355,(R (R (R Z5848 u56 56) u106 106) u126 126),Z1355,Z1355⟩,⟨(R u45 Z2306 45),Z7092,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3647⟩,⟨⟨Z542,(R (R Z5120 u78 78) u106 106),Z542,Z542⟩,⟨(R u93 Z1490 93),Z6222,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),Z7318,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z4080⟩,⟨⟨(R u16 Z797 16),(R Z5474 u106 106),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1754,Z6562,Z1754,Z1754⟩,⟨Z2942,(R Z7567 u88 88),Z2942,Z2942⟩,(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1158,(R (R Z5713 u36 36) u56 56),Z1158,Z1158⟩,⟨Z2152,(R Z6924 u104 104),Z2152,Z2152⟩,Z3427⟩,⟨⟨Z357,(R Z5020 u36 36),Z357,Z357⟩,⟨Z1388,Z5980,Z1388,Z1388⟩,⟨(R u109 Z2328 109),Z7174,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3735⟩,⟨⟨(R u16 Z570 16),(R Z5139 u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1507 29),Z6374,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2617 113),Z7380,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4154 u78 78)⟩,⟨⟨Z936,Z5541,Z936,Z936⟩,⟨Z1815,Z6692,Z1815,Z1815⟩,⟨Z3038,Z7625,Z3038,Z3038⟩,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4762 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1001 20),(R Z5606 u126 126),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1930,(R Z6778 u64 64),Z1930,Z1930⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7671 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z189,(R (R Z4914 u78 78) u106 106),Z189,Z189⟩,⟨(R u20 Z1213 20),(R (R Z5769 u36 36) u106 106),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2230,(R (R Z6981 u64 64) u88 88),Z2230,Z2230⟩,Z3566⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z5053 u56 56),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6052,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z7228 u88 88),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3873⟩,⟨⟨(R Z612 u80 80),(R (R Z5172 u78 78) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1583 93),(R Z6452 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2784 u126 126),(R (R Z7511 u64 64) u88 88),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z4334⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4821,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R (R Z5648 u56 56) u126 126),Z1095,Z1095⟩,⟨(R Z1973 u104 104),(R Z6817 u64 64),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3246,Z7725,Z3246,Z3246⟩⟩,⟨⟨Z273,(R Z4975 u56 56),Z273,Z273⟩,⟨Z1330,Z5802,Z1330,Z1330⟩,⟨(R u60 Z2261 60),Z7029,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3615⟩,⟨⟨(R Z506 u78 78),(R (R Z5105 u36 36) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1465 u84 84) u124 124),Z6130,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7271 u64 64) u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3990⟩,⟨⟨(R u16 (R u15 Z782 15) 16),Z5426,(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6502 u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2868,Z7537,Z2868,Z2868⟩,Z4452⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4857 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,(R Z5688 u106 106),Z1138,Z1138⟩,⟨(R (R (R Z2053 u36 36) u39 39) u56 56),Z6876,(R (R (R Z2053 u36 36) u39 39) u56 56),(R (R (R Z2053 u36 36) u39 39) u56 56)⟩,⟨Z3326,(R (R Z7811 u64 64) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z329,(R Z5002 u36 36),Z329,Z329⟩,⟨Z1359,(R Z5859 u56 56),Z1359,Z1359⟩,⟨(R u109 Z2315 109),(R (R Z7110 u88 88) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3690⟩,⟨⟨Z554,(R (R Z5125 u78 78) u126 126),Z554,Z554⟩,⟨(R u93 Z1495 93),Z6286,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),Z7327,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z4108 u56 56)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5489 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1762 u106 106),(R Z6610 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u60 Z2962 60),(R Z7576 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩,Z4536⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4889,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1174,(R Z5721 u56 56),Z1174,Z1174⟩,⟨Z2161,Z6946,Z2161,Z2161⟩,Z3456⟩,⟨⟨(R u16 Z362 16),(R Z5025 u56 56),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1395,Z5990,Z1395,Z1395⟩,⟨(R u45 Z2332 45),Z7181,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3758⟩,⟨⟨(R u16 Z577 16),(R (R Z5144 u56 56) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1527 93),(R Z6402 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2714 113),(R Z7489 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4166 u78 78)⟩,⟨⟨(R Z983 u84 84),(R (R Z5547 u36 36) u56 56),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1859,(R Z6723 u104 104),Z1859,Z1859⟩,⟨Z3044,(R (R Z7635 u88 88) u104 104),Z3044,Z3044⟩,Z4740⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4767 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u52 (R u20 Z1005 20) 52),(R (R Z5613 u36 36) u56 56),(R u52 (R u20 Z1005 20) 52),(R u52 (R u20 Z1005 20) 52)⟩,⟨Z1937,Z6797,Z1937,Z1937⟩,⟨(R Z3179 u64 64),(R (R Z7687 u64 64) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4919 u78 78) u126 126),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1281 93),(R Z5774 u36 36),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2238,(R Z6993 u104 104),Z2238,Z2238⟩,Z3574⟩,⟨⟨(R u65 Z441 65),(R Z5091 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1427 20),Z6064,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7233 u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3877⟩,⟨⟨(R Z617 u80 80),(R (R Z5177 u78 78) u106 106),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1604 u79 79),(R Z6460 u88 88),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R (R (R Z2808 u39 39) u51 51) u56 56),Z7515,(R (R (R Z2808 u39 39) u51 51) u56 56),(R (R (R Z2808 u39 39) u51 51) u56 56)⟩,Z4366⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4832,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,Z5657,Z1108,Z1108⟩,⟨(R u103 Z2016 103),(R Z6824 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z3261,(R (R Z7747 u64 64) u104 104),Z3261,Z3261⟩⟩,⟨⟨Z285,(R Z4984 u106 106),Z285,Z285⟩,⟨Z1342,Z5810,Z1342,Z1342⟩,⟨Z2277,(R Z7067 u64 64),Z2277,Z2277⟩,Z3632⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z5110 u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1477 29),Z6170,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),(R Z7291 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z4016⟩,⟨⟨(R u16 (R u15 Z786 15) 16),(R Z5439 u56 56),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6534,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7544 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4862 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),(R Z5700 u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6889 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3341,Z7830,Z3341,Z3341⟩⟩,⟨⟨(R u103 Z336 103),(R Z5008 u56 56),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1370,(R (R Z5871 u56 56) u126 126),Z1370,Z1370⟩,⟨(R u109 Z2319 109),Z7123,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3710⟩,⟨⟨(R Z561 u79 79),(R Z5129 u78 78),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1499 93),(R Z6354 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2556 113),(R Z7341 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z4134 u78 78)⟩,⟨⟨(R Z908 u50 50),Z5502,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R (R (R Z1788 u36 36) u39 39) u51 51),(R Z6624 u104 104),(R (R (R Z1788 u36 36) u39 39) u51 51),(R (R (R Z1788 u36 36) u39 39) u51 51)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7585,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,Z4550⟩⟩,⟨⟨⟨Z139,(R Z4894 u56 56),Z139,Z139⟩,⟨Z1193,(R (R Z5736 u106 106) u126 126),Z1193,Z1193⟩,⟨Z2199,Z6952,Z2199,Z2199⟩,Z3463⟩,⟨⟨Z366,(R Z5037 u106 106),Z366,Z366⟩,⟨Z1408,(R Z5998 u104 104),Z1408,Z1408⟩,⟨(R u45 Z2336 45),Z7202,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3816⟩,⟨⟨(R u16 Z584 16),(R (R (R Z5150 u36 36) u78 78) u106 106),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1554 29),Z6412,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2754,(R Z7493 u104 104),Z2754,Z2754⟩,(R (R Z4174 u56 56) u78 78)⟩,⟨⟨Z988,(R Z5555 u56 56),Z988,Z988⟩,⟨(R Z1868 u116 116),Z6750,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z3048 u124 124),(R Z7645 u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩,Z4746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4804,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u52 (R u20 Z1009 20) 52),(R Z5633 u106 106),(R u52 (R u20 Z1009 20) 52),(R u52 (R u20 Z1009 20) 52)⟩,⟨Z1956,Z6804,Z1956,Z1956⟩,⟨Z3211,Z7700,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z232 65),Z4957,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1293 93),(R (R Z5781 u36 36) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2242,(R Z7000 u64 64),Z2242,Z2242⟩,Z3579⟩,⟨⟨Z459,(R Z5096 u78 78),Z459,Z459⟩,⟨(R u60 (R u20 Z1433 20) 60),Z6082,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u16 Z2450 16),Z7243,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3881⟩,⟨⟨(R Z696 u13 13),(R Z5182 u78 78),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R Z1628 u64 64),(R Z6468 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u103 Z2821 103),(R Z7521 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4844,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1117,(R (R Z5665 u36 36) u106 106),Z1117,Z1117⟩,⟨(R u103 Z2023 103),(R Z6831 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z3300,(R Z7767 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R Z294 u78 78),(R Z4989 u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1348,(R (R Z5839 u56 56) u106 106),Z1348,Z1348⟩,⟨(R (R Z2292 u106 106) u124 124),Z7085,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3641⟩,⟨⟨(R u15 Z519 15),(R Z5115 u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u93 Z1486 93),(R Z6186 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),Z7310,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4062⟩,⟨⟨(R u16 Z791 16),Z5459,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R (R Z1735 u36 36) u50 50),Z6550,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R u113 Z2927 113),(R Z7551 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4506 u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4867 u36 36),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),(R Z5708 u36 36),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2138,Z6914,Z2138,Z2138⟩,⟨Z3359,(R Z7852 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z353,(R (R Z5014 u36 36) u106 106),Z353,Z353⟩,⟨Z1382,Z5966,Z1382,Z1382⟩,⟨(R u109 Z2323 109),(R (R Z7151 u64 64) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3722⟩,⟨⟨(R u16 Z566 16),(R (R Z5134 u56 56) u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1503 29),Z6366,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2613 113),Z7355,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4146 u78 78)⟩,⟨⟨(R Z931 u84 84),Z5527,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u103 Z1798 103),Z6648,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u60 Z3005 60),(R Z7604 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩,Z4620⟩⟩,⟨⟨⟨Z172,(R Z4900 u56 56),Z172,Z172⟩,⟨(R Z1198 u88 88),Z5742,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2214,Z6964,Z2214,Z2214⟩,Z3527⟩,⟨⟨(R u16 Z370 16),Z5042,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1412,Z6012,Z1412,Z1412⟩,⟨(R u109 Z2357 109),Z7212,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3854⟩,⟨⟨Z595,(R (R (R Z5155 u36 36) u78 78) u126 126),Z595,Z595⟩,⟨(R u29 Z1564 29),Z6422,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2764,(R Z7500 u64 64),Z2764,Z2764⟩,(R Z4186 u78 78)⟩,⟨⟨(R u52 (R u20 Z993 20) 52),Z5580,(R u52 (R u20 Z993 20) 52),(R u52 (R u20 Z993 20) 52)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6759,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u60 (R u52 Z3060 52) 60),(R Z7655 u88 88),(R u60 (R u52 Z3060 52) 60),(R u60 (R u52 Z3060 52) 60)⟩,(R Z4753 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4758 u36 36) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u52 (R u20 Z998 20) 52),(R Z5601 u106 106),(R u52 (R u20 Z998 20) 52),(R u52 (R u20 Z998 20) 52)⟩,⟨Z1924,Z6770,Z1924,Z1924⟩,⟨(R u60 (R u52 Z3072 52) 60),(R Z7668 u88 88),(R u60 (R u52 Z3072 52) 60),(R u60 (R u52 Z3072 52) 60)⟩⟩,⟨⟨Z182,(R Z4910 u78 78),Z182,Z182⟩,⟨(R u20 Z1206 20),(R (R Z5754 u36 36) u106 106),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2224,(R Z6975 u88 88),Z2224,Z2224⟩,Z3543⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5049 u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u20 Z1418 20),Z6036,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z7220,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3864⟩,⟨⟨Z606,(R (R Z5161 u56 56) u78 78),Z606,Z606⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6440,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R Z2781 u126 126),(R Z7505 u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z4322⟩⟩,⟨⟨⟨Z35,Z4812,Z35,Z35⟩,⟨(R u93 Z1082 93),(R Z5643 u56 56),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1970,(R Z6810 u104 104),Z1970,Z1970⟩,⟨Z3242,(R (R Z7711 u64 64) u104 104),Z3242,Z3242⟩⟩,⟨⟨Z263,(R Z4964 u126 126),Z263,Z263⟩,⟨Z1316,(R Z5797 u106 106),Z1316,Z1316⟩,⟨(R u60 Z2252 60),(R Z7014 u104 104),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3596⟩,⟨⟨Z479,(R Z5102 u78 78),Z479,Z479⟩,⟨(R (R Z1461 u84 84) u124 124),Z6120,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z7264 u64 64),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3886⟩,⟨⟨(R u16 (R u15 Z779 15) 16),(R (R Z5189 u56 56) u78 78),(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R Z1655 u80 80),(R Z6486 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u103 Z2832 103),(R Z7531 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4426⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4853,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,(R Z5671 u36 36),Z1127,Z1127⟩,⟨(R (R u103 Z2028 103) u104 104),Z6846,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7800 u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z300,(R Z4998 u56 56),Z300,Z300⟩,⟨Z1356,(R Z5853 u56 56),Z1356,Z1356⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7093,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3651⟩,⟨⟨Z546,(R Z5121 u78 78),Z546,Z546⟩,⟨(R u93 Z1491 93),Z6224,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),(R Z7319 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z4088⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5477 u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1759 u106 106),Z6564,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2946,(R (R Z7570 u88 88) u104 104),Z2946,Z2946⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4883 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1169,(R (R Z5715 u36 36) u126 126),Z1169,Z1169⟩,⟨Z2156,Z6925,Z2156,Z2156⟩,Z3433⟩,⟨⟨Z359,(R Z5022 u106 106),Z359,Z359⟩,⟨Z1391,(R Z5982 u88 88),Z1391,Z1391⟩,⟨Z2329,(R Z7176 u88 88),Z2329,Z2329⟩,Z3737⟩,⟨⟨(R u16 Z571 16),(R (R Z5141 u78 78) u106 106),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1508 29),Z6382,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2626 u116 116),Z7381,(R Z2626 u116 116),(R Z2626 u116 116)⟩,(R Z4156 u78 78)⟩,⟨⟨(R u20 Z941 20),(R (R Z5544 u36 36) u106 106),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1846,Z6704,Z1846,Z1846⟩,⟨Z3041,Z7630,Z3041,Z3041⟩,(R (R Z4714 u56 56) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4763 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z1002 20) 52),(R (R Z5610 u36 36) u106 106),(R u52 (R u20 Z1002 20) 52),(R u52 (R u20 Z1002 20) 52)⟩,⟨Z1931,Z6793,Z1931,Z1931⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7679 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4915 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1218 20),(R (R (R Z5770 u36 36) u56 56) u106 106),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2235,Z6985,Z2235,Z2235⟩,Z3569⟩,⟨⟨Z406,(R Z5056 u126 126),Z406,Z406⟩,⟨(R u60 Z1423 60),(R Z6054 u88 88),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2409 109),(R Z7229 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3874⟩,⟨⟨(R Z613 u80 80),(R (R Z5173 u78 78) u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1590 93),(R Z6454 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2785 u126 126),Z7512,(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4336⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4822 u56 56),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1096,(R Z5649 u56 56),Z1096,Z1096⟩,⟨(R Z1974 u104 104),(R Z6818 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3258,Z7730,Z3258,Z3258⟩⟩,⟨⟨Z276,Z4978,Z276,Z276⟩,⟨Z1333,(R Z5803 u56 56),Z1333,Z1333⟩,⟨(R Z2264 u36 36),(R Z7030 u64 64),(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3616⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z5106 u78 78),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨(R u29 Z1469 29),Z6150,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7275,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3998⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R Z5433 u36 36),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6504 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2887 u104 104) u116 116),(R Z7538 u64 64),(R (R Z2887 u104 104) u116 116),(R (R Z2887 u104 104) u116 116)⟩,(R Z4454 u56 56)⟩⟩,⟨⟨⟨Z87,Z4858,Z87,Z87⟩,⟨Z1139,Z5693,Z1139,Z1139⟩,⟨(R (R (R Z2055 u36 36) u39 39) u56 56),(R Z6882 u64 64),(R (R (R Z2055 u36 36) u39 39) u56 56),(R (R (R Z2055 u36 36) u39 39) u56 56)⟩,⟨Z3333,(R (R Z7816 u64 64) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u103 Z330 103),(R Z5005 u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1360,(R (R Z5864 u56 56) u126 126),Z1360,Z1360⟩,⟨(R u109 Z2316 109),(R Z7113 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3691⟩,⟨⟨Z558,(R Z5126 u78 78),Z558,Z558⟩,⟨(R u93 Z1496 93),Z6288,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2553 113),Z7330,(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R Z4114 u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5494,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1763 u106 106),(R Z6618 u104 104),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2965,(R (R Z7577 u64 64) u88 88),Z2965,Z2965⟩,(R Z4538 u56 56)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4890 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,(R Z5732 u106 106),Z1186,Z1186⟩,⟨Z2189,(R Z6947 u88 88),Z2189,Z2189⟩,Z3458⟩,⟨⟨Z363,(R Z5027 u126 126),Z363,Z363⟩,⟨Z1396,Z5992,Z1396,Z1396⟩,⟨(R u45 Z2333 45),Z7183,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3762⟩,⟨⟨(R u16 Z578 16),(R (R Z5146 u78 78) u126 126),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1528 93),(R Z6404 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2719 113),Z7490,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4168 u78 78)⟩,⟨⟨(R Z984 u84 84),(R (R Z5549 u36 36) u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6736 u88 88),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z3045,(R Z7636 u88 88),Z3045,Z3045⟩,Z4742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1006 20),(R (R Z5615 u36 36) u126 126),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1940,(R Z6798 u104 104),Z1940,Z1940⟩,⟨(R Z3181 u64 64),Z7694,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4920 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1286 93),(R (R Z5775 u36 36) u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2239,Z6994,Z2239,Z2239⟩,Z3575⟩,⟨⟨(R u65 Z446 65),(R (R Z5092 u36 36) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z6066,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u109 Z2420 109),(R Z7235 u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3878⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5178 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R (R Z6462 u88 88) u104 104),Z1606,Z1606⟩,⟨(R u103 Z2816 103),Z7517,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z4370⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4833,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1111,Z5658,Z1111,Z1111⟩,⟨(R u103 Z2019 103),(R Z6826 u88 88),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z3263,Z7760,Z3263,Z3263⟩⟩,⟨⟨Z286,Z4985,Z286,Z286⟩,⟨Z1344,(R (R Z5812 u56 56) u126 126),Z1344,Z1344⟩,⟨Z2286,Z7082,Z2286,Z2286⟩,Z3633⟩,⟨⟨(R (R Z511 u78 78) u106 106),(R (R Z5111 u56 56) u78 78),(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6178,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2509 113),Z7307,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z4042 u126 126)⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R Z5444 u36 36),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6536,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R Z7545 u64 64) u104 104),(R (R (R Z2891 u88 88) u104 104) u116 116),(R (R (R Z2891 u88 88) u104 104) u116 116)⟩,Z4480⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4863 u36 36),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),Z5701,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6893 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3351,(R Z7831 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u103 Z342 103),(R Z5010 u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1376,Z5954,Z1376,Z1376⟩,⟨(R u109 Z2320 109),Z7125,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3715⟩,⟨⟨(R Z563 u79 79),(R (R Z5131 u78 78) u106 106),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1500,(R Z6355 u88 88),Z1500,Z1500⟩,⟨(R u113 Z2557 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,(R Z4138 u78 78)⟩,⟨⟨Z926,(R Z5511 u36 36),Z926,Z926⟩,⟨(R (R Z1789 u36 36) u51 51),Z6636,(R (R Z1789 u36 36) u51 51),(R (R Z1789 u36 36) u51 51)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7586,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩,Z4552⟩⟩,⟨⟨⟨Z141,(R Z4896 u126 126),Z141,Z141⟩,⟨(R Z1195 u88 88),Z5738,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2209,(R Z6958 u64 64),Z2209,Z2209⟩,Z3465⟩,⟨⟨(R u16 Z367 16),(R (R Z5038 u56 56) u106 106),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1409,(R Z6000 u104 104),Z1409,Z1409⟩,⟨(R u45 Z2337 45),(R Z7203 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3823⟩,⟨⟨Z589,(R (R Z5151 u36 36) u78 78),Z589,Z589⟩,⟨(R u29 Z1555 29),Z6416,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2757 u50 50) u56 56),Z7494,(R (R Z2757 u50 50) u56 56),(R (R Z2757 u50 50) u56 56)⟩,(R (R Z4176 u56 56) u78 78)⟩,⟨⟨(R u20 Z990 20),Z5572,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6752 u88 88),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z3049 u124 124),(R Z7647 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R Z4747 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4807,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,(R (R Z5634 u56 56) u106 106),Z1042,Z1042⟩,⟨Z1960,(R Z6805 u64 64),Z1960,Z1960⟩,⟨(R Z3233 u64 64),Z7702,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z244,(R Z4959 u106 106),Z244,Z244⟩,⟨(R u93 Z1299 93),(R Z5782 u36 36),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2243,Z7007,Z2243,Z2243⟩,Z3589⟩,⟨⟨Z471,(R Z5097 u78 78),Z471,Z471⟩,⟨Z1440,Z6092,Z1440,Z1440⟩,⟨(R u16 Z2453 16),Z7245,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3882⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R Z5183 u56 56) u78 78),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨Z1639,(R Z6474 u88 88),Z1639,Z1639⟩,⟨Z2822,Z7522,Z2822,Z2822⟩,(R Z4406 u56 56)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4845 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R Z5666 u36 36),Z1118,Z1118⟩,⟨(R (R u103 Z2024 103) u104 104),Z6832,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z3310,(R (R Z7775 u64 64) u104 104),Z3310,Z3310⟩⟩,⟨⟨(R Z295 u78 78),Z4990,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1349,(R (R Z5843 u56 56) u106 106),Z1349,Z1349⟩,⟨(R Z2293 u124 124),Z7086,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3642⟩,⟨⟨(R u15 Z531 15),(R Z5116 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1487 93),(R Z6188 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),(R Z7312 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z4066⟩,⟨⟨(R u16 Z792 16),(R Z5467 u36 36),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R (R Z1736 u36 36) u50 50),Z6554,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,⟨(R u113 Z2928 113),Z7559,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4512⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4871,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,(R (R Z5710 u36 36) u106 106),Z1148,Z1148⟩,⟨Z2145,(R Z6916 u64 64),Z2145,Z2145⟩,Z3375⟩,⟨⟨Z354,(R Z5016 u36 36),Z354,Z354⟩,⟨Z1383,Z5974,Z1383,Z1383⟩,⟨(R u109 Z2324 109),Z7155,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3726⟩,⟨⟨Z567,(R (R Z5136 u78 78) u126 126),Z567,Z567⟩,⟨(R u29 Z1504 29),Z6368,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2614 113),(R Z7361 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4148 u78 78)⟩,⟨⟨(R Z932 u84 84),(R Z5532 u36 36),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1799,Z6680,Z1799,Z1799⟩,⟨(R u60 Z3006 60),(R Z7605 u104 104),(R u60 Z3006 60),(R u60 Z3006 60)⟩,(R Z4656 u106 106)⟩⟩,⟨⟨⟨Z174,(R Z4906 u78 78),Z174,Z174⟩,⟨(R Z1199 u88 88),(R Z5743 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2217,(R Z6970 u64 64),Z2217,Z2217⟩,Z3528⟩,⟨⟨(R u16 Z371 16),(R Z5043 u56 56),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1413,Z6016,Z1413,Z1413⟩,⟨(R (R (R Z2381 u78 78) u106 106) u126 126),Z7213,(R (R (R Z2381 u78 78) u106 106) u126 126),(R (R (R Z2381 u78 78) u106 106) u126 126)⟩,Z3858⟩,⟨⟨Z599,(R (R Z5156 u36 36) u78 78),Z599,Z599⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6424,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2772,(R Z7501 u88 88),Z2772,Z2772⟩,(R Z4188 u78 78)⟩,⟨⟨(R u20 Z994 20),(R Z5588 u36 36),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u109 Z1905 109),Z6761,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u60 (R u52 Z3061 52) 60),(R (R Z7659 u64 64) u88 88),(R u60 (R u52 Z3061 52) 60),(R u60 (R u52 Z3061 52) 60)⟩,(R Z4754 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4759 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z999 20) 52),Z5603,(R u52 (R u20 Z999 20) 52),(R u52 (R u20 Z999 20) 52)⟩,⟨Z1925,Z6776,Z1925,Z1925⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7669 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z185,(R (R Z4911 u36 36) u78 78),Z185,Z185⟩,⟨(R u20 Z1207 20),(R (R Z5757 u36 36) u56 56),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2225,(R Z6977 u88 88),Z2225,Z2225⟩,Z3563⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5050,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1420 60),Z6046,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2394 45),Z7224,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3866⟩,⟨⟨Z607,(R (R Z5163 u78 78) u126 126),Z607,Z607⟩,⟨(R u93 Z1580 93),Z6444,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2782 u126 126),(R Z7509 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4815,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R Z5645 u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1971 u104 104),Z6811,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3244,Z7715,Z3244,Z3244⟩⟩,⟨⟨Z267,Z4965,Z267,Z267⟩,⟨Z1328,(R (R Z5798 u56 56) u106 106),Z1328,Z1328⟩,⟨(R u60 Z2254 60),Z7019,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3613⟩,⟨⟨Z488,(R Z5103 u78 78),Z488,Z488⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6122 u88 88),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2484 u80 80),(R Z7269 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,(R Z3978 u78 78)⟩,⟨⟨(R u16 (R u15 Z780 15) 16),(R (R Z5192 u78 78) u126 126),(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6488 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u103 Z2833 103),Z7532,(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4430 u36 36)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,Z5675,Z1128,Z1128⟩,⟨(R u103 Z2029 103),(R (R Z6862 u64 64) u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3318,(R Z7809 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z308 15),(R Z5000 u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1357,(R Z5855 u126 126),Z1357,Z1357⟩,⟨(R u109 Z2313 109),(R Z7094 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3675⟩,⟨⟨Z547,(R Z5122 u78 78),Z547,Z547⟩,⟨(R u93 Z1492 93),(R Z6246 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2518 113),(R Z7320 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z4096 u106 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5479 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1760 u106 106),(R Z6572 u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2958 60),(R Z7571 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4532⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4884 u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1170,(R Z5716 u36 36),Z1170,Z1170⟩,⟨Z2157,Z6930,Z2157,Z2157⟩,Z3437⟩,⟨⟨Z360,Z5023,Z360,Z360⟩,⟨Z1392,(R Z5984 u88 88),Z1392,Z1392⟩,⟨(R u45 Z2330 45),Z7177,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3739⟩,⟨⟨(R u16 Z572 16),(R Z5142 u78 78),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u29 Z1509 29),Z6390,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2682 49),Z7395,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4162 u78 78) u106 106)⟩,⟨⟨Z979,(R Z5545 u36 36),Z979,Z979⟩,⟨Z1848,Z6713,Z1848,Z1848⟩,⟨Z3042,(R Z7631 u64 64),Z3042,Z3042⟩,(R Z4730 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4764 u56 56) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z1003 20),(R Z5611 u36 36),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1934,(R Z6794 u88 88),Z1934,Z1934⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7680 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4916 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1254,(R (R (R Z5772 u36 36) u106 106) u126 126),Z1254,Z1254⟩,⟨Z2236,Z6989,Z2236,Z2236⟩,Z3570⟩,⟨⟨(R u1 Z408 1),(R Z5089 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1424 20),(R Z6056 u88 88),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7230 u88 88) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3875⟩,⟨⟨(R Z614 u80 80),(R (R (R Z5174 u56 56) u78 78) u106 106),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1592 93),(R Z6456 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2786 u126 126),Z7513,(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z4352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4827,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,(R Z5652 u126 126),Z1101,Z1101⟩,⟨Z1975,(R (R Z6821 u88 88) u104 104),Z1975,Z1975⟩,⟨Z3259,(R Z7740 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z277,Z4980,Z277,Z277⟩,⟨Z1335,(R Z5807 u56 56),Z1335,Z1335⟩,⟨Z2273,Z7039,Z2273,Z2273⟩,Z3619⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R (R Z5108 u78 78) u106 106),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨(R u29 Z1470 29),Z6158,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),Z7276,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z4006⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z5434,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6508,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2888 u88 88) u116 116),(R Z7539 u104 104),(R (R Z2888 u88 88) u116 116),(R (R Z2888 u88 88) u116 116)⟩,(R Z4462 u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4859 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1140,(R Z5694 u56 56),Z1140,Z1140⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z6883 u64 64),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨Z3337,(R (R Z7817 u64 64) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z332,Z5006,Z332,Z332⟩,⟨Z1368,(R Z5865 u56 56),Z1368,Z1368⟩,⟨(R u109 Z2317 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3707⟩,⟨⟨(R Z559 u79 79),(R Z5127 u78 78),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1497 93),Z6350,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2554 113),(R Z7332 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z4118⟩,⟨⟨Z883,(R Z5499 u56 56),Z883,Z883⟩,⟨Z1765,(R Z6620 u104 104),Z1765,Z1765⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7580 u104 104),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,(R Z4546 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4892 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,(R Z5733 u106 106),Z1187,Z1187⟩,⟨Z2197,Z6949,Z2197,Z2197⟩,Z3460⟩,⟨⟨(R u16 Z364 16),Z5028,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1406,Z5994,Z1406,Z1406⟩,⟨(R u45 Z2334 45),Z7185,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3763⟩,⟨⟨(R u16 Z582 16),(R Z5147 u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1531 93),Z6408,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2720 113),Z7491,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4170 u78 78)⟩,⟨⟨(R Z985 u84 84),(R Z5550 u36 36),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1866 u104 104),(R Z6740 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z3046 u124 124),(R Z7640 u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩,(R Z4744 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4802,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u52 (R u20 Z1007 20) 52),(R Z5616 u36 36),(R u52 (R u20 Z1007 20) 52),(R u52 (R u20 Z1007 20) 52)⟩,⟨Z1943,Z6799,Z1943,Z1943⟩,⟨(R Z3182 u64 64),(R Z7696 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z4953,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),(R (R Z5777 u36 36) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2240,Z6998,Z2240,Z2240⟩,Z3577⟩,⟨⟨(R u65 Z447 65),(R Z5093 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1429 60),(R Z6070 u104 104),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7236 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3879⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5179 u56 56) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u16 Z1620 16),(R (R Z6464 u88 88) u104 104),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u103 Z2819 103),Z7519,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z4374⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4838,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5661 u126 126),Z1114,Z1114⟩,⟨(R u103 Z2021 103),(R Z6827 u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3298,Z7761,Z3298,Z3298⟩⟩,⟨⟨Z289,Z4986,Z289,Z289⟩,⟨Z1346,(R Z5813 u56 56),Z1346,Z1346⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7083 u88 88),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3635⟩,⟨⟨Z512,(R (R Z5113 u78 78) u126 126),Z512,Z512⟩,⟨(R u93 Z1484 93),Z6182,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),(R Z7308 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z4050 u78 78)⟩,⟨⟨(R u16 Z788 16),Z5449,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6538 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u116 116),Z7549,(R (R (R Z2892 u88 88) u104 104) u116 116),(R (R (R Z2892 u88 88) u104 104) u116 116)⟩,Z4492⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4864 u36 36) u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1144 u88 88),(R Z5704 u56 56),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6905 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3352,Z7846,Z3352,Z3352⟩⟩,⟨⟨(R u103 Z345 103),Z5011,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1380,Z5958,Z1380,Z1380⟩,⟨(R u109 Z2321 109),Z7126,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3716⟩,⟨⟨(R Z564 u79 79),(R Z5132 u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1501 29),(R Z6356 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2558 113),Z7346,(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R Z4142 u78 78)⟩,⟨⟨Z927,Z5516,Z927,Z927⟩,⟨(R u103 Z1796 103),Z6640,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7595,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4897,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1196 u88 88),(R Z5739 u56 56),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2210,Z6961,Z2210,Z2210⟩,Z3488⟩,⟨⟨(R u16 Z368 16),(R (R Z5040 u106 106) u126 126),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1410,Z6004,Z1410,Z1410⟩,⟨(R u45 Z2338 45),(R Z7207 u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3824⟩,⟨⟨Z593,(R (R Z5152 u36 36) u78 78),Z593,Z593⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z6418 u104 104),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2760 u50 50) u56 56),Z7498,(R (R Z2760 u50 50) u56 56),(R (R Z2760 u50 50) u56 56)⟩,(R (R Z4182 u78 78) u126 126)⟩,⟨⟨(R u20 Z991 20),(R Z5577 u56 56),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1870 u104 104) u116 116),Z6753,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z3050 u124 124),(R Z7649 u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩,(R Z4749 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4808,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),(R Z5637 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1967,(R Z6806 u88 88),Z1967,Z1967⟩,⟨(R Z3234 u64 64),(R Z7704 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z247,Z4960,Z247,Z247⟩,⟨Z1304,(R (R (R Z5784 u36 36) u56 56) u126 126),Z1304,Z1304⟩,⟨(R u60 Z2245 60),(R Z7008 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3591⟩,⟨⟨Z472,(R (R Z5098 u56 56) u78 78),Z472,Z472⟩,⟨Z1442,Z6096,Z1442,Z1442⟩,⟨(R Z2456 u64 64),Z7250,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3883⟩,⟨⟨(R u16 (R u15 Z731 15) 16),(R (R Z5185 u78 78) u126 126),(R u16 (R u15 Z731 15) 16),(R u16 (R u15 Z731 15) 16)⟩,⟨Z1645,(R Z6480 u88 88),Z1645,Z1645⟩,⟨(R u103 Z2823 103),(R Z7523 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R Z4414 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4849 u36 36),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1119,(R Z5667 u36 36),Z1119,Z1119⟩,⟨(R (R u103 Z2025 103) u104 104),Z6834,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7779,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4992 u36 36),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1353,(R (R Z5845 u106 106) u126 126),Z1353,Z1353⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7087 u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3644⟩,⟨⟨Z536,(R (R Z5117 u36 36) u78 78),Z536,Z536⟩,⟨(R u93 Z1488 93),Z6208,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),Z7313,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z4070⟩,⟨⟨(R u16 Z794 16),(R Z5468 u36 36),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1750,Z6556,Z1750,Z1750⟩,⟨(R u113 Z2933 113),Z7564,(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4514 u36 36)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4872 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,(R Z5711 u36 36),Z1154,Z1154⟩,⟨Z2150,Z6918,Z2150,Z2150⟩,Z3385⟩,⟨⟨(R u16 Z355 16),(R (R Z5017 u36 36) u56 56),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1384,Z5976,Z1384,Z1384⟩,⟨(R u109 Z2325 109),Z7156,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3729⟩,⟨⟨Z568,(R Z5137 u78 78),Z568,Z568⟩,⟨(R u29 Z1505 29),(R Z6370 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2615 113),(R Z7369 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4150 u36 36) u78 78)⟩,⟨⟨(R Z933 u84 84),Z5537,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u103 Z1808 103),Z6682,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u60 Z3009 60),(R (R Z7611 u64 64) u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R (R Z4666 u106 106) u126 126)⟩⟩,⟨⟨⟨Z176,(R Z4907 u78 78),Z176,Z176⟩,⟨(R u20 Z1202 20),(R Z5745 u126 126),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2219,(R Z6971 u88 88),Z2219,Z2219⟩,Z3531⟩,⟨⟨Z372,(R Z5045 u126 126),Z372,Z372⟩,⟨(R u20 Z1415 20),Z6020,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2382,(R Z7214 u64 64),Z2382,Z2382⟩,Z3859⟩,⟨⟨Z600,(R (R Z5158 u78 78) u106 106),Z600,Z600⟩,⟨(R u29 Z1566 29),Z6430,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2773,(R Z7502 u88 88),Z2773,Z2773⟩,Z4314⟩,⟨⟨(R u20 Z995 20),Z5593,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u109 Z1906 109),(R Z6763 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u60 Z3062 60),(R (R Z7660 u88 88) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩,(R Z4755 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4761 u78 78) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1000 20),(R Z5604 u56 56),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1928,Z6777,Z1928,Z1928⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7670 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4912 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1212 20),(R (R Z5768 u36 36) u106 106),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2229,(R Z6980 u88 88),Z2229,Z2229⟩,Z3564⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5052 u56 56) u126 126),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1421 20),Z6050,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z7227 u88 88),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3868⟩,⟨⟨Z611,(R Z5164 u78 78),Z611,Z611⟩,⟨(R u93 Z1581 93),(R Z6450 u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2783,(R Z7510 u88 88),Z2783,Z2783⟩,(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4820,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1091,Z5646,Z1091,Z1091⟩,⟨(R Z1972 u104 104),Z6815,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3245,Z7716,Z3245,Z3245⟩⟩,⟨⟨Z269,Z4974,Z269,Z269⟩,⟨Z1329,(R (R Z5800 u106 106) u126 126),Z1329,Z1329⟩,⟨(R u60 Z2258 60),Z7028,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3614⟩,⟨⟨Z499,(R Z5104 u78 78),Z499,Z499⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z6124 u88 88),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7270 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,(R Z3980 u78 78)⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z5420,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6496,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2835,Z7536,Z2835,Z2835⟩,(R Z4442 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4855 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1131,(R Z5676 u56 56),Z1131,Z1131⟩,⟨(R (R (R Z2051 u36 36) u39 39) u56 56),Z6875,(R (R (R Z2051 u36 36) u39 39) u56 56),(R (R (R Z2051 u36 36) u39 39) u56 56)⟩,⟨Z3322,(R Z7810 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R Z323 u39 39),Z5001,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1358,Z5856,Z1358,Z1358⟩,⟨(R u109 Z2314 109),(R Z7107 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3689⟩,⟨⟨Z548,(R (R Z5123 u56 56) u78 78),Z548,Z548⟩,⟨(R u93 Z1493 93),Z6284,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),Z7323,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z4104⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5480,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,(R Z6604 u104 104),Z1761,Z1761⟩,⟨(R u60 Z2959 60),(R Z7575 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4885 u56 56) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1172,Z5720,Z1172,Z1172⟩,⟨Z2159,(R Z6931 u64 64),Z2159,Z2159⟩,Z3452⟩,⟨⟨(R u16 Z361 16),Z5024,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1394,Z5988,Z1394,Z1394⟩,⟨(R u45 Z2331 45),(R Z7180 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3756⟩,⟨⟨(R u16 Z576 16),(R Z5143 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1510 29),Z6392,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2708 113),(R Z7397 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4164 u78 78) u106 106)⟩,⟨⟨Z980,(R Z5546 u36 36),Z980,Z980⟩,⟨Z1853,(R Z6719 u88 88),Z1853,Z1853⟩,⟨Z3043,(R Z7634 u88 88),Z3043,Z3043⟩,(R Z4733 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4766 u78 78) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z1004 20) 52),(R Z5612 u36 36),(R u52 (R u20 Z1004 20) 52),(R u52 (R u20 Z1004 20) 52)⟩,⟨Z1936,Z6795,Z1936,Z1936⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7686 u64 64) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4917 u56 56) u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u29 Z1255 29),(R (R Z5773 u36 36) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2237,(R Z6991 u64 64),Z2237,Z2237⟩,Z3572⟩,⟨⟨(R u65 Z434 65),(R Z5090 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1426 60),Z6062,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2411 109),(R Z7231 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3876⟩,⟨⟨(R Z616 u80 80),(R (R (R Z5176 u78 78) u106 106) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1594 93),(R Z6458 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2787,(R Z7514 u104 104),Z2787,Z2787⟩,(R Z4362 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4828 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1107,(R Z5653 u36 36),Z1107,Z1107⟩,⟨(R Z1976 u104 104),(R Z6822 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3260,(R Z7746 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z283,(R Z4981 u36 36),Z283,Z283⟩,⟨Z1337,(R Z5809 u126 126),Z1337,Z1337⟩,⟨Z2275,Z7054,Z2275,Z2275⟩,Z3620⟩,⟨⟨(R Z509 u106 106),(R Z5109 u78 78),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1473 29),Z6160,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),Z7284,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z4008⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z5438,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6524,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),(R Z7543 u104 104),(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩,Z4466⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4861 u36 36) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,(R Z5698 u56 56),Z1141,Z1141⟩,⟨(R u45 Z2084 45),Z6887,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3339,Z7825,Z3339,Z3339⟩⟩,⟨⟨(R u103 Z333 103),Z5007,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1369,(R Z5868 u126 126),Z1369,Z1369⟩,⟨(R u109 Z2318 109),Z7121,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3708⟩,⟨⟨(R Z560 u79 79),(R (R Z5128 u36 36) u78 78),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1498 93),Z6352,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2555 113),(R Z7340 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z4130 u78 78)⟩,⟨⟨(R u20 Z894 20),(R Z5501 u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R (R Z1786 u36 36) u39 39) u51 51),(R Z6622 u104 104),(R (R (R Z1786 u36 36) u39 39) u51 51),(R (R (R Z1786 u36 36) u39 39) u51 51)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7583,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩,(R Z4548 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4893,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1192,(R (R Z5734 u56 56) u106 106),Z1192,Z1192⟩,⟨Z2198,(R Z6951 u104 104),Z2198,Z2198⟩,Z3462⟩,⟨⟨Z365,(R Z5036 u106 106),Z365,Z365⟩,⟨Z1407,Z5996,Z1407,Z1407⟩,⟨(R u45 Z2335 45),(R Z7187 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3811⟩,⟨⟨(R u16 Z583 16),(R (R Z5148 u36 36) u78 78),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1553,Z6410,Z1553,Z1553⟩,⟨Z2734,Z7492,Z2734,Z2734⟩,(R Z4172 u78 78)⟩,⟨⟨(R Z986 u84 84),Z5554,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6747 u64 64),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z3047 u124 124),(R Z7641 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩,Z4745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4803 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 (R u20 Z1008 20) 52),(R Z5621 u56 56),(R u52 (R u20 Z1008 20) 52),(R u52 (R u20 Z1008 20) 52)⟩,⟨Z1949,Z6803,Z1949,Z1949⟩,⟨Z3183,Z7698,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z226 65),(R Z4956 u36 36),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),(R (R Z5779 u36 36) u56 56),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2241,Z6999,Z2241,Z2241⟩,Z3578⟩,⟨⟨Z455,(R (R Z5095 u78 78) u106 106),Z455,Z455⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6076,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2435,Z7241,Z2435,Z2435⟩,Z3880⟩,⟨⟨(R u16 Z682 16),(R (R Z5181 u78 78) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u16 Z1623 16),(R Z6466 u88 88),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2820,Z7520,Z2820,Z2820⟩,Z4378⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4843,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,Z5662,Z1116,Z1116⟩,⟨(R u103 Z2022 103),(R (R Z6828 u64 64) u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3299,(R Z7762 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z292,(R Z4987 u56 56),Z292,Z292⟩,⟨Z1347,(R Z5838 u106 106),Z1347,Z1347⟩,⟨(R (R Z2291 u106 106) u124 124),Z7084,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3639⟩,⟨⟨(R u15 Z518 15),(R Z5114 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u93 Z1485 93),Z6184,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),Z7309,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z4052 u78 78)⟩,⟨⟨(R u16 Z789 16),(R Z5454 u36 36),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1712,Z6544,Z1712,Z1712⟩,⟨(R u113 Z2921 113),Z7550,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4496⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4866 u36 36) u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),(R Z5707 u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2133 u106 106),(R Z6909 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3357,(R Z7847 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z347 u79 79),(R Z5012 u36 36),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1381,Z5962,Z1381,Z1381⟩,⟨(R u109 Z2322 109),(R Z7144 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3719⟩,⟨⟨Z565,(R Z5133 u78 78),Z565,Z565⟩,⟨(R u29 Z1502 29),Z6362,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2612 113),Z7351,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4144 u78 78)⟩,⟨⟨(R Z930 u84 84),(R Z5522 u36 36),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1797 103),Z6644,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2999,(R Z7596 u64 64),Z2999,Z2999⟩,Z4600⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4899 u56 56) u126 126),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1197 u88 88),(R Z5741 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2212,(R Z6963 u104 104),Z2212,Z2212⟩,Z3495⟩,⟨⟨Z369,(R Z5041 u106 106),Z369,Z369⟩,⟨Z1411,Z6010,Z1411,Z1411⟩,⟨(R u45 Z2339 45),Z7208,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3830⟩,⟨⟨Z594,(R (R (R Z5153 u36 36) u56 56) u78 78),Z594,Z594⟩,⟨(R u29 Z1557 29),(R Z6420 u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2763,Z7499,Z2763,Z2763⟩,(R (R Z4184 u78 78) u126 126)⟩,⟨⟨(R u20 Z992 20),(R Z5579 u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1871,Z6757,Z1871,Z1871⟩,⟨(R u60 (R u52 Z3054 52) 60),(R Z7650 u88 88),(R u60 (R u52 Z3054 52) 60),(R u60 (R u52 Z3054 52) 60)⟩,Z4750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4809 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z5638,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1968,Z6807,Z1968,Z1968⟩,⟨(R Z3235 u64 64),(R Z7707 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z261,Z4961,Z261,Z261⟩,⟨Z1307,(R (R Z5785 u36 36) u56 56),Z1307,Z1307⟩,⟨Z2246,(R Z7009 u104 104),Z2246,Z2246⟩,Z3593⟩,⟨⟨Z475,(R (R Z5100 u78 78) u126 126),Z475,Z475⟩,⟨Z1445,Z6114,Z1445,Z1445⟩,⟨Z2467,Z7254,Z2467,Z2467⟩,Z3884⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z5186 u78 78),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6482 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u103 Z2829 103),Z7524,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4418⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4850,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1120,(R (R Z5668 u36 36) u56 56),Z1120,Z1120⟩,⟨(R (R u103 Z2026 103) u104 104),Z6836,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7788,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R Z298 u78 78),Z4996,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1354,(R Z5846 u106 106),Z1354,Z1354⟩,⟨(R u45 Z2298 45),Z7088,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3645⟩,⟨⟨Z541,(R Z5118 u78 78),Z541,Z541⟩,⟨(R u93 Z1489 93),Z6214,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),Z7317,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z4078⟩,⟨⟨(R u16 Z795 16),(R (R Z5469 u36 36) u56 56),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1751,Z6560,Z1751,Z1751⟩,⟨(R u113 Z2939 113),(R Z7565 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4526 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4874 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1155,(R Z5712 u36 36),Z1155,Z1155⟩,⟨Z2151,Z6923,Z2151,Z2151⟩,Z3386⟩,⟨⟨Z356,(R (R Z5019 u36 36) u126 126),Z356,Z356⟩,⟨Z1385,Z5978,Z1385,Z1385⟩,⟨(R u109 Z2326 109),Z7164,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3733⟩,⟨⟨Z569,(R (R Z5138 u36 36) u78 78),Z569,Z569⟩,⟨(R u29 Z1506 29),(R Z6372 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2616 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R Z4152 u36 36) u78 78)⟩,⟨⟨Z934,(R Z5540 u126 126),Z934,Z934⟩,⟨(R u103 Z1809 103),Z6684,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z3018,Z7615,Z3018,Z3018⟩,(R Z4704 u126 126)⟩⟩,⟨⟨⟨Z178,(R Z4908 u78 78),Z178,Z178⟩,⟨Z1203,Z5746,Z1203,Z1203⟩,⟨Z2220,(R Z6972 u88 88),Z2220,Z2220⟩,Z3536⟩,⟨⟨(R u16 Z373 16),Z5046,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1416,Z6024,Z1416,Z1416⟩,⟨(R u45 Z2383 45),Z7217,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3860⟩,⟨⟨Z601,(R Z5159 u78 78),Z601,Z601⟩,⟨(R u29 (R u15 Z1567 15) 29),Z6436,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨Z2776,(R Z7503 u88 88),Z2776,Z2776⟩,Z4316⟩,⟨⟨(R u52 (R u20 Z996 20) 52),(R Z5594 u56 56),(R u52 (R u20 Z996 20) 52),(R u52 (R u20 Z996 20) 52)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6766,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u60 (R u52 Z3066 52) 60),(R (R Z7662 u88 88) u104 104),(R u60 (R u52 Z3066 52) 60),(R u60 (R u52 Z3066 52) 60)⟩,(R Z4756 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24376 ok24376)
