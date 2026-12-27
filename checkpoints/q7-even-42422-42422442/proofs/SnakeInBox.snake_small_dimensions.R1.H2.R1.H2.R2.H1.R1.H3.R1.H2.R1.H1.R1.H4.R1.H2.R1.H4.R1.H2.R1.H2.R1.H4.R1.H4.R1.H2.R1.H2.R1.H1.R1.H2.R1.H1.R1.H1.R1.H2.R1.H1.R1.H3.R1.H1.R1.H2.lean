import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s22893 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 85769423749148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134702322458773) (lf 1130534357749841932) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820701) (lf 129752439291952) (lf 6241820701) (lf 6241820701)) (lf 3350935)) (node (node (lf 9961448981879698046982) (lf 1134993975838375966) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12953559213) (lf 140748495478820) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 9076734923155465437220) (lf 16443613413) (lf 16443613413)) (lf 3252619)) (node (node (lf 1302559) (lf 11543363628) (lf 1302559) (lf 1302559)) (node (lf 7047028805) (lf 936857584546742342) (lf 7047028805) (lf 7047028805)) (node (lf 131407344877742) (lf 140753998102576) (lf 131407344877742) (lf 131407344877742)) (lf 105558217089088)) (node (node (lf 11745452171) (lf 12885540928) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269854716114) (lf 1098997065730392076) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 141304224653501) (lf 8781695123058330501190) (lf 141304224653501) (lf 141304224653501)) (lf 95667175882798))) (node (node (node (lf 4630618117) (lf 10469900316) (lf 4630618117) (lf 4630618117)) (node (lf 101717107859607) (lf 1130534357884059662) (lf 101717107859607) (lf 101717107859607)) (node (lf 6375989279) (lf 936857584211198022) (lf 6375989279) (lf 6375989279)) (lf 3424585)) (node (node (lf 13959831692) (lf 98967321706548) (lf 13959831692) (lf 13959831692)) (node (lf 12953575607) (lf 1071947981182058534) (lf 12953575607) (lf 12953575607)) (node (lf 15638257863) (lf 140748628983846) (lf 15638257863) (lf 15638257863)) (lf 86871082819614)) (node (node (lf 794689) (lf 105564793733166) (lf 794689) (lf 794689)) (node (lf 44535523106831) (lf 118761215451216) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312604388730732592) (lf 135254427238518) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 13087146060)) (node (node (lf 1062944631225090188) (lf 1135023662652096584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804250415303) (lf 1107986672933322766) (lf 135804250415303) (lf 135804250415303)) (node (lf 3482023) (lf 9076861048134287851600) (lf 3482023) (lf 3482023)) (lf 138548129792076))) (node (node (node (lf 11208417415) (lf 783713204097630238) (lf 11208417415) (lf 11208417415)) (node (lf 105565532897448) (lf 10403102788) (lf 105565532897448) (lf 105565532897448)) (node (lf 1153045214564942032) (lf 1062977065475473512) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359063)) (node (node (lf 954848892909928580) (lf 117659019378774) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140750441906360) (lf 138004547862576) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638249640) (lf 108856349327408) (lf 15638249640) (lf 15638249640)) (lf 1134992876326379548)) (node (node (lf 6641602578041397330052) (lf 1135006070465953844) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 62128917192783) (lf 1062977065811017832) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135041812513980596) (lf 1044949469739221060) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 16913031292)) (node (node (lf 1071961176664260750) (lf 14362001486) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15034163412) (lf 12349243440) (lf 15034163412) (lf 15034163412)) (node (lf 3178789) (lf 140753998905462) (lf 3178789) (lf 3178789)) (lf 7895918118056491204636))) (node (node (node (lf 86321394720907) (lf 8265006123018195828766) (lf 86321394720907) (lf 86321394720907)) (node (lf 2056383) (lf 137999715532836) (lf 2056383) (lf 2056383)) (node (lf 1925283) (lf 1044925280483147812) (lf 1925283) (lf 1925283)) (lf 3514795)) (node (node (lf 963870386419851398) (lf 98967589650476) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 98531217785703672605851654) (lf 114359611818052) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930605) (lf 1098992666072973360) (lf 68727060930605) (lf 68727060930605)) (lf 864785690951942188)) (node (node (lf 8486285992611741450374) (lf 12214435894) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916691) (lf 140754334679156) (lf 14295916691) (lf 14295916691)) (node (lf 206716105818216) (lf 140753326932036) (lf 206716105818216) (lf 206716105818216)) (lf 1134993977180651550)) (node (node (lf 8929043885775664726162) (lf 138553498501216) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810587) (lf 1099009160895168622) (lf 1810587) (lf 1810587)) (lf 3457327) (lf 783712104586002460)))) (node (node (node (node (lf 1597573) (lf 85769423781916) (lf 1597573) (lf 1597573)) (node (lf 9002857884217955877012) (lf 738675560569667598) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101305045) (lf 129754721337452) (lf 15101305045) (lf 15101305045)) (lf 3506497)) (node (node (lf 87420906365063) (lf 864785697729937452) (lf 87420906365063) (lf 87420906365063)) (node (lf 12685058205) (lf 101166211096614) (lf 12685058205) (lf 12685058205)) (node (lf 1892455) (lf 140751985213476) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 999886538786652302) (lf 963864885774172204) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128656485138570) (lf 1044943975603830854) (lf 128656485138570) (lf 128656485138570)) (node (lf 131407344877742) (lf 127555697705028) (lf 131407344877742) (lf 131407344877742)) (lf 12885450816)) (node (node (lf 26941055082509) (lf 117660629778496) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653364884) (lf 747680011045355534) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9335178535360133824700) (lf 1153051260267364422) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 954862086713409588))) (node (node (node (lf 11074183301) (lf 864783498035593246) (lf 11074183301) (lf 11074183301)) (node (lf 105015642742935) (lf 137999850569766) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 140750777139270) (lf 1843297) (lf 1843297)) (lf 3457357)) (node (node (lf 14161191059) (lf 105564391194688) (lf 14161191059) (lf 14161191059)) (node (lf 12819292319) (lf 140754334040102) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 8707755006783841157158) (lf 16040911015) (lf 16040911015)) (lf 116557896908867)) (node (node (lf 1351843) (lf 95665028448302) (lf 1351843) (lf 1351843)) (node (lf 61029271330887) (lf 1062963868517138459) (lf 61029271330887) (lf 61029271330887)) (node (lf 16443662547) (lf 1108015263054217324) (lf 16443662547) (lf 16443662547)) (lf 13087146062)) (node (node (lf 26941189316623) (lf 123151745400908) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211661586583) (lf 972891878251429902) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 1062977069904658536) (lf 3211529) (lf 3211529)) (lf 1135023663994601556))) (node (node (node (lf 598023) (lf 7822230222052832739358) (lf 598023) (lf 598023)) (node (lf 516147) (lf 138002669158480) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 1099008061517758572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490135)) (node (node (lf 954862087519248516) (lf 15033761888) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 680003) (lf 134148203610139) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 130849266237488) (lf 7315742795) (lf 7315742795)) (lf 878296495940796446)) (node (node (lf 8412526040113556504708) (lf 1135006070465986612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 62128917192777) (lf 1130538761970434152) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 1107999865461932100) (lf 2023543) (lf 2023543)) (lf 85771571232796)) (node (node (lf 62126769446959) (lf 16912449614) (lf 62126769446959) (lf 62126769446959)) (node (lf 761883) (lf 108864000393286) (lf 761883) (lf 761883)) (node (lf 3326245) (lf 1153052362060709992) (lf 3326245) (lf 3326245)) (lf 783718704608559132))) (node (node (node (lf 95117487743109) (lf 10603790366) (lf 95117487743109) (lf 95117487743109)) (node (lf 2056363) (lf 891802896575283236) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 118758262210596) (lf 7315726437) (lf 7315726437)) (lf 3178857)) (node (node (lf 253979) (lf 7822284272944942678060) (lf 253979) (lf 253979)) (node (lf 117661100425350) (lf 14496522308) (lf 117661100425350) (lf 117661100425350)) (node (lf 139104127639725) (lf 129756868476976) (lf 139104127639725) (lf 139104127639725)) (lf 107213927055404)) (node (node (lf 128104447402149) (lf 123157516910646) (lf 128104447402149) (lf 128104447402149)) (node (lf 1744981) (lf 7305649320498383061004) (lf 1744981) (lf 1744981)) (node (lf 1024123) (lf 8707800060372300988486) (lf 1024123) (lf 1024123)) (lf 105564391735360)) (node (node (lf 1387172460931489842) (lf 85222084411404) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 1826971) (lf 90170020364324) (lf 1826971) (lf 1826971)) (lf 3244337) (lf 8264952078723155656732)))) (node (node (node (node (lf 1204363) (lf 10469621788) (lf 1204363) (lf 1204363)) (node (lf 1396180759362289702) (lf 85221681168398) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14832803997) (lf 108861718052932) (lf 14832803997) (lf 14832803997)) (lf 3293509)) (node (node (lf 96217938911367) (lf 94569275195436) (lf 96217938911367) (lf 96217938911367)) (node (lf 16980091037) (lf 1130512369261789222) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 101166210220070) (lf 7047274535) (lf 7047274535)) (lf 3375485)) (node (node (lf 4362330141) (lf 9298167914032467279916) (lf 4362330141) (lf 4362330141)) (node (lf 59928551661581) (lf 1071965573368102982) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913489) (lf 1044943977549987910) (lf 62129856913489) (lf 62129856913489)) (lf 116553870278723)) (node (node (lf 90673421238059478307651620) (lf 1135012667536048192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1540282755446358086) (lf 1071939184216621070) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 141304157438144) (lf 1071975472529522768) (lf 141304157438144) (lf 141304157438144)) (lf 105562780532800))) (node (node (node (lf 319495) (lf 11275583518) (lf 319495) (lf 319495)) (node (lf 9076653868811560468630) (lf 108862054236230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 141302345490641) (lf 1071971070590697552) (lf 141302345490641) (lf 141302345490641)) (lf 3457359)) (node (node (lf 7748434236364146507923) (lf 1376328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1441187619047702576) (lf 138001997414448) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9076870068535266164902) (lf 8781587019075087368230) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 878288799225069596)) (node (node (lf 1351717) (lf 9298167915131978907694) (lf 1351717) (lf 1351717)) (node (lf 100948774286038799349235726) (lf 1130537660848177232) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389566549) (lf 936857579513495620) (lf 8389566549) (lf 8389566549)) (lf 116555749425219)) (node (node (lf 91277957943850287122169870) (lf 14362001484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061571270) (lf 9076861011850404134926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3391755) (lf 140753059381352) (lf 3391755) (lf 3391755)) (lf 138548129792112))) (node (node (node (lf 9597722763) (lf 8264961087021922041886) (lf 9597722763) (lf 9597722763)) (node (lf 1564861) (lf 129752775180396) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 140753864147060) (lf 1876163) (lf 1876163)) (lf 3473755)) (node (node (lf 100615985488007) (lf 783720898263105580) (lf 100615985488007) (lf 100615985488007)) (node (lf 46734412161093) (lf 17181138992) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906726059) (lf 1044943972181000240) (lf 15906726059) (lf 15906726059)) (lf 107212987547678)) (node (node (lf 10847144912192639614982) (lf 117659824472116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1835217) (lf 1130537662727225452) (lf 1835217) (lf 1835217)) (node (lf 65428660084791) (lf 130856380121156) (lf 65428660084791) (lf 65428660084791)) (lf 1008892088102420508)) (node (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (node (lf 1007699) (lf 114359142056004) (lf 1007699) (lf 1007699)) (node (lf 3309863) (lf 1153052362329145452) (lf 3309863) (lf 3309863)) (lf 92369446338588))) (node (node (node (lf 774698310208405636) (lf 10603823134) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8389140541) (lf 1044925283906158628) (lf 8389140541) (lf 8389140541)) (node (lf 7315693637) (lf 8707755005684329529380) (lf 7315693637) (lf 7315693637)) (lf 3195245)) (node (node (lf 1269899) (lf 94565516771372) (lf 1269899) (lf 1269899)) (node (lf 44535120453701) (lf 129752774836292) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307833233580) (lf 1071984262045827120) (lf 130307833233580) (lf 130307833233580)) (lf 107213927350316)) (node (node (lf 127554691580068) (lf 105560633049152) (lf 127554691580068) (lf 127554691580068)) (node (lf 1531287650685304900) (lf 118756651433996) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2072701) (lf 1153035867104346182) (lf 2072701) (lf 2072701)) (lf 864785696119324716)) (node (node (lf 134702591025331) (lf 85221546786828) (lf 134702591025331) (lf 134702591025331)) (node (lf 1663131) (lf 891803995751366694) (lf 1663131) (lf 1663131)) (lf 3506485) (lf 100066027552796)))) (node (node (node (node (lf 106501) (lf 117658213859356) (lf 106501) (lf 106501)) (node (lf 135802102669491) (lf 936833944174329870) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510338127) (lf 129752439291972) (lf 6510338127) (lf 6510338127)) (lf 3227975)) (node (node (lf 114908697059469) (lf 1008901985317683246) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362592287) (lf 1044926383417786406) (lf 4362592287) (lf 4362592287)) (node (lf 7986798631) (lf 936839987327434790) (lf 7986798631) (lf 7986798631)) (lf 3473789)) (node (node (lf 6510092319) (lf 98967723868206) (lf 6510092319) (lf 6510092319)) (node (lf 100344827939109294114947084) (lf 1130538759688732742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722499121) (lf 127557845844072) (lf 62129722499121) (lf 62129722499121)) (lf 1597512)) (node (node (lf 130303739076749) (lf 7516815432) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748167) (lf 101164599607310) (lf 119311441748167) (lf 119311441748167)) (node (lf 3187075) (lf 8781695128555888640080) (lf 3187075) (lf 3187075)) (lf 12886081600))) (node (node (node (lf 4765048839) (lf 9297933719155262193694) (lf 4765048839) (lf 4765048839)) (node (lf 106115288703145) (lf 130852286791790) (lf 106115288703145) (lf 106115288703145)) (node (lf 141302345441489) (lf 127557845565544) (lf 141302345441489) (lf 141302345441489)) (lf 3391829)) (node (node (lf 117108525670533) (lf 1376332) (lf 117108525670533) (lf 117108525670533)) (node (lf 1153027620231151800) (lf 127553751547952) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638249700) (lf 1153052357631524902) (lf 15638249700) (lf 15638249700)) (lf 85766739353628)) (node (node (lf 99517413531813) (lf 138550143057966) (lf 99517413531813) (lf 99517413531813)) (node (lf 53331750412365) (lf 138004280311912) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576213) (lf 1071965570347876420) (lf 139104664576213) (lf 139104664576213)) (lf 15033983072)) (node (node (lf 131404458745999) (lf 917580) (lf 131404458745999) (lf 131404458745999)) (node (lf 123709622509781) (lf 14496743572) (lf 123709622509781) (lf 123709622509781)) (node (lf 3490077) (lf 140753327816812) (lf 3490077) (lf 3490077)) (lf 7084261378811794538524))) (node (node (node (lf 7453250302387237781643) (lf 864777994974527518) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056381) (lf 17181925526) (lf 2056381) (lf 2056381)) (node (lf 1892547) (lf 90164517273636) (lf 1892547) (lf 1892547)) (lf 3408225)) (node (node (lf 819742003734659206) (lf 810742496027377708) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97926681115941660810297348) (lf 130854233006190) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129722712141) (lf 118761215098928) (lf 62129722712141) (lf 62129722712141)) (lf 1376419)) (node (node (lf 127004935774343) (lf 12080513076) (lf 127004935774343) (lf 127004935774343)) (node (lf 1728595) (lf 1099009161364930670) (lf 1728595) (lf 1728595)) (node (lf 135805928128694) (lf 1062977062656868420) (lf 135805928128694) (lf 135805928128694)) (lf 86871082860574)) (node (node (lf 12148170899) (lf 14362214486) (lf 12148170899) (lf 12148170899)) (node (lf 1827037) (lf 134154915315828) (lf 1827037) (lf 1827037)) (node (lf 3440941) (lf 1153056760509939822) (lf 3440941) (lf 3440941)) (lf 774704902915325980))) (node (node (node (lf 1171471) (lf 116558836432926) (lf 1171471) (lf 1171471)) (node (lf 4094009373) (lf 1071946881670430756) (lf 4094009373) (lf 4094009373)) (node (lf 6778560549) (lf 8560226089090658467876) (lf 6778560549) (lf 6778560549)) (lf 3441009)) (node (node (lf 846763051944411276) (lf 1008900880974053420) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5436416071) (lf 138005084799044) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 140753326932016) (lf 1957999) (lf 1957999)) (lf 107214061273134)) (node (node (lf 3154485291) (lf 1135012667535753280) (lf 3154485291) (lf 3154485291)) (node (lf 134704470319253) (lf 8707754992490189996044) (lf 134704470319253) (lf 134704470319253)) (node (lf 14020088513050138345532) (lf 1098997069622706246) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 94567664582700)) (node (node (lf 101716973625493) (lf 936833944040112140) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321741) (lf 12349259824) (lf 6510321741) (lf 6510321741)) (lf 3506487) (lf 7822284264148849655836))))) (node (node (node (node (node (lf 1106053) (lf 10469572636) (lf 1106053) (lf 1106053)) (node (lf 6936804533563976614036) (lf 1130537656284774412) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389369933) (lf 134150485868592) (lf 8389369933) (lf 8389369933)) (lf 3375425)) (node (node (lf 9961593105863866925062) (lf 10604118046) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12953559197) (lf 140754334023716) (lf 12953559197) (lf 12953559197)) (node (lf 15906676901) (lf 1044953871812460580) (lf 15906676901) (lf 15906676901)) (lf 3375481)) (node (node (lf 10551960982613777399822) (lf 954857686519414828) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7047094345) (lf 1130517868967493702) (lf 7047094345) (lf 7047094345)) (node (lf 131407344877742) (lf 108863999754308) (lf 131407344877742) (lf 131407344877742)) (lf 107215269249088)) (node (node (lf 15772016811) (lf 954868681635692608) (lf 15772016811) (lf 15772016811)) (node (lf 990910679573217428) (lf 9003074034455920082956) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9445872513900345131228) (lf 1153049061244076102) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 95667175931950))) (node (node (node (lf 4630814725) (lf 138548935098396) (lf 4630814725) (lf 4630814725)) (node (lf 135802102669479) (lf 10403102868) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321431) (lf 118760544583750) (lf 15101321431) (lf 15101321431)) (lf 3457353)) (node (node (lf 1204243) (lf 1135006073419169844) (lf 1204243) (lf 1204243)) (node (lf 12953575599) (lf 1130534359494672422) (lf 12953575599) (lf 12953575599)) (node (lf 15638257831) (lf 7674737338654227218470) (lf 15638257831) (lf 15638257831)) (lf 105562780491840)) (node (node (lf 303139) (lf 11677532206) (lf 303139) (lf 303139)) (node (lf 61028331806735) (lf 138003206504528) (lf 61028331806735) (lf 61028331806735)) (node (lf 1990771) (lf 17181638840) (lf 1990771) (lf 1990771)) (lf 138546787221571)) (node (node (lf 1062952877763674252) (lf 15033172040) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311441649815) (lf 118756785815566) (lf 119311441649815) (lf 119311441649815)) (node (lf 3514795) (lf 1153051260938453072) (lf 3514795) (lf 3514795)) (lf 1179724))) (node (node (node (lf 13355901063) (lf 9297942726354516951070) (lf 13355901063) (lf 13355901063)) (node (lf 105565532881064) (lf 16845553732) (lf 105565532881064) (lf 105565532881064)) (node (lf 1153045214564909264) (lf 1099005862494503016) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3408215)) (node (node (lf 954862087519248530) (lf 14362673238) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 565315) (lf 130852286480432) (lf 565315) (lf 565315)) (node (lf 15638233256) (lf 114354578554928) (lf 15638233256) (lf 15638233256)) (lf 10469531676)) (node (node (lf 8412526040113757855906) (lf 12080185396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 53331750395977) (lf 1130533264412213352) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135041812513849524) (lf 1062963868517138500) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 711654512695427100)) (node (node (lf 1071961176664227982) (lf 15033172046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778333) (lf 129752305074224) (lf 778333) (lf 778333)) (node (lf 3195173) (lf 8781713156148537688168) (lf 3195173) (lf 3195173)) (lf 711654510547943452))) (node (node (node (lf 95117487743115) (lf 864777997390446622) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466539) (lf 101166076878884) (lf 1466539) (lf 1466539)) (node (lf 1990851) (lf 936849888569327652) (lf 1990851) (lf 1990851)) (lf 3162467)) (node (node (lf 7896026205551422750854) (lf 9297978762848117375020) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 98531217821732469624815622) (lf 138002668585028) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722466349) (lf 1107999865461932080) (lf 62129722466349) (lf 62129722466349)) (lf 878307491996762156)) (node (node (lf 8486322021408760414342) (lf 12214452278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16309215443) (lf 140754334695542) (lf 16309215443) (lf 16309215443)) (node (lf 25233899636) (lf 140753461166148) (lf 25233899636) (lf 25233899636)) (lf 10604380190)) (node (node (lf 1482805) (lf 16912449648) (lf 1482805) (lf 1482805)) (node (lf 1827027) (lf 1108016360149925998) (lf 1827027) (lf 1827027)) (lf 3522863) (lf 9297942725255005323292)))) (node (node (node (node (lf 1138823) (lf 1134992876326453276) (lf 1138823) (lf 1138823)) (node (lf 9002857885867424645268) (lf 747682759824424974) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16980386013) (lf 130854232965230) (lf 16980386013) (lf 16980386013)) (lf 3178821)) (node (node (lf 96216999387271) (lf 94569274867756) (lf 96216999387271) (lf 96216999387271)) (node (lf 16980091061) (lf 91269867536422) (lf 16980091061) (lf 16980091061)) (node (lf 7449944167) (lf 9076861023945032040484) (lf 7449944167) (lf 7449944167)) (lf 3506553)) (node (node (lf 999903581552459926) (lf 9298122878036193493036) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 59928820162629) (lf 1130531063107223622) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129856946281) (lf 17181376580) (lf 62129856946281) (lf 62129856946281)) (lf 10939367496)) (node (node (lf 59926672416805) (lf 1008911877164236864) (lf 59926672416805) (lf 59926672416805)) (node (lf 1098999269854716052) (lf 82472902098958) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 141304224555201) (lf 1153052359779008582) (lf 141304224555201) (lf 141304224555201)) (lf 1135006071808557108))) (node (node (node (lf 90169886736517) (lf 92369580572702) (lf 90169886736517) (lf 90169886736517)) (node (lf 135801968320663) (lf 10403086384) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348688) (lf 118761215672400) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3490125)) (node (node (lf 12013723795) (lf 11274911816) (lf 12013723795) (lf 12013723795)) (node (lf 12819226783) (lf 10402431024) (lf 12819226783) (lf 12819226783)) (node (lf 16577781959) (lf 8781541983078813581350) (lf 16577781959) (lf 16577781959)) (lf 9664593987)) (node (node (lf 1368227) (lf 11677581358) (lf 1368227) (lf 1368227)) (node (lf 52232104501263) (lf 1130533262801600592) (lf 52232104501263) (lf 52232104501263)) (node (lf 16443662515) (lf 140753327554668) (lf 16443662515) (lf 16443662515)) (lf 138551552344142)) (node (node (lf 61026184060967) (lf 7516831820) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804116164759) (lf 1062968268845580302) (lf 135804116164759) (lf 135804116164759)) (node (lf 3227913) (lf 1071984269159415912) (lf 3227913) (lf 3227913)) (lf 14228258900))) (node (node (node (lf 145140366753796) (lf 8264952079822667284510) (lf 145140366753796) (lf 145140366753796)) (node (lf 516139) (lf 14496784534) (lf 516139) (lf 516139)) (node (lf 1892581) (lf 1108015260772515948) (lf 1892581) (lf 1892581)) (lf 3359067)) (node (node (lf 100615985488019) (lf 138549740404848) (lf 100615985488019) (lf 100615985488019)) (node (lf 1630403) (lf 134150821412912) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 17180426288) (lf 7315742763) (lf 7315742763)) (lf 864777994370547742)) (node (node (lf 1368103) (lf 12080218164) (lf 1368103) (lf 1368103)) (node (lf 12396716465226540220488) (lf 140754334580840) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986896983) (lf 140751447654468) (lf 7986896983) (lf 7986896983)) (lf 85771571265564)) (node (node (lf 62126769446957) (lf 117661971955796) (lf 62126769446957) (lf 62126769446957)) (node (lf 778323) (lf 14497022100) (lf 778323) (lf 778323)) (node (lf 3162407) (lf 1153055660595642472) (lf 3162407) (lf 3162407)) (lf 810740302372831260))) (node (node (node (lf 95118293082253) (lf 1008893184392658974) (lf 95118293082253) (lf 95118293082253)) (node (lf 9224227824150015983770) (lf 1130512369127571492) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 140748494766116) (lf 7852597349) (lf 7852597349)) (lf 3211625)) (node (node (lf 1286299) (lf 864785693971841068) (lf 1286299) (lf 1286299)) (node (lf 126457193447558) (lf 16846094404) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104127590573) (lf 130856380121136) (lf 139104127590573) (lf 139104127590573)) (lf 107213927071788)) (node (node (lf 128105521160359) (lf 12214730806) (lf 128105521160359) (lf 128105521160359)) (node (lf 12544308438262509879364) (lf 972867688861040652) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2072827) (lf 8781587036667273412678) (lf 2072827) (lf 2072827)) (lf 11275468872)) (node (node (lf 1387172460931489828) (lf 85222218629132) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 1728715) (lf 936838892513525796) (lf 1728715) (lf 1728715)) (lf 3375413) (lf 810733702350274588)))) (node (node (node (node (lf 1597579) (lf 954848890426392604) (lf 1597579) (lf 1597579)) (node (lf 1396180759832092710) (lf 137998239301646) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 16980353181) (lf 114359276273732) (lf 16980353181) (lf 16980353181)) (lf 3342661)) (node (node (lf 711647915559436422) (lf 1135001675372658732) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1564735) (lf 936839992360697894) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 936839987327270950) (lf 7986864231) (lf 7986864231)) (lf 3391869)) (node (node (lf 6509813789) (lf 123156845821996) (lf 6509813789) (lf 6509813789)) (node (lf 100344827939109294114947140) (lf 1130534361642156102) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856913457) (lf 1107994372333289542) (lf 62129856913457) (lf 62129856913457)) (lf 138546787188803)) (node (node (lf 90673421238059478307651596) (lf 12885819456) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1540295950055694418) (lf 7674584203072756809742) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 141304157438144) (lf 1108004269548552272) (lf 141304157438144) (lf 141304157438144)) (lf 105562780565568))) (node (node (node (lf 581639) (lf 7084324430306089467934) (lf 581639) (lf 581639)) (node (lf 106115288719541) (lf 114359612375120) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890961617) (lf 1098992668354969680) (lf 123709890961617) (lf 123709890961617)) (lf 3539279)) (node (node (lf 99516339626131) (lf 123156577386572) (lf 99516339626131) (lf 99516339626131)) (node (lf 141300197744825) (lf 114359611818032) (lf 141300197744825) (lf 141300197744825)) (node (lf 1908841) (lf 1071975469710950438) (lf 1908841) (lf 1908841)) (lf 878296495806578716)) (node (node (lf 29140078338053) (lf 123156980039726) (lf 29140078338053) (lf 29140078338053)) (node (lf 100949364644900102929465358) (lf 1130538760359821392) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389566517) (lf 118760543928388) (lf 8389566517) (lf 8389566517)) (lf 14227767363)) (node (node (lf 131403384971407) (lf 123152819290188) (lf 131403384971407) (lf 131403384971407)) (node (lf 8191327264458147414166) (lf 1153052356020912142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195149) (lf 1071986468182671468) (lf 3195149) (lf 3195149)) (lf 1179760))) (node (node (node (lf 11476770955) (lf 819742001116659742) (lf 11476770955) (lf 11476770955)) (node (lf 1548467) (lf 138004548206700) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 140753998364790) (lf 1876131) (lf 1876131)) (lf 3490139)) (node (node (lf 118208171532423) (lf 7822203208151649861676) (lf 118208171532423) (lf 118208171532423)) (node (lf 42336097181701) (lf 17181925424) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040943819) (lf 1062958370958917680) (lf 16040943819) (lf 16040943819)) (lf 954849988058832926)) (node (node (lf 100617059377319) (lf 9298167918430513791028) (lf 100617059377319) (lf 100617059377319)) (node (lf 1712272) (lf 1108015258624950299) (lf 1712272) (lf 1712272)) (node (lf 135805189939383) (lf 134154915053636) (lf 135805189939383) (lf 135805189939383)) (lf 1134992877669023772)) (node (node (lf 3691421747) (lf 1135023662652325972) (lf 3691421747) (lf 3691421747)) (node (lf 679963) (lf 936857584076980294) (lf 679963) (lf 679963)) (node (lf 3326247) (lf 9076897092324469669996) (lf 3326247) (lf 3326247)) (lf 1008898685977493532))) (node (node (node (lf 774704907479523466) (lf 10603839518) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4094074925) (lf 1130531060825522212) (lf 4094074925) (lf 4094074925)) (node (lf 7315693605) (lf 8781541981979301953572) (lf 7315693605) (lf 7315693605)) (lf 3244397)) (node (node (lf 1286173) (lf 11543314476) (lf 1286173) (lf 1286173)) (node (lf 57729259987013) (lf 138004547862596) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554371817644) (lf 140753058463792) (lf 138554371817644) (lf 138554371817644)) (lf 1135001672419401772)) (node (node (lf 127555698237606) (lf 12885491776) (lf 127555698237606) (lf 127555698237606)) (node (lf 1531287651155091524) (lf 1062950676525318156) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 14020088513050675347548) (lf 1044953874094161990) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 94567664287788)) (node (node (lf 134702322573461) (lf 101165472776204) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956932425629850) (lf 118758397100070) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3359031) (lf 864776895194464284)))) (node (node (node (node (lf 303109) (lf 1008892085954936860) (lf 303109) (lf 303109)) (node (lf 105015777091751) (lf 1044920335231418382) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338079) (lf 134150485868612) (lf 6510338079) (lf 6510338079)) (lf 3293511)) (node (node (lf 9731948684) (lf 95668786823214) (lf 9731948684) (lf 9731948684)) (node (lf 4228309039) (lf 1130531060959739942) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 118758396428326) (lf 6912794663) (lf 6912794663)) (lf 3506557)) (node (node (lf 532509) (lf 100067235512366) (lf 532509) (lf 532509)) (node (lf 100344827939107644646129676) (lf 140750777180230) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129454063665) (lf 129756869099628) (lf 62129454063665) (lf 62129454063665)) (lf 116553870311491)) (node (node (lf 130304812884109) (lf 622664) (lf 130304812884109) (lf 130304812884109)) (node (lf 119311441748119) (lf 118756785651726) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195139) (lf 9003056057440805912656) (lf 3195139) (lf 3195139)) (lf 9664593992))) (node (node (node (lf 10134610055) (lf 94568603549726) (lf 10134610055) (lf 10134610055)) (node (lf 864792845495992488) (lf 90170356580388) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9445746397716005191888) (lf 129756868821100) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3424597)) (node (node (lf 117110136348821) (lf 1376334) (lf 117110136348821) (lf 117110136348821)) (node (lf 1153027620231151800) (lf 138004279394352) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108541542568) (lf 14497022000) (lf 128108541542568) (lf 128108541542568)) (lf 85767142006812)) (node (node (lf 95119098552453) (lf 100067638165556) (lf 95119098552453) (lf 95119098552453)) (node (lf 62127843434573) (lf 138004548747372) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104664461525) (lf 1098987168514752580) (lf 139104664461525) (lf 139104664461525)) (lf 138546787516483)) (node (node (lf 855780147877691534) (lf 16912449612) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123159866687700) (lf 129752439619692) (lf 123159866687700) (lf 123159866687700)) (node (lf 3359007) (lf 1099009165458571374) (lf 3359007) (lf 3359007)) (lf 711654507863588892))) (node (node (node (lf 1155085) (lf 864777995108745246) (lf 1155085) (lf 1155085)) (node (lf 1564851) (lf 747687708499165220) (lf 1564851) (lf 1564851)) (node (lf 1892515) (lf 891802890870849572) (lf 1892515) (lf 1892515)) (lf 3440993)) (node (node (lf 963857191810515078) (lf 8264952087519248678956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681115943859833552900) (lf 17181925560) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792478765) (lf 1044949469739221040) (lf 68726792478765) (lf 68726792478765)) (lf 783720904101576748)) (node (node (lf 100617059360903) (lf 138550545711156) (lf 100617059360903) (lf 100617059360903)) (node (lf 5839167571) (lf 1130537662861443182) (lf 5839167571) (lf 5839167571)) (node (lf 1112522164304265398) (lf 1071984262045827140) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 86871082909726)) (node (node (lf 16308936883) (lf 138552827412566) (lf 16308936883) (lf 16308936883)) (node (lf 1810643) (lf 1071984264596013160) (lf 1810643) (lf 1810643)) (lf 3457325) (lf 774704905331245084))) (node (node (node (lf 25840603750411) (lf 117658348077086) (lf 25840603750411) (lf 25840603750411)) (node (lf 8389107757) (lf 1130534359360454692) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 8707800041680603316260) (lf 15906709733) (lf 15906709733)) (lf 3457393)) (node (node (lf 990878240020267148) (lf 1135001672419475500) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7047028807) (lf 138005219033156) (lf 7047028807) (lf 7047028807)) (node (lf 62129856700463) (lf 1108016358136594480) (lf 62129856700463) (lf 62129856700463)) (lf 11677491246)) (node (node (lf 11745468587) (lf 12885524544) (lf 11745468587) (lf 11745468587)) (node (lf 134705007239381) (lf 8707800028486463782924) (lf 134705007239381) (lf 134705007239381)) (node (lf 114852565098911132447113276) (lf 1108004268877463622) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1135001673762045996)) (node (node (lf 134702591025317) (lf 1044920335097200652) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389402717) (lf 114359276273712) (lf 8389402717) (lf 8389402717)) (lf 3359035) (lf 7896071240443822080028))))) (node (node (node (node (node (lf 1138821) (lf 85767142080540) (lf 1138821) (lf 1138821)) (node (lf 9002857885867424759972) (lf 1130538755796418572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241755165) (lf 135249997512752) (lf 6241755165) (lf 6241755165)) (lf 3408193)) (node (node (lf 87420906365067) (lf 138549069316126) (lf 87420906365067) (lf 87420906365067)) (node (lf 16980123837) (lf 91269867372582) (lf 16980123837) (lf 16980123837)) (node (lf 16443547813) (lf 1062968270321975332) (lf 16443547813) (lf 16443547813)) (lf 3408249)) (node (node (lf 105014031999119) (lf 9298113870836938735660) (lf 105014031999119) (lf 105014031999119)) (node (lf 12101532530700077023300) (lf 118760544624710) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040935598) (lf 114361557975108) (lf 16040935598) (lf 16040935598)) (lf 954868679756505152)) (node (node (lf 8633859947400709554314) (lf 116561118134336) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9003002018649834406036) (lf 9076861010750892507148) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9445872513900345000124) (lf 8781713137456840015942) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 95667176210478))) (node (node (node (lf 10000375941) (lf 774711505488019486) (lf 10000375941) (lf 10000375941)) (node (lf 135802102669463) (lf 137999716352036) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321375) (lf 1062958373777801286) (lf 15101321375) (lf 15101321375)) (lf 3391821)) (node (node (lf 10134659219) (lf 12080971828) (lf 10134659219) (lf 10134659219)) (node (lf 12953575583) (lf 1130537658029604902) (lf 12953575583) (lf 12953575583)) (node (lf 16577847527) (lf 972886382303821862) (lf 16577847527) (lf 16577847527)) (lf 9664266307)) (node (node (lf 319523) (lf 95665028431918) (lf 319523) (lf 319523)) (node (lf 61028197556295) (lf 1044949473161969744) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986913395) (lf 140753059119208) (lf 7986913395) (lf 7986913395)) (lf 622659)) (node (node (lf 1062952877763625100) (lf 917576) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804250415255) (lf 1044913185855406094) (lf 135804250415255) (lf 135804250415255)) (node (lf 3547567) (lf 9076870055333542608976) (lf 3547567) (lf 3547567)) (lf 9664593998))) (node (node (node (lf 13356032135) (lf 95668115193886) (lf 13356032135) (lf 13356032135)) (node (lf 499763) (lf 108862054252614) (lf 499763) (lf 499763)) (node (lf 1153045214430691536) (lf 1108013061749260392) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3424599)) (node (node (lf 954862087049461892) (lf 123156577517664) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 581699) (lf 130850138996784) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 14496071728) (lf 1925227) (lf 1925227)) (lf 13087506460)) (node (node (lf 8412490009117514285188) (lf 1008905279020564532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 62127843418185) (lf 1071984265065775208) (lf 62127843418185) (lf 62127843418185)) (node (lf 1103514964915290292) (lf 1071971067906097220) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 783712106733486108)) (node (node (lf 35737416622125) (lf 138546787516494) (lf 35737416622125) (lf 35737416622125)) (node (lf 761939) (lf 134150351650864) (lf 761939) (lf 761939)) (node (lf 3227941) (lf 9076861061328427384936) (lf 3227941) (lf 3227941)) (lf 9297870667660967264284))) (node (node (node (lf 95118293049483) (lf 9298023791147809767454) (lf 95118293049483) (lf 95118293049483)) (node (lf 2056371) (lf 90170355908644) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 891802890871013412) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195235)) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 127008023044231) (lf 14496071707) (lf 127008023044231) (lf 127008023044231)) (node (lf 68726792233005) (lf 140751447654448) (lf 68726792233005) (lf 68726792233005)) (lf 107213927022636)) (node (node (lf 8486322024707295297670) (lf 117659958689846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134419) (lf 1062930885316018188) (lf 14430134419) (lf 14430134419)) (node (lf 25233899624) (lf 972891882009526342) (lf 25233899624) (lf 25233899624)) (lf 94569275457580)) (node (node (lf 64324987412517) (lf 85221547401228) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827019) (lf 140753864130676) (lf 1827019) (lf 1827019)) (lf 3178801) (lf 95667980976156)))) (node (node (node (node (lf 1204359) (lf 10469605404) (lf 1204359) (lf 1204359)) (node (lf 1499191) (lf 85221681004558) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 135252279476342) (lf 15101304989) (lf 15101304989)) (lf 3195205)) (node (node (lf 96217938927759) (lf 94569274900524) (lf 96217938927759) (lf 96217938927759)) (node (lf 12684992669) (lf 137999849914406) (lf 12684992669) (lf 12684992669)) (node (lf 7986815079) (lf 1153051257985663012) (lf 7986815079) (lf 7986815079)) (lf 3187075)) (node (node (lf 999903581552459918) (lf 117659287601196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535388872717) (lf 1062958374113345606) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946257) (lf 936857586492899398) (lf 62129856946257) (lf 62129856946257)) (lf 5100863555)) (node (node (lf 59926672416781) (lf 9298167925027583557696) (lf 59926672416781) (lf 59926672416781)) (node (lf 1761367) (lf 118757323292686) (lf 1761367) (lf 1761367)) (node (lf 17249042656) (lf 1044953874765250640) (lf 17249042656) (lf 17249042656)) (lf 12080775220))) (node (node (node (lf 1105927) (lf 1008898686111711262) (lf 1105927) (lf 1105927)) (node (lf 7010591510958326464662) (lf 10403086404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025179345) (lf 1044949472826425424) (lf 123710025179345) (lf 123710025179345)) (lf 3359055)) (node (node (lf 14161207443) (lf 11275206728) (lf 14161207443) (lf 14161207443)) (node (lf 864796144030826654) (lf 16844881968) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16577781927) (lf 1153030367398641702) (lf 16577781927) (lf 16577781927)) (lf 1179715)) (node (node (lf 1400995) (lf 116559910174766) (lf 1400995) (lf 1400995)) (node (lf 61028197523471) (lf 1071971070926241872) (lf 61028197523471) (lf 61028197523471)) (node (lf 16309182643) (lf 140753864425588) (lf 16309182643) (lf 16309182643)) (lf 639043)) (node (node (lf 61026184060943) (lf 639052) (lf 61026184060943) (lf 61026184060943)) (node (lf 135804653068487) (lf 1071975468100337678) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293449) (lf 1099005866923688040) (lf 3293449) (lf 3293449)) (lf 14362476630))) (node (node (node (lf 1006739467) (lf 9297969747952281223198) (lf 1006739467) (lf 1006739467)) (node (lf 417835) (lf 127553751924840) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 1108016360284143726) (lf 1925349) (lf 1925349)) (lf 3391835)) (node (node (lf 118208171532435) (lf 1376368) (lf 118208171532435) (lf 118208171532435)) (node (lf 1663171) (lf 138005084799024) (lf 1663171) (lf 1663171)) (node (lf 16040960235) (lf 936857579513495600) (lf 16040960235) (lf 16040960235)) (lf 878307491057238046)) (node (node (lf 10846928735012479320070) (lf 12080234548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396716473473078771784) (lf 1071986464089030764) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986896951) (lf 127557845188676) (lf 7986896951) (lf 7986896951)) (lf 85771571281948)) (node (node (lf 1369155862660497452) (lf 1008922872280514644) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 778315) (lf 129754721321068) (lf 778315) (lf 778315)) (node (lf 3211559) (lf 9003083094431732973676) (lf 3211559) (lf 3211559)) (lf 864783497901375516))) (node (node (node (lf 95118293049477) (lf 86868935409694) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362575925) (lf 936838887815544859) (lf 4362575925) (lf 4362575925)) (node (lf 7047258181) (lf 7674737337554715590692) (lf 7047258181) (lf 7047258181)) (lf 3309929)) (node (node (lf 1302683) (lf 105564659515436) (lf 1302683) (lf 1302683)) (node (lf 1035945575395639430) (lf 127553751547972) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 138554371817700) (lf 135254426697776) (lf 138554371817700) (lf 138554371817700)) (lf 954857684640227372)) (node (node (lf 128105521160357) (lf 138550679928886) (lf 128105521160357) (lf 128105521160357)) (node (lf 1531274456545771588) (lf 891789696731316236) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2056435) (lf 9002947965552190685254) (lf 2056435) (lf 2056435)) (lf 1376400)) (node (node (lf 101716973740197) (lf 738675560435449868) (lf 101716973740197) (lf 101716973740197)) (node (lf 2056403) (lf 118758262882340) (lf 2056403) (lf 2056403)) (lf 3391797) (lf 9297969746852769595420)))) (node (node (node (node (lf 7158066364012550996100) (lf 9298113862040845713436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101717107957927) (lf 891797947900542990) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 14496743492) (lf 1826911) (lf 1826911)) (lf 3162439)) (node (node (lf 783705509597364358) (lf 11544100908) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362592311) (lf 1130517866820010022) (lf 4362592311) (lf 4362592311)) (node (lf 7449927751) (lf 118758396264486) (lf 7449927751) (lf 7449927751)) (lf 3416479)) (node (node (lf 532511) (lf 11543642156) (lf 532511) (lf 532511)) (node (lf 100344237589254090412032012) (lf 1098987171132375110) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856716849) (lf 140750777417798) (lf 62129856716849) (lf 62129856716849)) (lf 1335368)) (node (node (lf 130303739125901) (lf 138551351017536) (lf 130303739125901) (lf 130303739125901)) (node (lf 1540295949585891398) (lf 972868788506902542) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 17248813248) (lf 140751985573968) (lf 17248813248) (lf 17248813248)) (lf 1008911879311720512))) (node (node (node (lf 2617368583) (lf 774706002426953758) (lf 2617368583) (lf 2617368583)) (node (lf 101717107974313) (lf 127553751908456) (lf 101717107974313) (lf 101717107974313)) (node (lf 141302345474265) (lf 1107999867609727056) (lf 141302345474265) (lf 141302345474265)) (lf 3178833)) (node (node (lf 117108525670547) (lf 11275206732) (lf 117108525670547) (lf 117108525670547)) (node (lf 141300197728441) (lf 138002668585008) (lf 141300197728441) (lf 141300197728441)) (node (lf 7584161865) (lf 140751985229862) (lf 7584161865) (lf 7584161865)) (lf 878297595318222876)) (node (node (lf 10773348923200854310916) (lf 1135002771931398190) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1712209) (lf 140751448268880) (lf 1712209) (lf 1712209)) (node (lf 7852433461) (lf 1044943972181000260) (lf 7852433461) (lf 7852433461)) (lf 14362001475)) (node (node (lf 105015105872015) (lf 1135030259721961548) (lf 105015105872015) (lf 105015105872015)) (node (lf 9076798002144061571222) (lf 12349259924) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244301) (lf 1099008065946943596) (lf 3244301) (lf 3244301)) (lf 16912613500))) (node (node (node (lf 13624254603) (lf 100066161770526) (lf 13624254603) (lf 13624254603)) (node (lf 1548459) (lf 130852286808174) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 7674593222366639472676) (lf 1925351) (lf 1925351)) (lf 3318163)) (node (node (lf 118209782210711) (lf 783720900679024684) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926681115943860034904130) (lf 16845832260) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9224444023324234301610) (lf 1071965570347876400) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 1134993975838007326)) (node (node (lf 96218610196615) (lf 123157382692916) (lf 96218610196615) (lf 96218610196615)) (node (lf 15034097808) (lf 1108015258960576620) (lf 15034097808) (lf 15034097808)) (node (lf 135805928259798) (lf 135254426697796) (lf 135805928259798) (lf 135805928259798)) (lf 10470162460)) (node (node (lf 7717969971) (lf 14227996756) (lf 7717969971) (lf 7717969971)) (node (lf 614427) (lf 1098992668220751952) (lf 614427) (lf 614427)) (node (lf 3375405) (lf 1153055660864077932) (lf 3375405) (lf 3375405)) (lf 92369446633500))) (node (node (node (lf 774704907278172292) (lf 954849989938020382) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4094074909) (lf 1062939682415673380) (lf 4094074909) (lf 4094074909)) (node (lf 7852564549) (lf 1153030367264423972) (lf 7852564549) (lf 7852564549)) (lf 3309933)) (node (node (lf 10478164998020038606860) (lf 954857684640301100) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4899528773) (lf 130852286480452) (lf 4899528773) (lf 4899528773)) (node (lf 1135037413930598572) (lf 1099008059235991600) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 11543273516)) (node (node (lf 127555698237604) (lf 1008911876090331200) (lf 127555698237604) (lf 127555698237604)) (node (lf 134704738771155) (lf 140749837533196) (lf 134704738771155) (lf 134704738771155)) (node (lf 14020088513050675347516) (lf 1062968272603676742) (lf 14020088513050675347516) (lf 14020088513050675347516)) (lf 954857688666898476)) (node (node (lf 103916265447589) (lf 85221546950668) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810525) (lf 1062940781591756838) (lf 1810525) (lf 1810525)) (lf 3408183) (lf 864776895462899740)))) (node (node (node (node (lf 565253) (lf 123155772080156) (lf 565253) (lf 565253)) (node (lf 105015777091735) (lf 1062934733740933134) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376054863) (lf 135249997512772) (lf 6376054863) (lf 6376054863)) (lf 3342663)) (node (node (lf 114358941237388) (lf 11678318638) (lf 114358941237388) (lf 114358941237388)) (node (lf 4228309023) (lf 1062940781927301158) (lf 4228309023) (lf 4228309023)) (node (lf 16040927463) (lf 1062940778772856870) (lf 16040927463) (lf 16040927463)) (lf 3383707)) (node (node (lf 794653) (lf 8265006131814288850990) (lf 794653) (lf 794653)) (node (lf 100344827939109294114897932) (lf 140754334302278) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312605488510992464) (lf 130856380727406) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 116561319460940)) (node (node (lf 846771849111306380) (lf 7516831816) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122610110881991) (lf 1071934784022118414) (lf 122610110881991) (lf 122610110881991)) (node (lf 3350935) (lf 1153049061915164752) (lf 3350935) (lf 3350935)) (lf 1179720))) (node (node (node (lf 11208351879) (lf 783713201815928862) (lf 11208351879) (lf 11208351879)) (node (lf 105565532897460) (lf 91269868208166) (lf 105565532897460) (lf 105565532897460)) (node (lf 1013431976714764496) (lf 130856380448878) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473749)) (node (node (lf 117110136283269) (lf 1008922876038611028) (lf 117110136283269) (lf 117110136283269)) (node (lf 140750441922748) (lf 129752774836272) (lf 140750441922748) (lf 140750441922748)) (node (lf 128108541542568) (lf 129754720993328) (lf 128108541542568) (lf 128108541542568)) (lf 107212853329948)) (node (node (lf 125905692598437) (lf 105565196386356) (lf 125905692598437) (lf 125905692598437)) (node (lf 53331750412361) (lf 138004682965102) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104664330421) (lf 140750776483908) (lf 139104664330421) (lf 139104664330421)) (lf 917571)) (node (node (lf 1071961176664260774) (lf 116555749425230) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564376788) (lf 17181098132) (lf 14564376788) (lf 14564376788)) (node (lf 3440927) (lf 1108016364713328750) (lf 3440927) (lf 3440927)) (lf 711654508132024348))) (node (node (node (lf 42334217805837) (lf 7822284265248361283614) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564843) (lf 1130494776941264932) (lf 1564843) (lf 1564843)) (node (lf 1990891) (lf 936838887815643172) (lf 1990891) (lf 1990891)) (lf 3473761)) (node (node (lf 963870386419851410) (lf 810742498443296812) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 47834058006599) (lf 108862053597252) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129722662989) (lf 1062963868517138480) (lf 62129722662989) (lf 62129722662989)) (lf 878297596391964716)) (node (node (lf 127005875364007) (lf 12214403126) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430150867) (lf 1130538762373087342) (lf 14430150867) (lf 14430150867)) (node (lf 135805122822326) (lf 140753058463812) (lf 135805122822326) (lf 135805122822326)) (lf 1008893187614048286)) (node (node (lf 12282388627) (lf 1135030259722092640) (lf 12282388627) (lf 12282388627)) (node (lf 1810635) (lf 1099008061383540844) (lf 1810635) (lf 1810635)) (lf 3506477) (lf 94568469331996))) (node (node (node (lf 43433863536651) (lf 9298167906335885885470) (lf 43433863536651) (lf 43433863536651)) (node (lf 8389107741) (lf 1098968479434702884) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 8781587017975575740452) (lf 16443580645) (lf 16443580645)) (lf 3482023)) (node (node (lf 990895282651873428) (lf 11543347244) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729796874309) (lf 17181139012) (lf 57729796874309) (lf 57729796874309)) (node (lf 61030076637231) (lf 140753461166128) (lf 61030076637231) (lf 61030076637231)) (lf 12080144436)) (node (node (lf 11611234443) (lf 1008911876090347584) (lf 11611234443) (lf 11611234443)) (node (lf 121510599237781) (lf 9076734909961325903884) (lf 121510599237781) (lf 121510599237781)) (node (lf 141304224719085) (lf 140751985492038) (lf 141304224719085) (lf 141304224719085)) (lf 11543904300)) (node (node (lf 134702591025301) (lf 1062934733606715404) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820749) (lf 14496743472) (lf 6241820749) (lf 6241820749)) (lf 3391803) (lf 864776897878818844))))) (node (node (node (node (node (lf 1204357) (lf 1008892084881031196) (lf 1204357) (lf 1204357)) (node (lf 9002839869819446395028) (lf 85222218645518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369885) (lf 14497022102) (lf 8389369885) (lf 8389369885)) (lf 3473729)) (node (node (lf 96216999387275) (lf 783720904437121068) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058221) (lf 137999849750566) (lf 12685058221) (lf 12685058221)) (node (lf 1099008067021611172) (lf 1071975469576732708) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3424633)) (node (node (lf 855771350710796430) (lf 116559775957036) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 5302231115) (lf 138003206422598) (lf 5302231115) (lf 5302231115)) (node (lf 16040902830) (lf 14497022020) (lf 16040902830) (lf 16040902830)) (lf 1135012667535679552)) (node (node (lf 1417261) (lf 963875880890449984) (lf 1417261) (lf 1417261)) (node (lf 1098997070630109332) (lf 1153051256375050252) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445872513899808129212) (lf 9076861042636729712710) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 11678122030))) (node (node (node (lf 11074117765) (lf 783718704742776862) (lf 11074117765) (lf 11074117765)) (node (lf 100617327796375) (lf 91269868191782) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038111) (lf 1107994370051588166) (lf 14967038111) (lf 14967038111)) (lf 3440973)) (node (node (lf 12013707411) (lf 12215189558) (lf 12013707411) (lf 12013707411)) (node (lf 12819292335) (lf 1130538757541249062) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 8560181054193896308774) (lf 16040911047) (lf 16040911047)) (lf 13087408200)) (node (node (lf 417827) (lf 11677564974) (lf 417827) (lf 417827)) (node (lf 43435743043599) (lf 1130531063778312272) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 1099008063799459948) (lf 16577896691) (lf 16577896691)) (lf 116553870327875)) (node (node (lf 1433647) (lf 16912449608) (lf 1433647) (lf 1433647)) (node (lf 135804116164807) (lf 8560181040999756775438) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178761) (lf 1153052360450097232) (lf 3178761) (lf 3178761)) (lf 1179726))) (node (node (node (lf 891803995751956615) (lf 7084360459103108497438) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 499739) (lf 114359612391504) (lf 499739) (lf 499739)) (node (lf 843877) (lf 140753058840680) (lf 843877) (lf 843877)) (lf 3473751)) (node (node (lf 7822230220957683957892) (lf 1135030262674980960) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 614467) (lf 138004682096688) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 127550328700976) (lf 7449976939) (lf 7449976939)) (lf 774706001822973982)) (node (node (lf 8412526037914533249156) (lf 98963563315252) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 62128917192781) (lf 1130534363923857512) (lf 62128917192781) (lf 62128917192781)) (node (lf 1135041811574325428) (lf 1098992666072973380) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 864776900026302492)) (node (node (lf 62125695688749) (lf 917582) (lf 62125695688749) (lf 62125695688749)) (node (lf 761931) (lf 12349243460) (lf 761931) (lf 761931)) (node (lf 3309861) (lf 1153051262549065832) (lf 3309861) (lf 3309861)) (lf 86871887822876))) (node (node (node (lf 86321394720901) (lf 105563719991326) (lf 86321394720901) (lf 86321394720901)) (node (lf 1400987) (lf 137999715696676) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 936838887815807012) (lf 1876069) (lf 1876069)) (lf 3342691)) (node (node (lf 237595) (lf 864785691555921964) (lf 237595) (lf 237595)) (node (lf 126458200121538) (lf 14496784452) (lf 126458200121538) (lf 126458200121538)) (node (lf 110016382146554406048989228) (lf 127557845188656) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 94568939356204)) (node (node (lf 101716168335525) (lf 9298167919530025418806) (lf 101716168335525) (lf 101716168335525)) (node (lf 8929188018558074372242) (lf 118757323276300) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 25233883240) (lf 8560226107782356140102) (lf 25233883240) (lf 25233883240)) (lf 95668787085358)) (node (node (lf 1387141674136125476) (lf 698136016963354636) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 2056415) (lf 90170020200484) (lf 2056415) (lf 2056415)) (lf 3211569) (lf 7822230220953321111580)))) (node (node (node (node (lf 1597575) (lf 85769423798300) (lf 1597575) (lf 1597575)) (node (lf 1396180759832092722) (lf 101165472792590) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 16980353237) (lf 17181376662) (lf 16980353237) (lf 16980353237)) (lf 3227973)) (node (node (lf 96217938911371) (lf 1008900885806055468) (lf 96217938911371) (lf 96217938911371)) (node (lf 16980091053) (lf 891803996086911014) (lf 16980091053) (lf 16980091053)) (node (lf 7047274567) (lf 1153052357497307172) (lf 7047274567) (lf 7047274567)) (lf 3219847)) (node (node (lf 253981) (lf 1008900882047959084) (lf 253981) (lf 253981)) (node (lf 59928820162573) (lf 1130533262130511942) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946225) (lf 118760544862278) (lf 62129856946225) (lf 62129856946225)) (lf 13086851144)) (node (node (lf 59926403915789) (lf 123158187999296) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248672326) (lf 1062931984961863694) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249042624) (lf 1062968273274765392) (lf 17249042624) (lf 17249042624)) (lf 12214992950))) (node (node (node (lf 122887) (lf 92369580851230) (lf 122887) (lf 122887)) (node (lf 9076653869361651925158) (lf 16845537348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490649) (lf 1062963871335940176) (lf 141302345490649) (lf 141302345490649)) (lf 3408207)) (node (node (lf 14161436819) (lf 138549740404808) (lf 14161436819) (lf 14161436819)) (node (lf 1581121) (lf 108862053597232) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 972891879862042662) (lf 15503777959) (lf 15503777959)) (lf 1597584)) (node (node (lf 1466531) (lf 117659421818926) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465414) (lf 1130534362313244752) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 140753998643318) (lf 2007157) (lf 2007157)) (lf 1597518)) (node (node (lf 61026049777679) (lf 14227767372) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116066455) (lf 9003074035555431710734) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 1108013066178445416) (lf 3326217) (lf 3326217)) (lf 15033565280))) (node (node (node (lf 80396297311661228071944203) (lf 98966650126366) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 94905178124558540946620442) (lf 138004279771240) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990885) (lf 140753461493870) (lf 1990885) (lf 1990885)) (lf 3440987)) (node (node (lf 118209782145171) (lf 16912810108) (lf 118209782145171) (lf 118209782145171)) (node (lf 1728707) (lf 138005219033136) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 118760543928368) (lf 15906726091) (lf 15906726091)) (lf 86866519416862)) (node (node (lf 10847144907794593103878) (lf 8265096207105371308084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12396716473473078755400) (lf 1130534364192292972) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7986667575) (lf 129756868476996) (lf 7986667575) (lf 7986667575)) (lf 954848892573876252)) (node (node (lf 1369155863667154990) (lf 9298167936022699835476) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 680011) (lf 108861583835204) (lf 680011) (lf 680011)) (node (lf 3227943) (lf 9076870070726705397868) (lf 3227943) (lf 3227943)) (lf 92369446305820))) (node (node (node (lf 702640716170477700) (lf 1134993975838081054) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362575917) (lf 138003206144036) (lf 4362575917) (lf 4362575917)) (node (lf 7047258149) (lf 972886382169604132) (lf 7047258149) (lf 7047258149)) (lf 3342697)) (node (node (lf 1269907) (lf 94563100852268) (lf 1269907) (lf 1269907)) (node (lf 1035945575395639430) (lf 138004279394372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1135037413930598572) (lf 1062977062656868400) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 94565516730412)) (node (node (lf 101166412513444) (lf 1008911876090298432) (lf 101166412513444) (lf 101166412513444)) (node (lf 1531287651155091538) (lf 936825693676109836) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2056427) (lf 9076734941847163109446) (lf 2056427) (lf 2056427)) (lf 783720902826508332)) (node (node (lf 101716973740181) (lf 747682759690207244) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728667) (lf 91269531992102) (lf 1728667) (lf 1728667)) (lf 3424565) (lf 98966515908636)))) (node (node (node (node (lf 1089541) (lf 963856089681149980) (lf 1089541) (lf 1089541)) (node (lf 101717107957911) (lf 1130512367651176462) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338135) (lf 127553416003652) (lf 6510338135) (lf 6510338135)) (lf 3211591)) (node (node (lf 783713206178758790) (lf 864786797241565230) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362592303) (lf 138003206160422) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 140748628820006) (lf 7449927719) (lf 7449927719)) (lf 3441021)) (node (node (lf 794655) (lf 138550008840236) (lf 794655) (lf 794655)) (node (lf 100344827885064449117683724) (lf 1107994370387132486) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722695729) (lf 1107999869891428432) (lf 62129722695729) (lf 62129722695729)) (lf 589891)) (node (node (lf 103915460010125) (lf 5235114056) (lf 103915460010125) (lf 103915460010125)) (node (lf 1540295950055694406) (lf 1153012773601722382) (lf 1540295950055694406) (lf 1540295950055694406)) (node (lf 141304157438144) (lf 8707908152260916215888) (lf 141304157438144) (lf 141304157438144)) (lf 105562780860480))) (node (node (node (lf 4764852231) (lf 774706004842872862) (lf 4764852231) (lf 4764852231)) (node (lf 106115288719529) (lf 129752775164012) (lf 106115288719529) (lf 106115288719529)) (node (lf 141302345474257) (lf 140751448227920) (lf 141302345474257) (lf 141302345474257)) (lf 3244369)) (node (node (lf 99516339626117) (lf 138549740404812) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115624304824) (lf 16846094384) (lf 106115624304824) (lf 106115624304824)) (node (lf 13282160193960349040712) (lf 9076861025044543668262) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 878307490923020316)) (node (node (lf 10773348927598900822020) (lf 11677859886) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535523156041) (lf 127557845606504) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727329169461) (lf 1062958370958917700) (lf 68727329169461) (lf 68727329169461)) (lf 15033172035)) (node (node (lf 131403384938639) (lf 15033172044) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 114359276830800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244303) (lf 1108015265201700972) (lf 3244303) (lf 3244303)) (lf 756691609286066204))) (node (node (node (lf 13624270987) (lf 864777994706092062) (lf 13624270987) (lf 13624270987)) (node (lf 1548443) (lf 135249997553782) (lf 1548443) (lf 1548443)) (node (lf 1990887) (lf 1153012775078117412) (lf 1990887) (lf 1990887)) (lf 3375457)) (node (node (lf 118209782145159) (lf 95669054717996) (lf 118209782145159) (lf 118209782145159)) (node (lf 97926681079912863791333380) (lf 108864000450630) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 140750776483888) (lf 1941613) (lf 1941613)) (lf 10603749406)) (node (node (lf 127005338443943) (lf 1135006070466281524) (lf 127005338443943) (lf 127005338443943)) (node (lf 15034097808) (lf 140754334613612) (lf 15034097808) (lf 15034097808)) (node (lf 135805928259766) (lf 17181638724) (lf 135805928259766) (lf 135805928259766)) (lf 774706006990356510)) (node (node (lf 12282405043) (lf 123159664394326) (lf 12282405043) (lf 12282405043)) (node (lf 104576584825608356753915930) (lf 130856380432494) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3391789) (lf 1153056760375722092) (lf 3391789) (lf 3391789)) (lf 11275567132))) (node (node (node (lf 774704907479523460) (lf 9298113863140357341214) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8389107765) (lf 1130533259848810532) (lf 8389107765) (lf 8389107765)) (node (lf 7852564517) (lf 972891879727824932) (lf 7852564517) (lf 7852564517)) (lf 3408241)) (node (node (lf 103914386137229) (lf 963864884029259820) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874311) (lf 138004682096708) (lf 57729796874311) (lf 57729796874311)) (node (lf 138554371768492) (lf 1108015258624950320) (lf 138554371768492) (lf 138554371768492)) (lf 107214061240366)) (node (node (lf 1400875) (lf 105560633081920) (lf 1400875) (lf 1400875)) (node (lf 119311307530389) (lf 7674737324360576057356) (lf 119311307530389) (lf 119311307530389)) (node (lf 14020088513050675216444) (lf 1071975471858434118) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 1008900884195442732)) (node (node (lf 103916265447573) (lf 891797947766325260) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510321749) (lf 140748629655590) (lf 6510321749) (lf 6510321749)) (lf 3424567) (lf 864776895597117468)))) (node (node (node (node (lf 2483134469) (lf 1134992876326748188) (lf 2483134469) (lf 2483134469)) (node (lf 135802505339063) (lf 1071941932995690510) (lf 135802505339063) (lf 135802505339063)) (node (lf 6376054815) (lf 17181098052) (lf 6376054815) (lf 6376054815)) (lf 3375433)) (node (node (lf 13959831694) (lf 1008905283852566580) (lf 13959831694) (lf 13959831694)) (node (lf 4228243487) (lf 1130533259983028262) (lf 4228243487) (lf 4228243487)) (node (lf 16577798375) (lf 1071947978161815590) (lf 16577798375) (lf 16577798375)) (lf 85771571191836)) (node (node (lf 6510092317) (lf 864786793483468846) (lf 6510092317) (lf 6510092317)) (node (lf 61028331806791) (lf 118761215098907) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577312605488510795824) (lf 134154915610740) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 7516815427)) (node (node (lf 1062952877763674276) (lf 639048) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 122610110881943) (lf 140747018207246) (lf 122610110881943) (lf 122610110881943)) (node (lf 3449251) (lf 8781713142954398154832) (lf 3449251) (lf 3449251)) (lf 9664593996))) (node (node (node (lf 13355835527) (lf 8264925058224903012382) (lf 13355835527) (lf 13355835527)) (node (lf 101717040857256) (lf 137999850586150) (lf 101717040857256) (lf 101717040857256)) (node (lf 1153045214564942040) (lf 135254426959990) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490133)) (node (node (lf 810733704834072708) (lf 1135023665605214292) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 140750441922744) (lf 129750627352624) (lf 140750441922744) (lf 140750441922744)) (node (lf 128108541542568) (lf 130854232637488) (lf 128108541542568) (lf 128108541542568)) (lf 954848888547205148)) (node (node (lf 99517413499013) (lf 954862082686779444) (lf 99517413499013) (lf 99517413499013)) (node (lf 62127843434569) (lf 17181925592) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135041812513980628) (lf 118761215098948) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 16912449603)) (node (node (lf 1071952929991475342) (lf 14227767374) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15034163414) (lf 936838892379308068) (lf 15034163414) (lf 15034163414)) (node (lf 3473695) (lf 140753462034542) (lf 3473695) (lf 3473695)) (lf 711654508266242076))) (node (node (node (lf 9887797121270128132100) (lf 7896071241543333707806) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564827) (lf 90170355744804) (lf 1564827) (lf 1564827)) (node (lf 1925315) (lf 118758262046756) (lf 1925315) (lf 1925315)) (lf 3490145)) (node (node (lf 963870385950048390) (lf 9297969755648862617644) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 56630687948871) (lf 138001997414468) (lf 56630687948871) (lf 56630687948871)) (node (lf 68727060930637) (lf 1071971067906097200) (lf 68727060930637) (lf 68727060930637)) (lf 810742495423397932)) (node (node (lf 6715398561535624495238) (lf 1008906378532192310) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16309199059) (lf 140754334629998) (lf 16309199059) (lf 16309199059)) (node (lf 7986913385) (lf 1108015258624950340) (lf 7986913385) (lf 7986913385)) (lf 86871083188254)) (node (node (lf 16308953267) (lf 15033303136) (lf 16308953267) (lf 16308953267)) (node (lf 2056413) (lf 1108015260638298220) (lf 2056413) (lf 2056413)) (lf 3408175) (lf 783712102304301084))) (node (node (node (lf 43433863667727) (lf 123155906297886) (lf 43433863667727) (lf 43433863667727)) (node (lf 12953559221) (lf 1130538757407031332) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 9002947946860493013028) (lf 15638241445) (lf 15638241445)) (lf 3506545)) (node (node (lf 990895282651873420) (lf 94565516820524) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5436416069) (lf 17181925444) (lf 5436416069) (lf 5436416069)) (node (lf 16040935654) (lf 140753863868464) (lf 16040935654) (lf 16040935654)) (lf 107215269199936)) (node (node (lf 15772000427) (lf 105560633098304) (lf 15772000427) (lf 15772000427)) (node (lf 134704738771093) (lf 1062968268711362572) (lf 134704738771093) (lf 134704738771093)) (node (lf 141304224653533) (lf 8707908146763358076998) (lf 141304224653533) (lf 141304224653533)) (lf 864786795630952494)) (node (node (lf 103915996881045) (lf 1071941932861472780) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369941) (lf 127553416003632) (lf 8389369941) (lf 8389369941)) (lf 3473723) (lf 105563585773596))))))
set_option maxRecDepth 524288 in
private def p22893 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39f6251849f18aa32047668e7c8ccb1a3c332844882c704ac0b14e67802201d2000cc791caa000263ec4cd09e113f6161801d05b1000663c84fd000131ee02d80a089fb13f46364a6d8b9616c634685a71d9d148e251816b097513f601982c51d9a012c2d485af0b5a169c34786010caa1a34332861d0ba2132462a812509363a54051814f1cea0834640849f1d92148c22484fd1d8e31f22cdcebd09d9132e23d84b8899311ec2a8400198f2395400044c5830609aa115c0f7018d000663d8c7918da00cc63b8ecd009616b432a85d1000208340518c5518c608845f540a3824a126c0a8400180663b340258beb18c600042628c55009f128c73340018b5a19542e885af0c0218742d4868f0b3619941628a6d093e08ac1d28c550ab6037c092849b1d2a148c00880a308920b8c0a78c5d0002131c26484cb083a069c0d48b930666025431780a10d2a016c2d8804e8aa3128c25c422b84560e942ac44c59902126c09282c50b5216bc2d6868f0c021954332861d0ba20b8c0a8814f0aa2069c22484c5098e31f4768c49d0a113b3e0258ecd803a319a765c1a9029d3b26162812509360544171820d071a156a763c49b024a0b14706855908ba0e3428082e3034e186c761814e9d8b0dfc0fe80c49d8719542e8439f873e0e6c1f94ec19cda19a275fc1ab029d3af622e853e9d7701147204eb986ba0ed22e7c6550b59020609281a9029e02042e785b78d0216da75bc0070006036275ac00301b50b9e16582e6841700fc17542078416094c1034eb38812108c21e4e2d808a38b2070c3a105cd0376070800d01b9151e09480270281150e05280be89ef151c227854289e713dc22684f28d27064c34c85db8cfa176a2efc1b10d261a542ef4eb1899a140210fc5270a81043612b8251084a043210cc21f043209aa757c0a501b53ab6225844d0a0119be300866e826b048c00f818f02693aae05280c499bf0144038455d8ad616422acc55908ae157266dccdd19be142c66d4dfb81da37ec1f94ea7816a3a9a754c2a31c6d111612e819e888711141ec84428bef1a242fb4ea7882203f2752c44b0a0103fe07580fe9d47109421e4ea180a201ba74fc0f101d601ba049c05101253a76096817d00293a060198e809d37127427f4e9985460ada74bc1a70a053a5624d82e09d2712a428142e1858a0b82748c4a709fd3a3e162803905c53a360eb826a9d1704ac2548464994f00c40198ca69d13141c2d34e87815a0e6c1b34e8585f239f23c5c1a70a091e26742878b0a621e22742c5330a6a1ea22e1c04b0b861a3c2d445e98d0217a2741c4b7029e141c33445e58d1a179273ece751cfa012a31ace6d0c693a0616282e11cff012c30a8e7d8d1a169a73dc17b037539e61b58e778d2e18ee344863a9ceb0b1409285cb0c2a05442a782e28d0f0a5c158459f8b3e1a1a739c2710ae939c61fd857285af0b0c16b4e6f8b8239b634686148fe7048c09a47bb8fe604543dd45758ad215d2735c1bb0a0515ce2b485729cd315a413b85749bc3127425c45398ada14e229dc5b50b8914e629483f280ef14f42c2407380e6001403b43c78a7614e4232431d84f613942bc410b81da042a18bc317078e0c72160c40309be3782064ce2b0b79030e061800701910afe1608251057d0ebe269830885df010c16583af09560bba25ec47f02d212f2733c12b044205ac0b14e6588de04d2731c2cb1ca539861bf83ba83bf077c13542ed859612841764e5f8022036a72ec0a501bd0ba616582e89cb705ec0ce4a219442287c1f946118caa184272cc68f0b85395e293855a85d30e8c1744e5589423932729c3a305d93946053826a8b9300a410080c48b3b16742e4405981e20162727c2cb05d1393616582ea9c97129c724c4af037939061658e409c8f04ec00a45bf866216842df4e45899a13fa721c3310c5a1a42720c4af05d5059609581649c7f02ac06c4e3d814a03622dcc40d0b7138ee05c80b5002938e622e85409c6f05ec0e04e3585960bba719c2cb095e0bba718c283057938be30785b58d0216d2714c0eb1c5118b634e862c8ce71a0433945878ad6161a306c68f0c1938b625781628c83195c318c69d0c8116862d086308baf1a542eb46498cc21922715c59f0c89387e0758e1e9c530a0c07f4e278c2219542e34e258502381270fc4131c3d388e306868f0cd5388607680f10125387e14880fe9c3b14cc13b85769c3713342774e198bde1a2434b4e1782f606f270ac49f0971130e23e854108ae12e2260c4c10896130a709c45708ba13fa708c44b089a13fa707c5a30d35383625285568cf7168433d4df184f237c2705c1711161382614082b69c0309d47004e07825a04bc1354e0582f6068a701c5cb0d1a182a331c5690cc538062b484070a6615da6f3c2951bcd37fe09c8287033937f6048810c9bf702b408545ed8d2a17b26fcc2cd059e0fca6fbc1d303d137d633b85209be7010c1754df1880e13842bc4def82f60a1c1354ded9bbe18126f5c11b0e9137a607f80fb051203126f3c1d3041d198e20385768bc71704283c68d0b95141628284550a0d16962d285e28b33166433184488bc319f42f04de5814a00526f1c0ed02190e161ae83849bc3147c2bc86778cee377e34a86928b771a742dd4ddd8472376e13f82b68b730a3407f45a38b4616e207ec0eb01f9) (q (ReplayFast.packedGroup 6 0xb8c1c68f0b1b420c946db837f1df20eea6e9c46d1e450ca631a8d5e864b373c01984bd1b8a122c78f82e106520c941718f0b097a37146e9846b00b62d4c5aa8f290cd618347918d5e9e5312f46e28dd308d6373c24584b71e4f144c67b4f1f806618742d78f1900953c2e0198dcf097a3714636846d1abd31b62458511063e31b225ecf1f1b0e3c2c25e8d5e9e4b012c00c8b84897b373c78f8d87092a00cc67b8b5316aa0074740804b064a0ca418f85a90b4e183472c85071cda19141718cb7097a322c23c8f071e470b6416b83fd06b6194618c86290ca1191624b86449e3f3c4467b8dcf176234a478f85071e2e32dc0278c4a9e3f34a478f802f0b4e012c7858f219b0e36dc6338c4a9e3f005c00d8c8b17be3c760b6847f1e3707e40a34f19803a357a78bc4970cc13c560218e549e1f125c00c8f0e9d9f11e47674f13892a006418f8e809e2312841054f0f835e3c360258e89029d3c2e17a8d5e9e13146c17b84b698db31b41704e2385ae388c25b4f07803e06243f943d78c760f5a782c485028d3c0e72c866b096d3c061c18eff87c610f277ec4790fe6389c16c4efb8a36368277cc4391bad3bde28d8cf69c67008c16c813706d238ca77ac5f5041d1a5624d803903560c7c34a4ef3836e12a40b2468f836e1a3a62ec37d18b906560ca84d100a516de15082b8810700dc2db81ad01053bc60c184649ddf1154276405380a60612776c2a5057938be238804d0042063402f8e2f05ad3bae24e8ee988f612ea773c40b0b053b9612a80fe842f085c06f4ee388da19f2770c28301f93b7e15281069dbb07640584edb888e0b5a307c6370c1d3b5e21281089dab29a453583f29d9f0c3416b4ec380aa0eba742c48f05c13996248814e8c6b11b425b434d8c6a0d3270ecec301451a5634a8e829bfb018400a4df19c223782640ce13190137a62128de29a33384425c4c7f893a3912631c40d051203fa34ec40d01f51a5630e85d3029d1a3e25481608d1b126474246899bf2318a040c03501010b062b482c08d0303ac6f4467d892231fa333c02f0d19131e28784c68cc300c4765465f8abe34622bdc1231cc90c762b4831c80ef15ac03b42db8ad215ea09bc123026d03d607380f485ab0b0c16a414d85860b6a081c0e902050496092814c85c70b14171414f824a053a32ac2ab1bf9194e2b48df08c9f15a470e45778ad215da2bcc5690af11936330864c8c7f198432f462b8cc218fa300c6610c5516be30085ae8c37195430d46298cfa18a2311c67d0c45188634486208bdf1a242f745ff8d2a17fa2fec6950bf9189634a86248c971a7432545f38d3a17ca31bc6810c6d16ce34785b28893199c22443d78c9e0f5a328c65107ad192e32583d68c9b194c1eb45ff8c9a0f5a127c5ff049d17f62fe824e9d83126c01c832105c13afe0758ed69d67129c17345b7806e16da74ac3b91d65028e01c80a284170b2c105413588e604d2743c2cf1d0d3a0e01c8e94875f0b341d74e0985463822174c04305d1398e0218e62897b128c25e45b981d616e2058c0ef01610616096818482c304ac0b04309859a0c2207cc0eb01f103ee07580fa829304a40a441478252051a0a1c12902850516094814482bf04ac0af44d58ade13522c2c56b0b09160e2b5858283c304bc0f04367859e0d9a0a0c129028104260768108820f03b408345898ad61622331c27d0cc5013e020804e9cfb08fc13f8240834b0d741d841a1834209540d24e75894e3932729c4cd09d938ce0f180c48ba718042e94e2d842a09aa640c4a50aa931fe09281ab0a263a0a63bc057012931b676084b681c312ac07046398d2a18e2631c53907e602b41b34c55808a38ca16cc2c305b10546092815097d70a2c1354bbf82563152322c1251d7d00060008bbe874b0f5c32286890c9d00061d28c7700020e8c5f5400198ee318c1d2800117d6010c05280df044a32041de837f0abe31fa62ac2211c591a362488eca8c2b01541f945b1807e38d22d6c46d0916144c25b43a598ee31b4019800105f6123c16286150b62315463185ad071a0b8c30d86550ba2028c106823f17d60e94640855f18fe07f45df45ad8b623154636803300020bec767803300020bec24785ad0b4e195434685d11cea028c640820d0ab116c66318c6d0b622faa6f9c4cf07e5185600084b302e22fac020861518f30b2c2578e528c2b0004259817517d605c463685b18066000417d848f058a08840208c79071a0b8c2d8861498f3037c0528bbe8cdf16bc33784b6972719bc2d7400198f2000425082cb17250eb61d68e7c98cf010c76a4c5d86ee0fca5c9cdf317d50bae165804505d519c634786708003000463644c7831a11c418884c68003000417a8c6694db172c0e641cf824a073a2fdc69d0bf6093a000c00114da010c5f54a6d98f2000476d8c5518da126c5f58c5d00762e4c0168a6d1d9704947654edb98c63b660b584c08c3311ec63e45b7892a0cb4170438b8a4e155a1c3c38707b60e2a041c0830b6e186276bc41101f5179613181ba839f053c0e785cb8bca172a273c1fd06fe15120f7c1f703de09aa263c4c709cd3b562508e629da7116422d80149d9b085c1354ec39d86186a73ec3a707e5000663c8e7d000112fe25184be9d9314ac1354e7d88ce39f4763c4a1097139f62238c6d006639f475ec4670971) (ReplayFast.packedGroup 6 0x20840738b170c860e3c29786630d22322c1c1835906ba192c20e89d8991707f415b810f054a220a1c7c9a507020d641ae89d9083a0b742a7838e962f0c1c6ef8b170cc6107429789d906ba0e02222c445056d2c5e6ef84030ad2039c33185ff0a5e0d641c049ab80b603d2478c335162e3c2c21c858b086e13cc4f189b904fe100c4788f19122a0c7434c8629138e1394201830719ed23c64d580ff01fa016c64588f112060b442988d5303fa341a645c40309ca0c746a786990c520c64183899d05a226f24d5c9ab060e245464589a4935723fc4de89ab09ca09ec77b4f1d8a62198a78cc0bb01f93c2e58b82bf047223326e2c2391b893bee0878874903f139440f4ef7880614c416d86990c520c6418b830705a22672779c9a5138e26e44ea8ebd860e0ff416883130c4e36de31d8372962f1fac4b587eb1b6e102c2c582850b0a161c24084f108ba133c22a856b0a8a155c64189c7134a2764173854f162d35ee15182bc962f0b7458b8ebd085a35ea75ec43f1bcb0dd41f94db79b6e26e26edc40d1dc136de4f189c7122a256413d84e508060c1c19a8db70a660b6c34c862919ef33dc18c4dcd83a617ea6dbc27b09ca100c19a840d050603fc02d83190c521a6429982da9907108c6414db5811a37a268dc409087d320e1dc843e8c6702340e045a58b4a18ca456c5610b3e1a5a3f5c2a10fd637a44568439057a0afc14182371b8922b615087eb1bd236d42c588ad056e0a0414189b909e6245468d84e51b6e22025b9c6010d3522b63f58db5056a08dc21b82a11bd222b46af8dc4916b1a5c2cf8566915b2dcc3f58db5056a08dc21b858b054237a45c0833509e6371407f805b0a8e320c44888b51196100c272831d0d3218a44568301062d320e6738da91906062c4484dc5905e043c3ea4db5854237a415e82bf05020a0c1428237105e13cc6db8db5137136de087881e9b6b36e427288909b430c241f94d878d3218a418c4d5f80d603fa3f5c2a10fd60a0415b823711992ebe0ce8b8382fe13b22f0c0290bc12d9624085411143117427647eb96e602644dc8b65086e162c21c8bf1170213cc450823702ea1fac27b848502921504014852907052e0615082331bb522865b2858b09e62fc44504b6597e20a8415e82bf04fe0a04142823709e622863ea88a11122232c299805d09ca2dfc5c18b6506fe13da0a0c02902812dce1508c4b057e0adc21c858b086e130412a827f05020a0c5d780991372130c27987eb96e6245402e881f0fd613942998db496e72dcc4f184e511ba14cc5c04cf780ba20825d7c4c309e60cd46f4809b00b626e467a8883175e256267ac15303752ebe2828cf711fe24a44e284e50a6633d46e681ad175d33de0748421060e278c2b484030c9e1a4434c864b0c520d6418a83190702139447882d11205322e2728403063a1a643148319062601741688812989708dc260414388fe050a5f8c40d1c5126ae47f89ab00ba203a5efc40d01fd2e160218e4e864b00c40198bf083ff11e4783402f989633dc19285a91cb218345ef80a503fe3c746458f19005e0bac5c280251b6e357a192cf1d1e3200bc02541ff864a07fc24e8ebc9917322c19281ff1a5311fc6f04cb7807637925f5c49b029d2efe2a2853f03ae2faa175c5c31e0d00be192802f006638cc6c341ff85d6322c0ff80310066312c65b8d87177e34a23b5c0a703c107fe78f8f191b8a0bec247804b0b4e141c73681ff05c51a3e01e8ef28b930dfc2e441ff871a0bac64581ff0d1e312c3b581671a511dae65b80a3041a39745ef45e1815202fa175c1ff005e04c4175803d02e10bae6e28f0b1b0e0bac5c2803305f633dc00d85c31e550bae7858d87006604c46e281ff005e0c940288cf702e206dc04a80991df63c92127c1b10bc2093a0ffc1ff098237120ffc1ff191611bc3b582eb1b411dae78e8ef711590bae78e81ff1916006c192802f05d632dc018876b009602642d48cf7170a39647834e33807e39d25d8c027014107fe69481ff03f22f7a0ffcc4b17be1a3c094802f005202940ff81470282114400a8e9d00a2068a347c02f0076312a175c03d0d1d00be78e8bb1005e357c00e804b0b4e141c1758cb71c6634a478e8bb1005e357c00e804b0b5239643068bdf05d632dc223849b0922361c6e28dd7191633dc7838b85004a36dc0068e549e5b11742a24f2185060ada78ecd5f0602371417a8f208bab17ec2ea81929d97010c1da4e339d9633da6ebc0291e390bae1758dc51db234a26dbc4791c652d4e2138de28a5714ac0f0422b804a08aa0ffc02903fe0504146854285d70c9425482eb16a6357a5aac43906a12d4e6db848f05f62ec40178b5316aa00740258e810b52169c1908327065618347368da105c6374c02d8dd70872026c1aa4f2b88de3c1a792c48f05f6006c2378f289e47061413542eb85d6361a77cc45d089a15126e7c46f0916144c7818f0698f30064017804a865302940fc80c4864b3be419285cf0cda0ca25dfc167177d0c966258325005a00c40198cb71b0e31e46db43259e460c9479244bd8032012a194cf231b9e12f46e2848b06513ca6337804a9e4712f47918dc49e4f0e741cc83f2864b12f46e283251e470c046af4325864a3c7e6c38f0b9b6e0ba46254ef9897a37147938dce864b3c645ef8dcf097a371424580331e3e))) (q (ReplayFast.packedGroup 6 0x27fc09a85c50b8e16d4308807a8ceb025c510407b93fe005c0768af50622234441a82d707e20fa41f083ef05ea0c0402f8b11168a01ec7888a2088c300840148a39004200a412b8267034611844f4818d0cea0c4447e4675831a19d45458161095e128c56e8aed05f6222a33ac1ab110d11860148017028a118451645cb8356125c01881cd0b96053a230c18d062211c426388d10cea06ac30882d7144e05a41808a34828b00a44f4402184ae099c0d180ef04be03c423086db025204c40a28f93002a0b2c3598021031a1b744ff89f513ee27bc0de81ab05ea1bda010c2cb04ce03ac12f89fd169a2bc45868021037a2a740d586f900ba1ad2010c495004205a45a082f50066012c2898b930c691ace12b826703461b6c07880ef025200542288149028a03ac12f80ed0d921b8c35946db88c2095c13381a301de097c0788f951f163e3c36d81bd0256005437286eb13fe143c37846eb86223e82372c9fd0dca29d236dcf8b01de03c436d8f9f0dd62d3453a81ab153a04ac37280148dd71b6c07880ed012e03bc0788f9b02561bac00a4fa18de2143c57a4f9f8db603c407689ff1f3b06b404b89e69f173e747c589fc9f3b06240c68a749f373e6c0d681a915413e6e1f883e907c20fbc50581ab14413e6607880ed012d3e5612b826703462af47ca89f09f2f025c5064f9594be063c7c7831115553e4e4f88abd01de03c4094801515560b2c1888aaf05ea1c3a0a2c0ef01e20512786c0f101da025c0d38f0c9f233a240254145828a04a422880148dc7377408886e288c303bc0788461002a3e3622c8f8c88c3116c23084fe9f1f03bc07886e70dd20052187cf8f061e0c2c4fa4f8f93f20c4457046eb81da1bac37486c900fe284418889e69f1b117c27f46e595e211e401082cb161a0bd43724f039e0615ea372c03305d51b7622882cb0dba0634374831114ca2b740a2816915da0bec37246dd93da05140b389f28db703bc07886dd0db600527c5c18b13d93e262e7804a80ef103c14580769f0f12041c04f858822015c02883f304b203fa7c1ce1f004a3d9a7c0c0cd01a600527bfc20103853df61fc8f4e81ab0aa421380d502153dee20b89889ef3115c22585449eef0cc42d086469eeb0aa406881069ee70fac1f283b49a83350417a8d6690d3352c1818d5c8eb321a408a87588c9b15a43264e7787fe14dc16d8e771ed93dc626783089edf0a442c24f6d86b60dba7a9c4031b0e3d4a7a8c4131ea13d9e2098f669e5f09bc0e28f6c9c33095412881551e5d07ae70c81ea838712140a441bf838609740df431d87f21fac18e4f6d82f2064a7b5c35b0c95193632685789ed30c446854f67852203f23acc75912e526862998535134116f60e985bc973b102c5ce4f65854606f27b1c3fb0c9d3d861b280b09eb310fc1ed83b49e87071c0bc84e300ba064a4d5cf430d2d16964d580a08667163415f41b180fe06c42d283329e5b162c2c2858709023cb42784b9d8b16161a3accf590eb221a44d2811717393d7e20185789ebb05e42ea4f5b82aa056c11f4b9d973a3d1e47984e313352e764d1879d0506103407e8bf111e62e747ad89a6973b162c2c28d7b1e8e267c2828923013213ec03f81c717393d6e02d88f3133609ec20185790d32176c7aa892311620a8c15b82370472257467b89429eb321a4087880282bf01040af4e0f9ea6383c07a4c838812320a7abc319079a10aa2fdc153037917ae1fb842a87a707a42f585f10bf618ac1e9836e9eab05e40e381929ea7139420182da9ea30a442c345d988060c72126c535049709bc12686050562092c124819303d217bc2ec424d8bae17b41264f4f860e0c627a6c35b07253d2e1de8f4988461102126c193049a07a27a3c4410886108c7a2c37f07793d0e31d836e8eb31d644344f41846e0ada79ec0691e793cfe09c82029e7b018c00a4f3b827205ba326c64d0d353ce62f98de78a9e379a79bc4df1bdb0ac46f6857899172dcc18945f784ee322a2dec29d083e153c081820f0bee16f279ac40d01f93c7e1468f1e9e670d840584f3182b63cbe04581ba9e3f10346af41478906051a6facdf50ae53c2e09c8dc51de715f40cf4dc5827208126dbc2811af536d61ae83b292df01ac70f493f860e0cca478c03d0029228622788a090af14c4299893e8fd71a6c31f842a8eb3045408781170f3a1fac3ac47bb87fe193a3acc7bb0eb210344b747eb9346200c0358bf08eb31fac3dd8d5f0f2204543ac47eb85020a343ddc7bb0236043c42b45bf850a35ea1c7c2ab1b690a4e6db89d511e20a041c787eb1b8a0cd46bd8eed057a0a4c4dc8c83138e0c1c44185bf00fe24da2dfc9a50b7e27626e2c58b13c536de1b487eb071e23c4140833513c6162c2c285870a5e135c77947eb871e102c4f1438f91e20a043f5838f07ea10dc204840d057a09746db8959104225ac4ea81d304ee14dc0f485f10bde168c34b80f505b6016c26b81a29b6f23c41c78437057e0a04776840d1b890e3e47882810fd6357c1c78db712b233dc4b545bf88420b742df81029def115425c4db78806101c4044cf783a609dc2998c8b8c9e2c5e70c81e8871f23c41408d5f071e23c41408eed1042198e0878882871f26e447882811abe1fac21c838f080620844ea89a505a214c43318db70d2d0e3e4e3896b060e100c1408d5f0ad2) (q (ReplayFast.packedGroup 6 0x5b45448ec109363c34507404f809e16a403d81890032051401085b503fe0c3c23d85b31e2619c4387cde114f119c6789860d030e006430c8af505ae11d45ac8a09147116ce3068189030e29a456e82d708ea2c545048a30809f01ec0a285b503fe0c3c25e803300622a3c522804f15ad0c3e07780f113f62c9458482f90ce20c3c0c485b2861f27ec5928b090ce20be407780f1061e16ce53881290e1e23d400a430f8ce200cc17c801901e203b4789804b05d62d142d484470b660c3c50d8f0d012e06dc54c4671861a2bb20ffc07b028a16d472a8b2513f603c407782cb0ce204ac00a801715da07fc53888f5805228d20ffc2ff11ea07fa510c04b1d12191247ace271d9d19c672a81450b6a01ec4fd8b2515322bb40188019061a0bfc02585a90b4e183428382d7088e19840a788f5143505162da807b0b9605144fd8b451442289c7208a99006219142e68e591c9a19c40148aed03fe29c2513c5b5028a28d2510c5b5028a2c24576878585ea179a0a2c02104ce095c23d8145033a12e4338813b0981020e4f78aa1151e020c5054781837a3e623b8c019003a27d20a2c5cb004211ec133825f028a15440de46b584ae097c15b41458b96008423d807b0ee21ad47cc825704be28843c08ec704ae097c47d814506ad1dfe0b684c08ee33e6403d809b0edf1dbc3bf8771038e1e5a3bfc1c503921de23b7c76f0efe1e12510cf9b094605840b582b6943b38e4277477f83961dfa4fec4951d0114ee23d8ef709e1017e29d805e93e7178c32245cb93e6172a47dcb0505ea2b9a2e5c0210b6a01ec4fd8aed003223ec53881ff08f2171c2e789fd05d631e40188a1b0b962a624fec2f51cea2c2247dc48311f6391424484a70952329c54c804b0b4e3c344fe4a0980523dfa4fec5070cc2286a4f9cc7f004127b609d84ba91f739d447d82f51bc22c2247dcde115d916d62f385b506020bec47d49e986020c0c57045b58bce01ec4f4830105f627d456e8af513da144c5328a1103123cac0b285b493d3179c07880ef02520c0417d8add059627a400a49ed84ce097c07880ed012e392410549e9805228b247dce7515b923d60d38f98911700cc79246f981423882041c04d065a020a37bc4a71c891bae74b814e8dcb00cc17146e3899a3a2a111c2230aad01ee03d8ab90bce1b761808aaa8db7115427846b381de03b41d180da8ce704fc0ce467181de03c4769413584ce097c07880ed093a128c0de8096817b115427a407b955627c4133825f00f6127425184a115862a140de8aaf007203c407682f51e1e3e5a03dc4cb004301ec555807b13e22af401080bd031e04d452f40bd80f6008405e8135805228aa05ec3e100f627c455e83110042005c12b82670346297c01581350ce602f40fe88f50b1219c4565413594be0c442388135111a171c0ba861105ae0bd472a8aae8ce70c4423880eb01860da40a686130b3a04d22f3c0ed0eb101ee03d802115e2005c4fe85e714ea00a451b45e783fe171c2e785e716823954586803305ea012a2f3c1ff0b8e173c1808c790096373c50e8031169a3e640db8a9c861f013402f414588720af203dc07b061e051473a89f6828b0c3c010814505ea27d20a2c0170066012c2d48e59028a27b42398f8b0fe627b22e2c03301e203b404b81b713de118624d8f0c861f01ec010801704ae099c0d1830f0b8a00cc23085e714363e640db8a9909363c34337c2f515d9179e019851708d20bec2478f2888c3179c57682f508c1179e28b846905f6123c3378c788b8b39d40c68b0915ba0c4418088ee861f01ec01080170bce11cc2e2830f00660bac17a85e985f22b82187c5e9031a095c13381a3061e02747198672861f0c3c3b945c58bce11cc78385c70b9e01ec010801701e203b472a86b305d631e40198031142a171454746b38bd219cc17a8ae716aa2bf2339c3e104ae16242398f070b8e18440c6801704ce068c58a8add06220534338c53111f5179e03d80211a52063412b826703460f842f4858914fa179c47d85330a6200ac46c80bd11e917a623e8de08bcf0c4453245cb81e203b42e2c1b7012d11861888e2e82cb39642f3407b84ce097c03d81c1034e008400b84611f16059423987f30b8a17a40e685170a1e2d144ff8f11162200cc17584c785ea2bd2230c26704be01ec0de81c10042095c0d18029034e005c23085cb0a1e1acc339818d039a179c33884c7145919ce4fa82f50ce51ace287804b0b5617a40e6818d13d1172e4ff8af5031a0c44446816715b1118601986730b961184588467388c227da2e5c50f031a07342f38671098e2b74230c4af041505967c589ed14f2143c0e685e70ce2131c532407b8042095c13381a308c23e2c03d850f0ce605942e58a5a82cb1184339825704ce068c010807b0a1e3e2c00b86b30db6059436e816b14c51b760ba822114751b6e24484af094629a4538803308d20bec79446b381e203b444381ad012e2822339c6b304ae099c0d1802108c201ec7c5850f026a171433985e90b6a131c07880ed012e284235acf9901351ace12b826703460084230807b1f16005c4f684730fe6170428386b30d6a27bc364c0310c891ad628789ed08e6005c3f98e590cd61ad44fd816b13e51ad624584b7060227d2359c25704ce068c07880ed1f3a221a2dac1ad039901ee7c58a7908e6) (ReplayFast.packedGroup 6 0x85e05582168bd300e45f545e780861aca2f1c28d1abd176e2088f1881c30b2c07045cb854a37a22e2cd210abe347a24ac0ed0ca911a6241849483e707cc23445c3850a2e722dac4131edd16ce07e80ff00a238ea2d3c25d04a2067a2cdc2a719e914ae6f187588993098c1298139033d131e0de81c100a223c224ac02703320522109c4810dc508461098249042111d620e835b1eee0e42115c02501ee399c1154469814e14aa195c0311cc9011607780f100890c9e1d0855885d712042cd42e388721632170c10f022e1d42098c1e309ed039601d8096813b04444ba408382620392027c49b0072141c375402d804611e43f94019897e006426484bf003231fc2f3809d11f6013c17082e3035600b2027ca8f05ea2a2a016c4bf0106179c04e82e305c2006407780eb005a013c17a8a8f006219142e68e5914622b5c76280bf0efe2c540f18a6908ea04da027c26704be06f4175804f00762902175cadd01d603b4508832d0b6620f2171c4c7162100b600d801d01d603c43b8802d14c90b8604e8aaf0bce0bd4555409d8032027425f4083803212fc0418aab0bce0bd404e8aae810712fc00c84c90105051618f89fc8107051404184bf003231fc0018a8b151e0bd400b8aa1009e12542e28a0a828b020c25f8019028a0b8463f814b002e000c02782e3142a286434a8a1e85c700c40a5804b0b4e141c736864505d63b0458842e18006008423d82e0828b000c010847b028a0b86265845509e201a41a94145828a0bd417f8b00828b17a456e409d8942132a041c0031caa006600c85e7028a020c17d830113d22b7404e80251459027616584bf01d603c42348e9f00ea2a2c04c8187033212445088a650cc2006c2f1857a8107179c00c84bf028a099c075825f01e203b457682f505fe2c2459282cb010611a474f8075013206640dd809d02e21f2408788268107009451a40458252009c00a402d833201d200cc021005a0114041803d05c2183c1718a8513de006402585cf0cda172a171c021010600f417080450c1e0b8c3b88491004200b402585a70b9e141c3368e65064e06ac5578e8109f618d45554327804200ec52a42e3804200b455c89fb15322d1400c8a2085c301143078021005a020c01e803b149a27ac00c804b0b4e141c51e878b1cc9039617d8b00810701140418b09142a2abc4fb84bf0c0e31e42d385070cce2a3c2da89f7142a2c443038c790b9e19b42d68adc81070114010802d0bb60bec24780830082039400c8e8105c2010450342e18042010425f832d0b6a2952072c48f05f603944f289e70b8616a42d3860d1cda0b84171832706560c843b88dd313e9020e3b88021008e123c17d802d01da012c2d385071cda0b8c1c680830c26282a041c2fb091e0084016804b0b4e39b4171838d0a0e097c13381bb008e03b40418a850c27028c10680dc81070bec33385050105176e010802d157227ec50d80190bb6012c2d38507149a010454c849b0cc1183e2ed8b090c0f0c0456e45db85f619ba2e2c32d1d01051636e8ab8808b097c010803f04ce01140dd8043005a12fc0a285c515862aac5428a0d157227c41808f0e8b8b17142ed8a1f1436282c7718a108bb7170c2d385cf0a0e19b42e586671e2e2d122e5ca99154216b454545c5949a0c0452045c398f227aa281c4a70a0516d62548e4480f701ec59245b3821e1f7a03dc07b161112fe57880ed0eb20bd458684bf0086294225fc4bf168203b43ac830115e116ae133825701d603c40378073004e067a25fce55161a03b457882f50eb111a607780f10256011400a4461804a01d2223c47900460fc62e187f287d3046c087885a8697000c04b42d78c1e0b5a089c11310b10c3e23484b685e31d74087875085d72acc5968645152507fe203827d0af107362ed860682d33cac0b2c165039905860d58a6d0c8905162538eb0826b2b9c59b82f3160904c617b82fd15b9027650d81a9153101ee1788aec809f099c12f8780804301ec133825f01e203b40a281ff00422c042e58b2d009e06f454980970356027450c832d0f05013e0a2802103fe2c04019877100f627e4027800102620bd4570413185d611e4570404f80f605142da81ff061e128c2e5826704be05a40b086f9038100863b8804f00f616d40a281ff061e008409a833707d20c344fb813106950fa656e8033063e0c8457a8a11099a127428181b708c22a2a1a5c3e913ed04d60ff813513ee0be40108e810912125472289fe826b013c03d85b5028a07fc1878021061a2b7417c81350c323c4c57a413580f616d40a281ff061e013c186834b04ae099c0ce8129004201ec2da814503fe0c3c23d80ef01e21e94394809d002a04d44f6434b804201ec28a8c7f15e9013e0ff804f05f20bfc56e404f83fe013c1a589f687d30c7c4ff434b806601ec3b889f5009616a42d5860d0c6e0b5c1a5844713fe3a04098c3210b8a279a027c04f07d2095c1338131033a23ba1f4c07b028a16d40ff830f00420fc41f483e107de12fc76a847b1e261c3a25fc07b028a16d40ff830f097e22ac0b68ad6897f00640198e7f028a01ec2da81ff061e008401980190b66184c25f86711d060b8476d8a8a8ce30c7c1908eeb07e2099c1f4825f07c20fbc07880ed037a19d2309c0330c2616bc02544bf88f612fa1a5c515063e0d2a2d9c03302d2)))) (q (q (ReplayFast.packedGroup 6 0xc3e28b830e8a133a240b68aef003a3b4c7608a9b0a1217442e78dcc8a1300c42b78ed5169212640a78151034e14242538b0b1db618742d78dcc9db7153c6e24ed58ade15b42528e0d0a1208340d381249da73b04744816d153600c455d8b470c8a17442e78aef1d9f00746e64ec19d1205b470d8a4f96720ba45274e9f8ade09a413084a71cd738cc73541618a1e058274bc56d0aaa155c1c6820d1c393a3e23f84b89c3b38746e24a658ade15b41658a649d1712840b94e899cae2b6a741c1ab12453a062b78e909cff0bec73bc30115bd399e58e8e6585ea2bfa72bc25904c215ac724c2b70b1d27e62b689f89c832bac17e8b229c7338e417b82fd15bd38e658182f315c538be1f382611bc9144656385111569389e22585549c432d3c2d68af29c372c2c17a8aee869f11b42358af885af0c2c23882d7069d347e1428d1e9be7062c3f94b6b80160c223d8c18b16d51e862198f268f3f1e843d884e50f3d1e8627184e10f4137be14180f88953127425481709bcb042c3ac4dd3884a0a940854a0783f6281a6e7cdcf1af936566be82f91b29373e17a8d569b9b00c40254dc589363a3a6b9c2f51a0d357e1418ad8946f003451b489389c6224a455c2a51155347e2c58584870b10241dc83849a233e1c276856f1be533d6142858b057933ae33d865c99a3072c158468b8c921a2a663c4a105cd26ae3dd853713552dee5bd830105f63302504c41f14112bc614e8af09967099c00c84d704ae068a653c01b0001131e2058f2c825b04b4263464d84e2193264ac2871e151a3601c868c975b045c08e87b697370a5c14a891a9613045c3664b05960a2e545d681ab17352c165848b05192931e6005800300e9106e20d841710f531b620d876297d7010c71a4b9d895e11925bdccc705ea33425b8cd0905ea34425acc28b0b112d3612d825104092d06008800700e12cde05480c093cb0a1c0cf89e503452cb6209858885c310a41704b25860234fa58bc8f501f9073e0d581ce962b2c546a682f51ae52c5617d83011a6527fe3d183430f39125e0c5818916f5073e24b81ce8e870a2c4ff42e185c204743a14b118b3e1592580c1170ec502f622580bc86f70dec6f2411f8a622c0208cc25b0161044e08c81130fe9046608c811f0f792c3608b8121023a1ee236ec02107e507d60fa86dc8e8f048408e87468ed3115c1b347658eca1da24bcc3fb07f225e23d2ce070f4a09aa584c1ad035232ca582c1af19d51d9e5b8818f18bd1d963b287668e1f002c3874b0189ca09ec7a94765838a1d9257ac4110bc5031e0068003018d2bc620f8102828f068c014814695db0a8415e4ae790fe043c40e4a3d8a6628f210ac26b042a06ea570c47b1c352b762428540939f149c2a0844b1cad253e4a789cf12a5253e299894e95b3104407f4ad7846e08e40f049ed827627b2565c275080203d2455c4271155253e298894e9587016c70f4a9989c22a6255ec1af192d09b613681e8957300a40ce4ab384e215e223bc4770fe52abe58b82da84cb0d94058826507e52aae14e8968954305e413985fc953b0a0c7764a998a6615d216dc27705b526d60028011018907967b38f83018906462eb85fd03ca06424d9ce1b099a3a92487ce111ca51f263e489b51222138c4ee47c9921e137c3e4490f9366243a549c28f04d52a3e0ce84cd090613b2545c44d0a81273e29a89ce95130a6c6e64a8582a60a9c70b4a7d8022001c03745f78a6e0ffc2fb4a798b1a36da53ac2a11e81298e531893294e30a9414082bc94db0a8c7a042b9854208dc15c4a698a6a07a2532c4a108c9298e4fb89de94bf149c7bc855694b70d841af81e094ab08dc15f4a1d89022872528c1dd04d5293623f81a0948b112c2a04a418156078251ec4070bed28ee0d1819f140f009c78242bb8516281c15d4a398a9e275a4faca3113ea01c251bc003018128c6005800300e1289e145853d081e1622510c31716e617624d9c4e51365287e1e2839294371204277412d825a04ac0de4a19890613ba262c56f0989034606880cb002928560b180410375058e0e081bb0952058a503ca070b69083e2a7820e94230d941f945d58086037a1eac1930baa17741ea86010631283e01d80d8941b0f3c1c94a0b853625a2504c54f1e99281e0fe8f6693ff104c7b381fd0b110f862b582870dd6067c1f081fb0b1108b60eb822c93fb042c01d8de293f70a1c05b806d01f127e624f855693ef13ec4e149f5800e037a4f8c2a31bb927be6758ce70a1633a24f6c06d033927ae069810893d304e40d0412f825e1e924f3c56f02fe09aa413c0ef03b237ba048c091104d279609f8ea091f7378c028875c91eb02cc05b801491e30a5c14c883e91573e04085478b84c60954133878a907b098c12a8204904f023c00a47df821637ec06f47c989c223e23d2c1d900291e0e0de878303811e0607e878101fd1e2e7038ef104d51e0e01e81628f030094038477181fe03f40128cde8dd70a1c375475d8216378c01d80948e1f004406f44c9899237ba37cc13f03411bae0cf86dd83da09aa2d9c4110b6513560bf84d48bb70a242ed46b389be3d7a34ac28901f919d60bd819e861f1244187467181d63e12337c3f706dd195617b8c6c8107123c784407b810601ea31bc2771ced1866045809e8c270ce47be460f850e3712303c0231df9) (q (ReplayFast.packedGroup 6 0x1b8a1a4c009008a00821a1c0071d69044e1a183390cce267204ec11310d60274403430d8c76189a167c08d055638da166c2ab0c6501ee2138a2880131c6403d873915ee0024186856b059a0b3c0758a87132e10b422f430d88b2114425c807b0e72118c57b830d077a108c1a444638012163a1a4caf70de210cc2068b710a46118a186c07b0e722bdc22c8451097200242c7830d085a10945b883490a470cfc19b8720861b1024378407b801210a42918a2f16920efc584807b084e104418686f08a47002409086fe88c700243a086bc88bf2bdc004840b059a110416784231ece3d142da434980121c0c08a86d0861b00242ca42cb86a2027a159cb9f157a33f20c7c06b0339004e2c68a9c8013004c004835080f7047436240138e32284c5a980090e720cf41a48728801f063c0c48cdc80133e3422f845105962bdc004858b086a10bc21c800f09de1ba425f8df9161e2d3c3978b2a801f003c1408f8d05962bdc004842f086a1144009807b09ae00646fc82611cae0acc3ae8e170a462db435342b388b2114416584b916da1d6203dcb9d0b5601ec6fc400f85022bdc004858b08be1144276807b132e03b412f800f056d01ee1348b7e801f0024159858b08be114457b84ed08723e34165800f16c2385c4cb852300f61d62007caf7001210e400780131725002657b800f002621a421986af001236dc5388b92801321a4205840908a2118c29f8f8d05962bdc206845f0012004c27a80750dd21b346c48b871ba235846ea831f061a1c74395486995ee116422884b90de210b421288690eb126ae1ff835b13552e7600780211bf20964134804b03392e4e04b809e846709fc1194a29811a28a2366c45f08a213bc21986e91b45013e02785c115351ac62da837f1ecd0b3e16786cd0d612dfe025819e96e30b2c6a58d7105e63672434cb5305fe21a25b6ce7f1c352d86025826904b2067a5adc2710d652c260908b0896a70b2c5a982fb1a812d4e1658d310602359a5a4c3c1145d2c8e19d83071b0d2c6e05f838895f32be45b84afd86763d3a2dbc239057d08ce11985b695f71acc26f86990c520c5a57cc2fb0602340a543c56b01d6104c6fc478586720c72366c2cf02361b32378c6f11bf22bf4165878516351bc638c82cb1ccd1ade32c842a859f045408786b6859b102c2b582cd059e1bc23a0c11b0e051bc60768a868dd31d04374872109ca1bc2374c4df09c21ba257bca2f0e312bae1528b5295bb334c62d818f16d92b561518e7a959f1094553c40d087d2a962398df29537062c0164a87884a0fca532c18916fd293e6bc82f51aa528fe66282f5199d28be1658a13162928a61558de28e5f0c7c3974a19885e10d41f94a1388b2114425c4a0583ae0a1c79f4a03880e322c0ff4a018cf614724cbc435085e37e23cac27f05791c76298871c8ea32024436811112ed086e10d8e2c899b133426881c08db7112c36d43f18066006c1f8474788de12da37bc2831af519f613d84e107f615e2334c4b5105d199e1a38341132d19562668ea509d90b6601182d88c3b102c68f45d1885216322e7c03b012516be248851b0c3916a675d8a9a8a13157c599830f164512b62b78e9a806f00dc1908e8487af0d6c1eb8f6c844715b4256822282a30e342ac82251bc9012e0a8804b116113f60148f1a897b2d2c2af8b608957267c27d89a488db0be417a8ae2869f10e41a74151809613040a84161806205821a7c56b0b1905461a781511c350bc617082f088d71d1c3ca811b0ea10d3e17d81511ced0b8e0d5889a82a30d3c1718aef069e15b4575846b02a22bea235c55f15aa195457c434f8602293c171c12908fe2992041c56f0ada0b2c5ce404b8096059c744404b9d1214240258a87151a0d3c5488a97010619ac306846a810711b42b58083152a0b8c554446b809614245468e89145200a4193836903f203140528a3e865300a4194434f952e1954552830f0abe2a9a187c56d02a312ac1d0855480973a2432a850902a2141c334804b05f63a24235830f0ba2173c01884bd0ade15ac1a784fd0abe280c2d48b5089fb14240a885070cd2012c17d80311d1211ac33e830f0ba2173c25e861b1b8a0e3427e85af0ab2129411a8e2108d228022d7c56f0ad600bc50285a98332286227ec56f09fe3a5c5ae446b85f600c432a8acd0abe11ac74b8ace8097054428386690a12012c55b8aeb060216b41878b3d160e1bdc59d432788da0c0427e404b9d1219540a885070cd217442e78509069e012c19383030a070c045714327892212dc7678aad0a362b8a025ce890caa05442e885cf00621424193801d0602012a193c56b15be2be42af8aff15f610e419382370b210546018850902a20c0417d8aad0c8a2b7c74f8af682a33a242b6856b0b5e3a242848add0b5219b42e78ecf00623a242848add0cd239b4322866709220544106832b034e2bdc5098a430076140c56f8dc5071a397451745038ade140a2d4c34f006219142488151041a0cac0d384b716b6157c5c9801d065607246e685a90c1a2d2427e4b938ada2bec7068af696b714145ad4b498ad614d429889950472256a56ec49100620544106856d0caa2b342af8acf156e155c193846b156119562b6856b0b5d11ae2b5846b0abe2b3c55b84a515a62b1c2c6865508722ad230ec4b7172637322d7c1fb15b9) (ReplayFast.packedGroup 6 0x10946f48009021511be0288025001111b66f1846584a203fa223c40b084a0a4407e8bdf1f0637a4085805100110fc601f8e4e834b108c0d243c7899e0ece02a83088013002465b434f801222aa1a6c009162d04be004812e864f00243d24323801223d2068c00901a102460048090863f00243c5430f801216ca096c00902590116004804485ef002437142e380123e0216cc0091c75088e0048f3c8443002474e41e380120f1a0a2c00908c900560048014826f393422a8308806f0bdc1a68036826337ac3c84083871e1d62019c0330106236426f88dc8107139427089468067252446f84e312ad008e2b58033004609641308e48809f11ec27740238106013c0198023069e2ce2041c023009e00cc0258083026205c4458834f05f609a41308a97160e3a040de8b3d0a260b8a098cebb1cfe09841f38de5044214ac34780830066008c2b5858d0ad610e459e85130b1e0a4c3cd40a388720efa041c02300660d3c55b40238046013c0f1804f01462aec0518ab505fa2ab2011c0a3009e008c1f3826115762ad404183030a55020e1f382611c661a3c09882211bc9008e051804f0046144455d4023809e028c0a28ab5158e008c558831f133d008e5638abb09162ad40a2812b01062ab40258a610e8e19ac72c860d08de15ac0118e2306162b04193813709020da44d08acc828b3aec098cabb156a0bdc55840a3809e012c0518a73164e2bbc23c8131030e0bfc22383f1006216a45854131809e028c5778b2705fe013c0518aef164e04c40a2804f167105162b7856b028a14542778e11168d051613083e71bca1d640258a73004615ac1118145168d088e4d98a290f3505162b580bd1cc6051458540a38262012c2b7856b01460004571802308f2088c597830f0a0616b4335860d1cb213d416c813709020da44d08b30861f012c0008ae30046061c2bd8e590cd60c042d6422395c615ac111818709e5088e0258001004615bc2b5857b0b8219542768507034e12041958b310abe11c2051c04f0146088c28d830f05fa012c2b783e70f361d645148e9302a229ea187c04f04460bf428d856f11161e6c1878e93036e027a187cebb133a2c4c1918151142e0b56046875884470bf40f1c04b1c15028e0258a6708de146c181801b0b5e222c0518a8c8263013c025826904b2067c0988a6715e6062c4798aef06062b8a098c04f009604c4111848705aa078c187800116620ecc2848e38861f078c28b830b05fa26620f1c04b04d209640cf81e285ab0024025826904b2067c2b7856d0912119416a8a73164e062c18586e685ab04ac2468491061e2a54185870a8447013c098804b04d209640cf846d05aa1234248830f08e20c2c477818b14fe088c52e44719666088c54a430f85fa38e4720830f166511b6025826904b2067c02781e394e6078c59342d58602145c238804b07660004185804b0ad612dc335860d144a0b540fe836909ed0ece28b84710046062c7814131809615ac5958a771686146c011847905fa0ecc23686350cd6183472c82d9026e0da4098446d891a12440178223153d0ece0048b43009615bc2b6848716a20ecc244849108ca04ac54f43b3809629dc23c80230c6a19ac3068e5905b214d409b404f9db2013a051cebb15bd013e019804b0ade09a4130804f09420ecc051834f097211ec55b846d16790ece2508e6a81470ecc2b7856b01462adc59e804b08db29bc54b814b16750ece63383e704c229246f282ff1485078e0c5830b11f9052e0c58160809f00cc0f1834f0296013c256846d04d209840de804b02a229ec5518b5d165e006c34641e38ade3a6c019804f02960f9c1348b3d04c206f41f683b102a2078c109c9c1125e13ec4ec41e3956e0b7449581ab152d054625589228297013c5488b190932012c535856f0ad62ac400d803101462c3c239818b0fe61704283814f0c8a069c7688b12814711ec276404f809609a412c83e707da127c4fc804f044a0ecc1a780a314d62c0c0a58ee9033e2c3c5588adf0616062c446414b8ad608dc2c740a3869e27e4112846d1c5d00ce3578b1d1cca00ca027c56d093e1552019c03316962b6c0278aa902d622c2027c0090d5e2c740198b4b0ade15b40518b5f093a2b4c027871508c9013e24e804b150615bc23d8aff009e2d5a051c4f9029609a41308ad3037a3a0a019cadb0066088c55486af163a123c0258a8307ce098400d82fb1d2e112c2528b5f0146054437240a380962a0c2b7856b0c2e186c72c866d0af61d1c0c3850b09de2d5a019c6af163a0bec0258a8300362d8c247846f09660b14091856b00662aa425e81e3041a084c0518e1d16ae17342e9854b1cb211244d384db0af5078e3578b1d05f6012c541801b091e11bc303895d0a9e078c3728e6f0fe5078e0c384b3097a0bec0258a830036123c23782c5024615ac2a7854d0dca185c72c8665026e136c0f18a1d16ad181e2b589a68427012c541856f0ada15ac2408a1b0a7e061c1b4860715fd00ce3578b1d15a6002417d848f00962a0c259856d00661d1c25e85130a2e2d7c1098b5680670bec0258a830066006c7c4866c8d5f2cfc1748a588d4f268442b89408ccf02a46fd825101f918ce1ae83b90701148e00481a3033e0144723446384fa0174707445f84c609541014169831205a222cc00900ce37f2228c0090906))) (q (ReplayFast.packedGroup 6 0x105c1c886430c4a0e3418282c3058e0fe418d84d70b1239845748ae50bfd122616182c709121b4c36a86cb0d4210441fd8af51c521b3c363805b09ca0c6a244c4890e0a1c1c3518af50dc217643804489882e177c21584890e360ce439345df87f20fec3914489882238a41418ea7066a1ab422c84018112027a1b6c2d91d7d0dae14182a509110c5e31c836c862b0c1439b82c9058a105c1fb87250e5a0ce421586570c620e42189c737060b0c4c18a86ff060a1b0c5f8805b0e4a0b0c16482c70bbd0c4e1898317083e0c1420080e70dfe0b0c16482c5072217fc32185690c721cfc346836a862f1b5c18a86ff060a0b1416385cb00f211d439643158e2e1cb419f873c860b1b6438483150d860c1439f849f021e1b5a182c0e70e2e0c1439a8569080e1cf430f872c862b0c4c39980f30bb60c542c5873d0e7e1af438b86fd096a14cc20f868f0d16159a18ac283081a03cc16282c7062a10fc22186bd082a0cd4347872d0c8e1684198807f1af61bea18ac5db081a3b8418282c3058a0dfc35886fd0e7e14cc60d8b851a750c4e39a83058da20ee439986ff062a0c5c53883050e4a0c4c39f86f50a62118a18ac6d107721ccc18283130c421b3436a4313862a1c94211840b06260cd42204621821e0c1218bc6d107721ccc18ac3050dfe162c366873e860b1c9418283150d4a1aaa18ac305066a1bfc36883b908460c542068bf11e3e110402d858b062e1c441a28730862f0b0c16482c707fa0db431e863b0c521a5c18d831709be1b8a18bc73b0bb21bba18ac3050d720cdc35d43058dfe1b441dc82c3058e0c1418b86bf0d721a7c18983fd0d2618f431186290d820c541498c7a862f1bfc36883b905860b241638bf100b60c5c35485df87fa0c54186c30d06d90c5e37f8bf100b61b441618f1f062e10e42c584f31a861cf42ef84e30de50c5e78f86ff17e2016c23c840d0da20ee4211844105260c5c31386210eb21b0616182c50dc90c5e16182c7062a0c5c1fe84e30dd90c1616182c50d8218f4311870d060a12d438f46c18da20ee438d86ff05860b241b6837107fe14bc30e87228d271a4c360431387fa1bfc16182c9058e170c30e84d70a5e0c4a349c2c305921a4a368c4230da2103421e86ff0e061c945f8805b066a1cfc39e85df858e0b0c20183150c521a642ef84df15f615cc13b85310dce1b7a368c6d90e12108c39e87250d861b44381873e8da31b4438b47038816162c21f46ff8db21c222ffc2c9058a17fa378c53506e1187e16482c70de21074325861e8dbf1b7c2ed86ec8de30b0c16284b5067e0c121dac42307691ba601183f2891b0a342dc806501fa01b424646d98e7a045436c46e79e3e1ab2189c313061a0daa372c4b506091a961a286a48dc71c4c1a282c3058e0c4c18a84e300b616e437946d98dae1ab41c782c30a0a1bec0e4872d09f63322368c4df05860b1c1a28a028c1319243044245848a083a2ffc5ff0c860e42366c40705860b2478e85311cf11af635e86d68d8b109420684408d7b11e4361464d89be1932357c4df03fd1a4e29883ff06d51a3e16482c507211a36297861c86e709fc746437186e20f141b946878a5e159a336c66d1aba0bd46c1466d86020bec69e45ff858e0b242ff466b8816162224bc4591dca0162007c497001d199e21280d1021519961378cd08cab03ac33383f28ca7005405f80c500ca2b62322c28d01fd077e4b786db1ea106a65008698806b06a401a8124825304a40ef44bd825212f2237c12908dd1236094848c88e304a423844898252122223cc12908f1148e094852288b304a422c4009825200221a7c129069d0d36094834c864704a419140d182520342048c12901210c3e094830e85c704a417142d982520b62111c1290445078e09481e2828b04a40a240158252005231acec90b0901361458544803f013400f463380b61a4a30dc3fb0fd61eea1dac35d07720ed2114c2ab025504f609e8674844f08a4113826a8c2f3aec0b9460783ba3d822fbc45d09e10596552818b02c9177e2728a208b6714cc45a831e8b5f0a4459644658212041c1ec84648b5b001c00180de897b03bc1118cb288a311443db811b1051114608781150f99077e153817b0376056c2b5828f03be088c0778a5083bf0a3c2b582a702f632cc0ef8450801f003c5b74463880a118a21dc409087506961dc81a4888f12f42234509881218ca0d6c25d035906461398190898f27f43ef4215854e085222dc285098d114e38789f4869b0a241a6431f84e62a620fac04b03e906b6134831e831f06b45d981a9197104ae2b58a9280bf0a340c7401f803e017c3f9412988b6114c09581290a121b622d4c1fd047915ee3ac84b51b8d0c860bc84fb0bbe194a01bc321006d1536212810a8a97074c2fb45118a9e158a21dc423077210ea284c4b902e1140e2708df4835b13e415981ad03562e5a27ac4f517a60bfc5e744f585ea0be45e844db81d210841838650897b03ac2b582911c0d12de19d893e895b12842d844a58f3e1dcc3bc84df0ef50bde0e082f7037501be005800300dd127e1528cf4892b15a41ff85fe89230aac6f4448f85560234083448d855611c2245c1c50d0d11e6141840d17be11e407e44899bc627f418744878a6a0dba23ccdd308de172a228c17b1c6e06ec7028451033911ce212849488e3) (q (ReplayFast.packedGroup 6 0x51e0bd81468c370a0c6af8ea708b1168603581f486d72e043f74331916a193a190c29b06410b06675842a80b30b0402c811d022e203443887a306620b1c21380d51376252c1b589610a9626ba160c0590582047408b87e5108a1e1c19882c7084e035449c891906d6246c2a5892c8363071c0bc829f060e13ec0d842c180b21c7c16083310b42025438e45a195d601e4213836b01aa0cc41fc82c70d56106419c861b09f612dc2d0865d0855186e4f189d50c362562160c11716021c7c16088830e3e25bc41d84e31c3e016c1a3863f0cfe1574439463f87f218fc3008f568583045c4418347110a194c41d82c109f621ca329c88511062bd4329887886e73d9c2b5828301d60a841b986e303c91c7e02c811d022e1f1c57580791022208420c84fb096e168432e8811067210641fc842a8e3b1ed43be82c50f4d1c6e4118811058a1f7238cc117023a1f1a38bc4e3103d1c5627289e28e270cc44414147850601ac02f81471bdd1c4644285d910751c3649c85d911ad1c2e63c809a8dd7137c27188388dcb137c27188e28daf045c422455d86761572363c35d0dad099607782648d83146437246bd84ea37da0e1c02703850dce15083728ccf0aa4333459b82f6166a0face0902f60a8c659828103e90c860e383208ce32d84375433d80d20282089c29512d5016608989ad0226016419e899a8227044c02c417d82fa05fc184455d89f6147e271851e89170b8c085446584de122a02cc12100b11046213835d082219c4044809906d90b0613d81c7058110462088427062a019c23642c7884e0b1c232806700c20f94171810888cb109c163870d08ca0b8c1f286bc87bb088c0d1405980b203541b8c11710cd016602c8117023a1e6443384290aba1ffa02cc7990e1625ec4bc8117023a0164586886510b61064215831d0cb220cc31c8ddf00d62bd4363885d0a620dc4738831109ae27a41208b7480b325e44c087ff132a1064215831d0cb223b46ef85e300d61b041ee82c713f611941f280588e1b0a2405b80f88e171e6408b811d0e16219a28fc1c70a3d1c2e3ff8305884e15ac7a884131c3e3e0c1e386550609157621380eb0b22157420982911c3e3d9c7c1830501663a9c32a86bb0e130f1c3674707922a137c48b467d937219f44dd46bd9bc6097435e846c8b5700642d58cb28e0b12841d847038b8a36b2380c28114e90ace0c782b28aff15fc2748da08dff00ec71f45ab89ae16aa37ec53510ed07d60fa819c8df711ec52646f5854a0354379c23f056d181e75d86f2819f033c30346f39d1605cc747816e8ddf05cc694816e807b00f40b946ed88963bba373ccdb0dca365c2898d9e8dcb143c28b8d988dc703bc72846e1975e0682322c35d0c891b7e1ae83b100863ae236cc20b076d1b5e14783db06c616143378586845305ec11446d581de2842369c28d01f91b4624281708d9f3be42d744d389a61b3602b83088d97279c18446c7908e193c43246c381ae033c00a4495907a0672123c24709290dbe298836e80db350418082fb1a61016606982e304420162032c06500d91b0649e8f6313291aae355894c8d7f04dc1f9406d80da0b8a35ec3dd00b11ae60bd86b88d7700441b28da08d730a344f6466f89d615121fbc3f70cdd1ade0ee812a8c8b0a341ed83650c8a03f403680c48d5b0c2422e84550aad1aae4b189bf0a962722354c25d13fa0882352c4270556378c08580cd012119be1fc89ae812b02545804653868e0fe429884df1ce21a5c34d863b0c7e10ac1e5866e8c7b045c3af461b88320ce430d4095884e117c1468095055605ec6f1810b011e0b8c0368ab901f10f7e0ce81a108f62e0a04ac45f0d4a109c152810b019a2bac04a83df0c79025615289fd051a025447d80050ca637ba1efc427054a042c06689fd01da27ec11088fb1c5237bc1ef81ee8d4b04843cc44898912184a2cec59d0585117e08e8754840f117c77982068d4704e46ff81a10afa20f22fbc3c707e507ce0f9876b0b5e113c2fb46a1801a000c062469f8022029c79141c3838611a42d745678a6a159a349c2ab088d1a3e2718f2e8d1b0774118468b8a6a19ba0a2c4eb09d20512136c53504d9191e27d84b689fb0a8c2c68e30890705ec1408e25033a120c27e83868c7b0a94790448d89be138447b4449881a1232161c2c30891166616185988c5f0a3430f462785460a040bd8ecd1c11188e144861e8323377c2b48ab31ce60f240c846218a6222d478e461f881a2f7c07e80250c2b0aa433380511bd117fe7b3846f1c3d0c4e15082371e410aee2c582ba85870b0c08e83128bbf0f946f1449788fa11ec2d7431780aa0b8a18ac42706ba104407581091bc611b417182610c290c1621383e502120c5423642c986ba104429e80bb07110b0e182873705860fe439242c385921b0c16183168663109c57582a51c3e3d9c237810a8587045c16186d6862f0484384431580c20b8a164c3150e690b1620c878485871c94182873705860b242138aeb06d61cb403c873306720b1418b862e858f0d9406680b31db90b1616282c708320cc2244c6250d6d119623283e58112021400a439186360aa420881071bc6032c1f28459092e0db218dc0891ee90c5618a83130d86045c16282c9082e0e44715865b0c86377c312812109121c9470f805b1ece0a4420982c50592) (ReplayFast.packedGroup 6 0x91e0ae8285012b29d44644053922605741a3809500a605741a382a5050a1bca04ac095126620744db82791385014e489815d050a29d41a0850500a624cc0e3817914162b144aa8969103a26dc4e1827303a6101402e84e306760f52029c15d050a0d1c1528a750a0a03b42b58f671c3e07cc030826b032a014c2d782471df20b640448edf00822c14499434790fe244c49989c3036226da13cc4e304f2101402e85dd0c022bf213cc2791e850c160e38f5c853b0a74074841f04e6074c182434193ee24ca182c54f041e17d42fc85fd0c920f441c9415d931e26dc0ae824b823620720aec2af0b2a057408a85b5055e21fc1828f671cc216a4691415d9226277c27182af0b2a045408d881d039615ac07582911ea216d470f852f0902016c27881cd049611742688341107e057442543418552064c5df41cd84de073219cc5e50461032650480c915e10cbe210807f0c8d09360e584e304990cae260866c864736dc279431d86b60dba18dc66d0eb10c3e11180a085bf37a40868ed704ba034c06683dc859710747b542c196e615ca102c235040907360e68f5484c70b446658439198907360e68464848f15ac0758f6706fe079477c869e848b109c24541b1867610840d8422d833205c2109c25503021e0208bc11705cd03fe14486950166116407f41e78b1616fa0e1c28f0b12289c51d4133851e13ac23e85888243082c04f411d84860574120411787e200e202cc17b054e1ada01cc4a71d7606fa009c013007204844bd4039802601644d88417137226b41a0811d101a084c4b080390bb60fdc4d7854f085619047a64039802601643d1811d101a045c438821305be23f44a589611362105c4dc89ad068208b470f81c31f060a0c2a780390bd610ac4d783c51d4e186c1c983e50c623b7c34180410aca12cc0b888b88073153c13981d3082e195c32c865b0be618c42f6859f041e08441cb81e70aca0a6c01c832b05ba04cc7c8422d937619f41fd87ea84270c4c45c40958826387c4b78193063602540308373032a014c1a686ce83270c6c1c88085061e0db416c825300ce11640688f32830b08d411640d788aa1e0a009c12100261e64009805908be1eb420b83f9085227fc215865701ae1e342ed87ab07760d6c3d38355060e2c8458f864a81af1eb420b83f913fe10ac32d859f0cb2377c31287b30852193c3da8e1f00b61db418987a706aa1e3c2ac86130a9e035c671407d8a9e229a009c05900fa004c7bd8989132626041fc8347085619643128307030a23b4271831d0c262b0c4ca41859bbe25bc57a8995130a1acc1ad8246802701640c9818505be084c20b83f904c60d1c215865b0b3e196431286570c62004c70f805b0582138c3098319048a258a162c54f07250b06480851111c9004e214801284c7105c1fc896b138e245419c82c50856278c32c865b1c3e18942cf863c84270b7c214808104250616214815b06260c6c04a861b0426105c131818507f20d1c215865d0cf619646ef870d112a157418e89c884c7105c30d842902b60fe44e3891513aa0ce4162835b0856278c32c8e1f1ece18e403083230d162562109c3f913b22704109890d125e0d1c20c82c10a3d064e1fc80590852106c1f382cb068e0cbc21586570cb218c43128ddf0326098c08b885510761c442718e1f00b60c64122c54f1419064e20d83f907ce0b2c1a3832f085619646ef85d70cae17cc36b811710aa0a6c24483d91076387c2718179038e016c1228192891325bc32943e78626045c41843d9822e1c42197c11710f50b7e152806b0bc637bc1ec89fd1cba042a0c2ce1f1ece0dcc0308185032a0c8c3674095811a02520adc2a102b50b2e08b888280fb1c6424485d1082e04041fc80590852047441083470856195c32e862d0be619ec1f3807d01030234165407d90220c1c41087e50a0a13ec25b832f00fa0b7c3f885590a9e33ec040821087cf204415280ed0c4e0f9c3f246278aba1f74140863e87cf28a424783e70c4e1c6c142863f856e08dc3eb448980b2122231ec05b0a23184c26b85af0a5e144204ac2a9012a041a2e8c11d0ffd154e4a689ab137d122608e8818812b0c6c0658459013501ee7c18eab1ecd016602c8095091201ec3d14489812a045c43840a789c6264204ac0a700b21a94244809508be3e0c38e44ff84e6074c53440b989a602e41844489814e109c514805886e31b540f242e1906e139444040a7814e18f408b80950eae138c1a382e118da0fe418e842b0ec2196470f862500b6184c3ad415d854e3a320abc15d02ae08fa053c121014e0dc205cc183037902d605c80b5082b021c045801481af135c28b86870b5d029e02c82a30e323c8408b85531c3e016c053874309ae0fe4389834710e6106424440a7822e016438c842904c6035c2a982c91c3e016c7b38f8305460a0c07580c5014e1314209856b01d60fe435d84150e260d1c21586590c4a21cc30984e310750b2670f82a31e420b2411f81c309fd035e214805904c60a8c71883131702174470f805b01ae0dcc0f28183082615ac07583f90d761054417834708561964312882b0c26138c41240d781ae016227fc2a31e42186c7ad808b037e06ec254818309fd154e214805909fa1c62131c2a302b738c44b7858c81af0a8c30d815b01ae022c0dd81bf04c6060c118855309fd))))) (q (q (q (ReplayFast.packedGroup 6 0x24e43f2840b1e3e387c07f88d700b6093448c467f871e249a33ec11b0fc918061c789208bfb17f402986008cf712d42d943d987b22354272892487b3138426f88d0874b0e9433d84e307b119ee38a89b88cf31f64270880a85e31bac41a84e110dd0b86170886c85171f6c38b8808802f03bc17884150116005c0108025013200645158a33145a146414542f18b56006426b82f10b86129400c42f181d603b4178453783a614dc5574573916a15ca23cc47908b22a7423c866380a61632297c6c10dce145428d8dc285af088c015801484e3004c1388dec85770b9c62a8e8a85170bfc16b40c98516264c4ea89c7093e198c24f88831042276415d82a3054224dc064896a85170a2c2c2852f0b0e135c21184410ce70cd41a9829312fe260c4bb8ebd12e1004e00988f08cbf004c531434180260d02029c01300a500de009803685af004c16b465d8026253a32dc0130f911966009883e8caf004c498465380262772325c01313511926009895e8c8f004c4b3464580262742320c01310d518fe00988508c7b004c425463580262182315c0131319189e00989748c27004c4c5460f8026236a304c0131289180e00989528c03004c3bb45fd802624422fcc01311f117d6009889e8be3004c44c45ed8026223a2f5c013118d179600987e88b9f004c45e45c5802622ca254c013118911ae009891c876f004c40d42d580262732098c01310f9034600989de8123004c4db403d807a2a14048849d0df612e2048c03d150a1774146828104b232cc0bd8dff0b3603440488759011a04c2048c59b150a134c0a98e3306a20d4c0b8813b082a2c54048842d08660d841bd8c5d0711034601e8a850bba0a34140859b076e04ec16a80d11c6601b216ac2d508d60614047866681a300f454285dd051a0a042cd80d1011a08621dbc03d150a243c0d0421983ba08643a88337101d08661a2833f1009077608d810f07d2216419d8862832f1ff408a87c281a3034408d8797068a1e4a068c7490bca1d2a067c7ff022a1ef2048c0c3019e0ef201ec1970d7201ac2cd8051007a03442e7403d832e0c4c035803d0d72166c5428153054e06140488c810d1906163cc8093822a1d8a025c58f1bb6163201ec2a702a6065c35c859b00a21b0c0c2828d150a191453680d50b1e077401e890f0ce900f60cb86b90b360144361828d02f603ac035804b012600fc01e8219076e108c22c41dd832e0a3435c859b00a21b0c0bd8a850b8a067c0b68c0e832f2a140ee819702a605c42548d188bcb0cdc3a64523932a045408d87c483bb2a142cd815302f60a9c291808b097a088c0ee826b1c22394c5b0452380de29f475085230276394c23d81708bbb05ec5478e048ba700140018373012d174616e833f1ad5171623d8e528b7f103434a45b195f21d62281c533080e140a2d7c013103916b60e487e48b43168442485311099168629986fc8aff1c0c297865f0b8a36ba2b6c56d1b1a0bfc6a6456d86062c922aec0131345151e58a875885631824158452d8026278228fc01311911446009887e89ff004c48944b780262552247ced7021609443b8448d802625a2245c4e30399122627084df11cd121e009893288bf004c4c7445980261eba215c01312f910a601f80431dbd0dc62b58370883713ec45d43c5847e0afa0a0c3c5103103ee2a3814101f5041e7278b85007e041a20cce4f082f00fc04d41eb81ce07aa207c40f0701104e2878ce484eb09c479b419184ea064213ccbad04f10c761ff831c82b73c7c0ad4155811605520a3c5a1028d0dce034837280b303bc02c43fb815e07821fcc56b0afd0fde07786ba87cf15b431a400f801e00021b7c36f10890f761ee8767031a1ec21eecc8514ca33a2053c4e5014d0f6627089ba87ab26fc29b894c87a72c4433c43d19e72180a1e2c54f0fe10eee484848d12150e9638388fc8737137c57e415582aa011a1c9ce4b0b6106b662a81ad037d0e464f783910a1e144c6d443919b66145c6d541ad8376384c70884a703590dce0bd82870ce5032603f80c886df21cc27d888286db16343ca435588ae29120f0c52d03c10b0e2e982c2869b153c3c7434b8a9e258a1a3c4fb13010b36486854f11c90a764d8854f12c108a64e484fb13c5081e012809a83d7074c14d8aa11de906463dd853703d505de0c8860481c7001c00180e2825300ec72f80e4812b00141a5405380a605dc14e809514e204a446441db80d21be2094c96f051e04e411c86a3040e01a40ed81d90251076e11c8c9504ba3772094c0c1144e14f4351860f0446076c0a281591e7502560298095053a05ec07682cd011a08a42478e130252290204ac09500a605dc4b7828f0ad6277c57380ed054a29c4213850506822bac37a810b13fa021406682e3044604ec0d0857f06ba0e6c0618bd6812b0254029896f0a0a15644ef8969068228e45f18c4d059316b42a1409582ee014c1478094853b014c4b78ae6849705f41f94177931e05dc125424786b60e9450441f3889638443c141c3881e070a0bbc96f00a5057601c8e4c80a7277c0ae817700a60a946ee88c882ef05741a3805313e22322029c91300a6020457389550ad605741428053054603ac7b3824703e609ac0bb89b704e621fc4b48aab03a60a744eb82c913a20ff427f85350be20f4c31583d1090d09e6416810f0fa5) (q (ReplayFast.packedGroup 6 0x45408789b90226198c4c981511042176c4ea41518b16278c4108f1f063a18ec34b85d91229044e3d98115021e064c4ea8113132605440c985b70faa103406489e28327176c41041139372100c2b4841f022a03a4089897f060e14c41eb4113937208cc4b584030ad2107c0748247060e271a05ec35d1c7a0e0a01bc037022a220a01bc7b3017a064c01b82a9088e208201bc7b3017a064c089896b104227542a782910f663e0c1c68559055e176c7538959047a0f946f38d21181a2e842f986b1087217543418d171a2600dc2b24193855e163c05e838d055e06940c9896b0a9e3704697823d1042176c1de4193871a20840c98ace834b0e342ac82a90a9a0bbc1128d151a4606940c9c1930779069640782dd100102f6089838d055e0edc16a80530b2e176c0c9865312b225ac11e85330179044e068811305522084311844712b226ac4f14113871e0d6c4b58113104224dc78f891504de07144e3841d05620b120a8c0530ca502f62a78d2f139e34b2046c35d06ca0312040c08100a616342828341011a014c09f8a71057e33f40a88d8b05f6372405e8dd1034a05b4647818b09fd06960f585f0817b02f426541518852393472a80bd1b92145c6e8408d80a604fc2c9808d06820932048c62b0392195a046c053027e0aac046824f1c22384c0d2817b05ee164c296835102a2368c26f8090834b014c2c981a5027d093e0298593027e0b3c0d2424d8a0a093210bc21709fd09361a881511b4d085e0e381cb08d507ae0e385ec834b196c27983511b46054619f83450c9504fe09f855d034a23cc09f855d019a07947a381eb100605442c78e1f00b607320a8c55d03ca04fc0e4838f0a0a054467e41eb933604fc2ae81e500ba07320d2cf1f0236200a09fc55d019a25ca083c51719f903361c78107096a0934152813f1bba127c23c8dd3019a0b240d284f70a0a05443538be0834b374c2e58089049a033406f80ab020e12d4152808500f2127c23c81e5084a03b42048023034a131c14086ca834b200c4cf89a711e60c844ae40cd871e141408384b5054a04fc6ee849f08f2079406681a50d4e13dc06183ab17c1041e12682a5027e37742e58079093e11e40f2810703d624ec4a6895b06421fba0f5c107049a127c0f585b312d907ae083827303ca05e40e3838f0a0a07ac2e58079093e11e414d81d3042e208c11480e7158a093a10bc27303ca05e40e382a5027e377424f85690a660c7c0d2869109ee2b24544410783d6041c24f84790fba245c0d28621120d07ae083824d054a04fc6ee849f08f207ac3ee88e1122e0b3429988ad1c0107ae0f28479093e0a9409f8ddd049a041c0f585cb00f2085c4ed88190642259210bc13f071e093428281e508f2127c1528ddd020e07ac27d81c70b9633c42568cd50ab233ec16e854f12b907ae4e08963139220444a689010a9e15a40f54107849a0a9409f85cb0112374c21280ed05020adc0668217020e1024011826b02fa131a083c49f054a04fc6ee8a71019a0f1407682811ba6172c04482b7042e279c0428309049a15641c7850503ca10940838023077a09ac26384370142065416b829d069e0cec6c843c59382154c4e4434f89ee08a427d84ab07aa293a16bc02f04c608a427d84df1359098e67d85191b4903361528ddd0b96021404484791ba603341a781a50276030c16b41a580460692126c13f046e0afc2e580850cce09342598175004e00a413180a0849b04fc53a8281054a377424f824d134e23cc2d98942849b079424f82a5027e377453a8281046e0afc1d580d5020e0e3c2828479078a0cfc1268951121a276c40c81c70a050f164e4894d0b6624021d5c22909f612ac4a6867b120104fe0f2837108360e3c09f82a5020e14142608d811ab60bd44584371896a22c209fc2a501aa04fc165c795078904fe011813f071e141426085cb010a127c6e981e501da0b2c21a83a3073e0c24267852f16f622c2165c0cd0a0a02240508223059504fe1c782a501aa172c042834f0982127c6e9842501da02641b884370872008c0d283ab027e0adc2bf827f09ed04fe01184c1056a08fc09f830907e60ea458a88b0827f141422683d1027e1b821e8c4f307210eae1d586ad07e50dc606a8eed1cfa0afa165c4f3117613ec1d28db282870264015814302da0afc131c4391795093616e85d1087235da0f2c1e5049a008c13181a58812172c0428089084a03b406a835d07e60c2409b845d08aa155c0d2426383ca127c2e5807908f20e3c49c892b125e248c20e833f05ba1f9449386af060e390a126c24d0ad2079423c82a5071e098c1e8837107fe249c3f2891b060e1abc07380d50d220b2c49743d1925a152c48c8ddd11390dc61c7892c849b079424f838f127107961c781e5049a24b2163ce1f0b1d09361c78601049a2e6c0c9867c849b1804126838f125e19f41c78f1f0326176c46b891b12320f44332424d8c0207941c7824d125a104433e424d9d2a24b20f2c1e50c020e3c33e41e5849a100406a8369071e0b1c0f2891b1272152c48c41e5858e1034212856b03ca0dc470f870907ed10061c7892e849b0934131c38f12550936300867f049a0e3c491811b0fca3c7c46b81cb04c5093633f830706760ff41c7841d06b6180408d87e5049a3c7c2b884df0c9a13cc594424d8c0219fc08d8401071e) (ReplayFast.packedGroup 6 0x8be15182bd04aa00cc1658e1903a20e3c18d41d19c9639320a1c03305460b2c0ab82bd04aa1e5415f8db702d6050c0dd402785460af401982cb1c32055c6db8e31071e009c72a84f50eb1009e050809f010e01d4013838f02e23aec0e0c06d0eb1055e0ab803305460b2c15e8e19071e38c43ca80c3190633d41aa8e3509860c6a0abc03305460b2c71887950186320c15e825904ae095415f838f03a2055c08b81c1010e02e40b5831a83830704761809a83a30a8c7188795018610241f181d1013e10b41c041d187c60a8c7188795018610240e88380843f00bc08782f0842b15640a087dd005e07a638b867883a30a8c71880871b6e10b423080a0838b21540dbc1d3147a22120d4c7c3102e16f44b541918b42043c29985351029055e0618c5d1a35054e2278e268067054c019414781862f2a019c03311990116299853513a500ce0a980450352051c022838f006608dc3eb810f106100ce0ab8533008a0a8c67a80331702382415b84f3074a09540c885fb1c22087c6934191808a38241518cf5028e071444a41538546054c11b8a7504aa1bbc2fd414782ae0a8c0228cf5006615241898147032206dc29983a51cd21a5c2cf83710ac106de189804503530a8c67a88ce83230114151815719ea00cc2a489b913c609dc29984030aee1a5c2cf856282af2e040ab83131149055e1b58b81008a0e3c087884e81e7144405ac10f0b5d012e30785d90c11011628f866314a900ce019805301e614b2019c2a319ea00cc4f1822f046e00cc1518cf51702012c0228823045e08dc26082a30c3638c46ed80b505621864021843908622c542954045854633d426084f711460e3c3ac82a319ea011445f85670a6a1a146d68dcb0c7210e437882ff1b35012e0878033071e0a8c67a8884808b12d445740338066043c02580450526027a022c04b013e012c5c0822f046e00cc1518cf5071e0cd43ac86690322055c0228ea909e607a2022c33509f239140d4804505e1064656a81bf05e213e40d4404b970208bc11b803300960a8c67a838f0116085427c81b704f206447098e110a82074419a80450eb20bc433481a883a33a544278533147a07441188eaf17aa2f1428c8bdc84f30e3c4414215845e08dc0c881e9071e13043ac8669105e14bc3738cef0a1a33c20f4c22f046e0a8c67a838f0526011426082f1072210e42bd419180960a8c67a822f046e2e0410a8099032207a210ac03304fa101c26b85790d36168c2d241e989e62d942414191854633d421c8322808b2d84712828102f6067c04c82c9008a0852081c40b00a503ce1178033046e03cc13c404b806603cc2b88b81018613dc02581030cba2f92081c04b170200cc07980c3020615c427b8be482070e3c0198b810ae2043c2d0404b8066012c5c085710cba13dc079810282d3005c04f410381860f045ec404b845e2e042b884f700660e3c02584390526312c08787590b4212d46d6404b871e2e042b884f701e6030c20381a700962564299864f0d36168c77d819115962f140b4862080970e3c5c0857109ee03cc061804b011b043c43c404b8a6218845ea851b178900ce11782370fae023416a82d7045e15c411b8b81028e2fc402584f300ce00cc4ac853303d20e9408141e9816a027a081c4f71d563122019c0330a6609dc16a8571045e08dc0a3808d071e20c41d285750d221a5c2dd85ef03d2092445d8421013e01e4081403385aa2fc402d8571045e08dc0a38b8100660bdc34c86291296100c57e894c85ef08bc11b81471702252c2ec88e0811b08bc16a82d70046312c2188437052610e415a838f0ae208dc5c082f701d62fc4025806100ce026410a818306120fcc04681170a8d0bde3e587cf0fa214cc25a84df080615ca16bc22f046e1bdc3eb42d585aa1bdc2d742d58ae21632158c22f17023d6c04582b0859f18f408785e484f312a40408278845f3a641298281050a08ba153c2a7059e224c45b42cf89c2137c44642a79372224427288ca845f0a9c1178153119a0a9c1178153112a0a9c11781531e4207163eb88b9119e071445d42c9854e3cc2158c2a70671080e11c8202853b10cc1cf42979a0a0bd468642298b0a161c1f3866e83ff074c1824177852e05e40bb846483d708d450241c5880e01740e241a9835207fa03fc36f117601fc44e41dd845224e20cbc1eb0f7a046c42c40cf83ba065c14d833b019d0a6e3df81150fed093678f824c8327064c4c9422786de04540c98226849f0f6c77f424d849a093a0d2c40b026501b60d2830300d909be2f38a22849f1ffc0878866849b045408d87c680fb01f44614227844e1ff2125c197044f046c087886283d704540f542258482080a0f5c10f0fe9071626f8b230d5d069603682ff05f234d20c9c3471241057e1f28ed682a3099c1254113844e057a080c7fd006e205a064c0d1022604043d98115021e26e414987fd0bb6103478f898311d6032405389950a6219ca089c10f1042043c0808115022605442db88c1021e040408a811302a216dc0c9840d01a1064e7a484a882a31ff43098987081a3d22080c11513261ecc08786630526064c0a8810f02021ecc331858b104208e41498f1f09e61d6426083a5185e306417e8c4082a3043c3d986630b16054414981939042376c5f8846f013d05464108f1f09e60e9460441138f66))) (q (ReplayFast.packedGroup 6 0x35c0298f1f00b2030c27a4059820601dc00480530c3a07cc09984b900b207847518f1f1e7608d421e842301ba033c6154077801207cc081813300a612e402c80d703c23a8c7bc81391e7607f411a8077011615f46ca408b8206014c147856b033e0544211808781ba2ee203bc009049e014a004c009013d016625784a300d9002619e8009012e022c0438053002e05a400a805900ee08f45da80dd074605dc06b4077812e022c0438015015601dc25e828f02f6040c2b58327025e06e407283f70779039604b805900ee021c0bd816900a60a3c226845509d219ac0cf84d5040204e406e84bb037500260558077012e022c25e808702f605a40298f1f02060a3c2b580c30ba604bc00a8009166e0fcc18484cf0cd608040cf40ab80ee025c04584bd00a60a3c00b817b02d23c7c08183e3084610bc2c385850142088c0cc8059015604ac0da80dd016216a40b7845081570a3c12d81d9045101de04b808b010e014c00b816902060a3c1dc811700da04cc25c84c108aa12741848a8501ba02ac217858500ee0dfc11840ab897a040c2b5837b18ba06dc187409780a6040c2b5809707720fc4036813309721154055803b02521094042810501420c246fd82228157014c04b80d7015618741bf84f48157040c036813300a6025c25c84551e3e15ac05584bd047e1094042810b01420c2412d822318ba3cca055c0531e3e022411f40978156025c12680e500a633d478f823e812f025c126c0630141025e055821f012a014c0818097007e09342c58f4a849b0ab4126806d04a6014c78f80c103d61302129c10300da04cc7bc84b8847f141411f424d8206097c0298f1f051e16242c2842f07f22cdc117423f819e089c618422f89ea035a10fc011001a025a055c05302060a3c2b580ed093e109404280890142110411180690cce087c055825b020a08bc2c4819907f202a41048231847a2ed2117c103051e15ac2be819f090a08041f98539015215140fd8bb484030fac18480b104023be2055c0ed00a604ac055854c843f09740be8dfa842b014c2c582be83eb01a472d809483e715b406b41e181ae13042b641c5868a035a0e0c24d00a506ee1d1806c82ab166c06e8154836f0d841c441b3827206b6260806c8353040c2058458831b0b7406b4183869a1eb20c0cadd03022da40c58b78830306240c68c7082ef0a5c17f82f91a0505a61c7816381020342036c06d01ad055e58a80d682830b4406b413f872e0f2c1ca412d89c205da06cc35d1a21035e3ac879d027e269205ec85f021e1fea022c04512b102e6201839b16e62d6a057cf83084e0c5403d81088107109c04489ea8043014c22c4017854633d4140817b1c12008400b819d02ce17740de401780460a8c0198cf5004e0a0401089f11c123c7c00380c3002e02e422784d7003205ec13583fb15ae02ac26b8019004e2ee421784350bed005e704802100d23c7c00389f1018605ec1408027071e00cc151819f16c2059c0de81bb09a6005c045841504d638fc057808281730e3c26b84ed003215bc26684cf098a1bfc1fd808394322ee2010c0230041013e06b830880430a8c019817b03e6382478f800719ea08fc413837303ea030420a812d142a394c5118670800f009c01982a3000e382401180210872013c11f882706e60712027c0210772009c21784390106008c0038e0902f60a042048033054627c430c809f097a021c1c9826b14b60fcc036816b017100860038e0908120a8c67a838f00660084211835d07060e040fe835507160ed436f8e3c804310240418023000e05ec14082a319ea0e3c019802101ba013c4f88155097a09ac52d8b1509860e02027c08309822c52010c3930359001e1c78021000e1d62010c0210c32186a003c0211d2a00cc1c780070306027c03c81b3022e01b41518cf50982013c4f88e950ab205040ba895902ae06a2010c409000e099c013843104d2060c0c0830907e60d7408b8439071e08bc204800704ce009c21882690306060418483f306ba00cc1c780dd022e15641b082a319ea13cc21c829313e2055430d8015042a087c5dc85e1004a06da003c409004e0a8c67a838f006600840038439086203644f88bb9081203741c280bd06aa0e2c36f40d99772037450a808b0179001e0108ddb01b2004400380750141036674a8033071e00840b482a319ea009c20480d913e2058c15a809f0726008c0e084c304d607841c44163871e03745da40d981423a54019838f054603640b18393098207020e2c415013d050674a8141021e07144274157821e055a0bac02f04c6143c2868ce2828705d42a8816e8043050c010808b013500860a182a3004e0084050838f08720744117c4c10a8d00860a182a300660e3c71e8bf119ea009c2798021005202841498439086207446da8559042a087c0dbc3dd059900864f8840902860a8c04d80870042009c67a84150152028421c843100460fcc184845d089a15041c04157836e214a0a1c2a30066009406c861b00ea0044043816313e202fa06cc2a3011631e40dd85db1eb63c82013c2a3057a095401982cb1c32009c0e88db704b2095c15f8e31071e050c06e8eb701b2004403a809b063605ac05c829d1b9e1d620a1c2a3004e00cc1658157057a095412982bf177210cc216822f02d6050c0de81bb082a134c79982650779) (q (ReplayFast.packedGroup 6 0x37246ec81531c2907f65d2811d174d07960f28d6d023a351a0fdc4e3077507d66c4811d1ac107c627983a503d107be6a780d71b5107ae4dc89c509ca23fa0f4cd4f03cf04746ba41e5828604bc69d41e3805604440f141b3836627620f1c28b03d21f72053c995091223ac27080a71371078643c810f022a1fe20edc3e905350766068865b09e6085c67c41d780a618ac35786910c5a0cbc21541c580d60f7a0e1cccb023a335a0e0c0770ae504a6094809e8377037438782a5019a10943ae41b9998a041466741b79bde357c06241b59a9204746b741b38a9e25aa0d4c8a9111206340c0419d98be067463080d718b1068e11b8594833b067462d811d18b106766338be6832b0fc404f417d8b1616da0bbc1c500ee14820b3c0090b1d056603b87b282ab100c13a415180ee20ba06bc30101ad051e19f80d6828b0cdc06b414385fe035a09dc2fd01ad04d616980d68093012406b413385f6035a097c2f901ad047617a80d6820b0bcc06b41038606035a043c41f010d04060bd821281cb100c1cd40cd819a020204bc1e5010102560f38052811706a45ac408781d2091a026ca3f01ad011e0e581c9110d00ee2c3804d0b0500e63aa81110f31004600887b280570bc4170402981ae090c0bb40118f4e13ec3c3400980a6004401580951e3e002415d83f1170a3b5c22840098206014c01580091796035c78f8b150266130404581430276150c6b98c228013004401580530012040c147856b087210b42c3858509ae13a400c805707e60dec29c8e8706ce02a45da40118056014c0048f1f02060a3c2b58423002210e41dc85870b0a135c274801907ee015c14e8bb50b9203040348159033a09742a6401180a6108c0158103051e15ac008835d081e0544082853d0052181c04b8a3a8053035c1d88e151629004608180530846035c2b58029002200341fb86d5089a115409b84b9162900a60298423020610fc01580531e3e0a3c0a38bcb018201a401481db0afa1252015c09500a60024081828f0ad6011c2c4858509ae13a427584310872006402b83f3007202ac0728363028a10e405580e50862035c78f802b01860304080806906e605640ce850504ba042c1d48a3f010e064c08d85ad104100ae06b8bb907522c542608de10946021c0b6811d01360674015803b04410476031806901320b8c0df822681cb1da409540ab815202b45dc403980a600241478103008e1614218858909ae00642b584e900ae0fcc21c80951e3e14241b0835f028a02ac1c38101033a026411180e502d2047401c8154820307e42f040e58a0a035c78f80690132088c05f81ef01ca08745c2804101ba021c0c9811b160a079408040e582be0ab411a84508157040c14780470b12014c00485850a1202540bd8195083205ec284843901ae28fc2828f1f010e064c08d85ad0201021e6bb82f51aa1011e029800902060a3c02380e5020a021c29e812f0862109421180d707060564055813482b300a40fa8206826b3c7c05f412f81ca0414043853d008e014c78f81030ad60e0c09784d709d200641f98309000a004405f412f81ca040c0238105010e014c147856b02a20e0c29e80d71e3e070c0d1819f02da018c0348b15026a04bc7274135826a115417283f7002904d6726812f801a02fa082c0530012040c147856b09d612142c3819f08620542043c053008e0414211842502563de40fe812f01ae2c5426081eb010d04ae06b84b905ce2c52082c10300a60394023856b02a204141f9843f051e15f40d1819f00c607ec77c8308820b040c2b58151051e035c12f84bd1966006426b819f07c2281c0b68f790a8a04d417385271d950396095810502060a3c072852907c6011c06b8b15098204cc0b68545033e06841b080690d5202540e0412b820a14a402380951d7605642a2812b048505661ae8379025f2e145dc412b820604cc36841058012014c14780e5008e025478f81fd03f6067c0d0825d02f602646f48505044e2f5a072c3e3008e014c08180978afa10fa02bc3c70612015c04d404782060a3c00480530872161c26b801909d610b42b5804702fa05441bd85391d0e139c5de404782060a3c00480530872161c26b801909d210b404a856b012e0fdc072806901320f1c0cc82231d8a0fcc29c829d0f42011c3638145043605640f8822481cb040c147800900a610e42c384d7003213a4216856b033a026c0fd86c70d9a0fca04bc0d7012e067420c877f0cd9033e1bd85391d0d025e26b8019078e0dec1de409580a6002478f8103051e170c10a84eb012a01a41e3819919ea0a8412f825b0c3a162c24f80d7012e10fc21180dd177207f405f80ab801a393c6e740978c3a162c06b856b085a0fcc1bd8539166e0ef42a287a104060caa04ac28f0012014c30e821519ea097415085c309d2005c282858b093e3c7c0ce809b03f6087c04a8f0502da059c05f8a0f177210b404b83b90d8e3de452f86d8812f156420c83bd0962078a03bc4b501ad0166080811b132500260048053049e040c00480590702014c06b80771d463c7c04b85c30431025e00480530afa110a045c139028501de03b808b001230aa045c08b00b23a54029408b80b2014c08180091d463c7c1478eaf0686037402185430a7a075c0d9820503c101de02c810300123c0402940598012040c0f981331d8e) (ReplayFast.packedGroup 6 0x83424c8e0d1b25014e69f811d1ac90126029847f012a00040228ca708f6024455285c10a0e0122048c0cd1a85012604a804502d6012405a86c9011a3ab40d3814f024a12641068091036902d664c811d1945024622786c91c1a02361018d44810317a4031c1a71d59014e04a8c6700a6319c011808100c5022e1ce82e6810302545234063889a112c031405386fa0f0421a8c36808b02540228cc319b200dc6338bfa808b01140268f1517f901165aa805300e63ab4022865f19f901ce788816b1be206fa029c05300df10e40e1405386ae198c0e14045808a10e4011844d0896331c726800b061206c2022cc67012a2fea016ce91037d003e003816b012a11fc23d83530002003c0c38b610b5600b42e0850700a601bc0398df1008901ce226844b198e3934211800b06123c9c21e406f889a112c66c811d199a018e6638e4d16d63c9a029c09502d6001c00781a50df60d4c225840d081201bc7268037000e0d4c23e844b0df601bc72681e508fe02540008187005a1704283816b08f60114756813d050e1e22022c11d04061b24651400f88fe0d4c0a0847b08fa112c0078311094a170c24b866b00e6094412a8e1116de06f43b74037823a3332007c0cd198e39342848a31001e1dd2003c141012a11ec23e844b006e001c0458235008a014c040808d00c6048a046c47b012a112c143813d1d5a369c20981228103001c11c847d08f6022c2c7406389c6137c225844f120a1b9428481fb0ab60b9c2a781b480a70114003823908fa11ec045803700a6163c23d847f08fa022c11c84df02d638441d285a70df60a1c035813d01320acc6f4884302ea1f8a029c045000e08e4011847d08f6022c2c7847b097e113422581f5198e39340058db906121e82022c0070472008c23e847b011600dc04a847f0b2e0d446d18b3519ca137c32d80910b4e1322003c47b012a00dc0318007011a020402980cd0622137c32d8045026201ac05a4007812a018c0038037028211ec23e8509018e033418884df09c601140ce81dd120a01ac06141dd801208ac335419d823a2f4a063c063011b112c0904063800e11ec226844b00c63c4404684bf018e0d447268f1500160c240ce81dd087230ea0eec023084612fc3d08f58833b108c07083a702a62a9c3854153886e1ba2063c6fb00d60d4423d847d089614247268f15018e2eea046c06302a63c440038037028211ec23e84df09c60d4428489051e3e0b7c046881482a73c442258009092e1c2c7264063800e00dc0a0816b08f611f40a984e300c6014c00485c30cd6047c28488e904a20954708804d039206f44694063806e001c0a984e309be050423f847b08fa0d4428489050b4e3c7c37d806900c62054122808c82eb04444ca415388f605d41a8411f80a610e47734007806e05ac04a847b08fa112c00380531dce047c091843905ce079a091c1210199047e225844f0aaa125c004831109c6136408f8123036a2df463c82ec824711f423d80531dce10e47088dbd0a1e33b208fc47d08f6014c773847f02a6143c08f8123000210e47088c8682471264029844b08ce048c01685c10b3214940ce84391c2236ea0cecc3317d6079208fc44b05ce384408f415380a6112c0ce8123005a17040a98c93087204741738ca482a7112c23384990b3214946708c0308722fac08e8d78800f00dc0b5847f08f611f4225844f08ce001c2c7855503ba138c26c8153033a33fc6808c97024600b429284990b39054e26f89950b1e143c0e4893902a6276c27184df0a9e245c01e896c82a712cc6f8815283bb331c0fa417583ce051e21c81f4819b04746b44045823a2dda003c037012a033411b80dd000e0efc1a88c2a800f00dc066823701ba05ac04a847f08f611f46638045002e001c1de81f0808b113c225855b089a119c2808147008a07920a3c147023a30920a3c4df03ba30f421c8c4e823f04746554045800205d40918525185e138c26c802d0b82166424c8493196100de04a847d01a2047c01b82930c3a08e40f280450a12051a01bc141006d06ce2998330806f06cc4c9811b006e27620d9c0d108fa14244ea414781a20a4c11b8559036606d208fc0d1028211fc23e844d0896008c08f81211caa0b9c78a800b0a120c240ef814717da10e454087a083bf2ff421c81b195a21e820a3c00301a200340af887501a2062c4818f1f021e204a08fc47b097e008c068844d0896048472a82e71e2a002c18487a11875025623d844b066a047c4dc87b3028e0c2c04a4147823e1ecc0a38335013e02840978bcf08de30420b7c47f02dd051e225811f0f660cd4090411f823e04aa04ac121012904ae0a387a6823f0cd423d844b1c22048404a85190a1a050c6644095825e050c69b4033881a178c4ec812d1c52016c04a890d0066176c4d889c113b6272c19d8307023d02562068ee10bc6162c2e1861d042a077c24084f108ba139c0954033825a276406689b11382254443d84e3036209cc4978007012a00cc4e589db042e2592096c989022a04b210bc3fd0a6d04b620685e313b2243443d809702d204b44a88c631362016c245412d93b210342f1890d03961194096860513b6175c70f805b125e1a3c4d840bd817a045408d87c0842704746c14207822a21c2102cc2d0286305a101c11d028635aa07fc40d01fd080608e8c2082a7)))) (q (q (ReplayFast.packedGroup 6 0x12408782cf19ee18fa043c10f010d022e0248021022a04c2044c4a10241021e0248510810b012422f81150a210206201827501a101f66d1812f1b1101e6010859080bb13040038e14805301743c787ab0a961db4014878c80bb1ecc3d186af0d36168c13e84050efa017407a4073821e1d8a038c12b0f6501be6928d0b020a3452031c46b02221962030ccd7020a332a027cd15023a342a00dc01b1aad011629885ce806f084c6ae402984fe08e46ee8139169a0bac222401d88b22fc402d8ddb01761e8c3d587a707fa00742c587b30f6a039426f85310581007622c87a30f4e376c05d87ab07fa0c1c23c8763081a08cc3c7801d06a63d2200ec7ad01ba15640c18a57010d003e024800f0b7e02cc05b801d01fe0f940af809f02d21414020806f160a10e4159401d8052003c2df80b70c460a245ef840d08f203ac022801d01021dc40388453197637a402a8261073d00a60078623006d00763b28cdf0921003e23c80450092109420680fb001e018c0148e1f0d3a11b403c8089010a0b64050833509e6007406a80330832013c4ac89b900c20c1c0c684750302240a030c1eb137a18dc4e2404f82d2011c0d4401d84760072014c049001e019c030804f08f2185411d806302d2103421280730a0a01f42ff80291816143c466407d88f201247b3823b1dae02bc05285590baa130403e808b023a344a014c06700520f92039c049001e019c23c86150476011400e40298caa0f1c014404f881a098412c847101f900a65e6846f18110076279858f054e34aa007c0450092103423c80730eca11cc155810103a2003c121802908720072007c04908f20114039876508e6103408082ab084a020424881d10ee2096404780eb087e003c3d680d5073e0ebc027400f81220b64121800e81230e341de4073808a0124040809100e610343b880f708f2090c5e04091808a0124040840d084a11e4086846d0c3e03f43c08a31168208ec06f89b5077232ea040c40d084a123a039c0730101022e68181331a110206024840d084a10fc17481c280e7387c23c858e80c711e402480630c3e08ec20680fd17be01cc04f846f17f101ce024840d00c603f45ef806100ce11c4130825d08f2187c11d816901da026476b811302d214146488b99197e06bc037c0971199018e024804508f2018c086808501aa199c03380a107e201bc0264063852208ec27982a719790116022804982c61162022cf1f0ed900de23c8240806b130400384b8803f358c08e8d8a801f2f2408e8bc6800f001c04a801f001e3aec0164031806e330a016cd05023a343200fc351005a10e400780071d76007c21c8d0a805b003c75d80070039007e08e8d14803b341c08e8d0e803704746be400f82de001e00780491e2a11ec003816b17e9003e00d846708f601240038f15001e0114031801d003e053430585070cc2126401780e11875007e23d80350092001c6638f150896393425f844d06d2294c61d8bbb0d4228dc1e081f70f420ecc5ef4007803601140168a9b0b82141c0c58035000e01cc040843700c6008c024816b089a119c6638f15001e007c5f98a4b16ce19841d98499075a30fa016c007009211fc78a8bec800f011400d803500923c440b58c67003a024454d85c70c22001c225808b0212113421c802d17ee00c47568c4e812301246338045006a3c440b5847f089a020421c802d1dae315c0188ead191d02061a8803480e711fc644804502d632d4024844d031605847488dbe80c70124788847b00c62eac6338b8e80c70124788816b00c62e546338b88806300c40404063806201247888045198e3c545c6839d00e6018c08480818356143c0e781151081018e0248f151e2201cc7568b9080370124788801b1e2a2e2a00dc04908f6006c6a78c671831006e0318049006a01140b5847f0896020400d8aa50b82141c04882ef17d60e8c6aa8c9b09321982048cbef182a1984051849907423072040cc6918ce2fa2031c063009201140b5847f194231ac0c581611ac601cc756406388f63582024c081009211ec23f8045006a018c69b8c6500362a942e085070d9237c469c40818122012401a847b0102353c21c8357012200d421c86628103024423d847f008a00d40248063018e10e4634801b0316058455280811aa1031e010858d0123012469e847b009202446b040818b82141c0404091809211fc635847b008a00d4024806300362a942e085070bd21b240d38ead1ac5018e0b58c9d194205ac64d843901a2143c6f88c9e809300d4022816b08f604740248063195202446f88caa8123143c06884391959018e024811d006a011423f80631be2024421c8c750296362a031c0310092007408e847b089e031c0488d891d5a018c0d3802f0932053c7018006818f11ec024814700690246024801d023a011423f847b01a2031c2e686c91b0a02442e38611000d031e024801d0c1a001a048ca9b0a1e31ca031c1a31c19012608e804502d611fc23d81e7194a31bc54d85c10a0e1b246f88d76800f00d423383c106d20d5c003814c806b02540b5804508fe000401a8049018e329c23d8091154a1704283819d193234c436485e900c63512063c095006a319c0248bb6801f001c0078458806b11fc04a8ca7000201140b5847b089e014c6578d8f154a170428386c91b2238cc5d480350cc2) (q (ReplayFast.packedGroup 6 0xce00b84d706b2016c0ed81e1032e092c1fe8141061a2bf200bc6e90032135c3748033011e095c075825f01e203b404c8017001203fc0958c7900ea00945dc83831796011c01a84c100ba3de411a80e2808f0d2403581571d7639d40ae81711f36011c44d401781d603c402780750b1e095c133819f002e1ad4072850500be1dfc00c806b0a1e2d12027c01900d20e92019c6e90032095c075825f01da2d5415e8587006601a40b540338dd2095c5aa825f057a099c07580f101da01d40cf803302721142019cb55009e1ba407782570b0e03ac58d80bf098600ca027c6e904ae099c07880eb00ea067c0778b55018209bc019877f009d00ce374825704be2d5415e80eb01da09bc51a824b00c2145c00c86e8806304746ae402d832604541b74021826203340108099018d002e091800b005a21ec019810f103100b6018808d057e00b411b88ba805b048c0058031005a06542ac834b184e048c0058031005a04bc61a408d831a048c0058031005a06546144031824602440058195011a00c40a2897a81230454005820710e60abc0058195028a00c2046c981022a21ca018cd71031a04b405e402d804e04a2005c0a3012a024405283bc800f0d841de4001800e2d5400580cb0016001c174800700e22d540368df10a7600d426084a3030e1bb42be81e5006202342e68e59000205b4016408d816a1b2404640cb80c6029c731806c810f3d9c36984f280730aa406585de8017002c0038b55007201c40368df10a7600d426084a3030e1bb4192857d011a02d40f2802d02da00c44f98001994e11dc00040398016001c5aa80a700d9002e0038b5502a6001c05b80870046042c0a882e71c9e1154376800b061202742c080d3007203ac62e80fc82a3008c0038087016e042c057815100163dc479380eb146e288a0a8ce4d0dda02740c2410b81da0344085803f07e20aac63b8f2681a70ef4003c151013a1bb401a81f306a605fc0a8809d0dda00d4279812101a6001a0bfc151013a1bb40acc03502ad05460ac803502a21284029415983e605641a941678282326c0d58d5082b3029c031815703e6082c00381670136185c7268ebb09e631e40b88f6703f211a20a8c0a706a5034e1058ebb045a026a035c06b19cd001e5aa80070982055c1a980c980c6082c1738e4d01a60342003c4c116aa020426b817f02a20564031805702ae006400382e71c9a02ac1d4835d00062ee40628077019105fe1a984c116aa020426b806300ae055c00c800705ce0ea461c417d88a201dc07241798f3205d608d8754814f018c01a402b80560454053411982260aa408c858e80a7014c09781431a65036605d80d880bb02ec01a805d0e09036605280d8807300e43b1416f87b224d20b5c1e3014d058e7b48b74808f011c44481c7112d054e0318120800f054c003412d825a001a019c033000d05860dd800682bf05f4003415b8c5e001a00bc017000d009e0138006829f127c003414d8c46001a0a5c15f000d051e2248006827b1a4c00341318d8a001a095c66b000d04961da8006824710ec0034119888e001a089cacf000d04462848006821b187400341018f42001a07fccf5000d03ee2e5800681f32f7c00340f797e2001a07acde9000d03ce641800681d3116c00340e58526001a06acf1f000d034676b8006819b1a7400340c7821a001a05dc423000d02de2178006816710b400340af8772001a052c409000d028e2128006813b162c00340958886001a048c441000d023e21f8006811710dc0034087886a001a042c433000d0206218800680fb103400340798266035c660406b81ae3312031c6db00121bb202bc4cf00ad017e25983908097005412282e30231008679a8006802716e4003c0210a5a02140038459010e16bc0ad8af5002612342a586448027004c25b4049894e011620b8e4c8027021402480f301221164010836d04ba001c143806b01f207e402f4007800e021c2d740078042021427e848701a213fc0e380d1000e008403b858d19e5001e00384a30069001e25980d1009211640108095000e004c2438079050601140b682370472071432d84f3009604c42fe80630c8e180c074829f17862afc0e98273180202941828eb700b606da025c0210cb608e411b80d1009215a402583f50792100c71485f90c821824324805b04f60a7c0ff404b8472008432d80d10ae606cc32e860f0096357c0e3817904f618ca022c4b301a200842f585c509be100c03e85db008a15ca03ec0210bd612cc0d985f480f313040098095046e08e42d7808f00920084087813080c7034401085fd038e195a009c007004201e40ec80210026022c4ca4013812a001c00984d700fa16bc22f840701a2012413881c900c501f623d8459051a01ac03e80a280271164009828d00d6068403ecdd701f1004e2d780d1009201f4009809d00c60724040407d8b5e0344024845908d618d40eb8626800f025405784c102da001c33a82810109001e05780d10042001c2fe807d132a072c03c865b19f101f60248021000e04c408785af01661bda003c4ff012a13040b68007015e034427080b319f232340c48b8708b212e424e84a1037e026403e40b380421632057c47b004202bc57084ef09a23d9404240af804229e404240a380421164276817f00bd0256042809180420cca047c5af080e) (ReplayFast.packedGroup 6 0x1e62002c0010146003c000876d000200141418017002a006411b8a6d0572004405b8d1c80330004051800f000a0a0c2828017002a29b4000876c802f000405d87ac802b000405d80a3069a002a002c0050146000a005c55901ba002c61a8c0500021ecc28d85150a3231146268c7f005d002e06e8559187e2d540054009800205d2003c2330f19001600081150f31000e3b18001803200140018001001203ac03e80230142027c0288067007e005400386be8013006400b80030002028404f8051007e007c0ca82e902423aec057839908ae112c0b881731762005401280c3029215140258009003500960f681f90161007e00c80010111006600080a1000208bc000809f08de007a00bc4c10006000400c8016800b000c05d80050049006e00d8c43183604ec619400b8062002c61b40318286307a016c02d08f2008c05d807d00622d542c7801f1c3e3e0c03e80eb062e0e7a018c3a3021500b61a98130805736945aa8dd8804f1174545400786ca001a012c3bd0005008620183fd0f51007e00f82011825007e09781431821006e2d08191021e1f9c29887ec80330ba40364017840a035c0818c12801f01cc3aa400d8eda00040578195000206b2002c0010009002e0008352800b02dc00540038002000c0138052800707cc000c0011be2000c03180350001000e0008005001a2d54001801703d2143c007401796aa0132006c017001a070a00bc003001a005c287801e802f07d4006c001000b0034788809a8003000c00b8001003200845aa80050035008600c8001000600141c8401982ae000400b800316aa006401b8d59023a35fa00ccb55002e33ca000c063003200040104017802e000c012800100c600b400c80610a2600aa016ce53001231f2012c025005a07bc5aa8005004100b60018517005a0014030402d96aa00140dc4025800600b40128b55072100b6001802d16aa07ba016cdd10a2633e200dc0251b8d005e00b801b08960064010402b9ac604146c54025804a142c08340259b92143c679401b889600d200bce110896000c5aa8001006a0e42001c003002e2d540028df10041005e00180171be2055a00bc003000b003402440038006001400c801b002d00660068044800703940068455003202140598025004600ac174841907320fdc00186810296092a015c01916aa001401040258032001400680af0832006e5aa80208033006475d801680330014031801901da006a00cc00502ae1154006809b0d9a001400c89b908320094035816713a9009605d80a506ba1ba200cc063000a00640b4801b81ca00340f7824b1c3e00aa00cc06301ca003448f81ef02361f8406a8e1f02dd001601a8455001a026c36680e5003602140598b5500c612844dc80050dd200640fa81630efe06841d2401996aa0214031844b08ae00ec1ba811e800b003407680eb04ae0064659858702d5000e0598085000a000c01183090db9006e01a84a1002f006c072800d058e03944c9811b1041003600680b30176005c66380810035005e00680810166005a006c00d010a022c012801b004f128401a4025810a022c00bcdb101ae355a006c00d0766015c22e844d08aa005c5aa802505d203841738125007614fc01a8c5318a2157c6234025801a005c5aa83b308aa00d4010c0311b06035c69e4017876611540ac83b308aa1134761805700aa026409b8ebb05ce010c0df8f73010638540f7802d00d500360068033013200d4250849d094606fc00b8b5503ea070c0c7801f0a1e24da00bc099006a128c24e84c1094201340f4800f0a1e005c4dc8135023a2c14687816502da31ba00bc00f1a6606fc5d18b05065a24a2007cd77023a3542006c02516aa00cc00b83ef07da0034080839f007207d2006c02516aa00cc00b8099009e02b40238583004e0034015816901ea141415480df0082017402c800f004205cc0b88377065101761598096805700ac06a81970496137c291402781320afc01380e501f6058410e80db1c620af41408c78808f0fbc1f68046801b00945aa8033001a07d2027c00d004a2d54019801700722eec1bb83bc807300e404c80d1006e039412580d51ea200aa01bc517006d00e603c8bfe801b00945aa801707de0fb417482e71c9e115c006836718ba2ef2012c033002e02640f7806b02ae00945c28eb3022e0344016cc3d0a1e0394016402582ae3aec05581ef06ba0ea45dc80250182031406a8c0717721d0c0fc8171054d00c609980308067005c000808f014e00cc01c800109e601a406a802701ca00042798281057a0a841f783ed009e03cc62e81611779013e45080011d0e013a01cc0170002023c053803300c6009c758809901f60afc1f78009021a0dd429c848109ce03a4043815f18f239340be81fd00fe2f6a019c001011e005c1f783ed013200cc004819b033201a4450805d021203d406480391d0e096c1bd8c5d041208f4037405d8066035400484d7002e0d6402d833500ba076c2918197049602f405c83070ad2100c20e84db0ca2039c3dc405d806601a406a8001011e005c1f783ed01e60e7c027cb37177900ce000808f002e0fbc1f6809909e6013c0198f670d6216d405485390902139c1b381010b61013e04783ef07da031c08480cf0b09011e1ba8688806731e4000808f002e0fbc1f6803301e631741b080db1779))) (q (q (ReplayFast.packedGroup 4 0x140e581c90efa1e3c01e8786802f00043b1878f02b61d5200ac001002a0abc08d87550232061200ac0010f1e001600280118ae20022002c001055e00443d687b3003600143d180210012046c08a80150a62070200ac0010e9e21e400c8022800b000414a87b3000a1df40e58013002d00160028001055e00443d6802501da00541ae80af014a0a543d98023003e004c0e48b6102360fcc3a2817b0556378c36689e5004e044200fc001003d009600080928047163c089401f82361d4a00dc0010f461ecc26f80088023000414a87b300220724004801380021ecc0aa87a28023000414a87b30f4600440aa8008802300043d987a300220f341e782c50c86377c5ad8008802300043d9801b03961df42a782af0f46004428985150aca1a0c34286310c4a004a00dc0010f66153c14a87a309ba136428b85650d0617cc318820f042204fc09381d509360b0c2f4401380260c641e18a1e8027000402d801302f10046000854f0f66004403b83d30a39004600080708013000404980090002006c3be814702b6007c0c18559000201c40088505005636f200fc001051a03e40a3801900ca00442828c3c8037002400b80010f461ecc2718e1f027a016c0e6878680330004016401780021ed2005c0010306002a00ac0af01b1000e00080030532) (ReplayFast.packedGroup 3 0x1e000876d0002000c00e8ddd054a003a002c001000600143da828515da000400180050f6a053c3b1800b0f6604343d180f30f5601dc0a080071ef2043c01a875500f6305a003c00100060074007400580021ecc3d180050f1e001c3aa86af0d2e167c2b88003005203cc03b81830ac9001e00087a30806000c00e8cf70f19001600087b30f46100c00180770366001a001c0010f32000415787a30f660014006801100122d6c00986970492000c2f787ab0f1e046c1368755029a1e32008c0010f66072c3be811b000a045400b400d800200443da8001001a1ecc3d184df16b619dc0bb400d800200443d98015001a)) (q (ReplayFast.packedGroup 1 0x14cc16d86990c5200243aa80f700b62bf43d340098002000c002809d0f6a001c3c685330f46100c3d984df05b61a5c2f786bd08c61e3c3be87010ed9) (ReplayFast.packedGroup 0 0x87a30006001404e87b508061ecc26f80070f1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22893 : (runProg 6 (evenMask 217) (s22893,get4 s22893 0) p22893).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h4 h8 h12 h16 h20 h60 h63 h64 h68 h80 h88 h98 h100 h102 h103 h120 h124 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u11 := (R u16 (R u12 (R u4 Z570 4) 12) 16)
  have u10 := (R u16 (R u12 (R u4 Z576 4) 12) 16)
  have u28 := (R u16 (R u12 (R u4 Z582 4) 12) 16)
  have u44 := (R u16 (R u12 (R u4 Z583 4) 12) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22893 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5153 u100 100) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1353,Z6088,Z1353,Z1353⟩,⟨(R u45 Z2336 45),(R (R Z7338 u11 11) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3613⟩,⟨⟨(R Z321 u8 8),(R Z5308 u120 120),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1528 93),(R Z6398 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),Z7544,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3854⟩,⟨⟨Z724,(R (R (R Z5487 u63 63) u103 103) u127 127),Z724,Z724⟩,⟨(R u4 Z1834 4),Z6570,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7687 u64 64) u88 88),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R Z4519 u102 102)⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5731 u63 63) u103 103) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2183 u98 98),(R Z7019 u44 44),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3199,Z7783,Z3199,Z3199⟩,(R (R Z4816 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5189 u63 63) u120 120) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1394,Z6156,Z1394,Z1394⟩,⟨(R u45 Z2397 45),(R Z7362 u11 11),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3654⟩,⟨⟨(R (R (R Z405 u68 68) u80 80) u88 88),(R (R Z5348 u20 20) u120 120),(R (R (R Z405 u68 68) u80 80) u88 88),(R (R (R Z405 u68 68) u80 80) u88 88)⟩,⟨(R u93 Z1580 93),Z6434,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2604 113),(R (R Z7596 u64 64) u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z3983 u8 8)⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R (R Z5541 u63 63) u127 127),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1984,(R Z6603 u44 44),Z1984,Z1984⟩,⟨(R Z2866 u64 64),(R (R Z7716 u28 28) u44 44),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R (R Z4608 u102 102) u120 120)⟩,⟨⟨(R Z1144 u88 88),(R Z5772 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2223,(R Z7126 u28 28),Z2223,Z2223⟩,⟨Z3335,Z7810,Z3335,Z3335⟩,(R (R Z4874 u8 8) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5231 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z6254 u11 11) u98 98),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R Z2485 u80 80),(R Z7383 u11 11),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3716⟩,⟨⟨(R Z507 u76 76),(R (R Z5404 u20 20) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6476 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z7643 u88 88) u98 98),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,Z4183⟩,⟨⟨Z930,(R Z5615 u100 100),Z930,Z930⟩,⟨Z2038,Z6654,Z2038,Z2038⟩,⟨(R Z2994 u124 124),(R Z7742 u98 98),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R Z1198 u88 88),(R (R (R Z5827 u63 63) u103 103) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z7227 u10 10) u28 28) u88 88),(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3488,(R (R Z7832 u44 44) u64 64),Z3488,Z3488⟩,Z5067⟩⟩,⟨⟨⟨Z275,Z5263,Z275,Z275⟩,⟨(R u93 Z1492 93),(R Z6356 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2517 113),(R Z7506 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3763⟩,⟨⟨(R Z563 u76 76),(R (R Z5442 u63 63) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1788,(R Z6538 u98 98),Z1788,Z1788⟩,⟨Z2749,(R Z7664 u88 88),Z2749,Z2749⟩,Z4327⟩,⟨⟨Z985,(R (R (R Z5679 u63 63) u102 102) u127 127),Z985,Z985⟩,⟨(R u109 Z2116 109),(R Z6708 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R Z7762 u64 64) u98 98),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩,(R Z4782 u8 8)⟩,⟨⟨Z1304,(R (R Z5868 u63 63) u127 127),Z1304,Z1304⟩,⟨(R u109 Z2317 109),(R Z7287 u10 10),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3540,(R Z5111 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5161 u102 102) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1358,Z6114,Z1358,Z1358⟩,⟨(R u109 Z2356 109),(R (R Z7348 u11 11) u28 28),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3618⟩,⟨⟨Z331,(R Z5316 u20 20),Z331,Z331⟩,⟨(R u93 Z1532 93),(R Z6406 u28 28),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2575,(R (R Z7551 u44 44) u64 64),Z2575,Z2575⟩,Z3861⟩,⟨⟨(R Z772 u80 80),(R Z5495 u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6578,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7691 u28 28) u98 98),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z1107,(R (R Z5742 u63 63) u127 127),Z1107,Z1107⟩,⟨(R Z2187 u98 98),(R Z7055 u11 11),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3209,(R Z7790 u64 64),Z3209,Z3209⟩,(R Z4831 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5197 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1403,(R Z6184 u10 10),Z1403,Z1403⟩,⟨Z2435,(R (R Z7369 u11 11) u64 64),Z2435,Z2435⟩,Z3675⟩,⟨⟨(R u65 Z441 65),(R (R Z5365 u20 20) u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1591 93),(R Z6448 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2614 113),Z7600,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4023 u8 8)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5562 u103 103) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1994,Z6609,Z1994,Z1994⟩,⟨(R u113 Z2927 113),(R Z7725 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4636 u103 103) u120 120)⟩,⟨⟨Z1154,(R (R Z5791 u102 102) u103 103),Z1154,Z1154⟩,⟨Z2230,(R Z7145 u44 44),Z2230,Z2230⟩,⟨Z3352,(R Z7818 u44 44),Z3352,Z3352⟩,(R Z4887 u8 8)⟩⟩,⟨⟨⟨(R u12 (R u4 Z150 4) 12),Z5240,(R u12 (R u4 Z150 4) 12),(R u12 (R u4 Z150 4) 12)⟩,⟨(R u29 Z1473 29),(R Z6264 u11 11),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),(R Z7389 u11 11),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3722⟩,⟨⟨(R Z511 u76 76),(R (R (R Z5411 u20 20) u63 63) u127 127),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6481 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2687 49),(R (R Z7648 u88 88) u98 98),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z4196⟩,⟨⟨Z934,(R Z5623 u102 102),Z934,Z934⟩,⟨Z2047,Z6668,Z2047,Z2047⟩,⟨Z2999,(R Z7746 u98 98),Z2999,Z2999⟩,(R (R Z4758 u8 8) u100 100)⟩,⟨⟨Z1210,(R (R (R Z5837 u63 63) u103 103) u127 127),Z1210,Z1210⟩,⟨(R u45 Z2301 45),(R (R Z7239 u10 10) u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3496,(R Z7839 u64 64),Z3496,Z3496⟩,(R Z5074 u20 20)⟩⟩,⟨⟨⟨Z285,(R (R (R Z5276 u63 63) u100 100) u127 127),Z285,Z285⟩,⟨(R u93 Z1497 93),Z6366,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),(R (R Z7524 u44 44) u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3793⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5457,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z6543 u44 44) u98 98),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2769,(R (R Z7668 u44 44) u88 88),Z2769,Z2769⟩,(R Z4336 u102 102)⟩,⟨⟨Z1019,(R (R Z5701 u63 63) u127 127),Z1019,Z1019⟩,⟨Z2136,Z6950,Z2136,Z2136⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7771,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R (R Z4788 u8 8) u20 20)⟩,⟨⟨(R (R Z1330 u10 10) u28 28),(R Z6034 u10 10),(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,⟨(R u109 Z2321 109),(R (R Z7310 u11 11) u98 98),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3547,Z5122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5171 u63 63) u103 103) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1384 u11 11) u28 28),(R Z6130 u98 98),(R (R Z1384 u11 11) u28 28),(R (R Z1384 u11 11) u28 28)⟩,⟨(R u109 Z2362 109),(R (R Z7353 u11 11) u98 98),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3639⟩,⟨⟨Z343,(R (R Z5323 u20 20) u120 120),Z343,Z343⟩,⟨(R u93 Z1536 93),Z6416,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2579 49),(R (R Z7567 u28 28) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3873⟩,⟨⟨(R u16 Z780 16),Z5501,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1943,Z6586,Z1943,Z1943⟩,⟨Z2846,(R Z7699 u28 28),Z2846,Z2846⟩,(R Z4563 u100 100)⟩,⟨⟨Z1117,(R Z5748 u120 120),Z1117,Z1117⟩,⟨(R (R Z2211 u11 11) u44 44),(R Z7064 u11 11),(R (R Z2211 u11 11) u44 44),(R (R Z2211 u11 11) u44 44)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7799 u44 44),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩,(R (R Z4849 u8 8) u100 100)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5207 u20 20) u63 63) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1412,(R Z6198 u10 10),Z1412,Z1412⟩,⟨Z2469,(R Z7373 u11 11),Z2469,Z2469⟩,Z3684⟩,⟨⟨Z455,(R (R (R (R Z5381 u20 20) u63 63) u100 100) u127 127),Z455,Z455⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6460 u88 88),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2626,Z7608,Z2626,Z2626⟩,Z4124⟩,⟨⟨Z883,Z5579,Z883,Z883⟩,⟨Z1999,Z6620,Z1999,Z1999⟩,⟨(R u60 Z2958 60),(R Z7733 u98 98),(R u60 Z2958 60),(R u60 Z2958 60)⟩,(R Z4659 u120 120)⟩,⟨⟨Z1172,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1172,Z1172⟩,⟨Z2236,Z7165,Z2236,Z2236⟩,⟨Z3363,(R (R Z7822 u44 44) u64 64),Z3363,Z3363⟩,(R (R Z4899 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5253,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1484 93),(R Z6274 u11 11),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),(R (R Z7396 u11 11) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3738⟩,⟨⟨Z555,(R Z5422 u102 102),Z555,Z555⟩,⟨Z1723,(R (R Z6490 u64 64) u88 88),Z1723,Z1723⟩,⟨(R u113 Z2714 113),(R Z7654 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4224 u103 103)⟩,⟨⟨(R Z960 u20 20),(R (R Z5642 u63 63) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),Z6680,(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,⟨Z3015,(R (R Z7750 u44 44) u98 98),Z3015,Z3015⟩,(R Z4763 u8 8)⟩,⟨⟨Z1254,(R (R Z5846 u63 63) u127 127),Z1254,Z1254⟩,⟨(R u45 Z2307 45),(R (R Z7249 u10 10) u98 98),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3505,(R Z7845 u64 64),Z3505,Z3505⟩,(R (R Z5079 u20 20) u102 102)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R (R Z5284 u63 63) u102 102) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u29 Z1504 29),Z6378,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2528 49),Z7534,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3811⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5469 u100 100) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1819,(R Z6550 u98 98),Z1819,Z1819⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7674 u88 88),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,(R Z4356 u120 120)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z5713 u100 100) u120 120),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R (R Z2160 u10 10) u44 44),(R (R Z6975 u44 44) u88 88),(R (R Z2160 u10 10) u44 44),(R (R Z2160 u10 10) u44 44)⟩,⟨Z3158,(R Z7775 u64 64),Z3158,Z3158⟩,(R Z4802 u8 8)⟩,⟨⟨Z1337,(R Z6054 u88 88),Z1337,Z1337⟩,⟨(R u109 Z2326 109),(R Z7323 u11 11),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3569,(R (R Z5137 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5182 u63 63) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1390,Z6138,Z1390,Z1390⟩,⟨(R u45 Z2384 45),(R (R Z7357 u11 11) u98 98),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3645⟩,⟨⟨Z383,(R Z5335 u20 20),Z383,Z383⟩,⟨(R u29 Z1556 29),Z6426,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2590 49),(R Z7589 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3877⟩,⟨⟨(R u16 Z787 16),(R (R Z5520 u63 63) u127 127),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1948,Z6596,Z1948,Z1948⟩,⟨Z2856,(R (R Z7712 u28 28) u44 44),Z2856,Z2856⟩,(R (R (R Z4588 u63 63) u100 100) u127 127)⟩,⟨⟨Z1140,(R (R (R Z5757 u100 100) u102 102) u120 120),Z1140,Z1140⟩,⟨Z2217,(R (R Z7107 u28 28) u88 88),Z2217,Z2217⟩,⟨Z3318,Z7804,Z3318,Z3318⟩,(R (R (R Z4858 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5220,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1450,(R Z6218 u10 10),Z1450,Z1450⟩,⟨Z2478,(R (R Z7377 u11 11) u44 44),Z2478,Z2478⟩,Z3708⟩,⟨⟨Z503,(R (R (R (R Z5389 u20 20) u63 63) u102 102) u127 127),Z503,Z503⟩,⟨(R Z1654 u88 88),(R Z6470 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z7629 u64 64),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,(R Z4151 u100 100)⟩,⟨⟨Z920,(R (R Z5586 u63 63) u127 127),Z920,Z920⟩,⟨Z2032,(R Z6632 u44 44),Z2032,Z2032⟩,⟨Z2978,(R Z7737 u98 98),Z2978,Z2978⟩,(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z1194,(R (R (R (R Z5813 u63 63) u102 102) u120 120) u127 127),Z1194,Z1194⟩,⟨Z2269,(R (R (R Z7181 u10 10) u11 11) u44 44),Z2269,Z2269⟩,⟨Z3456,(R (R Z7826 u44 44) u64 64),Z3456,Z3456⟩,Z5062⟩⟩,⟨⟨⟨Z244,(R Z5259 u102 102),Z244,Z244⟩,⟨(R u93 Z1488 93),(R (R Z6292 u11 11) u64 64),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2513 113),(R (R Z7502 u88 88) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3759⟩,⟨⟨(R Z559 u76 76),(R Z5434 u102 102),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1736,(R Z6518 u28 28),Z1736,Z1736⟩,⟨Z2737,(R (R Z7660 u44 44) u88 88),Z2737,Z2737⟩,(R (R (R Z4310 u20 20) u63 63) u127 127)⟩,⟨⟨Z972,(R (R (R Z5649 u63 63) u120 120) u127 127),Z972,Z972⟩,⟨Z2083,Z6690,Z2083,Z2083⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7754 u98 98),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩,(R (R Z4774 u8 8) u100 100)⟩,⟨⟨(R u93 Z1286 93),(R (R (R Z5859 u63 63) u120 120) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2313 109),(R (R Z7275 u10 10) u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3530,(R Z7851 u64 64),Z3530,Z3530⟩,(R Z5093 u102 102)⟩⟩,⟨⟨⟨Z300,(R (R Z5297 u63 63) u127 127),Z300,Z300⟩,⟨(R u29 Z1508 29),Z6386,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2532 49),Z7540,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3828⟩,⟨⟨(R Z718 u80 80),(R Z5476 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u4 Z1825 4),(R Z6560 u98 98),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2787,(R (R Z7681 u64 64) u88 88),Z2787,Z2787⟩,(R Z4388 u102 102)⟩,⟨⟨(R u29 Z1044 29),(R Z5723 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2172,Z7004,Z2172,Z2172⟩,⟨(R Z3182 u64 64),(R Z7779 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩,(R (R Z4809 u8 8) u120 120)⟩,⟨⟨Z1347,Z6070,Z1347,Z1347⟩,⟨(R u45 Z2331 45),(R (R (R Z7332 u11 11) u28 28) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3578,Z5141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1354,Z6092,Z1354,Z1354⟩,⟨(R u45 Z2337 45),(R (R Z7340 u11 11) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3614⟩,⟨⟨(R Z323 u8 8),(R (R (R Z5309 u63 63) u120 120) u127 127),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1529 93),(R Z6400 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2555 113),(R Z7546 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3858⟩,⟨⟨(R Z750 u11 11),(R Z5490 u120 120),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R u4 Z1837 4),Z6572,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7688 u28 28) u98 98),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4524 u103 103)⟩,⟨⟨(R u93 Z1083 93),(R Z5734 u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2184 u98 98),Z7028,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3205,(R Z7786 u64 64),Z3205,Z3205⟩,(R (R Z4818 u8 8) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5192 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1395,(R (R Z6170 u10 10) u11 11),Z1395,Z1395⟩,⟨(R u109 Z2409 109),(R (R Z7363 u11 11) u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3656⟩,⟨⟨Z406,(R Z5350 u20 20),Z406,Z406⟩,⟨(R u93 Z1581 93),Z6436,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2605 113),Z7597,(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4007 u8 8)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5550 u63 63) u100 100) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1987,(R Z6604 u44 44),Z1987,Z1987⟩,⟨Z2893,(R (R (R Z7717 u28 28) u44 44) u64 64),Z2893,Z2893⟩,(R Z4615 u102 102)⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z5782 u63 63) u100 100) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2224,(R (R Z7130 u44 44) u98 98),Z2224,Z2224⟩,⟨Z3337,(R Z7811 u64 64),Z3337,Z3337⟩,(R (R (R (R Z4875 u8 8) u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5233,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z6256 u11 11) u98 98),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R Z2486 u80 80),(R Z7385 u11 11),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3718⟩,⟨⟨(R Z508 u76 76),(R (R (R Z5407 u20 20) u63 63) u127 127),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6478 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R Z7644 u88 88) u98 98),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z931,(R (R (R Z5616 u63 63) u100 100) u127 127),Z931,Z931⟩,⟨Z2041,Z6656,Z2041,Z2041⟩,⟨(R Z2995 u124 124),(R Z7743 u98 98),(R Z2995 u124 124),(R Z2995 u124 124)⟩,(R Z4751 u8 8)⟩,⟨⟨(R Z1199 u88 88),(R (R (R Z5831 u63 63) u103 103) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2297 45),(R (R Z7233 u10 10) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3489,Z7833,Z3489,Z3489⟩,(R Z5069 u120 120)⟩⟩,⟨⟨⟨Z276,(R Z5264 u120 120),Z276,Z276⟩,⟨(R u93 Z1493 93),(R Z6358 u28 28),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2518 113),(R Z7514 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3765⟩,⟨⟨Z564,Z5452,Z564,Z564⟩,⟨Z1789,(R Z6540 u98 98),Z1789,Z1789⟩,⟨Z2750,(R Z7665 u88 88),Z2750,Z2750⟩,Z4328⟩,⟨⟨Z986,(R (R (R Z5686 u63 63) u103 103) u127 127),Z986,Z986⟩,⟨(R u109 Z2121 109),(R Z6712 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R Z7765 u64 64) u98 98),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩,(R (R (R Z4783 u8 8) u63 63) u127 127)⟩,⟨⟨Z1307,(R (R (R Z5871 u63 63) u120 120) u127 127),Z1307,Z1307⟩,⟨(R u109 Z2318 109),(R Z7288 u10 10),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3543,Z5113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5163 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1359,Z6118,Z1359,Z1359⟩,⟨(R u109 Z2358 109),(R (R Z7349 u11 11) u28 28),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3632⟩,⟨⟨Z332,(R (R Z5317 u20 20) u100 100),Z332,Z332⟩,⟨(R u93 Z1533 93),(R Z6410 u98 98),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2576 49),Z7559,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3863⟩,⟨⟨(R Z773 u80 80),Z5497,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1936,Z6580,Z1936,Z1936⟩,⟨Z2841,(R (R (R Z7696 u28 28) u64 64) u98 98),Z2841,Z2841⟩,(R (R Z4554 u100 100) u102 102)⟩,⟨⟨Z1108,(R Z5743 u120 120),Z1108,Z1108⟩,⟨(R Z2188 u98 98),(R (R Z7058 u11 11) u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3306,(R Z7793 u64 64),Z3306,Z3306⟩,(R Z4836 u8 8)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R (R Z5200 u20 20) u103 103),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1406,(R (R Z6186 u10 10) u88 88),Z1406,Z1406⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z7370 u11 11) u44 44),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3677⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5373 u20 20) u100 100) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1593 93),(R (R Z6454 u88 88) u98 98),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2615 113),Z7601,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R (R Z4035 u8 8) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1995,Z6612,Z1995,Z1995⟩,⟨(R u113 Z2928 113),(R (R Z7726 u28 28) u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4644 u103 103)⟩,⟨⟨Z1155,(R (R (R Z5792 u102 102) u103 103) u120 120),Z1155,Z1155⟩,⟨Z2231,(R Z7153 u44 44),Z2231,Z2231⟩,⟨Z3353,(R Z7819 u44 44),Z3353,Z3353⟩,(R (R (R Z4888 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R u4 Z164 4) u8 8) u20 20),Z5242,(R (R (R u4 Z164 4) u8 8) u20 20),(R (R (R u4 Z164 4) u8 8) u20 20)⟩,⟨(R u29 Z1474 29),(R (R Z6266 u11 11) u44 44),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2506 113),(R Z7390 u11 11),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3733⟩,⟨⟨Z550,(R (R Z5413 u20 20) u120 120),Z550,Z550⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6482 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2688 49),(R (R (R Z7651 u64 64) u88 88) u98 98),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4211⟩,⟨⟨Z936,(R (R (R Z5624 u63 63) u102 102) u127 127),Z936,Z936⟩,⟨(R Z2053 u8 8),(R Z6672 u64 64),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u60 Z3002 60),(R (R Z7747 u64 64) u98 98),(R u60 Z3002 60),(R u60 Z3002 60)⟩,(R (R Z4759 u8 8) u102 102)⟩,⟨⟨Z1216,(R (R Z5842 u63 63) u127 127),Z1216,Z1216⟩,⟨(R u45 Z2302 45),(R (R (R Z7241 u10 10) u28 28) u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3498,(R Z7841 u64 64),Z3498,Z3498⟩,(R Z5075 u20 20)⟩⟩,⟨⟨⟨Z287,(R Z5280 u102 102),Z287,Z287⟩,⟨(R u93 Z1499 93),Z6368,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),(R (R Z7530 u64 64) u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3794⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5460 u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6544 u44 44) u98 98),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2778,(R (R Z7669 u44 44) u88 88),Z2778,Z2778⟩,(R Z4340 u103 103)⟩,⟨⟨Z1024,(R (R (R Z5704 u63 63) u120 120) u127 127),Z1024,Z1024⟩,⟨(R Z2157 u44 44),(R Z6952 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7772,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R (R (R Z4789 u8 8) u20 20) u100 100)⟩,⟨⟨(R (R Z1333 u10 10) u28 28),(R Z6038 u11 11),(R (R Z1333 u10 10) u28 28),(R (R Z1333 u10 10) u28 28)⟩,⟨(R u109 Z2322 109),(R Z7312 u11 11),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3563,(R Z5123 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5174 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1385 u11 11) u28 28),(R Z6132 u98 98),(R (R Z1385 u11 11) u28 28),(R (R Z1385 u11 11) u28 28)⟩,⟨(R u109 Z2365 109),(R (R Z7354 u11 11) u98 98),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3641⟩,⟨⟨(R Z348 u103 103),(R Z5325 u20 20),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1553,Z6418,Z1553,Z1553⟩,⟨(R u49 Z2586 49),(R Z7570 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3874⟩,⟨⟨(R u16 Z781 16),(R (R Z5502 u63 63) u127 127),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1945,Z6588,Z1945,Z1945⟩,⟨Z2847,(R Z7703 u28 28),Z2847,Z2847⟩,(R Z4583 u100 100)⟩,⟨⟨Z1119,(R (R (R Z5749 u63 63) u120 120) u127 127),Z1119,Z1119⟩,⟨(R (R Z2212 u11 11) u44 44),Z7087,(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7801 u44 44),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩,(R (R Z4850 u8 8) u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5211,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1440,(R Z6202 u10 10),Z1440,Z1440⟩,⟨Z2472,(R Z7374 u11 11),Z2472,Z2472⟩,Z3688⟩,⟨⟨Z491,(R (R Z5385 u20 20) u102 102),Z491,Z491⟩,⟨Z1639,(R Z6462 u88 88),Z1639,Z1639⟩,⟨Z2628,(R Z7614 u44 44),Z2628,Z2628⟩,Z4132⟩,⟨⟨Z900,(R (R Z5580 u63 63) u127 127),Z900,Z900⟩,⟨Z2001,Z6624,Z2001,Z2001⟩,⟨(R u60 Z2959 60),(R (R Z7734 u44 44) u98 98),(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z1190,(R (R Z5807 u102 102) u120 120),Z1190,Z1190⟩,⟨Z2237,(R Z7169 u64 64),Z2237,Z2237⟩,⟨Z3373,(R Z7823 u44 44),Z3373,Z3373⟩,(R (R (R (R Z4900 u8 8) u63 63) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5254 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1485 93),(R Z6276 u11 11),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),(R (R Z7397 u11 11) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3739⟩,⟨⟨Z556,Z5424,Z556,Z556⟩,⟨Z1725,(R (R Z6492 u64 64) u88 88),Z1725,Z1725⟩,⟨(R u113 Z2719 113),(R Z7655 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4227⟩,⟨⟨Z967,Z5645,Z967,Z967⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),Z6681,(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,⟨Z3045,(R (R Z7751 u44 44) u98 98),Z3045,Z3045⟩,(R Z4766 u8 8)⟩,⟨⟨(R u29 Z1255 29),(R Z5848 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2308 45),(R Z7257 u10 10),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3506,Z7846,Z3506,Z3506⟩,(R Z5083 u20 20)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u29 Z1505 29),Z6380,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2529 49),Z7535,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3813⟩,⟨⟨Z671,(R (R (R Z5472 u63 63) u100 100) u127 127),Z671,Z671⟩,⟨Z1821,(R Z6552 u98 98),Z1821,Z1821⟩,⟨(R (R Z2784 u102 102) u120 120),(R (R Z7677 u64 64) u88 88),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,Z4363⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R (R (R Z5716 u63 63) u100 100) u127 127),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R (R Z2162 u10 10) u44 44),(R Z6987 u28 28),(R (R Z2162 u10 10) u44 44),(R (R Z2162 u10 10) u44 44)⟩,⟨(R Z3179 u64 64),(R Z7776 u44 44),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R (R Z4804 u8 8) u102 102)⟩,⟨⟨Z1343,(R Z6058 u28 28),Z1343,Z1343⟩,⟨(R u109 Z2328 109),(R (R Z7325 u11 11) u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3572,(R Z5138 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5183 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1391,Z6146,Z1391,Z1391⟩,⟨(R u45 Z2386 45),(R (R Z7359 u11 11) u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3649⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),(R (R Z5336 u20 20) u120 120),(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u29 Z1564 29),Z6428,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),(R (R Z7590 u44 44) u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3878⟩,⟨⟨(R u16 (R u12 Z789 12) 16),(R (R Z5531 u63 63) u127 127),(R u16 (R u12 Z789 12) 16),(R u16 (R u12 Z789 12) 16)⟩,⟨Z1949,(R Z6598 u64 64),Z1949,Z1949⟩,⟨Z2859,(R (R Z7713 u28 28) u44 44),Z2859,Z2859⟩,(R Z4595 u102 102)⟩,⟨⟨Z1141,(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),Z1141,Z1141⟩,⟨Z2219,(R (R Z7111 u44 44) u88 88),Z2219,Z2219⟩,⟨Z3319,Z7805,Z3319,Z3319⟩,(R (R (R Z4864 u8 8) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5221 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1460 u76 76),(R Z6238 u11 11),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2482,(R (R Z7378 u11 11) u44 44),Z2482,Z2482⟩,Z3710⟩,⟨⟨Z504,(R (R (R (R Z5396 u20 20) u63 63) u103 103) u127 127),Z504,Z504⟩,⟨(R Z1655 u80 80),(R Z6472 u88 88),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (R Z7636 u28 28) u44 44) u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,(R Z4159 u103 103)⟩,⟨⟨Z921,(R (R Z5597 u63 63) u127 127),Z921,Z921⟩,⟨Z2033,(R Z6636 u44 44),Z2033,Z2033⟩,⟨Z2989,(R Z7738 u98 98),Z2989,Z2989⟩,(R Z4715 u120 120)⟩,⟨⟨(R Z1195 u88 88),(R (R (R Z5816 u63 63) u102 102) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z7183 u10 10) u11 11),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3460,(R Z7827 u44 44),Z3460,Z3460⟩,(R Z5063 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z5260 u103 103),Z247,Z247⟩,⟨(R u93 Z1489 93),Z6350,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2514 113),(R Z7503 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3760⟩,⟨⟨(R Z560 u76 76),Z5438,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1737,(R (R Z6532 u28 28) u64 64),Z1737,Z1737⟩,⟨Z2743,(R Z7661 u88 88),Z2743,Z2743⟩,Z4314⟩,⟨⟨Z979,(R (R Z5652 u63 63) u127 127),Z979,Z979⟩,⟨(R u45 Z2084 45),Z6692,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3049 u124 124),(R Z7755 u98 98),(R Z3049 u124 124),(R Z3049 u124 124)⟩,(R (R Z4776 u8 8) u103 103)⟩,⟨⟨(R u93 Z1287 93),(R (R Z5862 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2314 109),(R Z7279 u10 10),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3531,(R Z5098 u120 120)⟩⟩,⟨⟨⟨Z314,(R (R Z5302 u63 63) u127 127),Z314,Z314⟩,⟨(R u29 Z1509 29),Z6388,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),Z7541,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3829⟩,⟨⟨(R Z719 u80 80),(R Z5479 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u4 Z1828 4),(R Z6564 u98 98),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2797,(R Z7683 u88 88),Z2797,Z2797⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5724 u63 63) u102 102) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2174,Z7011,Z2174,Z2174⟩,⟨Z3183,(R Z7780 u44 44),Z3183,Z3183⟩,(R Z4811 u8 8)⟩,⟨⟨Z1348,Z6078,Z1348,Z1348⟩,⟨(R u45 Z2332 45),(R (R Z7335 u11 11) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3589,Z5142⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5157 u102 102) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1355,Z6096,Z1355,Z1355⟩,⟨(R u45 Z2338 45),(R (R Z7341 u11 11) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3615⟩,⟨⟨Z328,(R (R Z5312 u63 63) u127 127),Z328,Z328⟩,⟨(R u93 Z1530 93),(R Z6402 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2557 113),(R Z7547 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3859⟩,⟨⟨Z767,Z5492,Z767,Z767⟩,⟨(R Z1839 u44 44),(R Z6574 u44 44),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7689 u28 28) u98 98),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩,Z4527⟩,⟨⟨Z1091,(R (R Z5737 u63 63) u127 127),Z1091,Z1091⟩,⟨Z2185,Z7029,Z2185,Z2185⟩,⟨Z3207,Z7787,Z3207,Z3207⟩,(R (R Z4822 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5193 u20 20),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1396,(R Z6180 u10 10),Z1396,Z1396⟩,⟨(R u109 Z2412 109),(R Z7365 u11 11),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3672⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5351 u20 20) u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1582 93),Z6440,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2612 113),(R Z7598 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R (R Z4011 u8 8) u100 100)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5555 u102 102) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1989,Z6606,Z1989,Z1989⟩,⟨(R u49 Z2895 49),(R (R Z7722 u28 28) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R (R Z4619 u63 63) u102 102) u127 127)⟩,⟨⟨(R Z1147 u88 88),(R (R (R (R Z5785 u63 63) u100 100) u120 120) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2225,(R Z7131 u98 98),Z2225,Z2225⟩,⟨Z3339,Z7813,Z3339,Z3339⟩,(R (R (R Z4879 u8 8) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5234 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1469 29),(R Z6258 u11 11),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2487 u80 80),(R Z7386 u11 11),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3719⟩,⟨⟨(R Z509 u76 76),(R (R Z5408 u20 20) u120 120),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6479 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2681,(R (R (R Z7645 u44 44) u88 88) u98 98),Z2681,Z2681⟩,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨Z932,(R Z5620 u102 102),Z932,Z932⟩,⟨Z2042,Z6658,Z2042,Z2042⟩,⟨(R Z2996 u124 124),(R Z7744 u98 98),(R Z2996 u124 124),(R Z2996 u124 124)⟩,(R Z4754 u8 8)⟩,⟨⟨Z1203,(R (R Z5833 u103 103) u120 120),Z1203,Z1203⟩,⟨(R u45 Z2298 45),(R (R Z7235 u10 10) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3491,Z7835,Z3491,Z3491⟩,Z5071⟩⟩,⟨⟨⟨Z281,Z5266,Z281,Z281⟩,⟨(R u93 Z1495 93),(R Z6362 u98 98),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),(R Z7522 u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3767⟩,⟨⟨Z618,(R (R Z5453 u63 63) u127 127),Z618,Z618⟩,⟨Z1811,(R (R Z6541 u44 44) u98 98),Z1811,Z1811⟩,⟨Z2754,(R (R Z7666 u64 64) u88 88),Z2754,Z2754⟩,(R Z4332 u100 100)⟩,⟨⟨Z988,(R (R Z5697 u63 63) u127 127),Z988,Z988⟩,⟨(R u109 Z2122 109),(R Z6912 u10 10),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R Z7769 u44 44),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩,(R (R Z4784 u8 8) u20 20)⟩,⟨⟨Z1316,Z5879,Z1316,Z1316⟩,⟨(R u109 Z2319 109),(R (R Z7291 u10 10) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3545,(R (R Z5114 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5164 u63 63) u102 102) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1360,(R Z6122 u88 88),Z1360,Z1360⟩,⟨(R u109 Z2359 109),(R (R Z7351 u11 11) u28 28),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3633⟩,⟨⟨Z334,(R (R Z5318 u20 20) u102 102),Z334,Z334⟩,⟨(R u93 Z1534 93),(R Z6412 u98 98),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2577 49),(R Z7560 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3866⟩,⟨⟨(R Z774 u80 80),(R (R Z5498 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1937,Z6582,Z1937,Z1937⟩,⟨Z2843,(R Z7697 u28 28),Z2843,Z2843⟩,(R (R Z4555 u100 100) u102 102)⟩,⟨⟨Z1111,Z5745,Z1111,Z1111⟩,⟨Z2189,(R (R Z7061 u11 11) u44 44),Z2189,Z2189⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z7797 u44 44),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,(R (R (R Z4837 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z5203 u20 20),Z88,Z88⟩,⟨Z1407,(R (R Z6194 u10 10) u98 98),Z1407,Z1407⟩,⟨Z2466,(R Z7371 u11 11),Z2466,Z2466⟩,Z3680⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5378 u20 20) u100 100) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1604 u127 127),(R (R Z6456 u88 88) u98 98),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2616 113),(R Z7604 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R (R (R Z4047 u8 8) u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5571 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1996,Z6614,Z1996,Z1996⟩,⟨(R u113 Z2939 113),(R (R Z7731 u28 28) u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R (R (R Z4647 u63 63) u103 103) u127 127)⟩,⟨⟨Z1158,(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),Z1158,Z1158⟩,⟨Z2232,(R Z7154 u44 44),Z2232,Z2232⟩,⟨Z3357,(R Z7820 u44 44),Z3357,Z3357⟩,(R (R (R Z4893 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5245,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1477 29),(R Z6270 u11 11),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R Z7393 u11 11),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3735⟩,⟨⟨Z551,(R (R (R (R Z5414 u20 20) u63 63) u120 120) u127 127),Z551,Z551⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6484 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2708 113),(R Z7652 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4212⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5631 u63 63) u103 103) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z2055 u8 8),Z6674,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u60 Z3003 60),(R (R Z7748 u44 44) u98 98),(R u60 Z3003 60),(R u60 Z3003 60)⟩,(R (R Z4760 u8 8) u103 103)⟩,⟨⟨(R (R Z1224 u8 8) u20 20),(R Z5843 u120 120),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u45 Z2303 45),(R (R Z7243 u10 10) u28 28),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3500,Z7843,Z3500,Z3500⟩,(R Z5077 u20 20)⟩⟩,⟨⟨⟨Z290,(R (R Z5281 u102 102) u120 120),Z290,Z290⟩,⟨(R u29 Z1501 29),Z6369,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2525 49),Z7531,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3799⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5463 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1815 u100 100),(R Z6546 u98 98),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2781 u102 102) u120 120),(R (R Z7671 u44 44) u88 88),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,Z4343⟩,⟨⟨Z1030,(R (R Z5707 u63 63) u127 127),Z1030,Z1030⟩,⟨(R (R Z2158 u10 10) u44 44),(R Z6973 u88 88),(R (R Z2158 u10 10) u44 44),(R (R Z2158 u10 10) u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7773,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R (R (R Z4798 u8 8) u20 20) u63 63) u127 127)⟩,⟨⟨Z1335,Z6046,Z1335,Z1335⟩,⟨(R u109 Z2323 109),(R (R Z7313 u11 11) u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3564,Z5125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5176,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1388,Z6134,Z1388,Z1388⟩,⟨Z2382,(R (R (R Z7355 u11 11) u44 44) u98 98),Z2382,Z2382⟩,Z3642⟩,⟨⟨(R Z349 u103 103),(R (R (R Z5326 u20 20) u63 63) u127 127),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u29 Z1554 29),Z6420,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2587 49),(R (R Z7571 u44 44) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3875⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R (R (R Z5505 u63 63) u120 120) u127 127),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨Z1946,Z6590,Z1946,Z1946⟩,⟨Z2850,(R (R Z7704 u28 28) u64 64),Z2850,Z2850⟩,(R (R (R Z4586 u63 63) u100 100) u127 127)⟩,⟨⟨Z1131,(R (R Z5752 u63 63) u127 127),Z1131,Z1131⟩,⟨(R (R Z2213 u11 11) u44 44),(R Z7100 u44 44),(R (R Z2213 u11 11) u44 44),(R (R Z2213 u11 11) u44 44)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z7802 u44 44) u64 64),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,(R Z4854 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5213 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1441,(R Z6210 u10 10),Z1441,Z1441⟩,⟨Z2473,(R Z7375 u11 11),Z2473,Z2473⟩,Z3689⟩,⟨⟨Z492,(R (R (R Z5386 u20 20) u102 102) u120 120),Z492,Z492⟩,⟨Z1645,(R Z6464 u88 88),Z1645,Z1645⟩,⟨(R u60 Z2645 60),(R (R Z7617 u44 44) u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z4136⟩,⟨⟨(R Z906 u20 20),(R Z5582 u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z2030,(R Z6626 u64 64),Z2030,Z2030⟩,⟨(R u60 Z2962 60),(R Z7735 u98 98),(R u60 Z2962 60),(R u60 Z2962 60)⟩,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨Z1191,(R Z5809 u102 102),Z1191,Z1191⟩,⟨Z2238,(R (R (R Z7177 u10 10) u11 11) u28 28),Z2238,Z2238⟩,⟨Z3375,(R Z7824 u44 44),Z3375,Z3375⟩,(R (R (R Z4903 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5257 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1486 93),(R Z6278 u11 11),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),Z7493,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3756⟩,⟨⟨Z557,(R Z5427 u120 120),Z557,Z557⟩,⟨Z1733,(R (R Z6496 u28 28) u98 98),Z1733,Z1733⟩,⟨Z2731,(R Z7656 u88 88),Z2731,Z2731⟩,Z4247⟩,⟨⟨Z968,(R (R Z5646 u63 63) u127 127),Z968,Z968⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6683,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7752 u44 44) u98 98),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩,(R (R (R Z4767 u8 8) u63 63) u127 127)⟩,⟨⟨(R u29 Z1267 29),(R (R (R Z5849 u63 63) u120 120) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2310 45),(R Z7269 u10 10),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3527,(R Z7847 u64 64),Z3527,Z3527⟩,(R (R Z5084 u20 20) u120 120)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z5294 u120 120),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u29 Z1506 29),Z6382,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2530 49),(R Z7538 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3816⟩,⟨⟨(R Z696 u10 10),(R Z5474 u102 102),(R Z696 u10 10),(R Z696 u10 10)⟩,⟨(R u4 Z1822 4),(R Z6554 u98 98),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2785 u102 102),(R Z7679 u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z5720 u102 102),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z2165,(R (R Z6991 u28 28) u64 64),Z2165,Z2165⟩,⟨(R Z3180 u64 64),(R Z7777 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩,(R Z4806 u8 8)⟩,⟨⟨Z1344,(R Z6062 u98 98),Z1344,Z1344⟩,⟨Z2329,(R Z7327 u11 11),Z2329,Z2329⟩,Z3574,(R Z5139 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5186 u63 63) u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1392,Z6150,Z1392,Z1392⟩,⟨(R u45 Z2393 45),(R (R Z7360 u11 11) u98 98),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3651⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R (R Z5339 u20 20) u63 63) u127 127),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u29 Z1565 29),Z6430,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2602 113),(R Z7592 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3881⟩,⟨⟨(R u16 (R u12 Z790 12) 16),Z5537,(R u16 (R u12 Z790 12) 16),(R u16 (R u12 Z790 12) 16)⟩,⟨Z1950,(R Z6600 u64 64),Z1950,Z1950⟩,⟨(R Z2861 u64 64),(R (R Z7714 u28 28) u44 44),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4596 u102 102)⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z5764 u100 100) u103 103) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2220,(R Z7114 u88 88),Z2220,Z2220⟩,⟨Z3328,(R Z7807 u64 64),Z3328,Z3328⟩,(R (R (R (R Z4867 u8 8) u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5227 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z6242 u11 11),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R Z2483 u80 80),(R (R Z7379 u11 11) u44 44),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3712⟩,⟨⟨Z505,(R Z5398 u20 20),Z505,Z505⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6474 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R (R Z2677 u100 100) u120 120),(R (R Z7638 u28 28) u88 88),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,(R Z4160 u103 103)⟩,⟨⟨Z922,(R (R Z5607 u63 63) u127 127),Z922,Z922⟩,⟨Z2035,(R Z6640 u44 44),Z2035,Z2035⟩,⟨Z2991,(R (R Z7740 u64 64) u98 98),Z2991,Z2991⟩,(R (R (R Z4719 u63 63) u120 120) u127 127)⟩,⟨⟨(R Z1196 u88 88),(R (R Z5819 u103 103) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z7187 u10 10) u11 11) u64 64),(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3463,(R Z7828 u44 44),Z3463,Z3463⟩,(R Z5064 u102 102)⟩⟩,⟨⟨⟨Z267,Z5261,Z267,Z267⟩,⟨(R u93 Z1490 93),Z6352,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2515 113),(R Z7504 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3761⟩,⟨⟨(R Z561 u76 76),(R Z5439 u120 120),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1770,(R Z6534 u98 98),Z1770,Z1770⟩,⟨Z2746,(R Z7662 u88 88),Z2746,Z2746⟩,Z4316⟩,⟨⟨Z980,(R (R (R Z5671 u63 63) u100 100) u127 127),Z980,Z980⟩,⟨(R u109 Z2110 109),Z6696,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7758 u64 64) u98 98),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩,(R Z4779 u8 8)⟩,⟨⟨(R u93 Z1292 93),(R Z5864 u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2315 109),(R Z7284 u10 10),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3533,(R (R Z5101 u63 63) u127 127)⟩⟩,⟨⟨⟨Z316,Z5305,Z316,Z316⟩,⟨(R u29 Z1510 29),Z6390,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2550 113),Z7542,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3830⟩,⟨⟨(R Z720 u80 80),(R (R (R Z5480 u63 63) u102 102) u127 127),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1830,(R (R Z6566 u64 64) u98 98),Z1830,Z1830⟩,⟨Z2803,(R (R Z7684 u64 64) u88 88),Z2803,Z2803⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u93 Z1076 93),(R Z5727 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2175,Z7014,Z2175,Z2175⟩,⟨Z3195,(R (R Z7781 u44 44) u64 64),Z3195,Z3195⟩,(R (R (R Z4812 u8 8) u63 63) u127 127)⟩,⟨⟨Z1349,Z6082,Z1349,Z1349⟩,⟨(R u45 Z2334 45),(R (R (R Z7336 u11 11) u44 44) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3591,(R Z5144 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5160 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1357,(R Z6106 u11 11),Z1357,Z1357⟩,⟨(R u45 Z2339 45),(R (R (R Z7346 u11 11) u28 28) u44 44),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3617⟩,⟨⟨Z329,(R Z5313 u20 20),Z329,Z329⟩,⟨(R u93 Z1531 93),(R Z6404 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2574 u98 98),(R Z7548 u44 44),(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3860⟩,⟨⟨(R Z771 u80 80),(R (R Z5493 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u45 Z1873 45),(R Z6576 u44 44),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z7690 u28 28) u44 44) u98 98),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩,Z4547⟩,⟨⟨Z1095,(R Z5739 u120 120),Z1095,Z1095⟩,⟨(R Z2186 u98 98),(R Z7030 u64 64),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3208,Z7789,Z3208,Z3208⟩,(R (R (R Z4825 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5194 u20 20),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1400,(R Z6182 u10 10),Z1400,Z1400⟩,⟨(R u109 Z2421 109),(R Z7368 u11 11),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3674⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5362 u20 20) u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1590 93),Z6444,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2613 113),Z7599,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4012 u8 8) u100 100)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1990,Z6608,Z1990,Z1990⟩,⟨(R u113 Z2921 113),(R Z7724 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4623 u103 103)⟩,⟨⟨Z1148,(R (R (R Z5788 u63 63) u100 100) u127 127),Z1148,Z1148⟩,⟨Z2229,Z7139,Z2229,Z2229⟩,⟨Z3351,(R Z7814 u64 64),Z3351,Z3351⟩,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R Z139 u68 68),Z5236,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u29 Z1471 29),(R Z6262 u11 11),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2490 49),(R (R Z7387 u11 11) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3721⟩,⟨⟨Z510,(R Z5410 u20 20),Z510,Z510⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6480 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),(R (R Z7646 u88 88) u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4195⟩,⟨⟨Z933,(R (R Z5621 u102 102) u120 120),Z933,Z933⟩,⟨Z2044,Z6660,Z2044,Z2044⟩,⟨(R Z2998 u124 124),(R Z7745 u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩,(R Z4757 u8 8)⟩,⟨⟨Z1205,(R (R (R (R Z5834 u63 63) u103 103) u120 120) u127 127),Z1205,Z1205⟩,⟨(R u45 Z2299 45),(R (R (R Z7238 u10 10) u28 28) u98 98),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3495,(R Z7836 u64 64),Z3495,Z3495⟩,(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨Z284,(R (R Z5267 u63 63) u127 127),Z284,Z284⟩,⟨(R u93 Z1496 93),(R Z6364 u98 98),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,(R Z7523 u98 98),Z2522,Z2522⟩,Z3774⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5455 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6542 u44 44) u98 98),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2757,(R (R Z7667 u44 44) u88 88),Z2757,Z2757⟩,(R Z4334 u102 102)⟩,⟨⟨Z1017,Z5700,Z1017,Z1017⟩,⟨Z2133,(R (R Z6925 u11 11) u44 44),Z2133,Z2133⟩,⟨(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),Z7770,(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩,(R (R Z4785 u8 8) u20 20)⟩,⟨⟨(R (R Z1328 u10 10) u28 28),Z6030,(R (R Z1328 u10 10) u28 28),(R (R Z1328 u10 10) u28 28)⟩,⟨(R u109 Z2320 109),(R (R Z7308 u11 11) u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3546,Z5120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5168 u103 103) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1383 u11 11) u28 28),(R Z6126 u28 28),(R (R Z1383 u11 11) u28 28),(R (R Z1383 u11 11) u28 28)⟩,⟨(R u109 Z2361 109),(R (R (R Z7352 u11 11) u28 28) u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3635⟩,⟨⟨Z340,(R Z5322 u20 20),Z340,Z340⟩,⟨(R u93 Z1535 93),Z6414,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2578 49),(R Z7563 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3868⟩,⟨⟨(R u16 (R u12 Z778 12) 16),(R Z5499 u120 120),(R u16 (R u12 Z778 12) 16),(R u16 (R u12 Z778 12) 16)⟩,⟨Z1940,Z6584,Z1940,Z1940⟩,⟨Z2844,(R (R Z7698 u28 28) u44 44),Z2844,Z2844⟩,(R (R Z4556 u100 100) u102 102)⟩,⟨⟨Z1114,(R (R Z5746 u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z2210 u44 44),(R Z7063 u11 11),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7798 u44 44),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩,(R (R (R Z4848 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5204 u20 20) u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1408,(R (R Z6196 u10 10) u98 98),Z1408,Z1408⟩,⟨Z2467,(R Z7372 u11 11),Z2467,Z2467⟩,Z3682⟩,⟨⟨(R u65 Z452 65),(R (R Z5380 u20 20) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1606,(R Z6458 u88 88),Z1606,Z1606⟩,⟨(R u113 Z2617 113),(R Z7605 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R (R (R Z4048 u8 8) u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5576 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1998,Z6616,Z1998,Z1998⟩,⟨Z2946,(R (R Z7732 u28 28) u64 64),Z2946,Z2946⟩,(R (R (R Z4648 u63 63) u103 103) u127 127)⟩,⟨⟨Z1167,(R (R (R Z5801 u63 63) u102 102) u127 127),Z1167,Z1167⟩,⟨Z2235,Z7164,Z2235,Z2235⟩,⟨Z3359,(R Z7821 u44 44),Z3359,Z3359⟩,(R (R (R Z4897 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨Z218,(R (R Z5246 u63 63) u127 127),Z218,Z218⟩,⟨(R u29 Z1483 29),(R Z6272 u11 11),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2508 113),(R (R Z7394 u11 11) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3737⟩,⟨⟨Z554,(R (R (R Z5417 u20 20) u63 63) u127 127),Z554,Z554⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6488 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2713 113),(R (R Z7653 u44 44) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z4219 u102 102)⟩,⟨⟨(R Z959 u20 20),Z5633,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z2056 u8 8),Z6676,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u60 Z3009 60),(R (R Z7749 u44 44) u98 98),(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R Z4761 u8 8)⟩,⟨⟨(R (R Z1226 u8 8) u20 20),Z5845,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u45 Z2306 45),(R (R Z7248 u10 10) u98 98),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3501,Z7844,Z3501,Z3501⟩,(R (R Z5078 u20 20) u100 100)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z5283 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u29 Z1502 29),(R Z6376 u44 44),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2526 49),(R Z7532 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3800⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5464 u100 100) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1817 u103 103),(R Z6548 u98 98),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2782 u120 120),(R Z7673 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z4355 u120 120)⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z5712 u100 100),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R (R Z2159 u10 10) u44 44),(R Z6974 u88 88),(R (R Z2159 u10 10) u44 44),(R (R Z2159 u10 10) u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7774,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4799 u8 8)⟩,⟨⟨Z1336,Z6050,Z1336,Z1336⟩,⟨(R u109 Z2324 109),(R (R Z7322 u11 11) u98 98),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3566,(R (R Z5126 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5179 u120 120),Z35,Z35⟩,⟨Z1389,Z6136,Z1389,Z1389⟩,⟨(R u45 Z2383 45),(R (R Z7356 u11 11) u98 98),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3644⟩,⟨⟨(R Z352 u103 103),(R Z5329 u20 20),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1555 29),(R Z6424 u44 44),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3876⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R (R Z5508 u63 63) u127 127),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1947,Z6594,Z1947,Z1947⟩,⟨Z2853,(R Z7710 u28 28),Z2853,Z2853⟩,(R (R (R Z4587 u63 63) u100 100) u127 127)⟩,⟨⟨Z1138,(R (R (R Z5753 u100 100) u102 102) u103 103),Z1138,Z1138⟩,⟨(R (R Z2214 u11 11) u44 44),(R Z7106 u64 64),(R (R Z2214 u11 11) u44 44),(R (R Z2214 u11 11) u44 44)⟩,⟨(R (R Z3316 u120 120) u124 124),Z7803,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩,(R (R Z4855 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5218 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1444,(R Z6214 u10 10),Z1444,Z1444⟩,⟨Z2475,(R (R Z7376 u11 11) u64 64),Z2475,Z2475⟩,Z3691⟩,⟨⟨Z502,(R (R Z5388 u20 20) u102 102),Z502,Z502⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6468 u44 44) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2651 u20 20),Z7625,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z4148⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5583 u63 63) u120 120) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2031,(R Z6630 u44 44),Z2031,Z2031⟩,⟨Z2965,(R Z7736 u98 98),Z2965,Z2965⟩,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z1193,(R (R (R Z5810 u63 63) u102 102) u127 127),Z1193,Z1193⟩,⟨Z2241,(R (R Z7180 u10 10) u11 11),Z2241,Z2241⟩,⟨Z3385,(R Z7825 u44 44),Z3385,Z3385⟩,(R Z5057 u20 20)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5258 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1487 93),(R Z6287 u11 11),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2512 113),(R Z7500 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3758⟩,⟨⟨Z558,(R (R Z5430 u63 63) u127 127),Z558,Z558⟩,⟨Z1735,(R Z6498 u28 28),Z1735,Z1735⟩,⟨Z2734,(R (R Z7659 u64 64) u88 88),Z2734,Z2734⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z969,(R Z5648 u120 120),Z969,Z969⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z6688 u64 64),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7753 u44 44) u64 64) u98 98),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,(R Z4769 u8 8)⟩,⟨⟨(R u93 Z1281 93),(R (R Z5856 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2312 45),(R (R Z7274 u10 10) u44 44),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3528,(R Z7848 u64 64),Z3528,Z3528⟩,(R (R (R Z5087 u20 20) u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z299 u102 102),Z5296,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u29 Z1507 29),Z6384,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2531 49),(R Z7539 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3827⟩,⟨⟨Z714,(R Z5475 u102 102),Z714,Z714⟩,⟨Z1824,(R Z6556 u98 98),Z1824,Z1824⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z7680 u88 88),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,(R Z4384 u100 100)⟩,⟨⟨Z1042,(R (R Z5721 u102 102) u120 120),Z1042,Z1042⟩,⟨Z2166,Z7001,Z2166,Z2166⟩,⟨(R Z3181 u64 64),(R Z7778 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩,(R Z4808 u8 8)⟩,⟨⟨Z1345,Z6066,Z1345,Z1345⟩,⟨(R u45 Z2330 45),(R (R Z7331 u11 11) u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3575,(R Z5140 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5188 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1393,Z6154,Z1393,Z1393⟩,⟨(R u45 Z2395 45),(R (R (R Z7361 u11 11) u64 64) u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3652⟩,⟨⟨(R (R (R Z404 u68 68) u80 80) u88 88),(R Z5347 u20 20),(R (R (R Z404 u68 68) u80 80) u88 88),(R (R (R Z404 u68 68) u80 80) u88 88)⟩,⟨(R u29 Z1567 29),Z6432,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2603 113),(R Z7593 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z3979 u8 8)⟩,⟨⟨(R u16 Z793 16),(R Z5538 u120 120),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1983,(R Z6601 u44 44),Z1983,Z1983⟩,⟨(R Z2864 u64 64),(R (R Z7715 u28 28) u44 44),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R (R Z4607 u102 102) u120 120)⟩,⟨⟨(R Z1143 u88 88),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2222,(R (R Z7117 u64 64) u88 88),Z2222,Z2222⟩,⟨Z3333,Z7808,Z3333,Z3333⟩,(R (R (R Z4872 u8 8) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5230,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z6244 u11 11),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R Z2484 u80 80),(R (R Z7381 u11 11) u44 44),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3713⟩,⟨⟨(R Z506 u76 76),(R Z5401 u20 20),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6475 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z7639 u28 28) u88 88),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,Z4163⟩,⟨⟨Z926,(R Z5610 u100 100),Z926,Z926⟩,⟨Z2036,(R (R Z6652 u44 44) u64 64),Z2036,Z2036⟩,⟨(R Z2993 u124 124),(R (R Z7741 u44 44) u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩,(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R Z1197 u88 88),(R (R (R Z5822 u63 63) u103 103) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z7207 u10 10),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3464,(R (R Z7829 u44 44) u64 64),Z3464,Z3464⟩,(R Z5065 u103 103)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5262,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1491 93),(R Z6354 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2516 113),(R (R Z7505 u44 44) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3762⟩,⟨⟨(R Z562 u76 76),Z5441,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1782,(R Z6536 u98 98),Z1782,Z1782⟩,⟨Z2748,(R Z7663 u88 88),Z2748,Z2748⟩,Z4319⟩,⟨⟨Z983,(R Z5675 u102 102),Z983,Z983⟩,⟨(R u109 Z2115 109),(R Z6700 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z3054 60),(R Z7761 u98 98),(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R (R Z4780 u8 8) u120 120)⟩,⟨⟨(R u93 Z1293 93),(R (R (R Z5865 u63 63) u120 120) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2316 109),(R Z7285 u10 10),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3538,(R Z5107 u103 103)⟩⟩,⟨⟨⟨Z320,(R (R Z5306 u63 63) u127 127),Z320,Z320⟩,⟨(R u93 Z1527 93),Z6396,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),Z7543,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3831⟩,⟨⟨(R Z721 u80 80),(R (R Z5484 u103 103) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u4 Z1831 4),(R (R Z6568 u64 64) u98 98),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7686 u64 64) u88 88),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩,(R Z4516 u100 100)⟩,⟨⟨(R u93 Z1077 93),(R (R Z5728 u103 103) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2178,(R Z7017 u44 44),Z2178,Z2178⟩,⟨Z3198,Z7782,Z3198,Z3198⟩,(R Z4815 u8 8)⟩,⟨⟨Z1350,Z6086,Z1350,Z1350⟩,⟨(R u45 Z2335 45),(R (R Z7337 u11 11) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3594,(R (R Z5147 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22893 ok22893)
