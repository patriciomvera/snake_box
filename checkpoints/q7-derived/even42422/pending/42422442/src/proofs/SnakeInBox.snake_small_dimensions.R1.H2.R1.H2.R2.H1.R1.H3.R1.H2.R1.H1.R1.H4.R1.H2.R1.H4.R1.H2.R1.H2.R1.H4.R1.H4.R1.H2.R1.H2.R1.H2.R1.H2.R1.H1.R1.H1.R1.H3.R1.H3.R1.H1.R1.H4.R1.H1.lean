import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s40144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 9002893914660080746552) (lf 57349)) (node (lf 237595) (lf 7895891089861657165840) (lf 237595) (lf 237595)) (node (lf 565315) (lf 95668786593838) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 140750642962500) (lf 1990891) (lf 1990891))) (node (node (lf 1122313) (lf 711647910458277904) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 8265042144118633463824) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906181) (lf 810743596075876398) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906726059) (lf 1044909887320621064) (lf 15906726059) (lf 15906726059))) (node (node (lf 774704907479523460) (lf 92369916772382) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11142328842320922066958) (lf 1080947480969445400) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 102762974708232082422267924) (lf 123151745450060) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 135805928259798) (lf 9932767252) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 86321931657363) (lf 1080959575597105187) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 963856087936303132) (lf 1515577) (lf 1515577)) (node (lf 679963) (lf 85222083919892) (lf 679963) (lf 679963)) (node (lf 3375389) (lf 16510287928) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3391835) (lf 8707755023276515573828) (lf 1597579)) (node (lf 990878240020267148) (lf 6346391609265000529936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125357748953282) (lf 1080973873006903368) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906709733) (lf 1044953871208480856) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 107212048007184) (lf 84122371432581) (lf 84122371432581)) (node (lf 128105521160329) (lf 702645109854011416) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535388872717) (lf 1008901980485746734) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 82472767504396) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745239183) (lf 1080953531370700830) (lf 11745239183) (lf 11745239183)) (node (lf 4362444817) (lf 8264852999531353325596) (lf 4362444817) (lf 4362444817)) (node (lf 135804116164807) (lf 85221278613512) (lf 135804116164807) (lf 135804116164807)) (node (lf 17248985277) (lf 1098959680724140052) (lf 17248985277) (lf 17248985277))) (node (node (lf 47830836387863) (lf 105564055699520) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565532881048) (lf 6641602572536254922782) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321693) (lf 11007123492) (lf 6510321693) (lf 6510321693)) (node (lf 3309861) (lf 134153707094086) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3342697) (lf 8781695121958818873412) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 1008898685172187152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 14430036103) (lf 8855220876281263800364) (lf 14430036103) (lf 14430036103)) (node (lf 7449927719) (lf 666607517010395144) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 774702701744513048) (lf 1138699) (lf 1138699)) (node (lf 15771984011) (lf 1080956279747117080) (lf 15771984011) (lf 15771984011)) (node (lf 130856783528134) (lf 1080962874132234292) (lf 130856783528134) (lf 130856783528134)) (node (lf 7584211049) (lf 8707745985290935238668) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140957193) (lf 131952670957680) (lf 1140957193) (lf 1140957193)) (node (lf 31339638579221) (lf 7895981168451274506268) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510288983) (lf 882790748511567884) (lf 6510288983) (lf 6510288983)) (node (lf 141303419248833) (lf 891795194960723990) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 963853893275631750) (lf 10939433036) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1466523) (lf 8264952079822667284510) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 972867689868099620) (lf 15101321375) (lf 15101321375)) (node (lf 3506485) (lf 129757942218856) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 1071975465952673872) (lf 2617368583)) (node (lf 99517413531813) (lf 8264925050528321617936) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120437257) (lf 7896107278036934131756) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 7305739390291907379208) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42333143932933) (lf 92369916755996) (lf 42333143932933) (lf 42333143932933)) (node (lf 130304812884109) (lf 7084360455804573614104) (lf 130304812884109) (lf 130304812884109)) (node (lf 12396716465226405969936) (lf 963875879145603136) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140753663525096) (lf 747675608838094862) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 12013723795) (lf 1008900885470511148) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 8264952078723155656732) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709622509769) (lf 891797947900542990) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293449) (lf 17181212708) (lf 3293449) (lf 3293449))) (node (node (lf 101715094462613) (lf 1008923970718318659) (lf 101715094462613) (lf 101715094462613)) (node (lf 12684992669) (lf 963857187447930910) (lf 12684992669) (lf 12684992669)) (node (lf 140752589668568) (lf 140748629696550) (lf 140752589668568) (lf 140752589668568)) (node (lf 3547567) (lf 8560172045895129923620) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 972878680488017976) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 756690508969115664) (lf 1302683) (lf 1302683)) (node (lf 1614019) (lf 98967321411636) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1062958374113345606) (lf 1990819) (lf 1990819))) (node (node (lf 9739988966106397196292) (lf 774698305241579536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486285992611741450374) (lf 1080943082922934288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044953874296258756) (lf 864786791067549742) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1941613) (lf 135249057677320) (lf 1941613) (lf 1941613))) (node (node (lf 81604190059559036492267526) (lf 810737553727979550) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 8265105198911463276568) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 1008923970718318676) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577773782) (lf 17181081620) (lf 16577773782) (lf 16577773782))) (node (node (lf 99516339658901) (lf 864790095440904244) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543129) (lf 8855401011470265925660) (lf 4362543129) (lf 4362543129)) (node (lf 1810635) (lf 140747891441684) (lf 1810635) (lf 1810635)) (node (lf 3490077) (lf 118760409858116) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3375457) (lf 972885277557784644) (lf 1089541)) (node (lf 1302559) (lf 7379409277394614468624) (lf 1302559) (lf 1302559)) (node (lf 125357547602052) (lf 117659019165780) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443613413) (lf 1071984265065775208) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 1008885487810928656) (lf 110511187370117) (lf 110511187370117)) (node (lf 8560118005452542083208) (lf 6346391613663047041048) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344237589254090412032012) (lf 7379562419573154644020) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503521126143666995246) (lf 107761535320076) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 96217938911367) (lf 95668787241006) (lf 96217938911367) (lf 96217938911367)) (node (lf 1369155863667130412) (lf 900812294920405020) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 135804116066455) (lf 1071941932593037320) (lf 135804116066455) (lf 135804116066455)) (node (lf 140753864851644) (lf 1108004265521774612) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 5838725143) (lf 1008911876090257472) (lf 5838725143) (lf 5838725143)) (node (lf 499763) (lf 774706002963824670) (lf 499763) (lf 499763)) (node (lf 1843421) (lf 13288824902) (lf 1843421) (lf 1843421)) (node (lf 3227943) (lf 15570108496) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074117765) (lf 3309933) (lf 972886377069412422) (lf 11074117765)) (node (lf 417827) (lf 7084324422609508073488) (lf 417827) (lf 417827)) (node (lf 44535120453701) (lf 810742496564248620) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 108860778528776) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 864780748853870616) (lf 13624254603) (lf 13624254603)) (node (lf 3020251149) (lf 7379472332187444281368) (lf 3020251149) (lf 3020251149)) (node (lf 130856783495310) (lf 8265105214304626065460) (lf 130856783495310) (lf 130856783495310)) (node (lf 7584194641) (lf 8707908114877520871436) (lf 7584194641) (lf 7584194641))) (node (node (lf 10035389073414974177288) (lf 810742501865848876) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93089501971846011145191444) (lf 7084333436405832597532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401625) (lf 1044920335097200652) (lf 5973401625) (lf 5973401625)) (node (lf 3195139) (lf 1098960780235767830) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 117660831105100) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 864777995511398430) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1098968479434702884) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 17181769832) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 1062977062656868432) (lf 4765048839)) (node (lf 125905424130181) (lf 810727102864588816) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333810761) (lf 963864884029259820) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789388489) (lf 882780299124572168) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321394720907) (lf 878297595318222876) (lf 86321394720907) (lf 86321394720907)) (node (lf 1062952877763674252) (lf 7379562404179991855128) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309215443) (lf 8855401031261475225664) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 882783597659455502) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 1080958476085649452) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 864776895999770652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159866687688) (lf 1062934733740933134) (lf 123159866687688) (lf 123159866687688)) (node (lf 3244301) (lf 118758396592166) (lf 3244301) (lf 3244301))) (node (node (lf 119309428007063) (lf 1080987063388209219) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953575583) (lf 8855401012569777553438) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 1071957876786708536) (lf 876647) (lf 876647)) (node (lf 3293509) (lf 8781695104366632828964) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 8781623057767711047736) (lf 1335429)) (node (lf 10478020865789331144716) (lf 7084252365015470014480) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1613893) (lf 105564391243840) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 140750777180230) (lf 7852597349) (lf 7852597349))) (node (node (lf 9740205143287027277830) (lf 810737552788455440) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 92919941079177) (lf 8265105194513416765456) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044953874296258696) (lf 8855301942174068244526) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016382146554406048989228) (lf 1153040260990173192) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87420906365067) (lf 900827138461597726) (lf 87420906365067) (lf 87420906365067)) (node (lf 1071961176664260750) (lf 6346391615862070296604) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441748167) (lf 698134917183275016) (lf 119311441748167) (lf 119311441748167)) (node (lf 7047159865) (lf 882786896194338836) (lf 7047159865) (lf 7047159865))) (node (node (lf 702645114753925252) (lf 1008905279020490804) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4362543157) (lf 864783498035593246) (lf 4362543157) (lf 4362543157)) (node (lf 1826971) (lf 882790749182656534) (lf 1826971) (lf 1826971)) (node (lf 3440927) (lf 134153572876356) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 1098986069003206724) (lf 4630585349)) (node (lf 1288081172555055126) (lf 8855148803294062952464) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 12027736542807803314182) (lf 1080987067146436704) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443547813) (lf 140753461534830) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261177481) (lf 1080943082922598416) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154485291) (lf 711652309645639704) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114897932) (lf 8265006135112823734324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192058031) (lf 127552744914956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 6420178585566483398790) (lf 109964250382408) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 1008898685977493532) (lf 1466419) (lf 1466419)) (node (lf 9076770979996205891734) (lf 698136016963354636) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 25636487262) (lf 10066984982) (lf 25636487262) (lf 25636487262))) (node (node (lf 87421443301511) (lf 109956263641123) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 783713201681711134) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 15838961772) (lf 6510338135) (lf 6510338135)) (node (lf 3359023) (lf 2015312) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 135253218426950) (lf 13221798021)) (node (lf 1466531) (lf 8264916043329066860560) (lf 1466531) (lf 1466531)) (node (lf 48933703852103) (lf 7379562415175108132908) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 129751499767816) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 107212584943640) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 8855211858086892765208) (lf 7315234853) (lf 7315234853)) (node (lf 44535388905489) (lf 900825484228100160) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363565) (lf 101164599672846) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79724123619464) (lf 900814488306475052) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593222676) (lf 7895990175650529263644) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973385289) (lf 135250333237260) (lf 5973385289) (lf 5973385289)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346057) (lf 131948912148547) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094009373) (lf 900806791993557022) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348688) (lf 891803996086911014) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506491) (lf 17181802604) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355786375) (lf 3408255) (lf 140753058463824) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 7379562399781945344016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877828) (lf 1008900880974118956) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1080992019110461640) (lf 9002893888271801679880) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95117487743109) (lf 85767007789084) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154468903) (lf 8855301930079440338968) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369477) (lf 1008916274136842312) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 1044913185855504398) (lf 2007157) (lf 2007157))) (node (node (lf 29139004497941) (lf 900815587818102830) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 900805692481929244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866572952) (lf 698140415546802196) (lf 123159866572952) (lf 123159866572952)) (node (lf 3457297) (lf 107764488110136) (lf 3457297) (lf 3457297))) (node (node (lf 119309428007049) (lf 756688309945827344) (lf 119309428007049) (lf 119309428007049)) (node (lf 175926223011896) (lf 900814494748966956) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925349) (lf 107757508788251) (lf 1925349) (lf 1925349)) (node (lf 3227975) (lf 7969876236634862157862) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 140753998643256) (lf 1335431)) (node (lf 85837127663780156267462668) (lf 7895909104260166680592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681079912863791333380) (lf 109962437689416) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 130852286480464) (lf 7315693605) (lf 7315693605))) (node (node (lf 110510650499207) (lf 900827137522073616) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402121) (lf 6346382606463792283672) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663115) (lf 95663149383726) (lf 1663115) (lf 1663115)) (node (lf 16175177957) (lf 1153051256106614792) (lf 16175177957) (lf 16175177957))) (node (node (lf 96216999387271) (lf 1008893184392323102) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583686701) (lf 7379409283991684235292) (lf 7583686701) (lf 7583686701)) (node (lf 122610110881943) (lf 747682759421771784) (lf 122610110881943) (lf 122610110881943)) (node (lf 206715166064696) (lf 8560181044298291658772) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 810733705035423876) (lf 900825483422752832) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 106115288703129) (lf 963862689837924382) (lf 106115288703129) (lf 106115288703129)) (node (lf 999920077649821850) (lf 1044920335768289302) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3178789) (lf 118760544075846) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 8707836088069808390212) (lf 2483200005)) (node (lf 855771350710796430) (lf 900812294115098640) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15503794375) (lf 783720898263105580) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 630578719991365640) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454313395251101828) (lf 734173610880778264) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234443) (lf 810740302104395800) (lf 11611234443) (lf 11611234443)) (node (lf 16040845511) (lf 8265042163909842763828) (lf 16040845511) (lf 16040845511)) (node (lf 1080995317913796782) (lf 17181016076) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 44531361898509) (lf 117660831776854) (lf 44531361898509) (lf 44531361898509)) (node (lf 16308920467) (lf 7084324429206577840156) (lf 16308920467) (lf 16308920467)) (node (lf 53332287348821) (lf 738667307118845964) (lf 53332287348821) (lf 53332287348821)) (node (lf 25636487262) (lf 1107976777864888342) (lf 25636487262) (lf 25636487262))) (node (node (lf 118208171532423) (lf 109964249694280) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564851) (lf 7379508364282998194206) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 747687708499165220) (lf 6376054815) (lf 6376054815)) (node (lf 3309873) (lf 130856380121176) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1543577607) (lf 3195253) (lf 9003056051943247773766) (lf 1543577607)) (node (lf 10773348927599370608674) (lf 7379481334988652527632) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933166964745) (lf 8265006130714777223212) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 17180983304) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 24740957921293) (lf 1080953530968047640) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 783709903683698712) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 105558754033728) (lf 62128917192777) (lf 62128917192777)) (node (lf 1153054011731837160) (lf 130851414065166) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1543675923) (lf 107213927055404) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573461) (lf 7379508363183486566428) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287234073) (lf 738675560569667598) (lf 53332287234073) (lf 53332287234073)) (node (lf 3547567) (lf 127554355527716) (lf 3547567) (lf 3547567))) (node (node (lf 10330573028832560988180) (lf 123151745450051) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581245) (lf 86867056361502) (lf 1581245) (lf 1581245)) (node (lf 141302345474265) (lf 1062940781927301158) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408193) (lf 17181868148) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11208417415) (lf 3539327) (lf 17181884496) (lf 11208417415)) (node (lf 3154436103) (lf 8855301925681393827856) (lf 3154436103) (lf 3154436103)) (node (lf 110514274869385) (lf 8855446056262632734764) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110232232) (lf 8707754990291166740488) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 702640716170477700) (lf 1008892084880957468) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468943) (lf 8265042148516679974936) (lf 7449468943) (lf 7449468943)) (node (lf 64327135043605) (lf 1080973869248577608) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 91269397528596) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 46731190509573) (lf 95668451049518) (lf 46731190509573) (lf 46731190509573)) (node (lf 1396146674166186006) (lf 85767544733724) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 778323) (lf 828743699054944276) (lf 778323) (lf 778323)) (node (lf 3408153) (lf 127555697705016) (lf 3408153) (lf 3408153))) (node (node (lf 7969822186296669536392) (lf 7084234350616960499728) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1153027620231151800) (lf 1080958479844114476) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1062957274601717828) (lf 1925351) (lf 1925351)) (node (lf 3424585) (lf 7305793459875714990136) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 891813886658396216) (lf 90117)) (node (lf 253979) (lf 8264825971336519286800) (lf 253979) (lf 253979)) (node (lf 581699) (lf 1008901985317683246) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 108862053679174) (lf 1925315) (lf 1925315))) (node (node (lf 40133852209159) (lf 878288798419763216) (lf 40133852209159) (lf 40133852209159)) (node (lf 127004935774343) (lf 8855337954478412857360) (lf 127004935774343) (lf 127004935774343)) (node (lf 119310502109321) (lf 8264952088618760306734) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 1062924286098538504) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 774708756708950046) (lf 1171471) (lf 1171471)) (node (lf 96218744414351) (lf 963853888913047576) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726246480931749908) (lf 131948912214092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577872102) (lf 118757188632596) (lf 16577872102) (lf 16577872102))) (node (node (lf 99516071190675) (lf 1080959579020197934) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543157) (lf 1008892084881096732) (lf 4362543157) (lf 4362543157)) (node (lf 12765570287955020955674) (lf 972862741596012564) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3391773) (lf 17181376568) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3440987) (lf 9002902928456405270596) (lf 1335443)) (node (lf 990895282651873428) (lf 6420178585559972954128) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 109964384813188) (lf 11274977356) (lf 109964384813188) (lf 109964384813188)) (node (lf 16443580645) (lf 1071975468972752984) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454789) (lf 89619862028304) (lf 92918464454789) (lf 92918464454789)) (node (lf 828755251310133384) (lf 702645110390882328) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928820162573) (lf 1080959575597416494) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 1080950779504255006) (lf 96217938911371) (lf 96217938911371)) (node (lf 7583834157) (lf 8855148809891132719132) (lf 7583834157) (lf 7583834157)) (node (lf 118211661586583) (lf 972862740790706184) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248919773) (lf 135249862983700) (lf 17248919773) (lf 17248919773))) (node (node (lf 5838675991) (lf 105558753960000) (lf 5838675991) (lf 5838675991)) (node (lf 101716906541208) (lf 7084324430306089467934) (lf 101716906541208) (lf 101716906541208)) (node (lf 6241820749) (lf 11141341222) (lf 6241820749) (lf 6241820749)) (node (lf 3326245) (lf 16510402630) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 9003056050843736145988) (lf 11074084997)) (node (lf 303139) (lf 1080956279210246160) (lf 303139) (lf 303139)) (node (lf 15503777927) (lf 7084360466799689891884) (lf 15503777927) (lf 15503777927)) (node (lf 6912794663) (lf 675614716265152520) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 774708756306296856) (lf 1006739467) (lf 1006739467)) (node (lf 8633859947400709554314) (lf 6420241640352802766872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122059348295822) (lf 963869282075836468) (lf 122059348295822) (lf 122059348295822)) (node (lf 7584211025) (lf 891789697402585100) (lf 7584211025) (lf 7584211025))) (node (node (lf 44531361882121) (lf 783720904101576748) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638464533) (lf 8264916049926136627228) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 891797947766325260) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303352131776) (lf 8560181045397803286550) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 963857191877664902) (lf 5637767235) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1400987) (lf 8855247890182446678046) (lf 1400987) (lf 1400987)) (node (lf 1827031) (lf 1044925283906158628) (lf 1827031) (lf 1827031)) (node (lf 3522869) (lf 130857453863016) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764852231) (lf 3506553) (lf 1098997064119550032) (lf 4764852231)) (node (lf 95119098552453) (lf 8855220860888101011472) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745221) (lf 8265042159511796252716) (lf 57730333745221) (lf 57730333745221)) (node (lf 132506789404873) (lf 828737103596027912) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217805837) (lf 774708756574732316) (lf 42334217805837) (lf 42334217805837)) (node (lf 846771849111306380) (lf 7379508360984463310872) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396716473473078722576) (lf 1008911876090396736) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1990771) (lf 7969741115451901263886) (lf 1990771) (lf 1990771))) (node (node (lf 14161207443) (lf 1008900880973979692) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 8855247889082935050268) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709622509721) (lf 85221681266702) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326217) (lf 101166210285606) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507029) (lf 1008923977362178134) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548461) (lf 1008893184392724510) (lf 1548461) (lf 1548461)) (node (lf 140752589652184) (lf 882806692436803640) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178821) (lf 8707745998485074772004) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 1044936275599687736) (lf 1106053)) (node (lf 1269907) (lf 6346382602065745772560) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 98967321477172) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1071965573368102982) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760533807327459983364) (lf 878296495001272336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035920284480454790) (lf 963849490866536464) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 972888033719779464) (lf 864786791604420654) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129722466349) (lf 140746615816200) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961448974183116652550) (lf 864780749256523806) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 855780147877691534) (lf 8855401009271242670104) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12617996333166656897094) (lf 1080981565829988436) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 7852597337) (lf 828743700665794580) (lf 7852597337) (lf 7852597337))) (node (node (lf 99516071190661) (lf 98966985932852) (lf 99516071190661) (lf 99516071190661)) (node (lf 532537) (lf 8855446047466539712540) (lf 532537) (lf 532537)) (node (lf 1810587) (lf 10403102742) (lf 1810587) (lf 1810587)) (node (lf 3522845) (lf 127556503011396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3408225) (lf 1044942872669454404) (lf 872488965)) (node (lf 52228882882575) (lf 711647911062257680) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630279) (lf 123156577386580) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1071986464089030764) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261111941) (lf 1008895936393117712) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044936279962468488) (lf 7084261376612771282968) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100344827885064449117683724) (lf 864790089602433076) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175194347) (lf 108861046964236) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671480967) (lf 98967322124340) (lf 10671480967) (lf 10671480967)) (node (lf 1369155862459154448) (lf 92369446338588) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 9076798002144061571270) (lf 1098963530357309448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753864720572) (lf 1153049057888632852) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 84023517438318590189256710) (lf 1008913531800387648) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 499739) (lf 8264916051025648255006) (lf 499739) (lf 499739)) (node (lf 15101304989) (lf 1269840) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 15838576720) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 1062958370958999622) (lf 13221601413)) (node (lf 1351843) (lf 7379472327789397770256) (lf 1351843) (lf 1351843)) (node (lf 48933166964805) (lf 7896017206044386557996) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 9127460872) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 900809545872900120) (lf 11476787339) (lf 11476787339)) (node (lf 7315234859) (lf 774702703892070424) (lf 7315234859) (lf 7315234859)) (node (lf 1071978770662473870) (lf 8855401024664405458996) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7584161873) (lf 81373390077966) (lf 7584161873) (lf 7584161873))) (node (node (lf 79724190736521) (lf 810742495423397932) (lf 79724190736521) (lf 79724190736521)) (node (lf 93091568025198314593337380) (lf 7379481341585722294300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 1062934733606715404) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 140747555340310) (lf 3219847) (lf 3219847))) (node (node (lf 31337759301653) (lf 123151745384515) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 7896071241543333707806) (lf 4362575901) (lf 4362575901)) (node (lf 53332555800657) (lf 135250937339940) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359035) (lf 130857722298476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 1071984262045827152) (lf 9597689991)) (node (lf 99517413499013) (lf 810727103401459728) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852041) (lf 1008900880974053420) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789388457) (lf 7969876220142187741192) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95117487743115) (lf 810737553593761820) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 864774696439644184) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 8855446067257749012544) (lf 14430134419) (lf 14430134419)) (node (lf 16577880243) (lf 8560172033800502018062) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496403) (lf 810743601377476654) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 7896071240443822080028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687640) (lf 1071941932995690510) (lf 123159866687640) (lf 123159866687640)) (node (lf 3162383) (lf 130853024677926) (lf 3162383) (lf 3162383))) (node (node (lf 101715094446217) (lf 1080987068958376032) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819226783) (lf 8855446048566051340318) (lf 12819226783) (lf 12819226783)) (node (lf 843843) (lf 135252278706203) (lf 843843) (lf 843843)) (node (lf 3342661) (lf 7969822193439333613606) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3490133) (lf 9002983986652628320312) (lf 1597573)) (node (lf 10478164980977407000588) (lf 7379400270195359711248) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 963875884648546368) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 118757658394704) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740205143287027277828) (lf 864780748316999696) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 128104447402149) (lf 8855401004873196158992) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296242312) (lf 900815588086579246) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16175177963) (lf 8707908112678497615880) (lf 16175177963) (lf 16175177963))) (node (node (lf 96216999387275) (lf 107212987531294) (lf 96216999387275) (lf 96216999387275)) (node (lf 1071961176664227982) (lf 6420178592157042720796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748119) (lf 698139315229851656) (lf 119311441748119) (lf 119311441748119)) (node (lf 206715971502168) (lf 7969876226739257507860) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 810733705035423890) (lf 1008913530995081268) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825639449) (lf 900812295054622750) (lf 3825639449) (lf 3825639449)) (node (lf 1728715) (lf 891797948437413910) (lf 1728715) (lf 1728715)) (node (lf 3473695) (lf 16510386244) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 135253084209220) (lf 1409392645)) (node (lf 1288081172555055118) (lf 774711504548495376) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 98531217821732469624815622) (lf 6641611587432091074604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 17181884571) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261243017) (lf 1080953530431176720) (lf 110512261243017) (lf 110512261243017)) (node (lf 3154468875) (lf 8264852997332330070040) (lf 3154468875) (lf 3154468875)) (node (lf 16040681671) (lf 8855301945472603127860) (lf 16040681671) (lf 16040681671)) (node (lf 16175194287) (lf 129751768203276) (lf 16175194287) (lf 16175194287))) (node (node (lf 1187857) (lf 11275624524) (lf 1187857) (lf 1187857)) (node (lf 434227) (lf 1080956280015552540) (lf 434227) (lf 434227)) (node (lf 9076798002144061472918) (lf 698139315498287116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3129454) (lf 16510009366) (lf 3129454) (lf 3129454))) (node (node (lf 118208171548823) (lf 109956263641155) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548467) (lf 783713202218582046) (lf 1548467) (lf 1548467)) (node (lf 794719) (lf 15973179502) (lf 794719) (lf 794719)) (node (lf 3178801) (lf 2097232) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 140750776565830) (lf 7231862348606289805445)) (node (lf 1351717) (lf 8855211853688846254096) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 864785691555921964) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 130851011411976) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957888523) (lf 963877532842246168) (lf 24740957888523) (lf 24740957888523)) (node (lf 7315234829) (lf 7084333434206809341976) (lf 7315234829) (lf 7315234829)) (node (lf 62128917192781) (lf 7896107289032050409536) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419363561) (lf 107761669537806) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9731948684) (lf 900827139401121836) (lf 9731948684) (lf 9731948684)) (node (lf 101716973740197) (lf 8264925057125391384604) (lf 101716973740197) (lf 101716973740197)) (node (lf 48933972287513) (lf 140747891376140) (lf 48933972287513) (lf 48933972287513)) (node (lf 3449251) (lf 108862657576996) (lf 3449251) (lf 3449251))) (node (node (lf 31337759285257) (lf 131954482479180) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 900806792530427934) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457315920) (lf 91269867634726) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522875) (lf 16510730350) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10134610055) (lf 3441023) (lf 1071986461069115472) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 864770298393133072) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485861384) (lf 1080958476085788716) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1080992019110461608) (lf 1153029265873731592) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95118293082253) (lf 107212853313564) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468879) (lf 900803493458673688) (lf 3154468879) (lf 3154468879)) (node (lf 64327403610181) (lf 1080973869248512072) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679221) (lf 140753998299150) (lf 7852679221) (lf 7852679221))) (node (node (lf 46731190542357) (lf 900827139535339566) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825623063) (lf 900805693018800156) (lf 3825623063) (lf 3825623063)) (node (lf 778333) (lf 10403086356) (lf 778333) (lf 778333)) (node (lf 3277077) (lf 108863999754296) (lf 3277077) (lf 3277077))) (node (node (lf 828746454143238280) (lf 6346364587667236257808) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197744825) (lf 94569274900524) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990885) (lf 107762542051396) (lf 1990885) (lf 1990885)) (node (lf 3293511) (lf 891803991053746214) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597575) (lf 3178841) (lf 891820483728162884) (lf 1597575)) (node (lf 103914386137229) (lf 8264843985735028801552) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115941660810297348) (lf 109962437754952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 134150821412944) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001325703) (lf 79169937760272) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168319113) (lf 6420169582758764707864) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388921925) (lf 1008901980485681198) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 140753998249992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956871) (lf 1008895937332641822) (lf 9731956871) (lf 9731956871)) (node (lf 4362461201) (lf 711654508132024348) (lf 4362461201) (lf 4362461201)) (node (lf 135804250415303) (lf 828747552714588168) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693417238545760312) (lf 972858889278717972) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1237015) (lf 105564055633984) (lf 1237015) (lf 1237015)) (node (lf 101716973658265) (lf 1008898686111711262) (lf 101716973658265) (lf 101716973658265)) (node (lf 1810525) (lf 1071941933532561430) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 127556637229126) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 8781623064364780814404) (lf 4630683653)) (node (lf 999886538786652302) (lf 92368641032208) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 13490512007) (lf 783720898799976492) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 7969624018563054534664) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454317793297612932) (lf 711652308504789016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15772000427) (lf 864783497632940056) (lf 15772000427) (lf 15772000427)) (node (lf 14966907023) (lf 8855337974269622157364) (lf 14966907023) (lf 14966907023)) (node (lf 1974385) (lf 6789140486433576091660) (lf 1974385) (lf 1974385))) (node (node (lf 1140973577) (lf 123156577935456) (lf 1140973577) (lf 1140973577)) (node (lf 1089970077883973778) (lf 7379472334386467536924) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 48934106603593) (lf 738675560435449868) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248952545) (lf 7305793441184017317910) (lf 17248952545) (lf 17248952545))) (node (node (lf 711652314142883974) (lf 963880284506996808) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564843) (lf 810734799445983262) (lf 1564843) (lf 1564843)) (node (lf 778271) (lf 828752501791981604) (lf 778271) (lf 778271)) (node (lf 3375413) (lf 134154915053656) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 1108013064970371142) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 783705505100316688) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 8855301941074556616748) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 7231862342004387381256) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 1080971123154092056) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 7895990173451506008088) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750363153) (lf 963875879145537600) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507124990184) (lf 134149948997646) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10134659219) (lf 94563637493795) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 810733699934355484) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288921) (lf 747682759824424974) (lf 6510288921) (lf 6510288921)) (node (lf 3178761) (lf 129753378816036) (lf 3178761) (lf 3178761))) (node (node (lf 84628054252196339615170568) (lf 123158389325908) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12685058221) (lf 963857187447865374) (lf 12685058221) (lf 12685058221)) (node (lf 123709958095064) (lf 1071947981182058534) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440961) (lf 2097398) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13355901063) (lf 734170311808974864) (lf 1153049062452035672) (lf 13355901063)) (node (lf 6912598055) (lf 900799095412162576) (lf 6912598055) (lf 6912598055)) (node (lf 128107668906183) (lf 7084360467899201519662) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992018976014504) (lf 9002902895471056437256) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 774698310208405636) (lf 1008913529384468508) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 25841409253391) (lf 8855337958876459368472) (lf 25841409253391) (lf 25841409253391)) (node (lf 102762974726248130400632900) (lf 8265105225299742343240) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662517) (lf 101165002326036) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801187861) (lf 1008901984982138926) (lf 46732801187861) (lf 46732801187861)) (node (lf 170428060811302) (lf 963856087936237596) (lf 170428060811302) (lf 170428060811302)) (node (lf 778315) (lf 828747553519894548) (lf 778315) (lf 778315)) (node (lf 3424537) (lf 129754720993336) (lf 3424537) (lf 3424537))) (node (node (lf 972878684850667656) (lf 7379382255796850196496) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 140750441922748) (lf 864786797241565230) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 1071964473856475204) (lf 1990887) (lf 1990887)) (node (lf 3490121) (lf 882806687403638840) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 90119) (lf 3490125) (lf 7969885253729721565240) (lf 90119)) (node (lf 221195) (lf 8855121781696298680336) (lf 221195) (lf 221195)) (node (lf 614467) (lf 1080959579355742254) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 972886381565771846) (lf 1925283) (lf 1925283))) (node (node (lf 13745036271621) (lf 107213659176976) (lf 13745036271621) (lf 13745036271621)) (node (lf 783718705347707014) (lf 79170474967056) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 128106595131529) (lf 8855247898978539700270) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943787) (lf 1071931485487497224) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603766799) (lf 774706001822973982) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403384971407) (lf 1008889885857841176) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400518164) (lf 1008923970718318668) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577872086) (lf 129752305074196) (lf 16577872086) (lf 16577872086))) (node (node (lf 99516339626131) (lf 1080959575597277230) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825639449) (lf 1080949679992766492) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 1044920335634071572) (lf 1827037) (lf 1827037)) (node (lf 3440925) (lf 108864805060676) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1107994373138202692) (lf 1597587)) (node (lf 990895282651873420) (lf 6641539514444890226704) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026930679425286276) (lf 123156577386572) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 140751985139800) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499205) (lf 107212048072720) (lf 110510650499205) (lf 110510650499205)) (node (lf 1044936279962468516) (lf 8264843990133075312664) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551661581) (lf 8265105211006091182126) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 91268860657676) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671480971) (lf 94569275613228) (lf 10671480971) (lf 10671480971)) (node (lf 7583670289) (lf 774711505353801756) (lf 7583670289) (lf 7583670289)) (node (lf 135804116164759) (lf 1044920334828765192) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248919741) (lf 140747421122580) (lf 17248919741) (lf 17248919741))) (node (node (lf 2080563219) (lf 963875879145463872) (lf 2080563219) (lf 2080563219)) (node (lf 105565532782744) (lf 7379472335485979164702) (lf 105565532782744) (lf 105565532782744)) (node (lf 6241820701) (lf 12349300792) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 17181491270) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 1108013064836153412) (lf 13221568645)) (node (lf 319523) (lf 6420241635954756255760) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 7379508371979579588652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 101164197019656) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 783715955561054232) (lf 9597722763) (lf 9597722763)) (node (lf 1417261) (lf 6641602569237720039448) (lf 1417261) (lf 1417261)) (node (lf 130855441318030) (lf 1008905279020630068) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722695761) (lf 972854491232206860) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5435957261) (lf 783720897659125804) (lf 5435957261) (lf 5435957261)) (node (lf 64325255864357) (lf 8855211860285916020764) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401673) (lf 85221547048972) (lf 5973401673) (lf 5973401673)) (node (lf 3162371) (lf 1044917583902015510) (lf 3162371) (lf 3162371))) (node (node (lf 963857191810515078) (lf 13086916684) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 855787295240175770) (lf 7379562407478526738462) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 14967038111) (lf 1062939682415673380) (lf 14967038111) (lf 14967038111)) (node (lf 3359031) (lf 134155988795496) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617434119) (lf 3539321) (lf 135254426452048) (lf 2617434119)) (node (lf 125905692598437) (lf 7084360451406527102992) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166948361) (lf 8855337969871575646252) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404841) (lf 8560117987306438590472) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 80999653353768227677749252) (lf 783715955829489692) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062952877763674276) (lf 8264952076524132401176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 1080969471202066496) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1153022669206519822) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 1008913530458210348) (lf 14161436819) (lf 14161436819)) (node (lf 134702322458773) (lf 7379562406379015110684) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441666201) (lf 972862741193359374) (lf 119311441666201) (lf 119311441666201)) (node (lf 3178765) (lf 107763280150566) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462601) (lf 1080981571400237142) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548445) (lf 1080950779504394270) (lf 1548445) (lf 1548445)) (node (lf 843877) (lf 101165472284728) (lf 843877) (lf 843877)) (node (lf 3195205) (lf 8560181053094384680996) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1098979471933440056) (lf 1138821)) (node (lf 1269899) (lf 6420169578360718196752) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 1008905283852566580) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 1098987171132375110) (lf 1876069) (lf 1876069))) (node (node (lf 9740205138888510980100) (lf 783715955024183312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1035923583015338118) (lf 1008885487811330064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044945627757707400) (lf 7896071250339426730030) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429734148749317144652) (lf 8560262102494514708488) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9961448981879765196810) (lf 900809546275553310) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1071961176664260774) (lf 8855446045267516456984) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12617996333166656897046) (lf 1080987063388209236) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7852597305) (lf 8781478922788425629716) (lf 7852597305) (lf 7852597305))) (node (node (lf 99516339626117) (lf 98961684193332) (lf 99516339626117) (lf 99516339626117)) (node (lf 466969) (lf 774711505488019486) (lf 466969) (lf 466969)) (node (lf 1827027) (lf 738675561106538518) (lf 1827027) (lf 1827027)) (node (lf 3359007) (lf 129755526299716) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1062957271447371844) (lf 1409359877)) (node (lf 1288046537603203086) (lf 711647911599128592) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12027736550504451858498) (lf 131952670539860) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676901) (lf 1099009161364930670) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001391241) (lf 1008885487811190800) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044936279962452104) (lf 7379409281792660979736) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 100344827939109294114947084) (lf 864790090139303988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192090799) (lf 9395896332) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11745222791) (lf 105564391891008) (lf 11745222791) (lf 11745222791)) (node (lf 1369155863667130384) (lf 92369446404124) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 8191327264458147414166) (lf 135250333204488) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140753327849660) (lf 101165136543766) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 87421443301523) (lf 1080969474624847936) (lf 87421443301523) (lf 87421443301523)) (node (lf 417835) (lf 7084333437505344225310) (lf 417835) (lf 417835)) (node (lf 1810589) (lf 14496784472) (lf 1810589) (lf 1810589)) (node (lf 3326247) (lf 15972810832) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3244399) (lf 1071965570347958342) (lf 11074183301)) (node (lf 1368227) (lf 774698305845559312) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 8264952087519248678956) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 118756383326216) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 83567984533528) (lf 13624270987) (lf 13624270987)) (node (lf 4094009381) (lf 774702704428941336) (lf 4094009381) (lf 4094009381)) (node (lf 53331750395977) (lf 8855446060660679245876) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 82472901722126) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 79724123619464) (lf 864785697394393132) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568025198314593337364) (lf 783712102170083356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288981) (lf 1071941932861472780) (lf 6510288981) (lf 6510288981)) (node (lf 3227907) (lf 1108004265655992342) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346069) (lf 123158389325900) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074925) (lf 8265006123018195828766) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517712) (lf 140748495478820) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391803) (lf 134156257230956) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3359103) (lf 1099005860212703312) (lf 10134560903)) (node (lf 125906229502117) (lf 8264952072126085890064) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 1080958476085723180) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 8560172030501967134728) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293049483) (lf 864780749122306076) (lf 95118293049483) (lf 95118293049483)) (node (lf 1062952877763625100) (lf 864774696976515096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16309182611) (lf 109956800544840) (lf 16309182611) (lf 16309182611)) (node (lf 16309182643) (lf 891790796914212878) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004465171) (lf 864786796906020910) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 8265006121918684200988) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 1098963530759962638) (lf 119311374549144) (lf 119311374549144)) (node (lf 3211535) (lf 16510140454) (lf 3211535) (lf 3211535))) (node (node (lf 119307280490633) (lf 5756068777307456864272) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565935485086) (lf 783720904437121068) (lf 105565935485086) (lf 105565935485086)) (node (lf 106994141370981130044981282) (lf 140749837656120) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 1153022670817132582) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 1108004267937693752) (lf 1138823)) (node (lf 10478164998020038606868) (lf 702640711807500304) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 42336097181701) (lf 1008911880922333248) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258149) (lf 127553751547984) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432583) (lf 900809545336029200) (lf 84122371432583) (lf 84122371432583)) (node (lf 101716168335497) (lf 8855446040869469945872) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 900815588623450158) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 1108013060809621512) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731956875) (lf 86867056287774) (lf 9731956875) (lf 9731956875)) (node (lf 4362461229) (lf 6641539521041959993372) (lf 4362461229) (lf 4362461229)) (node (lf 122610110881991) (lf 10402988040) (lf 122610110881991) (lf 122610110881991)) (node (lf 206715971502136) (lf 8560172037099036901396) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 810731505810817156) (lf 1080962877555081268) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543129) (lf 92369580556318) (lf 4362543129) (lf 4362543129)) (node (lf 1728667) (lf 85222218137622) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 17181474884) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 140750642348100) (lf 2483134469)) (node (lf 1288081172555022350) (lf 783718703803252752) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12027736550504384708614) (lf 7084333445201925619756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9003074085041038983332) (lf 76974940848136) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6198790635083801870468) (lf 1080971122617221136) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7181033515) (lf 8855148807692109463576) (lf 7181033515) (lf 7181033515)) (node (lf 13624729743) (lf 900818886621462580) (lf 13624729743) (lf 13624729743)) (node (lf 16040943791) (lf 134149814779916) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 13087604812) (lf 9346855575561) (lf 9346855575561)) (node (lf 12148170899) (lf 6420241642551826022428) (lf 12148170899) (lf 12148170899)) (node (lf 9076798001593970114710) (lf 698140415009931276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3129438) (lf 17181098006) (lf 3129438) (lf 3129438))) (node (node (lf 118207768879239) (lf 109964249628744) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 8264925058224903012382) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 2015387) (lf 6510338079) (lf 6510338079)) (node (lf 3211569) (lf 127557845188696) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1105927) (lf 3457393) (lf 1153040265150922822) (lf 1105927)) (node (lf 29140078338053) (lf 6641611572038928285712) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453641) (lf 864785692092792876) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 134149546344456) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932939) (lf 1008889885857701912) (lf 42333143932939) (lf 42333143932939)) (node (lf 59926403915789) (lf 7379481339386699038744) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395921) (lf 8265042170506912530496) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347177) (lf 9530114062) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731948680) (lf 94568939356204) (lf 9731948680) (lf 9731948680)) (node (lf 101716973740181) (lf 8855220867485170778140) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385241) (lf 698140415144149006) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 11006509092) (lf 3482023) (lf 3482023))) (node (node (lf 48929945329673) (lf 117658683621460) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953559213) (lf 8265042151815214858270) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401323098192) (lf 972868789379727398) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3350935) (lf 17181818990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3473791) (lf 1099008059235991632) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 864770298930003984) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 8265105209906579554348) (lf 119310502125765) (lf 119310502125765)) (node (lf 8855486620552901755048) (lf 891787498379329544) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95118293049477) (lf 89620667334684) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154436111) (lf 900803493995544600) (lf 3154436111) (lf 3154436111)) (node (lf 48933972254741) (lf 963880277192114248) (lf 48933972254741) (lf 48933972254741)) (node (lf 7852564533) (lf 82473304375316) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801155093) (lf 95668450983982) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825524759) (lf 8265042150715703230492) (lf 3825524759) (lf 3825524759)) (node (lf 761939) (lf 738675560972320788) (lf 761939) (lf 761939)) (node (lf 3162391) (lf 12348686392) (lf 3162391) (lf 3162391))) (node (node (lf 972861642219094152) (lf 6420151563962208682000) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115624304824) (lf 94569274966060) (lf 106115624304824) (lf 106115624304824)) (node (lf 1876163) (lf 972885282054144068) (lf 1876163) (lf 1876163)) (node (lf 3342663) (lf 972868784883367974) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204363) (lf 3211609) (lf 7969885260326791331908) (lf 1204363)) (node (lf 121506572181645) (lf 8855139796094808195088) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115943859833552900) (lf 963880282695057480) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 16510050384) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370119) (lf 89619861962768) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160357) (lf 7084252369413516525592) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132727140421) (lf 1080959575597350958) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177901) (lf 78074720927756) (lf 16175177901) (lf 16175177901))) (node (node (lf 96217938927759) (lf 1008893184392585246) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583834159) (lf 711654508668895260) (lf 7583834159) (lf 7583834159)) (node (lf 119311441649815) (lf 882790748243132424) (lf 119311441649815) (lf 119311441649815)) (node (lf 17248985325) (lf 1044916484390387732) (lf 17248985325) (lf 17248985325))) (node (node (lf 1677910035) (lf 105558217089088) (lf 1677910035) (lf 1677910035)) (node (lf 106115288604825) (lf 1080956280149770270) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510321749) (lf 1098963531296833558) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 129755660517446) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630814725) (lf 3228009) (lf 1153040265016705092) (lf 4630814725)) (node (lf 999903581552459926) (lf 92368641097744) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 118210990497927) (lf 7895990184446622285868) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274535) (lf 78074452492296) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399558) (lf 878288798956634136) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745452171) (lf 900812294651969560) (lf 11745452171) (lf 11745452171)) (node (lf 16040648847) (lf 98961684267060) (lf 16040648847) (lf 16040648847)) (node (lf 7584211053) (lf 7231862344203410636812) (lf 7584211053) (lf 7584211053))) (node (node (lf 44531361898505) (lf 123156577386563) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 774704902915325980) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 747682759690207244) (lf 5973401685) (lf 5973401685)) (node (lf 17248952513) (lf 882787995705966614) (lf 17248952513) (lf 17248952513))) (node (node (lf 7895918115861830975622) (lf 1008916280780783688) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564827) (lf 810734799982854174) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 882795697320525860) (lf 15101321431) (lf 15101321431)) (node (lf 3391797) (lf 16510550104) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3408249) (lf 1044953867785797712) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 783705505637187600) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933703852101) (lf 900814488574951468) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584161895) (lf 747672310303211528) (lf 7584161895) (lf 7584161895))) (node (node (lf 42334217707533) (lf 734173611149213724) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 8264925054926368129048) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843385361) (lf 1008911876090331200) (lf 62127843385361) (lf 62127843385361)) (node (lf 140753663541484) (lf 16509943822) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013707411) (lf 94568939421740) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 810733700471226396) (lf 103916265447573) (lf 103916265447573)) (node (lf 5973286937) (lf 828747553117241358) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 134151425392676) (lf 3211529) (lf 3211529))) (node (node (lf 10330573028832560971784) (lf 131952334995540) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12685058205) (lf 1008893184392658974) (lf 12685058205) (lf 12685058205)) (node (lf 1153045214564942040) (lf 1098969578946330662) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506497) (lf 1107986674409209892) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13356032135) (lf 684626312694005776) (lf 8781713156148537688168) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 900799095949033488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 7379508373079091216430) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449976939) (lf 1153030365385375752) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907479523466) (lf 1080953531236483100) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 61026049810471) (lf 83568521478168) (lf 61026049810471) (lf 61026049810471)) (node (lf 102762089264516544363790356) (lf 8855401035659521736776) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 107762072190996) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980840614172431630340) (lf 1008901980485607470) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 170428060811286) (lf 1008892084881031196) (lf 170428060811286) (lf 170428060811286)) (node (lf 778267) (lf 882790749048438804) (lf 778267) (lf 778267)) (node (lf 3490073) (lf 130854232637496) (lf 3490073) (lf 3490073))) (node (node (lf 972878684850651272) (lf 684626313297985552) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 140750441922744) (lf 900815594260594734) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892547) (lf 1098986071620747332) (lf 1892547) (lf 1892547)) (node (lf 3375437) (lf 7969876246530466807864) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548871) (lf 3178833) (lf 8560181064089500958776) (lf 548871)) (node (lf 1286299) (lf 5829873768000938803216) (lf 1286299) (lf 1286299)) (node (lf 680003) (lf 864790095776448564) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1044943975603830854) (lf 1990851) (lf 1990851))) (node (node (lf 40133852274697) (lf 774708755769425936) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035923583082487970) (lf 1008885487811264528) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 128107668906121) (lf 7379562416274619760686) (lf 128107668906121) (lf 128107668906121)) (node (lf 1071986469458493610) (lf 1098953083654373384) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 25840603750411) (lf 783715955963707422) (lf 25840603750411) (lf 25840603750411)) (node (lf 131404458746023) (lf 1080947480969510936) (lf 131404458746023) (lf 131404458746023)) (node (lf 1761367) (lf 1080987063388209228) (lf 1761367) (lf 1761367)) (node (lf 135805928259798) (lf 16509992980) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 86321931657349) (lf 1080971124630487086) (lf 86321931657349) (lf 86321931657349)) (node (lf 466997) (lf 8265105201110486532124) (lf 466997) (lf 466997)) (node (lf 1810643) (lf 1071941933398343700) (lf 1810643) (lf 1810643)) (node (lf 3473693) (lf 13153992772) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 1153030369411907652) (lf 7158066364012550996100)) (node (lf 8117414155484147122316) (lf 7084261372214724771856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026930679425286276) (lf 131952670539852) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 1062977065811017832) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001325701) (lf 963877532305375248) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 8855139800492854706200) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947140) (lf 8855446057362144362542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449927727) (lf 101164465455116) (lf 7449927727) (lf 7449927727))) (node (node (lf 11745222795) (lf 107213927809068) (lf 11745222795) (lf 11745222795)) (node (lf 7583834129) (lf 810740302372831260) (lf 7583834129) (lf 7583834129)) (node (lf 122609976533143) (lf 1062934733338279944) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443613405) (lf 8560262109091584475156) (lf 16443613405) (lf 16443613405))) (node (node (lf 2080563207) (lf 1008911880586788928) (lf 2080563207) (lf 2080563207)) (node (lf 864792845361676440) (lf 774706002426953758) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6241755165) (lf 13154607172) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 14496235600) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 1153049061109858372) (lf 10000375941)) (node (lf 352291) (lf 6641602564839673528336) (lf 352291) (lf 352291)) (node (lf 1646665) (lf 810742496027377708) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 107761266884616) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 810737553325326360) (lf 11476770955) (lf 11476770955)) (node (lf 3020251173) (lf 7084324427007554584600) (lf 3020251173) (lf 3020251173)) (node (lf 130856783528078) (lf 1080962874132299828) (lf 130856783528078) (lf 130856783528078)) (node (lf 7584194665) (lf 1062926485121794060) (lf 7584194665) (lf 7584194665))) (node (node (lf 5435957257) (lf 878297596391964716) (lf 5435957257) (lf 5435957257)) (node (lf 64324987297813) (lf 6641611578635998052380) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106505241) (lf 972862741059141644) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 1062931982679932950) (lf 3187075) (lf 3187075))) (node (node (lf 1253401) (lf 117653516156995) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 864777994974527518) (lf 4362575925) (lf 4362575925)) (node (lf 1826975) (lf 1071946881670430756) (lf 1826975) (lf 1826975)) (node (lf 3408183) (lf 16510681192) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 140751984590928) (lf 4764917767)) (node (lf 99517145063557) (lf 7379508356586416799760) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259970569) (lf 94563637755948) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 7305793433487435923464) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81000834017446539126980612) (lf 783712101566103580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1062944631225090188) (lf 8855247886883911794712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7718232147) (lf 8265105220901695832128) (lf 7718232147) (lf 7718232147)) (node (lf 16443662547) (lf 7305793436785970806798) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 1080958479508570156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 864776895462899740) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622395033) (lf 1044920335231418382) (lf 123709622395033) (lf 123709622395033)) (node (lf 3195149) (lf 11140726822) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507017) (lf 1080987066810892384) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575599) (lf 8265105202209998159902) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 972878684984377400) (lf 876645) (lf 876645)) (node (lf 3227973) (lf 1153030367264423972) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 8560262128882793775160) (lf 1204357)) (node (lf 1286173) (lf 6641530507245635469328) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 105564391178304) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 135253219041350) (lf 7315726437) (lf 7315726437))) (node (node (lf 9740205143286557491204) (lf 783705504496336912) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716168335525) (lf 1080943082922999824) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262138234951729288) (lf 8265006131814288850990) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429734148749317144620) (lf 8707836055084459556872) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961448981879765196806) (lf 900806791725080606) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1071952929991475342) (lf 756691609286066204) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12617996333166656798742) (lf 8855446079352376918102) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 7852466233) (lf 7305793440084505690132) (lf 7852466233) (lf 7852466233))) (node (node (lf 6641530511650192507012) (lf 1008905283517022260) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 783718704742776862) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 747682760361295894) (lf 1827019) (lf 1827019)) (node (lf 3408159) (lf 130855037943876) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 1071964470836330564) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 8264852992934283558928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12027664485213765386246) (lf 1008923975550238806) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547845) (lf 135255903395950) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187435657) (lf 1008913528579162128) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 711652309108768792) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 7896071253637961613364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175194343) (lf 118756651761676) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745353871) (lf 109962438402120) (lf 11745353871) (lf 11745353871)) (node (lf 1369155863667114000) (lf 963862689703706652) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 9076798002144061571222) (lf 140747891343368) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 134156258083004) (lf 107762206408726) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 118207768879251) (lf 1080969471201927232) (lf 118207768879251) (lf 118207768879251)) (node (lf 1414163271698956314) (lf 7379481342685233922078) (lf 1414163271698956314) (lf 1414163271698956314)) (node (lf 1826911) (lf 15570526312) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 16375513168) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 1098987168514834502) (lf 13221666949)) (node (lf 1400995) (lf 774698306382430224) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 8855247897879028072492) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 127552476479496) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 83568521404440) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020201997) (lf 8264916047727113371672) (lf 3020201997) (lf 3020201997)) (node (lf 62127843418185) (lf 900825483691229248) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192107241) (lf 91268994875406) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724123619464) (lf 900814494413422636) (lf 79724123619464) (lf 79724123619464)) (node (lf 93091568007182266614972436) (lf 783712102706954268) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287332377) (lf 1098963530625744908) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 1153049058022850582) (lf 3293443) (lf 3293443))) (node (node (lf 31337759301641) (lf 131952334995532) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074909) (lf 8855301933377975222302) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348696) (lf 882796796832153638) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440955) (lf 16510713964) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 135255500324944) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 8855247882485865283600) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745161) (lf 963864884029325356) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789159081) (lf 8707745983091911983112) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 86321394720901) (lf 89620667269148) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433647) (lf 8265006119719660945432) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 963880277192048712) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1108019665060905138) (lf 8560181040999756775438) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 46731190509587) (lf 900815593925050414) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 8855301932278463594524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627905540248) (lf 135250333253646) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244303) (lf 17181229094) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007061) (lf 5829855753602429288464) (lf 119309428007061) (lf 119309428007061)) (node (lf 1581121) (lf 864785697729937452) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 891820488761327684) (lf 1892581) (lf 1892581)) (node (lf 3211591) (lf 882796791798988838) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 1153040264211398712) (lf 1204359)) (node (lf 10478164998020038606860) (lf 702640712344371216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926090784102505085681668) (lf 1080969474960392256) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 129752774836304) (lf 7315693637) (lf 7315693637))) (node (node (lf 92918464454791) (lf 900799095143686160) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160359) (lf 5829873772398985314328) (lf 128105521160359) (lf 128105521160359)) (node (lf 1925323) (lf 8265042160611307880494) (lf 1925323) (lf 1925323)) (node (lf 15906726061) (lf 1153049057083326472) (lf 15906726061) (lf 15906726061))) (node (node (lf 87420906365063) (lf 107212987596830) (lf 87420906365063) (lf 87420906365063)) (node (lf 3154485265) (lf 7084261378811794538524) (lf 3154485265) (lf 3154485265)) (node (lf 135804653084887) (lf 738675560167014408) (lf 135804653084887) (lf 135804653084887)) (node (lf 206715971371064) (lf 891794095449096212) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 810733704834072708) (lf 1080962874132160564) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115288703145) (lf 92369580621854) (lf 106115288703145) (lf 106115288703145)) (node (lf 1663131) (lf 972862741730230294) (lf 1663131) (lf 1663131)) (node (lf 3522847) (lf 13288210502) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 8560262135479863541828) (lf 4630618117)) (node (lf 105014031999119) (lf 864783497096069136) (lf 105014031999119) (lf 105014031999119)) (node (lf 14430052551) (lf 7379481350381815316524) (lf 14430052551) (lf 14430052551)) (node (lf 1892455) (lf 6789032397843495747592) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 734172511369134104) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 774711505085366296) (lf 11745468587) (lf 11745468587)) (node (lf 16040681615) (lf 900818887158333492) (lf 16040681615) (lf 16040681615)) (node (lf 16040911023) (lf 16509927436) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973581) (lf 11275624532) (lf 1140973581) (lf 1140973581)) (node (lf 16308936883) (lf 6641602571436743295004) (lf 16308936883) (lf 16308936883)) (node (lf 1777753) (lf 10403020812) (lf 1777753) (lf 1777753)) (node (lf 25636487262) (lf 747680006884605974) (lf 25636487262) (lf 25636487262))) (node (node (lf 118208171532435) (lf 109956800512067) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548443) (lf 7084360459103108497438) (lf 1548443) (lf 1548443)) (node (lf 778327) (lf 2097307) (lf 778327) (lf 778327)) (node (lf 3244337) (lf 129756868477016) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006706695) (lf 3482023) (lf 8707908146763358076998) (lf 1006706695)) (node (lf 10773132750418740527108) (lf 7084333429808762830864) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57730333745223) (lf 7896071249239915102252) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 16509894664) (lf 15503777959) (lf 15503777959))) (node (node (lf 15944059559941) (lf 1008913529116033048) (lf 15944059559941) (lf 15944059559941)) (node (lf 90673421238057828838834188) (lf 783709903146827800) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418129) (lf 8855337980866691924032) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153054011731837160) (lf 118756785979406) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731932296) (lf 94563100811308) (lf 9731932296) (lf 9731932296)) (node (lf 134702322573477) (lf 7084360458003596869660) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288969) (lf 10403037198) (lf 6510288969) (lf 6510288969)) (node (lf 3514795) (lf 118758262374436) (lf 3514795) (lf 3514795))) (node (node (lf 48932092846089) (lf 117653516222531) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559197) (lf 8855337962174994251806) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490649) (lf 1044926383417786406) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375425) (lf 16510779508) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355835527) (lf 3506559) (lf 140753326932048) (lf 13355835527)) (node (lf 1368103) (lf 8265006115321614434320) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 8855401020266358947884) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 7969885227341442498568) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6346382602072256233604) (lf 85767544659996) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 7896107267041817853976) (lf 7449468967) (lf 7449468967)) (node (lf 64327403610133) (lf 1008916274136907848) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852433461) (lf 90169885884436) (lf 7852433461) (lf 7852433461))) (node (node (lf 29139004465157) (lf 107214061273134) (lf 29139004465157) (lf 29139004465157)) (node (lf 3422871575) (lf 8855337961075482624028) (lf 3422871575) (lf 3422871575)) (node (lf 761931) (lf 747682760227078164) (lf 761931) (lf 761931)) (node (lf 3375385) (lf 118759604551736) (lf 3375385) (lf 3375385))) (node (node (lf 972878684850667668) (lf 6641512492847125954576) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1153027620231151800) (lf 1008900885806055468) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 1044942876092203076) (lf 1876131) (lf 1876131)) (node (lf 3375433) (lf 8781623047872106397734) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1335435) (lf 3359067) (lf 8560181070686570725444) (lf 1335435)) (node (lf 846763051944411276) (lf 756691608480759824) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907571875973) (lf 1008916278968844360) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 17181139024) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111943) (lf 79169938022416) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447385737) (lf 7379400274593406222360) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162629) (lf 963865983540953134) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 81373255860236) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671497359) (lf 1008913529518686238) (lf 10671497359) (lf 10671497359)) (node (lf 7583686673) (lf 7895918118056491204636) (lf 7583686673) (lf 7583686673)) (node (lf 135804250415255) (lf 891797947497889800) (lf 135804250415255) (lf 135804250415255)) (node (lf 17248985309) (lf 1062930883168305172) (lf 17248985309) (lf 17248985309))) (node (node (lf 2080579607) (lf 107215269232704) (lf 2080579607) (lf 2080579607)) (node (lf 105565532881064) (lf 6420241643651337650206) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510321741) (lf 140747891458070) (lf 6510321741) (lf 6510321741)) (node (lf 3260709) (lf 130855172161606) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 8707908145663846449220) (lf 9463472261)) (node (lf 999903581552459918) (lf 963862688898400272) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15503909063) (lf 8264925065921484406828) (lf 15503909063) (lf 15503909063)) (node (lf 7449927751) (lf 81372987424776) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454317793767399556) (lf 92369916723224) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15772016811) (lf 1008898685709058072) (lf 15772016811) (lf 15772016811)) (node (lf 16040845455) (lf 1008905279020564532) (lf 16040845455) (lf 16040845455)) (node (lf 62129856913489) (lf 8707691942095406694412) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5435957263) (lf 123158389915744) (lf 5435957263) (lf 5435957263)) (node (lf 31339638579237) (lf 774704903452196892) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603545) (lf 828747552983023628) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248821441) (lf 8560172038198548529174) (lf 17248821441) (lf 17248821441))) (node (node (lf 963857191877664914) (lf 1080973869248479299) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1466539) (lf 7896017198347805163550) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 891802896575283236) (lf 1843423) (lf 1843423)) (node (lf 3424565) (lf 17181638744) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3424633) (lf 1062968266563715152) (lf 1543626759)) (node (lf 88255274414894044026257412) (lf 7895990169053459496976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874309) (lf 900814489111822380) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584161865) (lf 7231952413996934955016) (lf 7584161865) (lf 7584161865))) (node (node (lf 24740957888517) (lf 711654507528044572) (lf 24740957888517) (lf 24740957888517)) (node (lf 130303739076749) (lf 8855220865286147522584) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192721) (lf 1080969471202000960) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663541480) (lf 17181032462) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14161191059) (lf 1008900880973791267) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 7896017197248293535772) (lf 101716973625493) (lf 101716973625493)) (node (lf 103971162662587912732344344) (lf 882790748645785614) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3227913) (lf 16510124068) (lf 3227913) (lf 3227913))) (node (node (lf 84122774184073) (lf 131948912214083) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548469) (lf 1080950779504328734) (lf 1548469) (lf 1548469)) (node (lf 140752589668572) (lf 135251071557670) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522881) (lf 7305793448880598712356) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7305658333200028598407) (lf 734173610343907344) (lf 140753999085678) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 7896107262643771342864) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595147913) (lf 810743595539005486) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 972852292208951304) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 1080949679992627228) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026049777679) (lf 1008889885857775640) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632852) (lf 8855446071655795523656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706416615604) (lf 108861583835156) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 83418980840616371454885892) (lf 1008913530592428078) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 170428060712982) (lf 1080949679992700956) (lf 170428060712982) (lf 170428060712982)) (node (lf 680011) (lf 891797948303196180) (lf 680011) (lf 680011)) (node (lf 3522841) (lf 134152767569976) (lf 3522841) (lf 3522841))) (node (node (lf 1269787) (lf 684626313834856464) (lf 1269787) (lf 1269787)) (node (lf 140750441906360) (lf 95668786528302) (lf 140750441906360) (lf 140750441906360)) (node (lf 1892515) (lf 135253084823620) (lf 1892515) (lf 1892515)) (node (lf 3391821) (lf 8560172056890246201400) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p40144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x479e31291e6a227102c323847b222547de31f8430a3eb011c07c51f38b5244ba8f8c5e5229d47be126828aa3db192423b91eb8c4a19da8f4c3630dfd024e00e80fe812302440008092a3cf11dc33851e5880200c420d51e381a2055a8ebc40923ad4786321914e8a4f149c2cc51df824205528eec7830f1d456615f83c48fcb45643f251db8436065a8ecc0312389475e02791d6a22f192c88b51d78902109a8eac2f504f9474e3b187d50fea45b28e8d0e50fdd45168a287aca39f0d8c0ca51cd904e1eaa8e5c64d10aa146630086b88a2714642898598a39344f441c51c785ee09f28e2c4010c3613cc20d51458faa1fd42184533881611e48a245318a62163429951c389ea106a8e0c571086e15aa8dfc62f228d428e20490a2a37b023c3b0c8270ec146ee0f391b980da02ea8dbc65300e211128dac03f0296462a8d9c6230ced44ae121912aa36307040df800f023e02da8d7c7a90edf216c3b751ad8a3a11128d5c00f001606ea1b8c2a1090e02f21b6c37107660db28d4c2030b661cd484a8230a34f170c21b852aa1c701f487141c38b7e177a0dfc1c3002e06fa8d2c5a90e76177a8d1c4c90982033409851a18cfe1ae28cfc0c501ed08fe1db83b10b8208fa8cec125004d466e35184c0851b0fac14651998c12009a8cbc5ef232b17c435c519381ba2df2420c7d510810b561ac818e84b7090c01a82d504b546463728854a31f056c0ca518d818a04c28c5c0c501f51c2637286fe8e0b1c142fd8708a177082485d8598a21b10248865189849a195414650f187ce43c28c3c5850b121302214c409085108f62e3823c8bc70ed41dd83fa8bc3178c2c285e08fa721e41d787e10fa546161be918390e61f2643087c8a30310242f98428a2ff10243178428a2fb0b9417682b901f143b61f590ec844b081c112517b8b82176a8bcc0c501f145de106820701f121663f7886910b145d612782b9004d453e02e914ea2e742441ce818ea2e30f9c1fa47ed823605523a3c7470fda10c28b7c0190c1545b63218431880610c2210c409084145ae2c884c2a2d30edc1e182e2a2cf0934328860aa2cb427c3ad516382c6144c27751618b7e130a8afc2950ca201bc144515d80d644a28adc08d0f371e6c8acc8690eb91ede42d87b6a2af198413e9155a13e20e28a9c8670f65454689e8806a29f100c218914d811a452e3f688670eb521b6436886f1019452615b830a9023218440851478812120c8a2c045084d450e3228672a283090c86e825ea27f20ac2e7485f87960fc23a9c75310bd10662008418885b100c216513d90ce1fb289dc24304b544e603680b6a26f01ac03884c2a26b191433851338802184c22f8418a2631da43ce512f8b7e176a896c6e70b3144ae1a1861500720972894c2b7019604c2893d127028a04dc76a51279d3a04fc756410182b6064207ec0fd001a0402892c203033e08c22bbc82f10621f72258c209047912ae25585770961448e2ce854b0b99448628683ffa1be1e420ccc72b0e5a1b94314860a8327064c007819887fb092c021863106c20a6c13940bf87fe0ec41fe40bd817e002c05e474b809e108a3a4c0090e961d22292c5250b31447e2e8911d8e6e446e84988288ef721843bd51198c4a108288bc24d052e0a2a88ac61504b5444e28d84448607032c1818130a22310241258051004d443e3158420a21b18ac214510b856e0b8a425c867109535ae6b58598a21318cc02884248fd3209c3f4510790d21e6a882c6e50e0d440e19e83a0a2030e0c55c50f389ea2bd23d1c15d07891d463a887a2819f0834067479784c6009a3acc7970ba21d64419478da1e61e3287fc6a3062143f632a828aa1f7093414650f982c206ea87bc15b037542262d59088a1eb04bc18850f390de20a2878c2b7062143be1ce90c6a1db171c104812f047d43ae1268657051943a61eb83faa1cf1f9c3b4c85b0ed1213e1ec83fa8ee7213c3b9484790b6211a3e1c7590f85439643487e4a1c7195c1454007800e000430b86910832211c42d87e6a1c31e0c41547af90d61eba40cc8311031437e3a98816a1a3081c86850dd8fd2209c3d050db87aa430286cc7e510d2207286bc7bf10c21e12868c5ad21a143563f288691075434e193831d14b143461f28224a19f082411e887303361d4c3e4837ca19b21b443787baa1970adc18650c98c8e19c27ddc5ef0e0519ee33d870b0e1a3dda33dcf790e1e3ed233cc6790bde19ea7bfcf7f1f761c447e248558c9a1c0a3aac75510a9431e1ea83f4a18b0e741fa508f8732423a861c24f04a20f12860c2b705d142ae8558a830642319285fc7d90f0721ac3c150bd84c20f6c17150bb82c608f285cc7d90f7b21ac3de50b7881a103c2cc50b5870e42ce199834ca16314f427284fea15f139428650ad856e0f6c1e250ab86460c9c52550a987ba062411150a7844a08841ee8194a14b0ccc1be50a38c5e109a850c799213f219c3d247df8eb21f7a41ac747106a17b23d8c86f0f6142760ad8026a137082411f50998fae425e437878ca12b21dc3cac8310f29424e437886ca1230e5c847c3d307e942361ed82e4a11721b443787d6a1130f8411247578eae1e22843c6010be20f942d682230e5e062437f4223840e088a842c2010b420f2c10a45d5816607f22e9c5d50ae6174a841c68707861662840c4970981) (q (ReplayFast.packedGroup 6 0xb148da5253807a494c12e4fe58c7a3f9295dd2bb21d54b1e3e3837ca58b17243a152c38c8601a417b87aca54300ec95052c18cae048414452bf86124af632890faa22b0c2488a52bb825e06fa8aad15524c54abe16e86818d024aba403c0370942201a90bc5cf0f9e20aa403c4e11012201c872913d242d482603191f705f2482295cd0e50831043e2c68593098d0436087800502194ade32591eea56b16442cb84c2a3a347448fb52b388561312958c685255f031c16152ada4c6128493f52aba536499a954c3e907f5439e30b80c3006e0b4c07390e708314a9e8768adca54b191431086cf0ce52a2e2a0854d151544ce24f9132a54744cc93fd27f09c14a8627a8416a53f1884339529d87ce0fe2500c55b0a8228027f2d2390d963f92925c4310d7e492a94dc839253344f48b65263806e498a94bc61b08354a560d18432a5272af460e81a117254a4614c80ba80130024085528f8d661312946c58f0bbd460617a9180a5170f5c1115289866a059a943c6d30ce14a161268026a507179420c40098ede0022940d1d1086549fe40587e6a4fb1b2c610527b8b8208ea93cc045084549de03890a4a4db011493652759b7e1662939c5c7047549c62508418a42f485c20c524d80da07028aad0d524cd3f968aa92669fbf49347f2845f1fbd49be9338613007620ec872841aa4db18942134af78a82156c57b526b8932131a91cc061247149a631e827ca4cf184c33052658c9e11128a8c63b0d9610c48a884e29fd31b2c3618fe886830d043a65263894244ca926c45308923f82922c06323851eb63d6916ca45f18ac21352038b1a164c26151cf81d2009a8e1d16d0c860bd43d651b18b82426a8d7c5ab0441460608591af04f91eb63fa87ad04f9455e3698678a22b194414450a78cae1112852c64908893dfe85b924490df1954381486b80e646c2434c207214d219e31e915690c3183c917485b8412493242bc00f230119ee33d8f7e906f07bc8e7483180ae48e2417c6bd2405209e02d91d485ab057416a482584864452410c5b70e6108561008214845b080c1164233840608ca12cc24304b1097e121825e84af090c12b425d8486097210bc201042d086610082188423080410842138402084a20bc401082d1076200841c903f0e0c8524231840608c2117c203045d10ce201843284fb091413e4435880610d23f0c46323851e2e3f0878a8eff1f843bf47d190621f42409c831105d201641888128ff720c440247d590621fea3bec8310ef91d8e3ea87628e9f209c3a747f3904e1fca401c85710051dc642b87708ff321843fc47bf90c21efa3e7c86b0f9d1d36435874c8fff21ac3ff458390de160a3e2c86f0f89202e42d880a8ecf21a43b3474590ce1d122f6c8370bd9160e40f85828fa320942c147cf9042160a1d7c7d1075d1f363e783ae8e9b1f341d740098e9a00223a2c74500111d3e3a78008a3ef018c8fb52618b5645ea1b8c1f106e10a36126828ca2bf09348af425b8c32096a8b1c40f22c545b6034916c8e9710243a550c787ce431a887c409221d44662049118860701d41815089840e42220b3c20b02cd0b0e12782c2851309341444287849a0a1a10fc207043d08861038220844f081c1134275849609d2139c24b04e509be125826e84e3092c1384285849a0a12211c4090845111620584448677094419d44ef881e13ba11dc2090475090610482408473082411c48458ca6211288bc079222d43ae03e90eaa213102488445e7835a009a176c5e70d510b9e17383b505d9497e2c484c6a4bb18bc299525b8d661b6a92ac583075e495441251c38076470a8dbc47d0816146c8db5259808a122292bc5850b12130a212c62b08491e263c483af24ab20c43e8428b852a01bc12686510515494e19e81948f5b1f543d652518c9a1c028abc24505ee1b048ab524fa2aa198288fc5b3223d4936126828d0471492e8e48660a493164c29a5247849a195414350fd849a43f2407c86b101d470e20086132385441632a9104a48b44b42cc816309dd106e200841aa4870f7c1e25241826a023291fc079231148f631d8430a47700b40ea808ea38f049c0134823848a471a40bc50b0b06205c4308822a47318f48ea52378c2618e43608660a46b050404652338dca18bc8f448418ec62104330523190821d8a917c6c70cc148960f59224a45b459404451ad80f646b2915c4bb0b312116205807b0a521112264c86910891316262858f09911dae433876a909b216c426520385a6185c2529202a4531e9419552238c8601a412282f72445454e1229152a44f07b4912c0410175488e33e827d10a71aa43d687d510a5475e31291d6a4430304085521f85a6129407347cb90de1f2c1d7521d838e15b28f3c64923cd475612291d4a43719f434752198c4219fc36786a0a42f179421852158ec61f543fa842f880610ba909c1ed2423010405b50e3849a438a907c623241b1b4c8a144278812109a905c4312413042c3b787f0a40f164c2c7852aa2a709f419687a5a2a61e928a2c64300d245128f5c64b053212148f5477590ce1dd2902c5930a551096204804b08490d761ae83550789474e8e9808ea40719f4348520186c6064a8ffc6eb0e0508f611e918ca35b1924205847b235947f6275852ea3f717f42ff8026a39b47343f951f98816188402584770849) (ReplayFast.packedGroup 6 0xc42a4dc6990d26182aa4cc6fb0dfa182aa4bc5b3292b4ff488d85cea92717ec2f786fea92343442d683e50446011c214917f0d321cbaa47c5c5036608eaa46c5c5036612c2a45c5a1290152262d09481290f43842e854858466520e3c685cea493170c92484caa353066c8d4548187a2036410b547f82361104262547d81a2040c0a9547b812e0552a3cc3e50e5551de272853f09fd50562d69414a8c316b4a305475815a055aa39c63104e951c62d690a8a8df09fc15143138b861104265430f86260eec187544787ba511aa36d12d09dd51ae2b1943ca8d306d40fd54678c4e09d2a32c73527424efe1c893bea8c716ac854546187ca088aa05c5a92815517e8458734a87f16a4a1f545d8302516e2758166a8b30f9c862545787b21cb2a15c5bb2855515603a8284a8a716a40e15451a1c61312a27c6a5289b16ec39b544b8306062c01354498932033aa23c189043d51161f3908ea8871cfc395872d288318a49b7d36f0d4150fe39f872c8a3317ec28c543d8b5644baa1dc3330fa61cd2a1cc27f074550de2a68af4a86b0b1c1a4543380f243daa18c6eb26f150be2d4873f038550b638b93a10e6950ae0d4822f8e72425411750ff820643faa14c7c90f99509e2d581c2a84b12b42bd85cca8471a9439954218d460484188541f82d214dc0fe541d8c9a1ae2a0dc73d017d50662ce854d0b99505e318862d0e5d16061a687bb0f821f2c402858109fd50561f2872ca82704640aa434b875a0b1c1a554118d660484263540f8336139429e850ca81b16f42ef540b8e76070aa04c0d1061a0c4c15791b505ae094c15353f58f86219234dc49927e917b63a785ec8d2b1a6c34a860aa80f02840ab54058b6e1cd2a01c8190a195006130833506cd4ffe84993fd8b661cd29eac3e101e6087c0c08187012a02b48ba93d490db139429e84ff10da1cd29eec3e327b94fde07893f6a7f7192c33853f98d4a1cda9fbc0eb004d4fd608a80cea7e71f0c40a53ad855e4eb29f8c5bb0e694fbe2d590890446011c0768181004d4fb613b837aa7d716e40d4822f27d30df49f3c7c90f214f762d493dca7cb194414353e38b56088a9f0c73527421c529ecc3e127b14f7e359830c8f171e2c40a53dd8e764ed29edc73b0bc14f662d5938ca7af15345b953d581e6087c17482e3030e4f429e9c2e327a318b413953cf873a026c0fd53cd83120daa9e5c261278e4f2638e82e4a78f09841b453c587aa4e7a9e1d18306f54f0607990d0a77f1bdc38b53bd887e182a9ddc587225d4ee62b1912ea76f158c22081b50a610bc6178837aa76b1a74396538f85364e3a9d9c3d9273d4e5e1f59396a7631cd484a8232a75f44b437f53ad84a60b8a9d5c17104294ea61b793a7877e0b929d2c3bb05c94e8e38b93a18ea621ca9cfc3e707f54e7619987caa7234e44254539b879a168c071939982f608629cbc11d23614e561ce80bea7270474188539190061e1a9c7c0430175206640c8876a71b03cc112538b8f061de29c4c5ab0449452e02d84590c86023c8a58432a70f187c986527788fe49da9c2c057027602229c1c1d326161e6c0485381808e065c103821d0b314276039909ca6ff051c048537d8c8609f2281c80d0a054dee986814122b54de60ae833aa6ef01d495f5375805e05048ad9352a6e7050404853718c7a18543658660a5734ae43ae529789f24a5a88ac07522294dbe30086fea6db06943a4536b805a119497553698686095a9b3c61d068e02249b2c79b04b94cce0269332a4a7187c92953638b8a426a9b0c15501f94d7e374833aa3b7011c8ed535d80f247ba9adc04d0c620d9413953598b62139440b53578096108a9aac475084d4d4e30a930ca6a318cc0288428a69f1edc195534d8c76116c017861510811a1634282c2a69700c404745f18c0217c437f53498c2a18e436092f326194906015805724814d1e14790e2a68b147423a90a6a68700ac31c81430d7e2106420808c8a2b1454288859882fb05f412e524b8c72492a9a0c61f25d54cfe30f913b058a462a99ec04f21454cee167832aa673187498652b785264ada99bc625263548ae25a922a90471904411533589c2202c3af5333853a189c1af8272a65b0d1499653318c4619c2997c61f08314cb630e825ca4e3187c93852cf8c7e00ac0a1914e82fb4b3c0be532b82b612c2994c625264f120433b5325811a459413e53238c924c8623d8676a63f192c33b531d80f24ada98dc477084d4c6632b8288a62f01bc05d53158d96114c330531383ce44e2988c4a118314c3e20c90d50cc14c3601a82cf22754c2e01d9309868609728ddc48700860a7c8dd53078c6209ca982d2d510754c0e1ed90c0a603189c23f92ff8c9219da97ec1af02cd4bee03681e501754be603792b6a5ef189c13852f587ce4242979d10710761982978c6250a654bbe01e861f25d60d0c3f5875104b94bb6034864310454bae27a841aa5d34a643cc52e7a5361982972c03d0c2a4b8c20d87e321ca427c41d827d06321982971c46325b9149e2918526a5c3018417a863d22a54b7e35d8670a50f191494352dd8c3e44ec86e841a94ff29fc4fd81a114514b6e1ea83f507760ba296cc63304e14b5e2e1852aa5ab441c12e52d380e211fc05c52d18b8e12c2967c7730f3d4b36022848501714b2e01e86150cc220ec883913b2593))) (q (ReplayFast.packedGroup 6 0x146ec8dc51bf6118470c4dd99a8211846a24dc58d7a0b4c19587b50ece52fc0734d4b8052385c69d8dc702821af419587b50f7213243b38761105e36f40278d751296022400280e71a4f128c7aa494b841608240e381c9109306ec6c646a790921a9c6d048e9a4620232353cd4b1a2a1a9c4248db31c2e1af412d879d0f6e050419582f71b46165c2c890eb098120d62da94848d4f352c1db83c305d209a44248db30d7a385c2c585910b2e165484180291a76344430c913b0f32427c47486a71a7a1b8e02d88228d4f19f435e8d3b0c3200a489d879d108e1a44883883b0f32349c6a4864b052e52fc69f8d3b0486004400983b70782013c3128d3306ce182c1a186e3129630cc35388349a4f18e4330845b21d6350a474c3b707860ba44748bf91a4e34f26a5cd3704d201141db83c305d221246d986bd0cfa385c6a5861904b61e744238d69a97e1a426a5c045041a08246de84a518722fcc17c80a3026235624b9c0a71b0e222e0b98aca909321246d948538c960a22424c20d04164444134804300520edc1e182e90cfa1af444588491a82344430b88531a7a0a2432b864b1a863524227805d24963512424c6bd05a625cc2528617105e30e4636884905ee1fa420c8d271a3211846e94d278512192c36d497385a634744748dcf0512195c3258def1bee017422d860f268637ca474c2f717d9222e35e804d0086083410591110052099c44582d311d234746be814112e6373c4c3c2f70c82016c19587a504f925ce106820b22220a3c1498de31bee074c31c895310c248c49b9495388da37ca474c2d3040e129430b882f18722cf4623884905ee1fa420c841d02f635dc689829308ce3612445c6bd0cfa010c106820b222200a46a08d1110a634f41498d4908ce18e44308d4510764394899485385ee190402d885304f909a61db83c305d2082c1de820d04d2222c125825322221d1c013840b12a623a416994b71a9a35046a18d3d296a0c3435e82f71a92261c14f866f1a22113c4b948e988160f0c10383bd1a9638ac6fc8e091a4e0c346ec82f712ee038c4744d278c7e00dc14882931a4e389c0a0844f00ba0234360923124cd254e6d883b707860ba4106820b1116531c125802704a609a41de94b7061a4a148e1488b84d20edc1e182e904160ef41068e17298e222c186824d004e1024a5f84091a9652ec6fc488b9c2e531c105820d0412251c8e192851c56371417b82f9006a37646b4824d0262009c099888b12a6389a942c947298e165c1058591041a128c70c84c105ee102c9428dd2a387251c105820d1a96353417b8d3d049a009c20494be9c2f385ca598d4a9c2f0b3c1698dc49ad735ac17c82f51bb535ae2cb85910b1616546ad82f71ad509a61db83c305d2082c1de820d2972385c134830b298a092c8888747004e102ca668d3d1a6235046a18061238611342278d49053e3442a66c2d329a2251aa62c3bd076e0f0c17494b904d20c2c70b820b041a533416994c5128e009c20494d1a98e1294a67cdcf05ea357aa66cd3d1a6234ec17a82d1128d531670b82d3076e0f0c1748e1704d252e449285f70b2e164426194c7298a52faa64c40b09851d1e105820d299109a670b83b707860ba4a5c84bd0416083413482d3298e52fc25184092222374c70180271eaa190c03485f704b6109c3cc84470e8d09a6105820d0412351436494cd1a760b44a6394bf0812009c30485f70bfe18144928967084e1acc13480b10261533625e8d431a8a082c1068209049644440138d41297e112449a89d3136a1acc337813101621232a65d16501195326138824b0bea009aa63c20b041a25544ac8026a97f52fc251849f1a8152fe6a284a51be5385e1db83c305d252e4105820d1a96376470b8027049617dc6e282cf124a52fc6fc94c51c12190c6a5824b1b8a0b3c492820711c600d42fb8955084e036c2238887229e02c469354c5884e11e423b82a6a97f0edc1e182e9049637146a582cf2976255270bc3b707860ba4a5c8d4b081237e470b94bf1b89385e6ec840b1c12190c2048df9006e17d41388e171c4e0a7c6938141089e453a70bcdd9081638240348643081237e422686131c2e1fcc2184e178c8620fc98a8e16a983439494b54b98416083412680270812102c2fa94b91a9637e470480372982371413882910526349c713814108ce530e31d914ea98310246fc94bf859e2564a5dc4a11c2d254e2048df90c3e0b3c01b840b1c12249c14c8d27089e52ea445c88b081638242048df9089a20944a989270f4202c43b08d2700ba0232a5cd4b9296d52f69798824a973102416889592972350424f8d44a9731024a5c54bb80ba4deaa5bc5f508161024a5b82d312b252e625284a31be552de10582071a82350c69d861704e20a3c14882931a7e34446a4803108ce0174363863b0cc220fc3b0808f038e074c0c88d32a96b35346a5860f076e0f0c174820b077a083469e830d05ee251c1688d3b049644440138d410816350c034844d10cd251e105820d128e250c01354b385a234ea137c36104dd52c6071821684d319bc153824b004e09a430554af8a9a2a3aa56ca5d0a962962947c437025e4a3aa55c7c90fb51a0e3418598a953093c126830aa94f43440239460a94b06dc0dc8026a94716cc10085a10f9d52862b88530a93f0d94a39549d857a) (q (ReplayFast.packedGroup 6 0x48dc9338d4d0c6e19fc36881991c654ae690f808d038e016495c5285a41a102c105820d049618b488880271a8200a40268d33250a487c12d81c7257306f469a52858eba1d84872883f252e48dc9338d4f1a9a18f433f8d511a7a1b948b3520d841608346a1920d0c7601748888d41006223a64749266a4ff00aca61520d9a76350c904c05d26994806046805d1b5147ee2cb8591098147660348866a20b030c09b9208a1cf12f40a84da580c6482a6cec51b22091976003865d1b4a1c2c6ce4849841608249b981c703a221226d2c007041608343858d9f222238cc6d28d4f1b924dd49a4805b00ae38b46ee92bf1ad938ce6a88dcb26ea4d2402e80571c5e383c25e8d6e9b4b0834105911108121c746a98dcd26ea4d2402d91fa9b3f37f438e8e008cbb001c385865d1b3b34ac38e8d2e8cbb001c38587110062439c6ce87e321ca427c89e883b246e197493386cb1b3e3694719805d086615240474e339c6638326cfc05b04fa0c7c046465d800e1c448738d9d21ca20ec91b87e710161c2c208865b0c7619746cf4e339c1e3744372886e9b3f001c90091991b3e369425e814702a252bc2714d9f8a6e1b442498e33108a367a873c0310e16184c3ae876121ca20fc20d92370a7a439c31d863d2332102c8ec920d24c6353a873c761107e48dc900875b227a499c21986bb0d96439c8cc52019c621c7471650e78c9e19fc2058761107e48dc3ad909f0eba43948ec805b04fa0bbc35c443380ba10ca6d2cd451c32490425e8d629b3f367c8738d529b3b00c420887e1238a369495c814126e602340e38d9d00b6081c6ee92011aed367695c8141011a01749b981d1038e082c106824d250a0a3c6ce8d7f00a649fa6cec2070412367295cc2071a66353c1b18193038e078404780591a694a16103820902824dcc04681c703a201749428d9da866064c1b18d9ca50b438c6bf527f8816009a925c1d7243f02449b981471a8947668ec8e1b241b47ec38e8e32a3f718a4372871d1c6237848e1c67f22cd4666708871d1c19439e0e89372837b082c104851d0379420e13582e29c57082c10686072331389e22384269c2f01746ecc1d7011d35a6105820d23f5352e27a8c229a4f1884445c6cf0ce11da60a284a1149909a65258b3b01b63172003c0071b61096e02c81c9011105ae1db820707822cf46338bf302f605ac623839b06cd05ae4458b3c800f0edc1e182e904d2001c0b58d1504b601146d382d3094a1c265f986a7814629340a28daa84b700a41db83c11a22011402180411a82385c69d86a71a92191412d94bf0e12121c8d980a705422b2c69f83670726311a384cd331a82351c27a8c6684b734cc69d8d41076e0f0412d46a7904a1e843f491331a89090e93f841882d734dc353814105a60204003826900520edc1e182e90e121da425194bf1c2a380c0288f5504864d4c3cc87a10ec212f40a88d6300ae05ac9c2476982820b4c04083b707860ba43b4488988da12f470347098d4e0504169808104d20edc1e182e90e121da60ab8a4c8e1301740a084a3297e385402886c7269a3d520b5c029040e29345058889094652fc06a804f0e8a05ac6c046a78d4e001c1348dd90c324c343ce876902820b4c014870901ce00149bd84470c4605041698081076e0f0c1748a4d02a212f49438e1f08aa3842384c6190052128ca5f9119088e11dc9bd805d1c051a9e003814105a609a401483b707860ba4105820d1a9635a43539111009a189c133829d1bb2349c25287091bfd349e32283b70b16311c39686d32662111c6938d771afa35ec02d861707264ae40444d27840e2cf40bd8c668d4f05041698081076e0f0c1748d271eaa1a9c3648c6d0cde12f462e84551b7d37e620c87e5011935a60038d691bb2188c9068dcc9bb30edc2c5872e9ad3001c1db83c305d2082c10691110c4e0b4c6ec4d4b800e352c6b44dd997e648342528e009ad319148f74d4b800e0504169808105264ddc3534973894a439a353c3b707860ba40a88f550946293212dcd4f06de13e41a38c48800f0f0c35382ef04d200a41db82e9000e096c4b98dc505a2186489d879d108e352c69480451bf5352e6e2861905a219f435e86911ad20114a5f4973876e0f0c17482ef04b625cc6a58d699a2205146904d4b808636824b9c6170052081c168913b0f3a1e8442387e91a96353469484a500822cf45f989730839352e30b84110cfa1af46b4425b8052352c35e825b1a2201140218d411c2e34ec30b832b227620be88387b484b71af4169832b0f6a1324883882f04b637166e28051008a345a6e2cd1d008636f26a5cd4d1a520b4c0228dfb094a2fcc0518a4c800f1a9c17782690052001c70b8d4b0c3244ec3ce87b70f720cac35e86c91c31001e1e183bd0d4e0c3413483b705d2001c3dcc14702823512003c04d041a082c88882ef005208240038dc50d7a37e46ec82d306561ed43dc84c90ec220bc0448d7d038e0724704d1ab1b2137e635e820d04164444046875d0ebe43943db8df89b8b35346fd82d3094a2fcc133828f188e0e1c6f44007841a082c88880051b8a001c048875d0ebe43943b387b71c12353490f8dfa9c131af46fcc32b05a6350430b94bf0831001e02c820d0416444410481c71bf206ec35e867d1a6a364416984a5000d37e602e8d871c16074c9a38de89b8b) (ReplayFast.packedGroup 6 0x34446908d291b8a1b0c16791ed1a260edc1e082971a360d9c1a18c4f05db1b5469740d58416083487380d51a22348468c8145130a19d469482f70c821b0c69691111a2e00d4167832b0f6a1ecc883884b05da44ea696cd211a3a117469191131a5919d64c2844721ce19242058674930b03546908d1121ce192400386210816082c10689850cfe1b3ca5a824b2222009c68e804d0cea1a842508d1308f6098c6a58d22a96b001c87389850d9e19fc31083c3076e483617186a0930b035468c8d211a22439c1e1820b076e0ef4106830d1a520bdc3618985222211dc1718d17059e30da4c2cd211a2234742508bff192619bc64e40d58f72439c003862108160f0c10583b7041a035469e805b130a48349b7808d0eb6427c41194b51a9948364c280d51a7a016c3dc820b041a4444906927d1a9a4cee04691651045261606a8d3d1a8a1ee4873820b041a11842358d411a8e444490691d7235a49f46a68d331a6a07244a840d581aa102c873864913094836873920d000d26162238597078616441de820d041219d41868985098d48b66f98dbd0d864cea4a8c05b245a208a33ac0070c420f0c10583b7041a19fc36786a10cea0b8c131824b004d03563dc90e7000e188420583c304160edc10680d512a252d633f86cf0d420b8c125802704c64a924a8c02b0c92102c105820d12a2092c013804d296a016c046875d0eb61d7c872909f1016208c70c8dfb1b0e128494b92a11c5a388c23d93310d761382a5ac951041a082c205824b004e01340158dd31bb6373c6bb86c309424cd4048825b03aa363c8d68dd492a300ac4a88dd31b9e36e46f0d38721ba49c24a8c02b00b602343ae875b220e427c4118dc7270e37ea06ac7b921ce192420580070786082c1db820d222211dc171920d01aa016c4a840d5841a082c888862101aa25466e98ddb1b721b0c1678c650daa378206ac02b011a1d7c405875b213e1d74883820d0416444410382451046371c167825712a2253c59d8027009e361c338816d0d761d2406a84e11c31483636791e6a1cf19741e1820b076e08346a48d251c2a375c0a094b51c5248346fb911105c6370c15382cf21ce28ca906d4b51c52016c0a0802b09421184046875d0eb6439484f84190bca209c90654b580b60504015820b041a1b0c17b88230f521eac3db87610656023416784611b8644446fb54b3829a28d2a57c20b040e01341af81ef031d527e8d58d98a867192426553739a7a376c6e891051ab54dbe01580311a814a16325928494c7298c9ac8a49063229e29acc315063a294a531ca4514c60c8c52b534d8c7e453a95cc75d220e4e1c7005285852e19ca93fc6210d4217e43385131a262039a850d0a1104549f6017802b1a75483625e8d66a4170134a4f4e338186482a70dc2930ce530162238c05089e44d47034c05888e44d46fb465d800e1974223910f12a730142338952980b348422f8d1c930b055c0984981809a35f40a0802b1bf60f0c10383bd0622357c061805705f226146028b551302099c642816d02e21d246cdc75d01112a4e71192371be919769a68d150cba001c0ff87b91b36351c6a286cb241a4a142158d3b0c2a00bc95c875d0ebe1d84872880b107e198431c8d4d1c66146c9328475097a350427184e102a2106c2ce849b26b22a4a6cdcd151b36386c9b986cb1b55386e106820b1b364444003862d0496345401587b9269a1974205802724fe19fc350826324fa50cc3ae90e529664dbc3658df31c3e4a5c38e8e1aa6df439c521527d8cb6384c249927ca4ff08341058d9b222234543dc934d0cba196c93f86cb26de37d424984a119e54dbe32e8d150f72366c93f86cb041a082c125840b004e01348888253269a001ca5b8d7d1bf652bc31c86610c2237f49b7815714854dbe316826704c64dba95fc1bd1b2149fe106820b2222384c70c8df30d8252da6cdcd150f72197493f92bf1b42366ca5d534d9a2a197400386bb0f724d3401594b526e6530c95fc5970b22162c2ca927526ea4d2402d80571c16374495f8d60a97f37bc9048dbca6e700ac3dc865b04160834888848d26e6530c6f7537380564dcc701863b00ba23a29b9c24b0416081c1069263094245543f589b518322dc431d8763004e099c9b9804d196a05c46bf54b59a2a001c32e934d0cb6082c103820d081652d470994bb1b82092c88880271bea124c02692630942360c3f58b7119da05cc3b19372a9774dd49a480571c4612f46b254b5800e197468a934d1b3652d46d054b981a61d12a5ac65b000e345432e934d296a1b7c35d87b91b36102c105820d04964444013804d296e37ec6be8639295e19843088dfd0e3a001aa57c02b107620fc872876126e6096c0e381bd295d52de205802b296e20ec41f90e50ec252cc931937304b6071c0de8d94a96f48dc9568e18a96b1ee46cd840b0056082c106867f0da2193ca19875d21ca3734125862d222252cc3058e0124c64a5c70d86e51c3952ce105820d04964444013804d1b02498c6be54af841608346c68d952222498c6c8543380564dcc920808d038e01640de94329b374d4c9ba93490f42015c02c876126e6071c0de8d9b286712f46aa534d8f721aec6a38d45241a102c9428d3b0c2a00bc95c8761107e4dc469e824d269a19846a0863908ea3534719851b24c94d3635d83b70b16)))) (q (q (ReplayFast.packedGroup 6 0x34dc106820b0496010c01391111b4e0514250844911421ee64da80b1126919762058da8846b092c021802682df0f0c1de820d041204c425e830c82d7082c1068925124e009a06ac42b23f5034e0b58d2101aa380c02e87e30f72351432e80d30b2e164426084c302de47846e9884b046a3d520b7c0d50cba034c0038447082d05ae003865d01aa034c31085970786082c1db8591041a05ac0b787b90fc6130426186cf24320b8c8888c05109621242508def23c2373a424cd4323c234f23f1c20b041a49f4888936e82df05ac32e80d501a6001c2cb83c304160edc2c8820d1a22128468e911105c605ba0b5c0070cba0354069859704161644106816b1a22347c4248d172222347401b844923f6130c697871d1a56186c20c87e3227a45b468c884b85264452002c449006e13844038809000a1d9c073484981aa165c2c884c1076e0f0c12982e3000e197406a921901a5105e310884882d7001c32e80d501a618840b5844708aa105c70588498d9e44d220bc5970b22466a0b5c7b90cba0354069816b1a860174105820d082e34ec888936f1a8202343ae90e523e2106220bc05d000e0f0c1db8253005e0b8c046875f1016212c90c8d4c82d7197406a80d3000e0f0c1db802b1092094c0ff82e302d637bc90c92cf1bf505ae20b8849076e0f0c12982e30f720354a63804f02d635fc015805d0469212632e80d501a6001c2cb83c3076e16442c58595130a0b8c93a92cf1091261620b802b0f72001c32e80d501a6082c1069111130a37bc60482931ba2016c046875d21ca106430d919898130834105824b040e2fcc5958935004e01341358d7f181205ec611498580561ee402e914d130926c66fd89b11abd261602e820d0416444401587b90cba0354069808d0eba439462782931309313e06a8a3b02a2165c2c8916d086217942608419136344546e74985a2da10c49418dce9303192c339484b8d86138220bc0070cba035420b80d2909348646e34417858a165c2c8816fa4321302069c20b040e08341048d491a4a3854703802b0f721154201805d1092212c1678dc3049644442468df716e226c44da80d3004e01346c2816f0eba022c0e381c9293d05be872874902de105a425cd491a4a385470387b91092017422a802b0416081c106884b1b86092c888848d1bee2dc462e89b5004e01341358d85196a05c40bd808b0fca105a425c05d08aa00ac11a484980ba1154015820b041a12846fb91111b8608d68f8937a81ab197406a8dae83ff11846f040d581aa001c1e183b70c4207fc33f86cf254a0a4c90641ff81aa352c003862101aa195c11a8447130a07fc11a8d2f1c02118470f42ed85da37d42308e1285db11942358df2846b07fc106820b081603541268027000e08d423d82ed10921b546a98ded1c4a075c90f875d2572439470f8e011b9a128402692a11b11212617687b9046a11ec0ff80d51092354c6f6884b0122075c6d6484b9c3e212c3618e3090971d748838e0109424e1c61382931b992126176823508f607fc106820b0816035412680270052001c4248d3f1a82351c925875d21ca471438e8d4e90930bb411a847b03fe001c31080d50cae21246f98de51c26492c3ae9107270e386c7aa484985da1ee411a847b03fe0834105840b01aa093401380290cae001c4248dfb1bc6212c361921f0eba441c627829313024b045214c4f9b7a4cb438e8dfc90930f0c1db84a11092388c3618c2705260b8c6e082cf18d92126250802910921b0c6f4924b0eba439493892a11b8e01346c34849800e18841e183b70ce60a4c1718c6d059e1c746dd870f1b910bb611a847b000e346c6918d2f0e1e1c74695423583fe001c11a8d111a4234a468e86c309420bb467942358b22165c26380d50f7208d41498dc4846b082406a81ff04160f0c1db82e3046a34dc42481c70375212e6f181d71be9212690f875d220e369c9c38da0846b1ee42c88597098e212469b82cf046921266898a4a8ceb16ec9d842358f723d546e38dbb1b1a36f436181cf09424cd490f41ff800e1884106820b0816035412680270b2e0f0c1db82070b220f048888477009e0b8c26386750f72212c6968d4b06ce07fc42281f9046a313c1678f551b8221246e38d750ebe1b0c4a5880b153e038c27041ff876e0f041b390a70b221654297819b03fe43aa627c2071676311456481711b06075c6bd4235876e0f041b38d3b1a6634fc0e9834315c507fe104810303fe081c0908a291426292c53383cf066616ec62782349b8b4c640908a389a970a5c8714d2d841a082c205824d004e013c23b91110cae34b414b93269a5b0824081865703fe0edc10383c106ce43ec0908a291426292c53383cf066616ec1198c4f8f1e1d3416382c91a75212e00380d5076e0f0c106820b22220b8c33a87b9109635142358d4722263542425c5910b2e131c106820b08160934013804f222200a41db83c110963d546c082cf189e445c1b38de50686291c689c12121d5313e6ca825b0eba441c9b491ed052e3792425d0eb08ee0834105840b049a009c02791110c42195c0908c4f1b8e0b3c96f884a989f11dc106820b08160934013804f2222188432b86c310960b3c6e689858daa19c2425ca530daa28cc1db83bd07820a5c1b383f7148e29241c18dec8ceb0834105840b049a009c02791110822) (q (ReplayFast.packedGroup 6 0x1dac84f827d021217ac0d287449a230bd452d4c098b7608ca444c45511112fe6307866091d3254c4748df297e738644118dd297e342641f84b2580fa4c622a3c5470342365a504c45322a126c63688db6930b165c2c884c6929f0bd451a48618b764fc484a912490974d4c417c82f06551f8e91888608f730bdc91488228e8f0744284914a8e13001c69b81370282355c0358d148d4f00f430f894f270d05ae2fa85f7004d034e0309180800f034c003816b0e8e1c243538e1505324a92353c16b0e121a9c87e8e1c8d4f034c0b5824d1a221c246f986131a8a001c3a3867f0786082c1db820d052a0a4417187e31eaa4c34883883b0d4e009c20585f51c061a84226863b0d76499a353cf551bca0edc10383c10082028c6c083670d4e0d0c59b80db148d1c26069816b049a34441e1820b076e081c1e0820d1a6e05143848299052a0a44171884b0816009c02080a30156029c1b38c4f130a117c3dc8d7d141627cc0b88a46930b37dc6e182cf0ed1212e4258df71b86381c2508037059e187c89d8449129f437420c484b8b2e16442c585950d962614425926322aa1fac31d875126a649d2425cdef1b7a18ec9a9861525e51c26069816b049a3444384884b129e2616229845f1bdd253e425870902d61d1c328828905de34dc0a286a301a609346888277129e37bc4d8863b00c638ca4a7c20d041605ac126894f004e1d1c88a8d37028a12840a988a0929f1c24365816b01a609346888d37028a0f0c1db804305c64ab44a7484b8e1205ac069824d1a221d1c32882891a6e05141e1820b076e0834205802700860b8c425894f24c61fac3a893531b41253e02182070f7228245f8484b8d96117c35987b917f11c26003816b01a609346888747254a445469b83c304160edc1068df709424ad4205802700860b8c6e182cf0e112126a6480268e8f034c0b5824d1a22082c10388490e8e0a54148884b129e34ec6a48d4d1a8234fc01e861508be48dc41d910704ba44ac19e8d330082065a4a7c0d302d6093468888490e8e0a4442583b707860b8c2cb859109820514148824d1a22165c10582070b220834104840b004e028c0558c4f098e04c41778d170ed2117c4a7484b9a8a37cc70c8e151eaa4d24231844d1c26380c8db8e1c8e8f2124069816b049a0f0c10583b7040e08343a3884b1a8a386470a86c123f6102c98c802705de010c1718f5526a62c945f9879d01b64d3a425c0d302d609342cb820b0b22083442580431309212e069816b10921d1c1268d1107860edc1de82e3181200a402091fb26320bbc188884b028a345c09087689a2f37dc6de8dfb245a20bc9a9484b9a92350422f884a9813165c1058591041a26160138947881613023a3c2c50e8e251c3f1474780861d1a4a3c24d1a221ee44a3845f1a92253e1678dc2928f093468887b90416083406a894f0816009c01480411096051416784a11b863fa4951484b840e34ec6a48d4d1a66187c365863924de48dc27a883b1a8e441c23e825d02f62ca2424c59701a605ac00385910c420a64325894709811f8e6a282cf1ea91ee64258d40800b1284002465d8daa19ca0b5c0d307860edc1de820d04121f8c171816b1092197418687b90261251e23f86768f7304cc3dc8c091a6d1ee668b89468cbb05ac00380d31b561f8c1db83c305c61ee44c2865c929f165c2c8858b0b2a350c1679274909305ac3dc83b707861f8c1718dab01a6001c4a789851091253e32e88499b460bdc6d9465d8b2e16442c58595097a350c93a8e07059e4d4c36587a10fd2498c6f78e111a221b444b3416b876e0f0c3f182e31b56034c00388490cba35ac90c894f059e344c9a987a10fd205ac93194ce82d7051431580451a22221c0b580b1084d344e6b382f51bad253e6dc82f51ab1197642483bd07860c2c1db87e305c6081c32e894311ca038c4ba465d9b5621240a283bd07860c2c3dc83b70fc60b8c069800704160834688894f0cba009c6898d17059e36f422f8dc29a2f29140518bec9a27165c2c88c049a23082c1068409008a009a4a7cdab109205141de83c306161ee41db87e305c6034c1058207041a19744a78026980b4864263494f9412313c0518bfc90930f0c3dc83b70fc60b8c6d580d3000e165c1058591041a350c69e8d310816131c4a78027008a350442492191fca35224a7cdab077a0f0c1858d3d1a6204fc17a8153111921266a0921908be35223dcc7b908560edc1e187e305c636ac0698007109247ec4c28c05129e114c2248df6929f0514103894f1412313c05193111b4d313e53d8a1301c6292a504c0ab014a282451d80e31465253e0a2820b041a253c0134c05828a082c1068045004e30144a7c94f1b420b3c0b580b1110d253e4a78c09859e3682602c447245d261600383b707861f8c17192189093212469e4927a5364dc2424c20b041a21246a0862b008a109c01384470c0a4b0c3508d4d0da2354a424c64308924b0c6a692191a921b2c95547b9876e0f0c3f182e31b56001c20485f50c061a8435d87b91a8234f422486432586353490c92ab1a911ee64248603076e0f0c3f182e3000e17d43508dab01a60ef49ef87b890970b3c6de47b98c0617d435084090856165c2c8820d041204c426086d11c02128422487b89093165c215916a8fc736ac106820b0496034c02180270cba) (ReplayFast.packedGroup 6 0x82c10687eb22223d5470c8dd30c2a23a23f5cdcf0fd6016c6af813b011a35ac549475180aa01f44184411865a35143a8841100aa20c603b88311ba510463a8832d1a8a10444a5cdd300b612f4418cd630276532c41844118ea2184c208832d1a8a1fac6b5894b00ae2a4c692c13b01192a4e3ad8761213e20fc9348d249297356c70c88e980b6219a3f5c08102de386409986390d82374c02d88e88ea30cb46a281090ea2252c099840b1a32012410387eb1076441c07e82c5104a3d524a5c4bd116304ec6b147519a8a102c68c8109008e0124309894b065a020410387510eba441c3f584bd1eaa209416293608ea3102c68c80470092184c4a5808d0ea212f43f5d2371c311d4602b8d62865b35140848d491162002c0258047009235640a386cb1ac212f46b38613129648dc6e38d87270638bc6f4918905de2a4c3f387eb0f6e1d8c3a8832d012209741f781c722052a4e91b92970fc238b46ce8a929297002c104883b107e43948838761083602340488059038e252c8d58d70929735b44a54d67841236f46be86151bf618e4330883f0ec2024412d81c71c113586365804b028e0124023840b1b62359c6de8d7d1abe185402b808d0eba1d84883883f04ba19841a386391bfa37fc6b08dfa9acf051c0248047081602046d882071aee055407e82c51b0a1d743b09107107e209491b8d75252e359a6c2c08d00ae355a6bbc2090fd61d8c046809100ae01640e391ab1aa935b60ba825c9acf371c6e58dc91ac319fc372862922cd35660a381091162011c0058d491a8a3564046809100b601640e38d771b1e06f40ea8dd49ab304244588049008e012c0088d491a8a1d8441f8d591ac21d8441f875d21ca102c6d88dcf1a4a35dc33f864f252e37743148ddf0dca182a6b0c761107e4dc26accdbd1b72184c365863d0cc122c66a2840b1a3235240848207041a03fc8bb82c5026622c441287a10ec202346a8c05b1b4522c68bb81331b62083410380ff05be0b142058d191b721b2c02d87b9011a371c3ad909f106222c26a4cd45081604240408db1005200c4017802d1a3244346a448b1897a22c26a4cdbd1afa18b46a082df04ea0d7c1554d45821236c48fd8d45005200c40178207041a03fc16f910d1b793516103820d1a8a352409980f89a933524a618e029a9335140a38d490eba48026a4c1471b62165c10385910b161654106910701fe0b1416f8825298649d26a2cdb10cfe3514024800b058a03c46a49107104a36826a4cd490fde48f46d44d49841a082402e805b00ae37446b083090261351602480470096081c10480fd026635143ae808d0122017402c81c72356364a6a2cdb1220e35146be94bf1b7a1aec30a825d0d420d1c3148dfc9a8b441c8728db10c26530c6bf8dbf252e0974706833d0c521bfc3728e0e93630b1407f48b1840e08346ac888985be03fa084c007021226c403a88891ace22c469e8dd11bb64b3c6e948b1800e26c403a88890212359c45880731a8a4dbc015802d1a8634d46a88d4d1a6647641ba86111a7e48cc6a74d45800e0154384808d0eb6427c93482f70c7a1c248a78e0a9163001c02a87091a92375c714802b2675222600389b100ea042438488891162381c6a48dd71a6f00ac8f048b1821226c46b68889116236c433f80070032006c38483b70b1634dc31d914f005635443268d6f033134de08489b11ada22244588db11c1e19346b78e109163001c039807500aa0bbc08c88b11c0e374469b92689163001c02a8709080622c46a48dd70056190c99248b1800e01543848081040e351469b92691a7a363c9ba86cb005636e452188b1143a2a0c04682ab09221d6c3af94af0f6e35dc1958159297134de00380550e121eac3b08d37011935166a28dd30056532c93448899112385422d8e029adb35b469bc02b1a6d35b63848007021226c403a8db10da238446c28d6d23c2375a6c2c63b08b61c248a74d838c2610626b7c67f0da21ae26b3cd6708b635b622a8e149acf381c2368e029a6335648fb8dc693634ad4084c709000e02046d883c3077a01f403b830b021245a41538151130a28d44d88a330632290a692cdd71bb648dc6e741098102001c03e8d83055601dc03d805500161c2469281091ace11b46b14109888e02046d88109245e254a084cd491b32375c6898e150056030c23581091c421d6ca57825b1b09349603b807b00fa01546988d491b32359c6eb8d131a4934c602a807d00f601dc69185970b2234c42634d239ac636546a28dd31b1a00ac06182f51a4534c600c8db10cfe18b400d864f0c1601dc03e80550d96365c6ad8d310c7a00ac0468761107e19846b786110dca35b26cbc07d1b1a1d6c84f92391b4536369208d369b07001c03b807d0e1202046c18d131b1a01dc21d8151147136362368d899ba60bd46b14d83877a001c03b83c300fa0c2c3848081296535ee22391089a8301246a0465d8c4219726a9c1df0169350631682df04e134ee0a580069a5f002c01f800682d7082c106816a9a5b082c10686030c0a009a695c5970b2244dc0034d298fca48ea115c22b24a905f630e834702f9349601592410186348e084875a9a430a749914d1f87860edc103820d01f203f402482e49a37113c2184d1984160834126807d004d345e30f803d0bd7456c89d42358416083411a4109848a))) (q (ReplayFast.packedGroup 6 0x368a20bcd2f0b2e082c2c8820d016221241de824d295224a46d182f51aad0cb61e18591077a16541048071013201bc0368097012a0c2c2968bfd2526151a06acd2f01aa0bb68bb800681ab0354697816f0b221654038806f013e0274035806d0a5a0bb48bb870885db0ef41e1830b041228d44f88a1f147e06842a340d582de0bb40038709077a01bc1e1806b06160cb406a80710b221654036852d0412344c20b85471472026c53f45479b1e0bd46aa44179b12114c2348e04865b01c42c8859500da14b41048a59146a297c511809b0a8e27d206ac2ed000e36c420b807101a90bb66979176846b187c196416f85da05bc6978071000e45dc0b782ed00e211f42058d2f1a3208341058027046a001c6d884251ad2111428e888b0b2e16440a584c7082e36ba445c0071a5e196c444814b1b4e36ac104888b015a117c48688cb033e362a445c3bd07860c2c497892908be3622444c0b7017207c415242ed82de34bc69582ed22ed1eb603487ac865b00f44f642ed8b2e16440a584c282df015468a4109807a187c89d40d58b2e164403584ca80ab36c40848055088e105c8fd81091b62165c2c880d5000e01dc5f984c681ab01542238db1084a042406a807712960bb206ac055088e36c408486490c42222c4c2405580aa03546d4405591360cb40848db1081634648fc8055116205bc0998d511b4e102c68c820d0416009c1258889006202343ad909f104612f453348899112373a458c40b065a3464458805b00ae356a458c3bd08160cb468c83c3061622c4106820b00aa009c1258e2b113604246d891f911d21b3c4d88d5f1b9e0bd44b7843724a237fa4d8c32d021236c412586490c42081c10680ff058a19c468b84370e0e372a444c207041a26c46dc4055913604246d891f908160cb468c8207041a015403b8bf3111223a25f9c6490c421b3c21d867091d322c453388e91be62fcc01894ca94cf081c1068dc71bf626c64d88d1691d3081c10686c313621ee46dc8d171b9d226e6d881090b2e164400388e900ee226c8b48c0491d30354003870900aa36c40848d43005602343ad909f256a01d46e8882311d2382a44dc32d01aa001c3848a6700aa006c6d881090c4202041e183bd1a3201ec03b931b061605449b7808d0eba34cc44d8d3d1a6a0dd469f489b841234446e78d8f1ab6100425080c311364db45154d119a460dd46c88d111aa934ce6d8829d254a2612691cde31aba34462508d1094cf015400d8e031a3201ec03b8d2281ab0cb4084820b040e0354015802d14ce4dbc93e8d3323ae4ccc6a38d3f032e0d943878d4e94cf36c4084832d01aa00bc018862114ce10a46de4a679b620cb4103820d1111035653380d49a630a4c6a048b1828e22c2533c32d14ce36c408486cf0c8a45dc6d8867f0856165c2c886b90242130a549c01b22dd299e2158db10212001c53388e98cfe1b3c32288e894cf0174384808d0eb644f484f8db1021218845338a930c96453c2f2863f1a9a4dec69882930ce61b547184a9388564dcc6b5937c94cf0174384808d0eb6427c00380751b66208c6d148e98b2e164447486b893db106486e913a91d304b4261483193da074c8de87a0865b0cb48fd81091062192c1968db10b2e16444748309098520c6418832d0016001c024804b1b6204241e18207077a373c6dc8dd100ba113c8fd864511d2374c1858121028e345c16280fc9063016c1968db1021220c48fd864511d20bbc5338e0f0f5b190c3d64a679b620cb4084883123f619140088621002619fc305800b000e011c02580290dca299c0a38daa94cf016c04691e10eba37bc6bf94c11c1920c60058007009620c422784611c0520c66f784551be50cb6005800702120cb4418894ba22636d2418c05b0c920124023804b0052004400580131b6218841768831129635d46c08147011a345c3ad82c5213e208c90c8d869297012c176805b009200a46d8894b0eba1d6c872909f1046299c0a38a9326d637047118d17058a4862549c0491b62179430f827d1b8e0bbc4744a679eaa4d04709494b811a48ec0a38e1291d319fc36786b89063016c6d88d7d1b7a37cc418814712a24d9c6fd8dfd0cfe182c3728dfe87830754879432d9b460cb408486490016001c0248047009603446d883c11296051c47482970cba387a4a5cdb10212002c00380d1008e01241968da30782012c014894b1a96299c0ea80910eba43948838a931bc64d046dd4a938016001c0258049005236c45498dbd252e372438e8dcc952736c44f6932d1b3d299e6fa8dc11bce27de30f938293db187c985495392a627dc0b98a0e92a705ec0ba89ec9297002c00380471ae523a66f98d811eaa37949778e128783192400586210b2e0edc2c883c1222611ec69388e9098e0d9c08190eb0242252c0a38e1c929708241038a131452299c2dd83cf04661e3c3c182170b4a29f2196c1090016001c025832d08c20bb48898e1c91d30a5c991483183aa20c46fa432d8016001c025810905da444c6ff4109810236c4084832d088e10944a98dae9063071c0e492be8fd7092c0248026865b0cb46d747518c5610460258428865b04246d88207041a0cb42088029005e03fc16f8f5488230cb46a2810908221d444a5840b0fd51d460848d45065a104420587510fd734640258df28ea3351419684110ea2) (q (ReplayFast.packedGroup 6 0x4c66035931101694c5603580b926230034098530b961a4a0c55952f389de1662975c5b9280a06a487952e3980630c49418b9aa5bf1f143c0519d8b8e12c48ce909aa5bb0e3457752d98f920dfa967c03f05c54b068499422a5030adc18590cb02061a8c9408c08a57f09b44f652bd87d20fd295cc06f23dd425684a93f8a5571a8c3e488730e654a5e130929725470ab48c482a4a52f098433286d50e061b944f6518980de4622949c06f257943d635182b707d643d2941c6a51fd24a0684a944ca4fb1a8c3995229856e0fac914527581ea0b8a857c53f215d49c60cf837ca4d3066c2585255a2ea0b92928d0bd077e0d9a924c5bb2249491e92393e521d60a14a2a80792491493e901852ca4970cd40ad8366a4830efc1b751fba8e247ea916c57d0e6948365d58fe9187d47ee90683211686487c8fd8c6aa4531acc87a521f87960f245a1520da41a0e041cd8b3107960fc43ec87831b9d4836193920d1c122e2c1e58d07125e1e0484994051a1e34f48568beaa41b04cc8a68b31184a48061e591fb925e1e0c3ec91f987160fc28fbce31213547c63a18f82a3b71a7451f42fd8f8a424c3e582fd0e6544468888216a3b3165c34351d58d5a0c36140830ca38f1e0469f51c581a246f26d4c3db1b520d9a8dec26105cd46760d68e30a3371cbca4c9199857e37f28c0cdf50a5945de2b2916f886e122a8b5c3df279545a602580f6a2cf1c7c85b9498a2b742dc0cc51559a7e34328a8c5a51bb145361ef82610d3a452e8be8a3f226f062c1b35135879624ba890d3f1173544462b987349b7736ec43c5103886e131287fc1b5087a14c2879d0950461439e1288dfaa1bb513487f8c08a15b06cc47450a7a7e22eaa7f4c5bb1bb93f9635186da8bcf06c42f34e3380d602e2705ce0b194d38c6095919c9c5f098415242fd875a0bf41bd4e2d825a471a715c20b066a42b2714c56503f504a629b81fa824704a40914e2584d6062c1b64e23854a01bc1564e219da251547b14e1f8b1e36da70ecb53125e326a70dc26b22f138661c58f829c2f4634005918a851301e41444e15830a06340134e13872a2fc46884e11872a2afa707d4a50961383633f82e49c1704145f54e0986360c9c6534d2d8ca20934465860b05760f1417580471a59381e58481a9156538161df83b506d1048e09180269c07060c0134e01866e1bba6ffc36906d60134138477d8efa1f724f5c9e713d6182a6fec4970d0d37ee19a80269bef0c845fb4df58b2613026f9c31b064230fa6f7c19b04ee0dfa6f6c07521f937a603a91ee9bcf08941118047231537961d28261054d378e894918d2179378606290bc9bbf0cdc1e24ddd820a08ca6edc1a9045937665c1892f1a01375e2f985ef0e0d375619b836e9ba736a41b74dd1878a430c15d860a928f10344a34dc387b6370a6e7cc25125e2cc26e6c31b1805372e03782849b93066c1be4dc7864e0c8463c4dc584d60b9a6e1c2e51b830d4c1e24dbf87b60c6c1938dbd194e09843584dbd864e30c26ddc7df07e136e61308a3f06cd36de15d86869b6735641388043092536a61df82ea9b4f1aac357860a9b470f741114da184c20ab26cfc5c3098d1ac615b82e48d5b1ab4358860a9b3b34ac9ea4d9980724d9a6cbc46d2685201e22488069163113445843c188ca0f02504c13f14112fe631e8bf89b2b016c6ec4d9388b2385a1a5c3cd0695364601e92e29b1f18ec98a4d8d85264c726c4c45f22a9361e22f8fe49b0b18bc2104a5f8b62297a6c0c31b26b107fe01781fe9a37017468d4d7f823251ea12dc02d04b535f61ee93cc9aef0f3c9d54d7587b64f1a6b8c03926d135be01a92709ad700f496e4d6980764baa57bc55715ed359e03091d49a930f446a44d65807a4cba6b1c64d1add3586034937c837b01ec0de426f8c6209ba6afc03b252d35761f0938c9ab7013c9aa4d3580f64d12354c6bd0c7e0be433e86a891d3171c69a489b8c5a23a21acc35911351fae31787ea9ab3014496c4d5787b250fa6aac5ad28f1354603e90a69a9f0fa4a464d4d8502432a6a5c59f09a617426a4c5a72961351e2d383f1217e52c26a2d109084a0b8a6a1c225294e03ea69fc5a5290134f62dd8d3ba1261cd2497c5a7125d34d61f5812f048134ce2d985ce9a5f0f849f74d2b81e6511a691c8290b9d346689082309a270eec1d882e49a2316e40d08230980b16d42e8911f10521a8c84b90f1020608ca427c73d109d2fce2e38a7f823e426a533d11b0e69297e29c90ae947f0efc1d9826105c927b61ed93a706d126c65b280db199d25be03a918892971d64119492f81b6085a486c54d19a123a602482df04e9232e31491c2916300c4309863b1162023c3ae875b21ca44f420d853d086522c631d80310c2615542a4928108350a3614684b08127011c10d809323b5226e0ae935e9117016c9344849a20e494a3f5c04f08510706036815b03be07022a3c20b041a1faa20bc51b0e090356927827c80ab015406a8d1482df0e7415140d581aa05bc196c06b1a7505be6d8816f065a105c03892b4882f111c6978597041616442c5820d000e10942ed84170816346401384c71b56369c1de83c30616117c22e8e211aca375436782f512f613644c144179b4e36b42258da8865b0354697816f0b2e082c2c8820d065a105c4248d57077a0934a54896f05ea) (ReplayFast.packedGroup 6 0x2d0c06d8c6a8d0b452c6aa40cb81961a121a9c353072e17b2684c5551a11464e06c9192a52f19bc36f44ab89564a5a285c8190a154dce2758598895752ec25551f78b8e42dc8fb44ab89564a5a985d4a9179912ae25585ad296e1cf485494c7261653243529372a99352dc39e8beb1c1619d2a63c4ab0b5a42a49a754c58f22530e3bd81d8a77b131c2628497277953066718ce70a7f16dca02853f09ca52fe0d19402a97712ac1ee92bca9732ed49248adca96f08f4a5ac0bf0bd952ce24c84ca9be752bc7f445ed9be617b464754b182d25182a57c795075d37fe1b4862d1bfd52a60828674a93f0c5c5a945ed86360c5c62c427b90ee1e54688427984f609e42f6538b80e606ea9b8c06b016912ae2559297847a4a5c18b823d1be6316294bcdf3191d483624f8d64a14f0fa484d44ab87a64af42558317214d45469c38beaa14f12ac6508b531a7e1e048499079a7e22ed2286c4e50a7a06a428644ab847a12aa711cd3f0eae21da70cc31f062e31e2255d20d0f2a21dc853435398060c5c5fb423d847a12ac6aa835307b616b43978e118d3a1d0a6f0c0ed1c46009a255c23d22960f6c708826109561ac438e86970d3a1bf437d83531c3226ac4d38cdd19d6182c26b8281054a191c83c44ab847a452c6f08e09095545362bc880f09fd12ae1a98cdd1bc233ac26b84ab15de0e347ba4de1847a452c6f08e110d3a08f4a0a838b252e3e026f0c23d1bc2452e1b194609bc31a746f044aba8e208f61a9823d0d3a4534a54823d1c220f6c15b826105c64e2c34e914b095645443c2877b293e0e041938b0d1a1a4dc42aa81d9033e43b45f5549f84c235d41b68335293d37266e484b0a9534e2c11e869d1c114e2e11e869d0d120d4c2558aef19ba33ac2d380db09ae52a4647938b0f021e1c84b8803095a15ec8769125179952a61a98cdd0b4e12aca54938ba7164db2a54c23d0d3a0d4c9c38ceaa93f011c0c8514b86a608f434e914b229b2db41938b8aa29708f4344869d0de20d4c255914d0716452a8a6caef19c64e2c66e8ceb0aaa16949b680db09ae1e1c3c28803102212b42bf84fea2230f2c1f887d70fb2424c3c19110847b0f6c70882610d6208f26f0c3db1c22098435882e5077637826dfd2c10fad08f611e8dbf070212ac8a5831b16a5452e1e59151217f42fc1f84dbf847a04cc708914b1b7d08f609983530956384413083db15de2db4671938b19ba323c2aa85a526da1e143bd831f19d646f48a582e522fa0e041dd800b03b2066c0cf823d1799452e13083db23b646f41b3804722f912ae708826106a604cc8fd839b1356269c5b6949f1aea0db48a68cdd066e05a467584d70b4e036c9b68ce30f0e200c8a586890d3e1a5c255860b0826335405986670559527e1a991fb22961a7438e8ceb19ba135c7d9547989ca34662dc8d18a2973844099839b04c20f6c8a5538b95de50cc5b65341a7160772779c5a51de545461e59151268150fe8c6800b22f136f66de8c14a78f16b4a3083630e5d38461a98e11278e0e92a19c17319c54fbe0d89272a7ab1c5427b8718a75b03449d653418796376410a892f02e62bfa971c5a507963bce0b982149c2304cc9719341278e3bcc1a98c151c2239140a38f749de70adc77993cd80d601bc18553cb8d6e47bc1855341a5c60fac9a093c786a647ec60a53b19a7a1e021abc3bf06ae0b929d5ce1118294c2e9858adca5c70d4c6e6cdcd18290d4e1ed8353072e4b8c1fa53a7952643ea971c39707b60ee41dd93cb017d0d4e971839906a643b49a0538d87b6370c172858b06c21cba1a9cc0306a61cf4968435386a64b8a9c3d2c10f010d4e1cc83db07f60fa49a042db87b60d4c16d538388524d4402582e2a5c7431c971537d87b609ac967537b802600940c85373871a3e048e58f7c87f30fa41fc5371971605cc686536f8ca21ae2971c3db257a4b8a9b4c3db0dfa1a7c39452e3973604cc6018fe90b761e5443b92e3127624fc1ed873d0d3a0fdca0a872928ae0eec37d86fd0b0a162417282e90e7209ac351917926d14db606d8212a6d31b6434394330c154d9e07680cea6c31acc18753599c6249ca9aac43909894d3e5da886115b94d2634a8dfd9bfa182a9a2c13f1ee943ce2dd90f328994d0e725813b1da93bce1ed9323210602d274dcef302763a6a9a0cb9b10c22afa16dc2db07894cee07c82e2a66b12c4039909aa65f0f6c0c680f5043d4c9e05a93230082087a11ec209047a08e2991c03f01694c767188238a5a30c7c61852558cca182a928d129231a0ba2926c4372313170c2604ecd877e0b8a6f0d31d04c249541ed83f5191e3784156864b21f601d403c8239179a04146f1ce3d028e3b526f0c3db07ea4c741309255191e269c4d5813300de46245778de1179a378c082819f1d9a492c0dd4de1a5a2494413083db249649342e28de12135494613083db008200fc9284de1a94a45d46f05189a4aa01bc8c4931d07b60fd46478133014e4c8c5e68de3020a3b7292ac3db07ea323c98e8261054a0a8c099925515de0e347b1831f05ea0bdc6758ed11efa1b3c337806b237a4c9601f80b6a4ab0f6c1fa8c8f263a098415282a3135604cc053809b26462f346f181051d9e3b4418f82f706ea33ac76c8ecd0d9e492c92a5323934e26ac8ce531d87b60fd460a51818b86460298dc8712809))))) (q (q (q (ReplayFast.packedGroup 6 0x4a0413b83330fef0e1c9e193f083f304cc1ea939f07ce0adc11e873d2556264c5e08ccd0b764a0486e92eb0f021fdc3fe867527e2332408188770b8643c43ca82312492066c5728cbf0b4e036c26b936d02d2547c0fc90c0aa3f1a2434f872323860154238c4ad09d212542cc41f9997e0e742e1898f13260f541f382b70d62347c1328291078a53240fc86ed0dd614dc2b28535198a32e4215865f082611c2955c3cf22aa4aaa86ed09721264372955c3cf17ba0ccc1c3892f0f02424c3e2873306f61a8c13b90ca86f3035c1ea8279047a51641bc8b61154a0e4c19988e9025e066c87892ab06f90de613c80d707aa516410483e7056e08f41e2833106f22b9465f838d0b4e547c3c0950926d9547e3e2915186fa38660cd88e886f3035c13c83d504120f9c15b83c5066251641e7838706f224bc70c8aff01a205c46bb82e30ae6094c39a90cd06910de606b827907aa08241f382b7078a0cc43c08387079e08041f383789bb30e141a4427981ae09e411e8dd916c22d4c59092831fd22e2c84b87950d3a1f5c43b915116da54761e39502a2a316ec39e87390d461b726ecc2791bb22ed411e8c831a7a1e04a8f4dd9a95209e411e8bc1079e37645e695030fb21e0ca8e4dd984f208f45e083cf01ae0f8c8a8869d0e7a1ca43788be31bb20ccc1c394daa2a309e48a88279047a2f04a8ed4f517c537661e794f51bb109e613c823d2a3a54845b083cb07160fc43ec8783125e32faa90c3c706362d4c1c183f10fb21e0ca8fd4f51941547611e8b6d191e32c410083cf06660e1c17e87812a3753d46715519886e1242a8bc69d05c954560ba8b82a19f0e3c85f8d769c3b092c12682a49b93382418f8cea84f308f413c8b31181a300c10083cf06660e1c17e87811b9d09e606b83d5047a3afc13c8c831c3a1cf46e44e1d847a2b945b083d51e521a743948cc50326524c0b98e1c9e53320c6e4c31f199909e606b823d04f20ccc1ea83e916a63afc1c385c71b921cf45c590cf2845372655283d51b921a743948b830326524c0ba8e1d8aaa452c79493ed0ae137265a9831f171509e606b83870b8e0f3c1f482791c3a1e0419987c51b9109e61e78201060a1cf413c54db82f6536a13cc31f04f2341aa89c19302e63bea862c03f01f13afe1f490c48de7068ca80430587d20ad61ea83fa81af0ad45a180d718b208f462683cf060a1bcc1f84e378fae388e849940481af0ad411e8c4d16860f3c06b83e71c6e45545d542b59d7e388c15a5511a7e22c82711cebf1c6e0c84711550982e63312a82c0b303f10c36372870310aa0c32711cbcd1c464fc2a65c3a123e1527e0bd8e9ea7db19bc37053bf87220e4c5774ebf81ae08f41f38ebf16c20f348aa90ed164145561c38333040616ec9f88675287621cc08182af0f924fb41854ebf81ae3afc876873d064a532c3c09154a6c30f641fa52bd8dee2e0a8a5c6e50e053afe9d980d69d771bdc6154def91d237bc9b04e37a1da035a70cc92f042205c457f42cba1ae084206bc0d705962d0c5d58c3f047a31341e78fe90f1e1e0c4978c6a859717b4a4f81331c3203f48a580d704020f4418b8c031c3a1e045da9097047a320c1998c09027652e41ce87cb05960b1c1c38ebf1c6e3aec34c80a704e938661928e19194d257e0bd86f58dee0d32379c7d90f06541215ac32116d9035e06b85ec856714f49df40d787b20fa411e950916862fdc6268c3f04020f3c06b873d07ee31ac1c08279925e1e040e6c33305f9035e61f8b43047a31341e7820112c6257c63c92bd07020e7456781710666508c4388873039a1e0c3a687c90de61bd410882b3056a0dec1be80d7033a09e2a87c6e529261c0aa84d5092a1b0fa4427550b839a508a3e6c7bf0f99542618b8325194d4af61ec92bcaa0f1e241085505a9ea31c2a61d4c30f09540e1c883f0860b0e0c62c40cb860a032a1bcc7c50f960abc474812f03360c2c13b8378aa034614a0254ff858e0ebaa7ec65b01020dec13b82a6a9f718b40218272a9f3189c17354f5879e16940bd8214839b0ccc43888730f7a1f243a9834d06fa073438b54f1855e0ba2a70c78304294f9e0d485b906fa4f9c11854dba1ae0d32983c2e905ca4b460249306a38f4b4460143538092011c1b3423d86a643b48e394e129e251840b4823d29b653d419094cca9eb4b745e68ce329ea49242aa94c4a9ef492458654f5979a067c57754f1a38e08f4a66832129e153ce69e87d6a9e353c4a70c353047a47eca708397279547ee1f3884ea38f51c48e391fb29e32f34a788b6ca38f08f4a3883df06a651645fb91c7166153c62dd823d18b21cd4711ce2319c553be0e281f4a9db171c85b54eb80160642a74c015001603ea89bc267226d539e2dd8230a38f2e6c6158d3d238d539633184390919538ea71855d0aaa33daa71cb050aa22be296ec38b25b944e68d59138a1330fc484c9248a9c30d4c1e99170a9bf377c30554dd886e493e2e1924ea6c304bc9b04dc79b8e31641928ceaa9b72bbc1908acea9b3068c0cf8be6a9af09dca6ac6a302060c3aa28d451061d534e6dd8736a9a30af4a2454cfa7ce0de2a66cacf10c22eaaa65cd3d17d5532635a86b70c15531e437830ea977464c03c830aa96f011c024836ca7972fdc1928c30a3274f2c18844ab8b1212646a14353895608f41a9514ba326) (q (ReplayFast.packedGroup 6 0x2e3c18a8b8ca99f164c2654b038a9a2c0aa4ed49d14692fb6190831b17d9532e32d86daa97319bc88c54b58a82155c60e549d862a28ca925c26124954eb608f948e86930f3c10087830f7a1d3410c93ad0691465630385f50dfd4486056815485fb0bf4606912107ae0bf406b9195296a29028cad49d22420f5c17e919514fe4e7c5cd947317ed52d6079821f21d20eec17182e9009a4f42890c2fd181a0bf459883cf232a29fc70782fd173616ec19994b5017e4f141c08c03269e4482a5ad19514fe0bf45cd85bb079e383c5fb943b05620f649cf8c02a93b0bf46185473a7de300aa10d4930d71465617e9194a813067ca04519581ae2902688d1430c8a4652548c6f72a610c466e383331e521f1a0d0c5490342531468842fd817e0e041ce8a9114fe0bf4188534fa87621cc3e482f09c171bdc5f142fd817e0e041ce8a9114fe382c17e8d55282a4f04a2042fd94fe0e7470782fd28424d3c1f382551b922a92a10c5bb06660e741c08255154a0f3ca11943b0cea21cc17d87c906f50bf61ec833314fe383c1ce838116422acc1e79473212e424c17e87cb29721ccc15783e7284129fe2e383e914fd2a4606b8a6d152a280c19986f31522170ca4e8255145d52761f484b121da066c530837d2306508aa39c7810f7651caa3bc5a71aed51ce1e781711aee0d342cd86f10e555026a679248a7df1a942dd820306663ca44388738a7c30ccc794515b840e16b48ad4831806220c29e5c08f0f3644ea549d52d1526182a988c06b262202da9c5d2712715381ea6c8e06a74330341c18c14a4eb098c93a539981ea061c10f535f808602d2938c01d002e04c2549ca93004204c2916c4bd0911475615282a3016619c20b0c161238f1bac19d5159825a0c3a70cc3cf0b4a4e62707c20104062c82704d4231b7b4e8438c47af8b8a383a06bc7af01ae36f23d7c7af01ae4f148e34dc9879e455269cc07921f124660c09460903f05c4a8a47af81ae4f2a3c9d0ed17551dc630086a081af035c11e8771064e33341e395030fae424c3e293f1103e38645f547719c12035a1d6c3c706990c36849922d05f90afe220807e8293187489d40d781ae0afc0a4823d061a505434e81330d6632c462c83cd1aaa1bc4a928333075a2f3410189190e9a1ef41a543ad87ca16b41f590d1294e350c8c5949c861b505434e85ec839b424c91681cc85af13a42cc42819c624fbc013419d82ea51da0a4c0d7047a0f5ca9c94150d121a749df830d253a0e040ce8bc115ca32fc62685bb2492067c06e878f0f261e443ca87af0ee21f2443b837d06fe1ce41d683a904ee1a8c16b830f04a6040ca8f814909a2546c36f419d81ae0f5ca9c8d55282a18a4344869d277e0c3494e8381040e0f9c86186930de216b411e819d04060ccc12a88d7159e0f3448c87af0f7a1d341a682af02d20f1411386e90c161ab43328281281124662dd88710f1e1f1c39c8c0929ae0dea12ad2712491081618782970dbd067610390c3282a1a4c6aa8629123e2acc0ce82af078a1ba48ea860a833b505434e8bab079a2f7406e83331aaa1bc4099819d0f7a37220cecbab079a0ccc48e891905de21c43e3837d06f601940ce827722b21f2c2be82050e721a8c320830f04fa1e9c3a4802904aa51cc8c58d38a2b32eac1e686f10f7637261a6817517c50c3611e8dc922b20ccc9af830ca77f0e74a0d430d84060c3456e8acf1e521e3a9afc1c7061a49c63c887c91b8d45665da831717553ca615883cd0e993a6e4308bc09b8f0ccc1c29270861b3fa4a5c42bf81ae08f46aa86f1061a0afc6588ceb179a16ec9418c8f1b8e549419993e10cea4fc4a97810310e633543e480b306f63a6c13b86e510aa0c3a6e3c23d19624efca6547fd8206131215fc0d7282a35541f2823d057e1a5c3fe93951b8d1ff6314820707ce0adc86187fd078a1ba430582812992432a6e3c23d1e520e1c11e8e0b063e4d3a15fcd55282a0f942d68dc707ce0afa188cbc110c22b9215fc23d026618a410386a10cfe0afc8ac831106b24d7c113800f23154fa61e691549c1733345f58b0d29ee0ccc0cf93e89b8f35543788dc7073a52d26e3cdc71c164d3c1c3928317562acc1e6950a84f709eca02553d870a0d32a57c00d003a06526e3c23d199a0ccc6e34e0b847a372662683171905371e11e8c79194e382c6668beb079a0ac46048203295d0c3606b8d552a72371c6e483eb056e0c347ed4dc99b92323aa9dd461294e06526e3c0d71b8e54e61eb92a8a9570ccc1f894ab06f51ff63fe953787c60f12a9ac62f0dfd53c606894f0a4ab19ac92a5531879e54c2a99c65f1f5154c6a6d94f4aa5f197c675552d803e0064098552b870a0df2a8fc081010e0a9ca8dc66f1971373e0b883cf04021f341a44279a1ae35da0fcc6ed09d60cea06bc279047a07e45988c0d079e035c60a8dcf0f061f64a8140d7a1da2e6c06b823d181a2cc41e782b707ce373c86e8780aa231a74983872883f308f40fc951f2a4a546ca888b61178254a61e59526aa230f1c1f887d70fb2424c3c19511212624bc9f88bdcaa3708f46588b6d179a4fc443887832a35549ea7983f0aa4b0e1c1c58cb0a4bf161492f552389da1bbaa90cea7028a3dd2a8fd0ed04f14aae19c83c48ffb181c012833a86f3007400780f883f309e406b823d07ce0de40fc8b611642) (ReplayFast.packedGroup 6 0xf4c9a88493238251648754d7d8b92196433786db096a12ec21b8dd308161a2402a810307be569c391871d0926462c979853723820e6cabf8d7d06d65584aa69557173e4fae2da9485233f16842cf859d16f12e7e5cf8a269ba71a2402a8267055a0a9caaa804f07be1c8c38e92f306dd36ce0288dd2914b15042a68be08cb3229432c8db30d3a1b6c1ed869d230e1cbc37d86fd0cc60d5c8cf917907b60ba498183bb07860aec6e894ed1525467e1ed91870e5e0d5c37d86fd0b92081c214848b1b4642a41b2856b05ca170c1dd919e86af0f6c1ab52f78b3e48fe2ce89c4a33f251c6e848a58cb236cc8c388a5091a0f7cad3872f0dfa10a2452c659247e36cc36a86630cd21cf48cf9557230e10a4245853725ee040c1ef872f27d6563c8cc95b32932220c45288a10b66168ca4255b3913a56be2cf9496a7d704bcac7523f87ba19646d99187231608924eac5410a9a275232cc6592b5e286634e86da8cb336ccacf80110016004cad7848d0096013c028873d0cb20db438e86da8cb30e041ef84910a6e040c36d95570e3a0dbc19883b9077e0cdc1d2949b0aca1c1432c8285025e28642d085b30b9e20a441590dd0f0648fa50cca0727d62862ad7cdb3230e1b5433195af233256b2ad8c5cf105220ac84b8783181248faad7d1872b22171c84095ad8022004cad5c3df2b4b5264397559fa30e06346d151eda80a2cba6ffc3bb096136ce39e8db32b4a567c21b84bb096a0f7c8f686db0d121a7434c87230e3a015413892f31bfe10a41b781ef092547b636a847b23da01dc8bc800707be102cad59557293a1da49819250ab5745e409781252b56559cac755ab8bce08dc8614db3ab4a10dc03b800f031636cc1cc908f03e60fa40e24db3ab4a062cacf8437097612d408183df2b561b6c344869d0d321c8c38e805501fa4bcc1b78db30a6e2fb409795571465546e2d0859d142d28ce51d8a33146e167ca8d55abab4a062c0078437087201dc20586d508f607f40fa81c5025e08dc5f695a9802209ac9c682bb29324ea2979c33525e5569625d84b5086e111c2e491c1160639347d381472b4a090cad155a78d3210a2121d1ed048600c47c455a59c9a3e9c0a383df1b5a111c007802904861b6c24987230e3a013c02892f306dd090e35d86d523da3edc7c4849f0c2e090a979c33725e5567ea3885c92382567aad0c3dd21ce0dac1b4824b1c29567eacf95a12b471b6c8868492ab4310dc25d84b50daa0f74a3685ad030a368aacfc5c9238206341ee959f0db6124c3a8821eab3f003c1ee8437097612d436a946d840e56742d6946d0e5d567610385ad0b310aa6125824d0551566e449839510f548feacd8a20851b195491f828caaff092cabf559b940e3524515559981fa39347d38eaf1f6a555c2368c4eab2f38844468315110d3886190831b12850d4e1a980fe9723155c6694987874a20d45c88e451efa261c71052fd866a4bf25ffcfb91f4e3edc7b48f8905ee127c5ff5595827604fc72555938e1a3dd2aa3c5d31052425c08195470b6a08caac8c00d001604c2ac7c2e717d9563626a8cce9ba30f6c6e84aa3ab1a15642a58aa2ab1b156c54f558b9c9a3e247b48fa71f7220d423082f7175d56260fe81fb03060712ac3c783042d56162ab85410a9a33d29ebc55727ad560e05881549c07011c701558195ee3ef2abfc24d054555f68e081570ea21232abdc7831a915516337954521d612429d4c3db2751481690284c0aaf3057c91555778082380c05d5575866a0dbaab7cfa71f323e2472684612add55ce020836e8823055c208848aaae33ee47b492c31f3155be018914e97230e2c5c848079f4e3e247b48f991d5e01a44034b8d971a2e42ab6d50b1f6e0b447ab54d7906a535aa98d531121955ae1ed91bd04c21ac4a1f5531aa6238f62a68a3c9c6b38f409c8e351d592c0e2ad8b029c6b04d47254139827204f471a556980e2010c05c478d8f1a08c271eced51d3a050c71e548381fa449ca4e87689c6716d4a41823092e71b543248677088e11ec76b8fb71d5e25cc7c44b038a822c0a6e0c0431c650d6e1ad8dc0aacf07d41af81faaacb0e2c55d55638ab622fa6accd5926be124aab0c18b030638c2aafc4db099a28eaaaec55b0aae2af26e9c3db0096013c6e9555b874a36a25d6cb9f175955667d48f750e1a3ebaaabd5571d5a05047255557828a051c71a555587360a542b58492aaa70efc1da836eaaa328fc1cd8d74aa9f15042a68ce0aa9b060c0c58e2ca48345f417382e5008e4902290c5212455552e0d985650a591da67db8eaf1f4e3e241698768a95b296c18a8a4c97df2fbc18a94ac97df155c5254bed97da2fba6fdd0c31bf60f12717c39b1c5d3dae17c82f51ed554c618d854d18015276545843717f715342ab8a7c975b2e8c5d68317144d2fbe5fd953117dd3fde17c82f51fed2fb65f6949caa9319a42144ab18ab615345585547943e2e4418d8b8ea9af535c5c855458cde0a9c9a88492973f55145cf831b1441551618a83211445252e2da894aaa87153451654d98ab65362aa0cbf1046540467f582f7202154fe26d84d5192524362ab890c9833135460c5531862e28daa97c54d149d547e2a68bd8aa3720d41908a1eaa2b03cc0ab550b9c9a3e247db8f571f4e118424f8234a9ef161c0b354d98a9a2bb2a6bc835171b))) (q (ReplayFast.packedGroup 6 0x8cc09f85d0895709446ac42c1860612ac5ff84ab05821b4c36889730606567c34382ad2b3227562d6946106ca54c2255c2c10d661b4c36889730d760cf424890eb05562fe2160c2c106062c0c262949d087e10dc71a80fd07ba12aa343cfb51c9a3b5c7c48467027628e2160c97306061aec2628dd5058112ae92f8225098a12aca74860f9b3e1112160ca5712e60c0c7da8e4d1dae3ddc7d3846d027a566c1608a71072a27ea160ced71c9a015c7d38fb5098a102c92f93550876124c160871d13a90b067dc83df2a623edca4c860f092e1a1c6cb82c11d5e2a2c8b44a37946e0e544f84a57860613144b986bb0daa192452b8dd587de0f4c1fa92f32315295e262840b24be0f7c76b8a7d1eee3ee417c959b233627d41ca8a569ab30efc19b8dfc94fb56546f14973860625cc53e92570e7a1acc36986d107be54c49e383610dfa1bec9d395ce94fb25cc35986d30da20c0c35d833d14fa0fbc1cc839727ca2fe4aae8fa71f6a3b5c7b4813f25c12fe621b843b1ab22c0c5fc4a7d92e612cc25c86ab0d5e1acc36986d107be28cc9e380fd2b32555ca4e4a33886e124c70d80fd2a8a4d44ac749738606131435d897307de0e641cb90e3260a10dc581918a92e725cc36a840b06061c744ea8a33073629f45ffd5b92686551a53ecfb51f4e3934236814714f928cea288bec93ab4d546ea8492930b167c2ce8c2292e725cc18186db07be4f1c88c948292e70c0c36d847724820d8c4b985851b46520a4b9c6db08ee19a4337830326aa10dc4c284c70b12125c5ff8a3313aa38ec4b9524186064904ad3c5852a61490626385892a6109b6a4c83db100e27b41b5826d2481398672f844d1cc1401e7ff844f200d36ce6d98422a693182c15d93489dc70bdc771556b8d3a0f6c32484c7100e162424b8bfe9bab0f7cad393510022013c6ea949aaa630f7c3974a6794ce17429d3c6db24b61abc35593a6a8db12642615241866e369a8cec18903f92ffe1ef8bfe9c370f7cad2802328d92ffe8b3872e9527007400780fa9467131c262849709321924ad680fa8cb3129475643038e7a0c0c32c86d314661b441ed8807097e1aac35784bd096e1acc35195a517fe1bf437d916704122a4a5ffcda113da467c9a8848d1832447a403c24b2b95196651983db060612fc35586af097a1acc36986d102061aec9e3917d091a467c403956b2a6250fcaab810317fe551c32c480787b617249e38885077604ac258880703d215c2442c3db05ca386c174480784120f6c9e3938d2186459c920826b04c20b64aab8807110a4672920c3db2481201e13082d923de555c403517d88120f6c9a882e522fa0eec02795a8aba316b43974a338e7a28cc18186b30da64ddc1558becab4b56742d6840f2b4928ce39e8303097a1acc36986d10d7617241ef93c701fa4ddcaab95cf26a21234519839b0ae2201eaa38806ab9f03f4153958e94032804a8c95478aae156c4fd54b988ce40a2982d55d2315351e1e88d4691332284266889886071cf41814a8b9c2a088a32cd4b91f4d15a6aaf95b486072a2c34e865902060c0ca38919f0ad255ac9828bff2a6314dca5c9546a60b0f6c09382b7260a4c0a5ffc3db24a25644039956722f915a62e4830328e22a2c34e83db0cb204945ff8569291a0eec174930585ca012407c4bff95161a7436d85c90cb22a2c18193050d3a446409794552a622ffaae6c3db04d638941ab8366ab931c0c29a55bd81a247d61e5821686072a2c2e4869d0cb215c4ae495bd060655ac36d85c90ae247d47d381272a610c0e34e83db0b5a51849e3872f06ca0b9415b8303054654c47d355c995161a7410485c7024a04acae483db0b5a518439790b71c2a0d94ae5c24f05c9572632c95bd23ea1b6aae1c3cb217e085a8fac5c90ae244647258fa71f0e2fec1e0955723ea3c02adec5c90ae21b6c88c95b91c9a051caa655b9aabe2feaadbc59f0b3a3362ad8c59f0b3a326244ac8950a96228a5fccfa71c9a3ed42368bf8a97356f4a5c554d9f1239347db8461093e29eaa5cd5c3099a20d45144b9f8d120152545c5c90cb252e4adb930528e21cf41cd957f01fa467c0819557173e56c429b8a8b03fa1034aa655b18b6656c25cfcb9f106a2fbe5f7890ca60b0e6cabf85c7128e56e498281f3036615a297ec4eb25f9571e18d8c38ab8b571459c831b1669571619083171691570e41a8a2aab83155c5b855bf8aae2d2aadec4db09aa20d45e84a8ba93a462454555bb8b3e16745424a339c7a040c51955b98b8e251cab04df59bea14d2763c2d1059e3b1aaafc4db09aa15346764c19aabe306451c559fa21210843a5862f06d952e632c95b70b9215c41ef94b92b3d56deadb8659020603f4aab8bfb0e7a28ce5f6812f146556de1ee94b98b5a379a762d4b9221e1b6a71dce3b1cfe05047624e3b828e051471d55b58b66174253eca7d14f6168ca4b55b38b3a525aacfc0fd2b3e555c5fd559fab3203f436a94b90ed15556a568a72a9db135426d948599da153c579518b9f4e39347dc8f69028e016c8a9c2f70c82454a6bed0d1294e462a32cc6590cde28646be5305aac207f25fccfb51c9a3edc7b48f570c1e2fe40179304900b20143ee4d7d8cb219bc6be84910a6e123436d95a72b3e374e8cf94969afb196433785c91ba635f2979c3e721d5374e1cb82ad0556) (q (ReplayFast.packedGroup 6 0x1b4c9bb8de48adf1724121826d02c61cf41ad8e1b0ade048408f8157020603441c083a50d3a55148cf86db1d8a0a5cac594d92b862a8a2b7c3a50d3a09842b8866f0db64ddc153435b84861c7c39e856f048609b40aa810302ae03440b183a506b619bca6c8ab1233e302455189350f1d15be2e4873d04da058c1d2835b0daa0a74337866b0ae21084ab6435b8e7a090c0aa812107da04540ab835b0db61abc35592b117190d6e39e816304da0e9412185c902aa04841f683df022a055c34486930d321a0402a80ff1bbe430c1ad8013009646ac30582a729ca195c32a94a10b9215bcac0476984164aaa33dd5870f1d0b66246857082c7090c16c951505b2058c3698da104da19ec0b1919f0d4613ba38fc11f02a919ee29b955d2a322c0a0b1c24305b2545416c83db04da1a7436d88070c6a058c33291db1aea098437d836726f64d220b1c2d904861a7436d863504da055c078842907b6201c3b4811b0cf614dc581916f02c519ee12182d90e7a1da4090826d233e047c08182c502661aec4c341638a6e19dc57b85fd0c92191c2e1918127ee058c29546358c464afa16cc26d04860b6435186d10d5e1aac1ef863502aa12dc25f95a52afe24dcab1859d09dd18d616c86d10d561abc36982431c360454065863502ad13be2d9911d0b9d12ee28e8a5688231c7c07f42d984860b64208840b02ae055408d8115096a12ec1ef867b0b5a529ca30959d15165244ad08931030a1b9c27785f72afe1c748b786770db519ee33d871d296e03fa33dc40b0db619241ef80ff06a652dc37e84aa88230b64136824308221b5438e867a88231b6c8c395310c460f7c0ab84c5022a046c08f81330822567c69589d51b4624c433b957f1c2a251c2e18af71f6e3d5c1688d969a5703fc1a98013095643e431b918115ee55ba498c5fd0bfe3852452ce6b08be3a3238fc01d03210b6616c824304da172436a957d0ae10b661218e1b0242047c081853704da172436d873d2382461c2b8856b2a6219bc33186690b861bec4a390810c16535c2cf859d13810aa61e8821684db090c38f86a30da21b4c35986af0d560aa4136839907360f7c4528d2b100e055408f811b022a12f425f83ed09224e341e1919f22ce24c40ab8e0305b24ea2136c71f0da6386c6f18da107b61b4440382430552467425e8491022a046c351919f1262512c1364de38552467412182a91c3604545f781fd031603fa5f7c157048509b61ef88070d561abc13649358f0647d231ac3df06a603fc1dc863485531c7c35586af0da61b441218e1b022a12dc25f893507360aa46d082ad04ce0f7cad280ff02ad2e3607f863587be004c008804b2b5a0124a4c858b0c6a537a49ace1b0e3e090c08a811b023e1b443518b8d07b6201c69581030a6e055c8cf80f11bc636b42b28027126324c449a84cd223d2e3638f8e1b0486047c35986a30e7a14dca38919f17de2e3270dc155048537f64dd92eb122137d600a800b01fd378e2d985cf1052425c8498c09280a2e626eac54d1639365e7d38f571f323e24726805d0892345a38fc24302aa046c0ab83df0e3e170c6d68947114a1a7440393f6914b1cf4a388d970486055c0aa80c50242047c08180ff008e07f41cd8b8d0b6a08cc3ca887727f91c7e39e8d970486055ca388155018a047c09083ed0236040cac483810736229436a8dd501fe4e341e182d90e3e0f7c4039531275216144a38e028e3f055c0aa80c528e2047c08d8dd501fe0b14ac486230e3e0d8c21481f52a1607140b1922b082256126eac00f008e53ba452c6db0d3a467ca6b954f114a302484b87950fae21dc1f883cb23d936b60c192fc9b2f51c46acd19f140314dca4b4973a7fe20a2181c6471be9090e4b98a0104860c0c2e486ab0d5e1b4c36891c10ae2495c24695312b5a45fa5f7c5b50b9e20a4849944c9467041441a4a0192e6090c18185c9238213124b9c2430a6e0c0ca388a7d129f546ca4b42878b9215c2121c73d050e090c18189730da61acc3578da1140207ec53e894f17f65274248494fa6ba253a500c287048625cc3698da1060629f45008a7d146e3dda4b9c24306061da650c83db0daa225492f88070816192451995ab07864762300c3ed07890a1e5f786af0d660c0c300897314fa1da41cd828717f6253a3b4c30317de18044b9876897df0c0c262860186062fbc359860107362c9453e949d129d18065f786010ed30c0c3b48a7d0d5e1b4412195471f4e45f4aa6460197de1da412186d10d5e18048be8492929f3b5c4a78f6897ff0b641ad4bef8c022864121460188160c0c36986d50c92497c3008bef073646cca984bef88161924300824307b61b54403830314fa551c6d68a338da6497c32486d5081655ac70f95aa8c03090c1ed86d5100e0c0c369925f0cd24d2430095aa92e7124444ac6d309891da612183db0d3a4f1a160c5c30a59090e39e889506061da4160897303fa062453e86b304862fbcacc48958ed21aac35786b30da2090c24884b9096628ca3b4c30312e60b0412181fd03121da42628a7d293a56623b4c1fd0316568a121c3030da6131432482c112e607ec03d840b0daa07f40c48183031629f412184451b3e1264acf80fd004e22543b44243888e19bca4e8e4d04863e9a5fcc58d299d295e03d84448f1b1e342e846878b6a1e043c190971056) (ReplayFast.packedGroup 6 0x45c41ec8e5512fe26f44c9820f0e0e009400986b90d4a24fc4e685a70692235c0c783931e190d264de89930e0e3afc48f944d06660e1c1a48870a2e339544bf86030bfa17d4303896528360c644f54ff98d3a1ac272ac93f07ce083c38385fd004a004c303870326c245cc78349bd87a624fc1cb9171127e398449f83d3072e0fd41dd83b912fe180c2fe85f50c0e506c8b589eb06322592383c7071caa16b44de4e61872e02fa4dec1690e0e235c4ed8175137939568cc88fa937b368c4c948af9cc2116c2338ff88e0f500c4d5838b280626ac4578707137a395409981c7081610247b88f731c8a00ec02e808b0ebe202c7ba84e30d7647c272ac9bd081610241c594d6937b02b449f47078e0e264c1cd893e8e0f530c38381f11caa26f27d0c44f1c9d395619e85f50c0e276c37f86f70816102472a94df1f411c1e19e85fd0bea181c2b2870713b61bfca75c6f71fad537e2278f90a9af39147b8844f1ee538de1e38e372a0553463a180d6a9070ccc1c393e6a807500c39e9395127d500ea0188afa96222baa01c9cd296223ec30385f50bfa180c4f594c30a6e05a44ed817b13260e64a22897f0d721a94a688565015e520c4f181f327f213940cd9402a9a3181c2fa85fd0c0627ac20489bd0ce2104c32f9040a99f0e6405f54c382d2276ca61899302f6518447d54c38f4a26f4a389039115d52de2e2954a915f23ec457817b13b5512e05781fca74f081c2d690b6947f28fc6ba5363a1c2174a911c4df114146664ed817311ad452629c85cea14313542e8503ba236173281cc40b0812512a80fc29f04e50bb600d801305d939de1f493629ccf0f9c8a447a58f4a39dc22891992142399a73bc4092332102c7c24e6788161024733901f08d2406a733c45708a240aa3d2ce6708161024a5b94c320760a64a678ff1274e1e9435d903b0da61b5473b92232071533ea6184490bfa181c3819064a74f533c9d38fb4a99f530c22684091f11530e2058f98a96f102c7cc84470bfa17d433b8409207740ec814844d20b940ee2298449206d39de83084492075399e7338e769a5700f4695501d86ca0b9a73bc40b081240747358e77089239fa80ec40b081252dc22a8461203952de20584092052113c824478d8b6a1e32a4ec3751f01510e1f5909a928f16fc4a351998816527498290a188163e5c7d99443089e111c2fe85f50cee19c494386d51f5a392c7d5829f0532185c7aa8f67007a01a48509198a93b11742248f98a74f111c2fe85f50ce1399e9d3840b0812527473384511cd1527622e844b1ce94e9e23293a6a923091c124874ca90716ec4f2891ea89702bc245539181b64e42a21c4091f0d4f962fe86070e012796205840d0b8e27929e5c785102213f24f2c11f098522be457823d1325236e2518f8c8a87134c26a89e5116a150c05788daa78f15042ad89c911a6135405788a69107220c26a8912a74f102c204846b08b2406a70fc6191c3d4e362368613006210643f2935c8d2317bc2fc86a08bd3359c2f48690964f05d40b88b2c9573302c593817315714dee0379224a6db04d4044535d80ae04f4236808ca68701649a15295a27a4a522f5c05d005e17aa9a5c6150cc14d0e01781cf011d3c2e02d8f0b0fca476a76bc3d7273d3936726813b1dad1a9e25086a6a3b7185c8ed5305a60a3ed47d384531f3114267d185091e6513de27b84f51f214cfe30c9198a60b4c147d484571f2d4c1623484511f354bf630a8d8ea5cb30c432f8c1ea5c300f420d4a578b52295a968c4812211490602d9240a46318f40a386cb2461354e0368d5291170bdc44550d580c648f2362d13321aa18ec3629266a3b700dc8ed52bf80ba00b40e9808ea563132434652ab86ca226a942c7f324794796309846723c948c633092311d19490635e87b8a46b0e2c1c38ca8a3db11d488441438056050c04651db894a10628ecc46726954676319853290d711f428e81e710d5295e1ec8a56a33701bc14a80b8a3330b4489d40d580c20bd406a518b80de010c14880b8a2fb0f5c10f51698c8a194415351678892127c30b84310002106206ac63d01a945060b994c31de541562a6859d1a653ee6352911e9a57187c6954e1f85a24f2a1b0c36125a11e9670f9053204e117482a43298f4a0ca270fce1f207a11248334e1f8856114470f4f69925a0e0c4954f5780d602da785c02b24693b16017808c9d1b016c0464e3b853e350270fd0350896414a70dc3471e15097e01e825e9c0716d46f2c5d11bc7446c9f84cf399e62a0c2668a8899e7136c26a8cf29b2f2c1c586854b15f5364e2d98a669a57450420e4bef89b2137c53d4b8d802e53aa57bc55b0ba51ebe1f487ae9547067c7194a578e7e1caa379c3330de524c61ec873f07f5214e1f885770ba51f4e2e985772a05183e15887d327f10d7e2d885410b9d0d6e1e7821484db01d442942438c1e13120b1c35b07ba058c12186d5278d090e1ad873d0b5a090c1ee816304da2fbc1d280e9044605541af811b02420a9c49890fa8a1b16e42864a098b4e4db2458c05d116127560318a08930f00bc6c949378c464a1235ac12729a10ce619c952287871ad48cc43b78786015434483b705d124d60178f548457080c115486d8b52510a340c63d25c9195601e933e8adf16dc43642d9a3820b621adc35b04da1cf40b18e1b0ade)))) (q (q (ReplayFast.packedGroup 6 0x4c873520d802655826fdc0131bf5473e00995769c2b004c70a428180260a022f3c0130bcd470e0099358a333004ca64519580264ef26d3c0131b4d45d6009931c9bc3004c6f04e2d802638b2718c0131c61048e00981229a5b004c69651738026470a465c013119534be0098d2e8d2b004c34a46ad80261ab28a4c01329494476009949aa203004ca4c50cb80264fda6cec0131b3942ee00991748333004c0cc460b8026182a013c013004d42de230920ca14304f48a7501f8086407a694cd2926d542664c1832712d942560178059011d40e60ad81df00822122803c13f02153f7e009957f24a93cb61c490988fcb192c14c92b8828735bc3f281429d8b016c76245eb88aa17aa786c14724113b263638617007a0b44a5e4e23826e212a6fec04100da077c05b4da582be42ec1d88222964f004ca5394a48d0f0f2c2d08687042d2ae60b982128f2f004c17482e5018a1e5a4dcc3bf076a0d9a425c2cf109525667ef8f549273004c07791ce922f3cb472281c91df523464689101157523461c98395180d1ff65938ab88fa71d44a9a872e8f4b004c31691c28a8f004c2a380068e633694001914e881f038ca4f44099a9253d45ec418f87520fc2009c40f031e004c20485370f4a15344dc44098812103c0c789592b66245a205c3c70fa510266fe86748027004c20584c5020619d4204840f031e388c206c541292d10260098731081a4934468840912711cc6398879510ee103c9fe818e8e631cc4711801308161ff46044e23881e063c2ce8959122d1cc6207818f11a228043984dfd8026102c3fe4df3879647e2400c811100136be2ce89109413167429c8d331357388c41448d1935623444b992f71a6527961ca85778b4234cc2bb885e93a71684a4b49c9878e0e3c1f849bd87d64e4a4ddc83505f213ba380c5c50e0126d623084491c9126ae207818e933f12847c24993a12a30224bbc8290ba52566009840b081a171c26049478b664fe2489c3e7219524462a6949691e70f54a2c48d38b66428245ec55b292d229e81d93fc91430f447794899840637ca441c121061d102620584090cde02cc246440f8026251a012c1ed0445004e009818f004a1cec0099453031d0fde2508ec886bf0e54ae14013a5ee004c00d40218e7a3eca00dc5b313561742009c01313ca1a8c00d8021136a1e9429b923f09dd008600d85b30d46102c2cf84cd1222513427788770a6e1e5440982330462040c0cd924f06be26ea00dc0130d46006c489859f09de14dc81c855b1179006e00985b30d46102c206944d10ee1e5411981030986170c00d92f709dd006e29b903911a5004e2d980250d46102c00d840d00420fdc450859f0d661cdc43b8813002604c426185c306be229a009c6a30b660fdc01288a10e6e21dc409859f1a662264205801b0026102420785370912122c33780b5296e4f1a1fbc02509aa1acc4bb83f70636267a1fbc02513261a8c2d984d5004a1acc4bb873710ee1e5443887831132102c0098409004226f407c88f3291613bc7f4895907b21cf429b88830d3a0b9c394848b07d20ff41fb48999132135426d89b493571a8c88e48b5a74a0ad211ac2d104691c0608e94428cb303440a946078942127c7594603873a45c22fec0550d8e36ba2c8cf870cb23eaa2a1c103181112fe057815485db05a40688212804b17f417685c30c0e00943808fda804b180c2fe82ed0b7e009435c84bf0a8605543a18e670516431a2a1c2ed0b7e150c2c285c3004a164425f8013004217d607f81528b23180c2fa83e527821a8439789ab0ad500962fe86030d720bb42c285bf031e16440128607004222d44e983e528c2350c15b8fb30e860f9c86383c506ba0cea176c5fd0c061ae4205840d09864e9c09082ed216e16a44e9818e938b05cc50447318816102480345438d46180c2fe86b91bfa43b48f9818f0816103420485b30e6221dc3ca8813138a167c2e785d1116a122c09085430b86130a4e2d1f3031e16cc205840f122608c40cd82c1139227142ce91488e6347cc0c785b30e6137f687691f3031e1e94205840f122216cca2688770f2a08c40cd82c11bf9274e45a86a3137a447a45acf0d116a13544e9517187ae0fd2803c48b0bfa17d42058409091202cc3394f0d89a6488a72acf871f2e11347d44cf3879e45025f7ccf309a62fba4f1cef302e64d024edc57707e12736abd882a91a3156c2a688d0937b16842cf88f2935742a48ca48d38ab6150446949938e7a35542fa860728c247a405f497f853e19da49fc5a5123f1bdc85848fb8b5a0f943c594148e530f8c34e872891af0f8c9da47c1a17e08523c5c69d1a851c1ea7a878b09fd09ee45790071cc9063e0c788fb0e0e4f9413d947113b6264c8ca94ea84f7063c47d93a70b8e235c38389e304f6247a383c18f11f6170c9d3434988263e1a0c7c18f13560f2c8fc818f13560f2c38387d90f0608542d289da831f181c2fa85fd0c061f044f5818f070239544bf89bd13260f3c383834906660d3496087ba8f83063c4de899306661f041ce893e92cb1cf43e6c69d28ad1f060c78381137a264c1e787070f820d241a647c18f821d5c46b89bd13261f3439e8d770b36515a3e6c69d031e0e0472a897f137a264c1e782010e0e2594158833306921f341a643498dee276a0c7d41b0c0e17d42fe860313d6) (q (ReplayFast.packedGroup 6 0x562248dd0c3131218142ff85f70c124f7c4bd891b250627aa9efd0c3131204cc30285ff0d7255b486193df0c0a17fc35c81332a5a0934abbc1051d9f3b3c17b8ed8a7bf241c47289830b42137c70153a78b2612cc29549dd92da0c7c4d649a1879e24ba4c4c133003e16a4abb83e513124f746a14989931255dcab589a113ba0fac19388d910c224829c4c437274d22e646c88c5250622e284cc561225d27764c483ef2aee4e2484c49a1931255dca3193df13420c9c4ee53df864e26524d0d57727be1bdc30485ff2b492626abb85ff0c12514c39f95a328c64f7c4c489a10dee56963818fd6ab47514c39f873b135a55dcab595a307d60c7c4b655a391922184485559f86c60e829efc5f70c12518c37f48efa7be23ba480c1331201563e008801f01f2563aabbc1332aee502cac7559d935a1a944b6559b82f65322accc5a90bbd563e127824b2b1e231c1f182e2ab1f093c12583d905c605ba861c209218555de0998011003e03e29c4c2ef026618142ff860907ca4e2438195770d723f4c30485ff0e06093417b8f6cab03135426f89ceaadb006400f8131049a241c490887f1236137c17fced51ece0bfc7d641e983d20e92a7fc3cb0b4e0852a3cc5a50f814f7e06c80db12a924064809596a78f1f5c759d0972126454a751d5631d660b4c1688ea29b230b3c6c8539b8a921c5a963c1a928f13f761e58fdca3ab0f2c9e3515398125354a2648c3918621844814fdd8b6a16841f895c30fae034484b82330206054279cc55522813ca6126824f07d6563a6f5c3c7079225224c7c5731a7525e62a7931c92cf122c150848892571d5ca7f4909ab662682480c24d049e4f7a47ac5ad0441231e4639581110e0c8c45948c7912626b4192894c917f08bc4a1896d0646260a117c22f129a0c744b3422f862a0c644d6416f8c12566c2ff870302de0f9c1f4824d0032008c4638397073206ec48085bb125222fc0cf8f3905ea0bdc11748c7ab360f9c4638929124a0c64a0d8940918f55fc0b7959d2b360ec4128824b06d20f9c1f486050bfe17dc00c801f28361ae4338959908fe04c4262416f91ea566c1f383e902de240c484890705620ccc1e68901062222e41c2857d0f760d340b4817128c223722bed0930f8a1f2c1bd857d2ad90c461ce85ff0bee093412588c682df23d4acd83e7131e05bc495894282df263c0b78311062e25e44a4431184062244443831110f5263e10185bb02de263c1f78deb1122221c1c383331e5221c43e394230e720df41bd81a722a537ae4c7831f062e259c9df8924931f566c1f385ff0bee09341258929073a231ea0d91d482df23d4acd83e7118e250c495816f1251262e69d87ba92570f9c4b58333118a067c1c292c707ce0e1419983cd0f7a0d340b4817128c22392463d59b131624ac011801907d206ec30485ff0e06263c463819f1e65263e10183331e5225e612a88c2925705bc495898a82df02b40b7492b9256080c4bc498b849a16ec438878f04661cdc3518f6a92f30ccc794892492bb067c79a47898f124e6a47ac8f512921bdc4ae48f58c12566c2ff87030de2295c1f383e90762263c6f5872b1aaa166c2d988f51222262a47ac3cd0dee23d44bc82012b3d37ae1f483e70de2295c4c7873d07e616cc12595a3070e37ac7ee55a392d60c644ca4fdd879a0e1ca1d82c71fb9263e48d897b131e0f3410195a18b76567e158943aab3b0e5c70e559b8022093c00c8251003e0f64ab583c501fe001aaccc5ff0bee19cc9988397016255faacac5f70c121bfaac7c11d0615562e22f930e82df0934125816eab13093c12883d5100e2e7c1e2558787c6201a861c3e907b2430a99dc3d50022093c125801f267556160cd9500ab030c841938966aafb02b4abf55778022007c9ee80fa91df238c06e88eea19f0f3c867556faade0e141c188c8aadf231c1c48988aadb0bdc39c556b840e093c12883e5078904d609a8e58aac70b4c1678f5aaa570ccca95556180e601ec92b554da1c6244aaa5c23d1501551600a800b01f124c61f48930a8f314f4a3c4bf197e208c2a9ac5a701b6570aa91c5a702e62ae420987870f0a200c4089515895215fc27e550b85f25132a81c11f24e553be1f5811d047146c61f591b0a9d7493c26294df83361a8c87954d78b46104c25754c98dee15baa62c54d2639530e0818154a97b16c498e44ff8dee13faa52c395280a527e845885ea93716d46ee5449886e0b023d2c2b7061643043d282e2824f0adc0768127289152662aa8395228126ae4d585d08f830f2c3e0477d83ba1df41f85457824244828d8c5c12362004c2585443a98a08c2a01c3df0e554fde21b84c2a7cb0f2c1ca93c7a17e3bca383c5a502f61c1a9dec46102854ed6054809d004d4e9e90191a6a74b00c4230805b1bf14e4e062804700254dfe84d936d876208929b5c06b0296484a9b0c5a90b820f941119389294e46c425880c500254b86326872d0cfe066296ac061104535b601c90e5220e35b4970526f80721984937883b02ea4b529acc61f09ea4b82692c0571a494d2691c91652709193e33f864f0c1500ae02b802b26d94d067d88edd027a395a98ec59d0b9d4bde025875108524956317872ea13b11549bf4013802642723d7c0130f5d2a2e0098a8a9ba3004c6e8523f80264d22911c0132b5512ae00984aaa1cf) (ReplayFast.packedGroup 6 0x240601a844724da240201ac909006a395a484cfb1005e240e0a391e092033f1c30a89011206395c0178907a4623ec2481c901006b00d47d849019f8e114c7d848fd805e18543ad87991072023489d83250cc123b612e86f711c31c747eb4035806a249c7e348dda536363a01ad2451dba01ac01a8eb7007e4a640a587990caa3e4c2428425259a3f3c1508619267e0b447c0803904b23c1c1a2933d1fad00d69618fd30d4e3e4c24292e9006a191499f93391f9e3f5c367933083bf2384476806d262602e405b8fbd0542077c46e8f8091db23b415083711f7a23be2988509183923b6a4e8f3291c301c447048eba5863e8c4648e5700e21b0c3208133027e051476e8eb7007e23647c992cb1f8e11fc470d2d3016e0a847c088e111cb0dd479948e1a35a077c7de88dda5de3c1a46cc07104a609dc97884791f8e02e405b861510ce0a940f280651e6523260a38ec5118f459437148418d8218e4126814708da4d3442086611f46016441f8f330ec24e4c0488f07038e075495d851d1f79231614882df1eda46d496a8edc908f18e435f845f24ce20ec87286132b16359400080311ebe395c14888671ed91f9e3868f808d1b127c33e86bf0c72184c346916725621fba346c67d0fce211c34648318e223e020a1c14310623adc9c98f06918712042438f931cae127c30b803100ba051c6fc48bf87ca574245bc23b047216149b648b380864c5a455c20b21960eda451c3910045143e2db850e8c6b0f1c31a458f8b1e4e9a44ec5a51571224e0bd893e8de70e1437948918082354a446d56b26c1221e14a937a90f7114c86a425f8c3e097a436c627203d20de07a8de0900f08248fb478b87b221b231ac383295518162e191948bef062cae645f5a21e36ca170c3dd151509466d3923e849f188431a422f873644da011c9db0b9d00460119587004608bc170868900aa093c128869d002108be011824f04960b8c1f18022802300441e24023804624920b7d3c707e1008e011816f045d0baea858c0882df0bac0b783a10bea05bc4a69597128617fc126860911861c0c7b682f5023e3b722fac24f04a2230c10483eb24850bae0b7894d073637ac4a491f90fae424c175816f129a47e43eb9093212e0ccc01185f5061a250a2fac24d1e5222aa175c16f129a221cacb88c712020fac9f88902845f17fc30487031f01008e0b7838b1299006601a91312275004600c82eb00223ca4011822f0716083c1d8824f049622fc17180d111262232117c6050bfe0bac79486b9003209344b6959d1ed6047c76c402385d63ca400c822f004623b2117c2eb1e5208bc472831d11f908be1758f290032008e9e088be803f3dac76740118f160ec400c82eb0c0a17fc126824f04a2092c00882ef045e224435c93c105c63dac068801f11260c741c088fd139e55f48b585a711b2433c4ca401f935a242c2dd899280230064175824d0022242c4b6892d02420c3c35190f3033e448446440118f160ec400c82eb0c0a17dc0088023003e16b4a3093c10d421cbc2fa887b0e8620dc89745f592820c8c492401f8f160064175824f04a222741c0801f117e224447289752afa45ac2d388c5219e25aa00fc3810f160ec400c82eb04a2092c00f88070e3a0da47b4957d2add007e0908011003e17d244ec3b100320bac30285f7049a093c125889d07960fc43eb90972126228c06882e30d4222fcab188aba2a6240a451d5c310fe16944e0489d849a238447288dd02420c3c351944d21e621e40cf87df116e0fc4abe839b078e23aa449c31d11fa21fc4e74891925a250418e8928911b25d443fc5a72b851e2e2ff86090e063f6a00cc78b00321cfc17583e707e605bc9e0887b128224a4470893b12661a942d084d3223d21ee2ff85f71c3a55fc05886708f1756240b740198f164ecc30285ff0d72430c7ea86a50032008c4838929272a06ec4ae88c48f17430c00c8023124225049ca88d9037625721a4c4cf06910baeac782eb116618142ff86092ad61e2c1f3888d0d721a9443d88ab0e7e1c0c83f487b85d655ac1f3888d128e21dc40990c310fe16ec451889d09a650623c5c2eb116609343c5887f10f622ac448888d113a134c4aa489185d622cc18e889290f70bac449878b10fe51840b485bb10c221eca31889111461bdc4c589608f170bac449956b11660fac18e888c86231d0ca0a42eb8f16565418888ef1312269c175947129b224223c5c2eb07ca16b4099801f0e5e1e2c477831105d655ac4c489a712f626b448585b5130620a46a5899a930723bc18889dd12160934759497b87d627724b0c38306660eb2477c96113120c9c47789e692c30bacab5824d06360c9c477898307d656044e7892112ab167c4a594d5223d23be17583e50b5a04cc00f8d430d3a201a471d3ff0fad22e62da949b09be1d62175c1332b1e0c444c4824b05d61f3445c81330022007c07b88ef11c60c844cd84d51d59238e4718955129a246e2d384d5226a16cca4348b9934e0c844b047cd87c63fe2175c1330022007c07c82eb06221f3418b8e2112d91f364a1831b12990bae127824b07c61a7417543118266007c18887cd267605ba3e6c73d07b216b43e68d428623430c48d956b07ce25ec48389290622218445c497ba186246cab5813307ce54b430285ff0d720934abb831f1241246e48d816f07ce))) (q (ReplayFast.packedGroup 6 0xe4028826d1f9e00d441d910726a61d4475b40359f8e096c72b8fc701ca12f401a426d9cae00447b68fc700721b1c99f9107107603949a5863926ee3f4a072c46d1f6101467e38051220e20ec072825b9f464bf47d840e5808a11e42114051a6a620949648eb6803300ac7e380511ebe185400c80e51cae11e47d18fb110f647246c740e58032111c0288f5f00563f1c02b813b26ea096c2f58eb6806b3f4c31c86c1269500660288f5f00223db40158fc71e0e00e407282ef05f23f4c1368fcf0d8e4cfc883883b0032395c09d825a803300ac7e3915f1f0200d47d1925d003100d631d934b08ae00d212dc02b1f8e01447af8f0700724cfc3d087610d8e00447b68d2504b648242378f331f4634d47de426d80a23d7c0088f6d00563f1c783803901ca0be47e9865105de18ac213800b21f503960728e57027609b47e784251d6e388c142c6cb1f6109b636381fda67e0b4441740e580223db402281fd1d6e10940728fcf1f461b1c99f82d10f3a49743db8fd7065604cc8cd87e683fb388c363922f1f9d03962128fcf267e1e6489e80e480a300ac7e38f0700a20004019802d1d6e395c0fe829100de438c6a091ef1f463f3c3288fd30d5244244288447250901460158fc700a2395c136829100de438c8f78fa30ca2018c7e99109088e48f488287f11d6e21346a086a91f9d09b60288e5700563f1c0fecf6d24721eac3f9919d1f46039643d8fb080a318cc028802b1f8e3c1c09d80e503a607247c08f3303fa3db491c87ab0ec2389c74641fd851e4d1c03c828523de3e8c177863708b61cc2072d3491eda44240728fa321c611d414781df90623ef2072d109088e4e143ad913d00ae48f2015cf0704da3b740fe8fa300563db400884771ebd00ae9788e57027600b402b933708ee012c7af8eb7059e030c015810b05de2c9414b8f8103be35c43cd93848057030c016876d0ede1d9c883875f01ca095c0b8802a83fb3ec41368edd00c61894783813f0baa191421881fd06123db4008897f1ebd0c26312847e83fb3c1c1368edd00c604fc21885d50c8a395c0aa802d08aa47847b681fd090a3e040ef92bf061227ec3ae85e503e6441c3204485852e4ca20fec26d02aa395c78381fd1f7910c62158447090a120472b8fbd005a47840ea8f6d01161d743ad9107227a10c421785e50a12190603c9117256e3e049848f5e8bab09b4959447f85324c7a184c455214109b6783826d00e601ac03b80751e66395c7d18f6d00223d7c016874708fd09b61368f5f061211fe9688fbc861309b47af847706123e8a23bc47722110c261368f5f0612395c95b8f6d1e0e0754016805b08b2474a184c485221109b67d8862504da3ef4240842084db3c1c0088f6d04da0c240fe8e570532011405c41fd8a6e02040a3846b03aa28e44fd829703f90c2629b8f0704da00e4223848508ee395c7d1814703aa017484e934d1c3e1d747e98fcf220e445418486cf052e17547c089f5140a0c646b8426d807211fc7de826d088e121423b8e5702ae3e8c0ea805d1c3e17ae3a88fce84db11fc7de85eb1cae0a64090826c8bd704cc01c808108d607540ab8091084a1d747e79107267d11fe099848123d6395c0ab804b084a4cdc7e78fa30c320b442f5433982b205f20efc1d703a63ef48eb8f06806b3ef48df80198e1a3f5a008c0351f46232472b80111f264bc47e38fb10d96006476e84bd1fa60bdc0ef81330296212c75b41df80223e4c4648e57006a3e8c00c8edd097a3f4c7d892f11f8e011423c807104a609dc44488d908d23ef200cc8c91cae00d47d180111f264bc47e38fb10d9611e417a92391c4604fc3d48eb70f6e109419582d11f9d00467d880111dba00d47d1806100223b744648e57006a3e8c32086c300321a9c75b803f02964b2c7e3847f03bd0066361801900223b7401a8fa31192395c223845f08ba3f1c7de864909763ccc03287b9058a0b3c8da8eb68033004476e88c91cae04cc7d881451d6e00fc00c8654848712f47d1401980223b7401a8fa30f32427c00c8061897a3f4a00ccfb100223b744648e57006a3e8c475882308ba01947de886b1e650046008813f1f6100464648e5700323adc01f806105ea00d47d180711f62361c7e3864908fe090c47e81090f321e743b587b7200e0cac06086bb0d923f3c00886212662193c19c802691fb00d47d188c91cae11fc32482d11a4e3f3a121c0351f46232472b847f00e219247d8806102063f4c12186c3092e1ee416282d11f9e188435086d51fb5006630f82cf026e030c00c84a11f61232647e8f931202242c7e388fd1f26187c02d8fb1028e23249d28d171fa6127c16292191f9d242e47e8f930c3e00bc233890691fb016c01a8fa312163f1c31e88fd104648e47e98921897a3b7247ec02f0f4e427c88388fd26a64cfc2238eb7084a3f3a485c02f00b600d47d184771216248476e82f51a4a1d743ad9107213e4cfc13e8fcf0bca10949868eb6924300d47d184bd1f6223247e9490b806a3e8c23b86250c92016c4858edd097a3ec47e9814708d6208c7de87ab1ab612ec3b08f0704b63cca485c90b1f7a11ac7d8490b827600d47d184770c4a19240178d5b09763c1c799825b03921d744a891071fa6479c99f86cf1f9d24062308fb0806b00d44808e5708aa3ec2480c035120224267c984491f61) (q (ReplayFast.packedGroup 6 0x647c98639246e211c965883d093a3b74405813f292e138a048c0191f261a9c7d8408b9f7a022c0168f6d052a3e0401587111f8d022e01690e31ed900be0158fc700323e4c01f804100863adc7838f5f09ea3642016c02d1f463ec40158fc700323e4c30988dc805b00447af802b1f8e18f400c8f9301223b7425e802d1fa6022c360802e812300647c9802b1f8e361c7d8402d80223d7c0168fcf00563f1c31e80191f2612f47e986c1246e20e484f88c5005f3adc6c48fb0805b00447af8043049600ac7e3863d00323e4c309802d0cc220ec41c90e5213e476c75b802f1f46022c14d8f8124720dd476e8f3302964e4c9898f070fc23ef2045c02b1f8e00647c9956902963ec46c38edc805f00647c9802b1f8e18f430992e7005b00ac3638fc6805700b47b68243005602440458e5700323e4c313804326023e8c0178fbd090e04f478381cf03e20ff405d86771fae01ac3228d5f1dba47447e941cf8116395c0178fbd23763ccc016949d1ed904f60458e57005e3ef48dd8f33005a3db4999949c805f04f47839333005d04f67d8808b1cae02449808fa3005600b47b680191f2645b43f790e52542127c2508fcf1c763ada017cf8101224d6c017402b805602460458e57005a02447b6402b888e00ac7af8627027a4bfc7d1413d80322422045c02d1eda00647c9808b1f0204f422784651f463ef40088f5f0c4e348209ec08b1f0200647c9802d1eda04f40ef8f0703c63d7c14e81cf00b634a430b81d683c7016c30f8d2883bf022c7c0802d1eda4ccc12141d7a54a3f3a0e7cfd3027a022c7c0802d1eda016c0158f5f26663c1c463923a827b00b47b68243027a3ccc0458f81005a3db402d80191f2600c4999829d1e0e0724047875d0eb6439484f8d5f0dc63f5c7e98361254a3adc7858fce827b022c7c08fbd005a3db48d68fa3027a00ac7af8627053a1b8c7e98645254a19dc7e788c31f6104f67de91ad1f4600b48a28f6c811700b47b6805b00323e4c01881d701161eac3b087f31b2a023c7de81cf1e6646b409e41d7803224047c941d380323e4c20c8d69093e12847838fcf25563ada045c02d1eda23940168f6d00b600647c9803103a602040458fa3268202343ad876b1f623b740158f5f235a01ec7de81d71e0e34a42f2882683af092c0168f6d009a056c01380c105ea401a0e9c08b1f4600b47b684bd0dc63f4a045c02b1ebe092c0168f6d00b600647c9803106ea358479982ef03a61fd43b1808b011e023478381c7026601340ad81d71c624e2a0ebc13b1db9074e01681de827b45b47d1402b805600b600c8f93005a0a6472b890100323e4c01682991cae00c414b8f8105263d7c09e875d220e4cfc996814384b63f3a09ec13d1e0e00647c9802d0532395c01882971f020a4c7af824d1a4a4d0c76e8f3327263ec43538eb6827b00647c9802d0532395c14b8f8105263d7c7d8814308c227da045c44f257d01f603e92b6805b4be472b80191f2600b47838fb108c2050c0458f8113ee3d7c09e8075256d04f67d892f90286022c7c08e57005a3c1c00c8f9308c227dc7af813d02aa27c46c681f282873ec40a38e5681174be472b91171e66016400c8f9308c204f40168f070076192c045875d21ca357c7eb91b3126e050c75b83611ebe42dc9ac8fcf1f7a4a9423d8fd3269a3e8a0a1c0191f2635bc8ed8f5f1f9e1a74137413da5f2395c0168f0703a607247c091171e6500b6325802d2572395a016cfb100323e4c040803108c200b47998059027a3d7c99992b726b63e0403a8fd7039e4d0430d808b0eba439420c849f09423f3c6988eb6827b3ec40168f3300b2192c21180191f261184018864b027a02343ae90e5216e3f3c32e8fda805b3ec4325824d00323e4c0ad911700f20a247c092b705de3d7c0168fa3235a3ef40eb81431dba4e4c0ff8eb6828700647c984610062015c09e93bd011e3adc3ad80470ed64884013402d80f24adc7af91171f02056c00c8f931f6211840188081049a10ac02e93bd02863adc76e9341008e00b4046848b0eba078c42444239bd23b72016cfb1027a040c00c8f9308c202040aa8a38803300b472b80191f8e108c8f58f6c81230a7c1214019803202443f58fd6812302440168e57090600d2016c02d086100be3878fd6805b00ac00c802d1f8e475c7de804f266e3e8c3f58fd7005e3e043128427088e445c799850903a2017490a9094805f18740178987068a4d92016cfb1005a10c69a88f5e805b00b47d186cb1e19108e9a8824380223d7a016c09108ea3ef401687eb003102463a58018806b1c2c7de402b80223db200cc0351ebe18cc00c914700563f1c00c8fbd006a3d7c04883fd0059077e8b68f6c8123077c7e3402d8e163f5a00cc0351ebe006476e802b1e0e395c016809104863e8c6bd8e571eda016c7e38fb1028e02343ad909f11160182121ce5701223db40158fc71e0e00b422d89031f610396385825a812300ac7e380e501223f4a072c0e51f9e00ac7e380351ebe006476e8f07222a0a3c7c0824308b618ec3f192be81cb00d47af80191dba00ac7e380e51fa6445414783099f0209b6386825b91c23f6a072c02b1f8e0246783802d006a3d7c7d8846d028e4d347d190e3051e3e0438891ed1f790146016846d028e4d340488fa303a64d1c7c0403580323b740158fc71e0e) (ReplayFast.packedGroup 6 0x1cc629b85630caa275a393c6330b7613c610184f10e2321c49f846ad80e202da319c6ad0c661c44876831d11cd1c46356888d07d61c4418e832312891c46356888d07d64f6418e8327111d1c360c082808d5b1ab419388808e0f05d43be46ad8c66237c9ec8323120918ce31986610e0e133c4878897272e1ab2383c7070cc2243c35d840108063e1c7cb91e72a651c1e319870721da0c7444747078cc24e5c35d840108063e1c7cb91e71f52197c356c31d12e11aa63eb951c8d4f16a484c46618cc247ca319c4d70c651a5637b87068d1b100420385a502e64f2c97146618ac2197638280008cab101c201850ba80a16dc285441f886e0b048c0924f09d213ac369922d04b6107c115464f886e52da320c803095d18ee2e085ab0bbd18ce2008405226a169c9c8460b872a217a304c5ff0c0f040c33a46058f2a21dc39a45ff886e53aa2f5c7511f29140628085750a09179e09182408bcb1bc438d42eba12e424c17545d58926142687089a089eb35dc96f952a89e3101420387ce89c70f1c0b890bf042113861c5838d070e2b8225cc0772149022e2d4872e80c30184045449d83020c2224dc2071b4a1662249c59f11a51216aa58cb888ff0f84112447989be522223bc47708f22a7c0bd8af488f305c40ba8b7288ef2d645718173196d11d60a5932288670a4445940d581aa22aa218c0d52725108e06a93b488370354970441981aa46c219fc0d5164d0ce606a87968613035449c401381aa004a170c0d50f5d0b6606a82e084a3035412842cd81aa488a163c0d524190a4e06a91ce8517035470a428981aa456a140c0d505010a1606a85e684e303548e1426f81aa4662136c0d50c09096e06a8da6849b03548ba424b81aa20da121c0d5100d08d606a8e2c84570354718412381aa048a110c0d50d2907fe06a86ac83c703548a441df81aa44720ebc0d52201074e06a90ca839f0354697419981aa06620a1c0d50c15009e06a8026827b087c11083b10b0a12c209ac039067103962dd942c81ab17fc304805e812317048d2408d8b3e1e32045c6071d5101862c8860711b5017e381800080af159c8974051a7fa422c6f9403b87d654da01bc2650d6100d676f81351d7100c613f9158805f50142a48dbc805b09ac873402ba226000200cc15900be1d12004c05f01860022000c02b1f8e00647c9800108be3ec2008ca932a7500060008e5700323e4c018802f107e1d846928edd107643940088f6d005a00ac7e386131f62123493184bd1d6e21047e9402f80563f1c14280351f9e00bc7de80111eda00ac7e380191f2648dc7e980011cae00c43098db50cc218ec7d18fb1028e00dc046875d0ebe439440584b30972138c2e482d904da3e040f78f071abe3f5c4658727225900de02b8920806b00ac7e380191f2648dc7e980011cae184c36386610c763e8c7d8849f271a2482017c02b0032000401685370925004600c8f930002395c018802b1f8e184c48340019f6200047e7802f1eda00447af802b1f8e18f400c8f930d9636246c38eb71dba0b7c8da400180563f1c0178f6d0c7a00647c986130d8e198406a883b10723b7487292991f463ec4899800110ce0182017c0191f2601bc01786371f6200d47e7849f046a3d7c14891ee806b00ac7e3802d005e18ec7d1847d1f7a00ac0728fc6805f00ac7e38285005e00b400c8f9300563f1c3098661261e20e489e8fb1093e36247e78eb7006a11f47d1887b1dba4b2c8da82df1ebd00d600c8f9300563f1c01786130cc23ec46c48eb7261e126c41d90e50836168c883806f005a3ef4244870b09e235a432b8fd71e0e074c7af810904ba40e496582cd058e3ccc76e885b027e00d405780b303d6287c7c0833f045500d608482c5007e494c54980b121c500be0158fc700323e4c01b803b007a3adc7838f5f05224d6c6a08fd71f9e1f9c1fe8fd7005a00ac7e3828b1fa600bc7d1847d006900be7d8802b1f8e00643468f92805b3f6c0168e5700323e4c0158fc70062022c8728d831f62128475b91331f9e02440178fa323ca184c09e8fd30c72198441c883f213e1d849ae8edd00ee03140a18f5f0496226c02482df01fe38544458f0700a23db20a1d10700323e4c0158fc70c2623b209ec0191f2600b472b8031011643940158fc71f6244cc7e78091005e3e8c25e86d126820554541409180560a147e3402f80563f1c00c8f93005a395c30988b11f7a00bc31d805d107220fc89e876108664764283921c811720ec3ae80191f2600b472b803100563f1c30992371a4a3f4c76e84bd005e3e8a016c0191f2600ac7e3861301163e8c016883b005f363c7d8402d80323e4c017802d1eda01bc04892271e0e00ac7e38613099243948838d5f1fae04f47c081f107fa2af46b68f5e827b01bc00c8f9300563f1c309912b1ebe3f6c021863104e247bc16286511fa61c74360921b1f9d02460168f6d01163e8c0158fc70c7600647c982911ebe3b247e78295061100be0158fc7005a3db47de802f052a20c2017cfbd005e00ac7e3808b11de4bec418408b805a3db4871808b0a6e00b47b68d5100563f1c00c8f931b6a0a4414a8f5f1f02024475b8fb10d9604f47e984bd09663b7428a813f039e2024270849f0e1a050a0e7c0191f2600f40158fc70c26441c895825d1e0e0cf40f6821d032504f60158fc70d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x984846405f8b56106200cc05f0031002602f80088e8b017c3a2474f80be1d3a3a4c05f0e9116466a8830e80c301842c847cf81b613442a995228f3712649b347978d46534a3b3c3971b411a1e3438137028a252a3aed0cd27e11d46a30843121a11b5e076870c8d1b16b44b246858d0a02fa320c7d91be518ae1f485c71afa426a2c1c3950045140ea7a87831056531227ec7290d3a4da437d825b04a2198c36b4407939a352a202c5a7276247d210dc0ad02a1017e02f85b30436101c20294a310e21cd2200c6410f0d017e10d805f080226a427e88d513b2155434644fd80be10044d484fd0b7616dc48e89e1275a42b4456831b12f913f602f84011352086c1c5949f0e69100602f89d900be086c20084070b4a140c46a81730b0622b411e899129ea1e1440884fc8b07086c02f850311aa05cc2d28401080e160c40684fd8aaa13f22c1c05f0b0629fc48e45038436169402f82010a0624746a789e10a7a1e5a281c05f04361694281878129ea26441cc944512fa080420384050b761f4443b80bf289e1cf44f4450380be086c1008583123a1e6c6a789e0875713a4700421b8756017c10d89d90aaa23543a8891d11f25184a38816913221bdc3158401080e160c28147518756017c47c821b13b2155429e88d513c251840d98187030209c22c1c2030eb913c61f080f3044d100e2e281e304810eae1d5821b0a9a23da1d5c21b08060eaa20bc41b0a61100e10d84170c56086c3a884a70802100ca3090d1294e0604278948f018a009c03b8f8489e316cc27885828ea3086c1f285ad0802100c8689471086e1d442c194b709d21f4c7c247518b6613c23a3c6470ce7195433944a7894e36143a888f48e630c2486846558c46188445f465388820b021d5c55b0755160e2a689148a8b02bc0ab44178a8215344eb413d827a523c0c3818102210eae2a688ce827b06cca46948f027a0ee41d88117044653dc184421b8caa0eac10d87cf0b66105a1d5c54504361f3c1d588050b0656cc48a45838fc616743a3450b822208ea1d5c54504361f3c32983ab0e61129e027933d245e22fa1d5c1690b66100420384050756142c2cf85cd105220ac2c187ff094e1a2445f87eb1be10eae0b485b30756142e28589c2875716cc2cf84d50ece0eac43e821d11750eae2d9839507551cc63298169043616cc28589a28ca751843e745458f9e086c2d985452962142a2a2c7cf0caa086c2a285b3082e268c32988051229194e10d862b0fc5151610d87cf28c216cc0b481890a16263431583830755142e20084070a15105e200840728c205a428589d684371f3c32a821a843b1714400421b80be278410d821d071a235210ec5ad0436017c10e84172152264220bc05f072226a49df893c843b017c4f4805f043a22b44ec946121a205a406889cb09ae105a10ec05f13b216b42008407080a35744b1946121a205a406889cb0c5613f434585448437017c10d891d043a26a432988d50b761cc41f889c9079226444b1823d115a03cc47a8169033e510a398c05f043624742dd8203080e10143eb862b0b05194e02f89d9043a26a4200946128e205a43c68990843b017c20083d7043a23542d6946121a2194c97b8f888ca710040f792f71ee10876a30805f043624740b489d90802101c10e862b09f908762dd880d212e449210dc05f043620144d4421ba1a251841f784010806086c7bb8f991f123efc02f80470b8a1d0c0008653246614a438188bf0476215c34e81111af9086e10d821d25ee100420187308ea31d4445f478d878e1bdc3c683f0900b171473b83e921a2518421884b0900316b408f823b0fe74dfca5380e903c51f9e32d87188fc7101c20282030b6a485a3eac4eb036e061494447cf80be23e43e7805f292e23e23e7c59d11ed1ebea3090d101d21eaea53870c8c57017c31589d90b46272a3d4c111116d18ae2ce862a8223045c08880268a17167428584fc8ecf101c2028203242d0eae20384050b9e008c41483ab0b0518ae2cf89c28a8b2004257453b87ca16b497b88f5009e1fac214862b117d142e407913e882f100420384050ecd017ea29873f0a8a105c02f8661080e100c4cc89a50a76142a3cdc407080a16dc2c14545882e275c3308545136d1c4e32f87128f2f101c20184050b6e205a3b6c5bd2b311d7620384050eb9105ea1784168ecf168c254c4a9100213f22efc73f0bbd105e2de85a90bbe105c02f866113321cec4d784cf1339105e3b384030002105c7cb47678b7a13ea2eec5bd0bb91d7e3ea88628bbb16a439f85dc80bf1db43b3805f0a8a271c2de875f09f51db602f876d0f2e4f64193889e8f2f017c3b6832312ad1e3640285008edb017c4e8873b284d1d7e29b805f0ac61d7a3b3c66100be26ca3afc8cd13861a34478463383c649ea2a2c5450ca910661f0908901da088c07a841889f716a42ed405f89f6017c2d4917a89f713ec3b386330ebe277a3b3c75f0c6619842a889be89f7017c31986610802101c202875f13be248c2d182030b76160c3c0880d09f61bc43b388ff29ea35244cb89690bea3e223b3c4010b46101c20282030b062034a5884fc8ebf017c9ed475d8b76160a02fc05f0eb7158c32e405f8cc215b4200840300be1cc67c287278a36000202fc661084217cc2f7805e8c671c9c2d191f30e6218cc3a3c861119d) (q (ReplayFast.packedGroup 6 0x1a7435987cd218213142a1c04922f1124e29b919f086e16cc39a88770f2a204c249854329d5102e29b84371562181ca754197844e193c1f1808f0d3a467c2e189550816243446e85d3105220ac84b8783032e249c4a48b171fd22d22493cbb71fd231ea205c955044e0f8c047869d0b86249c4a2840b032f1acc3e690c1009245e407c830f003a12648c581970996393428e90e3051e07ca205c5d310561e0c205831b18fe44d45a34927844e193caaf892692ab1724113864f0ae224e4558919f2abe380a327c08f044e193c4a1843712a606cc2b294b7083e161c46b4953832624844a8c3a109c23bea4a1c22717f6250c53a8a7314ca284453884cd26c653d24a1cbfb233e34cc41987df2a3a34cc41987df1be6283a491c5c91245193e047895111ae161c4a9864f1285254e1d084e11f0525460478227128625444a989550aca0e842708f7509aa33645b388171955255620f81b31229254e29b94d90366107a4a8d19f292e14dc20f81b3074213847ba85b309aa1cd443c87df07e2217c1e38b5a9287250c48688dd129b25cc2e9494993420d6c0bd8cd89287023c9148227233e250ca4b494589aa136c5b88cb5072215da4a1d19f2abe155c2d985d110561e0c18d8c932b7e268463e48578aca215a4a0c19312423c2249fc4d50eb124f67cb8fa9089a116c7c380451c9524ee21b85c3083e078c092946c9273064c7818fa709b611da49bc045245d24ce217916d085a018c7b7863f1dbe4ddc7ea44b389661452496cbef1f6524a652c8fb9150524964928929089a3e82494cf9b08ce3922492cf851f16116c723408f924a023c3fac56512511c3e1059372811f4b144948437124a089c283870f289213ac7df8fa5011e0e7c496476389d210dc298885523011c3e21b8507035e3efc7d2808f073e3e0c3878fdb2a1e3f62047c447038e02cc72c805d085e1fd43b1808f247600a40cb8f08925b07ec0fb80a9032d24a65f792c51f65249e8cf89270a9616cc2e8882910561e0c69e8bd9179244d458e49278b6617444148d3d16322ee42ea8bd091f3141c217806711f1248e2b88922924b17241d084e123e11b9e37385349247064c5fd8f031243254c50b89ff02e229aa48ec53710ae2fea48ac3a109c23dda487c2e905ce013485d490b84d646f4aad490997de3e9a483c3e104452416901853492071d2c9ab821e920306d40d788ea91ff13841d08f748e1b0c6c1938ade849b1c341264857886e215a47ec54d191523e6000851f1e6923de21e848e91e304ec72248ef89be135466f48eb8ad24342140c33b0bf647ba113c53b0502172445588ef0a6e2fec4738227030e550c5fd8537086e22ec27486ff0caa1222113c5ad0df6089c00590ff087a0274475870291df0a04476d5bb292d089e1f081891b5a089a475c5ef0c8e10a424748e78a9a156c4ff48e58a9a328a067c1b903c642ec06740f581da03d2470c22b09d648ac16045e787d6179a46fc54b0ba503d607a81e291bb136cac648db8b12033a46cd203119d235602088f491a748ac46746ef89d21bba467ca01058123369158534919703d413182e691930f8493a44938926547c699409b8736098404d946e918f13a48d348b789aa252a440c8330fbe5472417c1b51101089e113856981da20ba23fc69d21810a0614088b7118e525c1f085370ad234f42c3882908fe088cada94ed086e17fc21888b2918f16742cf886115f923168e085348ad314dc45d8d3d086e20a42b448c3ab6e525a45dd1a9058122dea388281117622dc2ce859f107232f245bc281100e22da45dc8072b6e22dea3090d1030203b401381b508822804459c6750206493a456c3e10b0e13ac23f822301ea0652140c8ad05022ac428294969163167c45e48ad85021e6c2e282070b9216b4a9d84eb036e08ec91585352a1e22ae6aa8e11117d227e1dd93352175048e2e283eb213612c40db8122913715345e445058b3a167c5ec428185021414a388bbb177a167c48847dd8aca43fa282c5052a3a1f74409905509262f62282c5b317922f1c2ce854d0dee531426a9461105605a4407850508262f142b28fa6912f153450b488f836a4f3a446d439046a399a445d445218e0f9c40382b7040e51848689537030207840f7943101da009c2208530911313348914881835e009a43ec59f146227bc51684d3128e153c81d487b887a122a435c6f727fa0e1c9d14867835e06040fb485b8aca216a431d0bb0789216e013842328d1215e8d181b523011e6e3ea932f04e21c3611581b903c642ec3cd4281900e52341dc948f03660494140870d28b521468c293fc909b13546c9484ba7fa446c57b436d93724f241b6477184c242f4173871d1c09031e6a180c7078a0d661ac9379117e17cc3b84849802e002c0ca48479606342458442438b8e4cac12148418df6075c12d94e526aa10e48da806b098223d424c828a8e37154437b871a907f0fac446478d87221544209878c907b1e0c41dc7d92a3920e6a79951c906f4adc18748318ab62792417c0f5004d209e6f184928daf167c7014187a8c2061c36b90d0904b153463746978d3e1a5c0a143ad8dee05d41d64823a9e637ca40bc333070e2a42406d2d910e5202e1e7821690130f5475f480787c24e623f1c54d1a151d662da875929351f4e0c380f522f91f461c495348833) (ReplayFast.packedGroup 6 0x24e603183d5003629f4012c0bd224e00fc05c801500da01c492b924f004a4312436ce8102763bc233ed3151a9e02f2126cbfd0eb22e4a0ddcbfd18424a0c5c940738b9255744a2401b849a006ca0d80628037006c03183d5049a0fd41f483bb077245ac039867d21a249c421b85c32aae01ac05991a303761a8c8e585310ec7467c3a8c53709dd19f69389591018a463442d953b2a8901ce031824d07aa0fd41dd83b922d601cc00d4513a31e5182039c437224e29f4901897b00e602cc49c401b80c6093400d941b00c60f541fa83e907760ee48b5830300d649448c6871d05c62fbc43695588037018c126941b00c60f5412683f500362fbc7ba8f31131a4bcc1ba8f66892702dc038898c80e7098c967401b80c60934a0d806307aa09341fa83e9077a006c081959124e201cc3a88763004e1c8c38e922f019a2fbc2898faf1f0e3e9c8cf867d09e6252c5d9401b80c609341ea83f507d229f46fe913928c2029c41781e7093224246cf8bef0926006a499c4e90e050c0e2e18987131201d4039893312da0c0c3274989930e26248d1865112d926564dc90bc8d071a0c9b7499384c20db24c3d0eb130d26464c584c525ee1fc4322848c931b170c2629203239614d24c5c43724ad262687d864e930f193c32482aa9307170c26284c3240e125ca0e464f8556193c151496d85560a8c31392868ec742ec19c42e1a31a0b8a126c0630e7a25b4031839d0b920b842b883f307aa093404f80ab05361d8c8c6915d05c50936031839d0b920b842b8896d049a555ca1f85c307e612c44bfc51f000109361cb839d07e6170c4be84b1049a03d4055955692fb49c4a9d496d80c60e742e482e10ae20e5c1ea912714fa02ac23e896d12f7170c2618499218925b64568939840e170c26292570d06088c8c7941d0a690b86031873d05c11fd62328d6a8ec7170c25881b704550b864b6806307e60e5c1ce87f505c21d8c031839d072e25b43fa83d5224e10dc92b92f712cd0b861ea85c51cee12c40db89391cee555c06282e1009645ba3b1d38b0ec625ea49cc0ab0536227c0f180c505c51fd63fa893892db018c346896c849b170c25881b7049925c6a76949692db018c1cb839d12e225b24bdd38b289125c6a539461115a463ca24496d92121fd62ad87f48a87436c2a182e4878324247c38f010782392a499c07500d60aaa493c2b707aa4f4c86d45958b2a1a3a47cc4bd2a99233e15b93cd0172010c967467d8cfa1d642a58fb917ad225e44290690d8241ca442c6bd0d8e41aa3d1c20b0f451fd62e487f5063e365a421ca7d224e20deaa293248feb2b642a58ad48fe31a0c35c476f888242ea2fdc6450bf609b236cd2712b22065235ac2e90c5a0b8a295c5c30a560f12347c1f9078914ae0fc852b0a5e110487c467d8b661744414909729363ee45f2461789be135461345eb8aca5122143c4e107423b420fbc33302e254f207cc46f08c639a2031c06301f207da113c90d292d03e6113919f01f2018c7d984d504bf244466c41f794ea1534113894e82171534672410989a63ee207cc063044e467c07c891114e903e611380f900c6467c084856511ba364a084d2c501f2018c4c3890d11ba3e9a07cc22700c653646e9408f89120114248406380c6089c047810903ee1acc34e82b707b64c0c17288850db2551441b4063811e04240fb82b705de249c1ed833d044e141c4968447086e3e9449987ef0fe2441c3b780f900c6042c1308d4112fa1ad46d68565084620bcab3410b858a3d84171825f0bd503e619e82c5005209ac12b8f6080c70f6c17282e9110a09ac07c8edf0182018c08541f78212023c11392c507b611fc3e6826104d645e435994508213042435d81f7044e249ca8d808f058a1fd414385650bea3e5434e93690e52235c7e886fb0b0e185c128825b0c6e10fc7ea8fa50cfa1a3c421913d1a3639640f388ce850f1fd4047810909fa0a1c0fb47f5811e07dc0848227124e546c1ed81630d3a1fd42b281e703e207b44b8889711f24c5446c48f9888225b244bd48d291e0ee46e083668feb1a740b185372a3617242b884871fca13ba084c1f70fea023c49381f70b924b14496844723823e9447c87ef220e25f419e82c504c23d8412c81090c2a3e542408fc88b2f191c8a541f792fe3efc4bd8227124e023c5fd8437112e165c1c081b3291e0b1c0fb497f92f625fc4c18987811e36b411385c302c610dc0548423013a1a7485d8499110a130a4c1c227124e2fec4a7497fa58a3efc493854d14ba0c74547497d874a28dc7c1497b844e249ca8d88e7292d25d621b816324b224ea4b8c3db1b71225e44b949f27f917d6210862f0be925b605c9569007e36a24b5c437230125a62bc94c4924f0144493496391c647e24aec1e328b5255e2a68afc92ab42048c382cc924f25cc493494986362d524a2c5711f4d250e26f84d516fd249e113919f044e56d426a905516f1008e2a680228d0f1684343491d8b4216745b448d382f61f02459ccd116ca53d4654464f8c4e19c201dc2b70075124e2d0859f2b81065e2ab8a70811f023c113919f0c9e065c2498437124e16cca4a85978b8614dc4739543123a537c45944939286065e113864f011e065c21b8927092610dc8cf85c309de1a8c92691a3230e13142c9859700e6234a249c227032e193c249492787c6))) (q (ReplayFast.packedGroup 6 0x10dc00d910313061a8c29b95bb09dd023601280ab00362fbc0464281a212351417242218caa19c2046ced51eea3d9c17a83750119027e031802507aa0fd404f8221077a0a02153c87d14550a0688186510375088603183d5004a0fd41de809f0556199c0ddc4370b86440c4c592030fe1027e2e1802500c60f545f783f51b56027c979925724061a0c262409f92da0882012c0ab00c60f54012829b013e01ac170409f804a0a541408063072e0e7405581bb0902027c031801b21ee10dc223898b2516248415341bba272124a012c063073a02ac00d83d5037600941948075051e0b82194c39d072e1b6421b844712fa50fc4908e3f1dfe3a7c69b8ef8854f3b2c77f92451df1023652d808d144506ee15381bb22050a9e031839d00490a06031839d015646acac8848100c60e7405591ab2b22006caa389090e4e2632055c06307d20f541fa80630b8a0fa425881b7015608241cb9537238e0002055c5c500c60fa425881b71a9e006c44f88052a360a0405582a12a8e0a9c28e89088503006c03188052a36353c2e283e9096206dc44f8029266a0e5c140829721d643ec31b82a7088e064c4908e3f229e3bfa153cbef127a24a2140c0631a9e0efc2e283e9096206dc44f826305760a9c0128447086e19b433381430d720a04173804b12fe259a140c01b0e3a1bbc28f88e72ae1009600d85c92a8e15c4484401b80c6006c9e2802484e747346b0424d9d163d2c0e48f24828f1a74394836121190096031801b028e4e540128fd507aa0fec1f485c3248e3dbc17b95b11b26215ca9f41478036018c1ea83fb07d200941268fd5248e3dbc17b827302064c6472c8147130a252c5c742739dbe04fc7d9424d80c6006c1ea83fb07d20b141f780bf004a3f541268edf24e20e5c1dd8273125a111c21b953b1f4a50fc96182e3051e3dba139d297262239640a38fb2849b0be409d8e5905420a547e48f6f0d8218e41948d668443261c26240b58c7e10d48e686e2810b1b7c36e84c50c4210dc21f867680db24cc2984035905e17aa012c0250036018c1ea806d1a9e56449ca803500d645748c682e10d6a533c139403580c6006c012806d272a353cac884bd006a15941e084912a9245ba01ac0630036009403693951a9e0f5401a8645254a19dc042862705ca50fc1dd90e8806b018c00d802500da4e546a7959106ba12dc25e85c3006a1abc370922f044213a42cc859b124a3064126406d804a006c03183d5050201b403580b525525642036c01b00c602fc00d828108ea0e8c27e8025097a006c0318d1100da465c246853708525644a9c8dd288eb006c03180bf003600941ae82810b9200d423a86af0442170c25b84e90b32166c4b88fb288eb0e8c35784bd0dc219dc8d985f3010a189c9d4885508625282140c0250036018c23a854301560a04337869d0dc10b8689482e0850302fc1ea829b072e116c35c94931aaa45e41404543804a11d403183d500364aa4988447580c6006c05f802500c60f549bb84bd08ea150c322829d08b619bc35c4543891a4d44153447580c60f5400d8475053a150c36788b48a8711d432291970ce114ae321843488eb009400d9377054e24b437082df2aad0f062b2806c806b006c4964025806a006c03183c114fa0f5405f81e503e2537401243c1806a006c9ca8062806b00d453e83c1224d116e15d8e0c878355142e190c5007e12649fb80b68503178c1714035806a1a340314035803600d432286b90cfe505201ac06300361a8c01a95390502261488f40358a32465c031801b006a3554a0a82df22e60a941cb86fe8503137c26a8b0110c22f7a01ac0350a32465c9498d550502098437f428191ea35548f482a4835f0d1470d40cf873a0aaa00dc06300360d7406783c1025b04b41ea94590b86511415b83e70d1e54dc44581f90e46166425b89131bda0a040d788cc87830f54a2c90f11cce194495c8a7c83f30adc1ea8542819f018c00d835d019e10dc87690c707ce0adca9b83c10b2613a40fc8dc30d3e09bc8c443c18b86116c09690f90a6a1bac42a83c112250d7602a870902c31a2468f40cf8036018c8fd8063003643b486383e7056e0f542e48bef1b5605848488dc306ba233c6a280ce82c30f541f382b7078a15c40b0445b8b8643c473386b71a7247fc29a43c1a1f221bc29a41618b8614ac34786eb02c21c0c21f852c819f17245f78571078102a611c81b70806126406740858c4253e2039c3bf02ce42ea036c491091618948a1401b80c61cf400d806d00e6018c042845b00d610dc2e183d51a9e02a42b2915d231a49448d182e327a2358c1cc908f0a620ee4448871d06d5116e036808500d6006c03183d508ea02d49af959100820b9c1718989077e1c741b741bba3960002042c01b00da51540318073088e10dcaab80c5010a10dc6a785652b2212448b7882f08b5021628386172aae0b146d58f971c963d9c02e842f0f5a1fbc18f910715820e340428f7507e60e8c5ff833d04ae3d52036c0630e7a018c03984370036260c2b281bb090201b49919126890310dc4c641bb87aa06ec71a445b890218948a1896a837710dc90192b50b862642039c0630e7a2fbc00d80630e7a19e449c867d00e6555c7258fa90376463422d80771f2d01ce031801b1a9e01ca4c4c3e91a9e0e8c1fa497b8be63eea4a2c6c11f59) (q (ReplayFast.packedGroup 6 0xc0e41a84ef02060c0a2c7c58f15d632242ad86d3002a29cc18b8c528da708744e98b66881f29940c9840e8b1f09d42c784cd09aa22c436947038ab613ba377c3df03ae1caa369c59f13f22ba408f821d1316440c54e86a3011e235c56386b59a924ffc3c0408f8ea2023a2c7c2750d6a163c2d986ef19122f1c66f86d3289d1bbe13a86b50b1e134c4308bce8b1f23bc2c78c8919be16cc4a386d390ee204c4bc8cd88b1f171426684d30b3e335c53c811f086e009488184c30c9a28042c746c1ab6e2a8a240ce33106a066c08184808d6b2bac2698af08d5b167c2ce8d028d1f170c21b91032406106c29a4683878e534a13ac2752b62364a33fc5c900c603cc455869d0cfd199e2d0859f169909d633382751b2614142ad82eb12ed19fe80e88f48cfb1b4445f46678cfa364a2f1d4c515f9165e07082d782b2002213ac5e305ae199c00a8275148a27d41e485968ccf171440086670ab62794ad78b4c8ccf2a6c2d08d928bc7178c333467d8b3e19de2ce8afc8ccf005413a8d930b3e555231cc59f0581178e08f85c51002212c2f182271541178e2d0911f0d460bdc17c84c521d63b821b3c2b106cd0b5e16b8275044e29ca16bc5c510020b5c2f182d70c2f156c4e942d785ae2bac563859f0b66174441587831a922a7410e827513f1178e30b8b6685af178c249861716ce168416b46178b3e0b5a2f1c22715d5165e2ad839510a5150e1e491f88a470bd47f644ab9be60c745534493a782018a23ac1731959111e32f841308e50fd655885cc8783078c258437582a6055c08d80ba831b074c85e41418b8a1f540a080ef01d204440f1823a828317143ea818d0f52078c088814086cf0f4410083330f110d76462852e865351fc16c418d87ba063410f408f886e047c49d8895011d0b5e2ad82c18b66229a13ac22704ea212c5754275802a09d2143c28719220c9461a4287863e0c5c62d427586420c6c61c82278b3e364a0a0d09b0776236c9bf40cb864e36041908c4080930cfc3564011802a170c00884370092089c0a0938b1c2e09d40b183ed00d60f7c00391a30d5e1b4435580cb059a377c2c395c884eb00441138141271600546be919f1c2e040c21b85c304ea01ac8d191cb0a6214dc41a8bac84eb555c53142278092004421b85c3002a0504092812b258a058c8da8161044e1b4c36a866312a9089e6ac897482c30a2c47a41418092004421b92c5098a495c35786d10d560b32024c3a109c200540248d7d01fa54844a9404d82823912024c011086e170c00a92570986126411380fd224e254a00dc275009a012447a4011802a4b1400d801102c64c441ef816110860b020b0c5ad294e0894a7480b68023006c00a84e107422eb400881032622385c7228ea70282551caaa859f106900461d084e1002a0a1c00880fd1d4e04dc1604011802a0f942d680110449006e96285c3003605840b180bd07be0b5c09580b70086010425883b906de1c7437e86fb04b60ca436d433f807e23520b0c01b04124b1400a84e107420cfc0b086d506ba03f447f8ea72a423dec251955486bb170c2d688bf0caa0a9c2c984b50b2e14d2153c5c3275d058619f812b003600542e482a702c225bca50433f80360b5e2e1823a854f0054875844102c1006e10492c5002a17240db82a7024a08ac16b8163017a37f48da804500860f7c19f857100360ca636986d50542199433584ab06cd006e96285c30652006c4b793772409006e9628015260a467c00d80610da255c4aa389711b250ca629184bd24561c8c36d42d7874213841538125002a0cfc07e95210583551c4a742a783724b142e18015054e058c05e80b71bfa010c01f83df11ea426c1dc836f06ce1c7437e86fb052a3a8c12d801f186e2b0c61d8c39148a1f3c59a42a7a58a06e42e1801503f205843698895098e497c28e8499044e24544219546844f0f946a141f9a1d643ec35784c482c30e845f682a50556010c05b401ba33e17242b89305044e317418a8c92802b018c00a801b278904b61f382b70ca60b0447c919280370b5c00a80631116006c0fc8b9f0259006e0318d4f0036546c00d94970a6e2fec2ff9542828f01540b083b6819f02cc33780ce802b018c1948147299e006c03183d5065200541fd83bb2a221a74add93ed054d051e1948063002a0f5415a80bf07760d74730869d028e0ba21aec329002a018c15a83bb00360f54346869d2a224fb4491432980c61cf400a43038d46440a170c043008226e49be42a797f6525a00ac01500360a9a16bc01b11ce23b2153ca43146a28ec0ddc59f0211033635284ee8157471c431409f80b207246cc401580c600549ca8063002a006c7308941013e10dc2e180ab0776232403180151cc222b46aa94612a1e463c29a40ab802a0ad4031409f802a24b2046c64d0fe1009621b92b503750056055808d0b86005403a937721d6468a00ac0ab011a018c00a806b004a04c406683d524a249346b18000804b0234055806b0b86006c01291a30d4656ec5fd84ee804b04c4066806307aa0b8421f82a6802b0094155809f0cce0052153c5c324a2151c34b872305ad0056055808d086e170c9389591004a018c181801510b602ac0468103003656ec47388350b660a9c511430387aa49448d091a2813f02ac04680250605023604f808d252643ac262408d811a) (ReplayFast.packedGroup 6 0x2bf42ce84810022174c11387011c062aba240c227155e130c24045d3802243b42e946179512520463645d38c2e046411385d317be28ac2ad84df1299174e08c86170ab61ab42e984df17de56ec26146ad8ba62fbc35684c28ba7378c2e9461780220f9c11385b30242185c8b894610702156c0b486ef263a055404081dd0eee34f45ec46ef80220f9c30b946102d2156c8b883810ddd185e11388610c2e2c6a2f1c8290b66089c2f146f59be62a622e5c38d079a0ccc0ba86f487eb43b40084227802243b4458822707ea2aac2e5801513de0c8455445cb844e22c400887fd1562172c31c43f58232089c4588ab5044e0fd23fecab507eb134c2d9859f12e60fd22e5c4cd0b962ab23f9c09902a9150e2a18ad08f5b2bc46f98aa6810b021494e46818f5a350a113c22711621fcc34086d68ff71c3ca9d435d8b860d723f9cde30b6a167c00885d11a96173c266853715f604842ff422791621fcc2cf8227099a135426189fa8fe716d42cf8d3d002220a42e786b3040a1a623f8c39725391f3e38e8fae8f5b03246cf4119a3f60042089c1130232009a2f2c5e5117d1e26079847e8ec700fc05d475189a60b02377c82d0ef6077404091de840b0484881408582421acc10281210d6602122e5c1210d66440a2acc59f10261feca12454f8b860a9c89685990dde096c21f8bf886c31cf41ec87290d3a0ba41728361053a1b82255c54d0581102e21b82330462040c0cd84c51316106c39143af833e0e34a214301875e0c02144d3690df6096c36e41d9899a135452541959aaa16b42e18289251602fca53857106c606548c7950f23f900861dd884e80230044ad88021002222f456b40118022102c8cf880503b2102cadd94a90a09102e01081d9002a22f44fe801112ae2b2c2058aa11466184c557440b8b665204181cd3b0f0107660ec95b10042004453f81d917622b5c1818c930ab22a8a181c3030a9e32620ecc01114fe102c282840b0b3a008457e840b03b21ab4352819f21e5102e0088a7f03b200842058bdf09562aba205c1d9004222f458089471f7221dc240879510261d420ecc021002229fc0ec8ad710c22ec20ecc01114fe0084205859d15fa14142cd873d233e4a2c05f8fb302d20bac1c087770b96067c0ec440b94fe22f4a4b840b0aae2bca3a8c5b5046608c42e7810303361d42388d57b0e211d4629b94dc8dcf3eb417b8f668043008434c95ae8c9b3fdc77144e3a32e4a1a010c021081656ba144c73d0b5a4a2ca5382888043008426a801114fe239cad7402189c6008400844e38c9a0054ad7855b09c51b1650e8d4914a519360088a7f086e089c26995af0a6e260c081855b0c991a662ad8557286d0ebe1bb83ae8d03134c26a8a0489c7138c2a68ad889c715345838319159902d63738aa080bb017405a43ad872a0eb226dc38f09c50a1e30f8d6c80cf019c26d40cb850e04cc065467f8d9222120fbc3cf03ed18ae1ed94008a7314e4a5e461394fe18aa2c7c5070cb911fe1f1847e8b07005432e452f853e4c02291c61324dd136e321929484970b7c125449388c61a0213ac38d273505f601c817c811f071c3fe406388921b12008c58f011e004434c82750b92124c26d85c30ae2160c297852300c514be2da852f2b621d42297c78920aa0c54633452387ca172434e80f3115619fc47a82e71092243c318815b09d61bfc372852e89b7136c29146d387c61a7439744db8b6a156c8cf88310b9e1e245a64493811e004457985570cee525a13ac2750b1e023c00886d3092608743b184db29591d8e53d831b19251b4e36987038ab6374a369caf309b6155c4fe821d154215de1c585768d3309d42c7808f002212042ad86990d5a525a34cc4d9063a324a240caf309b22c02008c58f011e1b4c00884810d32160c2da84c30b3a56c438487d713920c5465e867f18cd160e28285b30b060f241e38ba70cfe2eea34cc523233e130a291c8311635120600886d3011e163c29184811a060c7464c452397622f7c28284ab8d4a1c0a008c76309561eb42d68523041200446aa94150d320a9c24c88fa8f5b163c3698763095600441ca8f83233e0e9433787030d461b7a255c21d233e12aa3b1c08f0b1e1d8c00a80cb2aa91d8e08f821d22061a8c3b180248da7023c3698aaf0cee130a240c59d0a9a1202369c58f011e2b5c3698015062a2b2a369c21d09561684550464d8cea2ad2012d103004a19349c4408f9162023a291c0110da513be9f28cf8811f167c13a84cd011e50dca4b408f8b3e023c2618ab1292d130e2058302895710dc2e1811f2206130c46c86a30932078c27780a50a6e122c0258150811f09d426a84cd0b1e023c4fd821d00a22a7a047c4ab0b3e09d426a858f0b66023c4fa811f043a440c54d86a307960e2ca69408f811e005418a89f2811f10dc08f898b2206236435186ab0d5e06e404786ef03f20e8427085231dc912ae13a84d309aa281456f858f043a238c25547a9802a29323c4c2eb10511d4661c83c90b07156c2c146e78b8a047ca81898b0fe50a2621b85c307ca3554a0a86d3292617c40ef918f05121b9a391c5c31209163e2c78aeb0ab6230a369d4150d261a642d688d71aaa170c29d88408b1f09d42c784cd0b3e1b4a384d097212608cc08191030d461ce2347c98b0d1d1b4e36988bd15d11b4e45e8aab29b2)))) (q (q (ReplayFast.packedGroup 6 0x892024c0a928160122054c0a900920b5ca868ab30e7a1ca434e82f905122b9217cc73d0e521bc458289650b36161c3468aa50d3a0cf4a7a817b0f021e1484b88110dc2539ca498623033642c41288b090dca0d7216bc049015247ec16b8ab30152543402442d7959e2b740548aff00921cf458292c7161216ec0ca8aa51a921e0484b909318120be439c40a985ae2bbc0248aff0152280c11e8ae507220d44a8e87d70f8a0ccc8a8435180922bfc0548a03047a2b941a4caef10722aca16bcaff009202a45018aef06362b72054c2d701522bbc3c4847f154a034423887830fb24b7442f42d795de2b3c1e480a905de0b5c8fc87d721261dda16bcaef159e0f2455992dd2a4d051e6dd87348153051c56782d715de2b741f1869d27822a942d383cb25ba47e443f87c10fae03440b49093061a0ba4a02833307762c24572811f121602a216bcadd028e2b3c34e8ab315de0b5c552883915ca0bac3c08abf238a11c2179c78308e10b5e2d684f101e622fc0b482e70de2094c1b28ae5078e0e44a8e90b906a1051e56e831515dd012602482d705e6280c1a4858b15ba051c33090ed156519861f382b72a6e0cc411e8ae5250209dc3fb458b80920bcc501831f16190d2602482d705e6280c11e8ae5161a2b3c1e6834915660c649534349847a2b949418add07ce4552179c2d714fe012416b8aff161a2acc1a48aa50e222b3c17983e7056e4a04330858b01aa17f413f87f313011986a9b80010dd621ba179cb0d0e222b3c2dd85a704060f6456e944f10e221dc3c1879518120bcc55f854315ca39841cb82ec8a870f3ca1d42ed8ee20bb44c9434980922acc02482d727822b3c586831915ba2afc1f392f527d22b9216bc04905ae534450142d780922bbc58682d706924f0455290ed15ba36fc6f9434980922c341918ace85af012416b8ab3161a2bbc1918acf161a3ecc57793c1154a0f2c2dd86c325ba534a16bc743009350bc02482d715e22b445808349154e10161c58d4686930b5c568834915be0c54578434985ae2bc441f8ab51a7a1f5c2a142d785ae0d24563831915a50d2616b8323063a2b0a16bc2d7158e0d2419289f886930b5c9cb8aab15d62b1c1a4871115390d2655d85a9024244bc1a48155016215b21a4caeb0d4e2bb429d834915d10b5e16b8405107e518486880e906462aa455b8d3d0fae54745628d7f05150b5e16b832315950b5e16b840488e3169c8fa42d786462a6437a83cb0fae1f6484b87830b4e3524a7f821700660b5a202c323064e27ca024c049080a2b02024c049080a2b7c5788b0108e24f6418d8a0488e32bc456f8aa70b4e0c6c502945308e22ad43d687d90f0647d40688657823e054a238c3cb08e20fc4a8e82eb07022b9c3c095bd0ee111c63eb87d9212e1e0c604947d23e91016024840515d60c7456b44058092514c20293d90e1904fe2b0916e80bf478c10b404980922b04024884115760c9c4f840499082051c0248b0115e228141f186570b520e2ca9a8aa700be2ad49758b0b0cea4fc42de810310e221cc43c87ff0f921f7c8fc951d07522b9c09b813f06f6098413b86b1160e0c3c34485a308e209ba024c84110860f8c330805f1082195c15b884913f22aac26b867527e2040c43b865d0f2a539c0cd80490ac200041408ae92192146c35b404993f2493c2ff843f00922ba4110865f10d92126420865707c60c9c15b865d0d4e0a044fd865f000243247c5841313fd1986420866110872bac19389fc90834e5c9ec8841272e4f643308aeb1542208c5574841956a53cc3d64661a8a6101633084048a6314b429884e910aa531a418c0b123bd20b63618fc290030d5c98347f387c61a7c311872e880b10143f984cf0cbe3ea4400864700012016815905d08ca3a02400c3e30ce24cc434f808a880b0f8c15b8281080a20144008f870cbe3ea433c8657250e19c4325864911fe0c3c7cb90bd22f2113c9be8e4a8caf0f8c4164405a72e04840aa815301a2101426788ff0cae20c433c86710542093a418c4cf2a651ade2678e548caf1adc32b84c4905b1a7c01b440595d22a7c2028aac900b133c26b89fa90032ba419389fa8ffb2a74576817b15c11fce574831d15a9195e32b830e8e1b1fcc569870d13e91fce18e831f13f10b5e460813305de4e5c16b8aa88eef1c043bb42d7a9ce0b5c6044777a80a2c249cb8ada8e071c0c5ad817516f11c0e0b881731979090e1f482428bcb196c36a85e48ddf52fca024411808e10420d1c1a3215d1b061dd95108197032c531419d833a339233bca171a92293a2f1c39314c9067637b819c8ab70efc1da836a8a2729246a48a10848716b4a53824328c1120608e94bb29dd0fd6a5385128233004432e40b582361fca008c22702320fd45758011002a2b2c19089fc802300441fa82270cee0fd4113811915d6525c1c593fd1b26155ca4288790fbe120442f80b480230044113811907ea2bac2ad87890ba62b2a2adc3f5044e0464575805115410fd61fa85e3002a156a356c3c9078e311a2f1c0110e021c0c9e0855b844e156c4308ba70ba70f244b1455b802243b408c8227178e04642ad86c089bf136466744c387920f2c59e407d82421acc262925b00fa0c3a08cc5d3044e046458085b3098600544fe8acb09be52245508805155e34f42f144c38ba6089c08c80110e02) (q (ReplayFast.packedGroup 6 0x22345e085811642227e40b8be28b0322345598bc107260f34436889307ce0f64103946117ba05a41ac8333078a0abc5f185550dee168c2c04893911a224618c8bb4911b2184024488b84aa320a442c8a11a92340243ec319190521b634d8aef10c721845e6484f8632323a3f3c19f071a3ce23d6c31918051e4e2a488468d371e4c34d8d068f13224c9f9885687571bec1d547319d760d3234dc3ef0136071c34d92dd0f2631e45f587430f121cc23c9c3ef0136071c96e869b06462eac3a1856f0f13355410e94610e0a567c80c473197161c562d380e306bd1a6e1f78861013519061e48f2c8b2f384c1d493e68adf2d0c8ea8c7080370f942d6941700350c1e04d816f035a208c18344058aca122a1ffcda105761bec7ef430780924f045b083070a862c821a9c50d07fe376a183c38b27e221cc3a9869d060e1bc437e86fb0e2a096ca654307a7821a74aa88b30855702bc71441ad867a5494024816f27820c1c1a985a7067a549420293ad080a0aac05081ac880b0f1c5da8be3039a1eec3c442ab8e3e0aaa1a9cb210b2e2cc2183c3c72a4d0af610183c716a60ccc2dd934f0e690aae5f3959b17c505be2b7804902de0aac6269471243e19043c942ab809215bc0b78405031d06c68768bc0831f063c0d883df28e20e2c5908209215a53bc1f58b87033654041988b31045e0f1415e828483632d845e085ad07ca088c86894ef036212720c7c18f07be51c41c593f110e61f243a98b31015a0e6c155833106a50aae1be837b033609dc0fd82ab0a6e1f9a0c7cb610d3630320b7c33d2a4a1cc41998683168605bc5d590ad29de561463a416f878e37240c7830702dd1cc619e95251a8e0cf4a9287310d062cc2398c69b0d530ccc1a58b21215a53bcac28b8686970f1c10185bb27e250ec43887bd257a0d2a34dc5ad07ca088c8688d7f09391a0e2d683e50446434424e8095282515be0248683027b30fc1c5869b0b5a0f941119471194205a464185a30dee25842b787bb194a424c09e90788d37351c5a9468380921a0c10d831507162fdc056871f2a522eaa10dc31504351a0e1c1866186660f1c18686a88b2f02b438f44818b5a0f94111816907060ccc1e3830d0f761eb21a9d475224204541a9421b968651c4626409b8436337404d848117b9150e0d6811f01e202840a644819a0e43b418e8c9a8137086c66e8d07009216ec9758d05064631ac9e08b7d07960c7464d809b29a61a8c0c7409b870632fc04d8c2485e70adc240421f82360532079c0f307c2087c0c088071b3a053437082478236009a10dc21b048e3052124c2b721820b8ca7d814c848f086c0248247049243b45e693c116da4fc443888730f7a437c4278ce7013632c4a9288628493086c0248247015a09244458bcc8493086c02485bb19d6323c12393c116da08040568743289e21cc3e482d719620e6c13093691085091e1239457191d091e62c831919d5086e10d8c31048e1bac1c590ed05de4f040998b3104922e6a144c121097d06b65f99503077606b40d8828503a61a6a123c247186109261018596848f0c8c5fb418d8e86063210dc04905120bcc9e0824721da2c842d390ed27822c841c595c301a2048410d424787c64f0410187430a86091c12445438b7608a4330838b031e026c351868316c10bce2a1886d17d642b4a77811d1a1e06b40d8821b280a1cc4068887105e62e2a436c54310fa42b432e45438a8631e41e486408a8704cc10182ef0e861ddc442886c8513012414485429117540c08f81ad03621e5e0e9814c8a87150c5f593ad0b1e343a2a1c31d176a11c69d6865c851301242a193c10f2e222c6538289107211c4a7f8ccd01a205a437a488b840604cc18e88858716165a3cbcb8b063a2d4a17dc2fb06f5165e1e5885f0fb252442cb46418b761e5a2cbc5bb0796169c42f95c317e21f043eb80e102b2425c0048232813736b404d42498b4e22142cb42478796091c124874d0c8122161e583812b8605bc068828f2215165e09082ef02660e2c2dd83cb0b4e570c77287c10b2e2fc243ec32317551e5e0c7838b0f2d21b61918b428a8721b418e854318f121b62a18c3e8027004c0fd48638666338c42bc3cf12bd210e15688430545214e1e78e190dee536a427c50d19c51206a7783eb023a06b40d8848103a6086a425c095004d21263c490d71c310ace15993f50f11026e15b809a9087192c42190fa857f046c15f478982f61e22421c0b50ce121063a48d9a8fef060c0c580268f5b31c43c4c6f712c11dde2d690a9031b5054a208d548137026c0c6470d902e338a37ac26107362652375c31d18051b8615c869a8d6f0eec1dc839b22d51ac62b294dc8cc32c845c385b9071606a49f383a917e1177e62c80e316d9162e12382490f95150e2a18c8f0646329a2a1c319062a33aa278c5a90bbd138e21b918721310f76a81811f2ac2497c932925687831584244435d899e197c26284e320dd0d56267865f0d990d4639482090d3a4da41ab86fb08320eec6e886650dc10be62e283c085e3046ca3d42eba18e0adc1f3953721a2529ca30815d06aa22342b442d7870e150c19982f0831f16ec1c586750e6a040c4398879061e1f243ef8277031e0dea144c2eb0f01089688791190dc107fe1ef872b0e5a1bf437d81ff03be1b7c325830e81530f746d181850612) (ReplayFast.packedGroup 6 0x1d5c84b838d24923ce44f18081010a1ec40a681412a1a04f439e86851c1e2ed415887cb06ee05340a0950d176a0ac40cd813d0e7a533c02481610d0a383c0a8810302360c0435186df173619bc33283970ae243ec8084151829a2f7409e83df0d1e05445ea8571044a37d420981f91fe1056e09e814d0282543439e94cf00921a14590819f071a539c3c887c906fe09dc0ad85bb29ce1e5443b87390f221f241bf82f716a505860df8e070ad61c147a685490e9905060c7813d02c20a2c0e38cdd25ba53040a08b6d07a2077ca19822c83bf04f40a08b6d0b4e177c3c087870f0a424c40187530e6a1ccc2bd86a3023e440c6cf925f098a335424b843f0aba0b3438c8689095a117c257418f82c20a2c0e392dd07920fc43eb87c5029a0d240ef8def031d077e1e483f10fae424c399834b0fb21e0c44282ef0d4604f40a6811f220651fc6cf810f098a497c5ba81f9092e10fc166855d03be075c700851b0c990d2e1e4839507e21f5c3ec90930f0650146828d49170d0d263d6813c85170584238804883ff1f940aa416182c22f3466e888d027a51c43888b6c83630d4c08191211829058609e8161038e51c40b78b7d10462f720b0c04925ba05841e483f110c21f64590957b17b9058696e8049062a16b409e814d036205840ff4205851651820ffc12103fd05860a683c9027a0fc43eb87d90fb6424c3ff8753280a19045ee8be70e661cd45f186a30af616bc2aa85e528220814a3f925b09322f54344816101a2535a0d8c8611769063e64d871516a5056e3598882827b056c09e818f029a1cf49ca8bf6831f04f40ad81c718b205bc635413d82b605340c7813d2a1a1cf41ec80bf273e4e541c08c0d1c1e2cc40d88c9b1942038c159c33310a506c615883cd06661f2c3dd8857185504f60c79525027a32c45b082b3190654a40d842b3862a32c209ed525031e0f341a4813d19c62db437b817b04020ccc1a687890f76339c3808c8f05621f2a09ec15b0692063c18a834b038e05bc680813d056642b4682434b82b654943548b5286930f34a92818f0692338c5e68b6d0dee05ec199875d06990d260c7815b069220e45f1884901a251d45cd4349aa4a0d2c590421b8b4a234a0cac83d29e9063e0ad814d07ca51840b4818f0e7a02fc9df939f0702303460183cd06661cc42be87ba831f056c10781951962063c10d8c82832b056c1a4813d032a056a1a4c68302b506561e690d128c203a40e382ef0562213c3d5886d035a2f3209ecc8f027a326a0adc7e7029a0d24024950d1756067c626838518e215540ad8cf31685056e0a6834900921f9c63885552a1a1cf42d6928b1aaa54eca87815b03291f9e0a6834910760124a86886316c22f0466283d10fcd218e0248847110a1e043c290970f7e492470581f6908f0954590483b80921cf4a8685ad25163b5c6aa950f017e529c0b486f1231e0e04423883b1989211e1e68333069a1eec3e2857d1b8e2ed22bec2b10af91d36423874c907715540cac1950e9b15ac7038f4c86930d243a68c59159e2d0c626881faa3a1f5c4c790ce8e9b0d243a68cb115ca1f765b093e519891d363a68aef06922db4199838519c6214c2ef8cdc89eb169c27a474d86920e843ee838f0326207c6bc83330e9a20ea3eecaa5102e2c123a6c3cd0f7a50d43a644818326207c77d434986922b3c62684810fba1c043798c7489030d246268c59090230fa3eecc4d18b220e45d543498fba0d246588ae50c822f021a4d2dd0fba0d2443183cd07e21f643de82550b962f8a3eec21d0cb91a6e55f8b31294a30ba116cb6d0bbe169c10c414d829a30c40a68c79112622d4a388b8b07a2080434d8ceb288a329c158839907b202b48488ebf07722fac11793f11a1a21c443988770e9a437c3a987950a1a343c3ee88a1117a0dcca61822c914336b445048bd9a1a33fc4c39109115e154438c48b5829a2c346188893029a1a6c675909125ea0fa4653838d17d64fc40cf887310ee1f243ca837f05ea08b2449c14d18621a6c0a68ceb116a31e466683cd07b20e74a2c8ebf1126329c5f58e0f2b4122d60a68ccd161a31e41e6869b19d622f465382b1116a29fc5f548bd8de6343c380825517d522d619982032852371a458d40527e230bc6a78b9a914f0ccc60648a1ab06045442d4891870e320a43ec853194121be348929e90db2f74427c2030b7650ea0a6c69b029a213c53f8c58909f213c53f814c909f0534876884e8f5b050432e45819a9e19720a6c14d0d3631642c087ad288a30fc5d585bb289e21dc3ca8233020644845fb47ad829a1a6c62c83d90b021eb4a2c8bf68f5b053461f8581175631ac352944f21e621c40cd878317ee313434d8c59073a02b444981f3168605a42d3835a829b053443685810d362f34a228890829b21b42c0814d038e511404d414d8f5a1604436884f07320f7ca3880ad21220ee4117814c8fbb0f7c1b482ad05461bf437d864b10de43ec3ee8670829b000433a865d2396040c2e19103029a261ca5980fe909f1a6c427486d8b021a6c4368bcd07b20c645da9459173521b62c0887d10da0f641f3945927d2303243ec87d28e63032161c2c3255e421a43ec58110da0e74449887d27de2d4c3888c9a912702b400d946121a20a8c24e807502a921b60e3809a8b0353342c08893111a21b497a8b9a8b03))) (q (ReplayFast.packedGroup 6 0x47c9d695032242066c2d9873510e6437c6098a5f1821096e08c85810b0619746d681b3291a09c41dc83b1045e2fb2124c54d16d109061c68716845b15044e941df8b62077c9fe41d7845a075a11cc0a302ad08b62388118844b15042a68b8083bf21cc86f940f2a05075e0eb81df14aa0c842c18c3283bf075c0ef811928e2546c4888a5c83bf075c2c181df043f51c408c41df87de5714190891b1871075e18d81d7062a160c52341d7863604642c183ef019651c4a8d94970cba14dc1ef81b317f6512421b896b083e161c20b41c5a80a206452f411d81f204720e0d10d091906c6007800b0389068e7d584551f3903e60d180f91009068e22e846908d639b20a0cfb71ca20754782411d914a39fa042cfab1f82117c7c6407d814a02640134073810a0f8c03e81b1041201cc15b89bd023a0fac01d8ddf0f4a0c2c71580f103a6194413f80790d2e179c40095a680e706c453f8072827b050440c882082230704a81407383be02140d893c100fa01cc0e383e32756068c0eb869d0e52235c1ab85870b0a07e41d2821f027a04441dd82e901d6078c0b3850a82230824a9b81110572078a088c1670222090210fd35b020237fc17241f981e237120ebc1df03ad068e04281b100fa1d0c34e81f90df61bf40d1413d838e1c142b5813d202907e6039808503624f040ef81c700fa1d0c1d2869d07c627b413581f906d60ee41df833505d2044407584030d3653020fcc07d010a01cc0e381df0e864f041d2869d13da09ac369859b07c604040fc83bb05d20344598835f182907e604286d30b0a12c40d841df810a01f40d881f906a201f40428261278201cc0e392dd03be087c1168cdd19c6169c0b98224845b182c8ea87d725823432112c7c119d6338ca11855510e221cc3c1877b0f921d4c77981dd0e320ea4a7e421f96da0c745c541f9810a01f413081b10e861a7420c91bd1a260ae407882f90cb9077e6478b5323aa32820d8c07d0362077c73081f900e5077e04281b100fa01cc0e381df03f321845cd41dfa7820f8c13083970ee20db407881df066a06420efc39722d60eec84841b180e6071c04292dd278206c4430807283af30543758c3083632f3459091d517c501f603e8a7f00e63a6c039808500fa4f04423838503620f9c199889f281209dc94041b180fa01cc0d88a7f1d3506c6042807d278201cc53f8385108e06c44458bb483630f3c0e682550f0251dc5ee413d838e1e4a03ec07d027a32c43868b6c80fb01f409e87dd00e5068e08f825104b61b6c04dc649098901f6039838f027a071c1d081c70326120477d950916c101ce042809b07c60124039873d02a24e5436083fa80e7021404d869d00fa01ca0a6c095022f159443d4073810a026c024814d0346045c671807301e2150c0c78bcd0362339a039c0850136338c34e83e305ce0ba4039826b179a06c46738dad02b7056c85d41ada4ae131436986ab0d5e075a0b0c69d1b5a074c08d844128fe495c35586af0599045e0428049029a05842a181ac80e70b9c174826b07760ae414284b10472163408b87f700e506b6042809b1736068e34e8419015a0e6c1ff8a3e82c302149e0830710462df20a6c08501361a740a6807d80fa1f320a6c085009205342a18160829b068c0a68c14834705341838c2482c32f340b08bdc829b02140248543278251d4068814c82c306b45e0414daa4a05848888b21057a2d8204dc09b0092053405f839905f9053604d8049029a0e64042908f07721adc1f4944503064b6c2fb818f173622c440c81a2831f36b40c7809503a5068e615850d185d063e0758dad105e491c15f81d283070f8c38e8e2506d20dac16f818302df1b84013815b812a087a0a6c08507c6026c024814d056e0f9ca2c81211cce464c0378154829b0534068815b1862026c53f8085278205ba0adc14d010a4f04068815b17163334199838710a634320adc085013601240a6815b21de344c1328253077a0eec1ce8a7f01e203ac06893c1031e068c5908bc106660e1c4298be283471a940568e0f010a0f8c2dd944f10e221cc3de87c921be1d4c0ef85870b0a4e0c0d18cbf198a1434664882f0bd6261c65c85350cbe104c86491cb2081068e0d186f705ae2e0a0efc0ad010a0f8c39786f103461974153882f0b2607ec2f585370e2632e20d1c333070e0d3ca0f871682b729fc04293c10d3e0b7c0ad8c3101a205be0b7818f96a6320c448833310f905be7078b9b0b76513c43987c902dd056e1ce80ad1085053604283e3013601240ad809b0092053404292db073a0b9c1f182e90a8a055c1f180a1012a0ff40f292250e5e161c039414d8d1205320b7cb3105ae30320a6c049029a51d4618414d8092026c04293c10a8a05bc5a988911906325c199865f029a32820b7c54514fe51d45cd86a5289e21d43aa8c2506aa307a010c73d017e00841b0416196da338ca9282b31961056ea2c81210491053642b93f50e3504f69e08085827a0534042815b02c2543439e8c7117561a145a18173033e15541c685bb28850586042815b18b221845d58395069215ba0adc08518d604f40a6804902a205bc62c41518e7a533a0a0c5b7034502160a6813d02821cf4a6780492a1a056c1e880851a022f8c2d380e30cf64922042c14d027a050439e94cf009215540ad83d12a1a05841ef88850f02) (q (ReplayFast.packedGroup 6 0x228a124c53702b6097c2da83030b420922181c5b502c22d746f1931c84e3033400442258b6a0892124c5cf10561e0c124425b8cb2202a124c65923e9071628485d0831b0e1c199885082b707141248d7d291e43441f285ad1a860324a308181294e08240b085c90b8e184c1388f7f02b64e040c68d550da2043a124c7af0389077ea7a8783105615344b48694838b0714124865d1a9e43b40ef85b304b6315415fc3032915096e190831b1875077e876865d1a9e07140ef8a5d149e0c5453a4249838a077c50b8b3f21da0c5c5a741c5849216cc28181c48493096c32e8d4f049256ca12dd0ed03ae16cca2f951c844b0f1c45141df84b643b40ef8a7f275a075c1128c6f193e0c546704225840238dc112425ba1da075c0ef825b275a2e0212dd40510f21f7ca8e82be83bf43b40eb81df29ea1e0c3ec825b2a3a075a0efca7f21da4eb40ef8b6b16a20c545a04225a1da322c112931a857f29fc5b4425b94fe05840ef825b21da4eb466d8c5706ce323212dc1d7215a32ba112d3e118a907664069404838b43b40eb41a9835207120b0c33d02c200440eb822503b20464a388a091639089619e816103b2004408c94710a0e0894206857504b507662d0833d02c2103400841898b6a17442ff81d882c30464a3890ed02c2062410f824f292d06260b08189057e0d3a1a4c54110490afe411816103120464a2282a68313274c0b08b3f0b3a06220b0c2bf02c20d24876811906a2174c58b434982c243b415f821f06920f444b1434982320d4444d949682c343b415f834b06920c8c0b0434ba1da0afc08c834b06930afc876825e857f0d2415f85d302320d4448e8376857f208c1a4836b02320d442d09497121a103467085b519b20afc6a4435187be0e64183434986920d441af832317090d46411834986a20dfc1a48b6886ff16741a88119288a0dde124949686a30dac08c83510b6a0464203944519b10dae2a689d286c31594a82435f8b3a15341e485b50b9e0d5641987df23f10d4e2da8de30b9d0d46a228ce48013539c0048c08869f153459f42858a9a0a121a5d44511350d26a228118867715345cb43078e7a4a72180c67715090bf62898a7285f3153466c42a78a9a315212fc21f292d089ea70882a83f3010cab9418f87a2168410a415b8b5a3dfc45f406d80da14b200ac3d30fe1004e15b83db2105004632e815b00220054009418992222cfa0c1c4370cde124200ac151044d004e0c5801302b60044113839907a6062400a908f017e0ee41dd86b7030607e40c782e88313089ca3883990b3e06240dd825f054e35244888c72854f16d42cf87810f06425c41582312b6a173c0cd84cd0a6e07ec057854d19f1097e17e94968313167c49f81bb27621b12009c0110316075c2cf81bb12222f92008c15b00220544009402592222de2009c15b0022097c1cc8189233e525c1cc8537057a0a9c057801300490ae62a682b38aae33e2142c55718bd06266d68189288e03a40778309105e02540f9425f8022097c0c59471233e00541428a8906321ea2142c5b51bba1d6445c878f12861e0c30b425f82b6062c0eb825f00210286050884a84bf05442d98bdf128e21dc40994c517b105be21881fa82c315345f2415b8cba05bc0b0818b0022042412f8dad07be0a140ad8582850b167c49f82b305720f7c2da82850aae153418a8c5e8573167c4dd42b393760c54a97425f82de05840c581090566097c8cf82b913760af62a6855719d90ae61ef85b500220a1605781630c0a102a12fc31b062a1ea20b0c16f02120accadb801104be0a142c18161121a02bc0d6c16309f9058641a81030d3a07e41ed8dad02c206b43b782e8850b525c2a68b690e22315212fd5b704bd05be0eb818b02120a1400882b91b5a0be415e869d03f205840b742f980220ae41ef8dad05f2056e34e816103f2056c17442f985660c542bb8b10857300545d6428583ae2f1c44d95ae849f15345d4421f8b42167458e410b873602b41308da1049e210a084c18b043e0ae4084810b17121f8c2d089ba8217062c10f8109063a2dacaa785a1019a33a2084c2b903160a1410f810902160be400885370a9a155c67c8315086e02bc639849109161894214804b009e1bd461642fd8a9a2e1217cd19f13750bde2d081798b3a2e12085c31d0315042615c821f02122dbc08585a10b6a172471988350b9e066c081882b0f06004466f86b11a92339466b8c5b082617d43a18f948213062c10f891d02f215340848cd882f30bdc0c540e181c205e410942f7923a033216bc4d309bd0ae60eb818b05720c746d78be4857b153418a8ba88573075c0c5821f179e247444d80cc856751c400842858cba0054065418b850a36bc64040138316045400942a78aca512a142c11903ae0acc14282a702a215042a68c9f0b6a51c415c854d0aae14dc1cc8dad192a512c0c5843710b60454a7542b991ca15342c18b4f14ba11e461d428585720a12159c11903ae0acc15c82bd11f90afe3848780857b1534a388823169d0ae62a68bb285670464153d4710cce525a142d5b31765096e0d48d1883af0a1453f82850232096c0eb811f2242301a142c2850232096c0eb858114c90a2e376833a850b0a142c08118850b096c0eb8cab0b3e13542558cac84cb1534656425b83ae046412d8a7f04c909ae2a08b9084cb) (ReplayFast.packedGroup 6 0x110429842a78aae32da135c0e90a6e07ec41794b4849f2f440dd8bae844b32d40c581bb1975017e113826b044a0024127805f054d0aa61f38dc880bf02bc1e685a11a7a1e0402f42a7856616d420382bc8507155c60d424f8272089c32e822500124f5c127839d1659093e12782aa84d7197411280090272056c113855717a6093c155839d0675093e0cd818c844f153400442258012056c0b0854d16ba2ef466385b5080e32f20a6c0af0aca12fc0ab80c501de20bc0fa849d029a10f42148669092107162da82270b9d045e86e8d22801304e4004873d017e09ac6e94009844a04e432e81610012006ca3090d102d212740688117038a080c127859f050621ac1a08cf88507167c2da868b09a60c642ac85cd10ee20aca2687ff101e1a8c25684950afe13fc60081210625093e4358c2284074344a30849d012a0e7415182ad050608820e2c203198e33040e28cba8407093c65e8cb50b3a1364160400985520894153813907b221ac0998009079a16d410183330c1e2d3ca2c8b2c854f08940b082a9049e0a9a154c2f7292d0a9e099800916b5089609c83d90cba056c0b0836728c2434428282a702d2034408b82a905f207141128bd685f32f94112c5b304490aa62828bdf019a2ec4a2c8b94854f2f0c16084d3177509aea3081ef1f7d093e2cf8750844b167c34584d30632173441587ff101e12b42bf84ff176651645cb41a996ba06a45af4139844a04e4629859f054e525a09cc139044a056cadb824f113616d417c854d05fa29d2127c225118504e61278139044a553c08b890c849f0c0c11295b70272056c0b0946121a205a4068826b022e093c2da85cf10561ef41548cd10683133416042a9838a32a41e686f7246a42ca135c13928c2434424e8303044a56dc0ad81610552173c415880f016a51840b4826b1952334c48f8cd0860704e4112815b02c22f1c6558cd90b6a0f3437b94c5105651843de8169216907060e086da84d70aa42cf826b099a1734414909328c243440b480d1038a501467042a98b6216d45e5424f979207145e242258552089412785b50ba6167c18188810ba2173c26a952e8607167c112824f0b6a174c0b08a4705fb135453342a9849e174c15442c98b3e352c2e884d514a5089609c824f0b6a174c154859f044a0f1c1648117050a228a164c3c70b6a0d2445142258ba6093c2da897304490aa60b086ad188e319c2ce8022849f174c0ad8ba70b3e093c0b083031741097e26688de8463155c266894c822f5184868849d012a14ec08b41c58b3e1334209854b038a20ac2e6857b0af212a20e2c7ff101e5452011c5b50045065e2d885411145063e2a6855719e906262e1865c8273063c0c48139020607142da8161032e0dda0e2c1890461065e3c090970465063e0ad8189162e16d409c81030466425c41494c516d1062609c810302c2065c10085a1079606240c785b50d0e08cc3c790970f061f5c84291f510be07146a482c9068229a20e2c197031e16d409c81030466425c3eb868703120584a8e8a46831f065c0ad8161031e2e840e2818f02b60584a8e8ba0838b1f643c194f51751063e0c4819702b60584190818e831304e40c481c4849331cc2698c66831316d40818233212e1f5c09081892a3a425c41485b5044b0584a628c48838b065c09c815b02420924112815b038908960ad81970272048412482252a3909260b08ba1062a062a112c7d90f0610220e2c1df1751065e09c810302b605840cb82250b6a08cc84b87d7038a282c59e859f116d08961548a06832f04e4081834b0b6a065a0e2c3c906420fc41c88a0e832f08cc84b87d702c204840c4951d166d062618a951d031504e60ad8161044a062412485a102722e8c5248c53188616d426a81c48273056c1128189049203f412f85b5032e0364a448e9d11ba135409c80b3181d065e2da85a105fa1e0c41585cf0a6e065c2ff865c84bf05845db8a270baa2f1a124c189044a284459c80fd16ce135406e8eac8313056c0b0825f03121a1c1908ba70baa2e820c4c25f0b42089412485b502c20d3c52388810b9e14dc52681890cb90d3e112824904be058441c86b514d1092612f82250491097e0ad825f05520c844138b3c85530c84588425f844a28540ad8a0704be1334509865d0aca17fa12fc5b52a363792124c15b02c2063e51281df1459008e1c8802281bf155c5ac40098b6a16842e780cd1052425ca73882b0f0616841e8818f0552037c0ac90970406162c004422582c20894118824916d231549d8836a84931534112891d292d08c60ad816106bd0896124825f1046467c118834f02c2089459b4231a33e08c41aa8b79044a15045c088810b6a174426685ff16e50d562da823111025312118c5b502c22d741aa819b0462425c1c1435582c22d745ad85b506aa222429c8b590d622d7a1c1c82929890d561e4835486ff22046a543538a82330a12fc15b0696097c1a9815b06fe2ea45ec83831a8d0dfe0ef835382b605841a8c54d17790d2e0ad8dd502b605841a58b148493056c0b08537233e09241a983510b6a173c415878306ed0d4e1248537233e056c1a98b1686ef0dac62a94f518850dae6a4818f19b205ec6554249a33e14dc1b585b50b9e20cc3ef951d04910dae29b836782b6097a1afcb1706a32edc0ef8bc88697087c181c3c70b66))))) (q (q (q (ReplayFast.packedGroup 6 0xd45ed8be909a601e41ce8b9880a3008401280130b4200242e4874300a2033c0c580df002203ac6598265019903ae2da831d02ee332c1f1840a819f008402888390026077c6458ce503763362028c021001201440c580cf01be0422067c13917860c745db40518026077c00480210a862ecc5f2831d03762f1a010c0090042009400480af019e06b40c5801300a2009405785a1137614dc2a683530306302a06fc22d0025033e0288013004a002405785a103be033c2068ce10aca10dc8b788bb09221894274866304a1033e1c88fdc80a300240108009004a02bc0288139035a0d4406740518012009400981df0a862f2400485430026077c1e7869d015e16841c895c3032e0344173935122ee2f82012c0130012009406f80eb05e60144a2288f30cf20f9c15b85a1081a045c2fe953702ca053460280f32502134c29b90e3117633ba0a6c27117a1045e5eb8dc91975014601280df001203ac179801300a205342d0882305ae380a075c0df004a004c2d0811701d61034008824f0b4208949fe88710cea1e0c081825a81d729fc0754117804a004c2d082b9292d0146009805119ad03ce2d985a1022d009601280f2829b01445e240f380120084075c0df02b6004c2d0840d002203ac079818b1376153415340f381d6077c4118cd081d7168420680111772077c5e940df8aae033e4e98013801203cc06f8009002602bc0ab80f101d602d401a8543097e040c0a680cf02f206340b181a8831b00240d68b5682f32c5458b816382c6533a067c0090026037c057815701e212fc0bc866f031a033c87792f326ee07020c6c0090026150c06f80af097e040c0ab80f101d602d401a814d02f206343378b6b14321a8ca15418da77e2c5a0bcc0df015e00242a1815701e203ac05a8035161e520c597414d8012053433a81ad162905362d983c70722550458f826b1639044e1cd87f70c55037e004854301be2c645b8859f1652448408193d71069037e00485430462570458d8b2b2242040c9f540258d66048489094508047071412340138012008c9e080250b1e4ff40008b8910e621dc6a787c90f2a2c8c604801302060ccc1c3837b04ee399c5aa91cb003d009601280df02260a140a640df8012037c012c0090046431c1f38025043e0e04940827727fa0ccc9e14079831a01e4160414d8012008c9e083d5169a513c1998387031a21cc9f3819b16561d4c5bd839d015a43bc15583bb05022dc4ae08987115e1c6206fc1790b6a4f040c581c504be167c269944f10ee204c2e6828301be05342a280b516be03c401ac4eb00690a0e2a0801084bf2d6c0858b2a843f0024a2293c116b6167c26982c10a9a2d720bcc00900464f040898b2310122cca089c009004600969e08a7f043d008e01180f30011008e0118025162e2dbc1428b66804b008c00482f316922dbc0dd8b668047044c12f8b23004a05e41e380231709097e0898025275a38dc5c44113804a20e4012811300120c742a18b12822700241798b1b0b660dfa012c283004a004e5b18b7f0b3e004c20680108027167c004801325d62e246d68113170a28049758b891a7a20a412f85ff16ed009614185b5004a25cc6a5428589a61b5a012d19f00490a0e00481391646087e58d821f04e3134c6c940b58a8a02d40e9426b8a7a5192124c3bf1001089e2db86ee82df15440b740e18b46038207cc53701f1080e34c94e2802703c400941e187b20c1a01dc2090075075e0c58c8280230cf4008416582ca0a2a0e2c0eb0dc106c610488e0831f170c46641778b7618120b7c4cf088d05b61f1951082c30f8c1b6415b8a86002209cc2f303ad04a67638f5480f3066c094400982da00240ad8daf175201e452785b502c2312409c873d18ce167c49f84d50ba230ec41583e70f0643a44d08b3e82db00246d7807902b62ea42da8de30592319a03cc0091b5e04e403c873d272a2fd203cc0091b5e31cc09c816102da2cfc633824900f218e20b6c00902b636bc5d4816d0a6e0a14304834882db00240ad8daf1752058462483cf0b4204cc2da895b038a173c0b6817710561e0c10b85b50b42173c414909704e101fea87800080f314dc03c82848013063c0b7813900fe36bc004815b0e7a4efc8fd8d7d172e3b7c0828c00831f05bc03f813907ae36bc18b818f19465164616418f864a05be09c8daf001205bc9df8a3c82df0024add8daf00122a3c0b784d3150905be0048daf151e0b040b7831914b905be004807f02720f5ca2c8e3c829b16d44d5407f9b5e00240ad816100fe05342da82bf233e21345bc414d82c2056c0048daf00fe4ec4180407f945a2ef458e85d517b101ee24c8d9e80bf0ac444c40098272002429b805f00f6089c0b780af097e05340ab807f073a1504614416f801204e402f8227277e0a0a03fc0af02de512a03dc13900be002429b815b0e7a4e5403d854d050501ee05784bf02ae031407f8047009607d48b781b080bf002429b813902c2017c0c78079815e0f5c1039461294e434429d8777030203a41848079073a07841f98359078a0b0c089843b091e01fc325867280f351840c090d1061214ec00d80af03f601e403d848f054619cc4379493117d063e00482b90272017c0b0801b28c2529c868820303020c2404a826b03c214dc18c854d0a82063c15e855719290af608982b38b86) (q (ReplayFast.packedGroup 6 0x3e4200fc63d00ca091407b8799213e1dd43a2827d0356030417782290262464400f40f780ca124c30a863d048a44ec99f9353058a0e7c40e881b0e92427c3ba80c104fa48e40d5802701ee0bbc74e822924e10e7e1a48457073e3e3438e8f94873f18bc2998f9d0e3a3e921c1c3830f324cfc9a98fcd084a3ad21c1c63d00ca091484f87750e8a09f491c81ab01820bbc76d822902610a9e153897b084d0a9ea8784f682f30a9c0bc8bc3030624c4659418382f22f0c1c18ae70b1e332c0c193ad14dd060e0bc818317850e0e1c1858f19950e0e1ca8cc70aaa0fbc0e383a1198e0a9c48a856119760e0c5b184a71ee2104c6604383838e083ca8940098012229a024c00900910dfe004848481af002406b4377801237321b6c00913a90dae0048ace86cf0024454435f801229821acc009187d0d560048bb486a7002456e435180122a521a7c00914ed0d2e0048a86869300242af4341801233da19dc0091a010c4e0048be2861300246504307801231d2181c00919f50c060048d0e85fb00245ea42f980122c8217bc00917810bce0048bcc85af00245f542c9801228ba161c00919b90b060048cd4857f002467542bd8012313215cc009197d0ad60048a6c8567002457242ab801232c2153c00919990a2e0048b0c8513002457c428580122942141c00917550a060048c6a84e3002462c426b801231e2132c00918e1097e0048c0c84b70024601425180122fda127c0091735092e0048b42848f00245b6423d80122dd211ac00916f908ce0048b608463002450d422d801230aa112c0091661087e0048c2483f7002461841df8012280a0e7c009193507360048b528383002465341bb8012323a0dac0091a0d06b60048b8a835300246864199801233c20cbc009150106360048cb8831700246314183a1da0c6c642417982f2218457341798b1e332c0048ccd02ef16a49dc416d92f643220b2cf111e3a113478b40c5818a052c86241638b5642a4076415b8cbe38220a8c555075d01360268ea6829b01c422241399aa2049e25a8514823b16ac6d14073801201ca07cc00919924bac5e040ed8cba51ac03c40e585420e7a03cc079002e197410385ad21a2195407280ed1aaa524c2f880b9044103b632e80790caa0394943801721a20f942d68d7d0d01039603c865507ca16b432e856501ca3554a4985f10271039632e856500f219543a186d50cc6421c45f814309d21b948d34079a8c201e40f581ef023a129c00b865d1afa523c07280f9024d03961c0811901c902e647d8d7d0192153a03cc0170cba01e46be948e80f3047486894a7002e03b403c94e9017101e608b8017023a006c03c40ed80120474253801700360534a9282ad01da05420a6c65d002e0474253814d00fe0544393827a82a3002460f414d80360ab209cc199118e1bfa08ec65d0aca518409c80170cba0534059811d0139053686894a728c2060442d80c90aca16b410381fb0a4e124209cc1eb2a31047608e812d80122902093c009197220e45ea40e58012338c5e680e519a904760048df681f3047407c8127100a118481b412788da52e208cc00919621bdc67141178012549203cc009054a09dc03c81171962338c5e68cd50dee03962a880e4822f00241908635189901e6004807880db01b4089c0090bd903b608e80f9201e119c7fe409d8012305203fc009274101e6536863514ed01b60048a7714a20c54530401780da1f4c32e83e1002e0adc1f394590b2a249c076882f025a01b400b90c703de518200bc06d0cba005c012c5630bb9005e004801700f20004036868d2a1e009200bc079002e000403687d30cba25ec214868d28c243443a3818101da15a421188f680f3005c036865d073a223c43388ea802f01b434680090cba159400b807f004b01e475d8c0c802f1974000851b0a2e01b43e98d4f0c060e749ca83b9002e009407692db1ac6468a00bc00100da543c1ce865d0aca005c9df90d1117e1a7c864824a80f3002497286791f8901b603681cf100e005c03c823500f201b432e8563039e06d415940798cba01b40e781b507c216ac11190890ac6081c0c393b70ca613a403c950f255e022a036c06d0012027432e82b707c2049ca6888ab0d3a1f343599307119618c401886ff0dd2009204ec11700da51840c090d10ad205a429d865d030e002404e811317822f745f1878d17a90276220809d0809045e0048c8f00da061c985406d801229b45468a7728c2060486885690cba24040c385c3088228bc45594930b7601b429b946482270c6c41c81d6821700249858c8e818f031ca304109801208f2079c009151903ae0048ce281bf002466240cf870e0732066c00929a1031e86883e50b5a081c06340b58b6e09aa03cd3790c01003e39e815100f1002608c8009001e160a057c0af151e0c8463940af864e0c8c5274079856a4e541dd816c80a30ac49ce4035a92646ca012c82f28ba009a010c7fd08ea004e0b8817516d1003e0128289001d004600e8112801f00940078607097d003e0048051027200940e280b5001e00d40098011177d004e004802100a216cc09c80130b421504a0288771026173403c84d31776042c5ca40799786042c5ce4051804a01442da80130b4212fc2a2810301a208cc8ee880a80a3037c00480510042009405780130b42071453f80b5001e) (ReplayFast.packedGroup 6 0x33c03690ed056209ac18f8358856308041e88d490f020c940e082b1273a05e20fac03b00a206b412590ed063207320d9c0db01ba092a01dc051007606cc09781f5019a033a0fac0cf00f201242e283e924d207d427a81cc83eb0e1419981f5079e2684186878083eb06b4a1191832a5506ce02880cf0b8a429c066403b80a2033c0368079009206cc1c681f511d204bc878803b03361a8c19891850e6507d60bc831f03ad06ce036823300f2012406787d105550146067806d00a206cc91481d703ea08be18d82aa83eb0f8c0fa41b380da033c15e81b306420aaa0d9c73d00da08cc06782bd1a921e043e280bf070237bc15e831703ad01460d9822f06fa43b406783cf125e1e04100950d03760144138437d819e01e4024822f079e24bc3c080db04020f8c34e817d273a094c15782e4845f06cca86824683eb1cf495441b380f2012406790ed03660c6c0e641b3871e54d2067c06d00f201cc15a81df019e08c407985550dee06cc432824083671f0c0fb40cf80e6090c1a7807903be01b415a838f019e066c199837d0f8e1ef41d680f2819f01cc121834f00da0ad41e3807903be23a41af80cf0fae2722036c073021201b41f49091025901b68768131036605a4084834f03ea1e6c03641b3821203cc1a7807903be04c48ea94610461056ea3880ec80f3353c85693ad036614dc2b1856502b652341dd83b1291e08bc0f183f300da01e4131869d22f20ba21f9cd4f215a4eb40d985630aca52341d883bb0a6e056ca8b806c82b7045c066835f032e056c065422f836652341d883b9291e158c9d690ad1a9e36b4115822f03c50b1e5a5831d16ed06ce0d985c509f506ce6a793ad036601e407581b3215a0fcc16381d707e642b4a8e87d90f0653d418482c707e7353c9d681b300f2045c85682330cc207321f0c81706110b1e1e581b31a9e4eb408b83f10fb21e0c18d82b529ea03ca0fac23128f203ca0d9c3e10366523c16381f487c3523c6d693ad215a08ac0538d4f03c50f7611882b5102e03ca075c2ab048e205c075437786ee3fec7fe84691ffd0dde1bb900908be403a1bbc46308ba402a0f1c377025906de0e2811f17e6540c1dd81b70372078c9be879687a73d3c74b81c91e550efe2d487f2877b3d5424f8f508767110421d856c837b06f413e43a387463d7430d8f508747187c30e8f90811b15b405d844128fe4ad4901808d0e450e7e7a28f4308923cfa1c1c58f19f90d462c4928c860f158c13dc58f171106d64308048836306c466f942f036906c60d8804904f6032c0da827516fe21845ef883f0636327213dc1b504f62f7c13a8b7f27b231b41e481b11e5a012213ac1b104ea012213dc27b0a6e06c4024830716fe0f2c1c49503033645046814307836a4e5c64e93d9062a31b213dc1b1009206d4a1e8b7f04eb4f9468141b1836a05dc32e4185a8c6012207ac0f5030a15241c18be4830b0e242cb415182f205d45c240f581ea14fc5c280cb272e4f64651831518e503d629f81a881970d440a88a31019624c453c40cb82a228c432e835107de0c1c5028275143a20fc868818501ea032a0c2c3510b5219740a88a31060e281413a8a1d28c24344a53838b07de170411d9099036208ac29d8a8326d6126c0c284eb096a0e8429a816d04f50c1e0bb835082a32184502835102a2086e012865c82a3054453c8307143a0e4410d8a8e860f21845028151067a03b213ad3e5151d089e2aa85bb28c907662de84f082a30d442dd822714f207645478a1d0cba0094502817302a1089e0ec8823143907661a8817928c62184502414f8b52500a09ec2bd06d61bcc183402f80e600bc18e839e805f01cc53f950303360e7c35283a315d200bc668821d16ca05cc0dc81b7023e508c439877b063231442d481d3225e053c29b838d0102076a017ccd3076604f4410853710e6437c3a986f3044e143c273838d04ea00bc0ec861122da216437c43a380e629fc1cf854307450ece1ee912e875f0c741d1c31918a10e7e53f82cb88e24e5c165839f15b2322c64f940510f21f7c3058323169e4f6461d439faa060d764bf91f2859711c402482cb0b1e0e8c1d795030336047c9cb86bb0b52514c84c912f073e147c28e8b4d06ba2d2a1d7c2cb0b1e08741d1d39707462d449ec832318790e8e9cb847127ca2b6a1cfc3cb29310b2ea8193970b52514c8978c89272e11c456985550706323408f82ca8707139411342cb8d76158428f851d06ba321a125c39f162243b459a838305962ce4125873b063a2d12165c39f05962c421cfcb3f073e092c430817715310e7e9638b408707514c12543498ac21822165c931049508b6429822c854f43b4141417d82e20b2c0be427d9ae634540e48d8a81730f5c2d6873d0e5a1a4c395862904fa081c86880b90cb909f62d6807325164f6c0f783a2848b0ad412182c907ae09f41af812d28b2091213ec2b504fa0a1415883cd0486213c164427d856a090c1648017048b09540ef41ab863e0c5c135417d866605c46ec413180e6045e1c5811702120d3a016c3db078a37ec01680f1007100460aa82f10022008a087d20324ca043a07bce6f1d06112473c40c18cfe225c36186cb20f900e61d98ecc803f0a9c00f80391ea2428c3858f5c8073118c060401f82b200e40be801e81831f8486c8348803f0194249801f0706))) (q (ReplayFast.packedGroup 6 0x30c0b48019025a21043b2801506c20d7c0cb865f02de4f5407383730c1d00b609181c1059208c4016800907b221842dd93f90d4a19d40ef865d025a21c443990f3073a1e0c3e48051056a03cc2d2803107a20bb414240318b4a066c9fc88730ea621c43c1812d073a080410a821702d203441b08031032e0a1432f860f06e64f52028c3cf06660e1c17d884e80630e5c3b8402d84620704164835f07ce21846e481df288a0ad200fc5ab235e088c992806b047d003e06a802c80130364024813d0352007c004800f006101361f081d6806304f409981a9003e042400480170d3a0f8c03f81e308fe0adc06893070da6166c07595c304490026084825f04a2002410f83cd01ba017439e83d9006201341fc81e1049e017c12d404d844a002412f8381045900c639e80b9017d007e0ad813d01b206a4026839d02660e6c076801f006255141bc80510d3a0f8c35987cd056e0a3c19c830e80a30e74099839b01da0e04028810b063654d40e640318d3a0b9c14d9556803f1974283839d02660e6c07680fd0226013c35980312aae07c40f281eb014e02cc072829b052a3abc7508e9f1d623a9400f8000809b056c09e81a928360132027c133009d01360998117021203b40b883e30d3a05f4753804d05d204dc8ae8ed082fb04cc08b810901da05c40be9545231a4d14768417d82661acc3e6847f04c645e41878ed1052223c20b8c13301fa013c753415b80f2197209ec0d9035204f403981df00e64efc096413d80e603640ef807302b601cc091c34f0462208c0fb40d990c201cc0fb81ad10c206a409e80d902e20c6c0be810905ee073c12f81230f9905f634e83e30406094c0be82f9044a0734091c26302461972101c69d0f9a0b9c0e680d109b505c634e83e30212091c1558201079e05c4199817d04a60b9417382af01a2541a0bec333070a0f3c6e794f102f90366084811304560ccc1088271048e0f3410080d902e2080a108c321054d04f610881c7021204f419081c105e504f6141801b027908ae1558321057908462d686d30de207041799461021205a417b8961217227220fdc5c507ea08ea027c1b3009e0a020d6c1a90e7a218403981ad021207de0e082c8835b06a443081ad0d1a1ca44b286f10b360c1417c82f704f207da0d6c1a910c254340d481fb23f606b20fdc0730696091415a823106660e140b883cf0b4e0d6c3c287bf069a1bc439482850b9603ca0d6c283062e0d520d4c1a9051606b443082d6835b06b40d4828b0de6006c18041c1803619720d6c21102f106a60d481c1073a07ea0d4c073019607041c082bf021205e407683c707e206a40d641c18382163c18041c180e6032c11a81c100360b5c084817904560f9c8b88dc9035908d611a80730196041403c82d6846b006c33a82d684230424108422f872605e2115c0cd0195084603980ca83531f643c194f50351080e0be892b042104ae4308bd6824b049477584491ddd049622f84531dcd038e1508678819f3eb47cf84551ca502f636186bd1f5502de15693fb054502761cf845f08a63cea036c0d10242054a033c5a900e5018e021815680bb0c8404e404f809e0d2c0718230809f037406c823480770b141018c4f01b22dc2014c4c500430084014800b019e0fa41f583b1077201e400d80490b8a141c08f823709c6013c8c384c10386088c2c98535051a25ec210803b071a017403680631df63bd477f8efd1df20e84033833d04ce1e6477b861f04b9018e024897b084211dc0318f651f0a4b0c7c7406d817a0e9448b40638052099c1b7871d229618dc32380631f3e3e6c7a986bf0a45018e21687ef050e3d640318f5a80bb3c047cb8fad1f0e3dd423b863f085a0e9413387ef050e3d5201dc11f00ba502c0b6803b12790176a05816d019624f4267806c809f006c0678021008e013c02084e3046e047c1f483eb0b8a13042c9853512f60492010c0cf077202dc02e8020816f006c2e284cb093218ca02ec0cf07d20fac03c801b0b8a141c08f812b046e08ac27184eb016e14d4146822f0faa0e842708f7d1ee63d8c02e8e44845f17140678237045613ac29a801b12f604ac1f584e30e9601e408f80b707d245e4092d40b21922494aab80cb21a629c2010c12512ba08aa009c02100262d5a0a8c17902e20542101c1b3189d07d6210910f24a906e607e8060826304c40dc906f089241120dcc453089a40ca098d051204a117c82d4119a0b2413c22f902280db01b453940cf803617141ae84b080db0c7452d403b89a213740d8401b8076090c0368079019e0e8400d40cf807601b403c83f48037033c01d8243019a046494784370a7604cc00d848d0cde078a00dc1b9019e00ec12180cd0a760464098928f0b5a04cc036807904120cfc243822b26e213ac0c7950f0b5a1b4c00d92a28373033c01d8243019a046421b85ad07ca01b439191032a1e19f420d4131886e00ec1f280cf026601e48b78489067e19bc99393710372537208cc079040615c401d853b0b5a033c12180cd026201b40fa822f117e1b4c36a83a120260ddc08c8321031508be03c82030ae200ec121813100da08bca879014845f01b403c803b04860e820fac079040615c401d8243026201b41d09016807707d401d823483eb00ec03682b9102e0cea0e7c22f03ad0146161831b039d00ee028803b03ea) (q (ReplayFast.packedGroup 6 0x17203fc07300ce017403f4095812a1fb203fc07300ce070c08281d30046012405b807327ba06c416f80d1285e4f6403f80e7020f05e40a8810681cf1c74039942f07c60dbc0b08337074a1a5c04b844322d2131203fc073020a074c02480b705be1a7c075942f038a4f649ee80e728fe110400d928700a201fc04b8151074a0582082c0b700e64f7416f942f27b20f8c081871d2aea0412083c27b0b4e0f3c10c87851022041c1c787c0820f06746744105809205444a84103a8a601ca079c5fb266102de039806727ba03ac34f82df0d12015405b804901e605a40d882dd01a250bc0e293d907c644bca2980f70a6e1c7413d85a704261e143bd80f9010203140ee856d0702560c03e88d102ba0da207cc1550242008c1f687a2816f015c89781ef03da02dc0aa8679004655e402840f782221c7a079c16901d601cc2df93d900ce4ee40c9810103220cd4387849500e64f740d882df01a24f641f180f300e650bc033909928a6006c38e841306d22e14672838110fd03ce0398067277201249ee81b10d1203449ec80f3036e3cbc0cf8b2281d703ac34f842881e7169c200821281d70f8c039917f0115039e03e813e81cb01cc02640e180ce16a402640df80e6005206cc32504a1032610780188027071c00940c3834603da05cce4708aa3e12059c11901661124226906c816740c42299042814f0e34ab24091824a3ba4776844d1de1014624689250035013608480148067104c00d4015806600542d6813d009a42a435d81df069e0e2402880150e86355407986f100bf1554a1640518b7607da026c13d002a16b4019824321520b240ef819f071a4fc44398da30ef61d4c07981690aaa1c640ed812d0cb6020497a876706be0c64142403380660d3c15a801501da077c0e082c9044e03ca017c5b92859006e32e804d00360b04059873b19ae01445e28cd1012229c4017805f136201e48768ae9190e4e1c44e4051809a006c975805119a5024632e81330036013416080b9178a024405340b9809a006c028c229058201442b1801b009a47cc16040b3803601343b682c0809b50bc026406d8d760022026c031005f01b400d802f19ae502c026406d805e013403682430b5601740958afa80db01342d5874103850136004802f805e013419e807306fd0136017818d0332013400d82c104860bf4345818b005a0954144404d805e066435d8073009a065c26b83410dee00ee3e78faa805f006ca13873f005e321c18f8a7127b20eba017c5ab07ca088c0b4942700361cfc667883f178a33442d1802f28c632a406c94c919a500bea13873f003620fc028401b8166006c070806d17ad006e017801b07de00ec0b1865d00020084a5390d10b8208242d48d7d01f649ec0648524807700bc00d80b901fa00ec061873b1d71030e01790aa8173006c02f80b3005e4f74541920104e902ce017806d071602e402f83cb1be6051c3eb87d90ae6424c3c180b32b86508c3998a29007643d452c40b9803616a435d8207017220fc32e8001239600a4290852924f502e6017806d064e28a2036c02f00360fbc430882301720122017c0c31046037c017806d063a2eba036c0df005e2f44061838b00da21fa061c0df0646006c02f80e5030a4f642d58ac9225e006c1f785630185039600d805f27b2037c01780e510c22e92072c32301bf037c070d40b0035037e099801b0b52037c57d839501c233f4072805f27b2434463280e9079233e41f887d7212608745eb8227289a060c351832881cb037c2778afa81c3529407a40df803616a49dc8382803701cc1bf80df1c6e006a06fc07306fe0fbc0cb810901be03b414489c90fae425c92482fc81bf017c039837f2a3a1f643c194f50681006e00d830281bb0e34120942d10ba15cc8a640d98ac650f49d888b2818731446228e3718c102fea1780728173058c02f40b38266083c89a91f5033200ec9ee832701b609d2055c56d0bb5029e66b802f14e101fe0b2807f1e32112478a407f88a601fa04ec09d1e8a3cf42268f4080ff117c787403b807609a202fc23d00be2c6403f873f16ca029c41c8b58814f029c02f8b19047a01fc2dd873b0e7e2d941c580010e6a051c0b6887307520f243e4837b167609dc7178b28814f017c58c8861153d01fea29823c80bf08f44988b6500be1cec87682c680bf08f42e095988043081c2df85a90f3607ec3fd88ad245612dc010405da7721972028cae910c22f12026c0d700e6065a019c245002900b6016803180e60062016c07328e2005a00cc1c1002a042400c82f9046620e4199838727e219d41238873020a1f240e6837b07ce455413b83cd2502092a00cc0150032042417b88170625006633a801502120414026801500121aec06683d90212006443082b30b7603e439a887110ea21dc3c187550f2a539c0cd802d057a34fc06f402d87ce1aec0818109056e4a0487885950ca21a8c2f5837f09ba197c09d86cd04be1a2401b827f05ca09bc33885472316098c3b480ab1d29006600a86bb0552033200ac3dd0cba048c01681c1046203cc004833d0592141c1b385bb10c21cd433a81df10e221cc43b87830ff21d4c3ca94e7034a069c00a83d1050a51141a5835f01c2041c09688410e921d3c130816f0fde1e840cb842f04ae10dc7f340158336077c1cc85a504020d9c10b82150066) (ReplayFast.packedGroup 6 0xa0405a804901ce502c0d840b5816a30e418e81b128160a0205ad0ed174e0e2c0e393f110f21f7c05a40e7863a0fbc073816590c22e9a05ac0b509860fc205ac28100920614623816518d202d46334165a8d60a020b0d25f0385057e1d984c4829f053c5e4942f0625057621b83c0829f05745168321029e2ea20aec15d017e2f220aec00517520574a05831282bb0c8c5f2414f86264f74002814e82b71d6c024414f945a0c9c5f240db962e036c5e34131829e04640988fa6829f3e240788f86828f02c47d4413d931644ba00dc473003504ee232801a826f119c00d413188c6006a096c4d1003504ae2a8801a824b157400d412389ba006a08fc4610035046622f801a8227105400d40838106006a088c46b0035043e22c801a821b115400d410b88a6006a084c4510035041e227801a820b113400d41038896006a080c449003503e6237801a81e711b400d40f188d2006a076c65f0035004e00987fc80c7018ca5640eb88be4ab2073c2cb00e5035e09980ec81a3469403940cfa7b601ca061c14f01c902f607095308173081c17540b78b5646bc020886881670c641918c8c8163117400d40ab8aa6006a053c0d700290296168861905ea0cac3da87b30992427c2f4409d856e0f541f383c4813725245b740918e7e509a043c0870035023616f86a0810b014425e86de80fb1924033c1270889018e19095c680a70e542f14039872a29ca011c0a3012e009a008c1d10fea3cf2002c00501e208e4002801100e603c4a03942f014d004600280f1002201040ab4011800a03c4008804502ad004603983e3000a03c49ee942f280e008c173803900ce014c0528011074e07e438e81c2804703c40314011803619e47b88f7508be3de2007c4cf0035001600781530046046c039800f0cae0edc07585bf285e4f649ee806702660b14897945302ae14dc04080110e3a01f40b4815f02ba07b42cc922b009212dc0468005070207743bc877f0f06219404e809b0362024484c819300364e3c19e83a312b2096438c879d0f6e0cac37384530109026e04d80b8813b121c071400582ae04cc162809d1d4e3dc47ba8f731efa1b0c002409da25e07b40538d7509c1026e3658944811b003c0ab807300ce44bc03e81ed02364f640c9808d052a43f40004091836209eca7f8bcf034233a2046c00f02ae01cca2981210ee2372a03ec07328a6004438e800f0242046c32b80eb285e07149ec83e300ba01f2042c99f1d5501f61db83ed00fa0e941d082db2aa642f203ec04900fa13847538f711eea3bec250870280fb156c6fd401180e6003c0ab8067225e03ac9ee82e700fa004403fc29f0cf101f60ab8487002301840d880111f561b2c7e040118d8e0232007c0eb00e64f7403383e301a2003c045872d00fe01f408f81210046052c00880572132021402887f30122191490785190d721bfc130845a8123012403983e3011616fca1793d927ba13042c9809b01220d5c0df8166813702f47d686c91f950216033807300ae012484c912f285e4f649ee843908f612d425e8db7059a0304048401180e6019c03e912f023603540a5800f01d60044042808f824e15b2042c01b00e6019c1f1872d01164f7409982c500a2030c3f992872662192c04780cf1c9649047b3401180e6019c03e814b0046046c03f83e3001e022c06880eb27ba4ee40428011292611149988050810b046c0338073225e0354a1793d927ba19e4028922b097a13b48b181f3070203040d8830710fe305a03ec07f00e60f8c007808b038a019c897815500fa015c9dc8095014202b40f38249021e059a03ec15500e6019c897807f07c6003c04580eb27b24f7403e809b260e0adc15d808508fa508426240858092006c33c8084813701f4024815500fe01cc03383e3001e1cb407593d927ba02c400d809b010b02740468084813701cc9ee80670fe6026a04ec65b010a1b1c0a88f0108be3bf2046cf8b1f521b2424f81b080fb05540398067225e01fc1f1800f011603ac2df93dd0df61bf403e909904da03cc00d826f011a0bc406a8855096604c2046d1b9011901f603983e301160d5c0aa8067225e50bc0e2856d00fa02c423e84872406059c0f480a71ef23dcc768836d1ee9024608381b080ff1974039806707c6003c04593d927720b54048807f00ce01cc9dc83e301164f640aa909900de10cc0c98d130df61bf4696826c8123019c03993b9001e03ac2df93d90236008c218814b01aa057c387922b031e125c0c980510c8e0b3203fc073038a4f649ee806700e64ee40aa909903262e3414983630dfa0d9407982a4801f03ac039942f038a4f649ee806702660f8c16286890d3e0b7c16e805500ba012403f81030e3a02ac062912f016e42640c9810103222e3400d809b067a0cd400781b706d2221c1f682ef061e12cc05989590122027430e82590f321dac0cf810c816f01cc033912f07c64f640e2942f016e15b205cc82d1f5102de03e80b102ba064c1d28368815701cc03f82dd285e0f8c38f80f8811f26d405c407f80e6019c0e182df00ba07141f1871d00fe0dbcaba90e70046039a03fc07f00ba023a04dd287013619c2047c073285e16fc9ec8067016e02ac039942f27b201241d084e11df60414058808e820b1c7c0df8916816f01241d084e12132006c77d8703099e3dd202ec07300ce)))) (q (q (ReplayFast.packedGroup 6 0x2fc814902d1cd23fbc99f82d10f321e8484f87610dc640bc25e8ee9270a02ac8198845002102fe05f90291cd2043c80d40bf817e04ec0839048817f39d40818e7e810707bc05f862700063d541508625007a19b43108095267e1e6489e8049010615b204ac0952059020e28382970542000c312866d010639d472e806900ad020e283866d00060a8431282970106015c7cb40e19fde041c7f940d3832e40ba05fc0030cda034c05f80031b55034e0f785710bb23eca05fc1ef00060a8431282970c4219ac33680d701660bfc18781551f5629f405f80cb0d7a40ba05fc2a102aa29f400a80a114b502ce259856c815b13e40e48134814300ac31286210caa0efc0dc409983923d22049ce870276418a048c66d00060a8403e407580ea39d472e92ed1d0901d608381970dc63fca015c02b0c46188405e402b80e6189c0018f5500ea19b401982a10c4a1884311802b012a05b4252868b0122028404c808b800a024c04540a1800a312204cc19b068e041c720402b800601d433682a10c4200ac0aa84bd0d7a3eb2015c2a11d06025409d802a812b412c0838e82812338e40838ec280fb392c0838f9680eb01d433682a1000618944bd817080eb19ac336803302260e04001862700ea12947aa81a902660b4499f8c730f3a4f643db8b8510fe0cba03ac66d0542000c310807502763a0a03ac6210cda19ac0d48003005736c4150907700fa417a001c6210cd619b42f78075035206c409680cb000602c424f811f020236c47ce802b05423a3c74c807d8bb20554178807c805706a409680cb0162127c0808f9d005636c408f80b11d1e3a6432785d902720552015c09700563eda001c66d0c4a024400182a10109000e33686250122000c14c8084800701d4335866d036204b431386210c4a024400186250c420182001cf8d1eca032c151814b1f0a3d44769864305ea034c00181fc812301d4335866d036204b40658625012202b4024812524ee1c9c7c4409180ea19ac33681b1025a032c04a804902aa024425c40958cda19ac03a81b1025a032c0aa81c70cda19ac3128075036202540d4809901c244ba04cc66d00ea19ac0d8812d0196055c8d6866b00ea06a4312866d097206c409680cb0236026409385d91f2902660b5804704f9025609680cb0352347473981550972024402481251cd61764093409182ee06a2042ce47021a3e12031c06318a501d633681230c4601d40428a570029021603980750c46295a03ac66d0246037c336800f024601d453985a90fe60c8c52640758c4219b4007862300ea00140458c5307620ed418c8c89024207fc1854075864600140314057886a190c72e81071fdd00d605f805700ea16ac6ae8c57006a0484059405780ea00d4a1e815500ae1a8c35284c5191a11f42c8405780ea015c5e585bb006a336c2d58d5d18ae1a2c39b88750eaa021400795831825021618c86cd191a304c41880ec80eb01d40248395006a51840b48075287a14dc2d58d5d010a0c7461e812102aa02043be83c7189602a404c856c810b0c8c01a4075a8c2434404a849c806b502c01a8be900af03dca3040359a1616ac6ae8c77006a015c0488ce880af16ec0e383c9044e0e540bc94d301521a8ca1e811b02bd00d602490d101d251840c080a1006a342c0d8853b030a05e42d58d5d0f1633a437b8391287a159c0f7803303324004a498220806b061486880ef21a203a42d58d5d033e0214a3381a102aa015c01a9461019e12740f78075054500d639d80351aa9021607481a102aa1cec04241a1923202820cfc5ab00ae02d20cec16502de391c08c8e4e82df03cc0b7419b9e2e0d1c82741998336066408f81191cc9066e7fd8e63026e402a0ccce5f01e63ffa0cbc107023e41320b7cf8b023e05ba054c5ab015100be6748ce50a7a00ba0c7c1790d1632aa0c6c18d02020434739418d9cfa047c813416d82da413c74381072061062e08c81371d0500f67aa8935007a39a20b6c16d20460434738416d823e05b20b2c16f1c95050682f904b09763d1a070c0e10b56064c024818b031a1c0c0c7910f26ae05940a04191a0f603cc833418f9f12047c7d3418d9e3603cc08f8f2722323c4a0c5c1d5027603e40888f1122323c720c1c183207a419c08f8e908307060c81a81111ce5060e058813b1d1505f693c813082cb3e9c2518eae82873ecc08f8e5882633e547d981011f49045e7ca8fc902323eca05ad35724f2055a04ec1310169017e0be805f1f1604047cd405f8232042c7c2403780be00dc04e40e790c20daa04ec3e701ca031a02fc015006e505407380e503ae0d641e683550e7a045ca9381ba806f01b418880e5002e22fc378803703ae0d541a983930b76017c1844037a82a22fc1f2820707860adc07283e7013a0594374803704de35340a140cd8d76005406681c7063e02e41aa40dd8aaa03720becf971f0e04147d440d99d16041c82940d780ee01f2026cb6900662d9a004c0d70eb600b4099804d001206a4073832501b20f9c15e8265073a45c440b824a80131aec3ad800882e340cc82881071d1105be7d481371f0d05b673d81011d0d05961f1871d260d035e3ad8133009a035c00c414796de0c7c5a440e7835206ac1928358816b3e2c0a38fb480c7018c05a804880c7319c9f2824b01ce0a04031883f02c9059e1e3870681cf) (q (ReplayFast.packedGroup 6 0xb3c737814b1d81006616982d11eaa003c24f8fe11d7a03cc0a58e5a801b1fac36d80c1036200343f5803101821b6c0bc83cd0fd605a429b8019007600f46a88095009202ac1c981031f5605bc3be403d836200cc1878ca301560c54081403b8fd63e3200cc1b1001b0b441de400b837a0122000c03b011a00340828001245e028401b800a801b0004917808d007602840079313001a46b40b2400d800200ec0509313011a003c9178051011249fc00186790c960b142fc80730e3a05b400687a7220e00f4031829d04c2555c02b805300ce0122006c05b00d201d43718e68800301cc046803b0142000400c8037020a002e25d805e800300ec00588450001002e050803b011a003c033800b001a01ac49b805f24fe038c7ba80bb09c101ae03e910f1f0d019e0f3910f02ca3e1c8d6807c803b007407480b68077023401d4055a4e610fc033403ba21e00ec02a810500bd015601d805524fe017a02ac03b00aa1314044805e80ab003c01d806b0c5a01fc02a805080ff01fc02f406b8e4a041c050806100d6484c48380c50076026402f910b0112468c6ff82e2820f003c01d80510c4201568648170807b00f40a48f548077015401b843f0c92003c0508689221e15b47d4803b02ca07c4ac9405581420264030868902121c94083805500ce05548db8000820f041c08582071afa350c059926a8217003c00180fd1f523ab407681b10366032a083c00f0006041a084c003014200140078109020f02540a6810682130014007807301421a5c32e851b075623fa033c07700cd041e88781648143012c0504019803248ba05dc3db05c202ec9258026820b1b5401b8002808b0114082403985ce00e2056c04b015904167c48f9902023e9a081cce5006606c200bd43d002d022e0458016806b00d400b40a98152005a07bc15d002d03be0b0801681cf04f400b40e5a85e005a05bc0b7002d0086010801681c3458400b401f803e005a06fc349002d0366a06801681a70d4400b40cda776005a064c4e3002d031e09f8016818713c400b40bf8c76005a05ec6a7002d02e684c80168163502c00b40ada772005a055cd57002d029e9308016814344bc00b409f8b7a005a04cc5d7002d02562b180168127158400b40918ace005a046c73b002d01ee3a0801680e71cfc00b406d8bc2005a030c5d9002d01662d58016809716a400b4045808a3e5c0818f86808b04240588f84806f0014348402da7c6005a007c009001e0052001c679000619c200bc01701bd0066022804a802f01b409980a70e860064099802d00b21cfc0728017017100b639f8243026600b401b8059826600b42d683d71bcd00dea3080e5002e1b62016c1330e7e1cf4121802d006e0c7c0d4402d8e7e039439e85ad0266016432e802d07ae1a446a180c700f60f9c8d0405980b2012439f873d0352218409982430199016639f873d0352090c19280e70505003e0078009019500e67518060804b063402c401580e629cc00a8039145616ec9f888770f2a19740129125009101ce01c8a2b00e6208c50a407380e629a400a9463009200e44308a2a80e72a140398015011a28540b1804914e600e41138a2a811b01cc5398195150901ce01c8a2b00e6095402440738436005201cc015007224c453940398cba00e453480150122296c856883f0126285201cc0150b8200e4024865d0ac613ea01cc0150072285408e8169150a20fc52d80dd063a01ca01cc3ef00720232049c81f0091024600a831d062a032c9ee8a4c811b4754542404b8096055a03cc0150cba0234524809113e6058c125807910462882048c09110c22882048c08d14920e5404880150e76032c52791d5049620fc18e8a44812319743b68014811b19740ec80148113455c001928680e71bc4065873b0185018e316808c809f40fc1fb9068806300c40279057020241a2027c119020a412a018d03f2042042c8164009824604b40d840038c42000c7d580090006189c31286210c4619ac33680311eaa013c0398655077e018c05e80fd011202441a2834301163c82048c0fd017a403404581ae811302440448f748123063c6214089872a056a031c12900c3018403140738cda188c018800314ae013e32a8073002a15c401680fd009e3ab2018d1f30caa00c2041c07d1f0d01a60698e8480b7038472e405981b240d202bcffb2006041c731402b824a04ac4ff401180d214aa004c66d0c4a000c15082970c4e3d54004803d0c42025499f8799227a02447348fef2036016c02b85071bae05c2004c0110106189c0018f5505421894311866d235a00ac73490311e223cf404f90330012146c2b6402b802246b421580830a6e189c0018f550c42188c33685ef012600ac83a8141015a3c7a015c003052e00448d6809300b2020c31382a10c4a00f47aa86230cda183499f87a10ec21fa40558089038e00ac20e856d0a363c8c27c8098805700ac050801480b3016c02c8f3681570024043804881270044041862700060a84312803d1eaa18843118e831d0e3904721933f05a20d1c27c81590f3e34ac3b9802b014203240bf40118c4e000c1508625007a3d5414b86210c4619ac33685f30c1a02fc008809301563a0c73f933f09e61e843f4841d005602840d480150d7a3a1425e8a7c8157004409d8ff520be4cfc3cc909f0dc6418442a90648023) (ReplayFast.packedGroup 5 0xc40009460801b002c018803d00c2000c01a820d022a126402284c68017000c01e805d0016081c02c808f02a9002e01d800302aa00f400580d700c20032005c00302aa01dc01e815700ba0354208800a801b000c01e91ad0031000e0128051000600dc055802f000e02d42628027053e052c01c4001807a017400e8007012e018416c90d1001a00040454025816a017c0138025008e009c003829f004a01ec36a80b50071009e05a804e804b00c405a8024800f00fc33c8007004e00c4021804782962252021c03f0cf2009c018807b0daa017405a8375008600e2013c0b5009e001e01e803f0cf201cc01a805d0c92015c9908077097a188408a84b50dba018438780d7004e001c19680470015014605a805e807f00f401d803100c201cc05a805d00be015c288832d245500ee05a819c806b017404f8068806301b47d9803108fa014c0188483090e3f2475c80511f2900c600c817d00ba1474034401980d60124018801900aa3cd40368131022e01c41b892131f06072c784403180323cd4099803d00c600c425e814b006a1aec36f86dd0c9214bc310932105323f547b78eb91ec2019416787b8806b018c02a803480630064031805502a600fc01880358076045a018c11701de1aec02e81330a5e00d43678f951f663dbc7e88edf00623d82031c13100ab49e400cc05500c6396432d813701e640d4033801880c7018c74b9119028639ca031cfb300c6446408f8f9480c7047c02a806700c60066024874b003101560c1911900aa01f483881111d2d01f607c80f11d1501560c1911903223a42028c6cb028a03aa00fc0bf040e016402a8067003e129c02880890051015628e805480eb05d40bd8a9680e7019c2b6406f971a4842035c0ad0cb9010632480b10005007e00f80411bfa3d5c93940698ada00f2027c04f0105019e04a865c80c739cc079904680a7034c029405b82a2048c490405782aa054c0388762809f0214080804e80a7052c070404f823e3922022c07109664992002c00501fd00f605a809d008a033c01dc649000500d603792908063127c052402f8c8a000a00cc081049a03cc1e9400d81d2081c002920b009607b42b6809f01b20344000802f0062025c05480350166003400c40358fd6017a018c7eb244e01c402f402f800619e4a4980970409006636d80c100321bc40bc8169036214dc63980330a0220543ef80ab2a3a316a00cc6f10122024c0248193295e012c05594150e4208bc1078d4307ea04cc01a80f52a0600bc5e7400d8fd61b6c06081b1001a0064018803b20d204a49b5818a8077003c08c811f009e052c7494031a07e40b47f180f3001e))) (q (q (ReplayFast.packedGroup 4 0xfe00080b100b500be058802e807b036c001403b800220da004c0b10012000a01cc0b1028e000a01bc0b10136000a01ac123000500ce0438002806354d4001402b89ae000a013c00101f5008e0588ce4804302c40bc401f81622dba00ec0b1164500561938002802302c40d8400f920600aa001c18901860004001806b14ea005400783e307ca0f7c52480fd081e2842007c0b10002000c00a8a750cba012c05c800f003e00aa001c0b10002000c05780b10002000c32e806b00920e540658017029e007450b860b0fae1f6c84987532846008452e812f0021000e03580270046012401980b1000214ec2aa83950196005429f8a1f006219740498437018e03dc4b3900505323fac18e8002806719740588001004e005429d80df0063003c015c0331f0d009e000802300924f944308a068047008c02490ed0162000406593e5063a2832011c001004601e4012c01d0cb9008e05880010646032a006c001001900860588001019603b40158718803f012c0fa401d830e008200cc38f02cd0046008865c802f01ac0da4011a4fa440a006c093003d002e049801680030624068865d0002024c21b80c901ce033496b81212395001e02c800581721972001c273002100060058031000e0034011820b00ba00f40308003011e054c05180050016) (ReplayFast.packedGroup 3 0xc0a78bb70dee05d406e4003838e000c1f2802d21a2529ca578025004d000e025800f000a000a007c1c700022da45ab80130dee0372001c1c703260e541d08efb007e3dd2000c65d000602f401c80bd0002010401780288003005c00180bd0066083c0e3814f02e6000401a8e4a8003005c01d80011d3e005401e40038062008c00787790f06000a007c0310046003c3c2800380060042007c031004605cc2aa865d071a010c0ee80810ea600c401185550126003c38c4031872a00c40084043824a010a007c65b2a310026004800e808700cc0ee403981da00d47d440378072005401b4003938a000a000c00100dd)) (q (ReplayFast.packedGroup 2 0x5400880070011000632e800500022d9c00f802b16d2155405e8033009a03b41c6801b0ebe1c62002c005000243b401b4005802e000400a801c8007005c00081c70006053c0028b1b0326007458a802b00ea3c02002c005001e0054010400f802e001429d8003029e155400c80810066031c32e4005802e) (ReplayFast.packedGroup 1 0xa100ce0124072800100060014006865c800b000405380038cba00040058017000a000c000814f178e0f7c0044005802e053c000800307be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40144 : (runProg 6 (evenMask 217) (s40144,get4 s40144 0) p40144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h27 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u63 (R u29 (R u27 Z1566 27) 29) 63)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u63 (R u60 (R u27 Z3006 27) 60) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s40144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,Z7694,(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4745,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5333 u20 20) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6566 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z141,Z3983,Z141,Z141⟩,⟨Z969,Z4863,Z969,Z969⟩,⟨Z1858,(R Z5514 u106 106),Z1858,Z1858⟩,⟨(R u113 Z2714 113),(R Z6857 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4190 u20 20),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1174 u31 31),(R Z5025 u102 102),(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨Z2160,(R (R Z5797 u102 102) u106 106),Z2160,Z2160⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z486,Z4405,Z486,Z486⟩,⟨Z1413,(R Z5172 u106 106),Z1413,Z1413⟩,⟨(R u45 Z2308 45),(R Z6202 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3451,(R (R (R Z7442 u16 16) u59 59) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,Z7736,(R u65 Z30 65)⟩,⟨(R Z719 u80 80),Z4769,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5378 u20 20),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2549 113),Z6630,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,(R Z4016 u102 102),Z178,Z178⟩,⟨Z1035,(R Z4912 u102 102),Z1035,Z1035⟩,⟨Z1937,(R Z5567 u106 106),Z1937,Z1937⟩,⟨(R Z2783 u102 102),(R (R Z6917 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u103 Z336 103),Z4238,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 Z1215 24),Z5068,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2229,(R Z5998 u104 104),Z2229,Z2229⟩,⟨(R u126 Z3197 126),(R Z7269 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z519,(R Z4526 u106 106),Z519,Z519⟩,⟨(R (R Z1462 u91 91) u124 124),Z5209,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2333 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3495,(R (R Z7458 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,Z7755,(R u65 Z63 65)⟩,⟨Z776,(R Z4794 u20 20),Z776,Z776⟩,⟨(R u103 Z1809 103),Z5427,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2588 49),(R Z6756 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,Z4061,Z194,Z194⟩,⟨(R u93 Z1088 93),(R Z4948 u20 20),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5621 u102 102),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u24 Z2847 24),Z6996,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4298 u20 20),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1310,Z5096,Z1310,Z1310⟩,⟨(R u60 Z2248 60),Z6062,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3310,(R Z7362 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R Z562 u91 91),(R (R Z4594 u102 102) u106 106),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u93 Z1494 93),Z5242,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z6374,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3569,(R (R Z7474 u16 16) u80 80),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R Z7799 u104 104),(R u1 Z100 1)⟩,⟨Z920,Z4821,Z920,Z920⟩,⟨Z1831,Z5467,Z1831,Z1831⟩,⟨(R Z2651 u20 20),Z6830,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z265,(R Z4126 u20 20),Z265,Z265⟩,⟨Z1141,Z4980,Z1141,Z1141⟩,⟨(R Z2053 u39 39),(R Z5732 u106 106),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7099 u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4350,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,Z5122,Z1348,Z1348⟩,⟨Z2273,Z6134,Z2273,Z2273⟩,⟨Z3357,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z594,Z4675,Z594,Z594⟩,⟨(R u93 Z1534 93),(R Z5292 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6446 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3620,Z7525,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R Z7705 u104 104),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4752 u20 20),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5343 u20 20) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z6582,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z162 u20 20),Z3991,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z985,(R Z4872 u102 102),Z985,Z985⟩,⟨(R Z1865 u104 104),(R Z5533 u102 102),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2734,(R (R Z6861 u59 59) u104 104),Z2734,Z2734⟩⟩,⟨⟨Z321,Z4202,Z321,Z321⟩,⟨Z1193,Z5042,Z1193,Z1193⟩,⟨Z2198,(R Z5838 u106 106),Z2198,Z2198⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z497,Z4426,Z497,Z497⟩,⟨(R u27 Z1419 27),Z5179,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2315 109),(R Z6230 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3456,(R (R Z7446 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z7741 u104 104),Z35⟩,⟨Z724,Z4774,Z724,Z724⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5397 u20 20) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2553 113),Z6658,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z182,Z4029,Z182,Z182⟩,⟨Z1039,Z4922,Z1039,Z1039⟩,⟨Z1946,Z5598,Z1946,Z1946⟩,⟨(R Z2810 u39 39),(R (R Z6936 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z343,(R Z4258 u20 20),Z343,Z343⟩,⟨(R u24 (R Z1223 u20 20) 24),(R Z5078 u20 20),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2235,Z6014,Z2235,Z2235⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7276 u59 59),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R u27 Z531 27),Z4535,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u29 Z1469 29),(R Z5215 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z6314 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3501,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R Z7769 u104 104),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4802,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1819,(R Z5436 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2604 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4078,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1098 24),Z4956,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5638,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u24 Z2856 24),Z7022,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z375 u16 16),Z4318,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1328,Z5104,Z1328,Z1328⟩,⟨(R u60 Z2252 60),Z6078,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3319,(R Z7374 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z567,(R Z4600 u102 102),Z567,Z567⟩,⟨(R u29 Z1502 29),(R Z5261 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6390,Z2435,Z2435⟩,⟨Z3575,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R Z7803 u104 104),(R u1 Z104 1)⟩,⟨Z925,(R Z4829 u102 102),Z925,Z925⟩,⟨Z1835,(R Z5475 u102 102),Z1835,Z1835⟩,⟨Z2666,(R Z6840 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z275,Z4136,Z275,Z275⟩,⟨(R Z1145 u88 88),Z5002,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2121 109),Z5739,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),(R Z7129 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,Z4355,Z459,Z459⟩,⟨Z1355,(R Z5141 u106 106),Z1355,Z1355⟩,⟨(R (R Z2289 u106 106) u124 124),Z6150,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3375,(R (R Z7416 u16 16) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z601,Z4695,Z601,Z601⟩,⟨(R u93 Z1582 93),Z5299,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2495 49),Z6518,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3639,Z7553,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,Z7714,(R u65 Z22 65)⟩,⟨(R Z692 u16 16),Z4757,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1712,(R (R Z5366 u20 20) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z6598 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3998,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1018,Z4889,Z1018,Z1018⟩,⟨(R Z1869 u104 104),Z5538,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2757,(R Z6868 u64 64),Z2757,Z2757⟩⟩,⟨⟨Z328,Z4216,Z328,Z328⟩,⟨(R Z1198 u88 88),Z5058,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2217,Z5954,Z2217,Z2217⟩,⟨(R u60 Z3072 60),(R Z7249 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z507 u106 106),Z4451,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1426 60),(R Z5197 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2321 109),Z6254,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3463,(R (R Z7450 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R Z7745 u104 104),(R u1 Z39 1)⟩,⟨(R (R Z747 u16 16) u31 31),Z4780,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R Z1788 u39 39),(R Z5408 u20 20),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2557 113),(R Z6698 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z186,Z4033,Z186,Z186⟩,⟨(R u29 Z1044 29),(R Z4930 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1950,Z5603,Z1950,Z1950⟩,⟨Z2820,(R (R Z6940 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z347,(R Z4276 u20 20),Z347,Z347⟩,⟨Z1254,(R Z5083 u20 20),Z1254,Z1254⟩,⟨Z2239,Z6030,Z2239,Z2239⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R (R Z7299 u16 16) u80 80) u104 104),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z543,(R Z4553 u102 102),Z543,Z543⟩,⟨(R u93 Z1484 93),(R Z5226 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3536,(R (R (R (R Z7466 u16 16) u59 59) u80 80) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R (R Z7774 u59 59) u104 104),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4808,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1823,Z5454,Z1823,Z1823⟩,⟨(R u113 Z2614 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,(R Z4096 u106 106),Z247,Z247⟩,⟨(R u24 Z1108 24),Z4962,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2043,(R Z5710 u106 106),Z2043,Z2043⟩,⟨Z2868,(R (R Z7071 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4331,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1333,Z5109,Z1333,Z1333⟩,⟨(R u60 Z2256 60),(R Z6094 u59 59),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3328,(R (R Z7401 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z574,(R Z4607 u102 102),Z574,Z574⟩,⟨(R u29 Z1508 29),(R Z5268 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6414,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3595,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R (R Z7807 u64 64) u104 104),(R u65 Z118 65)⟩,⟨Z932,Z4849,Z932,Z932⟩,⟨Z1839,(R Z5489 u106 106),Z1839,Z1839⟩,⟨(R Z2675 u124 124),Z6845,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z285,(R Z4155 u102 102),Z285,Z285⟩,⟨(R u24 Z1149 24),Z5008,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2138,(R Z5756 u102 102),Z2138,Z2138⟩,⟨Z2946,(R Z7146 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z471,Z4383,Z471,Z471⟩,⟨Z1359,(R Z5148 u102 102),Z1359,Z1359⟩,⟨(R (R Z2294 u106 106) u124 124),Z6170,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3395,(R (R Z7434 u16 16) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z611,(R Z4735 u20 20),Z611,Z611⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z5317 u20 20),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6537 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3645,Z7590,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R (R Z7732 u59 59) u64 64),(R u65 Z26 65)⟩,⟨Z696,Z4762,Z696,Z696⟩,⟨Z1735,(R (R Z5373 u20 20) u102 102),Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R Z6614 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z174,Z4012,Z174,Z174⟩,⟨Z1025,Z4906,Z1025,Z1025⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5552 u102 102) u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u126 Z2771 126),(R Z6877 u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z332,Z4233,Z332,Z332⟩,⟨(R u24 Z1205 24),Z5063,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2222,Z5978,Z2222,Z2222⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),Z7259,(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z511 u106 106),Z4515,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1451,(R Z5202 u20 20),Z1451,Z1451⟩,⟨(R (R u109 Z2328 109) u125 125),Z6270,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3488,(R (R Z7454 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,Z7749,(R u1 Z43 1)⟩,⟨(R Z771 u80 80),(R Z4789 u20 20),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u103 Z1797 103),(R Z5422 u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2576 49),(R Z6723 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z190,Z4054,Z190,Z190⟩,⟨(R u93 Z1076 93),(R Z4939 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2020 103),Z5612,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2835 u127 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z357,(R Z4292 u20 20),Z357,Z357⟩,⟨(R u93 Z1299 93),Z5091,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2243,Z6045,Z2243,Z2243⟩,⟨(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R Z7330 u59 59),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63)⟩⟩,⟨⟨Z556,(R Z4564 u106 106),Z556,Z556⟩,⟨(R u93 Z1489 93),Z5237,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z6350,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3550,(R (R Z7470 u16 16) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,Z7784,(R u1 Z90 1)⟩,⟨(R Z905 u20 20),Z4816,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1827,Z5459,Z1827,Z1827⟩,⟨Z2626,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z261,Z4106,Z261,Z261⟩,⟨Z1127,(R Z4972 u106 106),Z1127,Z1127⟩,⟨Z2047,(R (R Z5718 u102 102) u106 106),Z2047,Z2047⟩,⟨(R Z2888 u88 88),(R (R Z7078 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4336 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1343,Z5117,Z1343,Z1343⟩,⟨Z2260,Z6114,Z2260,Z2260⟩,⟨Z3339,(R (R Z7405 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z588 u16 16),(R Z4655 u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5278 u102 102) u106 106),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2473,Z6430,Z2473,Z2473⟩,⟨Z3615,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R (R (R Z7817 u59 59) u64 64) u104 104),(R u65 Z128 65)⟩,⟨(R u27 Z953 27),Z4855,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1848,Z5499,Z1848,Z1848⟩,⟨(R Z2679 u124 124),Z6851,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z295 u102 102),Z4171,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 Z1158 24),Z5016,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2156,(R Z5770 u106 106),Z2156,Z2156⟩,⟨(R Z2971 u62 62),(R (R Z7189 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z477,(R Z4394 u106 106),Z477,Z477⟩,⟨(R (R u27 Z1381 27) u31 31),(R (R Z5158 u102 102) u106 106),(R (R u27 Z1381 27) u31 31),(R (R u27 Z1381 27) u31 31)⟩,⟨(R u45 Z2302 45),Z6189,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3433,(R (R Z7438 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z615,Z4740,Z615,Z615⟩,⟨(R Z1655 u80 80),(R Z5323 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),Z6550,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3654,Z7688,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R Z7697 u104 104),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4746,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5335 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6570 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z150,Z3984,Z150,Z150⟩,⟨Z972,Z4864,Z972,Z972⟩,⟨Z1859,Z5516,Z1859,Z1859⟩,⟨(R u113 Z2719 113),(R Z6858 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4194,Z300,Z300⟩,⟨Z1186,(R Z5036 u106 106),Z1186,Z1186⟩,⟨Z2161,(R (R Z5798 u102 102) u106 106),Z2161,Z2161⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R Z7195 u16 16) u80 80),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z488,Z4406,Z488,Z488⟩,⟨(R u27 Z1414 27),(R Z5173 u106 106),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6206,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3452,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,Z7738,(R u65 Z31 65)⟩,⟨(R Z720 u80 80),Z4770,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R (R Z5383 u20 20) u102 102) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2550 113),Z6638,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z179,(R Z4022 u106 106),Z179,Z179⟩,⟨(R Z1036 u88 88),(R Z4914 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1940,(R Z5568 u106 106),Z1940,Z1940⟩,⟨Z2787,(R (R Z6932 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z340,Z4239,Z340,Z340⟩,⟨(R u24 Z1216 24),Z5069,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨(R u126 Z3198 126),(R (R Z7270 u59 59) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4527 u106 106),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R (R Z1463 u91 91) u124 124),Z5211,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u45 Z2334 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3496,(R (R (R Z7459 u16 16) u59 59) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,Z7756,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4795 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1810 103),Z5432,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u49 Z2591 49),(R Z6771 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4062,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1091,Z4952,Z1091,Z1091⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5632 u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u24 Z2850 24),(R Z7001 u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z366,Z4314,Z366,Z366⟩,⟨Z1321,Z5097,Z1321,Z1321⟩,⟨Z2249,Z6066,Z2249,Z2249⟩,⟨(R (R Z3315 u124 124) u127 127),Z7364,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z563 u91 91),(R (R Z4595 u102 102) u106 106),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u93 Z1496 93),Z5243,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6378,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3570,(R (R Z7475 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R Z7800 u104 104),(R u1 Z101 1)⟩,⟨Z921,Z4822,Z921,Z921⟩,⟨Z1832,Z5468,Z1832,Z1832⟩,⟨Z2660,(R Z6831 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z267,Z4130,Z267,Z267⟩,⟨(R Z1142 u88 88),Z4981,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2055 u39 39),(R Z5733 u106 106),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2893,Z7100,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z447 65),Z4351,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z5123,Z1349,Z1349⟩,⟨Z2275,(R Z6138 u104 104),Z2275,Z2275⟩,⟨Z3359,(R (R Z7412 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z595,Z4676,Z595,Z595⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5293 u106 106),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6494,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3632,Z7526,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R Z7706 u104 104),(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4753,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5345 u20 20) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6586,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z163,Z3992,Z163,Z163⟩,⟨(R Z986 u91 91),(R Z4883 u106 106),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R Z1866 u104 104),(R Z5535 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2750,(R (R Z6862 u64 64) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R Z323 u39 39),Z4210,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1195 u88 88),Z5043,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2210 u59 59),(R Z5839 u106 106),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u60 Z3066 60),(R Z7240 u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z499,(R Z4442 u106 106),Z499,Z499⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5183,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u109 Z2317 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3458,(R (R Z7447 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R Z7742 u104 104),(R u1 Z36 1)⟩,⟨Z742,(R Z4775 u102 102),Z742,Z742⟩,⟨Z1765,(R (R Z5398 u20 20) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2554 113),Z6674,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z183,Z4030,Z183,Z183⟩,⟨(R Z1040 u88 88),Z4926,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1947,(R Z5599 u102 102),Z1947,Z1947⟩,⟨(R u103 Z2816 103),(R (R Z6937 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4262 u20 20),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 (R Z1224 u20 20) 24),(R (R Z5079 u20 20) u102 102),(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7282 u64 64),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨Z534,Z4536,Z534,Z534⟩,⟨(R u29 Z1471 29),Z5217,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2359 109),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3505,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,(R Z7771 u104 104),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4803,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1820,Z5437,Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4082,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1099 24),(R Z4957 u102 102),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u103 Z2029 103),Z5639,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u24 Z2859 24),(R (R Z7038 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z380,Z4319,Z380,Z380⟩,⟨Z1329,Z5105,Z1329,Z1329⟩,⟨Z2253,Z6082,Z2253,Z2253⟩,⟨Z3320,(R (R Z7376 u64 64) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z568,(R Z4603 u102 102),Z568,Z568⟩,⟨(R u29 Z1503 29),Z5262,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2446,(R Z6394 u59 59),Z2446,Z2446⟩,⟨Z3589,(R (R Z7479 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R Z7804 u104 104),(R u65 Z115 65)⟩,⟨Z926,(R Z4831 u106 106),Z926,Z926⟩,⟨Z1836,(R Z5476 u102 102),Z1836,Z1836⟩,⟨Z2667,Z6841,Z2667,Z2667⟩⟩,⟨⟨Z276,Z4138,Z276,Z276⟩,⟨Z1146,(R Z5003 u102 102),Z1146,Z1146⟩,⟨(R u109 Z2122 109),Z5743,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2934 113),Z7131,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z460,Z4370,Z460,Z460⟩,⟨Z1356,Z5142,Z1356,Z1356⟩,⟨(R (R Z2291 u106 106) u124 124),Z6154,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3382,(R (R Z7419 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z605,Z4696,Z605,Z605⟩,⟨(R u93 Z1593 93),Z5303,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2497 49),(R Z6525 u59 59),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3641,Z7581,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3713,Z7715,(R u65 Z23 65)⟩,⟨(R Z693 u16 16),Z4758,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1723,(R Z5367 u20 20),Z1723,Z1723⟩,⟨(R u49 Z2525 49),(R Z6602 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z167 u20 20),Z4006,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1019,Z4890,Z1019,Z1019⟩,⟨(R Z1870 u104 104),(R Z5542 u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u126 Z2762 126),Z6869,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z329,(R Z4220 u102 102),Z329,Z329⟩,⟨(R Z1199 u88 88),Z5059,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2219,Z5962,Z2219,Z2219⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),Z7250,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z508 u106 106),Z4452,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 Z1429 60),(R Z5198 u20 20),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2322 109),Z6258,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3464,(R (R (R Z7451 u16 16) u59 59) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R (R Z7746 u59 59) u104 104),(R u1 Z40 1)⟩,⟨(R (R Z748 u16 16) u31 31),(R Z4784 u20 20),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1789,Z5418,Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R (R Z6710 u59 59) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z187,Z4034,Z187,Z187⟩,⟨(R u29 Z1056 29),Z4932,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2015 103),Z5604,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2823 103),(R (R Z6941 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z353,(R (R Z4278 u20 20) u102 102),Z353,Z353⟩,⟨(R u29 (R u27 Z1255 27) 29),(R Z5084 u20 20),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R (R Z7305 u16 16) u59 59) u80 80),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z545,(R Z4555 u102 102),Z545,Z545⟩,⟨(R u93 Z1485 93),(R Z5228 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6334 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3545,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z87,Z3825,(R (R Z7775 u64 64) u104 104),Z87⟩,⟨Z883,Z4809,Z883,Z883⟩,⟨Z1824,(R Z5455 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2615 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z255,Z4100,Z255,Z255⟩,⟨(R u24 Z1111 24),Z4968,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2044,Z5711,Z2044,Z2044⟩,⟨Z2871,(R (R Z7072 u16 16) u80 80),Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4332,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1335,Z5110,Z1335,Z1335⟩,⟨Z2257,(R Z6098 u64 64),Z2257,Z2257⟩,⟨Z3333,(R (R Z7402 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z579,(R Z4608 u102 102),Z579,Z579⟩,⟨(R u93 Z1527 93),(R Z5270 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6418 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3596,(R (R (R Z7484 u16 16) u59 59) u80 80),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3883,(R Z7808 u104 104),(R u65 Z125 65)⟩,⟨Z933,(R Z4850 u102 102),Z933,Z933⟩,⟨Z1844,(R Z5490 u106 106),Z1844,Z1844⟩,⟨(R Z2676 u124 124),(R Z6847 u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z287,(R Z4156 u102 102),Z287,Z287⟩,⟨(R u24 Z1151 24),(R Z5012 u102 102),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2150,(R Z5757 u102 102),Z2150,Z2150⟩,⟨(R u60 Z2950 60),(R (R Z7172 u59 59) u64 64),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z472,Z4384,Z472,Z472⟩,⟨(R u27 Z1363 27),(R Z5150 u106 106),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u45 Z2297 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3417,(R (R Z7435 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z612 u80 80),Z4736,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1639,(R (R Z5318 u20 20) u102 102),Z1639,Z1639⟩,⟨(R u113 Z2508 113),(R Z6538 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3649,(R Z7597 u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3725,(R Z7733 u104 104),(R u65 Z27 65)⟩,⟨Z714,Z4763,Z714,Z714⟩,⟨Z1736,(R (R Z5375 u20 20) u106 106),Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R Z6618 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z175,(R Z4013 u102 102),Z175,Z175⟩,⟨Z1029,Z4907,Z1029,Z1029⟩,⟨Z1925,(R Z5554 u102 102),Z1925,Z1925⟩,⟨Z2773,(R (R Z6883 u59 59) u64 64),Z2773,Z2773⟩⟩,⟨⟨(R u103 Z333 103),Z4234,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1209 24),(R Z5064 u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2223,Z5986,Z2223,Z2223⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7265 u104 104),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z512,(R Z4518 u102 102),Z512,Z512⟩,⟨Z1453,(R Z5203 u20 20),Z1453,Z1453⟩,⟨Z2329,Z6278,Z2329,Z2329⟩,⟨Z3489,(R (R Z7455 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,Z7750,(R u1 Z44 1)⟩,⟨(R Z772 u80 80),(R (R Z4790 u20 20) u102 102),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z1798 103),(R Z5424 u106 106),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2578 49),Z6724,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z191,Z4055,Z191,Z191⟩,⟨(R u93 Z1077 93),(R Z4941 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2021 103),Z5613,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2840,Z6948,Z2840,Z2840⟩⟩,⟨⟨(R u24 Z359 24),(R Z4294 u20 20),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1304 u91 91),Z5092,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2244,Z6046,Z2244,Z2244⟩,⟨(R u126 Z3304 126),Z7353,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z559 u91 91),Z4568,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 Z1490 93),(R Z5238 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6358,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3563,(R (R Z7471 u16 16) u80 80),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R Z7785 u59 59),(R u1 Z91 1)⟩,⟨(R Z906 u20 20),(R Z4817 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1828,Z5460,Z1828,Z1828⟩,⟨Z2628,Z6796,Z2628,Z2628⟩⟩,⟨⟨Z262,Z4108,Z262,Z262⟩,⟨Z1128,Z4973,Z1128,Z1128⟩,⟨Z2048,(R Z5719 u102 102),Z2048,Z2048⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z7079 u16 16) u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4341 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,(R Z5118 u102 102),Z1344,Z1344⟩,⟨(R u60 Z2261 60),Z6118,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3351,(R (R Z7406 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z589,(R Z4656 u106 106),Z589,Z589⟩,⟨(R u93 Z1531 93),(R Z5279 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6434,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3616,(R (R (R (R Z7488 u16 16) u59 59) u64 64) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3974,(R Z7822 u64 64),(R u65 Z129 65)⟩,⟨(R u27 Z954 27),(R Z4859 u102 102),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1852,Z5510,Z1852,Z1852⟩,⟨(R Z2680 u124 124),Z6853,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z296 u102 102),Z4172,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1160,Z5017,Z1160,Z1160⟩,⟨Z2157,Z5774,Z2157,Z2157⟩,⟨(R u126 Z2979 126),(R (R Z7191 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z478,Z4402,Z478,Z478⟩,⟨(R (R (R u27 Z1382 27) u31 31) u59 59),(R Z5159 u102 102),(R (R (R u27 Z1382 27) u31 31) u59 59),(R (R (R u27 Z1382 27) u31 31) u59 59)⟩,⟨(R u45 Z2303 45),Z6190,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3434,(R (R Z7439 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z616 u80 80),Z4741,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5329 u20 20),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z6554,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3658,(R Z7689 u104 104),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3677,Z7698,(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4747,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5336 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6574,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z152,(R Z3988 u20 20),Z152,Z152⟩,⟨(R Z983 u91 91),(R (R Z4869 u102 102) u106 106),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨Z1860,Z5517,Z1860,Z1860⟩,⟨(R u113 Z2720 113),(R Z6859 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z308,Z4195,Z308,Z308⟩,⟨Z1190,(R Z5037 u106 106),Z1190,Z1190⟩,⟨Z2162,(R Z5802 u102 102),Z2162,Z2162⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R Z7197 u16 16) u80 80),(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z491,Z4407,Z491,Z491⟩,⟨(R u27 Z1416 27),(R Z5174 u106 106),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2313 109),Z6210,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3454,(R (R Z7444 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7739 u59 59),(R u65 Z32 65)⟩,⟨(R Z721 u80 80),Z4771,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1761 u102 102),(R (R Z5385 u20 20) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2551 113),(R Z6650 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z180,(R Z4024 u106 106),Z180,Z180⟩,⟨(R Z1037 u88 88),Z4916,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1943,Z5572,Z1943,Z1943⟩,⟨(R u63 Z2796 63),(R (R Z6933 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4254 u20 20),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 Z1217 24),(R Z5073 u20 20),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2231,Z6006,Z2231,Z2231⟩,⟨(R u126 Z3199 126),(R (R Z7271 u64 64) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u27 Z524 27),Z4531,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5212,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2336 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R Z7757 u59 59),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4799,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1815,Z5433,Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4066,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1095,Z4953,Z1095,Z1095⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5633 u106 106),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2852,(R Z7009 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u24 Z369 24),Z4315,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1322,Z5098,Z1322,Z1322⟩,⟨(R u60 Z2250 60),(R Z6070 u104 104),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3317,(R Z7371 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4596 u102 102) u106 106),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5258,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2421 109),Z6382,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3572,(R (R Z7476 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R (R Z7801 u59 59) u104 104),(R u1 Z102 1)⟩,⟨Z922,Z4827,Z922,Z922⟩,⟨Z1833,Z5469,Z1833,Z1833⟩,⟨Z2661,Z6833,Z2661,Z2661⟩⟩,⟨⟨Z268,Z4134,Z268,Z268⟩,⟨(R Z1143 u88 88),Z4986,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),(R Z5734 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),(R Z7127 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4352,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1353,Z5138,Z1353,Z1353⟩,⟨Z2277,Z6142,Z2277,Z2277⟩,⟨Z3372,(R (R Z7413 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z599,Z4680,Z599,Z599⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5294 u106 106),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2490 49),(R Z6502 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3633,Z7533,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R Z7709 u104 104),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4754,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5347 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z6590,Z2522,Z2522⟩⟩,⟨⟨(R Z164 u20 20),Z3994,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z988 u91 91),(R Z4884 u106 106),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z1867 u104 104),Z5536,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2755 u62 62),Z6863,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z324 u39 39),Z4214,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R Z1196 u88 88),Z5047,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2212 u59 59),(R Z5843 u106 106),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u60 Z3067 60),Z7244,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z502,(R Z4443 u106 106),Z502,Z502⟩,⟨(R u60 (R u27 Z1423 27) 60),(R Z5193 u20 20),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u109 Z2318 109),Z6238,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3460,(R (R Z7448 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R Z7743 u104 104),(R u1 Z37 1)⟩,⟨(R (R Z745 u16 16) u31 31),(R Z4777 u106 106),(R (R Z745 u16 16) u31 31),(R (R Z745 u16 16) u31 31)⟩,⟨(R Z1786 u39 39),(R (R Z5399 u20 20) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2555 113),Z6690,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z184,Z4031,Z184,Z184⟩,⟨(R Z1041 u88 88),Z4927,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1948,(R Z5601 u106 106),Z1948,Z1948⟩,⟨Z2817,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u103 Z345 103),(R Z4270 u20 20),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 (R Z1226 u20 20) 24),(R (R Z5081 u20 20) u106 106),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2237,(R Z6022 u59 59),Z2237,Z2237⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7296 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨Z539,Z4538,Z539,Z539⟩,⟨(R u29 Z1477 29),Z5224,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z6322 u16 16) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3506,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3821,(R Z7772 u104 104),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4804 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1821,Z5438,Z1821,Z1821⟩,⟨(R u113 Z2612 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4087 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1106 24),(R Z4959 u106 106),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2041,Z5643,Z2041,Z2041⟩,⟨(R Z2861 u64 64),(R (R Z7053 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4326,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1330,(R Z5106 u102 102),Z1330,Z1330⟩,⟨(R u60 Z2254 60),Z6086,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3321,(R Z7381 u59 59),Z3321,Z3321⟩⟩,⟨⟨Z569,(R Z4604 u102 102),Z569,Z569⟩,⟨(R u29 Z1505 29),Z5263,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2456 u64 64),(R Z6398 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3591,(R (R Z7480 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R Z7805 u104 104),(R u65 Z116 65)⟩,⟨Z927,Z4833,Z927,Z927⟩,⟨Z1837,(R Z5477 u102 102),Z1837,Z1837⟩,⟨Z2670,Z6842,Z2670,Z2670⟩⟩,⟨⟨Z281,Z4146,Z281,Z281⟩,⟨(R Z1147 u88 88),(R Z5005 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z5754 u102 102) u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2939 113),(R Z7137 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z465,Z4378,Z465,Z465⟩,⟨Z1357,Z5143,Z1357,Z1357⟩,⟨(R (R Z2292 u106 106) u124 124),Z6158,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3384,(R (R (R Z7421 u16 16) u59 59) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z606,Z4733,Z606,Z606⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5313 u20 20),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2505 49),(R Z6530 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3642,(R Z7587 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,(R Z7716 u59 59),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),(R Z4759 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1725,(R Z5368 u20 20),Z1725,Z1725⟩,⟨(R u49 Z2526 49),(R Z6606 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z172,Z4010,Z172,Z172⟩,⟨Z1023,Z4894,Z1023,Z1023⟩,⟨Z1871,(R Z5544 u106 106),Z1871,Z1871⟩,⟨Z2764,(R Z6872 u59 59),Z2764,Z2764⟩⟩,⟨⟨(R u103 Z330 103),(R Z4227 u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 Z1203 24),Z5060,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2220,(R (R Z5970 u16 16) u80 80),Z2220,Z2220⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),Z7251,(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z509 u106 106),Z4454,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1432 60),(R (R Z5199 u20 20) u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2324 109),(R Z6262 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R (R Z7747 u64 64) u104 104),(R u1 Z41 1)⟩,⟨(R (R Z749 u16 16) u31 31),(R Z4785 u20 20),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R Z1791 u39 39),Z5420,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2574,(R (R Z6716 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z188,Z4036,Z188,Z188⟩,⟨(R u29 Z1057 29),Z4933,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2016 103),(R Z5608 u102 102),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2829 103),(R (R Z6943 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z354,(R (R Z4280 u20 20) u102 102),Z354,Z354⟩,⟨(R u93 Z1286 93),Z5088,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z547,(R Z4556 u102 102),Z547,Z547⟩,⟨(R u93 Z1486 93),Z5230,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z6342 u16 16) u59 59) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3546,(R (R Z7468 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z7781 u64 64),Z88⟩,⟨Z900,Z4813,Z900,Z900⟩,⟨Z1825,(R Z5457 u106 106),Z1825,Z1825⟩,⟨(R u113 Z2616 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z256,Z4103,Z256,Z256⟩,⟨Z1114,Z4969,Z1114,Z1114⟩,⟨Z2045,Z5712,Z2045,Z2045⟩,⟨Z2877,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4334 u102 102),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1336,Z5111,Z1336,Z1336⟩,⟨(R u60 Z2258 60),Z6106,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3335,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z580,(R Z4650 u106 106),Z580,Z580⟩,⟨(R u93 Z1528 93),Z5272,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6422,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3613,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3884,(R Z7809 u104 104),(R u65 Z126 65)⟩,⟨Z934,(R Z4852 u106 106),Z934,Z934⟩,⟨Z1846,Z5494,Z1846,Z1846⟩,⟨Z2677,(R Z6848 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z290,(R Z4162 u106 106),Z290,Z290⟩,⟨(R u24 Z1154 24),(R Z5014 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2151,(R Z5768 u106 106),Z2151,Z2151⟩,⟨(R u60 Z2961 60),(R (R Z7173 u16 16) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z475,(R Z4386 u102 102),Z475,Z475⟩,⟨(R u27 Z1368 27),Z5152,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u45 Z2298 45),Z6178,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3422,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3422,Z3422⟩⟩,⟨⟨(R Z613 u80 80),Z4737,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5320 u20 20) u106 106),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),Z6542,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3651,(R Z7605 u104 104),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3726,Z7734,(R u65 Z28 65)⟩,⟨Z715,Z4764,Z715,Z715⟩,⟨Z1737,(R Z5376 u20 20),Z1737,Z1737⟩,⟨(R u49 Z2531 49),(R (R Z6622 u59 59) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z176,(R Z4014 u102 102),Z176,Z176⟩,⟨Z1030,Z4910,Z1030,Z1030⟩,⟨Z1935,(R Z5555 u102 102),Z1935,Z1935⟩,⟨(R u126 Z2775 126),(R (R Z6886 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z334,Z4235,Z334,Z334⟩,⟨(R u24 Z1210 24),(R Z5066 u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2224,Z5990,Z2224,Z2224⟩,⟨(R u126 Z3195 126),(R Z7266 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4519 u102 102),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1456,(R Z5204 u20 20),Z1456,Z1456⟩,⟨(R u45 Z2330 45),Z6282,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3491,(R (R Z7456 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R Z7753 u64 64),(R u1 Z45 1)⟩,⟨(R Z773 u80 80),(R (R Z4792 u20 20) u106 106),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1800,Z5425,Z1800,Z1800⟩,⟨(R u49 Z2579 49),(R (R Z6733 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z192,Z4056,Z192,Z192⟩,⟨(R u93 Z1082 93),(R Z4942 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2022 103),(R (R Z5618 u102 102) u106 106),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u24 Z2844 24),Z6949,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z360,(R Z4295 u20 20),Z360,Z360⟩,⟨Z1307,(R Z5093 u102 102),Z1307,Z1307⟩,⟨(R u60 Z2245 60),Z6050,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u126 Z3305 126),(R Z7354 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z560,Z4572,Z560,Z560⟩,⟨(R u93 Z1491 93),(R Z5240 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6362,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3564,(R (R (R Z7472 u16 16) u59 59) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R Z7797 u104 104),(R u1 Z92 1)⟩,⟨(R Z907 u20 20),(R Z4819 u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1829,(R Z5464 u102 102),Z1829,Z1829⟩,⟨(R u60 Z2633 60),(R Z6810 u104 104),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z263,Z4122,Z263,Z263⟩,⟨Z1131,Z4974,Z1131,Z1131⟩,⟨Z2049,(R Z5720 u102 102),Z2049,Z2049⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R (R Z7080 u16 16) u59 59) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4342 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R Z5120 u106 106),Z1345,Z1345⟩,⟨(R u60 Z2262 60),Z6126,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3352,(R (R Z7408 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z591 u16 16),(R Z4658 u106 106),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1532 93),(R Z5280 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2484 u80 80),Z6438,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3618,(R Z7520 u59 59),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3975,Z7833,(R u65 Z130 65)⟩,⟨(R Z959 u20 20),(R Z4861 u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1853,Z5511,Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R Z6855 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4174,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1161,(R (R Z5022 u102 102) u106 106),Z1161,Z1161⟩,⟨Z2158,Z5775,Z2158,Z2158⟩,⟨(R u126 Z2990 126),(R (R Z7192 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z483,Z4403,Z483,Z483⟩,⟨(R (R (R u27 Z1383 27) u31 31) u59 59),(R Z5160 u102 102),(R (R (R u27 Z1383 27) u31 31) u59 59),(R (R (R u27 Z1383 27) u31 31) u59 59)⟩,⟨(R u45 Z2305 45),Z6194,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3437,(R (R Z7440 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨(R Z617 u80 80),(R Z4742 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5330 u20 20),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z6558,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3671,Z7690,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3689,Z7699,(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4751,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5341 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6578,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z159,Z3990,Z159,Z159⟩,⟨(R Z984 u91 91),(R Z4871 u102 102),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1864,Z5532,Z1864,Z1864⟩,⟨(R Z2731 u125 125),(R Z6860 u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z314,Z4198,Z314,Z314⟩,⟨Z1192,(R Z5038 u106 106),Z1192,Z1192⟩,⟨Z2189,(R Z5807 u102 102),Z2189,Z2189⟩,⟨(R (R Z3049 u91 91) u124 124),(R (R (R Z7200 u16 16) u59 59) u80 80),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z496,Z4408,Z496,Z496⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5178,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u109 Z2314 109),Z6218,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3455,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7740 u64 64),(R u65 Z34 65)⟩,⟨Z722,Z4773,Z722,Z722⟩,⟨(R Z1762 u106 106),(R (R Z5386 u20 20) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2552 113),Z6654,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z181,Z4028,Z181,Z181⟩,⟨(R Z1038 u88 88),Z4917,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1945,Z5577,Z1945,Z1945⟩,⟨(R u63 Z2805 63),(R (R Z6935 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4256 u20 20),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1221 24),(R Z5075 u20 20),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2233,Z6010,Z2233,Z2233⟩,⟨(R u126 Z3201 126),Z7272,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u27 Z529 27),Z4534,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R Z1465 u124 124),(R Z5213 u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2338 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3500,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R Z7758 u64 64),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4800,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1818,(R Z5434 u102 102),Z1818,Z1818⟩,⟨(R u113 Z2603 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4070,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1096 24),Z4955,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z5634 u106 106),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u24 Z2853 24),(R Z7011 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u24 Z372 24),Z4316,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1327,Z5102,Z1327,Z1327⟩,⟨Z2251,Z6074,Z2251,Z2251⟩,⟨Z3318,(R Z7372 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z565,(R Z4599 u102 102),Z565,Z565⟩,⟨(R u29 Z1501 29),(R Z5259 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6386,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3574,(R (R (R Z7477 u16 16) u59 59) u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R (R Z7802 u64 64) u104 104),(R u1 Z103 1)⟩,⟨Z923,Z4828,Z923,Z923⟩,⟨Z1834,(R (R Z5474 u102 102) u106 106),Z1834,Z1834⟩,⟨Z2664,Z6839,Z2664,Z2664⟩⟩,⟨⟨Z270,Z4135,Z270,Z270⟩,⟨(R Z1144 u88 88),Z4987,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2095 45),Z5738,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2927 113),Z7128,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,Z4354,Z455,Z455⟩,⟨Z1354,(R Z5139 u102 102),Z1354,Z1354⟩,⟨Z2286,Z6146,Z2286,Z2286⟩,⟨Z3373,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z600,Z4694,Z600,Z600⟩,⟨(R u93 Z1581 93),Z5298,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),Z6506,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3635,(R Z7538 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7712,(R u65 Z21 65)⟩,⟨Z671,Z4755,Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5364 u20 20) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6594 u59 59),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3995,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1017,(R Z4885 u106 106),Z1017,Z1017⟩,⟨Z1868,Z5537,Z1868,Z1868⟩,⟨(R Z2756 u62 62),Z6864,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z325 u39 39),Z4215,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1197 u88 88),(R Z5057 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2214 u59 59),Z5853,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨(R u60 Z3068 60),Z7248,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z506,Z4450,Z506,Z506⟩,⟨Z1425,(R Z5194 u20 20),Z1425,Z1425⟩,⟨(R u109 Z2319 109),Z6242,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3462,(R (R Z7449 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R Z7744 u104 104),(R u1 Z38 1)⟩,⟨(R Z746 u16 16),Z4779,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1787 u39 39),(R Z5403 u20 20),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2556 113),(R Z6694 u59 59),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z185,Z4032,Z185,Z185⟩,⟨Z1042,(R Z4928 u102 102),Z1042,Z1042⟩,⟨Z1949,Z5602,Z1949,Z1949⟩,⟨(R u103 Z2819 103),(R (R Z6939 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4274 u20 20),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 (R Z1227 u20 20) 24),(R Z5082 u20 20),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2238,(R Z6026 u64 64),Z2238,Z2238⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7297 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z542,Z4539,Z542,Z542⟩,⟨(R (R (R u29 Z1483 29) u31 31) u61 61),Z5225,(R (R (R u29 Z1483 29) u31 31) u61 61),(R (R (R u29 Z1483 29) u31 31) u61 61)⟩,⟨Z2382,(R (R Z6326 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3528,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R Z7773 u104 104),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4806 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1822,Z5439,Z1822,Z1822⟩,⟨(R u113 Z2613 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,(R Z4095 u106 106),Z244,Z244⟩,⟨(R u24 Z1107 24),Z4961,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2042,(R Z5708 u102 102),Z2042,Z2042⟩,⟨Z2867,(R (R Z7069 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4330,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1331,(R Z5108 u106 106),Z1331,Z1331⟩,⟨Z2255,Z6090,Z2255,Z2255⟩,⟨Z3325,(R Z7387 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z573,(R Z4606 u102 102),Z573,Z573⟩,⟨(R u29 Z1506 29),Z5264,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6410,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3593,(R (R (R Z7481 u16 16) u59 59) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R (R Z7806 u59 59) u104 104),(R u65 Z117 65)⟩,⟨Z931,Z4834,Z931,Z931⟩,⟨Z1838,(R Z5488 u106 106),Z1838,Z1838⟩,⟨Z2673,Z6843,Z2673,Z2673⟩⟩,⟨⟨Z284,(R Z4154 u102 102),Z284,Z284⟩,⟨Z1148,Z5007,Z1148,Z1148⟩,⟨(R Z2133 u106 106),(R Z5755 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2942 u125 125),Z7139,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z466,Z4382,Z466,Z466⟩,⟨Z1358,Z5144,Z1358,Z1358⟩,⟨(R Z2293 u124 124),(R Z6162 u59 59),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3385,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z607,Z4734,Z607,Z607⟩,⟨Z1606,(R Z5316 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2506 113),Z6534,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3644,(R Z7589 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,(R Z7717 u64 64),(R u65 Z25 65)⟩,⟨(R Z695 u16 16),(R Z4761 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1734,(R Z5369 u20 20),Z1734,Z1734⟩,⟨(R u49 Z2528 49),(R Z6610 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z173,Z4011,Z173,Z173⟩,⟨Z1024,Z4904,Z1024,Z1024⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5546,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u126 Z2769 126),(R Z6873 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z331,(R Z4228 u106 106),Z331,Z331⟩,⟨(R u24 Z1204 24),Z5062,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2221,Z5974,Z2221,Z2221⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z7257 u104 104),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),Z4455,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1450,(R (R Z5201 u20 20) u106 106),Z1450,Z1450⟩,⟨(R u109 Z2326 109),Z6266,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3467,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,Z7748,(R u1 Z42 1)⟩,⟨Z767,(R Z4788 u20 20),Z767,Z767⟩,⟨(R u103 Z1796 103),Z5421,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2575,Z6720,Z2575,Z2575⟩⟩,⟨⟨Z189,Z4050,Z189,Z189⟩,⟨(R u93 Z1070 93),(R Z4937 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2019 103),(R Z5610 u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2832 103),(R (R (R Z6944 u16 16) u59 59) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4286 u20 20) u106 106),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u93 Z1287 93),Z5089,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2242,(R (R Z6042 u16 16) u80 80),Z2242,Z2242⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7324 u104 104),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,(R Z4563 u106 106),Z551,Z551⟩,⟨(R u93 Z1487 93),Z5236,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3547,(R (R Z7469 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3830,Z7782,(R u1 Z89 1)⟩,⟨(R Z904 u20 20),Z4815,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1826,Z5458,Z1826,Z1826⟩,⟨(R u113 Z2617 113),(R (R (R Z6791 u16 16) u59 59) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z258,Z4104,Z258,Z258⟩,⟨Z1120,(R Z4970 u102 102),Z1120,Z1120⟩,⟨Z2046,Z5713,Z2046,Z2046⟩,⟨(R Z2887 u104 104),(R (R Z7075 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4335 u102 102),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1342,Z5116,Z1342,Z1342⟩,⟨(R u60 Z2259 60),(R (R Z6110 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3337,(R (R Z7404 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z585,(R Z4651 u106 106),Z585,Z585⟩,⟨(R u93 Z1529 93),Z5273,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2467,Z6426,Z2467,Z2467⟩,⟨Z3614,(R (R (R Z7486 u16 16) u59 59) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R (R Z7811 u64 64) u104 104),(R u65 Z127 65)⟩,⟨Z936,Z4854,Z936,Z936⟩,⟨Z1847,Z5495,Z1847,Z1847⟩,⟨(R Z2678 u124 124),Z6849,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z294,(R Z4163 u106 106),Z294,Z294⟩,⟨(R u24 Z1155 24),Z5015,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2152,(R Z5769 u106 106),Z2152,Z2152⟩,⟨(R u60 Z2962 60),(R (R Z7188 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z476,(R Z4388 u102 102),Z476,Z476⟩,⟨(R u27 Z1374 27),Z5153,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u45 Z2299 45),Z6182,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3432,(R (R Z7437 u16 16) u80 80),Z3432,Z3432⟩⟩,⟨⟨(R Z614 u80 80),Z4738,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1654 u88 88),(R Z5322 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2510 113),Z6546,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3652,Z7614,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3733,Z7735,(R u65 Z29 65)⟩,⟨(R Z718 u80 80),(R Z4768 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1754,(R Z5377 u20 20),Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z177,(R Z4015 u102 102),Z177,Z177⟩,⟨Z1031,Z4911,Z1031,Z1031⟩,⟨Z1936,(R Z5566 u106 106),Z1936,Z1936⟩,⟨(R u126 Z2778 126),(R (R Z6902 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u103 Z335 103),Z4236,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1211 24),Z5067,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2225,Z5994,Z2225,Z2225⟩,⟨(R u126 Z3196 126),(R Z7267 u104 104),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4520 u102 102),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5208,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2331 45),(R Z6290 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3493,(R (R Z7457 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,Z7754,(R u65 Z62 65)⟩,⟨(R Z774 u80 80),(R Z4793 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z1808 103),Z5426,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2587 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z193,(R Z4058 u20 20),Z193,Z193⟩,⟨(R u93 Z1083 93),(R Z4947 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2023 103),(R Z5620 u102 102),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2846,Z6987,Z2846,Z2846⟩⟩,⟨⟨(R u24 Z363 24),(R Z4296 u20 20),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1309,(R Z5095 u106 106),Z1309,Z1309⟩,⟨Z2246,Z6058,Z2246,Z2246⟩,⟨(R u126 Z3306 126),Z7356,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z561 u91 91),Z4575,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u93 Z1493 93),Z5241,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6366,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3566,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3860,(R Z7798 u104 104),(R u1 Z99 1)⟩,⟨Z908,Z4820,Z908,Z908⟩,⟨Z1830,(R Z5466 u106 106),Z1830,Z1830⟩,⟨(R u60 Z2645 60),Z6829,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z264,Z4123,Z264,Z264⟩,⟨Z1140,Z4975,Z1140,Z1140⟩,⟨Z2050,(R Z5721 u102 102),Z2050,Z2050⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4349,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,Z5121,Z1347,Z1347⟩,⟨Z2264,Z6130,Z2264,Z2264⟩,⟨Z3353,(R (R (R Z7409 u16 16) u59 59) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z593,(R Z4659 u106 106),Z593,Z593⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5281 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6442 u59 59),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3619,Z7522,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z139,Z3982,(R (R Z7851 u59 59) u64 64),Z139⟩,⟨Z968,Z4862,Z968,Z968⟩,⟨Z1854,(R Z5512 u102 102),Z1854,Z1854⟩,⟨(R u113 Z2708 113),(R Z6856 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4175,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1167,(R Z5024 u102 102),Z1167,Z1167⟩,⟨Z2159,Z5779,Z2159,Z2159⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z7193 u16 16) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z484,Z4404,Z484,Z484⟩,⟨(R (R (R u27 Z1385 27) u31 31) u59 59),(R Z5161 u102 102),(R (R (R u27 Z1385 27) u31 31) u59 59),(R (R (R u27 Z1385 27) u31 31) u59 59)⟩,⟨(R u45 Z2306 45),Z6198,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3439,(R (R Z7441 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨Z618,(R Z4744 u106 106),Z618,Z618⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5331 u20 20) u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2514 113),(R Z6562 u59 59),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3672,Z7691,Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40144 ok40144)
