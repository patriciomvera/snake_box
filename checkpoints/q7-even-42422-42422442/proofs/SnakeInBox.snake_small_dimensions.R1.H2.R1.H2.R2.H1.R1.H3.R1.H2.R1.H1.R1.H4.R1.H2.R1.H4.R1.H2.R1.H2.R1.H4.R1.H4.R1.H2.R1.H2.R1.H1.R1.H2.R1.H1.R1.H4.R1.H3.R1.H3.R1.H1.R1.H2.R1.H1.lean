import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s35827 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522845) (lf 9003074035555431710734) (lf 155653)) (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 963870381587218472) (lf 4362592311) (lf 4362592311)) (node (lf 6241755165) (lf 16845537300) (lf 6241755165) (lf 6241755165))) (node (node (lf 1677795335) (lf 3408207) (lf 127555697705016) (lf 1677795335)) (node (lf 11068532865973856059404) (lf 864774695634141208) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1035945575462789314) (lf 117659287601196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 1107975678689460260) (lf 15369543845) (lf 15369543845))) (node (node (lf 1225023080049508360) (lf 900803493190197272) (lf 7674674288259443916838) (lf 1225023080049508360)) (node (lf 134702591025331) (lf 819740897712603164) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510062301381) (lf 7896107283534492270646) (lf 121510062301381) (lf 121510062301381)) (node (lf 909359) (lf 140754334580840) (lf 909359) (lf 909359))) (node (node (lf 100615985488007) (lf 94568939094056) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825639465) (lf 7822194193255813709854) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269653250196) (lf 698140414741495816) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 860217) (lf 8560172030501967134728) (lf 860217) (lf 860217)))) (node (node (node (lf 1597579) (lf 3309863) (lf 1153055654958497812) (lf 1597579)) (node (lf 1026919682631049378) (lf 963882476215304259) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 864796144030826654) (lf 1135019264605519912) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 1130493676490096662) (lf 1843297) (lf 1843297))) (node (node (lf 1006739467) (lf 3473761) (lf 130855172161606) (lf 1006739467)) (node (lf 61027123585063) (lf 7822203197156533583896) (lf 61027123585063) (lf 61027123585063)) (node (lf 57729796874309) (lf 7822284274044454305838) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1130537658029604902) (lf 16040911047) (lf 16040911047))) (node (node (lf 46732801155093) (lf 878288799225069596) (lf 7674728341350577111096) (lf 46732801155093)) (node (lf 9002839869819446395028) (lf 7822203199355556839452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7449665551) (lf 9298059838636526469184) (lf 7449665551) (lf 7449665551)) (node (lf 16309182643) (lf 6051171642093026263048) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759285257) (lf 963864884028997667) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532881048) (lf 8264952079822667284510) (lf 105565532881048) (lf 105565532881048)) (node (lf 1108003719927611542) (lf 1130533257969762312) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345000124) (lf 91268860657676) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 6789149499130388987926) (lf 10000343173)) (node (lf 1035923583015338118) (lf 1135023665269669972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 7379508371979579588652) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 13154607172) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 3342701) (lf 17181802604) (lf 95118293049483)) (node (lf 131403384938639) (lf 100065759117336) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 7822239241346715402292) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 891820488761327684) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190661) (lf 963856087936163868) (lf 9076897063737167347768) (lf 99516071190661)) (node (lf 105015777091751) (lf 8265006121918684200988) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027423944) (lf 9298077857433082495048) (lf 14027423944) (lf 14027423944)) (node (lf 139104664461525) (lf 1153003977105915912) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253979) (lf 954862087988478004) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 109961766567966) (lf 1564843) (lf 1564843)) (node (lf 794697) (lf 1130512367516958732) (lf 794697) (lf 794697)) (node (lf 3195139) (lf 1153022669072302092) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 114360215797796) (lf 2617368583)) (node (lf 1400875) (lf 7379400274593406222360) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 7822284272944942678060) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 16846323828) (lf 7047258149) (lf 7047258149))) (node (node (lf 3154239499) (lf 3359103) (lf 9076626836764408348708) (lf 3154239499)) (node (lf 8929043885775664726162) (lf 9298113859841822457880) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1679437) (lf 8265060178308352278580) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 1130534361642156102) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 47832447000599) (lf 864777994370547742) (lf 9003056057440805912656) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 117658213859356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5704818709) (lf 8265105231896812109908) (lf 5704818709) (lf 5704818709)) (node (lf 135805995245751) (lf 9076536749378697986056) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 990895282651873428) (lf 1008906383028650038) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074909) (lf 918828887084204072) (lf 4094074909) (lf 4094074909)) (node (lf 1826971) (lf 1130494775464869902) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 127552879132686) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 6789077440436839301140) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 963880284506996808) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 918839882200645672) (lf 4228309039) (lf 4228309039)) (node (lf 16980386013) (lf 1130504671472320532) (lf 16980386013) (lf 16980386013))) (node (node (lf 4899151881) (lf 3424599) (lf 135252279214136) (lf 4899151881)) (node (lf 15906218155) (lf 1008889885857480728) (lf 15906218155) (lf 15906218155)) (node (lf 1035945575395639430) (lf 7084360467899201519662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 828753601303609382) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 954846689523949592) (lf 9076626837863919976486) (lf 1543675923)) (node (lf 103916265447589) (lf 954848888546983964) (lf 103916265447589) (lf 103916265447589)) (node (lf 130306960629957) (lf 8265060179407863906358) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040935598) (lf 1130537662861443182) (lf 16040935598) (lf 16040935598))) (node (node (lf 6715326495144419672198) (lf 112163272884264) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362543129) (lf 9297933719155262193694) (lf 4362543129) (lf 4362543129)) (node (lf 7986667543) (lf 747682759421771784) (lf 7986667543) (lf 7986667543)) (node (lf 2056427) (lf 8560181037701221892104) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1089541) (lf 3326251) (lf 107762206408726) (lf 1089541)) (node (lf 1368103) (lf 13690830915) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 1008923970718318632) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345474257) (lf 1130531059885998102) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 13624254603) (lf 3162467) (lf 127557308317776) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 9297942723055982067736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 57729259970569) (lf 7527172397661583638574) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 140754334040102) (lf 15503777959) (lf 15503777959))) (node (node (lf 83418980840616371656237074) (lf 864780749122306076) (lf 8560181064089500958776) (lf 83418980840616371656237074)) (node (lf 31339772796967) (lf 7379508363183486566428) (lf 31339772796967) (lf 31339772796967)) (node (lf 1504262754050555918) (lf 9298077853035035983936) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 7852679253) (lf 8781289765007005958152) (lf 7852679253) (lf 7852679253))) (node (node (lf 10330428896601853558792) (lf 11543273516) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516147) (lf 7896026205547059920926) (lf 516147) (lf 516147)) (node (lf 712789) (lf 1130537656016338952) (lf 712789) (lf 712789)) (node (lf 25636552766) (lf 114358605185036) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 8560117995003019984918) (lf 11074117765)) (node (lf 22542605918217) (lf 14362001475) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 8264952087519248678956) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 16845946950) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093893) (lf 3252619) (lf 17181868148) (lf 112710479093893)) (node (lf 1425580) (lf 8265006119719660945432) (lf 1425580) (lf 1425580)) (node (lf 936859236700815496) (lf 7527136372163099492404) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726059) (lf 1130531062973005892) (lf 15906726059) (lf 15906726059))) (node (node (lf 117108525670533) (lf 10469531676) (lf 9002902928456405270596) (lf 117108525670533)) (node (lf 135802102669479) (lf 109961632350236) (lf 135802102669479) (lf 135802102669479)) (node (lf 5839167571) (lf 9298122893429356281928) (lf 5839167571) (lf 5839167571)) (node (lf 1135041812513980628) (lf 107761266884616) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1269907) (lf 963877534721294388) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 8265060166213724373022) (lf 1466523) (lf 1466523)) (node (lf 12691792315561036808216) (lf 1130533258238197772) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3449251) (lf 1153049057351761932) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 135250937036836) (lf 9597689991)) (node (lf 11611234443) (lf 85772107743256) (lf 11611234443) (lf 11611234443)) (node (lf 125908377247941) (lf 7527172396562072010796) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 2097179) (lf 7852564549) (lf 7852564549))) (node (node (lf 783713206178758790) (lf 3473791) (lf 9076680879959936892964) (lf 783713206178758790)) (node (lf 64324987412501) (lf 138548666662936) (lf 64324987412501) (lf 64324987412501)) (node (lf 59928551661581) (lf 8265096207105371308084) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 140754334302278) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 87421443301523) (lf 918821190502998046) (lf 9076897090125446414440) (lf 87421443301523)) (node (lf 31339772813337) (lf 810734797835272222) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470319301) (lf 9298167936022699835476) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928128694) (lf 8560036922513145774088) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 34636696838159) (lf 1135007172595253302) (lf 34636696838159) (lf 34636696838159)) (node (lf 8389107741) (lf 900815587817930792) (lf 8389107741) (lf 8389107741)) (node (lf 2056395) (lf 891797947900542990) (lf 2056395) (lf 2056395)) (node (lf 3178773) (lf 17181032462) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 129752305074196) (lf 1335429)) (node (lf 1351717) (lf 13422362691) (lf 1351717) (lf 1351717)) (node (lf 516143) (lf 954873077803057192) (lf 516143) (lf 516143)) (node (lf 14832803997) (lf 1044920335634071572) (lf 14832803997) (lf 14832803997))) (node (node (lf 110511187370117) (lf 3391835) (lf 127556503011396) (lf 110511187370117)) (node (lf 12684992653) (lf 7379472332187444281368) (lf 12684992653) (lf 12684992653)) (node (lf 57729259987013) (lf 98967723868206) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 891803996086911014) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161191059) (lf 10200834072) (lf 8560226090190170095654) (lf 14161191059)) (node (lf 134702591025317) (lf 6715389547731715719196) (lf 134702591025317) (lf 134702591025317)) (node (lf 8117504253868195217548) (lf 8265105215404137693238) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986913395) (lf 1130538762775740532) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900678) (lf 548904) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 8264925058224903012382) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116164807) (lf 882790748243132424) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585126035516) (lf 1153049057083326472) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 4630585349) (lf 3408175) (lf 129752439291926) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 963886879429279828) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575609) (lf 16912449576) (lf 12953575609) (lf 12953575609)) (node (lf 1153045214564942032) (lf 11006148635) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 17181573200) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 7822230218754297856024) (lf 16040452267) (lf 16040452267)) (node (lf 7047028745) (lf 9298077843139431333934) (lf 7047028745) (lf 7047028745)) (node (lf 7047028777) (lf 1044936279022436408) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516071190675) (lf 918823944650850332) (lf 9002947957855609290808) (lf 99516071190675)) (node (lf 65424767508503) (lf 7084369465202851627036) (lf 65424767508503) (lf 65424767508503)) (node (lf 663629) (lf 9298113881832055013440) (lf 663629) (lf 663629)) (node (lf 8389566549) (lf 82472499068936) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094446217) (lf 900815587818102830) (lf 101715094446217) (lf 101715094446217)) (node (lf 417819) (lf 7527136360068471586846) (lf 417819) (lf 417819)) (node (lf 5839069209) (lf 140754333794312) (lf 5839069209) (lf 5839069209)) (node (lf 17249042656) (lf 134149814779916) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 9076680872263355498518) (lf 13221798021)) (node (lf 57727112241161) (lf 1135024766928781398) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 7527091331768779194412) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 15570526312) (lf 1925283) (lf 1925283))) (node (node (lf 918820095354028164) (lf 3219847) (lf 8560036937906308562980) (lf 918820095354028164)) (node (lf 1466419) (lf 109961363914776) (lf 1466419) (lf 1466419)) (node (lf 1044949476249731208) (lf 7527172400960118521908) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 1130537660042870852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822122132367603810436) (lf 1135014318951071772) (lf 9076843027138708570180) (lf 7822122132367603810436)) (node (lf 135801968418967) (lf 8265060165114212745244) (lf 135801968418967) (lf 135801968418967)) (node (lf 16309199059) (lf 7896161338824648720460) (lf 16309199059) (lf 16309199059)) (node (lf 9298262528114529304756) (lf 129751499767816) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10478164980977407000588) (lf 1135006073083625524) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056347) (lf 9298113863140357341214) (lf 2056347) (lf 2056347)) (node (lf 1827037) (lf 1130538755796418572) (lf 1827037) (lf 1827037)) (node (lf 3383707) (lf 8559964868217642598414) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 114360350015526) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 7379409281792660979736) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412634141899923931268) (lf 7822338316140471222316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1130494776941264932) (lf 16443580645) (lf 16443580645))) (node (node (lf 95668115988614) (lf 734173610880778264) (lf 9076689887159191650340) (lf 95668115988614)) (node (lf 64324987297813) (lf 7084261378811794538524) (lf 64324987297813) (lf 64324987297813)) (node (lf 100344827939109294114947084) (lf 117659824472116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598572) (lf 1130537660848177232) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 100615985504407) (lf 963857187447529502) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543159) (lf 954849988058611742) (lf 4362543159) (lf 4362543159)) (node (lf 121510330671253) (lf 138553498501216) (lf 121510330671253) (lf 121510330671253)) (node (lf 974965) (lf 7305739390291907379208) (lf 974965) (lf 974965))) (node (node (lf 10551816850382935736334) (lf 954868679756505152) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980123837) (lf 900818886352863272) (lf 16980123837) (lf 16980123837)) (node (lf 6510321749) (lf 1130533258372415502) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 7674674275065304383502) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 7305739396888977145876) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 954875276826345507) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 954875276826345512) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 1130537656821645332) (lf 15101321431) (lf 15101321431))) (node (node (lf 900803497552822404) (lf 3539291) (lf 17181474884) (lf 900803497552822404)) (node (lf 8707709974640019669132) (lf 94568200896536) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047028807) (lf 8264961095818015064110) (lf 7047028807) (lf 7047028807)) (node (lf 16577798375) (lf 1130531060959739942) (lf 16577798375) (lf 16577798375))) (node (node (lf 7748434236364146507923) (lf 1134996726496591896) (lf 1153049059096592422) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 94568469331996) (lf 134702322458773) (lf 134702322458773)) (node (lf 8707854109071898083468) (lf 138550679928886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443662547) (lf 76974940848136) (lf 16443662547) (lf 16443662547))) (node (node (lf 1677910037) (lf 819749701120606252) (lf 1677910037) (lf 1677910037)) (node (lf 105565532897460) (lf 7379508364282998194206) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116066455) (lf 936833943771676680) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224653501) (lf 6789068428839538032652) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2483200005) (lf 3391797) (lf 17181098006) (lf 2483200005)) (node (lf 127005875364007) (lf 1008922877850550356) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728441) (lf 7822203208151649861676) (lf 141300197728441) (lf 141300197728441)) (node (lf 106994141370981130044981282) (lf 16845684774) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 3020136461) (lf 3178861) (lf 135255500439656) (lf 3020136461)) (node (lf 12819226767) (lf 9297969744653746339864) (lf 12819226767) (lf 12819226767)) (node (lf 128107132035271) (lf 117659421818926) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 1130534360702631992) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 117110136283283) (lf 954848888547205148) (lf 9076843020541638803512) (lf 117110136283283)) (node (lf 93696104730988573316399126) (lf 100066027552796) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510223437) (lf 138551351017536) (lf 6510223437) (lf 6510223437)) (node (lf 68727329169461) (lf 7231799291609604079624) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101165338640520) (lf 11677491246) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548459) (lf 105563719991326) (lf 1548459) (lf 1548459)) (node (lf 6510256153) (lf 1130494775330652172) (lf 6510256153) (lf 6510256153)) (node (lf 17248813248) (lf 8560117989505461846028) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 9076843001849941131286) (lf 1543577607)) (node (lf 57728185999369) (lf 16912769148) (lf 57728185999369) (lf 57728185999369)) (node (lf 97926681079912863791333380) (lf 100067101294636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 15973179502) (lf 1876069) (lf 1876069))) (node (node (lf 1171471) (lf 3441021) (lf 7305739405685070168100) (lf 1171471)) (node (lf 12148170899) (lf 8265060162915189489688) (lf 12148170899) (lf 12148170899)) (node (lf 15772262603) (lf 109963242962996) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 1044943975603830854) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7822230220957885309060) (lf 810734798842003486) (lf 8781695123058330501190) (lf 7822230220957885309060)) (node (lf 7010591510958326464662) (lf 8265096193911231774748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8929188018558074372242) (lf 8265105227498765598796) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 974935) (lf 17180983304) (lf 974935) (lf 974935))) (node (node (lf 103914386137229) (lf 954863187500105782) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575917) (lf 138549069316126) (lf 4362575917) (lf 4362575917)) (node (lf 1810587) (lf 10403037198) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 101164599672846) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3457357) (lf 17181229094) (lf 13355901063)) (node (lf 59926403915789) (lf 8264852997332330070040) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839069255) (lf 7896161321232462676012) (lf 5839069255) (lf 5839069255)) (node (lf 15906676933) (lf 1130512369127571492) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435940873) (lf 810737553325326360) (lf 9076843009546522525732) (lf 5435940873)) (node (lf 93091568025196665124454420) (lf 8264852999531353325596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912724082829) (lf 7822284278442500816950) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135037413527748780) (lf 1130534363923857512) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118209782161559) (lf 10603749406) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953542185) (lf 6641602572536254922782) (lf 35737953542185) (lf 35737953542185)) (node (lf 990909030104334484) (lf 698136016694919176) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 974905) (lf 9076626821371245559816) (lf 974905) (lf 974905))) (node (node (lf 999886538786652302) (lf 12885450816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12684992669) (lf 1135006070465789992) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 1130537656418992142) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 9076689875064563744782) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548869) (lf 3359007) (lf 9003083042754686468110) (lf 548869)) (node (lf 319523) (lf 954873077803057219) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 1008906378532012072) (lf 4362592303) (lf 4362592303)) (node (lf 8389369885) (lf 738675560972320788) (lf 8389369885) (lf 8389369885))) (node (node (lf 2751537159) (lf 3457359) (lf 129754720993336) (lf 2751537159)) (node (lf 11068532865973856010252) (lf 900803493189976088) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 963880284776317062) (lf 123156845821996) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 1130538757407031332) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 149538950201356) (lf 918823944382414872) (lf 8560118003799113007142) (lf 149538950201356)) (node (lf 99517816152213) (lf 864776894657396764) (lf 99517816152213) (lf 99517816152213)) (node (lf 130306155323589) (lf 109963377180726) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040935654) (lf 1130534364192292972) (lf 16040935654) (lf 16040935654))) (node (node (lf 118208171532423) (lf 98966985670696) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825639449) (lf 7895981169550786134046) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 10402988040) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825528) (lf 9076680864566774104072) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1335443) (lf 3326247) (lf 90170020102166) (lf 1335443)) (node (lf 1026915284114751620) (lf 1008918473160097859) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 1008922871206674472) (lf 1581121) (lf 1581121)) (node (lf 6510321745) (lf 891797948437413910) (lf 6510321745) (lf 6510321745))) (node (node (lf 2885787659) (lf 3490145) (lf 134153707094086) (lf 2885787659)) (node (lf 61026049777679) (lf 7895990173451506008088) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120437257) (lf 7896071250339426730030) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1107976778201088038) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465157) (lf 89620666974236) (lf 8560172056890246201400) (lf 29139004465157)) (node (lf 9002857884217955877012) (lf 95667980976156) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1504262754050588742) (lf 7822338327135587500096) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 9224480056519836713138) (lf 6124958618387998687240) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677893641) (lf 963864889196724268) (lf 1677893641) (lf 1677893641)) (node (lf 516157) (lf 98966650126366) (lf 516157) (lf 516157)) (node (lf 1108007568553853078) (lf 1071941932593037320) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445872513899808129212) (lf 101164465455116) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3178809) (lf 8560036930209727168534) (lf 11074084997)) (node (lf 1035927981061849222) (lf 1008923970718318627) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 7527082324569524437036) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 16845930564) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093899) (lf 3285391) (lf 135255903092846) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 9297978751853001097240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595131529) (lf 7896026217641687826484) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 1130512371275055172) (lf 7315742763) (lf 7315742763))) (node (node (lf 117108257235077) (lf 963877533110681628) (lf 1153055657374416952) (lf 117108257235077)) (node (lf 105015777091735) (lf 105563585773596) (lf 105015777091735) (lf 105015777091735)) (node (lf 15034097868) (lf 116561655005256) (lf 15034097868) (lf 15034097868)) (node (lf 139104664461493) (lf 90169080578056) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 221203) (lf 954862082686738484) (lf 221203) (lf 221203)) (node (lf 1564827) (lf 9298059819944828796958) (lf 1564827) (lf 1564827)) (node (lf 6510157849) (lf 1130517865075179532) (lf 6510157849) (lf 6510157849)) (node (lf 3219847) (lf 8707908114877520871436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 127554355527716) (lf 2617434119)) (node (lf 3154485291) (lf 7822122132363240767512) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 8265006130714777223212) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 16509747227) (lf 7852630117) (lf 7852630117))) (node (node (lf 3154370575) (lf 3383707) (lf 1153022670682914852) (lf 3154370575)) (node (lf 1482805) (lf 8265105198911463276568) (lf 1482805) (lf 1482805)) (node (lf 59928820162629) (lf 112162266251316) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639725) (lf 1130537660177088582) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47832447049751) (lf 900806791725080606) (lf 9076843033735778336848) (lf 47832447049751)) (node (lf 9076653868811560468630) (lf 123155772080156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852433429) (lf 117661971955796) (lf 7852433429) (lf 7852433429)) (node (lf 135805189939383) (lf 1153011673687425032) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 990895282651873420) (lf 12215148598) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107765) (lf 954857684640038952) (lf 8389107765) (lf 8389107765)) (node (lf 1728715) (lf 828747553117241358) (lf 1728715) (lf 1728715)) (node (lf 3490065) (lf 130851414065166) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 101165002326036) (lf 1106053)) (node (lf 1368227) (lf 1008916280780783688) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 1008911876090232872) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 1130511268542185492) (lf 15101304989) (lf 15101304989))) (node (node (lf 4899282953) (lf 3211609) (lf 17181376568) (lf 4899282953)) (node (lf 12684992677) (lf 10200875032) (lf 12684992677) (lf 12684992677)) (node (lf 1646665) (lf 7527082325669036064814) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1130504672680280102) (lf 7047274535) (lf 7047274535))) (node (node (lf 82814444134824463330082835) (lf 963853888912646168) (lf 1153022670817132582) (lf 82814444134824463330082835)) (node (lf 103916265447573) (lf 1008892084880736284) (lf 103916265447573) (lf 103916265447573)) (node (lf 121509793800333) (lf 112162400469046) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040902830) (lf 1108016360619688046) (lf 16040902830) (lf 16040902830))) (node (node (lf 7895918115861830975622) (lf 117658683621416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 6641611579735509680158) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003799) (lf 1130494775062216712) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 9076689871766028861448) (lf 2072701) (lf 2072701)))) (node (node (node (lf 872488965) (lf 3375405) (lf 108861718052886) (lf 872488965)) (node (lf 30239724216359) (lf 13691805772) (lf 30239724216359) (lf 30239724216359)) (node (lf 175926223028284) (lf 14362001448) (lf 175926223028284) (lf 175926223028284)) (node (lf 1153045214564942032) (lf 1071941933532561430) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11476787339) (lf 3195235) (lf 129756331606096) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 6715425574329711493144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7047094345) (lf 109962840309806) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266164902) (lf 1130511270958104632) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840614172431630340) (lf 864776894858919964) (lf 9002902921859335503928) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 7527082315773431414812) (lf 34638441930791) (lf 34638441930791)) (node (lf 1712209) (lf 7896161332227578953792) (lf 1712209) (lf 1712209)) (node (lf 68727329415221) (lf 5534689829625983565832) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 84122774184073) (lf 13087637548) (lf 84122774184073) (lf 84122774184073)) (node (lf 516139) (lf 8264961087021922041886) (lf 516139) (lf 516139)) (node (lf 5839167513) (lf 1107970729612066824) (lf 5839167513) (lf 5839167513)) (node (lf 25636487230) (lf 127552744914956) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 9076626829067826954262) (lf 13221601413)) (node (lf 57727112241189) (lf 14362894422) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 98967589650476) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 13959299099) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835717) (lf 3424633) (lf 17181884534) (lf 112711552835717)) (node (lf 12886327468) (lf 105563317338136) (lf 12886327468) (lf 12886327468)) (node (lf 8560226109437932765320) (lf 7822284277342989189172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 1130533261996294212) (lf 16040943819) (lf 16040943819))) (node (node (lf 117110136348821) (lf 13087506460) (lf 9076689904751377694788) (lf 117110136348821)) (node (lf 135802102669463) (lf 9298059818845317169180) (lf 135802102669463) (lf 135802102669463)) (node (lf 7718215763) (lf 123158724870216) (lf 7718215763) (lf 7718215763)) (node (lf 1135041812513980596) (lf 108860778528776) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269899) (lf 1008913530995081268) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 112160789856286) (lf 2056371) (lf 2056371)) (node (lf 761931) (lf 1130534357749841932) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 82472901722126) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 17181212708) (lf 10134560903)) (node (lf 15772000427) (lf 6420178589958019465240) (lf 15772000427) (lf 15772000427)) (node (lf 117111747289221) (lf 7822320301741961707564) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 2097307) (lf 7852564517) (lf 7852564517))) (node (node (lf 86871016292486) (lf 3506559) (lf 8560181053094384680996) (lf 86871016292486)) (node (lf 33538930286629) (lf 711654505716105244) (lf 33538930286629) (lf 33538930286629)) (node (lf 100344827939109294114947140) (lf 116560312827956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 1044949473161969744) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 100615582834835) (lf 954852741804097566) (lf 1153056760912593012) (lf 100615582834835)) (node (lf 3825655861) (lf 819741997224230942) (lf 3825655861) (lf 3825655861)) (node (lf 117112149942421) (lf 138552693194836) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805122822326) (lf 9076545756577952743432) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1288046537603203086) (lf 1135007169977540662) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12953559221) (lf 1008901980485435432) (lf 12953559221) (lf 12953559221)) (node (lf 1663131) (lf 1130512367651176462) (lf 1663131) (lf 1663131)) (node (lf 3195157) (lf 6125057700878335901710) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 134150351650836) (lf 1597573)) (node (lf 29140078370853) (lf 13423370312) (lf 29140078370853) (lf 29140078370853)) (node (lf 516127) (lf 963880277192015912) (lf 516127) (lf 516127)) (node (lf 16980353229) (lf 1130531059751780372) (lf 16980353229) (lf 16980353229))) (node (node (lf 83572078723204) (lf 3440987) (lf 129755526299716) (lf 83572078723204)) (node (lf 15906349229) (lf 7822194189957278826520) (lf 15906349229) (lf 15906349229)) (node (lf 40136939708425) (lf 9297969756748374245422) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 1130512369261789222) (lf 7986798631) (lf 7986798631))) (node (node (lf 12013723795) (lf 10939990040) (lf 8707908129171172032550) (lf 12013723795)) (node (lf 134702591025301) (lf 7084324429206577840156) (lf 134702591025301) (lf 134702591025301)) (node (lf 8707800064226900869260) (lf 117659958689846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852679219) (lf 140754334679156) (lf 7852679219) (lf 7852679219))) (node (node (lf 7896026205551422750854) (lf 1597480) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115288719513) (lf 95668115193886) (lf 106115288719513) (lf 106115288719513)) (node (lf 118211661586583) (lf 1130511267736879112) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088509751603462204) (lf 78074720927756) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1409392645) (lf 3457327) (lf 130851950936086) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 963886874261880899) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 141300197744825) (lf 6641611587432091074604) (lf 141300197744825) (lf 141300197744825)) (node (lf 140752589668560) (lf 11007123492) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1155085) (lf 3178857) (lf 129757942218856) (lf 1155085)) (node (lf 12819226791) (lf 7896017195049270280216) (lf 12819226791) (lf 12819226791)) (node (lf 114912455614661) (lf 116559910174766) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282128667113555558440) (lf 1130531062167699512) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117108257235091) (lf 918820090991370268) (lf 9076734934150581715000) (lf 117108257235091)) (node (lf 34638307581975) (lf 7822239228152575868956) (lf 34638307581975) (lf 34638307581975)) (node (lf 663625) (lf 8265105220901695832128) (lf 663625) (lf 663625)) (node (lf 8389566517) (lf 6051207670890045292552) (lf 8389566517) (lf 8389566517))) (node (node (lf 828746454143238280) (lf 918829992434565166) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11584834534455200006170) (lf 7822284265248361283614) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 712729) (lf 1130484879725854732) (lf 712729) (lf 712729)) (node (lf 17249042624) (lf 135249326424076) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 8560181045397803286550) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 15033720928) (lf 31338833158153) (lf 31338833158153)) (node (lf 55531042086981) (lf 7822239236948668891180) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990851) (lf 16846225512) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 3375485) (lf 8707610890496253411364) (lf 918828891447050372)) (node (lf 3691421747) (lf 9298059816646293913624) (lf 3691421747) (lf 3691421747)) (node (lf 1663051) (lf 7822320306140008218676) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 1107993270875504708) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957885309074) (lf 774708756708950046) (lf 1153049061109858372) (lf 7822230220957885309074)) (node (lf 105015642742935) (lf 112160655638556) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916691) (lf 8265096220299510841420) (lf 14295916691) (lf 14295916691)) (node (lf 1135041811574325428) (lf 130851011411976) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10478164998020038606868) (lf 1135006070465912884) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 8265105202209998159902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810643) (lf 140754333827084) (lf 1810643) (lf 1810643)) (node (lf 3178761) (lf 9076473702282449567758) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 127554489745446) (lf 11208351879)) (node (lf 1417261) (lf 7526983234382605828120) (lf 1417261) (lf 1417261)) (node (lf 8412670170696942895236) (lf 7896125292435443646508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 828752501791981604) (lf 15638241477) (lf 15638241477))) (node (node (lf 783713206178758790) (lf 711652308504789016) (lf 8707908128071660404772) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 7526983236581629083676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100344827939109294114897932) (lf 123157382692916) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1067481769849749676) (lf 1130538760359821392) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 118208171548823) (lf 963857187447791646) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772715033) (lf 963857187447570462) (lf 31339772715033) (lf 31339772715033)) (node (lf 134705007206549) (lf 2056219) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986913337) (lf 7674674271766769500168) (lf 7986913337) (lf 7986913337))) (node (node (lf 105014031999119) (lf 963875879145463872) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 918833285130780712) (lf 12685058221) (lf 12685058221)) (node (lf 6510321741) (lf 1071941932995690510) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 8560117990604973473806) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 9076626827968315326484) (lf 1597575)) (node (lf 99517413499013) (lf 954875276826345539) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 963882476215304232) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 1107970730417373204) (lf 15101321375) (lf 15101321375))) (node (node (lf 109961364447366) (lf 3318163) (lf 114362497499206) (lf 109961364447366)) (node (lf 1433647) (lf 9297933715856727310360) (lf 1433647) (lf 1433647)) (node (lf 4899528713) (lf 100067235512366) (lf 4899528713) (lf 4899528713)) (node (lf 15638257863) (lf 1071947981182058534) (lf 15638257863) (lf 15638257863))) (node (node (lf 1220629) (lf 1134990677303123992) (lf 9003074048749571244070) (lf 1220629)) (node (lf 6936804533563976614036) (lf 9297933718055750565916) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7449747527) (lf 7527172407557188288576) (lf 7449747527) (lf 7449747527)) (node (lf 16443662515) (lf 6789032397843495747592) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301641) (lf 864785697394393132) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992472) (lf 7527082316872943042590) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108007568553951430) (lf 1130517864806744072) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664527037) (lf 8559955859918876213260) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630683653) (lf 3424565) (lf 6125057705276382412822) (lf 4630683653)) (node (lf 127005875298439) (lf 14228414548) (lf 127005875298439) (lf 127005875298439)) (node (lf 17248559293) (lf 95669054717996) (lf 17248559293) (lf 17248559293)) (node (lf 1892581) (lf 12349300792) (lf 1892581) (lf 1892581))) (node (node (lf 5167620109) (lf 3195245) (lf 17181769832) (lf 5167620109)) (node (lf 16040583343) (lf 7084369463003828371480) (lf 16040583343) (lf 16040583343)) (node (lf 114912455614601) (lf 123156980039726) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542600) (lf 1130537659237564472) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321931657349) (lf 954870333855924252) (lf 1153049060304551992) (lf 86321931657349)) (node (lf 101717107957927) (lf 9297978754052024352796) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510223433) (lf 7822338331533634011208) (lf 6510223433) (lf 6510223433)) (node (lf 139104664576213) (lf 7305586267904576503816) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101165338624136) (lf 13087653934) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548443) (lf 9298023791147809767454) (lf 1548443) (lf 1548443)) (node (lf 696393) (lf 828747552983023628) (lf 696393) (lf 696393)) (node (lf 141304157438144) (lf 8707691942095406694412) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 91270471270436) (lf 2617319431)) (node (lf 10920724715757726105608) (lf 16912449603) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 97926681115941660810297348) (lf 9297978762848117375020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 16846274670) (lf 7315726437) (lf 7315726437))) (node (node (lf 3154370575) (lf 3473789) (lf 8560118002699601379364) (lf 3154370575)) (node (lf 16308936883) (lf 112160387203096) (lf 16308936883) (lf 16308936883)) (node (lf 13758980235) (lf 9298059832039456702516) (lf 13758980235) (lf 13758980235)) (node (lf 13429788191944845590604) (lf 1130531063107223622) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1237015) (lf 819744752982736926) (lf 9003056051943247773766) (lf 1237015)) (node (lf 9076653869361651925158) (lf 116558702215196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 117661435084876) (lf 1744981) (lf 1744981)) (node (lf 974903) (lf 6125057697579801018376) (lf 974903) (lf 974903))) (node (node (lf 121506572181645) (lf 954863182198366262) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575901) (lf 810742494416699432) (lf 4362575901) (lf 4362575901)) (node (lf 1827027) (lf 16845488142) (lf 1827027) (lf 1827027)) (node (lf 3375377) (lf 107761669537806) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3490125) (lf 107764488110136) (lf 13356032135)) (node (lf 11068316684945203691532) (lf 86871619387416) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 98531217821732469624815622) (lf 116559775957036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 1044925283906158628) (lf 15906676901) (lf 15906676901))) (node (node (lf 5435924489) (lf 819744752580083736) (lf 1153049058962374692) (lf 5435924489)) (node (lf 93091568025198314593222676) (lf 86871887822876) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130305886871749) (lf 7896071254737473241142) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 1130537662458789992) (lf 1957999) (lf 1957999))) (node (node (lf 100615985488019) (lf 13087522846) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542169) (lf 7084324430306089467934) (lf 35737953542169) (lf 35737953542169)) (node (lf 1098999269653364884) (lf 1130481580922486792) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 958569) (lf 1153022668803866632) (lf 958569) (lf 958569))) (node (node (lf 999903581552459926) (lf 13087801408) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980091053) (lf 864791188308672552) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 1107970730014720014) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 1153035863346249742) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548871) (lf 3408159) (lf 1153055654555844622) (lf 548871)) (node (lf 352291) (lf 954873085252239432) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 12214255656) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 747682760227078164) (lf 15101305045) (lf 15101305045))) (node (node (lf 4899020807) (lf 3539279) (lf 130854232637496) (lf 4899020807)) (node (lf 11611234469) (lf 918817891967893528) (lf 11611234469) (lf 11611234469)) (node (lf 1035937878814244998) (lf 138550008840236) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 140748495478820) (lf 1892455) (lf 1892455))) (node (node (lf 149538950201352) (lf 918817891968114712) (lf 8707691956389057855526) (lf 149538950201352)) (node (lf 134702322573477) (lf 900805692213231644) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912724033677) (lf 7822338321638029361206) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 1130537662727225452) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782210711) (lf 105564055535656) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953443865) (lf 8264916051025648255006) (lf 35737953443865) (lf 35737953443865)) (node (lf 7986667591) (lf 16845438984) (lf 7986667591) (lf 7986667591)) (node (lf 2072827) (lf 1153029265873731592) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3424553) (lf 91269531746326) (lf 1597587)) (node (lf 1026919682161262724) (lf 13690830883) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187619047702584) (lf 14227767336) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802128) (lf 1130512368188047382) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 9597722763) (lf 3514795) (lf 135253218738246) (lf 9597722763)) (node (lf 11142112669538808283150) (lf 8264925054926368129048) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7047028805) (lf 8265006131814288850990) (lf 7047028805) (lf 7047028805)) (node (lf 16577781959) (lf 1130538757541249062) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801187861) (lf 810737553593761820) (lf 9076680890955053170744) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 9297942725255005323292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1504246260973486094) (lf 8265060184905422045248) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 2007157) (lf 6789041405042750504968) (lf 2007157) (lf 2007157))) (node (node (lf 3825410069) (lf 963864884029186092) (lf 3825410069) (lf 3825410069)) (node (lf 499755) (lf 9297969747952281223198) (lf 499755) (lf 499755)) (node (lf 9076798001593970114710) (lf 1130534357481406472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9335178535360133824700) (lf 107761535320076) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 7305739397988488773654) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 14362001443) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 7822230229749414133804) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 13288128539) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 3482023) (lf 17181818990) (lf 112711552835723)) (node (lf 12953444525) (lf 7527136356769936703512) (lf 12953444525) (lf 12953444525)) (node (lf 128107132035209) (lf 100067638165556) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1130517868833275972) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136316053) (lf 1008895937198424092) (lf 7674737355146901635140) (lf 117110136316053)) (node (lf 135802505339063) (lf 9298023790048298139676) (lf 135802505339063) (lf 135802505339063)) (node (lf 15034097864) (lf 9298113886230101524552) (lf 15034097864) (lf 15034097864)) (node (lf 139104664330421) (lf 91268592222216) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286299) (lf 963869287243235380) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 7822338308443889827870) (lf 2056383) (lf 2056383)) (node (lf 794649) (lf 1044920335097200652) (lf 794649) (lf 794649)) (node (lf 3260675) (lf 9003056020057410568204) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 129753378816036) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 7895909108658213191704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377215173) (lf 105564659515436) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 16510050422) (lf 7315693637) (lf 7315693637))) (node (node (lf 96217938911371) (lf 3408255) (lf 7305793448880598712356) (lf 96217938911371)) (node (lf 31339638579237) (lf 117657945423896) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388872717) (lf 9298077846437966217268) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900154029) (lf 1107994370387132486) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 84023517438318590189256710) (lf 900827138461597726) (lf 9003074085033454960744) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 138548935098396) (lf 1515577) (lf 1515577)) (node (lf 64327135043605) (lf 9298122900026426048596) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259798) (lf 6789149491433807593480) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 8117414155484147122316) (lf 12214362166) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 1008900880973791272) (lf 4094009373) (lf 4094009373)) (node (lf 2056403) (lf 882790748645785614) (lf 2056403) (lf 2056403)) (node (lf 3522833) (lf 134149948997646) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 107762072190996) (lf 1138821)) (node (lf 1400995) (lf 13422362659) (lf 1400995) (lf 1400995)) (node (lf 516151) (lf 12885426216) (lf 516151) (lf 516151)) (node (lf 14832804045) (lf 1130512368053829652) (lf 14832804045) (lf 14832804045))) (node (node (lf 79791760605869319544422404) (lf 3277145) (lf 108864805060676) (lf 79791760605869319544422404)) (node (lf 11611185293) (lf 1134990677302902808) (lf 11611185293) (lf 11611185293)) (node (lf 44535120453701) (lf 7822230230848925761582) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 882796796832153638) (lf 7986864231) (lf 7986864231))) (node (node (lf 10134659219) (lf 963853888912908312) (lf 7305793449980110340134) (lf 10134659219)) (node (lf 134702859493557) (lf 10469310492) (lf 134702859493557) (lf 134702859493557)) (node (lf 130305886822541) (lf 7896161326730020814902) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 1130538762373087342) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026205551489900690) (lf 123158389325864) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 94298575369917379513745432) (lf 7379481342685233922078) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 65426780905495) (lf 828747552714588168) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585663037500) (lf 8560226073697495678984) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 114359276273686) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 1135019264605519939) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926223028280) (lf 15033172008) (lf 175926223028280) (lf 175926223028280)) (node (lf 123709958095056) (lf 1130537656955863062) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 13624270987) (lf 3228003) (lf 130855843250256) (lf 13624270987)) (node (lf 11745452199) (lf 7084360455804573614104) (lf 11745452199) (lf 11745452199)) (node (lf 5436416009) (lf 7822338317239982850094) (lf 5436416009) (lf 5436416009)) (node (lf 1908841) (lf 1130512370469748792) (lf 1908841) (lf 1908841))) (node (node (lf 83418980840616371656237060) (lf 900805692213452828) (lf 9076689898154307928120) (lf 83418980840616371656237060)) (node (lf 31339772698647) (lf 98966515908636) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448841) (lf 8265096213702441074752) (lf 5436448841) (lf 5436448841)) (node (lf 64329148440629) (lf 81372987424776) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 101715094462613) (lf 1135001675037114412) (lf 101715094462613) (lf 101715094462613)) (node (lf 516123) (lf 100066161770526) (lf 516123) (lf 516123)) (node (lf 794711) (lf 1130538755527983112) (lf 794711) (lf 794711)) (node (lf 210014640652350) (lf 129751768203276) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 1153022669743390742) (lf 11074183301)) (node (lf 31338833174537) (lf 1135024764781297750) (lf 31338833174537) (lf 31338833174537)) (node (lf 1663171) (lf 9297969755648862617644) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 13959913552) (lf 1990891) (lf 1990891))) (node (node (lf 112711552966797) (lf 3449251) (lf 6789149506826970382372) (lf 112711552966797)) (node (lf 1573038) (lf 7822320290746845429784) (lf 1573038) (lf 1573038)) (node (lf 1044945627757707400) (lf 105565196386356) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 1130534361507938372) (lf 16040943787) (lf 16040943787))) (node (node (lf 117110136283269) (lf 1134996726765027356) (lf 8560226106682844512324) (lf 117110136283269)) (node (lf 100617327796375) (lf 7822338307344378200092) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704933395) (lf 9298167929425630068808) (lf 5704933395) (lf 5704933395)) (node (lf 1135041812513849524) (lf 114358336749576) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1286173) (lf 12080021539) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 9298077834343338311710) (lf 1400987) (lf 1400987)) (node (lf 761883) (lf 1130537656284774412) (lf 761883) (lf 761883)) (node (lf 3514795) (lf 6789077437138304417806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 101166210285606) (lf 11208302727)) (node (lf 11745452171) (lf 6641539518842936737816) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172896167502018) (lf 7896107278036934131756) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 2097403) (lf 6778560549) (lf 6778560549))) (node (node (lf 95667109314694) (lf 3539327) (lf 8781541981979301953572) (lf 95667109314694)) (node (lf 31339638464533) (lf 6346391615862070296604) (lf 31339638464533) (lf 31339638464533)) (node (lf 100344237589254090412032012) (lf 9298113875234985246772) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 1130531063778312272) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118207768879251) (lf 954849988058832926) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558569) (lf 864777994169024542) (lf 35737953558569) (lf 35737953558569)) (node (lf 134704470319253) (lf 123159664394326) (lf 134704470319253) (lf 134704470319253)) (node (lf 1112522164304265398) (lf 1153012773199069192) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1288063580369010710) (lf 918839888039215168) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12953559213) (lf 11677319208) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956932425629850) (lf 1044920335231418382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3277077) (lf 8560027918612425900046) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 135249863294996) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1135017065582231619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575607) (lf 13422362664) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 1130533258775068692) (lf 14832738461) (lf 14832738461))) (node (node (lf 900803497552822404) (lf 3473755) (lf 134153572876356) (lf 900803497552822404)) (node (lf 15906218125) (lf 7895981166252251250712) (lf 15906218125) (lf 15906218125)) (node (lf 5436416071) (lf 7822239238048180518958) (lf 5436416071) (lf 5436416071)) (node (lf 6912794663) (lf 936839992360697894) (lf 6912794663) (lf 6912794663))) (node (node (lf 14161207443) (lf 10201096216) (lf 9003056034351061729318) (lf 14161207443)) (node (lf 134702859460773) (lf 7895981168451274506268) (lf 134702859460773) (lf 134702859460773)) (node (lf 8707854109071898132620) (lf 123157516910646) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13651122103080490516530) (lf 140754334695542) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 1253401) (lf 138549404860456) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 6715425577628246376478) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116164759) (lf 891797947497889800) (lf 135804116164759) (lf 135804116164759)) (node (lf 141304224719085) (lf 6789041407241773760524) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483134469) (lf 3522863) (lf 134150485868566) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 963886881576763476) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17248559295) (lf 7084333445201925619756) (lf 17248559295) (lf 17248559295)) (node (lf 140752589652176) (lf 16845668388) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1946263563) (lf 3211625) (lf 130857453863016) (lf 1946263563)) (node (lf 11745419407) (lf 8264952076524132401176) (lf 11745419407) (lf 11745419407)) (node (lf 128106595147973) (lf 9298113871936450363438) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108541542600) (lf 1130533261190987832) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 99516339626131) (lf 918841536836894748) (lf 8707908139066776682552) (lf 99516339626131)) (node (lf 65424633159703) (lf 7896026204447548293148) (lf 65424633159703) (lf 65424633159703)) (node (lf 794705) (lf 117660629778496) (lf 794705) (lf 794705)) (node (lf 7852433461) (lf 6124994647185017716744) (lf 7852433461) (lf 7852433461))) (node (node (lf 84122707067016) (lf 954858784151855150) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564861) (lf 7896071241543333707806) (lf 1564861) (lf 1564861)) (node (lf 6510256201) (lf 10403020812) (lf 6510256201) (lf 6510256201)) (node (lf 141304157438144) (lf 17181016076) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1105927) (lf 3440961) (lf 8560226081394077073430) (lf 1105927)) (node (lf 57728185999397) (lf 15033172035) (lf 57728185999397) (lf 57728185999397)) (node (lf 97926681115943860034904130) (lf 7896026213243641315372) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 15838961772) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453707914) (lf 3391869) (lf 9002758795676143108132) (lf 918828892453707914)) (node (lf 7717953587) (lf 7822338305145354944536) (lf 7717953587) (lf 7717953587)) (node (lf 630859) (lf 7896107282434980642868) (lf 630859) (lf 630859)) (node (lf 59930564993069) (lf 1130538759554515012) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 7822230218758660702340) (lf 774706001822973982) (lf 8560226107782356140102) (lf 7822230218758660702340)) (node (lf 135802505322663) (lf 9298077833243826683932) (lf 135802505322663) (lf 135802505322663)) (node (lf 16309215443) (lf 116561923440716) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 134149546344456) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606860) (lf 864791194952532022) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 117658348077086) (lf 1548349) (lf 1548349)) (node (lf 1810635) (lf 698139315632504846) (lf 1810635) (lf 1810635)) (node (lf 3211529) (lf 90169483231246) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3375437) (lf 134151559610406) (lf 13355835527)) (node (lf 59926403964965) (lf 7822131139562495524888) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 8265060173910305767468) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 882795697320525860) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739465) (lf 89620398538776) (lf 8781695104366632828964) (lf 1006739465)) (node (lf 93091568025198314593337380) (lf 7822131141761518780444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724082885) (lf 9298167918430513791028) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413930401964) (lf 1130533264412213352) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 100615582834823) (lf 963877533244899358) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825655849) (lf 1008893184392364062) (lf 3825655849) (lf 3825655849)) (node (lf 134704470204565) (lf 698134917183275016) (lf 134704470204565) (lf 134704470204565)) (node (lf 974953) (lf 8560117987306438590472) (lf 974953) (lf 974953))) (node (node (lf 122606218043535) (lf 1008913531800387648) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058205) (lf 954862082686615592) (lf 12685058205) (lf 12685058205)) (node (lf 8389402717) (lf 1130534357884059662) (lf 8389402717) (lf 8389402717)) (node (lf 3424537) (lf 9002839848374808018958) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1153022669609173012) (lf 1204363)) (node (lf 125906229502117) (lf 954875284275494988) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 1008918473160097832) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 10403102742) (lf 14967038111) (lf 14967038111))) (node (node (lf 109961364447364) (lf 3375457) (lf 127556637229126) (lf 109961364447364)) (node (lf 61026049810471) (lf 6715398552731947221016) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259986953) (lf 7379562416274619760686) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 1130534359494672422) (lf 15638257831) (lf 15638257831))) (node (node (lf 29139004497941) (lf 734173611149213724) (lf 1153056755678101542) (lf 29139004497941)) (node (lf 9002857885867424759972) (lf 6715398554930970476572) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436399631) (lf 8265042170506912530496) (lf 5436399631) (lf 5436399631)) (node (lf 16577880275) (lf 5534662808028219293704) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677910025) (lf 900814488306475052) (lf 1677910025) (lf 1677910025)) (node (lf 101717040857240) (lf 7822230222052832739358) (lf 101717040857240) (lf 101717040857240)) (node (lf 999917328870719638) (lf 1044920334828765192) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513900345131228) (lf 82472767504396) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 6789140491931134230550) (lf 4630814725)) (node (lf 819750800901554310) (lf 14227767363) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 17248559289) (lf 9297942734051098345516) (lf 17248559289) (lf 17248559289)) (node (lf 1925349) (lf 16845832248) (lf 1925349) (lf 1925349))) (node (node (lf 5167751181) (lf 3244397) (lf 134156257230956) (lf 5167751181)) (node (lf 16040452239) (lf 7896026202248525037592) (lf 16040452239) (lf 16040452239)) (node (lf 128106595147913) (lf 138550143057966) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638249672) (lf 1130538758749208632) (lf 15638249672) (lf 15638249672))) (node (node (lf 99516339658901) (lf 963856087935901724) (lf 9003074058645175894072) (lf 99516339658901)) (node (lf 101717107957911) (lf 7527136358968959959068) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709085556937) (lf 7896125307828606435400) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576181) (lf 7674521149379438624776) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1269787) (lf 819754099167117364) (lf 1269787) (lf 1269787)) (node (lf 2056381) (lf 7822320294045380313118) (lf 2056381) (lf 2056381)) (node (lf 5704851481) (lf 1130504670935449612) (lf 5704851481) (lf 5704851481)) (node (lf 3162371) (lf 9002839847275296391180) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 101166076067876) (lf 4764803079)) (node (lf 10920940896786378440712) (lf 16913031292) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 97926681115943859833552900) (lf 7379562415175108132908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 16375513115) (lf 7852597349) (lf 7852597349))) (node (node (lf 253967) (lf 3506557) (lf 8707691955289546227748) (lf 253967)) (node (lf 12282388627) (lf 7896161310237346398232) (lf 12282388627) (lf 12282388627)) (node (lf 15772246155) (lf 7822338320538517733428) (lf 15772246155) (lf 15772246155)) (node (lf 13429720636300764741676) (lf 1130533262130511942) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 30238650343447) (lf 878301993499017246) (lf 9076843028238220197958) (lf 30238650343447)) (node (lf 9076653869361651925142) (lf 9298113862040845713436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5704933397) (lf 123158993305676) (lf 5704933397) (lf 5704933397)) (node (lf 7986667575) (lf 6789140484234552836104) (lf 7986667575) (lf 7986667575))) (node (node (lf 846763051944411276) (lf 963870386754863158) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389140541) (lf 819749693805658152) (lf 8389140541) (lf 8389140541)) (node (lf 1827019) (lf 738675560569667598) (lf 1827019) (lf 1827019)) (node (lf 3408145) (lf 108861181181966) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7305658333200028598407) (lf 3539277) (lf 108863999754296) (lf 7305658333200028598407)) (node (lf 11068532865973856059428) (lf 810731499300388888) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 127008023060679) (lf 9298113870836938735660) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 1071946881670430756) (lf 16443547845) (lf 16443547845))) (node (node (lf 149534520999944) (lf 819738699561877528) (lf 9076870031144286797860) (lf 149534520999944)) (node (lf 101716973740197) (lf 9297870667660967264284) (lf 101716973740197) (lf 101716973740197)) (node (lf 112713566560397) (lf 8265006136212335362102) (lf 112713566560397) (lf 112713566560397)) (node (lf 909419) (lf 1108013062084804712) (lf 909419) (lf 909419))) (node (node (lf 118208171532435) (lf 1134996726899245086) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543157) (lf 7379472335485979164702) (lf 4362543157) (lf 4362543157)) (node (lf 1098995421161226388) (lf 698139315229851656) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852597305) (lf 7305793433487435923464) (lf 7852597305) (lf 7852597305))) (node (node (lf 999903581552459918) (lf 1135012667535679552) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16980091037) (lf 900819985864507432) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 9932333076) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 9003056021156922195982) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 548883) (lf 3440927) (lf 82473304375316) (lf 548883)) (node (lf 417827) (lf 963880277192015939) (lf 417827) (lf 417827)) (node (lf 532543) (lf 900825483422728232) (lf 532543) (lf 532543)) (node (lf 15101305037) (lf 1130494775867523092) (lf 15101305037) (lf 15101305037))) (node (node (lf 2751668233) (lf 3375445) (lf 134152767569976) (lf 2751668233)) (node (lf 11611234445) (lf 954846689523728408) (lf 11611234445) (lf 11611234445)) (node (lf 8486466154191170060422) (lf 6715425586424339398702) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 140754334023716) (lf 7449944167) (lf 7449944167))) (node (node (lf 149538950184968) (lf 954852741401444376) (lf 9002839861568947552294) (lf 149538950184968)) (node (lf 134702322573461) (lf 918820090991149084) (lf 134702322573461) (lf 134702322573461)) (node (lf 130306155323533) (lf 7896125297933001785398) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 1099009161364930670) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118209782145159) (lf 109962102112296) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543145) (lf 94568603549726) (lf 4362543145) (lf 4362543145)) (node (lf 5839052823) (lf 738675560167014408) (lf 5839052823) (lf 5839052823)) (node (lf 2056435) (lf 7674737322161552801800) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7158066364012550996100) (lf 3457321) (lf 101165136543766) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 13691543628) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441187619047702584) (lf 1135023662652096552) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345490641) (lf 1044920335768289302) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 11476770955) (lf 3539297) (lf 17181491270) (lf 11476770955)) (node (lf 11142328842320922066958) (lf 95667712540696) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 4899512329) (lf 9298023799943902789678) (lf 4899512329) (lf 4899512329)) (node (lf 16577781927) (lf 140748629696550) (lf 16577781927) (lf 16577781927))) (node (node (lf 83417800140907063963435012) (lf 819744752848519196) (lf 7674737348549831868472) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 7084360458003596869660) (lf 1499191) (lf 1499191)) (node (lf 1504262754050588686) (lf 112163071557696) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 8389566579) (lf 8559928836122088685576) (lf 8389566579) (lf 8389566579))) (node (node (lf 3825410057) (lf 11544059948) (lf 3825410057) (lf 3825410057)) (node (lf 499739) (lf 7084369466302363254814) (lf 499739) (lf 499739)) (node (lf 6510272597) (lf 1098963530357309448) (lf 6510272597) (lf 6510272597)) (node (lf 210014640652350) (lf 108861046964236) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 7674674279463350894614) (lf 10000375941)) (node (lf 31338833174565) (lf 14362632278) (lf 31338833174565) (lf 31338833174565)) (node (lf 680003) (lf 7896017206044386557996) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 13288824902) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 3539315) (lf 135256305746036) (lf 95118293049477)) (node (lf 12886327468) (lf 7822284261949826400280) (lf 12886327468) (lf 12886327468)) (node (lf 1044949476249747652) (lf 7379562419573154644020) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906726091) (lf 1044942876092203076) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516339626117) (lf 10940022812) (lf 8560181070686570725444) (lf 99516339626117)) (node (lf 101717107859607) (lf 7822320292945868685340) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 117661166649416) (lf 1728595) (lf 1728595)) (node (lf 134705544077493) (lf 101164197019656) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1302683) (lf 963869282075697204) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 7896125284738862252062) (lf 1466539) (lf 1466539)) (node (lf 598041) (lf 1130531059214909452) (lf 598041) (lf 598041)) (node (lf 3350935) (lf 9076842996352382992396) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 134151425392676) (lf 4765048839)) (node (lf 11745468587) (lf 8264843990133075312664) (lf 11745468587) (lf 11745468587)) (node (lf 117111478853765) (lf 9298023798844391161900) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 16846340214) (lf 7315693605) (lf 7315693605))) (node (node (lf 96217938911367) (lf 3441023) (lf 8560172045895129923620) (lf 96217938911367)) (node (lf 29140480991253) (lf 123155503644696) (lf 29140480991253) (lf 29140480991253)) (node (lf 59928820162573) (lf 7896161325630509187124) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 1130538759688732742) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 84023517546404981246148614) (lf 918823944785068062) (lf 9076870068527682142312) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 783713199668396062) (lf 35737953558581) (lf 35737953558581)) (node (lf 102762974726246480931749908) (lf 123159530176596) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 135805928259766) (lf 7674593206973476683784) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1302559) (lf 13087719478) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 11543085096) (lf 8389107757) (lf 8389107757)) (node (lf 1728667) (lf 1130511268139532302) (lf 1728667) (lf 1728667)) (node (lf 3522835) (lf 135249460641806) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 127553281785876) (lf 1204357)) (node (lf 1466531) (lf 13423108168) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 918844280247222312) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 1130517865612050452) (lf 16980353237) (lf 16980353237))) (node (node (lf 110511187370119) (lf 3359067) (lf 114362363281476) (lf 110511187370119)) (node (lf 15906218149) (lf 6420241640352802766872) (lf 15906218149) (lf 15906218149)) (node (lf 4899528773) (lf 8264952088618760306734) (lf 4899528773) (lf 4899528773)) (node (lf 7449927719) (lf 1130511269750145062) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013707411) (lf 1008913529116033048) (lf 8560181054193896308774) (lf 12013707411)) (node (lf 101716973625493) (lf 6420241642551826022428) (lf 101716973625493) (lf 101716973625493)) (node (lf 8707854109071898132676) (lf 116560447045686) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1990771) (lf 140754334629998) (lf 1990771) (lf 1990771))) (node (node (lf 7896026202252887867526) (lf 1335336) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 7895990176750040891422) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104419007622332438) (lf 1130504670667014152) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436585662906428) (lf 9076842994153359736840) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 127553416003606) (lf 2483101701)) (node (lf 88859811120685952419553314) (lf 963886874261880867) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223011896) (lf 1135030259721961512) (lf 175926223011896) (lf 175926223011896)) (node (lf 140752589668572) (lf 1107970730551590934) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13624500363) (lf 3309923) (lf 135253889826896) (lf 13624500363)) (node (lf 11745452175) (lf 7379508360984463310872) (lf 11745452175) (lf 11745452175)) (node (lf 57729796874249) (lf 112161863598126) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258185) (lf 1130517868027969592) (lf 7047258185) (lf 7047258185))) (node (node (lf 86321931657363) (lf 900827138327379996) (lf 8560226100085774745656) (lf 86321931657363)) (node (lf 65424767508519) (lf 9297969746852769595420) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223437) (lf 116561118134336) (lf 6510223437) (lf 6510223437)) (node (lf 8389566565) (lf 1153002877594271752) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715094462601) (lf 819750800632234030) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 7379562407478526738462) (lf 417835) (lf 417835)) (node (lf 712777) (lf 140747891343368) (lf 712777) (lf 712777)) (node (lf 141304224555201) (lf 130851279847436) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 7305793441184017317910) (lf 13221666949)) (node (lf 57728185999399) (lf 1135024762163740739) (lf 57728185999399) (lf 57728185999399)) (node (lf 1728707) (lf 7084369473998944649260) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 16846028880) (lf 1925315) (lf 1925315))) (node (node (lf 774704907278172292) (lf 3187075) (lf 7305658340891777351716) (lf 774704907278172292)) (node (lf 1573036) (lf 7896107267041817853976) (lf 1573036) (lf 1573036)) (node (lf 1044949476249747592) (lf 9298023803242437673012) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15772246187) (lf 1098986071620747332) (lf 15772246187) (lf 15772246187))) (node (node (lf 6641530511650192507012) (lf 1134992876326379548) (lf 9002947964452679057476) (lf 6641530511650192507012)) (node (lf 135801968418983) (lf 7896125283639350624284) (lf 135801968418983) (lf 135801968418983)) (node (lf 14430150867) (lf 138551887888456) (lf 14430150867) (lf 14430150867)) (node (lf 1103514964915290292) (lf 127552476479496) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478020865789331144716) (lf 12080930868) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056363) (lf 116558836432926) (lf 2056363) (lf 2056363)) (node (lf 1558296054108602394) (lf 1107970729880502284) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3547567) (lf 7305586271203111387150) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 108862791794726) (lf 13355786375)) (node (lf 15772016811) (lf 7084261376612771282968) (lf 15772016811) (lf 15772016811)) (node (lf 7822338331541218279556) (lf 109962706092076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 747687708499165220) (lf 15906709733) (lf 15906709733))) (node (node (lf 95668115988618) (lf 734172511369134104) (lf 9002902910864219226148) (lf 95668115988618)) (node (lf 64325255864357) (lf 6641539521041959993372) (lf 64325255864357) (lf 64325255864357)) (node (lf 100344827885064449117683724) (lf 8265105214304626065460) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413930598604) (lf 1130533262801600592) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 87421443301511) (lf 954870333990141982) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 918821190502776862) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206597) (lf 138552827412566) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913385) (lf 7231952413996934955016) (lf 7986913385) (lf 7986913385))) (node (node (lf 1288063580369010702) (lf 918839882200670272) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12953559197) (lf 864790088797028392) (lf 12953559197) (lf 12953559197)) (node (lf 1810525) (lf 1130531059349127182) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 8560036925811680657422) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 17181081620) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1135017070347386952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575599) (lf 1135017065582231592) (lf 12953575599) (lf 12953575599)) (node (lf 16980353181) (lf 1130534358286712852) (lf 16980353181) (lf 16980353181))) (node (node (lf 109960357789828) (lf 3490139) (lf 135253084520516) (lf 109960357789828)) (node (lf 130303739076749) (lf 8264916047727113371672) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874311) (lf 7896026214343152943150) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 1044926383417786406) (lf 16040927463) (lf 16040927463))) (node (node (lf 14161436819) (lf 13087473688) (lf 9076843010646034153510) (lf 14161436819)) (node (lf 134702859460757) (lf 8264916049926136627228) (lf 134702859460757) (lf 134702859460757)) (node (lf 8707854107422429315212) (lf 9298167919530025418806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 5460866824533992112136) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 810742501865848876) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495992472) (lf 7084360459103108497438) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 135804653068487) (lf 1130512367248523272) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719037) (lf 81373255860236) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630618117) (lf 3375413) (lf 135249997512726) (lf 4630618117)) (node (lf 100617059360903) (lf 1008922871206674499) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559225) (lf 7379481350381815316524) (lf 12953559225) (lf 12953559225)) (node (lf 876647) (lf 11141341222) (lf 876647) (lf 876647))) (node (node (lf 24740957888523) (lf 3309929) (lf 134155988795496) (lf 24740957888523)) (node (lf 16040452263) (lf 98966247473176) (lf 16040452263) (lf 16040452263)) (node (lf 110514274869385) (lf 8265105211006091182126) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638249700) (lf 1071957876786708536) (lf 15638249700) (lf 15638249700))) (node (node (lf 117108525670547) (lf 954852741669879836) (lf 9003056044246666379320) (lf 117108525670547)) (node (lf 93696104730989123407855638) (lf 8264961085922410414108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436448841) (lf 123158187999296) (lf 5436448841) (lf 5436448841)) (node (lf 68727329300533) (lf 6789077433839769534472) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 101165338640532) (lf 11678277678) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548467) (lf 8265006123018195828766) (lf 1548467) (lf 1548467)) (node (lf 794709) (lf 16845471756) (lf 794709) (lf 794709)) (node (lf 141304157438144) (lf 7674674273965792755724) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 9076734915458884042774) (lf 1006706695)) (node (lf 57727112224777) (lf 15033983072) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926090784102505085681668) (lf 8264961094718503436332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 16846258284) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828892453707908) (lf 3416479) (lf 1153012775078117412) (lf 918828892453707908)) (node (lf 12282405043) (lf 7896125281440327368728) (lf 12282405043) (lf 12282405043)) (node (lf 876619) (lf 8265042163909842763828) (lf 876619) (lf 876619)) (node (lf 59930162339885) (lf 1130517868967493702) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7822230220957683957892) (lf 810737553727979550) (lf 9002947965552190685254) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 7896161312436369653788) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134419) (lf 9298113888429124780108) (lf 14430134419) (lf 14430134419)) (node (lf 974963) (lf 135249057988616) (lf 974963) (lf 974963))) (node (node (lf 85837127663780156267462668) (lf 900819985864613942) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 123155906297886) (lf 4362575925) (lf 4362575925)) (node (lf 2056413) (lf 698140415144149006) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 91268994875406) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 135251071254566) (lf 11208417415)) (node (lf 59927477723173) (lf 7895918115857467949080) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630279) (lf 112161729380396) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 891802896575283236) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435940877) (lf 774708756306296856) (lf 9003056033251550101540) (lf 5435940877)) (node (lf 93091568025198314593337364) (lf 7895918118056491204636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130306155323595) (lf 138550545711156) (lf 130306155323595) (lf 130306155323595)) (node (lf 9298226494919463764140) (lf 1071984265065775208) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118207768879239) (lf 10940039198) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655833) (lf 10603528222) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269653364932) (lf 1130480481410842632) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986815033) (lf 8781478916191355863048) (lf 7986815033) (lf 7986815033))) (node (node (lf 855771350710796430) (lf 12886237248) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16980091061) (lf 12080021544) (lf 16980091061) (lf 16980091061)) (node (lf 6510321693) (lf 1098963530759962638) (lf 6510321693) (lf 6510321693)) (node (lf 3375389) (lf 9076626824669780443150) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335435) (lf 3260711) (lf 9076843000750429503508) (lf 1335435)) (node (lf 810742502000967812) (lf 963882481382768716) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819226783) (lf 13690830888) (lf 12819226783) (lf 12819226783)) (node (lf 123160269340830) (lf 16845553686) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 1138699) (lf 3408225) (lf 129755660517446) (lf 1138699)) (node (lf 34637770711055) (lf 7527055291976643887128) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436416069) (lf 7527136368864564609070) (lf 5436416069) (lf 5436416069)) (node (lf 16577847527) (lf 1098969578946330662) (lf 16577847527) (lf 16577847527))) (node (node (lf 46731190542357) (lf 711654507528044572) (lf 7305793459875714990136) (lf 46731190542357)) (node (lf 9002857885867424759956) (lf 7084333436405832597532) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7449747471) (lf 109964048269376) (lf 7449747471) (lf 7449747471)) (node (lf 16577880243) (lf 78074452492296) (lf 16577880243) (lf 16577880243))) (node (node (lf 3825410071) (lf 954857689941966892) (lf 3825410071) (lf 3825410071)) (node (lf 105565532897432) (lf 7896017198347805163550) (lf 105565532897432) (lf 105565532897432)) (node (lf 1108007568553951382) (lf 1130531058946473992) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445872513900345131196) (lf 90169349013516) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 8560027923010472411158) (lf 9463472261)) (node (lf 1035927981531652258) (lf 14228676692) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1153027620231151800) (lf 7084360466799689891884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 13153894427) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3309933) (lf 135255768875116) (lf 42334217805837)) (node (lf 96218744414351) (lf 8264961083723387158552) (lf 96218744414351) (lf 96218744414351)) (node (lf 128107132035269) (lf 7084369478396991160372) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638233288) (lf 140754334187576) (lf 15638233288) (lf 15638233288))) (node (node (lf 117108525703317) (lf 963859940924637212) (lf 9076870042139403075640) (lf 117108525703317)) (node (lf 135802102669491) (lf 7822284264148849655836) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159329734856) (lf 112163608428616) (lf 123159329734856) (lf 123159329734856)) (node (lf 134706483601589) (lf 8559964864919107715080) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 237595) (lf 900818886352986164) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 7896107270340352737310) (lf 1564851) (lf 1564851)) (node (lf 696345) (lf 1130511268005314572) (lf 696345) (lf 696345)) (node (lf 3187075) (lf 9076626823570268815372) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 108862657576996) (lf 1543626759)) (node (lf 10920940896786378424328) (lf 6420169582758764707864) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 117111747322053) (lf 7527136367765052981292) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 16375832692) (lf 7047258181) (lf 7047258181))) (node (node (lf 385039) (lf 3539325) (lf 9002839860469435924516) (lf 385039)) (node (lf 16308953267) (lf 116558433779736) (lf 16308953267) (lf 16308953267)) (node (lf 1053954476615417994) (lf 7896125296833490157620) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016824868412175078228012) (lf 1071965573368102982) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 47830836387863) (lf 864780749256523806) (lf 9003074066341757288518) (lf 47830836387863)) (node (lf 9076626847213796245654) (lf 8265105201110486532124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7852433477) (lf 138552156323916) (lf 7852433477) (lf 7852433477)) (node (lf 7986667575) (lf 8560027915313891016712) (lf 7986667575) (lf 7986667575))) (node (node (lf 990878240020267148) (lf 963877534855512118) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074925) (lf 900814488306286632) (lf 4094074925) (lf 4094074925)) (node (lf 2056415) (lf 747682759824424974) (lf 2056415) (lf 2056415)) (node (lf 3440913) (lf 114358739402766) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1122313) (lf 3359055) (lf 114361557975096) (lf 1122313)) (node (lf 11068532857727317475340) (lf 819738698689347608) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118210990497927) (lf 8265105209906579554348) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 1098968479434702884) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023080049508360) (lf 864780748853870616) (lf 7305739406784581795878) (lf 1225023080049508360)) (node (lf 101716973740181) (lf 774704900767809564) (lf 101716973740181) (lf 101716973740181)) (node (lf 130305886871693) (lf 105565330604086) (lf 130305886871693) (lf 130305886871693)) (node (lf 909415) (lf 1130538761970434152) (lf 909415) (lf 909415))) (node (node (lf 118209782145171) (lf 1134993975838007326) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638497305) (lf 7527046288075924013086) (lf 31339638497305) (lf 31339638497305)) (node (lf 9003002017000365523092) (lf 1130484879457419272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958521) (lf 7674728314962298044424) (lf 958521) (lf 958521))) (node (node (lf 8191210140077751713934) (lf 918844280247222339) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1564735) (lf 954863182198259752) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 10403086356) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 9076842997451894620174) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p35827 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49d63c08fd8a4d3082c93a526184161aa415a8fe1097249849345277a4421aa422580f1030a122293ac3470485498693082428adf12e435e45698ad215bc2f652738d3a090a938c20b0d3a090215fc0ab057e03a2937c6710d6d49b616f83d2a4d7183428a5269889612e434d8486a4cf1dd4884516385ae0d6a899d163225e1dd489951638f021de48b1526584e60b2a923c1c5248d498e086818e9fff497c7ff87811fed49860bc8a82a4bf1de43ba8ff2908b230c422525d80aa4944839844b24be1224352925ca4bf015492890730b3249763ba9076a4b712cc92252598a06150a92bc54f0bd9495625a924e9beb19e428484748fd723443f54df39bea37cc2f652538d02014423848679136219a408c8d11021494625c924f8d36491240cc10f07a51f1e3e388188163072c058524d85660ab41e9524b817602f458c488d91862232924c0ad01d5491e2f683bd03c9120e2258482a48b112c242523d889648f2918c3050cfe1c6c3a847cf901a18943e788a6900748c4401524383ca175c1e952418a4a1f2c40451a7803a0622441d1a7110548fe3628702a47b1aa4242523b8d4e090a91cc113031148de0868188a46b14f431651798c1645e2919c3f903c121fe2fb85250c4a21fc918c8e3113948be0a48137004d48b60998143004d48ae326874a83c318440f052298c1a15e2913c6a5244b112c244522388961aa42445207838a481a910c20b0d52091290fc6070a7a144290ec54f0afd48160e29204a437238c43f48c990ca1fb646187ec917b232445e52198e2e1d2290bc6070a2148563c287a2a427234443052118d52090a907c8bd1192218a906c7f9113d1f2e3e58882905b235c416520b91aa227a294c1c70a5148260e28528a40f1854902c3ef03c54606433889b102d45ee309851691172184468888a91c318548bd4833907623343fd45298c2e14a23e8c86111a222d226bc1c7039603aa0fec53d0a5607f427084d68a530ff40f144d79956037c20887010f56238447487d10f9621444698833110614a429385cb09ae460468f82a9074a10aa8c0ca11141a1ebc6a782ab05521a541d282630f1e1e4439787270dba18e48c088b8a4071ccc1f1878ea4031b1437851ffa30a1ea235fc6990d69096e31d876683fb07f412d87af0a7a189c3108607087a10ec16286bf169210bc09e814b15a247f62df8d42a3f71dec3bf90808d7f1af435f91eb19b21ccc6a746bf8d7a1afc3a58717160b2c14840877921712c163c0877521111afe35e863b0c7e196433e867f0e9a1afc3c0905d182a31bc1098cd88d7f156c27090811ca2394c84887790882115485c88610eca1f0c2c1854f111617b42e484f90716078c58246bd8d7a18ec35f51eba10e1e0485b51ab8702084c82e41fd84b61ebc8d5853d0c4e181c0fe4a0f8c8e1934381480b8c7618f438147ffa2ea23723e6c69f0ecd07f60df8d4f07d207f48f58bc1082607bc401880b0fa21f3446988eb23761dc43d441fd87d2180c0df81c703f607f407291d9141e23743e687ff03aa02e41628c6e941f0fa45098a0f23764784392873119b2350c8fd8027022a04342bd51fb829a11ac2c051f98f5247de8c288d2a3eb23948f9c8d523c30f848f0425b8f6646ac29e86270c0e14ac12d8d1f1692101c0e2917b07fa078c63780b307b210ac42b87cb0fc2040c06c81fd23d547c61b191ef878e0b0a8f6c0c903c547a6106820f07a5096e29e825b1a3d46f68f6842884b7181c313853d23561ecc8f487970f2a14ac1ed81bf059e3054203842b10a2215442b87d10f921f2c40188e1104a1f843d587a90df61d6c68191ef070e099c0598299042246f412d81050452036416151bd81ea46f40f78bc0a3df040c06c919523d547b68be87aaa3d703745e051e9a3ca0b3a8f3c4db0bd947963c283fb0dda1e928f1c069012e003407551e18c061ccc3c751df8f961f8408151dd90a61fe646b87f8a3b7471c21347e38f9a1f8a8ecc0e703f9475e08a81fa9073235c41c51d5889a113c2f651d385a60bda8e8c0cb04360a628e7c78f02361c942bd51cd85ae472a8c8c0dd2321472e13383f307a547260df860303a5471e46a8852a38b0fd48e1c13d085d47060f181df07ea05528dfc2d3066d46f60e381fb236e061456885b31a8d46ee301878ea37305140dd51b7838e05c40fd51b58ce21ad28d9c67d08e546be40791ad919e206a8d5c53d235646bc20e8d0306e21c2c8d651b18166040a385d17d08591c2638486450e1546be1ff8bc1038203740f7880b0f9a23ac8d6c3ff0f561ea4380875b1956106c68151ab9a3e106420a84171782340c0778cab0e0203743ad8fe31fce1a7c38540ef81de005407851a991da22a6213885b8f9e216a41ac7cf10691efe3df88a90c71469e46288e8a34b107c16551a382ea06e28d0c7ab233f0aa48cec8e9233723144195199882e1eca8cbc10d004d46560e381fca327153c2bd48d591ae23528c8c1c1080a10ac0f7918f90a246364718802a31723ac8c4c8a51015461e3ed918591c623828c1c6391166460646788a8a2ff10ac8bec8e111c621428bdc1c5019a45e61fc81e2a2ef0f6c0df842b017221640ea91758f9a1ffa8b9c7f911ae1f720f0c1c5027e0782217c1c503c110b621783a3085945c60df85f707b6074a8b7c1c1080a07b28b6c4d90a1d) (ReplayFast.packedGroup 6 0x90c120833b24991be630a86f8a67b082c99e53158882197c98a5395a3ba1092449c44311254e4e14a82cea7230ad496e522380f6488a974c1110bd915c62b892e888b7110422d4233840608ca9b0c2030d164d829a7c6c9269d4e3e1fb83d2a71b0d1c1cf424580ee082c1ab8244a66f19dc99b5211841648429c5c02d03460232449c58708f522262e78889119a224a908c34724214e2605485eca67b1a9c99e53878d4e1d929c2c6c70bd94e0e3ca86eea7032184046537f821206640b3537b83624dea9a8c59726a14df622580790b32121a468c69b090b112c03784849177234445d537b80820262423c8e3108e0eca35dc6990d7618fc3b35379821206642b0803b02554dde1f98322a6d7161c221824d0d2a4dac9bac32d26594dce38b8766a6e3112c34d84bd09094dbe1059210a4e706ac04c4581841649ca2bec57d0ba61602239c44908e54db634a806708860ddc2d9932d26d74c8423d53698c22077a9b3c67126894d962f193638bba166a9b0c32d04654d7e15783d2a6bb0c2c17f83d2a6b71b0436e5359856a49c29abc6490c96009a9aac29b01d94c869908870a6a7142c27e85eca6a316442f6534f855e0a240558270a69b05e40dc534b80ba1a429a4c7950f654a261a7835507a522ae46888ab0c711e6e37786f30f364a229a3c66f268b1a6435b53438416090a9a0c69b096a19cc35d52bb8406016c34992baa67f1b14379533d8692090a99dc4410062116a931c1ad24c51c1e34b8706a6734c6c37753378e2e1e543a453358ff22012954c26f07a521869548860a66700c42d153318e2e1d92997c69d0d6d4cb6101869504654cae34e92688d23110c348858508f54ca62c18768a64f0a4414383d2a64b484c436532386260552990c89b10414c7e2ee850ea63b0a5428680d2a63719343a445a3888219a42af845a8b4316842ed85a2a47b01ec91e53198a9e167a98bc7170cfa195a98ac56108b546ce22491b28faf02341b0c89b0fad0d7e1af83bf06c14c4e01f92daa6231d2416d874c9187080c461530f801e002c0c4530d8016062a955c203049a08c4955808c91871a2c03182328903112c24047f191861fc2192c07509090c8619283b706414c2e0e084130f52462c0f653098c0a4c1e30c862ca42301ec908530582e618742cf5303827e18442bd53018a7a1d4a626c3dd07ae0f6462652ff807e024c00a80d28323069c0d1900a831b064400b818ca5fb4bf497f906304a6420297fc25704b2417297ecf4f1e8e09547a152fb8412012410f52f987160e1c55652f7821a053a3a9c6050c591d363a9863f0e991be600e80c323811bd637c863d0de94bd629e86070a314bce2ff80bd24f21b6414088db105f231441752f18e661cd469852ef8f6618ca976c26305514bae3408226a5d315ac2f652e78d8a1c12972c7170e954b8e38b867d0e954b8630487b29ffb0d1419f83d29fe7106c1ac4fc59ffa3fca7dec10d03153ee67e28fbd1f71458631e87049fe73fcc3bd8ff49ffb1e043bf8ffc94c716dc5314b51817a2d427e2c7810efe3f127dec77b1f7944c689891610efe44ba10ac201006a09e410a51318f021dec89852df821a055296ec0a501d94b6e05280d2a5b31e143da476b8bbe0f4a3b4c7690c8e1daa8ebc1c723ae17b2967c137259d4b5e30e818e848b1a9c12252d581da09a405282988c6b1124302860708e918ce31a85d10c654b4e476884d8766217442652d191ce21064668840a59f184421752cd8ece1d941ab859ca5970d2c2ce41e3838a078a964c61b0c594b1e05280d0a58b072c0e280d0a587029407552c1841a09a401352bf8ee2369a95ec6970e054aee1978232a573006432b52b7856e1a8c38352b58ef61e048a052b38d421c0a958c44300ce11ea957c2d707a54ab60278150a55746b43e943bb877617b2954c8d10fa94a9e8d688b290d721ac46787d2a54b005c00e80eaa5471cc470c52a18e420f4a94fc6570f0e1c742f6529d8d2e1ada94dc3b310a2238c42352998402460410c48cb8806109a3e4c7c911954a5e2208458a52b233c435529384020852948c3e30f19210e3c38842a51f0c041e9528d9cca1dd4728528b8882197c2508458a5130a241e948438e3217b240dc81b119e210a943c267015603a2942c7450f414a0e0868150a50313542f984ec81af05cc30e81fe81ab035400680d6a36f10748db527f8382102c0ae81eca4fb070420780e303dd49ee3a0873b0cad49e61f386d90f2149de312842b09e7228c452885883f7071c0fd44ef89de172c27947a38c261e8a0acc7850f421e8c38b86770cad054e0a9800f02b1027610480430cfe0c44112409b813a002c04d527580d6026a930c04f08dd1f0e00e80170c3a03aa3e0c0090f861f0292ec0a909f2034a244c07909113f2e31287ab230a22723fac8cd0fe9122622585990d4a1222078c67308d9020602c805b00ba015c02a80811fba40ac83782b5041649c484e80f10d4e42943bb907d068e08f2078d271213a082c934824520fa0d5c3bb90a4810b198410a408180b2016c02b80550896020470e8fcb204a0ad435480f10912488430e841d03f5020607d805b00ae01540408fdf20e20ad4354927124d2020e854878120fd02060418081010a016c02b805524ba1aa4934926124ee49c493a8fe0a4c31aa493482b524c2)) (q (ReplayFast.packedGroup 6 0x515625c8324a8a701dca125451a89e090c31d822504460bf4142924d07a60d0411e544f85160c2410f544d896a11c2a25c6a90481512614283d2a88f0ae421882cc9037206c1c65445a52e1f44359544380d20294933544180760bb410b543f80c60cb4119543d8cfe0892a1dc2d708360d72a1cc5d10b3d50de31d8222a86b05148c9543382da046204cc06b035e0262a18c675044550be3028579285b176c316542b807a19b4a1482ed10d21f1c10b54298ac2116aa13c66d2526460422d54258d3a19d49a18241044a473411154238d020892a10c0450982025aa0fc681044550761468222a83701ac0d78092a733110c9cc8892a833010c10f541780761104084800926f15056408836b042d504e03784bd012d50460379370a81f13842a048158fda2052a06c0450986025aa05c13d07ea18542175409807a198435988b52426204494b929309c209cc98953a9807a116c10b855b27514fde345825104610b9e3ea87d3102246b410b9293046208cc1ef82e704c610241d9883f066d146602d82512715144e28985d50a314d568d69267265a00749fb44578076115a933c69500ce46b49aa823085830b0493353b3a7664c5a945c8b5242614c4945489380ca224aa03c5872079501616b831aa7e71a9c120426f84de195a9f5c7970e994bce2ba8474a44f191437750fd8b8a16b457250f58bb615e2878c80b253943be34b88aca1db18549f4505fa0be3f52873c5872075417e830851d25e6439c25e905ea1d3138c94550e7a5e641849f590e708a2131c037851f21ea48943ba86a50d4243f2873d2f321da131c873806f0eea489c87450eda5e6418425b90eb0eea1dec87890ef27e643b222bc56108ad500e21e82cca8030cf40c7536180c64d829ffc3130aed4ff601f8092a7f718142bc53f98c0e143a87ac51f244a1a8487a53f7864e063a9fac13902314c5e01b9316a7e71c5c9d053f18cd2116a9f7c3b506c54fb63398470a7d7147483053e987de10ba9f3c41903ed4bce9798fd4a047408c82f53e585b204629f1c06d012d4f8634c9330a5e74f3c9799060a7bf0b7408c5325a64a11ea9eec5dd0c594f6e0369280a7b320342e753d78c3607e29eac0a10f81408e2c39022a7a743ac3c090d8a7a315d48d953cf80de120a9e6c06f23d943b628e90eca797136c05853c99cee39e42f651f1883647c29e1cfd501ee3e7a9d9c7d126d94dd69b6865f007622d4909845aa6db197c359536ba6424cb298bc4e525154bce28e905ea59b19e42384a0f941e4e82955c41d250b186c8ca50ed8a3e43b2940c2b724cf1a8c12040098fda00228fdc6a9090d47b634d84868f3719dc3cd51eb8d4e4b328ecc05b255547060e291c088b3110422c48e38b8e4db246bc06726d5233e1f392f2919b1e0493348c7a3f647aa462c449278522c60348092915f1a5c35c48ad8cde1ada452c449262d228e0339374810b0804042489b8f0a4a1244cc52f2501074e0df81d283df07040f748978c2a47b210cc2010431085e100821683ab06fc0ea41d7837e075a0e7c1bf039d07460df81d088ab110422a44578882115a22ec44108b907c60e081f083db07040f641eb838207aa11ac203046908b6101822c88f7110c23d4231840608c2117c203045d225620f91d890bb12949d9410b90ba042a406c85d1019200642e88008fcb21743f247e7914a1f9a43dc8a51145213e452887a84cb213c13247d9909e1f62438c89b10e11fce44d87f290f3231443c4827918a209a3f0c8c50fc120ee466883a904b233441247c591ae1f121d9c8d7076521de46b88769053238c414483d91c620f23dec8cf0f791c5646387148c7322c431c4891915e18e2447c8ad0c71173e44c85ce909322542e74829911e173a3f3c8970b9d1f1644885ce876721241d9426590520992085c7e7021500263e280088f7b1ef40045369838a4da29e3c6a109014f1630592c8a65b019c996534b89364d2a192c44b06494bae10492ea842b199c10a40d7838e035a3d1c7850f45498622492609beb11246fa40f1889203c2934c07724d10afe03982bea2f307148bc411983920462391c7870e4509c610682708483082c120423f841608fa26fc44d09bd07760e281dc83bf07140ef41e5838a0792113c209044d089610482248443082411042238412088a11ec20b047911be224846e88eb112423a46d18f121b423d0c7850f411e7e3c2879e8f3b1e143ce44878896121a170c20f05c115662278558843f082410f41f9838e07e20ffc1c703fd07de0e381f68f4b1e143d251bb87d246ea238c44908e111b6224846ca47701dc91d537d8d4a4df2995c07726554d3e106934ea6b301cc9ac522180f64882929c44924a5479630991e4a787141423853c1804e192412053bf8a9e166a9dec169004d4eee18383d2a647043499153b9896e49129dbc06f2449212e2e783b31096225a98ac4a526294ed63529244a76700ec98a53b180de4ebe3509244a75b01b404953ab859a472c16751cd88364732425c8a510954ea61718154a74f01b499e4823909e208a9d2c43d07414d861279360a747174c2cd433b86760f4a22cc037017a11629cec06927394e8634f8764a73f01ac9cf52a7a54e1aca9cfc18f001e024a9cec09327370034076523b84160d5c91d53998f8221b29cbc20b06921a9c11f42438416) (q (ReplayFast.packedGroup 6 0x1304afd47078d8a1c1ab06c1c9039611240228026ac1708240218026a45748ac37855dd809a5772b03c6792c0d48fe350923eac13013c97b56078a064cfab02c05d08f5580e18c8156ac03112422584cca7ff07240e285d90bce05449ff814eabff19e4afd55fd86921d9aafdc50308e157e612681a701194d5e0e481cb26ad57de3ad8232abeb085440b8361010139fe3b88e7e9b23364402880451b0d36466c880431ce957ce2028428abe3057c0f5489b8c1e0fdc44d55ef86220882af6c0bf03a957ae33c86770aed57a630880ad014a17b41de81e2abcf17dca8355e5a412011cad155e382fa060c01355e1837e17dc3e255df8a9e15e2aeec3192b6d576e39e87430cad460e04381068daf1b5c36a9182a343098c06f91a0abb3107430e818503f5575e323863b0e9d575626884c90d364892ae9c5f72b81574620e817103ed573e30e817303f1573630e817303f5468620887012341572e20e818103ed572629a920d8bee57049068624ab8f040cae2c7e5114d570e33e93d108e603240f242838bc617742cf427f85060e9413f55c187ca02e40ea5183a3061acaadfc3fd0f41558e30b9562ab47185cad155bda6220c6aaddc13d064156e646c883b2b0556de33f8226ab4f185cad355b5827e4da2ac0c3f52b0156ce0fe8540ab6304fc2bc55af82ee06e2ad6c85b0b9d56ae46a94f2ab53182c8e255a7827a568aad2c7590a9213542fc94e90f51568e1fe842eab430ff490485070f45567e213959da2fa1ea2acdc7b30c5d566630194d2aa730374a9c55978e661cd46a242a984c6036c38082a8907b20f441b557d8c1255f28cfc701233e1eb2acac6a7047d564e2fa9202ab23098c467558f882e0b22ac6c3f10f5e52c2ac3c3f124290aa620982a9233623a4ac3482b88261d7c415558b87d60e5421f558980e608f2ac3c4130f5556160a08026ab070f7c109838105f5560609e81dcaaff19ec1114835855220d4293552582365492a4bc677292e1bcaabec7af242955ee3ad82d325a74b4c3d45579822255de38e8558aaeb0d1c03b9236aae71c7ca50482b82c61eb48c581f084fb211c415827caae319ec110556fa3ee53d2ab6c60529ad55ae1f7843eaad31c047bb55678cfe19ec3d2556584c60a02ab1c3fd242949e62ff9278aac30ff40f0555d905a20e4aae555f8c3218c2aaec281075e0bdaaadc677267d5566213955790a24614a975555846e3fcaaa9c7592aa3101c3d4554f91be53caaa6d4df1139552e8c29549882654ba8fcc4130eb247e4a79554788ee166aaa2c2d7063d550e33c8472aa830f748ed878eaa7f471c3c8553da3525372968c75f066e4b443d444eb89aa13aaa9dc60b22f210bc02380c1025e009aa96c3e32a5954e620581630eba07c419b8841100d54de33e8470aa6b1a8c11f55338c1610baa98c553023154be3ac87a8aa5b0bdc41d88d90f1d54ae9048617052a4852a94c13d063d549e2a7859caa4b1c9418f55238eb21d6c6805521a7ba1452a8fc145063d530631f94c0aa3b1504319551b8e621ccc66955198bf6480aa8bc3130e99545603c9236aa27186c8db551188261ea48c581eeaa1f1a94240458b81c61c042938881110a1f2c3e2880d11d207c42c587acaa1b210c3a7550b8e021eaaa84c75923f1541e08e81d2aa0b235490155038e022fb2a80c7ab1106149aa7fc6cf09bd53f61628c9aa9f7153c2bb54f98eb61cc420687a923ee46eaa7bcd5529eb17ec398878e89e3135427854f38e6246eaa78c14b085d53be36c8b64a9db47dc3c754eba3ee5372a74c7e711d5539e38087aca9cb1c0465554e38c164fa2a70c75f0f51537e8c294dd881a536e3ad87a8a9b3176c2bb54d78c3218baa67d4cf09d95356302862ea9a710343ad91f92405534634e823e906b20d444254cf90f21ff2a66c6a50909532e3aa87a8909f213c46e54c98cfe0882a63c4df0bd953162bd85772987013c96654c18c9a1bbaa5fc04d043d52f60ad875506b952ee3e58524a97319d411054b78c164812a5ac60b03c552ce03c8482a96310541c9843ea95f1f8440454ad88360cec16154ab80b6126c34a808d10d611eaa54c1ab1f79529e33a94a58086088a9e6c4bd2799528e0238157038a076c2f6519780e2465a9c7c6950461221e3a7874905ae4e3a2b3c829110e159aa50c10f05c10206040808c90631a2c02d93f704660b4c20483b310620aa2a4fc031034e52769c085a2a62b00b49c5886126294fc62b293f0858301cc160549b8ce24a72a4cc2e3042d525e326874e8a17012c2858470a92b00b42539428a92701241115491886a0f4aa32c4b928c951d63409474a91f19d494e546b809a51aa9d4c66d2751523630e9194a9171c6c1705489809a19fc18c8224a90f14bc5735485809611baa41c68100a211d2a40c85308511b3614286cd04e151fe018808ca8fb04442ac547b8c9a18f43a75479856a0b22a3bc311044951d60288472a8e713d42f64815902a085aa38c43d059d51be15193f6918b19cc25f88c4a7a3013c9e848c580962312a36c87910915136339944ca8d719d4a34c30f0449519e03d9254a8c30bbca30546580f2493aa31c66d252d515634d9454a8c319ac10b545f897e1ae2a2ec4d90da1516e16b835ca8b3122c35e4815902a04aaa2bc68f04612ff61af832d17f946d634d84b52369) (ReplayFast.packedGroup 6 0x3b3e1f781e0852f19ec14b4dcf860e373a6d5c67d1b553b1e028941e9d6f0fc4abe4eb18c2e56fa753c07b23f53a8e02892ea87771e1428184f50776485274dc413231a461474d4e9f8832573274dce7f03da1d540ad859e9d2f1804af64e958c3618ba748c60108524774af64e8983c657940694e85885e078c052922e9d0305240f24e7f88261ea273ec3e90c061fe446a81d32a4a46ea739c4070eb256747084e2f88da1854ae14e2b8bfa5702713d18d230a07b419887a89bbf18046ef4e1b87f254ea708c389085938161b6842c814307bca5781048013028401980089c07057c0f64df789aa17e42e74ded82e210741ac4de587ba53d26f1c60303a91e8e37687a29bbf02ec0ea450986520a9214bc049052e089a27dc4fb0a1217b26eec0310cbe1a246ee808d0faa1f4c909929508b616a4b024ddd8d1200c432f85bf0b664c9422d4dd5a48207aa095c56305e204aa6e7c10f2915371602d93f69b7712ecb134dafa42620449d44dab809e4bca468c4c311a1369e01e866d08b5368e035810d0356063a6c8c893264250fa6c6c677267136266da80f51bb1361e00592449b034a9c1184d7d84e602126bcce41091e391a4b8c66d007a25c26bac03d0cda4a4a517c01b257125c694b9181252524f625f95fe8faf24f40d087d7102d24f633694409193197c94b43cd896608462819252837b01246ef40299caa375c01481bd1c0608446c383cd1d0a1fa63ca87bd887a1eca1e6d347037a380c10883cd04923a7c3b88ea2879b39fc740427d9c66092471b4211a68e084437d8e03051e3a3400583cd0786135cb144211a1de380c0de866f1d3639f4785824d051e3adcaf787711e0d06f6337932f1bae06f46c08d890cde17841e183c90bce4d142cf83631b560cd42c48d12837b375c0de82111b0e013474642118cde07242f085e7038e4d140d6821127fe002c0c596230b3508466eb866f042106f66eb866f037a08469a28dab257e375c8da86bd21de365425f8da30a3636620f4c0511d1906f62ec85e70af206f46eb866f0d6e191c3a487951b5d06f66eb866f268a4afc6d540299caa375c6c68dbb0cf60a3caf78029037a36743bd8da6837b39441288e36805339546dd867b051e08841718d8d2bde3a34028804d0afa002c02482111bae17842f38de32c364cf42cf802904fa06f46f68dd51bee379425881e9266509f671387751c5d06f60de85891dfa3b4c70d865f292a07a64649378837b06f40e281c70f7a081410389a1127a25c41f281e904f91ef63f48e1b0f7a373a3f4c7e90eea38423f4c7bd0eea37123dec0570142505c763877b1d9d00a62f085e70b3e00a46c88d7d1aea36046bc8dab08824de42b081090142017c2c487e9145e1ef26ddcdbb1bae360a6ddcdd71cf636ec702807b1db201cc6ee85211d123bda702cdd71cf636ec0e28e051bba03d407c8dc51dd6388e14a850701a9378e0e485e10bce071c03b923b068e48442cd81929b77095c7194d8d9bae36ec6c68e231d2d36366c68e2b1b3936ee6eb8e6f1d1a0a3c02494791b06378c6dd80f51b8936ee12c80f51b7539be7398d9d1b12093c6c64de39bda09646f14d879cde361c6c482471b1939f674d82491cf93a1674282491d4d39ee73d8e951b3937766f682571bb93a2635182b725cd39ce7488ede9cdf39cc129824d1cdd39ce74482491ce53a5e75882571ce5388e12c8e229cf73b9474b82491cf53b9612882571cdd3b7e75882511d113a566c4824b1b0d3a4612c824d1d2d38ae12a82591b0d388e6ce82531cf538760bc81b69c0b072c0e382b501d137a60d580929bbf19ec14b82229baf37a46eb8e031c6d375e6eb8e3b048e377a6f4cdd71c76394412a8dde9baf375c6f4933d251a380e34e88ac9bf712dc04b4de99bae380c6f4866f0d7a02449ab86b69baf380c0d7808f00d201b40378dd71bd339d46efce771c65375e2f085e70b3a0f341e183c90cde43bc35f82c306c6375c6f48ddf1d22148474d4de99bf637a47728edf05460cd42c48c969bf739642908dfb0b0e0cd43808c969baf375c71185211c55380e73b8e030392071c70e806b031606241a583471c66381473a4e7780863a32702c6bd0bc2179c25e859a9c07380c02080451bfe39042ec85e70af215840cc8ade9c07024c4588e0300de01b47468e0521de393403796149c0b3a5470293c90a3a39dc74853c99bda092c6ef4e958bc217ac2ec85e720c24f2428e8ddc9ceb38dc1258e509c0b3a541258eea9c0757ec04d8093098a12ec03693ff1c0a3a342f385d90af217840ad859d1c0639d4b188e779db2092c73b4e759cea092c7634e039c22092c7014e8d851e55fa702c5e70bb215e42f0815b0b3a3a447468e052c63161c2b0819915b94e2e430938aa8ef19fca3b562f90be0a6cb1756038aea580a40ac66b05e22052b17d1ad046158b633a86b8a35f46bc949562b808e033ab14c2c30591589e01f8096ac4b0af407756238d361adab0dc2b52c35582e0e481cb2c155886a3b82252c3f0c3c2bd561d8cb60944359561b8396071c03980f2ac33180c1f48790ac2f463c21456159c8e146c72c544b80f6512a77bce7d04ae3bdab09d4dd231649fa004c0090255584633786b891af126c46b560f833a161ca554ec19d821294b074ec19d821264763560f891e3b62afdc679008a)))) (q (q (ReplayFast.packedGroup 6 0x5b66b598ca518162b24b398cfcadaf5acc69b56d5ac363762b69c7a711d2466cb5a56d180d6063ab67c37715915b3615f83d2a50f38ec7ec83d300e24a1ab65c00f031d5b2603693f2ad8f01b49a156c586ea41b2b61c41907e610fab60c01501a15ace21196b2a83b507446f56b58e025ad2a31c61128c55afe1ee96bd880e5ae2b5dc15b06c55ae62158851230a542a910d595244208f403b85a0ad6f3d8c1258f90ad6b037c15556b38f6e39ac73696b3239a0b32b59c0a30f6e590c1cf908a9dcb046c77256b181ba0282b57c04106355ab60438f46ad570f743c754798f6a422a96cd2d91cd9028ea3c813d2b46028ab54c82f101151e6a3c82cead271d5473f547981460fdca3c836507221ee43d196929fab56fc7ea565da72a073aa3cc0a30f0a597416687b928f15976b2e9694ad275a4c5b156a786e238162168851230a345e20394da985f05cc0db40a38146101cb538391185e345c3ad959d1c095a9e05187b521160e1c61756a587223872b51c4072d430dc4a9e569f81ba477ab4ec87709e15a6e0148db5161602ec60e5699acb6377a99ad3351bbd5a5e8ea8158ad2b1ee4845569387b634546ae8401272a377ab47c3f32d1d5a4613082a4ad1f0a643ca8320a9a33f54a688fd6ad1b0f0414c568987b6377a051c0a3072234541b283dd080e54f2b2bc5d30b394c96a6e8c029793012c2bc49e180d201c40da40a393c2028c1ee840708562144429918d11aa0f74992965724f2502c5e4568187ba4642b3fc8512cd74634a0f524784da0f4a096c177025311fc2d04001825a000409449e181460b341ee840713c20b5c923842aac7f39fca5ed18b03d9491e20d885110a646348c287f9248e5a2473f94bd03d9491e42891852cfd278605189e0a387174c2f1851693c3101c1ee842b10a61fe4428918529ba59aa1b6c3870859028e166878b0f6e39ac051813d07e60db416b91cd063617942eb85df0bd20a34923436d880e0f742158a5706da101c428918d2c7d0db661691c321160db44f040a3859a101c14d80a316c5470e1f9841f2b02470c06080c70ba2175c44a967d004d59fe20d967e81470f74051567f82e2532c1ae40a3814610aa135c78904d60f4a992c3f5281656048e185d10bde1e3c39293252b760efcb3f53bd8fc60412361c16f2779028e30183f304e6214cb4087f911aa378c6ef91bb0f22028c33186c2ad1701a404b5637819a58da8efd1df10115a265c293c915f159aeb358c56ad0f05a4a9856858a6611e429251b18a6646c2b41c1bb036e01ac04b53038a9e4c0a460c08b0d62097a361c6c304ca230436e568190a621440df8e7d05a2211ab3fd19500924b6ab3ec1c905b2472ab3dc60307d259c40e94339854a0ebc19c564b81ce592ab3cc21b02820c82b3bcca519fa302cac4967386e659cab3acfd92b1241b2b39c22b20d959c63ff91baacdf20bc3fe566d81de56fc7ec566ba7922cdab34c45f2bbd599e8ca80a52afd599673e8804acc701dc12056618e920c7a907d20f0db9597e09a8147004d59761c383711805596e8ee842aa9e31834a78565986423b1c2be4bc9ac522f22b2bd629170959568c781eeaca70e1c1c48a88aca3008407553758aca4dd2b27d18d24f959361e383b90639592e0728026a3af07ec8eb818eac930b6c3915647863a0c7cb22c04d04452a5e62b836f152d590e68a836f15cd59065298a570cad58fea0f8bd6ac7b0b6401353f18c1a117c9f8857691b717fc36c88daac770f9c30193c90ffe1e4246dc0bd24f2236cb1cc87909e158de30a81e4ac6b06f41914ee58e4a0c8a37cc61507ea3b9444b842f112a1be409a80268fc71f8c42c563384da0b0ab0ec42f2c3a078a137d1e904de0f4ab18c049286158a6202941eac4701d4266561d808e034ab0ac1e3085e011c96d55ffa79257e68ee842cabeb03747ef55ef84563f5a7eacfd51fc2095c1258f1f2a0e3f5aaf6c0db03dd354e7f087751fcd2d665ac8ddf1aa557a6adf8fe8ab870f4c8f4826b0cad56fe06f80dd172155fe0fd919500e203b2abec3f305fa5122abac04b08e954ee00e818eaa571854858850703c554a638e8656aa4b150c85853b789a24edc263550780da08f2a78c45f0a1d53860558270a95342644b8906aa8f339ac8e6546f85fa0f4aa31c14b03c9517e17e82989d0b1844742545d8712422a278c53109e151062a88576a85309aca2e5427a376046c392857ca83f03740f748cf87ba49e446788df0756507642d842aa82f10741e95401809250729ffc3f51dc94fde42d8e10a7e3178c28753c98c0657029d9c29904ce0b329d4c13d07ea07929c8c3f5085d0eee30983ba9bbb12446ee412b807204aa6c8c6951b214e3e345961ca68f0714af4533d80b657e201ac0352be94c562529314a67312849d946f9801a1be2717c67d1c5d4cce2a795b0a64b0fd4a94532187f654aa98ec3e12a0d020601580808a3312c428c52f38ce6517a975c05b28dd4b9e01e9426a57f00eca1452b9822650020e1c04b2639042e0e1810a84cb081413248e38716238a74bc3e51d2d4ad620694e09bc70fa46f152a780e64e426ddc06f1b754a3601e9462a3f7019c9c751b58cfe57ba785c4a726653c1e01d93f09dfb06b4aba4ef780d652a2772c61129e13b7e20c92849da71dd495a4897838a225a44ac1c71129) (q (ReplayFast.packedGroup 6 0x45ca6ffd6df06b92e167b28f5b04aa3da257ccb8501722be2696c5e50bae15e2605c0fb1e492b66b2787f6959357bc7a3906d04a24202533c531045d1d0e18995a28c6f1ee444d426bac721ff2117c0df0205087610e826b0f0a302c31b822f0da61bb414a82cd2d364734b0d839e8c6f0fccad183132cd908be6058365043a09ac3c2878b07e609cc17195950536099cb29839f064e47342ec8e550f4a0c4c3a28743062237fc14c8e330cce00e410c880f102646b445e8ac9085a214c3fc8a6709c21b7c31b86c11cb20adc94e8e371cea08ba533d2c515b200fc58596e914cd2b265648d2d168159de20596f4a50f1ee490a4b598bfa4a1a56cc3db15b217f45ac5675a7fa00fcb604d2d823e34b2605d653043a302c10e969495b30f6c5ac81d31bbe047c56c566d8c2e482414a87a4aca70874b0dc0a31a6d56fe20580a0ab2b087416654498bfa0f6c943c11f03a5463e8c795ec9fc3092c8364fd5abda4624475950a8477576c013823b03025baa78fc1752aa9302eb298c0b07162b2278ecd670b7e2b9a10ec2c5185a08741c7826b086210f4b488f1d2b1208f4997807703ee3c7c1478fd49e3f0874218838f1e3a562411e807703ee09ac21e9691265e0fcc3cf83111fa93c7610e838f2d5d0876162821c9c7719243278702957f54443ad8d14843b08746164aa5883210fa10ed67504d61e141f9821d038e10645528abf1c760b5c78e83d32cee41b414296b51e8d38ee1988f47010e2b9a55fcf29289201ac1e393fd0126086c020968e954b5b0c10e433186ea0e2c55f421dacea09ac3c283f3154a10d419882d7043a5b6478f92fd050a0a341e9961b1b1336246c1421d85ae0fcc1ad96eb2892087471d92871e8e4c9c07a8fa2843b599410e95ee86635b4c114823f2b2a562411e95070d3a01dc1984aa587e610fcb3a83bf082a2a94ac48f1f2b7e59b43c08fe0aceb59d420c8c2d2daa345416b8f1d1bd95b56ae683270ed21d6c1ba9088ad230fcc3a186e90f3d59d6b3a96f9086a34545eb82d704d61e141f984132c7e08a465d80db2bda5b5440483d323365a42b7cd67507e652c468a4f1f8d3a3c7ab3acbd7064e30b465d80db04560dd4b3a563f88260b5c1ad96eb0eaa056cb1f52438d32490c3b341d181760742b7bc0dd2a215bd6b3587f6ade7177406080b0ade30fa46ef56b39c4e234a135d6b304d634dab77c7592a2147261f491c884d709ac218826b082a3454616843506ea422ab6bc5df03fd09ae13596d6addb41e4197908a9a231d64688426b858a09aab75c2d706b11e4e46f8792add3021c6c156e781be3f9ab72c1fb00e246520a3c3f3028e031c0ee55e981264ff402081dca9a3234c8c292b49fef4b740fb4f1f8d6e0fccb724ca58e920c722c6c06b0311087610e9344857f1c04861426b84d65b9ca2593972d660fccaf48ca51816534416b8391068e2b240438ff71eae3d2c6c18d851e6216341e98d332bb22edc15f80db1e3d3fde6528f29176e3fdc06d87b51fd153466058ca5045208f4ac4807703ee2edc06d8ddb2daa55f4a6855e9871e10f411e958900ee07dcaf456b7ad6e3db2b73c26b2dce0e3c16656e7985a09ac16696af887a41e4b578cbaadcb0874338831cadc73afc78082591b613c7616b8f1d06ba07dcb6fc6a700e6090278ec1c705ae0fcc0b88181289249c497e828507a6361471e82591ca50cc668a95bf1e3a59d41988fe6954b2a9464c8bab157e036c043838b1fb23d1c7fbc0692dbe024a552c3751fee41b41158aa5010e05747a3902700d648e4a2456e18d321d9aaa7c3e923922004aa756df801a03a27fbcff717215b7603492dcada73454b698aa51722021c1b9815d204e3d1cb6dd30f00d6024ab69d6af20da0dcc57356cd8ab217b28b9cde322e603f2b62d18911d639fab5ac24920b95abe1158d14a97b104c95a8163297959deb32828507a636141268e38accb5994129824d20b559967a282471e8557beaf7824f049a3d3aaf7d07304b23d12a73c4112a5d490e31f86b69fef08acb62426b84d60fcc7e8c7b1087d3f3616c83d29e534e740fb426b9ae25acc1f98ca504d62edc2078f2929ce3f3416b8fd116825994af64fd187e6071409e831b051a0a149214fcd994a036c6058cfd2b2a56247fb4f1d9e3a3f3412c8fd09fef0dd43ad8ff6a9cf5acc1358ca5176e036c20795ef19fa0b5c1ad83590eaa056c0f8918911d6539aaf7d6b318163294115826b176e036c0778fd69e5332945db80db18160fcc56480871e5208a4b6a95ef05ae5b646c296cd1e3d57be6058cfd06e659d2794cac907e63ca416b83592892361478f8d8307a601c413480e8a8930fcc03596af01253ca66058ca519fa59dcaf7426bad6632941358f2905ae05c46f6835d04521d542089448aad3442c7b6825321ad3ca6b598f291949512638096d29e535acc67e8409181608acb5a919d2a1527d612a905a84d7071cb598c0b194a0fcc564808713ea55a416b826b2db251241ae86a7048201cc386870101be3ca2a24c2d72db2071c1f9818124e23614a2492fcadb30fcc9d696af84365abaab4cc0b194a33f4a9a950706e655a24fad6b318162b240438ca513ea35c41f984112db20b5c1ad83590eaa06040bd96db16821ea473e88e4adb7071c1f996db01264b046c283d2adb70fcc10d81470635) (ReplayFast.packedGroup 6 0xdcc0518331043a0d941c7973a843b08741b9833122e6028c11d82ce909f3f84840423bab460b5c30b898d2bba0fdc20d8785038a0f4c1368e89026a4aa48f495e52412569c427924d2dd608ec45d905d20da0924b898f4684775bac16b835b121e576c013823b0d3201acaf7963f16e90cc6051821d0662206e1c782ce86630874167881b043a45cc1b9878507ee028c16b841b066210fc53c8613131a1d143ca8abf039217ac28b8ec7255a0c6a55fc2d70c2626343a2878507ee106c19891e925520f4c92682af06b65bacb9b800f001658ac3b1818b232a177428a851708c6151253cc37307ee45cc051841b043a1e1416b833118c5206e10e917306e61e141fb80a305ae106c1988a7929625b5c40d8613131a1e5455f81cb039217ac6da851715f21124763963f0636082c11b9584957f0dcc05182d722e60fdcb6b841b0f0a49347e8481b814608748b983730f0a0fdc16b841b066229e42118195064e0a6c1718b17175636d41e9924d05620abcb758fa11f5e3e4cb2180610d1e3c6411a824d10350cc619880cf03963fc2198c049008e0c6a051c3730146569cb9e8373014645cc55f841f109e10f41b99173157e028c1fb95a7066259dca6d484f87ee1d0c21f40a39616344410e80a3109e2f94b9f40a3961634448b98abf083e0874ae680a31a661da467e8b411eb5318e10e8b1718c52c2e7a2843d06e62c2c78e4f4596160cc4688821d1f462f96b978c82961745cc55f841f1a220874ae6839519061da45858fa3211202e47a24b0b86e645cc55f841f2b9a1da4688821d17ca2c2c7d987450ee63ec2688cd112e6a213c1b9821d01aa184c8b98abf083e071c1fb87850f721e84b4a830107a609b415780cf232a07dc007800b25ad5cd66889173157e107cae680a31a6633f43ae87690f72432a688d735087a34441b98f1d91363c72b9acd1106620874b8a94db8fea3d1a688d17306e62afc20f821d2b9a0e543b494db16164224611c75b1a212c2e6418c231615536e3a281452e6a5aca611cd15081a536c47287f91c560dd4611573f873e3e8a631c5432e663ea25a0cc6301722d02b9ec84f2e7522ee27083f70f0a1e2c14d83072bba1e5492683d320ba420c83682af0562199c7ec908500c21b043478231103a22ec36d573b8f721d0c8455739acde2142a49c19303693fc692394929f6f3edc7b980f51fe15b2eb9896cb01a55bfe0058150931b0fdcb7f87a4921f243c1c5898cae6f4a0cb91562b87ee004caed831f009a0c72a49d62b29252afe55f8bd6ae6b06f419057338a623572b98c0150016034a55fc0dd157d5c5e20981ec97cb2c2c05c8be4ad670fdc3a28c578c1e1e925f2cc5706ea2f927b4c03f27c52cde20981ee96172c2c1ba8b3686e735c4b59917306e6087453c83eb071e0e543d88f692cee1fd47ac4f6999063da457380871eb25c54b8b972f81722d8a914c46b029a48a2b3bc41f2ced5b3e30685170bc615fab59c21d2d660b3a8ffc40723fd389eae882b51bd9213e4278e26acef57a4073806b03ed1096b3f8424ac8706aca3cd72300860c6a1b9cd7106e629e27e8d63f17ad349606e8fe8976f122c946437387d60dcc1c7917308363f421b9c37314f3087416743739a2a29e41ca967707d60dca427d6432d9d13be277884f24f12eae06a8b171f452a5e32386b694f33494b598a9717562edc53c836f28f12a5eb598d250f6e422c54b8e27ac8633f254bc21d152e102c1f38e2710a25ad469b56b3a2e60fac20b8fd086e72b9c3fa83729a4b0874b3b940b2e5e028c6318cfd176e349420587b521165acc93c572fa2e6105c3d8958aacef0874b3b8bd6adaf071c20d81711bda0ad4b6b924c9edb093c7b6572d8db23572b95c1070a3e03f2b93c47d099d5c9613680c3279556fe20084248f1b09d43c647f595ce021c6164373985a2f5c205815d24ae037440395bf2e4a1fd429880b306e65c9c6ae5677acee3452b94c6750ce20c82b3bcc832cee2d8ab93c61502360792b92c0fd295e07c2601c54f1513117c91443318662300c1bb8a88ae470c6cb818222ae4301a4961571f8cf61bc2954c78925515c762a7860d08be15dab3bd67727915c6e32286f0a64b06040bd8026a4af102ca0f4f6996164c947b493c89e8b1d6c59b4f438c1a495a63acf4f1e8a092c7a14b51801603b258bcb51162e02ec63a5719801a024a3a1c7431d615c5e21e8fb4ae2b4ff401f8015019d5c4e03593fcae2316fc6b04b5181722d42b87c7270f7d5c3638b825b0e915c2e2ab85ec952f2a5c631570987b210aab83c22906b145ce65d91a122e5524eb81949306355c1646994f4ae070c6c33f831e8fcb1f940835701883a0d6a41ac41101be1c0429884d51069505e16b9416a31f463cb5a56ff863a19ecb2356fd87ce53d2b7dc0b3240d06a640387f503515be62ee859cadbf021cb6156d981b65442b6ad18d2da7104ca0f56c3a95e03f2b60c04102a1380e47591891c0559be8c28e7e850359bc14056b5880e10aa0c4c07103115abe8c2950b8822542ab4dc61d03fd0dce1b9808703515a468ee8e10ad1f471c8dd567189c64a32b29c4192329593e306850eac73047caa7561b8c3a06140ff55958d4a1d9a8b9c21d19053da68ba88ea9ecb59c49e44509900a20241d9919b0a111e4e40087929eb71d7c7d94e598172))) (q (ReplayFast.packedGroup 6 0x5f061f3878ea783082c9e057bf8b6e2bd2a19d39503a925460989432927724ec3988950af7b19f423a47ff8ffe49e27dec0771f79121e03c8486a1a3434431257bb8d52195aabac50d2ae95ee691d859aaf6f095c1249110af6b0fdc3d25779aef223aabd9c3bf076a0c72bd8c40724ed5ebe00e800f01a55eb60888150af57185c3d257a9880e3f2abd3c0ab07a55e9600782d902725c8aa31c3f528c54fd62a993f4a82f071ca0b565facbe10babd1c44f0ca619243b385a4af430f6c0ea579f8be617c4691579d87ba5ad2a19c55728655e6e2e0892eaf3345bc5b6842caf2f05e4b754e898c2e48240528e88a637486418e46f78cee4c6c37b5647ac8e191c3a457958ce219d418e57938bea17c46984b4d8bee17cc2f88b4c9d230f9474857918c26143ab66c2d907960b6cb66578f8af215ec3a38470af1b02ec57653f585b24fd2a19c2d928655e2e929978a96ab17d42fb85f316a9213e427905caf1715e418c857690c3218499e55c387e6570a39fc73f0af55e262fa85f70be22d72bc3cdab06395e1633c846caaeb19e4aba55bd87e656f25b6cb6d070e0dc45b5578387b60f641ee8b1aa8df3f6483f80f71f4543362e290cca20701bc86dc043012d434640181ec95e702f405c8af2a19b16b42db8adc9ebf0c24a374a7f94fe0dc45404b859ebe4344866824b04ae2e12868cf5f04b2093c5c250cd9eba09448664f5f9ebe434412382531709434688182491ee93d7e86d90d1049a3d7a695c5ad0b6e34aabc0c2d902620462bbfc1730b392f362fa85f317995df62fa85f31a515dee1fa81c52c7b47a4b1e83d2aef321ec31255bb8c8e18ec3a44ca58412083c6524a758b8a16dc53a5311a62256eabbbc5b717a150761ee941d2d55329632a86431949476e6f283dd23b52a1e2db8a86aeeb10145d3c625100607ba563c5c5158d2db65b68375174d5dce2fa85f30be2355abb8c5b717892b1e2db8ac6aedf0c7c38b9661ae0659829ded3bd085954ee00a953aaedb005c005815683e3058c0f85559880e5562bb5c6530c821d3a41ec83d05ed556e758955b2ac542062ec90810051458694e869722c1243e39a890eaed3153c74d576782ea08dc1af5765a5f652fc0ee5761869e49326b4c1e10e9d33d633f874a99d333a46b48cf499d31ccc67453338c224cca3ebc0310fad5d7e30881e2945f5c4c5178656831301c40c540e981d20622ba8c0c702760772af6c3512bd95c66034971901d51e7ea1e82250cf61e7aba6c03f258d2d460068b50ae9706bc0fd5733801a002c07556378086024a074c01d002e03a2a94d1d52a5217b2517ca2f004203a2af6c1130e3f1c7c170452781be149aa73d5a3025e5d34ae85239847a541c03b81b2a353183c2bb519d8cee1d420efc6150276077a7ead1a925690a9e8ce82a69e5305dc03481b89a6f0fe4b1b42ab81460aac6794ce191c23382155d7512e965d4415587a32e650aae1558d3716c63d6c6b84e818c220fe40638e808feb01dc91c42ab85561fd4bb08b628feb5d4415587a31aba0f846ef80bb0ffa1f8416297510f465d7c6ae42abaea2028c1558f290fea0b1465d4f299ae23b3c6b387392e8d1fd62088d7116c64784469918d230a57b4a738bd71d3e35b2155cd712ea20fb41558b63058a1fd465d8f2908223f545eb4f2988323d64af4806b1e515d8e1258f8caec34c84ba8575f94ce32eabaec61d26315d6e616821319055d4ea64957125f63a8ca5f96ceaea3028cba88cf299d31cc46745751aea60b3cba88c82aeb3084c8355751814630b41099751016602f49038d5caeaf563c21f575584a6041aba9cc2d01462d8c64180b904265d467da92fb20d506a60d481ecae9f0f5c17b41df8192077aba6d5e52c955d2e4709732ae930f5c215529f8d4a4a7aba3c74d21915d1613183df0765149e3808526ae874c841654e038826380ca975741801a00740aa461f8c3e17b2b9fd5a32bca0552b96cd712e5a320a3d1c3fb0f455cf61bd95f926395cee2028424ae67150cb9990b0a66b4cd4a0f573787f60f4a7a2c3e11e890da6306851706d21452b9ac67d0e9d5cbe33d86ee921f0f844878b40ae27007c00c80e8ae0f0ebc168970705495b5e00e801701d90da622f8544866f0da419b56998c7a1d2a6b4c7351ad120ce419931cac87011c0a751dd8e42155c1704f1da3ba3c7217ac2d305e946f620391bcac7f12ec04a562bab9a1da2b0dc64b0ca21c0aaf8c01d001e0342af7c7390bf60484a96558587ae3c72a84c3db0855536e1ed96989eb70f6c7ad542396821ffca8c52d786f64e5498e452789aa14c4293490f824a243a968c701197522ee30188ba97cb2f9442852a9a31a214478ec4071e3948ae30e8185263147ce06e95f0a2e70364a8844f18c0213c2840c6d32b0d3fc634d86569fc31074b0d4fd18e2e575c3b34f5b880e3d168f988531e3b0df42144dff881a4b42688c677245533f6ae881711bfe37b2631c67504492f968c68b368757104cb7a42ab8c0622ec57342a785560eac1534babaa1247825bac6710d6e191c3a548bb917647825a0c3e10bfa04940e94b178082053a585c63b0e952be608982e0957f0144a114a798ce21d2a487c83305ed22ee46e917526391e4e007801701250dce30183e90f26378a198c049287908ee25d859c843b007c00880d08147) (q (ReplayFast.packedGroup 6 0xc7cb8782250026010c32b84cb0a361a5c70b465d877a175c3c283cb0bca19ec33f97031c2a38642bf84e31832308439c8bf28b473684c0c98310bca175c2bb98190cba168c23b80051bba35947148c11099a010cb0f877b0d12386442e885f252a224ca0d8e2c9c53157c2b08da92c3e38626b2d83d303119762d18d651d9211dc32e84cd000a175c3c285e51b4215dc77d95970efe157c3b88cd31d663bfc18798149acb197423b87870bbe17943bd87751b4236a4788825123d63a8232ecda10b46175c2f285770cba3b2477d8d651c271dfc7594d658abe19a423b80050bbe1e142f2961f1c264afc43287ed30821674714858726f21ccc6b258418086506a32ec5e50bae15dc02180050d1219743bd8ed13082224c716941b30796106002886d24264afcc1fce192c3e1e0475d4da3864e160c6d158198b46394aafec7870d4e57f2c0acec91c263c1c42f91ad252a606434286a70d3e3a6477c80672562160cc0a8768b0331e1c3b287670b060d249588e98b02b0c9c3808234ae1f305c608873917e1587e021830f03621e4c0aa4da18cfe3682a34c3cd1d914ade74c8755078a0f2c759835b049a0cbc6024e258f124ada522c04d28d122460fe87b08b47389433a84430bae1e142f2971f253a1adc99786850d32168c6d085772c3e1b0452288911daa3c44752855f1e16080c6b5970f10bd291633286631da1224636085df08ee179434c859b0d0a110c2c2934b148a21c43ab8890ac3f3c143b890bea577093495d45a3800a3b347818f0d006219949a5886d2426168c95f8f092912385a712ce252bef131435e4e258cea38946d486b70d321dc46d64e258cea36863c38785291234b43a44b6b8f121e143774005a8b20012287c5e90bae5c7cb188516893b1e143d8438d8bd2175c28881bd0a1d00167298005071a392424e8d84871b0014021838d18c62afc5b598151db52dae002838d157e010c6318b6b0922394a5b5d8151d9122e63579252871b001445c838d28b23b6a1c6c38d00d60014712806d1d2601a46f585df078a0f2c6d081ff06ca093c196835901ba2daa45cc49911713686002848b0bae1794c0a981928ea0274b0f48b9a8b2394a1c6c0430916025a002c48b071a440c00246af8bd2175c0f497ed0a290e362588ff1307e3b242ef844b0412175c3c485e907a21a0494f8eff2f763a6455f838d0ee23bea1c6c2e329120c447098eb3034609341c643cd8eee1dbc7558cf51da100167f88d9f0d5e3fc46cf80050956366a002c3cd307e364cc0885df089608242eb87890bd20f44340929f1b5a5eec6c5848b0d0a3fc46cf9841117246b435880052bed0f36104983f1b261a04bdd8d8b040660443508da50bbe112c2eb87890bd20f4494f8dad0d0a122c0288ff11b3e12ac6cd83cd3082368445e86c1111e1c446d494770eee363ac20d8110d42369492984e11d8e09cc1e6935b1b4160fe2528ff1094e367c24591029fe3082433a8ff0b07b1e04c1dc77b1d7560e67598eab1d764dd47045837806243a2bddc7890f0e112cbdd476d86320a5a1abc7870d4e0d5c3b6583588961e242f483d10bbe175c10487751d4a4a7c33f877b1d4156563c39594b06733d46d458318ef63b4299dc65f09524ceac17c77b1dc533d63c3878519e94ca63e9929526524ac267ac31119e960b63c387650ece160c193936ba6d64ac27f8c7890f0e112c7f8582b89c260a6024828d25b5609e3c485e907a2177c2eb8ed51d86112c94f5381a7024ceac12c7870f0a1d22c11c51b1e1160863c08e3cac070144b01581fae3e3b72422c777217d207e2749296871b4aec40f8845065e1e141c684230f663c02b8fc7890f0a5c7ac0ec78925655c7e147971ea8ff12a4a3f581ba4263c2a64bc759192d277e3ac89deb033126475658179de61ddc7574f159d7e1ddc78a58158932129476158138c761d92c08c7890f0e082422486810cad603e331855f09c61152c06c77d1e09602e344868b1d2560263c087751d79197632f865d1da1601ea3a853d290557ae1f895eaafb71814bed50db80da436ac02c67d2325600e1f781dcb00319d41478220afff0c3c97d4d818d163602bfecc7504ae094482d57fb880a49dabbac0dd0a6a5dd2bfcc3712b7d5fde30d841903f55fd61d0835caad300c4332845a88bb19b422e433186220cc26c8c2471b2149ce035804124e53cbe0d381a51e5d3d8eab4824d048e3d8abf9c4d90a295fc619391ad26595fbe0348094afdb0a347635631851a58c2bf5c58325631a54958506da0ba41b41248f46afd300f410c57e7880e5674bce5779aef25542badd75b19e55f963028576afc731ec36c8d54afc31864a9352998c1a15da22ed29908b95f7e02093e2adff005cb7f57dd87d65ecc21f57db8aee176c31755eb8f5e1e828c9c6052325517e1f983c728bd4e16af586ef0f124e125f2cbe50859547e16b83912a3d5f6623b8524afaf18843dc57d58d361202be9c3d706fa5562be8c6e70e821e92be7c7b90f455f361f081d2af9701cc938566d87f659b20e8c60103a156c630895b09bbb01746ee41f1881607c2be4c3ef15495a1e0999686af8f181474a57c58ce24cbaaf3c3e12bcd0b9e01c82e690630944418535580e24d52aaec3df2ab955ee206957a8b17104c2c5539980ca4e62a19c3db28655f0e18e93d10635) (ReplayFast.packedGroup 6 0x3a6477f93a71d65143e2af87850e4e355a0ffc2c10b461bec28781ff1db619746cf41ff8cea3fc46cb84c5115e07fc770450f8df61c3416080050eee3b0c76d84410cca19d4287946b19ea38347718f0710be1adc34286970d321a747708ee71d261b0438882030f7d143e1608ead0a1e1a643bc8ee68a1f0b0475686750e1a1e243c382090cae1ef433a82c11d86143ca00898909d237023dec675058209347499359280237ac07a8dc08eef1bec7f88e528e531e143de46fb85821bec3948ec3303a3b32394c6fb0b461ca43bb4b8d80d637a23bbc789183219749598da48e531bec16087291dc200c416080050f123894749980b171a3ab43bb8ee70d3e1c1414d81a723b12e361608cf5305d1ca637d872919ea60743bd8f088fa3094402d8d808e531becc0e87811d711bee2d186fb18322e34343870d0e5230449098c210e1a196c1608005041235fc12c86b3116622dc8d683610fa23b4433f97bb304e4aec74747d18cb6001440f8005006223242708259034e217499e947f00ae1f446e698291bf11f46104867f29121f426bfceab1d762174a448e089843168c3868c190df62e343948c1124261df47858eaa98231a1c32d8005041222d4359938f04b23a2cbdd867f30751ca63c08d8e8df730645c6870d0cb6001461088b51166484c8d68cf518221bec6c98da9103e3c1c6bb87291afd1bee67a92130e1a196c00286fb25d63a3c750881f1e0e36e47038729851a5ffa37dc70d0df6484c6d986870d82196c0028dbd0406094402d8233064e1ca26dece8f1bc2207c03a92dd1b7136ce32d8005079e0f1414d82c31b8a3a3c40f80311b7260ac4644da185363712394d2130e1a196c002877519ea565476a8f11088255a439488aa984333d438680050eea1dec6d48f11271e57f47504c19858239225c6c2c10cba2e343c08eac971b0b0404e982e83ff010c37d8005079e177c1e290db2d16025c7498deb058601ac15181ff01ba2e32608c5df0bca1aa49b7807b24220d242cf92248fa35eec703470d8582607c7f886912e3e3bd2348d71f0ef63684782465d8976440a1e6c3cd304d168e1608ed71fe23bb42d182c11dae3fc4776844b0f1217a41e885df0bae082433f929f19ea605a2d1c77b1de10c3e907881e85830b042d18e4e85831e2432e92bd05820c3c27184e50b460e346b28dc9305214746f8430f8b460e3423b8005061d197628d85a305820e3432e8ef90cea35947818665000a50046e5881f10be4a5433a94011b9617a42ef85d70bca1a4407b8df28d2319d400293591d3a019c34893451e191976160851b0b460e346b28f0309c611dc00286ad061f131c69f42c18b460e343c4878505823b2433a87d10b463b1432e82c11d9219d42d18ec5071a1e243c382090d2e195c1878dbf09ce28aa187c2c12c623b22160c5a31d8a0c3c2ef83c50a3614747668de705823a3c12782511d56364c02188b12e965892265c70d1d990c3e1878c111b7e06f476584cb1c1601342d1838d051a383c70a4c11861e132c705804d0b463b141c68e8d1d96139c60f47d18dde3b2a265c5a3061e0e343c4878509965cbc76544cb8b460c3c762838d000a1e142658c17181e1b642738bdf051a36fa265c30f0fa23b2434480050b4611dc2658c110c7619fc60c8ed5184260b47474c219da23b2408d93a70efa60e260cc30f0fa251a2608c7d1061e3b2460883cd1da9304618785a31d8a1e243c382091822195c34f865c9823168c1878ec5071a262427394011b7d1f4618787890f0e082433a87d11daa1a644c986568fa300141878675265e1d6c3ac936b1d1d197628d8ecc861f168c1c6865d18421f4433a830f0236168c6088d2d3049304608d85d70bca15fc778856518491f4632e830f0076046c2d1838d000a175c2f28c110cfe15fc60c86890fa24dd477847d1a1d21f446d94c199dda3bec27185651831304632e85a3071a30447768c2189c6307a608c65d061e00ec2d180052802199434486b3116a484c874881f1b8519762d1838d0f121e1432e972f1ddd19766d0830f023634b42d18477000a197435684c70ac2304232ec30f023634b42d1838d08ee001432e8c210aca30442638d651b7919762728c190aca3c14c1190ef1df50c3e2eb85e50cba52242bb830e9b671a249b64c219e0a06f46e6430f8cba52242d1838d08ee00143c2830f1de236cc70c8dc31842132c70b4c21a9123bc43c28e2918423bba714c67516d538662d181bd1c2a3bba70bcc110e62305a70ac5a3071a11dc002878528020a3433a84cb182e303c36c8bde9b670c3c32e804d0b460e346d98dc3051a383e10f92ff027a03526d9c30f0b460e3432e8d651dde52247788785184313a461087311831207e01b881e9acb1e243c2972e861f19746b284e309ca36cc1874dbd8cea50046e44db3809a19d4a008e8d1b910c3e27284e329120c3c6d99489037a3ad4c068ef49b6736f46e6877d1b8d0c3ea4485a308ee00143c28a45061e19ec7828db32e1d35962d1838d1aca30626d9d61f099535962d1838d1312001460784770f121e1c2ef85e50412131c33a86570d32166c2d48c1a8cbb168c1c68e0f1aca34b432e8c190f0a308467a92a29acb138c2728e15037a36ca32ec5a3071a383c32e87870f0a1d242d18e0f08ee00143c48787077a1e141e582091c32))))) (q (q (q (ReplayFast.packedGroup 6 0x124450e8e52861f34046a5844b143a0c3a6a5c44d089e189c31485ec9a0333d4225848f214d33d651c844b0892125484645118a22112c2248a1d19ea423424c909099eb14442478511143a112c252909c947f112c2248a3f211a125c8484a3f891a128484e4a1d8916286632486410d691ffe3ff8e9693970e44bcb498998425bc2288c511139628fa288c9890a21272e50c83411395159620f81fa86e70b5c1c78e7c86830d043018625143a0dcc2888449113e1fe446a85652392378c8dd9619023602cc39286d32d9e28fa50ec511143a227c3fc88d51bc613a4b0c4a1d8682180c31249178b8a245a1b9c3410c0618942888449113e15941b98a1c984302eca674511868228e4288878b0f6128e661085110892189c3148e431c8247524e5c6030f16190432984491396028ca1192030e9628e446e857d22ea046c8e44c218892423a51ac6490ca61d921a0ca35068130662038428946b14ac505c4490896131c500c6490c821ada4e5c0a313951abe2d68a3486e71fe446a942723910d063578a0b0c0630645028341113e189429583730a5e28022b2c7f911aa47242b291ba98331abc2db8a0a8d5f28645028731143228143c586410ca611248dd88dd22ea47243a486ae943311242278605143215e4608c725023659ea50cc449089e5f924c4c55f0ac259ea288c44921310dce2268449089e18342bb964f0a221c9436980b306e50d0646a87f9089246ec8e487250236158c2be8a0486770d0419d48bf8c76191437948b980da4dea455c6610d6522463a2951e908b0fbc742481faa2658aa3dec6770f2a4b923bbc04523651c36332881e8df71bec815858921491bee2c38585206d1b6e357900d0abe404a357c5630ac24252348d0af0ef241fa287c5792a6e15ea187c30f2152126484d430f8956125484e42c1985a1ac46a54211807a116a0ffc6092bd50016160800503fe604455f830f1d5e0c44778877b0ee20842187c7790f02084677986991dd900160ff8abf04220c443578005093a1af4348400583fe084455f83112912604400284c1097e12cc18781ff097e1abc24e850e8d5f00140ff8abf0422522418886af24a612cc25f84c130220c3c3c08e52861f38247598d8f1d5a60243538e8b0a32094418746af8bbe175c356c1fd0c5d1a4675f850f8f023c02108c1ff04221a0452285d70bca15ecc039475097e394c3c2877b0f623c4a108c1ff042251d425f84e7b07a139a108c1ff042212fc287983b1d65143e0ff8211097e60f428745a39b5a16146cb450f8efe3bea108c1ff157e0ef41e5831f028a0014929821109ce143cc04809b000a168c12c81a71505168e0ff98110d4e00146c5824f1829143e3c288911d7d08460ff8abf077a0f2c18f81450422026cc088685000a3fc434b86990d3a143c6c78ead1d6a3ae475e8e8b08861b049a5820310da3aec33187111155143e1e583c50d321a741ad85a30a1e30522d1c5df0bca166c6c58dad1b2e0cbc2c28d008a1f1a7434c824d0ef23a92273ce131df5132e25b93ce871b1de477f42c1871a139c16081ff0d0211243c485e907a2177c2eb820903d23b7475a8ff1253e132a273c2c103fe60440f4838d09ce146c78144e79d6a1a5c34f84cb908a3bd21c6c1ff0a561abc1c69482861f1f4cbf8932885830c3c29581ff302222e416084c31fe21a5c1e6cd970a363692160c52b0bbe175c31681ff0a561abca41838d079a60443c287b105821a7c78a8f00879b07fc29586af290622e4187868108921e242f483d10bbe175c104929f096e0e34c048d9e861f07fc29586af29060e3445c830f30221a0422485df0bae08241e68ff10d2e18b416043cd80fe1e242f483d10bbe175c26797bb253e4adc77f430f8a56177c2eb862d03fe5fb40ff85d70bd201fc29586ad0da61e1428a9483071a1ec4b71830e871b07fc34080510bae1794b10430f983e139c6e942c18f0a1ec4787851b1dd107fe0ff852b058201fc60c8ff1061e134491e430f861e30647f882c103fe14ac1c680f901f637bcc148dc6861f1c3416081ff0a560e3400287890cb60c3c7478251271e1f44459829b235a0f342738dbf280260a431d8de725d6132a1e6cc191fe20b0403f81ff0a560e3400284d1181d0c3e0ff870d18320b040029837242622d49c7983485830c3c1608ff11b2e529c1398ec30cea07fc295838d000a08246b294011dba370433284e3103e218c45e87890f0e4d6c77086971456195a187c2c11c920c3c348830f03fe14ac1c68d651de90c3e18783cd1ca6390c72d81ff09c608243c3878908961a8432b867f0a1d0f36187844b0f121e1c1048d9f1b4a1a8432b867f0ef636a2187c1ff0d820c3c6cf8d930cb61a1c27183cd1aee4ce498b885f10c622f436d851f1af6168c6c5865d856a512a2d1cd930882080c12787bf1b1e1c9cc1943cd83fe14ac1c698290a3e35ea187c30f079a19fcc1883cd0cfe07fc271830f0a1f07fc295838d0bca175c2bb8d550abe1584c1f43cd861e010c111828d058208241e68043044609cc2ef844b0412175c3c485e907a24a7c32d81ff09c64d6c45f8867262e1dd46e8430f808607fc36080051d921994271850f04465004139830f1b8d143e33f8efb03fe3b24271866508821b04295838d000a175c2f285770abe603c50c885f0a1e1efc347868d0efe) (ReplayFast.packedGroup 6 0x232525c661282a1f5250ec05b0cc2094c017881d104220441b0821707060232509c29525b5282e922864509bd28263d882aa940b01bc9dc4a01809a50924fdd38b292922ae34a928b1155279e022846e86bb4fcc1ae823c93bf00bc02c808c9393001471a4357800a160c2c285871d060d5c710497b8f0e177c2f291eb301125d608681ab008236ba4b7d4cd0b39250e4a18917304125963c385d70f0a17943a5874d0cfa15e24aec74d25c615e24a5ccf718961b6467149438d7a394a490c24b005e3714042829b24c9245e3948e6c8d5f1c0465c464f8f0e1a643b2457fab2e546c66d4511880a0f6c2fb965b03a9113e0f285790af6012c33e84fd08e109fe109827e8897409c7a38197201511262248a8106fa29f2224c38307122fba1a0d5752e6a1e92187c00f2619004e1878a570a22004c48b844b0892113c2bf8a1d12ca16dc4a58a050fee4ccc1a0979b1b82046c8b843418afe113c1878a57122e11249998145143a36fc1a04641aa16462c93e457f8afe0c3c2d68a568aff0c3c52b844f0b822822227c013061e295c227918911d6554432085ad1495113e2bf96d3061e295c2f885f70a22245c224844f12de56c449046418026245c22587550b42056c0bc864122de462447589e68c8314443ad895c8aff0c3c52b80130a22282c2958625113a46348c2864f00260c3c52b8a0b0a56189444e91852aa2229c42d918d122e1124227857f22de1abc2c495b112861de4324457f8a221d644ba451192f614442bf89170896113c2d68dc3128515fe2bf86408a2319040e3801307b614442d689df0f0a183c6ab8dbf23aa1d1408d861d13923c748b849df922e112c2278dc314a126ee1ed97f88ca710740b8839128b519061878a57122e37ac357457fa7fe245c320865303c237842bf4917922e25ee1878a568faf0f5c3eb494ba31a46148b78dad2aa11f5e1bd84288c9f112caa887550b42056c8b7897a8c930f6c60c4013802627ea120c2530fad03ce2eb85df0c6100967ef90ad0a42426a009c30f14ae004c48b4021882a280200dc38f22c5004e4a582c50026192400d82410042009421e8e28804b192432786530c8228bc35b8a5d24bd00863aa8e9f1bde277a009c0f312960b14012801b002600849e040f381e626ec32486531d3e1d924ddc94b058a2974a88897a81e7252c16280f31375264e83b90c305463f9a079c99301e637bc67a907681e7252c16280f294030e3ca2d40a1810e02824a5c01b1296004c0498a131402580471d4e5fad6e092412b91189b6736cc8354e4fa5720f4a71dc30f0a893706320865308923702357c5b70d5d37be1c9817106bd26ae2fa86252daa22724a5ca130a560c3c52b894b061e192432086b70ca60fbc4d58def0f6252c4716c7670edd38a6324864f0ca619045178a5d1fd126ae76783ef1426004c01092090c2e569c06985072ed61e924a5ce291296189444f87f92ba626aa714c5f71295279ea6e89e69c4b06bc2d04e1991ba21ec51fc5f5143314d43124a139416286451f8a129433282c50c4e1788221c0406f950081e7006c01080f31c76112c85290c31c2b14847f34e1381ba5bba707d1f724f1285e2038389286515fe224844f027e15fa497c4052e111dbe86590bb0ede43221a0c92f0682285a4efc75b13bd383608f81d09c171014a844a3f947e112c224908f213612448544e098bee0f6cbfd4e0785ae5c8a6fcc879114137cea82889e9be30e3c21f4def8c82194c3a593ff0e9137ae225861d02e65764bd14de983a61fe44298c1891530df439983dd240654b446f83a91151379e8e395f29bc30ff43a54dd387fa07922bfc6110afd374639895409b9b1ee41554dcb85a60daca9c4dc78eb247d473f42358d2608d26e1c61d2efd37062be874b1b7f11242278dbd8c1e15e26dcc2d7071e10541ac4db39eb2092483c4dad82b61d542d04da9acca41b26d2c5390c49365e2f0862e8b171354298858a9af7135c6c44cf58456279a187ca01061d113630c859a861f2874509830f0892112c263844d089e1e143048cf512f6071c6bd4cf5803600840f380dd01d6376467a4a5d92f6036c4dd430f861e29726c9c6190b39363e20c948c9b171e143d94d818c3635fe305862e9af7186c2f64d79883e5732680c5d1085d2876009801b0916025c224844b1a0228746bbc49b0962129c8a34d65891e12647c0445d807a11726abc449089e46a2680c6410c92122c2258d57091e34026abc6410c92122c224844b1efa126435a8f809a9712947c44d01894a1ad47c44a3588164342515c7b1216124ee39890bc861f1444187860b12950c3e1878a2b0c9e19249648703146a24ea51cc51b218524ee32786490e06112c850851f12763f7251ac51d0a3624ec7f14a2b8896426c3168619146a42bc2c28a4a9277006cb2849358a364292187c935061e284a49ac53d14561e2c288830f126a14f432786410dde24ec2958a390c92112c27486d91356252c305870319ea392472d85210e0226ec08182c50fc227ec42b979c99eb193c32487030896006c226844f0042352c2f690a7218a186c29080eb1fd124ee8608e571a9524d632786410026112401081c51c8224bc49d853d01a224d43778db509d2395249dc1c50bc21904329875312761d2472f430f8896112467a8d011af20c3a680c44b1c92)) (q (ReplayFast.packedGroup 6 0x206c4c7516f81ba247289ec5a9126d41b64e887351481416e39889c09037416c40d4ded882a0fbc8f4481ba0da192c1058655041e44f4aec841d1bda46a440d4ded8416004400c820f041237b289ed06d22fa206c1c982ce903702f400880190126206c1d08415086e44f40438d851b0647a289ec0b3227a481c481506d80220064836895322fa3c0c04988f7010e36146c191af22de266a8d7c415086e47a2781c3910726265c781899a884b0f5c212506d8416004400c820f0412465c6f6d06d1bda024a8cbc41d2bb2192c1058655041e465c8d4c1710eca0d8a8cbc1c70022006404988f7010e36148f48437059d416e10580110032083c10483652cca024c6f68011003208241059665012e02cc00f905b00220064104820b2cca025c00f824704aa41cc262907101ee03ac7eb505ba0b6093c83184c520c203ac9e1518f88360b0a8bec0b30416004400c8209003e213c8368097098a03aca37516f88460b3a8b1c9810172248a89ec8ef017223da19bc2d3066d43463a29434a0571de43b8913ca01b150c2a284bf0a2d3fc6310948715b5041608295c50c493c766b28f7c9e2b1fdc0e84f13802a002c0684e4f8832186cb7297f71dbe071c3c283f11d6e1ebc21f934f1c9d3c460b1836b0eba102c8df4f0fac2e07b2786c60508be487c2f185789e1305148c94f0585ae0e4418f4ef18c0202eca194ee18b5e07f268cc5fb0f893166202918e8a53107c94243b1876233fc2de8d150a522eb477897748a5331647708529114e216c1d8979d19fd14a62de8d1518b228642fa85291a313bd6a0f85352d3d3b362f985392ff531661d88cff1d9a31641ec85bd1a2a14d420392771de317d42f88d191a1e0ff40f08ef49d9b02cc2de8d15076233fc4708d0b0a8614d42f98a19051a22844538c0520c21f8442d97550859326e086842e9197238416545bd8762182c4658ef10b7a1eca406c41f1d8516f61d88cff11962b0440685bd1ce61864689480d9a160ec467f89e3101a2eb474c841f1d9a326a406c4d50a620ec467f88cb1582101c0e08e031e0a0374a0f8d13198a5444404880d0c324ffc3aa87cb1a1e14946fb84770a8e166a465c3b119fe56a466283d70c16278c1be8f05175a186c31787b31d32107c64d8ec911953c161d88edd19fd3c0e1eb973a9e0337949fb88de9de32b0431786190b66344a3cfc67124310ec67788d150f3e3b3c68785a91a2618641d84ef18f3e3b3c6878ef1175a3be62f88ebbada6200c50c479f95821e7c2e28d148f3f2b043cf8ef1175a1ebc68c8e031a2618642df8d0f27fe153c6628e9b11a6480c2ff85bd1a151e7e75d83ef1df22b0476783951a1e3314602873521921d34aeb95632b4657943cf8677036241ac35b8f5904ae42ea77ccef107de171468a860b296e10bc5d689e301ba3fa496180731d5601a403a907920723d64853815f0112021c9b54ebb9de22eb41f7843f082e326c6028ef92642346475d8cc524fa422c402837f11aa2b04a8c81e11a1d3aee7788bad07de10fc20b8c9b1df2036c9908d1911c2342c60283bf1d7602cc146831b027a2b04b6f927c9d774ffc68794b71a2a14e475d4ef987de5d5a2c5c1c10b153bc64f18ee91de23452774c3ef0c1652d4774842e9de33bc477ac5c515813bce8ca96e51aad3bc61f781e11d3e343c2d38d129ddf101c1c48eedaa5e45f43244ee9afee3aac76f4ee387ba54fc2154ee1a41234626f4c3db1bd13b5e08d87f923913b162bd96090aed16f6560860b0c5a14f4681808911c2316429591a1193616f466283b11dae3b145d64ed78c1618b429e8d03011214ac4f1841f112a4a1442280d919fe0dec9de4ec588265ac22decac127fe16f468743b187623b1456043b19a1e182c31683b11a1614f42dd8d029da303745f243b18c163b5cad48cc5038a18b431784d51da231641ef88db1a321e141fe87af2bca4824ad181e119fe497408d8d0f080e17b41be87350bf2151c213885110a620a441c83b12e9d3b46ad48cc513c633d47688e1719353b467688bad1dba0b1467f4edd87ae4aa4b694ed78a5618b2768c61b11293b3668584072d720e9441a4ecb8e023f2a764d6af10a11f8e3f181069d8b16fc6874ec38c364a1400981fa9d7734542fc8625113a227c8c687f911aa5bc493c9519167231646628ebb175a5f241ca85b915813aee93e94fc9d731fe446a91cf23913ad6017824900b646bc1194eaf8122023c0134eab814a011c0094ea5a32a0ed40f14ea186423b1cb674e9dabf2570274cc6090c360ff421794b52bca4a140fd80a500253a4e08e837b2bf2073a108c66d0ac20842747c07509053a2e36286a10cad3a168578fe701f23d5a004d1c90012378a6eac0dd09aa14c46ea4e3b8c324efa396c669088235d410b872d0dad1a8e35182b7067608fa714c65f0d0e13a4a224e21809655d423a867d0f49386e36380a909bd004e0099196908b004c4224def8026597a6f5c0132b853786009963c9b83004cbbd4dbf80264c92361c0130d8536be00994e68df3004c37c4dad8026592a137c01304dd355e0098e8499eb004c70d4c198026582a5f7c0132bc52a06009922c94fb004caed4a5d802648ba52bc01325812946009927a82b3004c0ac46578026195a013c013004d292e2519670943b1a2c02d8253005e28741198a4b06ee) (q (ReplayFast.packedGroup 6 0xe444a686050a9e05142bc87670c0a49fc71d494d81321ae447789570722256c1b283db0c8619543a489ad1482180c21488530ff2074c08d894d22ee267a4d6c6430caa1d2404c86b911de255c1c8895b06ca0f6c2fe842910a61fe40e9811b129a27448bb89ac93a323bc04c86b912ae0d941c891db12b70ffcae6895a92af0d9432186550e96281483683db12ae290492f83ff080a57344b5495787b6255c4e88b41121e1fe41d4948092af0f6c92f942307fe1014ae68956940b186430294fb232606b4a938e350ea51ae635c86430caa1d2c32586b7118d27a61be8371137927163fc920e8d73026447783db04161ae41da97972b9a256c4f489c512f927a610580990d720ed4bcb95cd12b623bc104893f8c060f6c215893f28392716215885123b259ba4d9c9b301b6259a4d1d05b131723e4b3d494d841e08249bb49458bb2365a49fc72510a63b5c1904931aa1626da481c40707b6083c104860324be3b946f4409991de24c420386550c961d94105820f01320d941be835f06b6056c8c383b5083a1ae44ab89c52a5e462cb8b46b9841e08246524099880e02647768a4c8133101c32a864b0eca0f6c21186430416004410782090c0624fc8ed925f1bd250cc51887250e66046c05989c506420c8c1c883b507e6262c1b189a31d22240c78680990d7124fe1ed9558926323bc203893f0c9221448c28930927f0dc44f489dd126f1d64bf34931aa5e53744ee49258eb623ea48ec607259123be4a683dd124a23bc1c4891d2ab224fa48ec4071262253449288ef07120f7430c89370a9e10a442891851d3624744a2818529965d724a2c94d124a23bc1ee8407071210a4428918529ba249a49bc407124a23bc1c491969263249447785c5128924964a68de7124e0dc4492893f07ba5562492cde7124e0dc44a6840107ba24940ad81731e1e2472492c94d1bce24c44a285f5124a249c78487250e6224dc0a2864b245e15f450281b49e1317d41b884012a8124c64a6864b0c86006432a86191e1217ec2ff928b126e24c43a581450a9e549c54492449e1318646f3892706e22534200864b0c8619544928f090e921d9c98c4f099e12374449b49259bce249c1b8894d080224948e395409bcf25343218655227a24fc0bc9141123a10148d4874b124a0df48e38de7128a5504945c6190bde17ec49b952729f649fe71a9306a353082c107820907225bac1da8ca5863605146524de78bea0f741be8de72405450689e95d9127d44f689e8391235144f62c1864b0c86006432a913d0e9624941be91c7244a44ac2c28765228144f62c1913d0c96082c32a820f0412051418d83b50eca0d6a93dc7530c0a53624cbc997075257ba932d76910a1497eb478428a4b70f6c9ca9448a45f192c32a87670b4148b646a959292b71014200895aa41f47248fac11b23252706af9885110a646343fc89c0a32f24dc8ed894c9383512493f89d8839f02e40e749958bea507247cc99511f2241a4cac995232e27026e9c6171ba520ae38080e3105547663ad89e8a3ab13042be506da0da416e399905aa39f1284a2251c78e6625328dfc9cf0e6629628d7c41907e247a247cc8f9024a23ba10ec6510c860834104821d0dde0a628cbc11d126d461e10580190046083c0c59701031d1ae635c8c749bff181ca904c75affa31d4839824920c50bbe0ad8dfe85db41ac84582ed05dd3c664d39279144d3c0e06d89b69c6b192c00c925a9b83101c4cbd519238e1f5a177c2ef2cf5265608f81211249261629e862a9307004400f80cf0f4608724c0c15b2e2d162e2fc858a92470f8496b48f78a7a18ca47ac0dd2d862cda40dc1c50f0a0ff48f44751a30e041a1bcc48b26790bc63bd8e52858f206c10580110032082400f82f113020de41b282c7019e3e7c7d08249232e3c644a98f0301250b1e40d82f106f20d944c08011041a006400f91bf232e0b1c4a9841b1e0623dc0498087074236146e043799302004400f91cf019e0de471e8ded059d0de6008801f019e034c30a89810416006410496651c6a4ff44cd940b06f2265a178c81b041a083c8ec82f11b6e36d43a88985082a0f4c1f883eb23a91d4640d91af05e23e8c6da8db723b2192c3218655041e108c163841b04de1d44491920f07ee26549e487f910a65e723a8c2091f3e36dc3218011041a006432a801f241237044c1837b05de23d47d895b50ea10bc68ec91af0c96190c1058011041a006432a820f0412007c06781c523ea38f482e8ded058e106c137835b1b8207641fe898320160bc497290869bdb07146f651f5a3b246bc008801f019e034c30a8e35130a0b1c107820b08360d6c0e291f507ea483e1be8982a3eb1d5420d91e90f0a5f9c4ca4e35838a192c321820b0022083c104841507de4fa41ac91e9171a38d471c89431b0a122c50e86b71ca547668d7881b041600441078209003e473c06780d3038a1854167841507de4fa41ac91e9171a599471e51cf841608247cf8fa1048e3e8a8d7c81b239e36dc6da91af059d47564c189950c8619543a587331f61473e008801f019e0b3c8dfc1c50c86082c008820d003219541078209082a0fbc1c9838f07a6024c3c28e351c7236143a582491cc2260c3998994943f03d47ac49039206287c73989eca3535f4c492517d817202cc90489469cab38cc13c8e549037) (ReplayFast.packedGroup 6 0x4d6a502c00528a527b6302955e93d301045c6481b90363a6200dc4150035277630294fa91230fdc44849d98cde2daa4eac6132fa1274633697e8938b19c497249c187622ce227fc4ff1c3526f63729428936712ec9d849af800a39c24d6c0051cf1268e0028e828a1300147434409881214224cfd6e523ad266e3c2969693330ea4b8346f9a8161be219cc4090671262ea9d96ca93070fd46f743c987925b324bec0052af9259e208919e929b0014a284903800a3d7a391c2df0e4507562e289030bee17cc2d6894d03aa2c1c60d8a8526063b3c3a28c091dba2fca212c37d0849257e09f84051ba602cc77a41d58b5a30ac2fb8b0d12062534310895f1ba62a2c9998ecf0a1a07524afc13f151525362f88c24927f0ff48f286ed019a34dca4493b2924f1014b8496d510a124661fe952b2ac5240e2fa8c3091f7154c2bc46b985ba05ac7f940238f0a5cda00cc6550c961d94865820b20f20064011841f0836064c81c83350eb22772349d61b218a10d401287b283ab1ee4ab14025804a24fc0ea881b07fa009429a88fb124d07564a38919041a1e144af8903083e083c0e383d307f60b1c1ea894d0bee1ae434981d50ff2254e44f8a188d2717dc3498535080249da481c94712a62534481851112ed240e4a9894d041a082405980bb017225ac481896692d70f6c2028e09085603dcb2a4953923227da481c95307f6240a4afc919004a257cbe782ca92bf251c4a6891911e227dc4adc5f707b65ec24a6c025127f192c32a86430ca25902498c5352f6124a62fb9176923324a440d84171231249e90486510c86249c990952b0de524a648c8785058a004400f80cf07e2105c8f4864b0c86082c1048e331b6a458c35b8e74923324644bb8919125226dcb8980db086a3fa2494c9192e260fc43c291e90b7a3762117c7e1045d249eab18982924b0d94216490793d210b2117c535045d23fe4a395d3134d1ae649495c913351a4e49380b9133116f6781897688430f846ef402591fe009440d84210b7a107c20d86b907fe253421645bd8032007c0768655004a1a4c325881b083a1d9c3288705041616f44c989b68d2723fc2108913071225dc7818be4884323fc211802507fa206c4928421083e59b4165442191fe00941fe89250d26206c21184212cda0b1a349c0251036106c47f80252b5227a41fe81e110360ffc48383d70d2654f44ec49079c0a26f2349c8ff004a56a432a83fd124a18243d286d32b46482405981e10682206c1ff873507ae56a44f486550c961d9c08d820b0412421c84a90c720ce41d421481b1035a19b434988531eaa40d419a955d1d6923fe47f87af13ed23fe01283fd1d622494498881b11fe107cba148ff926223fc012881b12be241c4989743004924c601283fd10361e14328864b0caa37b448c84170ece1c14b898930924b190c32a95a91ad1241e20d961313a903ae1ed8e92804b241c01287850022083400c820f127e03ac20a83f12b1a0f4c0498d7a81d7006400f80eb2c36256c1068209058e251c1fd82990dda24924adc20b041a463a492c019003e03ac4ad8f93017624944f6495bac36082c4d980bb1f423ebc15189b6927f195432587672c36006400f890701d6082c106893f05860ffc20b89f7128e0f6c215894d90a24634a0f8976927f586c00c801f120e03ac3c2892513ee1ebc1f88931841639ac7f490cb218a41e48f482a308625bb44d74925880e251c1ed842b10a2461449849078c361824483862c9233071c3c291ae920f14ac30d81c7004a18243c2820d041e18bc3d7890712320fec8f283d3128e0ffc4fb83db0856214c3fc9689144d24663d781c7059614a420f80d913ee0b1c3c291e907ee0f54203842b10ae1f84081917d13d238144cc4907838e1e14106820f04121e543cb8299234a0f4a012c6090f0a192c3218011041a0064107801f0166033c4c180d107f61ebc01289070a5607f429e86b5248a35dc76083d307fe27dc08387e1128e215ca8449079306004400f80d1019e1bb43c286090f5e0fec012862d0bba189cbc84025ac36004400f80d10c96083400c8655041e141448385e10c3618641e980eb13ee1d941ff89190032192c9128024923300643259225003e03ac48c8fe71fba16145234919a2de0f6c2158851230a147c3d549078022007c06885050c5916f63ad85bc92071bb414c48fb886a1ee247cc3d71d9923c629c8a2691df49f406d91de8e6f06bc2cf472b8c124b2231cc20b041a083c71b90791c725242186c7370e5618e2185c40723b50266477830b14b20c3404c46b987120dc447d430d8412101c49f409994b21ae404c88ef0c86004401186550e96053c8c9906d13150c2e1b286b9013223bc32180110046195447c88ef01321ae41b283db124a0c2c48c88f1080a57cc8ed925f10a6241c39289c48617101c4778099129a0f6c1b2842910a224943aa861912b6153c74d897d12060c2c186919292b723bc1ed842910a2463492d86b90c86082c00880230caa083c10481510e9225ac1919717076a5aec4e0492591de026435c894d124a0d94203864924b6214c3fc895b0eaa47649158a4092b70d9448193c907e60c2c1869193133d2496aec892492af1c948fa494d86ca23bc203959d0c9123e63a5814f2326268c47c8a410bfa37a235cc09911de192c32a86b912ae)))) (q (q (ReplayFast.packedGroup 6 0x19617390a500963d5c28c84c1215e39e4032906905ce42940258f570a32130485781c320ee4f6c51c40659bce0192173c04b1c6a3d5a025c2e72172140481b804b214a01e492a404b80ca0b9c85c804b20d251ac8448e65009e140481b8a0520ee093408681a70412399c24d83791fce01c475580131f6602b4015808129561f4c2c191ad265a0c9c0c981f50ae251d425f8bf286f30b9c1bc90b88a03019417390b9009641a4a3590891cca140485288d720ee280403989868a03019417390b9009641a4a359089096a4f443bf90c680970b9c85c804b214a12d4a3390770a021f0c92745019fce0b9c6f690b880970b9c85c804b04921402025c2e72172012c280d07726b23f9c1bcc51d1c3642ba1a3d3591cf1012e03282e72172126c1a3802f0ce6013c7328e672c1e1a5481b804b215e231425f893d09ea3ecc23990bf0ae2199c10a8279006a203c75a8195235a0c9c07a91fb1fce0a6c0fa80e8809700bc0254347805e019417390b90ce6013ca268471214a12fc857834720ee0924025d60f206e14747f3807100950d1e17390b926b2368c28542e780ca1f4417390770cba42941bc90af0a3a3f9c039834686f3146424580650a0a140c7d990bf06f241a412b8035032a0674435903686f31404282851908c2117c173907700fe01940278347148a005c03b81b923820542173c5190efa11841bc806505ce291483442e785ce1f4c8d68dc505361f54408837904a200bc0428273219610f4165477d8fa20192173c05b04a21464245807f00ca1df4834802f011a0654173819d206e1f44435c10d009e117c282850123824a0a3bec379040201921bcc519091601948448a1d20d21df41bc8fb3051a57746f4477d80ca1f4c8d693610efa40dc863810d1b565774470960286f300ac1bc434780ca013c732834704b2095c844894d20d10d1e1a3928121850d1e32e90a50d1214642458065009e39943c09089129a41a41a39037033a224c43589de868f082c032804f021a3bf41a3823d1b5a38523e8cdab1b2d197628c84b3215e03e432e8fe68d473aac7d9451980ca4f446cb42e7a15e070c74242198a0a1502100c681148902de3518dfa80cb1f4485c8219211208043e890b9016e429410c90890fe201947ab9015005a398c330825710de41dc02d851905ce1f543e9815b102246b40da821704660b8c193839b087a432a437c7d1217201947ab8257016e429410c9089202a068c2589211036a2a0ca2584b3056a3a123f8c68b0d0e41dc861807b250108663e88781217102de3e890b918361f4485c901500ca3d5c05b8201a0d20144a3b8d96816f0d9402e868908ee068c258802d1cc6198412b808d0faa1f4c8658811252a10f410b960511260b8c37d82e720ee0d1c1cc40658fa242e480a80451c6641a43308e371c6a429434487812112432c741843d10da21bc43987eb10221fc44118065206e06bc9c6839f20ee0c9c125932c80cb00e4100810900ca06642c3937f27320c9c04f839905c608640938273016e07340678fb29d071f4485c8689008a224ca0d90369cf314747f34e75a47a41da71ac045096e38d2738c51f218538de02287d12172122c24c90a51c6b01bc04b4e338fa238cc85c41f381da07ccbd34e33983637be04e8d969ad312cc19248d1a47a4292457c0f91fcd1f463e88fe70ce637bc7ab88d1098622bc6b44e099fce2344852867309863822285cfe70ce6142c25f88af268235a2285cfe7215e14742854e1b8ce612fc704c8af1bf714848614def8fa23f9c6f6c07f01ea3ecc4628e849b473f9c34e807b25e63026852851d215d261e7f3963101ea3eca3e8d0150fa2002c034807500e63d5c8529077005a1f0c834943118c6302424d883110d64ac23e8c7d120d209dc7ab96311f66261c5f9c0fb215d261e25f86bc9063399499e9089288e25f23e8d0150fa24d6483b47d18fa24294a2a804b215d1f4613b8f570072012c85788c51f66068c24d824900b6023401a87d3217e499c006893c8f8709dc7ab8249005e01c403a90372c1e4292285d2552149012e0e190b9009612d485281c3217219cc28d929d2185012e0e190b904ee3d5c12484ad005e016c3398e651cce261c07d8fb300960294285847308e2009c27e85530bda1f0c8f690a524ce1f4c5f9808c84ef01a4a0641c39b463ecc0e18f57095601a4025824b0d16198435988b3288637ec85241c39b463ecc05281c3217e092c33080d91cc600bc257938f0fa222d4459829b102246b4042821704ee09d4418851b214a01d496e4da39b4603ec7ab4da39b46429428d90c3057a1e048449403219537a63be90c69b4701140348dfa92eb1a540338975103a21b41198da325610c566f3877b218e46d4a648315060a4224a3c82591ead379ea448d978ef6431a6b2c7810ef6432c84490c7087a0274834824b20ee4f6c8618d651fce35ec25d851f215d35ee21e8d651fce4f6c6b4d0c30a4242926b2c2b5059934de3c0877b21964224863843d013a0b3c166906904e60ad4652d2e71aea41dc2d4880f252a4ac260dc7812111302603880750df52fce0d1819d202a3aac81b44ef8db213ba5c6c53d2c9d2dae1fe97aa8f3b19c4337879c96730e4c3b44a8580624e02526c031094e5272523c4a7293d2906007800b031d28060028a009463126c6b2465b8cb6) (q (ReplayFast.packedGroup 6 0x398c01a90af013e4ac4071881d23f60a6c16481971af9038e01e865f242620444648da7010a13542fc854908b21f942e7409f807a092c43688731022208c04291a123f500d60259097007a000485c824b115500060008f5701c6405401a81b1013600047ab80e3202a010401a81b111623f9c26284bd181100d60719015013e41a4a2c80011eae00d483b804b212e422412380e9097a42946c88975206d03a604f9069006a41dc844824701c64054a2c80011eae49cc5fe903681c700d483b809f20d25164025909701c64224123942a81c700d483b809f20d251640008f570096425c108885f252a1af426284bd215e429428e92b11fce160c37d851b00d206bc861941b0f264e7c0c582bd001a0d0c0fa957e813f00047ab809f01c61a5c86180011eae504449a40e38cea1ada04fd5f7215d00060259097094e00d483b804b212e000404f901501c6523c83440e380b619b412489fa813f000404f9089006a41dca3590692936038c87790be81c7092402590970cda016c0188e651cce431c2af8f0b149a4b9c42f8869032a06741398279235a1f1c81b8fb3042e043402382e3029e055416481d903b60a6c15d82b10aee08b41e98551064e5282000c09f211200d483b805b0096425c07190bf000203a4a3586430ce241a486382490abe3c2c52692e710be067413c91ad206e3ecc75581c281d3430c07190bf0d82012c84b8665006a41dc347809f2112016c01882030882398c000946b20d2092407490c70abe3c2c52692e710be21a40ce91ad0f7e1f1c11882330e26085c1509745107e0cda074c03520ee027c844800128d641a412480e3217e012c84b866500b62a5c1898a790e9e156c2b98a85032a0e8421e95868003027c84490c301c642fc360804b212e199401a90770d1e016c1018441202a27eca4a824910be218c83487bf117a58c43878fb309d200048638311236a29e4139878b0dbd000601a90770096425c07190bf0cca4054a4a805b13f6092483496311f6621a43ec84e910ca1fb443188bd21861c942be8001297209cc9ad4001ac623ecc01a90770096425c01881a301ea3f9c2b0809f21120b8c418800081c7027c844803520ee012c84b80e3049241a4a3581bd30020a3c80a8fb305c60c442b081a3218e15f478388650fda000600080b915260e5416740e3813e422401a907700b6012c84b80e320d251ac80a89fb0cd2431c188980081c700d483b90c30d1e027c844805b0096425c0188e651cce19b44fd901501c642bc07d8fb301ea3f9ca2a934f214a583c81b81ad021609cc949880f252a03a2085c07105920b3c14d82b9086e08c41e98821257221c4bf540fb852a011c167850705924b6c20b963301a5038e01a907700b6012c84b866d13f6405434780fb1f660a540d0962f0591027e01a90770096425c01880e3013e20841b0933c81c7038c834804b212e122c24990a50d3658b204fc03520ee012c84b803110c2027a074d2b10b064d5204fc0e320d2012c84b8031013e4294074903700f2494478590af218e042c33290bf30020c6480a84572c6213947d9410b8096425c94b92bf09c6139480a90bf0eda3eca074c0e320d200d483b824d00b6012c84b832d287e08b4347829b21861c1c85f870d2c623eca070c07103e603a204fc03520ee0934996832923f60a6c45180e320d2027c85f8707057d027e02d804b212e00c410186652ad24a5c04f87d52679027e81b82090096425c2208e6308a64afc80a810b009a1f0404f80e100263f9a071c03520ee093402d804b212e00c4731866d01c6090480a819b0faa1f4c9098811235a4a549468da71aea085ca3085f905ca0bac0d090af04ee515485291fb265a4ac4131832b0a9213544254277a18e19c4139804b212e4a342708da7252a46b401a90770cda080c2208e631fce070c99f90bf0e1a09d436a8fb32e624944852869523f64ac43df829f0a92213438a410b8a9a042c6fb41c3a0ee430c4c994568343012c84b928d09c203ec5258fb3217e011c50988ae833700d483b804b212e038c018933c832f205c433940f2519038e02584a7212d00d60259097006a40540718f57033641a49ac8fe700ae065c84494590481065e0cd9069032e038c7ab8035202a4cac0e197c5206e219486381090fda04aa0cdc0e31eae4d644c3419781c63d5c01a90150342065c844932b206d038e9ac8fe700da038c9b890a481c71484032d3db218500d603280e30d3a012c84b82771eae00d425c90a50df60174995966321120c0c523926f218d00d613b8f570096425c07185831d4e4294249869d2c2242fc1058e650df64cac03b9663211228040cd8303034e41a47f380350d4509de0718583098a4f3493986fa81c7038c03282771eae131445c42778096425c99590370386219444697c5218e129c0ce855f0b9218848659471087a1eec8f285428387012c84b97c51e16431a032d0af00ca5f2ca25827680cb019485782b71ce1038e07186bc83370b9c46840e38386038c85284b926b23a12071c1c31eae422434e8477068e5f2c9389663047e3f9c81b95cb033606e42d08aa301c629da1a3d35905ce3f9a181ce651cce094c834804d2862318c159830323950b9e29082b7218509de73c90a483875f7c26284bd215e0d1c8524065a6b23f9a025c0652172012c7ab82771c11) (ReplayFast.packedGroup 6 0x244c7808a3a803300940308a53002227dc00f82cb058e278c4fb84010132071452c87b31cda0dc48ed91e9147655b400c401f81321944321865504120fd41fc89cf237e1d2c37882c7134e397483390bd13c609d4483840100b1004601286430022195400f807307d60fbc1f691bf0e96251c06789a701723ec2039c0250ca2192c3218655010a071c1e1808d058a28bc2de8072811b071432886430022082400f86f1019e269c72a8db4810b082c04291e9139238e40468e3d048e263a046c43d1cd90216328864b0c86082c32a8431082a106420b869313c628bc4bb85bd136e070493e8fd71fb20a742044061804a1944321820b010a27dc0468061038a0fbc47086f1058e269c4f18639016e47a421a84310832422cb768977065a4c2a05bc40d139235cc7368e5704ea10f471e832f06524b4a030c08513ee009452c85f5041608341078209128e02dc07182c5131e26dc07480b305321b4c20886390f2208ac46989e3231a461420a927d0f5225dc3aa806106b503a66f1822f0ff9038e4a38011003e033c4d380b91b6a36dc8f484351f6902de4a381bf010a27dc01286510c86082c0088209003e10dc1f583ed139e1bc406782c7134e23fc4f180b90fee0b4c7d68f9f1f463e8413a832b108d02364788643004a19443778a590bea0834104808d07de18e4312889f114223543f08f19058a0a644db80b3020610441518fca811b289c52c89470ffe269c1f6821c810b009452c85f51261020643d8a1880c310f403040739bb2376c8f44061841600440e391e90bbe3aa428481fb0492506c6d8405985a64a6a02bcfe9143e3ed2025cec7009a15f201bd36f2f7100d630987a480630d4c1a683d28003000485c804b212e129400080310096018426680348063000485c87f10096425c0308f57006200dc00090b900ae2074410921306c24cec3c085bf211201640464057800242e401b80611eae1dec86380571fce01d403980851f6602040ca81a7033a068c8449037202a01641899211021a41dc6e2823305360c9c07680ef24c600340fa859302aa4d1c97b408580c23d5c00090b9254e4b746d0907680e7012c84b80370002021485c4057800242e401b804b212e01847ab877b218e01cc99d855b00ae02161b080e280af01847ab8037000242e4025909700ae4c5480a80f528fe3ecc0ca81a7033a011c8449323206d01ce0308f57006e000485c804b212e015c98a90150ef6431c43487d90f8e03d4a3f8fb3034e06740239089206e432ca3b9211087a41a4490907680cb34040fd4061806e012c84b80012172197c03090bf00e642bc27180650d66473c99c88b5007600f47d99213202a41a414684552bba157c8634065800242e4345868700ca41da039c037006a000485c804b212e12ec85287810ef6422486390cb087a0274167906904e635ec65240619cee41a403090c3000242e46cb86c50096425c01b867721961e5490086ef04e613844b840618096425c73b9069006e000485c868700c242bc99c8fb32812147c7f34061806e00d400090b90096425c25d90a51a6e385201bc061217e00dc0428f56806f01cc83b800121723994733825904ae422401b9068810b00d40008d65217101ce00090b904a2092c7ab8e7720d1018601a80012172018483b825100e5018601a800121720184834825700e735947ab406180e6012c84b80012172197c73280612502430c4a680491f661c342748863117a4d6c139831480e7000460d90b880c3000485c8e651cce0054005807300da01ec7f38f57214a0964844944f00c20a1405b4061a89e087c11182fd0c7618f4926823f04e20cea01bc67b051e3a34110800d00160c2417e8243249a1914138833b047900d60259097006a3d5c03090c7006e484c04290bf0e1a3ecc60a80012172096412b9089066241a2042c061218e000485c804b212e00d47ab8031006e484c46484e12676156c02d90ca80c300d47ab804b212e606c01b405b8f2a363201bc0351eae000485c8e651cce207402d825904a2095c844907720d248f4852806121864a0401b8015001654d4a2786cd0675018673285211fce0ad4039939b1299016e40e87d5006a3d5c0259097000242e432f8ddd0ef61e0485290c72112432c3f8843d00b251fc4fd8195033a405481b831324220e6c83b83270465016602d805920ee484481b4037800242e414d82b71b8a41da01ac061000242e401a90770096425c9ed8f6921863ecc01b8e29217e1dec863878121121fa48654061806a41dc00090b9010a41a412a90891172405403090a50d12012c84b885d10be4a544499037035e49d2042c03521b641da030ce75006b00d48348001217201841278def2111018601a906900c239dc85f4061806a41a40309103214901860259097000242e4345865f0d6622d4909870d1f6622cc8d691fb28865b9a01ac00121721a2c0259097049600d445a936c806b00d4852806f0096425c01e80012172092c909881111920214270827301d222cc8d680fb217e22fc03090af262e589c7d94061845226cc1928fe700c2070a07dc0012172092c02590970cbe00f44088217010a484c6d388c90d16080c03f844121d21b5c274872d0a960b543f2871481d3000485c868b00964db484b40e3916e4db204fc64d0de500d60259097007a000485c824b00fe))) (q (ReplayFast.packedGroup 6 0x18ec00584708a1311c44ee44ef875a284427786930c862524ab085c7122913be34983ad0d4613bc203852d0a561a542ff85090dae258a296d309075a14b42ff854d0d86281a2a6c5b30a9a23ca277c6a30d26101c32f95b5246602cc277852d0d2b14ac36a452d875a285498485af149d13be1d684410d2a258c4aa852d09dd1a562ff83ad0882111c22281c10fce212446e887924f213b4296899c8cbf0eb4370865f0d291b8648f894f0382111422385ff0fce2164bce465f8bfe197a36fd6d311e51b5e3518537080e171c2e788f28dab173c4bf46cd880a173a361c5af0b8e2432360d5cf02e64c642a783258b3a1a9419246a38c361a4c1d6940f0ea51a5634a8a1484ef0fe48bc80c1085e031c13b46958c86253a349c6930d2a16ec1d686a3075a186c8db89d7080e11142d48371140e3bc4ae6892d083e4f144d8852b1c2d1a5634983ad1406111429b8e17136a171c2d7841f121257345194693947a1a4c34a46a38b7616fc4804693888a111c34981c10bf220a442883ad0b7616fcac28697920256a44df4693875a1a4a34ac695037e17e4223844510521fdcb4446958bf2111c222891f03821f1432846938b76258a321c5370c8519ee399837d0bfe550205bc327016d199e3b480008b9f03742e7465d808a01bc04a44e5a60e4b8431943ad875a1114272852b0a7a197451486431292199c52d881b083e385c4dc46678c86252430d84451c2e236c4dc89a9083e14a40fd860b07f245e4008842e89cb13944bc84e50cce19ec395897f278a253a33dc67b0cb91a1e23395de8cf71cac1d686670cf62474516467b81761804b4487f910a6285c4dd891b2a2627aa05bc769016d199e1d6878b08464bba32fc1bf0cab101c1ee8447088a20a43e2885111a62394214878f0c731dccaa845bd8ff25bc21d6c65f0caa199c52d83ad037e0fa42de865d0c361d4c51e43ad89ca0eb42ff85fb0cf6247c4b4863912d919ee11f861b0ea624e21d6c447088a0eb441487e711a623ac33d83a30d0d0eb61d683a70cf6234c8c286878c96139448f860b260e54bc4b9467b89ca19ec48f920329ea25649ff896c8cf708fc30d875329ea24e2333c65f0caa13944fe89610cce4f1449546678caa11042238445037e180c41488750cf627bc29886668cf7139448e89608cd3186c30586308ccf02ec276465f93f2195c32ec4e512f11956272852b0a7a195232bc7af0c123a5232ac9f914521104221844512f23b7c32580d90c0202ec276887524361492325c23f1291190e22084452d12180461045cf8886111492081ee8b1f111c22187590b1d139627285cf0f5e104c4fc941f231a21441b689908abf0e243244521a8da13b228cc1c1088e111429044e594b61394321855f0c16108c28c85b31491146630c93070ae614ac28c8a288abf157c4a4464389ca195420283dd0c96067cb3f86428cab157c49581c10ca20d4c2ff89ef0caa380c4f946558a7a038a328c8052da5192e20283891e1d190e1ee95f28abf070422384450c0620a43e287f7100a47240cc97168a03181c4c244e594b6157c27286070a7a4c1c28045678882111c22285fb0e62159a31cc8e10ae6177429e93ff08be53c428fcd1124f514067098a4889cb13942988a2889cb070422384450a3227bc482851f0a02139468c88808a3307042208447088a17fc414887509da02cc4fc94b70a31157e2af85cf8c66110422190a7096642622dec447088a17ec41497048ae7181c91a455f88461eca2a6c1c1088e111441487c511a62394b5587711cfd152e51e813f129114869ec81ec8a3f3b3c28cc5090a17180c2ff89328a130704223844510921f2c280c443088a037429244e58382111c2218445143617fc06e94bb1091124e30e952688b30fac957445781be03745c944558cda129c5424453ad661d14b1a4409a2763e44126911886f30c442e58e1686c317fc6d24353888a111c3e2434787b65ad21a1c3d7023a597219dc6e101f50cde1b8837706d62ab2198c6090f490cbe30d821d03f50cae2fa94d286531e2c17187330e9a421a18ac40707ba17d421487790efe53b4aa84311882214d476543098be63692181c7bb21610bf61fe8e8885d70f64bd842e78b12161482242e58146335a16ac027029e0554060975e858f0fe40f142bf84ce0b0a15cc3bf23dd0ac604d96ac854741142c2904a85430a841518a61024a2b32151c11d02422d1a150cb29155e047c669401180223aaa14fc0111d5d0a760088e8a84ef0044406427180223b0a120c0111de508fe0088ee880270044009423380222112117c011130508860089528843b00446df421180221b0a107c0111b5d083600886f8841700446d642098022266a101c0111aad07d6008960c83e700445f741db80222a020e1c01114f906860088a5c8337004467a4197802222920acc01114a1042e008815881f7004432b40278022009a07ac5d103f503a61eb97b081c7182c98340b78eba000204ccf632216438c1248f7a811b091c88c4085a276442c12590e280e7397cb5b90d704a243ea030c75b000101661c38dd0804b14d4858401f8eb2000200cd4ed2a9100460128a5900220e941ee83e907ce27dc4a389a7058a23844db8835144d00460128a5900c2294c00889f70132182c00f842f023600644708a270bfe22a44e795a927fe) (q (ReplayFast.packedGroup 6 0x1f66b3e91cd031d1f1638486af21891db61ee89308a7714ec50446e18dc2149a29dcae50f8a35bc3b6853b07de1ec4b3b8f590fab021c615453b858a14ea3e9d5c918f11f4645d8cf08f8b171455187c51add0dce5b083731a251f1e45d8cde8f8b17d418847c38a72356a3dbc77d20d50de629a83788edb1db43db8ae31a662f4c0518cef0f831014b3f87d68f6f35bc3db87bf8a6a26aa3dbc5c514ed14464b585108edb1db4504477d887a41723aec75d196d1db6572874b058a1d2c3b68d6f190230ac29a85f50c4a227c45088d50fc249e48c196fb1ab51db61628d6f0a7732045b0920d1eca58ec3ff852b0a761c943698d5b0b72351c9f88d62843f0e3c10f475d8c822f4a3a5cbd50c8232e2396c75b17511cae8d2881a8e2b0b5c713471385ae33f2387c0211f7a006a386c41f0a5207ec0b4820a8dbf182ca5a842f008e0cbe20e832f014a4a1236ad5a300224822363d2cf03ed1946a7594f48c470e2492d45cfab4604bc90495e50b6b07dc06182108a5f14bc38097a889e713cc18a4519914e13be42d9584843f0fac16b8e7d0889012e10f94c90095111e1ee96a282475c5c0918b3682cf1da4030412380061ccc02f88bb23c259ec46e8109024645d40b38de327aa1fba222c80511ca39fcb8b875502b60082221d67928be472a220c4632ba90eb63098514800713bc00185f7088e1114af0895286c31554b2443538d8e48521a0c11d0706474a001c00309dd080e20c861d0daa363a0ecc44f0bd905260ec81490df2004410180750925001e2c4914a800725242da83ad0b6a001c00185b514b60d042f885cf0c460d4c22084432b46482409780c908fe4234282909a86a717045014341800616d452d83410dbe110422195a32412579409783532b9e0294013807521190d4e1b081c106a619421a0c0030b6a296c1fe86170882110c90495a70e1a14641b08dc30aaa0d0484645198382104c28c835302b62394b4985a08e1b568c09795e52412110423f80270192029424195cf06c203747ed46f18d321bbe32a86b68dbf0ff43778e2f0dbe374a064c0c30192009a32ac6710cde2daa321cdf91131170e0f083b52b9916d630880030b6a170c2e085c5142a246c09f9669145a17cc76789fd26064ccc2a78447088a4ffc91989d325c631341be930512fe0704ad695f28b8755842e14137826e568a2e1c5c5122916d62da85c50b5a558448645b58b5a293a1d6c5c50de10d862db896c800f16b40034003875a16b400140078b6e28ca001c5f5088e111400189f306c2001c414889d147d001e90384411c7e14140034361800627cc2fa8441088e110c2228a210a720d8444e889f105221dc7228e3f0b86392c276890d096602cc76792613005000e20384410886190c7228e3f0b86000c51985b5140e12cc003c5351c95000e48684411c7e001c001855b27fe48cc09f89c7134a3a8c6fe8e31132a084c40a45c3888238fc2218e450b8616e45038a330966117c72585391441190e2fa8654875b190c2fa83ad03c24c0c1ea87251c321e3a1d6c5b707591c1e05281b513c200fc01343ad8c8617d43c583ad088e111438389f10f6a0c5473495ac8e0f111c2228e9f12da0704209851910521f140ad88d311ca480c3d494dd13861d5401089da8c87171432141378c3a153c09b81490df24d1c0f9802708fe124a37cc61d0a9e18440e281f9232a3a940f983c527111bc62db89088c87190caec88fd0bea14d4aa686248c8717d4223844511e607043e286428ddf013c9e8954316d51b863e588e92a151b7eaba8b6a8daf18746c784192412568c36ac01103f51b0e2ab817d026a4f92325c53109d9173e1d685cf146e17e451145cf8be217cc50d41f7883e082c0fb458f83424da22a5c7b7055513be1d68a5489070ff430b8e211ba6013c6d584750cf22daa07ac41901ea4fa21d6c6c30b5213bc524854b0906163c1d685cf0b5e280a2e7c3ad1d9e16bc4b18e031201120e24184ef075a24b42d789408b1f120c325854a8907120c4fc83ad0d86163c2e786d70da9173e0df8447088a180c3e285af11ca173a36bc6c30eb213bc1d686d72b1a199a36bc5af0b66240236ac6c3075a16bc50a458f8d861d640df84ef2fee056c2c786030daa393c52d46d58832207c00046c389de29222e7d54912c5163e22384451112163a2b3c7af0f4513be277854b890627e2277c4ef039a182c9f4823f0c32142c08d83ad1422296c4bc85c70382159c2a5891489df173c36186190a1613842778a5b1292110422289888d8714c42e7469789b203ea2e7c619075a28a450886070c5a14ac2e389151d3e25e420985ce8a9b1d5434a450b8c121ebc31744ef8bde18bc24184ef0f5e24ac30089ee89df142c4a786011459120e27784830a9a25e2241c4ef0b8e120c48a44ef875a13bc4ff86c3125a1ab41d68619140e16ccbe986968d870eb427789ff0d862394356861b0c32258c50384052a5d1b3630d86ac8d8706fc1d684ef13fe111c22286ad0c32281c2d997d3016e1f1448085a9137e275c3018a0311222852356c6070d5a18b2351c8d50ff247244ab91ba8d2b186498c469383b6009c23585788cbf1d148f24643900a1b7a2a6c5330d9914b64a185ec89070eb45088533088a186c8db89e51c2e26e420f85292b9a0364524968511064ad2240c4810906) (ReplayFast.packedGroup 6 0x482c50c40b5883e099c1fc886f00ca07dc10582112de64652032c169025e0192001cd6f0006059c17482650b7a105c08180b505b2562c18f42d9887610f416c831f8fb219ea16cc14505b102d618f80b50cf73d94640431f82060fac1ca831e8c83181c313853d0a590c7e18f8725237623748ba91c902360b660dd947905ae0b6218fc64111ba45d48e4811b2a8a0c7c16cc2d9036e06ec334c06b03251906a798d62861b01140dd41d79e264b0a001c10302ce000cbfb82e91dbe0394108951304ca0fa43018641058a344c64094dd017223943fc88d503ae53ccbe0811b1ac61c9418646418c8216f60b382c505d30ba43a545b581aa110e3348fb485d3059c001810308323b7ca89881f1972344c3ad958918560dd4115911d087a4422132c0030206059c1328b611d9e56a4a7188e1016a046c6788d63190230ac1f195b929e909965b0800302ce099408182e90c1656a41f78443058a5852221cecf0e9a02d4162867b01ba1bd48029001087a252c61583811fe90996001816705d22d84132810285d308fc5b042659d9e56a43a695a91d9e02d407788350e121abc80141678006040c0b38d3507ba09941748407107d0ba6174860307ba071c30d841f2a2646540fd881f080e03941088001283a45dc771842b0e4a1b4c42987f92f424724059811b061a02d442684430f6639b2186c46b0af90ba630184070b6a536ca0e917710da1c94639814507e6111c7828d0684cb34d4081800302ce09941748407061a21cc57b430d91c20c32174c3dd0c36107ca89919503f6101c072821103be220a132c265080e16f4ad4884b24660ba405a941c91075a8459a487381ba5954bce467b978e236c5c146419902236c6ad45bdad022bda132cd5b2a26236c1328401166a09dc62a426596c256a413b8265188d059e001810302ce5e74428918d230a16f441a8b372a162e3a2ded5130ed20004a8587ce8b6b180ca6d941d0e623542174c5fb0bfe35420b3cca30006040c320951302ce33ea132c67b18e502d6399873119cd000e2de887300065a045e9400390e616f44418103080e290c1ee829b01465e74677885110a646143fc88d50f56546437f86fd1ac216d45af81bf0c0645dc6f191c9237602d4174800304ca211a2dad23303c256d463f83b7119e5a1c6ac81df0b69220e43985bd2d7e32da439c4f30b7921be1fc97508fa31f449ad486d9eb6337a3e2c3ef236e1f14ae8486b8192481a431d1f72a3116f62de8d351ada0b1443585350bea040c4318a1916c2572444f83e90ff223543c787910b6e480c6f191c90e4a1b4c3e98c470166046c1ca8ea090d7040c76785b71ac521a630a920703be4fa4061812f042207da431c6f50a8642ac6ad86d9190121866f98a1890072864401925690bf17d4312920b24f121363ad8c54906b037406f8b8e901f09647b647d98e6633c2145c28505160f4a3e7c75b192d1f162e896148e232b64b7846698cd202f405d8b148cd331cc05c8b4e8c731f3c93e45bd8f621f1229dc13d036d0dce09d80c73005040e0818d6e864714c406e880e841b036c1c48be48207040c29d83732d7e2a8c2de840706462b5c0e3861b0c722a54b84885310ae1fe446a87e12792299410688950a522acc06c80e52a322b74980858f23622b3a31cc32315ae09cc4708a650c06101c485979d1dc650744288663230a1c42191c3230b7b5a0453b4323919e2a5420386e1154609dc53296891de21fdc400918511be18e48dd410386460dcc081830d880e0c3441a9708861b5e74428918d0fb1040e29d85bd06460c341b9884d0206384442987f927922d82081c61b038e083444a852901b20394bce88570fc2108c08180b30b1e33c46e08d628207040c29587b30cd1213627089a1080e213458a855f10a2214c8c288d52c3246ec33187118f56554437e86ff26b61c443e8484d880e186c0e3820d112a14a462380d901ca0dec4cb87d718f2215c980858f0fc231b405980890a6603fa2dec3230b7a0dca425d79d10a246343ec88cf2da62f1a3ecd6d317050c8e1b9830d0fb2212c4708b6108460c8c3d98e6a8647101c301973d07ba10aca0e88530e4a1fe48e4811b19e20fcc8e682d70645212e1b9840706e60f742158851230a345c68948498f0e49b2422c04d04491f661b987d9080e0f7441fc42b106b21448c687e7a83e2f523ecc53b061a09dc1b98b61080e536c6ad42778c1609da36ec6dd0fa322f43e8430d86e65afc65c400380060c32004c00300111f46001888e8f8f5a44b4445bd9ab6233c640437395ca1f9c69a853b0b7a2d843e387d917aa1f441f596131a260dcc22247d98c361f6498096391ac51f6676f80d901ce5fdc0e384171286351c3e880890fb2396464047c796c214ec3a581c70c36106476f97f72afe02aca9d87090d5e396c22c87d08b7b2d842de8d5b0ffe0b1464045bd96c214ec65c85bd17aa071c30d84191dbe5fdcb3387090d5e55fc72d8faf015654ec05d84590f8d16f693e88050b7a356a3f3c7e71a6a14ec5ea94b7016630ac04388f4906312fc2bb4823833a40e240acb37295e03fa407d1df166d19063208bb4901b131c35293b68fcf14ec11f8d348a970fd436f453b8a761f9c2a547f18c064c723f3cd6f0fce13ce2798a3e8fdb17d41ee97b08fcf14ec69a4323800a0c8a3f2c20b2e49)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20447540c7818e07ca3bec0411ba51d7600e8557298d1c1e3aa96f68d8703042dcc1770fb114be06087d0888f1ba43a742c782ee167403781b4805b00b475d85ef058e0cae05984131de90c7e16e8022862311dc2d0417d87f2174c2ab82c7085e031c0aa405580de58fa016c055005a05f49ff8a7482fb05f447085c514e629b4120c5f3063d05f62e28a6e80ab00b402a95d90c3a23841fc81c50a9e18449ff92cf1d021df41209347085e0b5400983c500ea17b42d2814789be1934322876680ab0c44016817d00aa051c2e288e109e618741959209016603040f981f901b2111c29a95c6888f16dc1848ad4865716dc5704055abb21874310839b065601543da945d15710cae1cd86210f161ed4a2e85b7156105f618895d9005a188419584472bca02d40be444785c60e6c3da908b06f60d9c561432b85c61e2c3da870686230c441fc8611058e05242174311805a2b1a02ad5a324125794b9f8869018202d402a417d85c6187447083112b464824b9f8869018201560be805486235dcc188831f06f232b2188c31f0b720c4454f431f87ae14e4bd8412787825b9452b40b58c3a107c8ca81fb02fa082a02ac0ed03f100e62db8bb2805b02d4437819511c207343108583063e2e8cad3813d12a256043da90170182009c02a8177207204240b287ef0fd6049c016803900763d648359099011e494a18fc3f903c223845dc958510b221ec2db8309178902d605a861d07f20784470844706561b0c3ae831f2ee614ba18fc3f903c218843dc831e8a5f324c2978ce4865757641fc81e111c20b8c195958510a221648c2887b29ba16dc1848d048657576430e83f903c218843dc831f0655111e05a95d907f2078447086210f161ed43f386c30e9a1d7486484470e623302361d5cf02e61b0a3f3c78b05c61c1e39997468d871b0c09e87072b011f660b680268fab05b409781b68f8b009c14f95ae8f87030405885d5058d1df674086f88ebb33243708c8886571bbc3a1832b0b6e34c23a1c5b719951bbe2db8cf8863f071c30b92092ac63ac427f86e92a190a9e38082a72a150b7e2de82c505be18842e780030f461f0c2a187c485bf16f420c86210b9e000c3d187c3006220fc1f88b611ab60c7cac594b105be18922e7c0030b7a1ebc6b685cf006222245b045cf8b7a0b1400185bd0f5e00c46b687af16c21f542fb8625113a461435787ab082232e216fc89d113e46143fc8421111d00c600180310b7a1d0c1f894b111450a5e0ba95552ece0b7c3b285592bae22a45b54031800616f401887431d9e185c8e292050f5e173c451841507261d74af282972b4604bc059877d0fb203243778cef185246ac63f47d982ea5554bb38237078e0b7c3aa93a122e60b0a377c7c30fb2189445087e1020e01fc6158da925fa08e4377477d96e62e0c8d58b9e8ebb173c164409f87a6373ca508b6b0c7e027a3a1c0030c2e16f490283f10eba1df4ac38eb10cee5d5c3a1839d059243f4155872b0c2e07143c282fd2c3a4cfc05394ac8efb1d7400195a30b7a1ebc87e8ae3185231fc1c580a3297e33bc109877c8ebb000c99080030b7a238430b920500621ebc3e182c50fce1d72454c4ff0c3d21a600b800b02a920d693e80db2d851f9e0598bd511de171455147c5906a03bc7fd47c38f8635b214bd5b7052e2daa348d0cd2e222b8a018c5bd0b9e00c4348886905911a462de8003006208fc30b93e90faa173c90282fd2e62150c3e293e70ed2498c34847d58a6a35b2018c5bd0faa4ffc00195e50b9e00c41f889d5044e185c90280c327d2068496782c9041607dcae5806b00ee1da4000839d1b5209923eac0030b7a185c11f93e92bca1f540aa90cd01451f5600186170b7a48149f48419038a0fc43c28017021a043c9f3935f1fed00c62e780030f0a185c2de8419240a07141f882fd2c3a4f9c053898b00620f4c22c833d25fe5d946d48c2a8b9f16f447082c519721b846ad45bd9a6a16f45ea84050fce463442885cf2a122d822e7c5cf1a6a16f45ea80dd11522f92395d5a10c6516f669a85bd0b9e000c20388b719021cac5b080b92d4e5c24689885110ae544c8c287e115ca1eac3ea972a916f071c3c283fb23ca23843928b6107b622dc3a28cf106fa56148de885110a61abc8c28839083e099caa883d305d20b44a89974f023a2b9245bcd632d4e22d4689951315c922d61c495f92891229629e845f09911cae2de85cf0006238439545bd8b9e000c69a8d5b114a2d8405d96890c021fdc8c69185080e285c3f387a90b7a544c17443a98752243a452c8a9114a3b445ea48af883a206a455c41f103522a61be838919e256a457248a590361074451c76905d2000244cd6a924f9224e2db8c78911f537466147d98be217cc6a845cf8b9e35b23e8c0c7004d173e2e78d3516c219ee29a895a8b9f34d420387d119025c2442c887b0612356c33d8851231a000c3ec85cf0fcd1f4633d81c50fb2000c3c280b5127e2f546ad8309113a461473f87d1239a0ba23e8c7d11a692226ae48c809107101c49448738f722462436c71d022a1562426c4052cfd212e2a187b9216120fe2fb85f3169d1f6618f8dcc8fa32f546ad88f919e11bfe37486e301f519ee1bc8cb88b7b2994a6d8ad6863f171457242e98eb6344a16cc3711de109963ad8c0082cf1bfc37e87d08207) (ReplayFast.packedGroup 6 0x363a070c02d0056038474f80ef1d3e203a070c02b109e145c245802d005618e427083ed0c4210646c78535216210fc20c861d038e0fb413996671cda07ecaec958901c20e74a2f897d24b236cca5445178a6a18842a2851692134b8caef488f9232168231cc5350c42150c28bc02b21610d4e49586b6848b105442441d5835e06b402985b8805700b4162802a810708e448d406d8e6a2f42015c02d00da3a7c041802b0c421ec40ea8e9f01de150c28b91e5087a09140dc81b70976023ca4485a127e60232122c54302f205dc0b692210fa2024448e423d83b606ea036c02b010600b4310843d086a18e403680ef273a1874b7295d9047a24743d8406d8a8610d421e8d8f125a1c243d889bd1212512c122835300da4fcc2d04353a3ca16843539367111d0916a2586ed06a60914065846323864d8c8bd49098a86479448e84c512120234005806b2dd650f2496c43d0f6248842a186ed123a130425d84c52db6023414691c32df245ea48ec5430c2647943768da915920a342b7900d26ce4d9231cc02b0c42150c24e802d086a18e407781c70c3a55fc0568f430509242626296370119145e30991e50dda12e425f9367025a4d942d0851702da2422425d5d70d6d0eb62a78dbc850b1714543402b805a188448e80ef0c3a106474f939d2afe599c0fd95d9015a562421e802b109636a4142828f075a1ec2015c5351e9a41fc7d490710056160c0d394ab0ef2426c2cc8000925711f434c85a0923b247401649298ba24c7a31ccd8f03ab18e448f88e103a924962e985d10b3918e629a863883ab17cc0ea8b6e9243133c264867325390a1629c8adb050a59cc685425b8c7e096a48fc5f703aa2baa041c02d0c4210f435e85450a6a020a48ec5351b1e115c7ef491b8ec60d7a48cc5550ecd02562a78907120a025248ac6a526e5244e13480b0921b4b349e887a4920f01140208578920b01ac03795268e4715543914901a47a53341af47238ec21c8a3a1c95d0af51c7e1e987430e3e167a47cc1bb1b561332427c0ef101f115c7f4408d909e023412789f4811b418c1239072810b0214046824f04aa435a204c409101e3dec128910a91e741844798255048e4442479d12f049644023e1cf2f0f863dea046c08d21f522de1f18b2c8323064479681a51e8d221631d922690ff179c3a1484ba0fe3d3412690708c732ddc31c8bec9033072440c47c3834640723ddc06b2bd105f62a7817c8e8717948ee83d28cbf17d42f98cb0862b09a43e142858a7232ba104c00507da0a14a484081896212947bf402dafae0204016889b062a0822016c02d0a3316dc69744ef8c1e4342249c4c7008a133a22ec3f323a10d4e0c3817f0fa10c660a28c028607153c2cd8079263100b601680810606197c18ac4e10a9e156c04082e304e618843dd89072e3a117c84c845d15120c648354303805a020431087b9113622da016c67b041200b431087b90f465e2450c88a710b60c545b242098a6a188442540e98b822d2a040c303005a0204074820906a6124c2fb8a19113e1fe421097cd0236300c75d8bb089272bc44868ebb0c4217ccbe78b3c86a70c0c104854f01d202040e3861d0a6a0d4c2fb8a19113e1fe446a84212f9a579c08d8c03158a370c98284770d4a478469487850c1e17b42bd84d30e7621fc06c88f886a714d430e81c70412153c040802d0c4224343c2860f0bda134cbe78b3d0be6369444e9185243653742238b30841303a40408621041217dc50c889f0ff223545a0890123c25f3c6984209805a02042db8b3e81d30204181802d164e14d42fb8625113a227c8c6918524361fe41a980e9199e1e1430782090a9e071c30e85ed09a6537465f84479fc2061406c97d909250d4e040874284135b4c5cb40e992265bc466440818a6a0c0c0168081041203a42fb851107b6286444f88a70ff2216cb44917113762e6c08d8b9518062e745ac8a6d124a3872104c2092b0a21448c6962915f508263108aef2eea17d42f98b2f2f9e2caa074c5f701d102064ad861d038e0c0c0168621122a111c2a780810f0a0fec30785ed09de370c98286a50f720d4c10444efabb223ca040c54f0c421ed44828dc3260a11dc35287550a323f8406c80810b96149427788848a331d549b9971d16aa0202223c02d122a146431087b9120a111c3d18b4d260a28643aa91ff11391466bc48518922b00b45964913ae3a3044601490d964e24345a245198a322862486ce192b250c0e29a862106061ee4486490f8bea17dc5a2490d8f4614fc858490b8bee17c459f490981961f42223c3fb0ba615543d0844724290c960b9861d064a4c12483c535060718842a28302920b57641cd88c52115240621097cd024a348a47fc467099923f602292cc91f33f843b348f583925c2a479c39b118a5a523e8c7d1018a009a478c4052e9123be03892368dc71b8ca3d8b6a919302b426f48c591920cde19b88c491bb16dc65048c9866e232246bc18702fe009a468c47f099922de29a88b691930e241be8aaa918b2aec1c18cbe91734bc46678731199522de3dd952486ef0ddc5fd48a98ba650e2451c63b0d3211d426648a185ae0d8a372c6eb0dca03ea447c19709991f463e880269113318c55f84cc901f203c204483f8b6e32ca063c0c1018d1f9e826819d1ef51f6650585ec8fa3295c9e54081aaa2)) (q (ReplayFast.packedGroup 6 0x17c45ad405f992226fc4f189e500be20fc7678539187507be00481ee8a731e2c59187ff0b8214e43b6c5ad000514e665783191955017e4f285f50eda278c4f285ad0b8223744f58c9d0632327c16f853910bd002602f800903a527964f285ad197127ae2d68ca293cb32f44f184ef107d1e461c881790ec60d7c35485a08b6b16b42da47138bea17c465a435d86ba36e2229c45306f2279464887130f2200ac4dd479193d6327c29c8c35241a1e4458f49eb93d61c4e20c8e9f072a1c4c3e749eba8162c7cae489bf186927961bc89e38b8a2a9a4efc6471615276e6258ce324f233da4ebc72105c1274e05d80b91885273e8d08c3e938f5b749f34847a86236a23c8d40b07ea0784ac088472b9e34aa101c52303c718549f4820303c51b7646a87f907d2378c8e487910166046c3698ea08cc7198c36e47cf8ed21f3c000465f8b8a298a309c6130cbd270e3b4888385d200023c6c5ad0b6e2d5a174c75905d1197e3a296b30a9e13ec90e445386f2114c203865f2e1226fc619465f86f2114c2118851230a554caa894dd0b6e16f43aa8c8724563232229c3790cbe26fc22995a70f1a19ec587478d910614d4b5382eb163a17c44488b2088a7271c3c689c30b8a14d4b5382eb153a17c42298aa0938f220c4e1c5c5151d197e1bc865f137f16b416f478d8b8a297a32fc9bf1106270c4e3940b0cbe1e324e3c4f30b8a2aa232fc65f0ed926fe61e85f5137d270e2798b24937f1db461e49bb8b5a16f24c4c6130dda2622423cb5125b51e3661e84072e12214c42c87f910f6574c1848b25281632c217ac2d307be214c3c6883905e91a4e30686928f1b2144429884711aa1e324dcc2511fd51a5e289926b08d21a5a4dbc3b727dd26d61db81189367003c005819292ff25fc4d98255048e444a4d9d0f3049e434a4bfd13521ba092c8824081936602044bf49b3893e12ac2568f8093633d440d190109357401c0ce8f2c93533e3424c8f86934f013c23849a5821a4ab24d0c35d06b126360ca898c8dd31ba43a08b6a933b06e418981b492cf01dc0dc426384c6259a4cdc3892ab119261b8875b0c91265e131875912cd04ce16e81332a611926b9c864883e718740f948bf917e22b24c9c38f05ae5e5435b932f0d32006a135c1bf04d5264632a929c931f1da46118000931b16cc348498b8e8a5c724c4c3f7250d0d8639e836080930ff430b956700911a1e01381db0d0d261e2038fd486a70d4c35e49858262050401342078c2e4714ab09563292e3ac2102c205040e211a2fcc0df01ba29aa2a4c4d50e0217e43ac854929d21eb2318c6090f5e18c20f8d2b5231607c24c1c21b004d2256707952e8b1f153c302861b112a14a407280b503422f242c7494d83825692191d4b701660c8a498c6050af522061f48eb88de70ee4136961c8d8b5cccbf742a98b7a101caab97088487090c573426b87c255ea121c9311306090c162826b15b629a45538eb70da60aa44408526855302ec300969c85031c247f1426b84863adc14a94b684873adc3698adb1532090c553826304d629a41f2828084d72a9c54c823f055229ea121ca9915b63adc0ff86770de61b2436288bf0da61ebc1f886090f0a02f41218a69129a18041354243a96e071420b843f2e62585412182c293070b3c4c18aa70dc22b6a4c1ca8b1596101c56d836d29b62144534918d04ee58a453d47a587f61ba433887a492ff45342538f8c92f30e8449e839e863f099c20d831e92e735dc78e493b89a21a6c264444988920e0497c4931927624c43d8493b855624c656d897312f21bd45748a9912621b643ff88d314d246348c2823f14f65c5caa494dd1cfe056c5728ac10eaa1a540108adf0e9a24ea4bccadb058a25e2004c109001125de297917892e725cc56d8acb15d22b9c4678a9912ee29ec13b89798dc22a9a4bbcae92d022b2a4bac15b0d2925ce56d8acb14d225c620394da92db183c3a2898c92d70fac6f84969817231424b1c5431c9925861c794048b6b148c01885b487470e8c6ef445385ae052c229946292bb5f8c6b543af84da24f2179c3af05e5217e42f8c3492b720640aa45b58b9e0b7c2da4959abca4b7cad149578ed2007a4a7c53505d5148e2e2852315b5048e8f088d3231a048a328d22d113d0f9e1f386508a47253c2e2852312ae02d4ae488db14d25794574495780562a624aac53905d5253e4a485c514f5253654c8e9714d125262f98eba91eb23d4b9f49478a72217a4a0cb870db22f6249ec41b255d24e61d0908b06ff11241bf92f885f720e417d491d91ea009a140ce97017e0a02291c91d0a4524d62e285b7152524ce05e978c916f0fa445b46cf8d9e137a498ca9924f22ba2496c139029a009a48ec5c512391b3e36783d28d0f183c343491d923a2274184491da30a542c553490d809e24321a1c37b0685114e1fb8452889f178c227434187c20d0229dc3950a75116620a8458816f160c05b491b88be2e323fac34d0fe90b7e01582de8cbb12dc32e4919880a3c3a227c5d5089d213e20184051725089e1b782268a470de42e28a9e844f0f6cadf41f988221c043d685230eaa551a0f9c1f303f10126113804d0092374a3bec03f0ef9203e20a8df08c73011423a451782a6404a070c905120e024a016c6550d6900ae01682c501c203bc015880e81c303840168e9f273a) (q (ReplayFast.packedGroup 6 0xa1665091a118c104f61eb813d06f232520fbc1051af2074e2d68030836701d479485a106ca1d54acf406583be01940b487e50421019620f81f703f604bc03285db136904160828e9f050a16dc33d8366820b0c6414285b706ce17dc07495c90a6a286463c8c45113a227c1f091850ff24ad40e98c53023605c41c995d10366036403f810486cf57246304319884626ea188c37918710b6e1888524850b16dc5ad413d86ce261a098c141012206ea074c2e301d227ca08ccc6716265bc462f41038b5a224a074c025026203a43c283f70206046427782851135046601280e92b4e009409880e90f0a0fdc0818119027a20fc2db8c7b0bee217a09ec5ad0b6e1f4c3c64119826201fc08c88dd2f7e02e4ae987fd0fc214d4083410385ae0e4437740e9827a4ffc012813d028a17bc16d840908160e5438a96590e4a16b40018103004a5724074853b06322d5229dc8031675040e2fa8102881700940a2876d2d4a243c4c5440985b6009409e81450bde046420483952cb21c944f289f10207040cbe04409ab922bc216dc025027a05142f782db0a760e5438a84090bea17dc58d44098812200c62d44098812286420586dd113d14ee012890f0b5a000cb52897285b704f42f78119004a27945bd8aed17120e542f88952827b17bc0988119004a18843da83f5027a1ffc42c887b114e0e5420b91c52816600c29d94790ba61744989803f12d200dc1e382db12da0b0cb9487cd0a6a150c89948a7af2624d243dc0252eee502c4a3977090b3009409887b50ffe046446e89eb10b217d4401485f881257242058b3290b316dc6294715804a04c43108715093a39b23dac7b52f123aea3dac11913dd1b7646a87f91622378c8dd86dd0f6917c63fc88d51bc617c42c086dd8e4a1b723ffc13d07ea0b5c1c894788e2b0e541f582d70ddf211ca3c45f1a3765f0457645ef8dde4ffc38a80250dde04f41fa81310b5a000c4a897750bde17d42f8977303ca03242e0808f1a891c5637793ff0846046437780252816229a377d7832322108c08c802513ca26ec37781452d4a2db4216885910f6247a377c42313120e1c38a458192662bcc5bf413190be00940988395072216043ff84ef12321bbc20595a71216102248cc85f004a16043ff84ef2b4e04c41c883650a2224642f88e0516652466bba885f804a16043ff84ef2b4e04c41ca83650232217c38a47ff804a04c41c8839506ca04643ff813d238a502c9ff81b50bde056c45389190dde14d451a491992320f741ec89ea914f5dc4bbb8039119e23723ffc02502620e441ca83650ffe229c0a281b502b625ac48789731317200cae48b3092e7200c627496baf062462453c7ff004a04c41c883952f12229c49ac8030ddd229ebc497748fff16040128131072a0d9408c89e50b821c544538bbb16f62bc45d787ff06322ec2453c025023204c41b2839513ca1c540a281b502b60e44453891f947e27c238ad7bf00723a7446e4581804a04c41ca89ba881314d406e8ba6826304640128621037206ec0988141123e10243d8878507ee211c38a8177126a4d0c31d869d2c8a4bf2204c91f004a06ec0a081b91eb2422c204896b04b2160248fc025037646e448f878507ee211c012813d0232262a48fc119004a06ec09e91b9037218843d8896b0a6a247a4b5c41b02f225ac4dd491f923e189444e91850b6e25cc9068b089317262448f85350c4a22748c28e7f0eb616dc5ff49898b6e2dc2453c8a710b622748c69798908f0b5c78f83af13091c560c9871500ee211a4b9d4dd17b916062c090ba875f072c1d7496dae46088c9884969ab02502cbd7973103251c5697e8ac900ee064c9a1800f286d194e58083711605046620f80250e2a0b5c0b8865307223c7c7f982392b9a46dcae885db01ca26140d9811903ee010c998832092c70c5c9dd476ba32a09b43b547158e2a107c01295cd127b255c2de4715804a0e5438a80251d3e107c142958a8f6b02ec4b440258b8a0b8c4f980250c421ed449e82c525b247347f88962927b009432f82de8f6b00941f982e313e6099c31087b50f620b1416f92d90cbe39ac49e47b5858a26222dac01f0005009601285b48c6f197c3b48061157902d69b787b52d8d009605a8637113616b400180252e3a300c18b83132eae0b3a0c4d2a5031118de31087b1016a18dc21e896d05ae0a1431087b10e8a262c2a285350d7a44c2142c65f0b9d02d605a8a7501ba0a1249ac847159124b69b793430f6b1a9c2d04285816a29d414284131d7614d405085f115bd1a464b98d771462352a012c6210a8a00922c0c0770b01197e2c189568c6f18dc3da40b58b5a02d2204c40928620262309c2d707d649346dc40b58c4202d429180030b9e226c34840b593ea188430980b50a6a28aa05ac0b507d6080c16f82e313e6188449a80e501ce151432f8c0313f227ea309c1c70c3a0b8c4f980b505be363c07280e70c260fac101865e8c271e14496861293f704e401349359b1e02d2447c88f0b39197e49a95c90cbd02d62e282e313e616f429180b50b6e2b7c4fcc54f2451203e1f5880e93ef1d64b6c49f58006173c44d90cc801300240f649f193e22e224f9c37900bd27c6ae48afc93df16dc5e749eb8b6e31f24f2c5f50bee2bf246ec5b71701217e2fb85f115e920fe2e285b714d213bc5ad45398bee) (ReplayFast.packedGroup 6 0x328200cc01901d23b3c0f2c5a9179d03a65dc801983ca3b3c06d80e9003216a44cb8c7a80333b3c1f188e10b52355439985ff00310796165923301cd03a6be980e90406081c65e80e90406081c5ec80db0382104407481e50406081c470954911ca239c47488eb1082466c8c48f1103d6056c1d88c85082a0e4c4cc9744840f563432f4203801e32ec00789f717ad079607481e504063b3c2d48d6a84071ebc990820683cb03a476785a903a7003c6b340e9919603a45dd8ca703a648cc16541d39a52162c69840e9aac2039e2d48d2e8093003c155402585ae0fb4a588393280a06dc0dd820902ea3062007c00f0b5a0b7c01285c52b922a62012c00f0b8a29a42e2802480571e1447a40258092003c01284f315d100960e980e90a6a003c02481d315960fbc0158615004a18843d880e715360794bac8a8c83a7238401540498a6a0124211830900550126007802b159601240078ac129ba23ac8c4925703a629ea024c00f07fa0c440248a7b0406481caf280310186169c10e86c715bd01260078311064a2a640128ab71516084c1c08535001e009455b8311064a2a641ef80490c4216b4830803106ce1514b8e8c032da61c9408d82fb10090d9e0078ef915bd074e1018636805700ac0e9432b86a2007a192c2c5127d0c7e4e381b886332b94aec8ac084073a7c101400f937e003a188c3790b5a0b7c00789e28613188443942f387e60e441d7828b05ae501478f89828057148c015800e81d3003c0748ab681cf17d407342518b123ccc81f82512075079697d94bf03c90bae035818a85c30f8499a42db8e022e4a0b9c173036909963ac82648553183c2bd890d0aed027e04f869285170e44423428587d6264a13dc61d0d81080e1f782028483001414541e387de078a09ec1c9063d017e02f8c8e822f045c4eb412383921d7201cc6a51145003e01c85f7001e04f475d8b86820756640914039827a00e40818ecf163104f6ae482410072040c76785ad01ba5b4c5b09511231a1d6c44e89c102f204f2120c03902063b3c00795c915f5077e14f91a3004d046681590be8207040c63d8ef903bd040e2db80e90c4204643a68ceb1ad61ccc08141198482046401c80e9009216dc612821307021eda120c5b701d233aa0efc5b7001e2f3a08cc00f0b6e046429c8eba827f33b41098c268233572457a41038f62432201cc1df001e00e45bd81191292317a01cc1030072090413d8103007204fc0ef811901d23324142977d10c234a2142c32b1ba509ee081803903be04640078bb1048302f42d685bd2666114432183088073077c08c800f2f3e3aec01c41df83be17ccbba824083bf090420281df023203a42128c428483077c007811916fe03a41208b7883bf077c2f9895483ef0bcc13d41df85520464081800f01d2077c142840503ee4c0c39289951dba3392142cbcd129d077e08181df12be07de0ef811901d23b742db8cdc83bf04640078bca8367156430f413d8826037429a941f1432544440485cb0eaa1f2c16d413384260e044604119823204f409987bf1a7104ce31087b90232040cab18519026626ea09ec00f177204660818119027e04f400781f7036621340ef41b3801e040c09e8119027e07dc20280e90c421ee4ab181330b7a0a140d9842a850b0f5c62541f781d22de4be985bd180617045be41df880a03a4626842a823304f400788dd109a23c40748118827b249c09e41b3aa9621420acd7d30b7904f6081800f01d204f45d185b706fa16b421685bd10a62354ac98bd10b8204fc6018bc2827b003c08186210b6e16b42de87b92ac62f3c099c13f266614346e941198b6e3112082c16b0265040e0818b432b923192081c00f020614442fb800f0a6a0bac5c3410395f6249c58c40e78ca2189204fc1cb013d035e0ab81c925d103261b68c14813f18342f684db0d25003e04f85ad001e03247678e9f01aa173c22140c9813e16b42de861d02e64c642e1800f019214d45aa875501d21894bbc889f0ff2235408c81df241a564c0d940c9813e16b42de81f7001f16b404f80e901ae106474f80030b9e0b2406493e703f6039c07285db03b61a4c54481b5001e5a2a064c60d07e21e8439d8aa5296210640e38169035a0324170800d020a040c8ca40d7813e16b407486210b7a573c06b81590a9e18740b9859d064a01d4076971d09b60294688836881af153c30e81730b3a107c06b832500ea039409e41598a9e18740b9859d26321a940e387851e8613640ac971d25320c9427d969b076a00d20fbc61d02e64c642a7859d038e1e14307935103ee3f84099832500ea02b434341f78c3a05cc98c81c70a9e1674307878526a21a943b3864d09be02b4ae741df8a6a077c66488db199d077e17587ed0be633920d9c2eb168904f60ed8a88820b0abc4b283d2820705a40b785db0d25032620f81c702d20844105948b0ed5027e2db80c9027a16dc0fb80c9013e30e465688db1969027e0648105038e03a43c295a32bca482417e83fd01a6574405381030832027a081c1050b6e07dc06482fd2ba2573c0188453020604f637091a118e1040e09e8ca08193032408281f70b6e040c74f81d282070a1429a831106f21c4c17540c9820a077c0fb84530b6e568c904812f01860324108810300623a7cae795cd07fe0a141eb81b28207160c65991a10205)))) (q (q (ReplayFast.packedGroup 6 0x33dc67187af0f46312c0e7c3e5039d0b6616c8ab705be380c67842df8556003c16c8ab719e6182c16f852b05ea2fdc0078cf30c32153c74d87db296e02cc16c9183156d0bd62df8cea85bf003c9838cf2805713fc01542d988260b6400c8cf085b3003c679860b0c3218bc00482ab19d601f42858c4b19ee5bf4b3588d285a352c4648882b19890a960078cf30f5e09ee0078cf719e618640f68ceb0e9a53cc398954f11a6046c8c28e9b1cfe174c3ba85bb0db64c1c85b84bf19b107b620986a311ca201473f81ed0eaa25d20f7c00f19e61ebc8fc8cf68013156c0ca827b174607bc2e780190556003c5968cf3139a1ebc67b88b70c06104c3ac952f2a22239447587f9231200220f7c00f04f62e8c67986050ab606544e686190a9e0a9466687af1d9e33dc59688b70c06104c4408e9b100a1fdc0f781ec854b09ec1528ba284f70b4474f827b0b86333416c8b2c85a3003c6799513198a181496485cf00322cb41688ccd256a239446a800f19e61ebc7708ce313b61b841628c9085a30b6413d82d085b3003c6799513198a100430292c90a7a0b6467142d1801e173c6799513016e3312160c6a319d50aae66682a597ee0e1c7684263828a1d142bd4245848a098c12590490b0e44a214bc255049e435213ad11521ee091c89b4263a1fe161c8204245a80e4362034c0692c450396072821c8453208c7ac42218c1647140cd42138c3215ca107c61b250a4d1c13842098f0e1e2407d40bd84122bfc05e8b06841302e405d8be082e3003c0b88c98840f182c9c8406d80da2e743988ba480db1ccc03641e583ba3b4c89b877922d1077639287711da61dfc89c419b80fa0b3a073c505290901f60ba82c502ea0dcc470801900623a7c073860b260e066c03e8540825b04b4613873317e904b6398873517f101f600c803102ee005c00a812d08fe023c3e280ef00f9039e0fb800f01ce07740ba801900623b3c37186f1058207947e8966c83cb003c3b18705040d039e0ee817506e6238400c80311d9e039c12d847503ca07de0078a0883cb568c90486f1025e0304297829f11a1039e1b983f9072652c43ea87c501ce1ec20eec17506e600640188e9f03ba04bc0fb800f02ea0824767874d19d20064018812d03c90826007801900624824ad1812f0a5e04b416086bd25a21c2485a4207a5a242d20fbc02701de0c520f2c00f05821af485b41e190c639fa0eec86f07f210bc0ee86c3115101f69cb807c836732743708d1a82eb07ac0ba860b003200c430c959a82eb006401881eb03360fe4305886f11c207848bc93070c3238843718785002a006401881c50a82137c096847f011e00e426686550441039e060920880330064032d5a90145006607380191d9e080a00cc20702ea238400c806501ce06cc5bc83d92ab20e1c5b441b382ea238410380e72a9223b442d892f06da2f6a0bac0e703ee081c0d980e702ea0064455956103c9081e0738ccc83ef039c0ba801904ee48cc10381e583ca1014675894d19c507962d48b9c83671bd44a587b3218104fe30d870c81cf039c767801902ea06cca71811b047e04fc0f283e30e6616a41d88bcf05a60dac41e8f1083cb2f64aa488e710823c441d8413f9d9e08fc09f81e483673b3c3d78eb703fe0b143959496827f0704a71812f023652dc767958d058a0e4c09f83e30e6616a4aa4841311ca20e446a92912fc621ac78f82d105f20ecc17b827507022f8a09fc0b32a92239441688390b5231f461383df027e0e040fb405f8802017a073d7d30366039c3c5874d0f6622e486441b3a4660b3a073d7d301ce558469c4175801e05d42c1898e82eb07ac0ba878b07de1ec4a584175801e00640ba81b3041e2f5a0d9c1eb2b4604bc90483930c2e0fbca588019093a3b3c2c181c503ce06cc14b886a836707ac767801907de0b14a5881e72412568c0978617093a160c0e286f32c3a091405481b282eb003c6b8405f87c6109caa085cd05e9006602f95a9003205d41048ecf0b523232104c01900be56a40ba8c89041224dc649420982ea017cad480191912101cab08c8d0412544c6438371130e0b2c1d388e12b4a322a104c01900be56a40ba8e13171505d602f801902ea3b3cad482038b5233aa0bac58300be05d4a89895682eb197c02f95a90032080c10983dd02ea31641044213ab52273c91982078b52332a101c05f0032080c103805f2b5200644fb8209a3422de2103c05f003205d60cd817511c256a410386e11735081e20180db18b249f45f283a5101246241b2919b11d60a94114969306bd080ead48b97199e036c3ac820304c630fa101d5a92ac2332c5cb840f038223842a48cc881d353443c7405f803203a4051805e81d3003c00c82030412160c20880e9040e569c5044207801e037c1034209801e57448db80d90ba247143ac8411040f1c043d688e923361f2c976852719c23122101c0190146003c4fb8ba08147003c0514171801e080a00cd7d3003205c4a89823f0eb2160c3b482e30412232c10342098f665f1c3a688b922d5081e00c823f0596568c09792092ac2182c3c285830c360b8c0e286e30182137c2f685590e3259b2101c6e11a1107ae0078dcc82e3003c00c8583055628243dc898f241205c41c9831e80335f4c00c40e9801e308a00cc01901d23b3c2d48cb281d3006416592330b52) (q (ReplayFast.packedGroup 6 0x90c01582f71a4e0b7c0ad97f71796057c6ad82c105f62d4ca7194b7008e08fc05b824305ee349c16f815b2fee2f2c0af8d5b0c321c1c2cf402b85820bdc69380b704860b7c01587af1abe0e0c17d8b530026538c5e5811b082606a40438c1e80570b0405b824305be0c245e583111abe00ac5a983e12e2e20143fc8b591aaa55b418d402b816e090c015831b8b66356a015c2df05ee349ca5b86092b0e02dc30c956d00550c461848bcb05820b7c1f19717100a462446a88eb2a92356cab694f686130b0416f82f71a4e195c6af801316a60bee05b88bb04850bde17b8d5b016e39cc12142f785ee0b445a980b704860b7c20382fb17964ffc2c782c1195e3b243eb42fb85ee153c16f86191d3621441b68c1e85ef02dc12182ef8b7e3552169c3af239a5872168c2df05a6186405b82430712101c2af925b10a235548c282d11796554416f87550eb61a540c28d0a85a70bbc6ad42d1816e090c777855f24ca356a05bc2d105be0b4c16095a916a602dc68595132b1a2f2c10f8d5e816f0b7c16982c12b522d4c05b8d5b1d3e06945e58d5f29f207b46aa42d185a2356c69382df05a60b04ad48b5305df0f6c3ac82ee85a30b7c69382d105be0b4c16095a916a60f6c3248d0b18b205e41c88caf28761d54177cc1f070e0962169c2e305ee0b8c16f8d2705a606946af873305de2d4ca718ecf023635542fd920300fa236463b883b2b06307a177c2df1a4e0b4c0d28d5f05c60c4418495991a150b4e6938d5b05a62d4c76785a91aa90b4e16f8d2705a6342cac68d5f2a260bec5e542d39ab60b4c6e58bcb06d60b7c17797f686230b041c08c1e86130b7c17b8d272b1a357ca898bcb07260b0451283291d9e2d4c081cdc702050bee6e38d5a85ef0b0416f84231dba0b465e595131a165a9c69342a7a2fe54ba152c2c102422d6a12cc4072b3d08fe2a7855702a908ce25d8484845718cc970862c828f16540a385ec83a75b1c4b39342824b07dc17b823305f208fc1158259024a0334024843b0f0a0e040e982c084b308ac1c0831e8457033409282c5045508fe0668125058a0a941ba822b814608aa119c2f7019a049416280a305f20e2c115c37320b9074e1459404824b033416280a32ae24beca5c94bf28325324024843b2eca08ac17c831105a20b0405c8233024a074cba98c5706e108ce7cd8f9904b23c5a115c2c501465064a5c957105f23d4484182592165082e0e382af1f9a082a10ec91b0bba4c020f1c63b2e35069630c850a830306040d381a51e55060679b81a3201105c64a08bca81eb2c64a778b52814b0f2c002831a8027004c0f186d7047e02941b886f50a860e9c85540a5814a08fc16282f6814b0a6c0098d8f01b2078caec823f02e20a9c11580a48027004c1bc40cd887a0122052c2fb0dc20c22009c23f019a238400982f723420c42009c18127ce10640fd85d1240a029407a804704160abc00940cd830208fc20c81fb07de4f9c2e89615019a48120c0c3ef083200c40e281812ca6177c2e8920527d2011c10e80a706560f4a0c0c181046600c400c817b10d6090c11f898c86f308fc1bc401388320fbc0e283b32ca607ec089801307a6175c9f443b388320fbc2e885df10324fa2066c0cd074e150c16283ad8e12003c85643a78a620b7a18fc0a3063d0e96262854086df130c0228472862b129442e888b06cd0bd62c3909c85830c540f78ba3044e33dc0048657199900260f78ba3062a002455b95132d4e3312004c2f5044e33dc18a81ef1746186c0048ab70712101c1608cf10b8e3364356813719c63bc459642c180122adc18a81ef1746089c67b8eef016e2cb44578cc4844f089c67882030b662ada113c315044e0e942ad822704062adc3c582c1165a054c08f874d0e624082160c1ef174657642ad822704061e2c18a823f0e9a23141cd87312285089e3c5831503de2e8c1138b2d047e1eca155c3f904ee45e421780c7018221a407693d6844f07341018ab70f1607bc5d183152bb233142068227199a5fdc3ad96390002096c9728ceb0b2a1814762422784062adc18a836f044e496c1608852840707bc5d18315055622dc1d38ccd040633c46bc96bd19210e9e0f78ba3001233ac74f85a919e1080e0048202855708fc110400983de2e8c18a80092f8d07be0f782aa874b55b4675400f801e4b42121c00f04850de6007898e85cb003c1724373801e5d6a1b8c00f2e590da60078b9086cf003c2e44339801e347218fc00f15690c560078cf28623003c6414309801e2faa17dc00f18390be60078c2c85ef003c65d42df801e3572168c00f16c50a960078d1484f7003c6a641ef801e0b645968cf3082609ec55b82a519e207bc30280090c5e18cc2ed941f100a1fe416f811b0af20bdc62583ed058a0b4217bc00f19e63a5c9e48ce319ee140c75b41ef99d607bc17b8c9083df0b6459682a519e207bc13d8ab724fa036c4028809100e1fe48cd88411c56312c1f694b117ee331411581630ebe0ce217bcceb05b22cb42fe8413058a312cb7a95c0854b003c67982d9165a1864152862f0a16181c67b8ce301761c4464882c501aa1bd44a58fac84f7104c16c8b2d283e20143fc887705be046c08f8ceb05ee09ec007854f19e618643d78eb70da627b41d6852b08a20eec671860109d50bde2d98cf085bf003c67991c903a2) (ReplayFast.packedGroup 6 0x260048d1e81b755b414040c980262f0469f832305f10166b0984451a05002600497e702b10026064815900120164b5f8c37083e052c30d842303f61d6c3ac8d03030a16f202cc159080e5c242118851230a016449b85bc80b35764a6e8d02801305640048b4911c2052c2118009169205d41fc81490486026c02c8bf1070a021c06d96811731036e36f83971e8d01660a5842300122d240ba979d10a2215c8c287e100b2340c95a85bd01b6052c2118175048609dc8bc80b3018e4f5c06c80fd010e303c5338be880b3052c2118009169205d42a5893701b5002660a83dd0012101c0a5838706da0164aac854310a50526203814b084605241108b491e8a05620a4c14915a21f045e04149829205660048d4e8293108c0ac82e3080e052c0a481ef1692182c15541ef8c06248ca118acc8293250c0a5861b038e0b8c20386050a9e17b40f783f91d02113c96781490df107be7a28b4882b7266c2de400983de0f6c5a4814b07aa00245e086df0a4500260f783db1692108c0a58221038a0f5c1ec878503ce083c121815b041a340c6378009239a32aa113d24d23e107be0f780c9978258a48c688510191083e4708c6f124e2f020f7c407029607bc90495e5065e340cbfc875b10a246143d388ab29c907be0f78b4912e20b420f7c6cd0295076677785bc83671d642de415b8296108cb0986490a92090a0a4c60b0c36055411f820f0d5a05241da91792c29052e21181ea81b70b8c172840707ba036c214885123b6182c1fa81c51286108c2de86192daa2ef40a5854f03b1036e1c48387150502fe0ad80bf18de036c1628caa82b70be406d84e10366056c121827f0c32153c74d87f703de234c70186050ab649f44028d4f0802150c2ff9203044e0fb45a4838f2f16052ca0241ef8f5e226c6bf8b490c024c740f7427f9c06351a0adc4131d9e56341c98b490c0209fc001952f11ca23ac3fc91892e2e056c0db811b028a5f341b4427f8c32153c70e8e9b02363c520d9c2810a824c2206dc2f909c2036c681875b297a39fc2de88eb0c32153c8c4971702b61a542ce825b0d4a4dcc20240db85f209fc270829b01b654443aa87590b7a1a540bc8243041a06ca13fc2f904fe21441548c9d06da2fa2154c2f9017e09fc42887f71286138420d82a90562331c62e91cd2cfa301c179824301365ba2158c94306da5a245f88b49038a47345ef42a985f202fc13f88512b0a317417c827f0fee10845a481c512861384110824310a256141338c0707f20e044bc82b084ff104c8c691852e2e1ea4aa4815b0eaa1a542de40bf8a7e201442980bf05ca561493e8125067102fe1548b491d2e1ff441780bf0a7e2014b8b815b11ca104caa487a90eaa1d6c34a8d03000616f42228eb719aa1b4c13f8c12855314fc402971702b6214c47284e10826153416c82a92ac220dc12191f300621864bb4454d912a1ea42a680308a7f09cc3fc8e971692138446a92792da6463442882d90ad2138417e853f0a6257d22b4d6d30ff23a5c5a4918911d6104caa487a900621d5434a8e3b02b611dc6ea42d984e609ec30881c527fe336cac28d2107de52dc767961d048602a42d98d490c32153c29642a987fa1e1430881c527fe558412191f3006218642a785ed0552113c392811b05b2560c60a454984422d222a1cd471a861a8c6a7453b99a22d0469d42a18236538c1504539a4962caa274cf6b0b123cd210ac4e9042914d60cc82428a4f17743174523ad4e340a28cc20b055e505c52045118b0e428a286d4752f851426356854082eb56a40ba44ff88e2601423744f3839a0a841b4d1c919b50a063b49523000109e6049809b00de131a10ac24b042a09e440988bd0cb5065e8d9867d032e15a426c8470801f0da4007828086bb0b5c20a835c89d70fac4b0440b88160b021b4c0dd01be0da2075c0b901d5127605783d288a720cc1a042f985f20a6c09281ea85f3028c16084530e12003c842838105f10e0e1c182c088a703340f5417b85360492093c41d282e07ec0bd81268887135432544278eb21cb2212d4d502a5104631f9812881f277c99841e196ee30940f08c3088171ccc39a8d6a84df0824137440980562f9c36c8c30880b1424201c9dd009e464a152c2c1023a0a92200c02b1a9e564463743e3a74618ba1f0c3e1207a06747ae43e1833e069c79943df87be41140ce8f7087bf067c0d38f3a862b158418a433b8dce0cea1d9c6b712761af21d7d047033a3dca1bcc6eb06f10e9e1d38f271fde09247f643a7874e3c8c1258f20874f095c4dc437988c24bd21bbd0612f6e5d8c7b3437386e612b425584951f110dce4d484b1093645521b8c29307a50dae7a9819d20650cc6819819f21090cae2e9942c86530e241bb42e785ce44b218fc5850b0e416218dd1e50f650c46883824b04e90c261da968c85f718243d241999356068c0cc8f3080b317ec02c42f78cfa0cc201ad54308de46cc01a42ef8baa4f7216fc8a9260d02de31d9646805700ac6ad80b7035316cc121402b85ee349c05b824305be06a46af802b1a160bbc5e5801316a616fc6aa86a311ca5372177c02b1a1602dcb09824280570bdc693802b0352357caec8bcb016e090c10f8b5327fe0bba0d4c2df0c320bdc2858d2680570b7c17b8d270056056c05b82432fee2f2c0af8d5b035206946af41a9816e))) (q (ReplayFast.packedGroup 6 0xca48ab44958c0a143a248c619065625bc16f448f8baa149a246d78127be0e620cbc619032e549a245c31f16ed11ee8f282ce88f3088406641fb835e033430d81fb083e2d449eb40cd819a0e4c0f542f585ea40ba0bac2c304ce0b3a066c0cd02e9116ea668736889f122c359436789160d9a225c48b08b51116245847a8013129c004444189520022214c4a50011022e0458008884714dc004440d8b760022202c4a300111006250800887eb12b400443e78b6200221f2c5af00110f8e24d800887bb126400443d9892e00221eac49500110eee2488008876b123c00443b3891a00221d7c4b100110e2e2578008870312ac004431f8d6200220f8c31f03e10d761c7835c817f4ea405f437f832a0dfa131c60f04c509fe307827e86eb165443640a5877a02921b7c67306dd07f60fe97b486e7065449c4369801611021b1c2091bd50ce69e797d501010cbe1958a88832f181430c86950a9e464c3528579248a002c0cb4329893e0022191c8e10485083e10783ae85ef173c2de9587000505b62a78303263205b404f41f1a0a616248ae41638d9e17b2099c4cd01b614f46d540df81ba037c5b341018c320f8a044c089001103f60098a7b01ba040407e81f1006103f612180fd0a7a250ca5b85071d6e2ba44708a990202071430c82f707ce2b7a07ec13302020c9c0098a7b01fa00c40c6875f02c61da482b40fd8486238454c81010c324c2407e8adf07ce2ba210ec0dd14f504ce09982038a660022099c101064e090c30582030c6d040612188e10026182c53d81010012080c29e803111ee1ebc2d48adf27fe087422f851e8203090c470848b296e02cca7181c50a66037404d8a9915822a2c35e86b10116367c7938101059200443ef8613104a04cc55b42f789f23d0a141c7230ec2210c14184db11ad0bce824819d1ee90bb631a930685cb1aa403d861924490b664e9853881ef3edc07b8c0b1f290b463b481e4831701acb6892ab03150ac690a862f2bf643d2155c1bb0322090a0c0c44b033e0602154c0090b361afc34842a1836a14d2140c5e70bc64d442c9836284ff1ceca20427b87660202107c1a7041d020604084d10011083e0cf8f3c841b4b3417b8470840714f498341fd8c12028a0f7c5e30aae244c01341cf800a494ca3a84f51e85066e23c800882eb028c1cc414982920e2c1c38375157505261948a7e81ef03e407b8f1a81b7133c1b9800881931a4400440bfa40a066a030c5c700110166b3e82f28013002417c80610c361ab417c80610cae353c02c80c916925bc469f406185f205243d781ef1782018405f87a303fa15044f640bf81922d245e082f902923adc36980bf18de0f9405c88992ac9018617c81490f5e036c02c806101922d2415081d1039e05d429d40bf85f205243d780db00b201840648b49017e0a840e7820302eb1e8c6358b41188102fe0f780db178203245a481750406047405f8cd0840701640648b4903a2073c65482c518d107f605f85b31a7905d60a482f90f5e07bc06d8bc100b203245a487a302ea07f408e8e0319a907f60648b49039e16cc636417585f21ebc3d18eb70c121e1402c80c9169218642a789ed077613dc2bc8f43023642040e78bde829307bc02c80c9169205243f88d4e8293036c0648b4900b2336c03084f317820be406e80c9169254443ac81ed19a9036e06d805905f201840a487af23fa03245a48243159a1e8c7158a908293036c5e080c91692353c0a4821f1a0505260648b491a9e0fa4030961329ba55bc56640db9782036c40780c91692087c17c87af017e350417c87af00c22b4c70181491a91036e5e0805905f201840648b491a0607f408d91c901b61ebc0ba40db81b60be20fec2811782340c17c806101922d248c9874503da05d6b098ad280b30be402c83ab0cae2f0202cc1fd040608345e081ef02ea1fdc8c687f905f203245a491f303da016466a420d83fa07bc0ba87f901922d241019639177a0164669420383fa07bc0ba87f919b601645e141fd83fa0be40f78203261247f2101c2f9000616a410186051a85080e17c92c903fb0be430d850883df0184568417585f207bc0ba81fd0fee4614030865704060834aa48ace841b07bc17c817503fa018432b82030fee46348f98d46840729c42d98bbe83fb018456985b31a9107be40088df05f203245a481ef0f5e47846a741ef85c6077403080c902a60be4150901683bb55b417c41759002237c06491e11691056605d84f081d357c4b21406185f203a40ac956d034a07746818175072a07bcb86806083df1af4463417582b20be40d280e92ada05d20eec415072652c40bc8e1d076e06e4bef835882b30be407480c9169205641408393296256341f6908b0702305c171873305da532486441758e9a15fc864415981d23364407828081d303a40a5c7af05f103a60ac8e9f000603a413d861b0b523514ad9875281d3056474f80030296340c0648b4907d2180c17c840d175603a466c83950832207c35e81dc82b3353c0a58d0305021ec45e080c9169253740f688e52b56350a0a5c2f90f5e544c6a78bc101922d2410f8a0d0206080a064c0c90c2a00241f782f90296056400c94b12b1a000c0fe930682b32b440ac82f901920524701803082b300240098bc08297032417c82810293186435640fd8f5e568431840c98192) (q (ReplayFast.packedGroup 6 0x32220ec795298900de30c936f006e364a1ecc49d0bd90eee155926101010aa612d85950b320aa21d9c769000231d4132437d8c7a11a426f431996ba047408fcced023e2cba153c3dd1e9509ae23c8f4e8147028c303821f00c2090a10fc0a302f20e4425281b8843b12b431484cf04d507b61c882d707d636e4bb781b902824f8a0c2c5d10ba60612081c10303da42441d9909c83db10041ec908c830b4b2c2cd4103a136423c1dd90a880bf017c56081032d4e2b2a02fc21d083a040c56582f90486061453488e10a96206c54c82c100be2ba20c2c1031596101c1ed8185054e2b920c2c1ed02062b2c203821d038e244417c824309c2061418c885110a6461446a95510f56542c3aa868d0eae1bf45538695043e2b7c5748b411c561e1416091cd15310c660818347159507b60818acb0ff2214c0f6421fa37658649e48662843b29ec0818acb2da6463442881ed86da2a2a081c10315ca16a456f810315ca0be412181ed14f6186c98083e483db040c57281e7043a5bba081c31905f218641218607020629ec0e397f72bb2084c56089430eb6000435d859526fa12a4a39862c82070be407e8a690f5e2ba41f4891103da040c56f82c129ea087c46994df15810c6617c86190486181c317405f86fa1cccbe9805f063112be133841b239a256a255c24311c21e8c25582c51cd639b453d8ae9159629a4488864902062b048e682c0895703bc2fc8fe8894313d42b844998c0a24248c9448d891a16242c28fce891b3fe42c38fd288f73e442148f8488f310a47a4445b81ba2dda222c09d007e5a0a1b2c74d03c90d167ff970d1f890cd612d81e4863f56ec0f2430d80020b9e3b88779210d006600c80308337080c0cd909a819f09b413380ce85630f741da9150854712a4027830c8527140c9c142798c323d0a076c0ef01da01c4bfb426b895e4242130c431251d097e151858705cd08c67a3819d204d07ee13c808083c3182c00c94d7006106be1f583952ead016620d805882571934a7040678e120a6c03386890462208443884450b06283a066c3ed29610276066809d025606bc0f081fa84bb168425d82de83f7033404e81b102562ce40fd843d046b18cca6a84c10bb64fea0fdc395035e5fdc0fd87af03fe3adc47b8633292e131416280ef08ae354a0fdc74d087a18cc262876e83c310f424d4175897612dca17412b835e033404e8395025605d430c845b013a033409585d3032f10f4a6b41758582069430c86bd2fee549c2d0874d08161d540f0831f216d04ae0ba809d019a04ac59c8395036206bc1c986bd279e07c40cb85e10bbe181ca7182f70006173c37383f103fe18cc158874f0e3610c41e9840d04c2339c686826b16ad065e285800282eb0c7c1f28c2a82570274066812b02cb0f94001412b8f5e5472084c7690df5027606681af013a04249eb81fb2d15042604e84ab02ea03340d781b106ca065403f894309163944807902f046a065c1f28b73176a04241b6885710aa209c3e482cd04be097414d80630256059211ac109091601fc1498bb316e20db442b8855104e1f24166825f04ba0a6c031812b07ca0592095c06302121fbc3f987eb104204ac3c1833504690a4e2b18561216e1ddc84842159152535a04ec091019a027409f82cc813b02740668619035e06c423c81750956084c047822b097616742ab829f0bc614ac24c858301220d940ca807f042a295c14980b317720cfe3f1842c8527160c10984b1016203649de8af101762ec210ac58101aa12c204ec09d0366000204ec0cd013a544c3b4409d894202743b441f58396072414f409d8b7a05d406681af072207d404e821529aa18bc304847a842b03340fa809d128a12ac1a28391035e16f417a93a7011e02440d885db0bbe12345078411053e089481184f1258602ac7fe82cf052608520fac345067e4e9c04780cd035e06c426081f50656123414f92ef141e13c40558023059d02761a28391035e12ac2de82f5274e023c06681b1098e189c3148a0f09a2475447d809d0f7a0a7c81184f125860856279858720663e748129029042a40c2279d08d1f4e41bc84f8215214113c6b1982cc89a30e442de8175035e134423dc06d0e9a11ea268c345067e4e9c2689577059a04f416744d18f0a06bc0d8848d053e072c2f680ad015e0b0c01182ca895703340d786bd097a13141958d930b7a1bec24fc411268911ee288903482eb12ac022849f27c606bc24f847b279e16f437d81e723c60b3423d8a0f0ed20d140ba431b86360b3a255c4ab093e1af2255c47b093e4f3c254447b893e033430c81af0362124425294d708f601142558505284224141638473300e155431d82cf07f61eca23dc0cd0c32127c35e84a9299a1cdc0d784911b761294a6b854123861ecc3f4847a895312a484e83b52121133e2148381211d12c67cb8fab062a3e921fdc3fb0dfe4eca257c329215112b684c8429217512ae02284fe89530f74214908c894f535c252c5d3115253346c9449f893e128e70985bc894312ec25b84bd1019127e23c80cd035e0d9424f84e5097616843aa8b430e1639fa24fc21300fe139429584bb0b421d5401580bb0ea239fa07fc0bb01ba14c407f87db0fba46343fc83a38746507a24dc6190c6618bc25d965689331864a1084b70656167224bc49707aa0ed48a74497a292) (ReplayFast.packedGroup 6 0x3d32069c09b00223614a7194b7008e182c09280d30152087c1d8412581361af430c862d0a0a09aa073c0670092538c93994b70c32182c00886bd0c5a086413540a389163d3a033c049007203f4305801107de004c03382c50146039c30c862f0e120b6c21e83310f763d4a073c00f0006028c02494b700ce0a1c162803901fa538c023801107de004c0e280e7087a10c46bf85df26ba4c9c40c82d502aa049419e818c824b35fc2ef863300260b6c077870929c60fbc0e2836b00de1304bed8dcf1ffa115c24640a3809200e407e94b700ce0a3414380c1058a2384059860b29c6004400783ef0026071409293ff045e04bc983861908fe14ac3178107086a10f43ed918d032e07dc2f289631302028c26288c683ef186430581c51b26166c3dd8d85028d065e30594b709f2061c2f28d92825f20d43e7870f05ae0e3c208931a824b012403382c5296e02cc0088125025e20d43e7412f809200e4a5b80670166182c00893070c3205f429581071d361f6a092c049007203f4a5b80670182538c023860b0022003c07c93070c3205f446b862f1b2610f425d80a280cf0124007803901fa019c07c40e78e1203bc16d8331021a062c7a94067809200e4a7194b7008e182c00883ef0026071498386190426497431792db01a65cc421a843d014e019c10f85ed07a648dc2aa8dcf059224b4161880b0f9a4a740f240a39e62067c1184067a5fe361201cc04929c652dc023860b001e0fbc0e2851103c256a47678019260e04bc21a843d0c32497407382130f8a4b6c0538039024a05e412e84c5098212ec11d85e502f21d3439186f5087a10d416492fb01061a0c13797610572102c051840922364594033915e80730064023803910fe05ee0d5823a81cf186421e8435080a00d4073887f014e16e401381b900de57dc2544011801e00440fb40c380ea4922008c01101fa078421e80c280731d3492e81c52c3a1bd42a080a70071030e00880fd00fe0064305930703c2049431394b729c6011c2888ecf2b52003c1f781c5037216e406180a70dea1d34023925d00fe150421a803990fe17b41e580050072166c25c847d09661a0c10440118c16538ca5b8013038a065404380890022065c30c82130c5e10f421a817b11de48dc00a973104664c9c16281471b9e037c13ac0011fb21dcc7f2403984b600e410487670e3a058a0cbc0110ed2003c2da40118022182c007819701f316cc001401182f608cca7194b700220fbc20a843f011206540d38fd901f241fc29e8275052f16cc2e74275a96e538c02388d70152087a119c1a71c79087e30c94b729c6011c30581c50bda13e411f417b80fe069c118412580320e4c9a6404983ee003e00780492ac6482409285070c6504960079209024a185c3c283ef038a0bf4b0e955b014e05ec20a956b295a0b220bdc00f2b464824092861707de587405387a10f0a07146e7958f07a50496990800f801e1ebc092829b002603ba007c7af02f61ebc009800e8187481c87688970186043496f802702ee0062082c6790c7102fe2ab8d9280fb02fc082821f0f6600d40bc841503723874119808f01220d744d082dd059201f40ab421f87261eca082c7b1017f00d40bc8049059a0e4c24d81b881470c4414b8274806b00d42a28104806b087c4a18105006a05e430c8629058e02744808e1d2a4e364c02080a30bc6035c05f80e70d7a12a2163c1050a82087c0bc81b9072600d418d421f820a087cab68544843f04140bc82c70a8a0784a6b8215036a06e40c2821f0ec65db492242c7820a05e4253854480db5bdc03641ed875e00248a94105820a080c8584105820a07b435e80da83fb0fd41ea83291ef907b60bc81eb89220be2082c179020a0274480410582f248f4082835f07260b7c3dc4105928605e43b185970b22491400a800b0d7a020404f81b9036a0e4c08284fb26a637fc3dc4105a4c211c41be8570813f027c77583af1b31027e1fa83811b3900d60f580352b1a08cc04f403583da00d43d9409f83d6250c0bc81fd0e9900d60f582210c3207b40bc86090f2a1e5c3168541013e041401a833b058e575c2428d92806b011401a42c78aae0cec8e1803f02ae1112082c179036a267435e93d12eda575c92280c8813f07ac30c86090c5a15044a18179020a153c34a95270e761d0404f8763299a03ec35a82c709b215d42568f42867707ac4a1817903fb26741e096a483d7080c0f581250a8a0a6c1d641ed809255b40f683910a461d320f6d34d02f2129a051c0a329ae05e41c8890101464c1c2d087610f2215040fe81ed0f6507f619d81fc878305e430c8391120216742f185a1094e1e4418b933705160e4438496c903875bac6dc83c10f661b440e145238c12535a119d3090c3205e41c997e1263206e435282328a3f1ebc1104511ab5201f2287c40722fe5542188c31121bd142616b838f07d65e1c27544ff8ada51f20b1c3d902c513e60e283eb082a0b5c22c9327014e587227bc6190a9e4fec26087528847108c01544f3ac9a1162278c0610bf113462688f7f07c64512268c009076a3e1a220d3512a1d1016314852c880318ec1be801524890e2e220838b080a10047ba4441a2423dcc220912e87173dbc1c59122899f5bfc03c8198896352cc0da44ad9c82002413544a5a07e3cfc1249042893b283c1614479a966))))) (q (q (q (ReplayFast.packedGroup 6 0x7fc17c4271b00e0be212bd7db05f1094e76f82f8849b5f1c17c423fa60e0be211dd58d05f108de75b82f8846752dc17c422faa3a0be2112d2ef05f1087ea8982f884334f5c17c420da6120be20fdd30105f107de31a82f8834f4bd417c41a3a5920be20d0c75305f1067e90f82f8833b186417c41978c0a0be20c0c61b05f105f629e82f882e318cc17c415f8c5e0be209ec62d05f104be31582f8824718a417c411d8c4e0be2087c60b05f103d630482f881d3181c17c40938652447a03dd09b07024272033c3d507ba42a202ec7590a1d011e22682f8805f0be42ef85d70c5e17a41e885e5080a00bc03382f90f0a177c2eb959a805f0be42ef83d10bd217942eb862f080a190400283cf0f0e1e1401781950f66024c26284bf13b212e439481b90376043402e828502f229e403d85cf0c9e04640ab85a301ce011c0748299081101762ef85e52486166c2e785a301ce03a413289a31dce3b542d4805d08a903a6129824d135a0d5c4d740e79d5a161475e409385f21e142ef85d70c5e0f442f485e5080a1ecc320809301ce01fc21e88f909cd039e17c80930f0a177c2eb862f07a217a42f284050f66190421e80e7098203d475987870bbe0f143c283cb0bca1dfc3bc8efb1dfe47ac07440f5878a1e141e5983d301225ec074c0e906b205e40d580a5081d03a63c2970d04b634b40a292e481cf23e4c1e8d9e81270be42ef83d10bd217942eb862f080a12ec39481b9091260241c68eb280f729e441840559db6161477f402f85f2177c1e885e90bca175c31784050c82015401784bb122e090c0528041275a392471c88e31c7900be17c85e907a217942ef85d70c5e1904121805505f201ec70082e30bbe0f442f485e50bae18bc2028d85139208cc0ce83131c3e398401782570492394c9958e38805f2724335802f042e205c4338f0b1c8612fc178405585f217a41e885e50bbe175c3178641048600141e7878500aa01ec70080e902a64e1414c8db70107492c015407b8346361202ac2f90bd20f442f285df0bae18bc3208243080a1e1c3c284bb098a130402a8e531a5a01ec041919d307a0be42ef85d7274a18ba041c2f90bbe0f442f485e50bae18bc3208005079e59d414c407b8f0a1bd472b894b01ea0474700405585f2090c2ef85d70c5e00141e783d1078a1e142f280e902a62c5c0209385003a043405f829904e2173c02a858102e2372202ac15f1c3d00b69289364802f0be430583f9085e0be402a801707f2099c016841b103225da016c055002e0fe401681c52686191ca50924c80ab0be428882c504ee0fe40e283cb078a015203bc52f025d005e17c8511058a00b411b88c5072e01ec00b82770245005e17c83f90c1610bc17c802d0a22005c005807b00ee08fc6c9401785f2005c4bb40558742099c01183d30f6601541bf8ebe802f0be401682c50a2209dc00b87930aae043c08680832686106c09e97f506921ecc049805481070be430c86a70d521692016c2f90a2200b419140558f6612aa016c2f90a22020c162839b00aa09dc01687c3012648dc0c6956d10d100b6162802d0f65024e3f381a7033e3d0202ac2f9010614441fc809300aa57a403782f90a220b1404183970b7a00b447082430df61d540738161a04e161c83e40e7866e0e141bd97e717f1015617c808301261444305861901ce010411f859d00aa4c1a073c2f907f254ca049c2f90a220fe413b860b19361632016c083005a0be413b80e705f21df428896db012601bc0be8d9281cf0be43be8511058a0e6c4628277012601bc091402d85f200b42888083058a0e6c462832504ee039c091c5bd031a1da412f40e785f2144430580e70f4a490c1a98e3b12b1039e17c86190f0a144430581c50192120c71d97e1028e00548d3402d85f2144404182c507360c94121827704e6182c01680e709064d0423284b3157e2e14983839b118a16f40c6876904ca048c179868b2211039e17c802d0a22020c162839b118a0c94121827704e6039c342863b0d361a9423e85bd031a048e0c0884505e60f843ac866120963de488481611d69039e17c802d0a22020c162839b118a0c94121878504ee182c073861908fe065c37181232e7d065e17c86190f0a182c0e286e90a9e09fcaef85ed01f613740d040e785f214440c68230805b0be42888083058a0e6c462832501ce07dc016819683ef0be407385110736231434d81978a820e2a073c2f907f2120c740820c8107039cad1841b04ce039c041819713221b54161419785f2020c4f4851101ce04f41fc81971d020b54b3680790aea03220cbc2f90a222562041c0e72bca0be40738511058a0e841af86f1064a090c1bf83f90f0a0714133841b10920c9c13b8273032e12bc374822503ee0fec342869f01060b0c2de88b1170a2ddc0af904120923cdc81e86611d6907de17c81c501ce1e1428883f9032e12bc16283a106be1bc4192824306fe04f420d82670a5e4c84b36857503f608c431388b1120a12720cbd5a301cd0576298802a819313340644155a302112a097d17905f104961228255048e410a073c8e101cd03f645282f881cf0be4162851104861ecc1b940d3910a22b2051c00b27d901260078049007203f403380a307ce000a051c067009200e4008801301ce026c35e80a3013603f40088f3102ba034c47084230a82) (ReplayFast.packedGroup 6 0xec23b819d01d20c6c04b854f120e0f0417e8943020900e60fb84c102f600e406b8217033a02740fb84c102f600e41458329007611dc18a8100842f07dc14580910b7209b404e82c5035606741e58417065207d421d802f07a6085ca5292310669085e10b970d1609085e0f283212bd9035e06b81f6807302740fa8091007611dc0bc8e1d007202fc1d881570bca184a0fbc28b012200ec23b819d065616740bc81f681af13040bd809d03ea0244047803b08ee06741e280bf076206dc091829f0bc617941368217125a116401c80d6842f02740db84c102f6024410e8039042d087612e84c102f6087218ad70d118d08760ce83292e1a0872151c41702460b0c924843b005e17b210ec28b043907de0ce813d0656131c0fb825b0b350a2e01d8477033a1314195859d0b3605e492140978d7a025c01d8477095104160ce85b90b2a0e8a04bc04508e646cc1b78035007611dc12d8e2503c901b610681dd0a9e150427a833680c700e4110403b8806025c031803b020a01b2116c59916090416177809306fe02743c0907f2106138c015406d8076100c04e878120f500ee201803b00da424205ac09d036e02d414596c880db025c031832b033a01b4a08822d0b3501b6a08819d012e018c09e80f50656100c0bd809d0b36167488f90e524761e7c0d5910d22920c84123812c8077067404b8063027a03d4201832b02f60274082803b097a166c6e1859d0eaa1e7c0d5822d064201b4851422d8cea4d1201dc03b098e02440ce813d01ea17642eb817102f602741168c2f036e16e42cc82a303ca19fca1e9231294a46648e542a385de03bc164828d122508b601d9489043b0274463403b898e11f4048819d027a03d42ec85d70126038c0bd809d007605e470e807d04ba106c3b0822b042e0d3c10e84f3062e0a2a10ec1710e9a1a0c21d826e842f106c35c89cb02ad00ee04984c705de0dfc195809d006e00ec2cc8217225e23cc8889055065a301210bc217005500ee049821d033a04f42c18195115206ac80785610076112c432888d06cd0876336866521e5085e27190b2820b025c0318403033a04f401a810528220872082c32b033a166c35d84a8812f100c035806f011e00d41fd84a880c702740318041036e025c2cc94111609025eafb809d01220a8a031c09709761314031909d032a160c04e840303561e0488f9129062a4062031c097098a12ec04e81b700c65224082840b225104163c0821680c7025c26284bb013a4f4c201809700c60ccc31d84bb0b420274082878121fe092c3bd912b26e643fc34590450cb20c9c1164333897602fc14f83b10bca0f142d0809d036e067418d84c503ea05ec05a96c904da4a2414d86830f321bd416287b285370c5c9f5422d918646b4459844e820b025c25d84c52139018e25d80bf053e0ec42aa85e50b42100c26281f502f602742028105228e44a4829866d007a018c88780b52d920d541368887042f1dfc8ad4063848e018c1968217287e08b4347829b0e12456210bc81d1022085ca3082e30e9e456a082c3c509760ec42aa85a1033a0c6c201817b013a10443c0904521fe092c3bd912b266e486421183d1046e0ccc08244238cc2447c82290ff007a092c461877b103a44ac40894990e9d104625d80bf053e0ec42aa85e50b42100c0fa817b013a02d4b64835504da221c3c0840a880b12ec262809d27a505ee0ce8197041a153c4828907071a05ec04b4403833a100c10689052841100e201840488171dec89544059c6a027483e440386de38d43c0909c87f7168434c83f5833a223a1f0cfc10f023f22176c67305d90eb60cb83ad013e00343ec43a381d2072c8f342df82b221d443e918d10020e8a0d8c54f0719024e11f80f501d2034c11f820d01260f840b88081036206ac16f9337118d04160158c0d29b62c32049c0930cee0fec1fa809d047e03a407a820d020a56f437b41059cee0fd2049c3f5013a06dc11f80e9041a041407a80d307f2131c04943fb847e03a407a80d307f5024e049877f092d0fee11f80f5041a1d341fa809d036e03a4082821d098e0fe62cc81e487eb06ec0b8843d06490f860278df487ab05c41a484b912490ed6191891505a9024e1da83d501250ed689083b5224d0c7e8d981e485f31a9418f40bf817e0be217dc2fb05f10f4628f82f8879f144417c43cb89ee0be201bc03705f1087610e82f8878b126c17c417582ea0be211ac23505f107860f082f887835f8417c425d84ba0be210ac21505f10ec66c982f8875b125417c438da7f60be213cc27905f103b607682f88717159c17c438589320be2172c2e505f10cbe19782f8826704cc17c421384260be20c5c18b05f10e0690b82f886ff4fe417c437d92620be21bdc48f05f10de64a282f886e7140417c410182020be21afc40305f1038e07182f886bb109417c43598cae0be216fc2df05f106960d282f885db0bb417c435786f20be2195c32b05f10bbe17782f886a7535417c422b84560be21a4d4d705f1081e10382f8827f04fc17c422184420be219dc8ab05f10cde32082f886631b7c17c43298a160be2192c4e505f10c8e34a82f8863715cc17c431392360be2188cdff05f10bf671d82f885e723dc17c42f18a520be216ecd8105f103ce07982f885ab277417c42c7a3260be2143d4e305f109debfb82f883ff)) (q (ReplayFast.packedGroup 6 0x1341ca807d18c610f421b843106f20f540498185014e57b492382c880fb00e40268395001a01f4a5c843d014f084c0f0817107aa035425f81d480fb00e40268213087a0612026c0390516084c0d28e9f0376085c06980a70d321a7406b804d2e66046403e809681af00e405386990d3a069410980d30516085c06b9431012e046206bc039014e1a640d2828b042e3a7c16283370201029e0d280390516085c0dc81791d3e1adc31f80a7058a0cdc3b38100814f00e435b86750c7e0a2c0dc817903a6069410980d3042e025c3b38118812f36a4204407d858a1c241b38da92a05019606a86f5081202f47e187811f7500e60d280e3025a025c071803903c20fbc1e7810f03ee587411980a7050e06ac04e87d500ca0714098819d00fa10d438f407d834a01f201cc0e3034a00e401a807d80fa05e406b403981c6069401c812d807611dc0ce8197004a153c9df83c103561d0a01cc0e3013a07dc0d28e9f00725d3406a82c508ae0d1201cc0e3025a0244047809d007611dc0d28e9f00720b1407781ef062a011a01cc0e300720b22096c09701c7038c1ca8139157e0e4c0d2843d069207742e98037027631d4096413b834a038c1ca843d03ba5d1a09cc0e3072606940648139036a0ed4a8b813b087a432209dc0e301920e4c1ca8139076a06940968139036a038c1c980c926de0e5463a843d086252fc1bc82152ae6090209cc0e301920e540d281ad0b3206c43a6843d0edd04160ce81b108d605b2071c131033a06ec0dc817701c600941f58985027203a410983a30692164c08280c9077e143209cc13b01c6009409c81bb02660324a4197b3020a5f7209dc22d0371038e0a081b90376043409881a5033a1d340a2823301c60f3c09d925d29460dd40f241458e9a04340ab804f07f203220a0c145037205dc0dd810d0262067443582130282050c0b6414182ae013c00441398a820eea082c1bb037205dc4c2814107d605e409881750272084c082831e82eb072c0ce80c90102164c2cc812303ca373c1ec4145837205e40dd8139019216640f28dcf0b2605dc098819d032e077411e81cb02ea10d40ee4139837205e40dd8dab009e07942ca8139032e05140ee95ed086a06e42dc81cb026206740bac43b07b104e6027825b08e904c62eb802f047d00ce3b480330001040622b8274812705c40809465042900ce3ac86ae804b0194171855b028a024c19782e9045e0fac1ca91b9014a04c411a808f03ea05d4131942123aa131408e813903620fec1b18273058a009452b92390ed219a41298419258e0f4c18287590e120e441d688cd0806406c7df912500660f2a201c24f2a050eb680f8fc722a243e4019c03302a90e468b38781227d0d8e1ca83eb1c0e19a409f82c884c7024c1178395026246e41f58145065e0ba40cb81a3047e098c70397a50cd1098e049822f072a46e4047814506560e34a0681970af61d1c1d6823f034605d40fa8235065e0ba416280250e1248e43b486690d5610d40898362845f098c11742e985420ac604e81b684c7065c1a484ef0f6508be2de89570126051444883910f6608d48dc4093812608bc0a282b1013a01ea049c22f01265acc131850306550ac60a281bb072a1ecc158416d820a05b2158c6bd028a065c1a482e9013a12c415842e9832e0d2435e91b9279e0ac685d83dd214d08be0a2838d065608bcafb8145036208bc9e7809d2d06010c20184eb0ed20ba41584403828a15f43a28197071a176c3d9815e845f05140d881b50d7a11e2049c541032e08bc04996b3028a089419583952f1e0e3402291b8865f05f41974401a04e05842c4941109961002118c23100c2100c25d81610782173c845440382e2083414b4401901a00021fdc5bd0652000a017c3bd005d027e040809f01b506a635e81a885f70bec42591e4879743842c290d8878b4d740a941558cda05544e843ad832e051439f42b18562452c214915c8487090c1d784a480f706ec022968280cf019c03d436f925204f219ec19d0b3a4ed42cf42ed81b6132402782ec80bb01742de433981ea08fa18cc74502360b1a135c14b02e1038e071801884c3161c84d411f823e0b8c09083188147028c7a742439e7210a479f41a9810205f40044139832e04e447d418582e20fb4121856f030a06a210bcb7524de0e5410b4185833a04040af9243082a061421f41a9800606a49218882835352c40d442438d7a05c41bc84bf2bee15bc1f6802f058a458407a83290f3a07fc11b85db033a1adc9f082890c8e0dbc218826100460ce41c694a129620cf4121826b06d50dbe21f841511050d9e6d480df1fc50ce645688852bae07fa19bc2c501dd0cd65db918113a10afe16782bf05990bc615a82f0865b046c4d8432781d213d4220432186423e2c1ee8f8e86430f8c1d7915c862f0e84450839e854f153cbd6426b8df61aba085c0f5021508761ee8e4683db07b423d41039b722afa049c6bd012608742a0809b0101024e10e85410206024c19c421d843a10f42a09785032e0894195841c843b530c47e82aa800f001c2c2858720a1001e003904e801309ac1d780092121028e1d782a6813f027c051924e813f087424089430a9e06740cb809f0bda100423889a700160eb210ec0f108da279c237863b1b0e036a04ac19d032e02520fec1fd09a1085e8dc95ba83ef) (q (ReplayFast.packedGroup 6 0x24691e8e3518e9020e71a923d03d2080c1bb407d8cf20a72039c4c903f9019e0d5804c80cb04140a1819d02d9016e25285891f1e445c12490f8809b0074033804d03ee16f402d8b7708b65bba02dc04d003a07dc2de806700b6384c5dc405b80ca0274026801d03ee16f40be838708010136041805b003a0194048815d00e602740db88c729122c140fa804d00fa00743d993490f2e4eca03ec71709fe36ac00e822101a202a43d987650f0a03d435285ed023a131a02dc01d00ca02440ae8073013a06dc4638dab00fa52245828221009a01fc098803b02f611dc14d805b076202fc2f18157060e02d460680930ec6101c04193b30166041c3f08857085a10ac1ed865281274dcc7f98709038501f6032809d036e231ca448b050e2e07d4047804d003a0234b6486a726860d3c1aa807d033a05ec14d822b066609ba03ec065013a2c140db88c729120234353801d0b7a01f425d816105ea0954811407da76e0192039c4c528260cac81683b104c216f2032c06508ee00ec9e74065809a250c00e8065023a048c2a081f70b7a1af417a86fb0952087415884f50bda1284abc406583d61af4032406783021594033404d80fa01340b884bb00e5020e00e82ce80e7007403985bc80fb007402685bd279e01ce85385872071019e00e82cc809b00ec1a48477124900e601384db0a81007601c804d003a09ac04e806700e60b9c24f800080e7024c5ba8671004a1d22033c01d04d6013404e8039118e2c142079331004a56ea032d3cf00cd012e0ae803381d204f200ec04d013a01fc295801d029608ec11b83f106b239dc21f83ff082e03bcbab950707160e94384808d2d62037c16d8fe2803b00e40268019013a025c0be84c5003a00cc1f6808301aa0f82019c01d009a025c262804d013a5d5c16294b10072000c3848769006601ca00ec09702fa01340fa802f013a10d421d811d0246019403e8163078e007414f8819022606da00ec11d005e013404b81f5086a10ec0be812300ca01f40b183c70976024401c80030032007402581ab02ae1164084404b823a00bc026809703ea10d421d817d0246019403e8163078e012c12984c5007202740db866908b20d441b2407d809a07d404e803900fa0a7c2ac8099254101f60888115036d019621d8435009a025c0fa802f00fa154c032829f07a60266134826d059101f60128123009a025c25d84c10072000c1c685770356103c37d4065878e009402582530876013404b84c502fa07d401c802f003202742f18553022e0a7c05880d5058a0a3403e856d00ca4a240f2407d809a02740db8351160901ce3ac839080cb15b404680728097048c08e843b086a013404b84c502fa02440fa808f005e00e400c809d01560f4c04c80ef2c4a4a9416282b505461bd43908559004a012c03e897f00c9026601c821f04ee05a410880ad0bda045c39080250ab1025e01c816480fb0234204407381be3f12026c07d009a025c21e81ed0072025c026843d02e2150459c8393072a01f42818abf046e02649e889df036a121c934832100e6099204cc097087a00e459c807d0edd025e026807d007206e4a5980c903764f44463404d80fa013406d80c902fa026421e843b023a048c47c81bb0372013c08680a7111201f402680c9013210f40dd8039003206e4086804f01b605f421d811d024623e405381570ad610d40a5802f05a2077c0e5857102c64e1405480af069a57b408c8299012d029e01c8025290611d418e85090c7a0f2446484df04a600540c9409980fa013406d817d0192026401283952b16520c47c97b2813301f401c8099043e0d64126874d0ed21dba04cc37b00fa013406d817d019200e400c809907260334a5888f9037606e406a8ea30772013c0b581df016203bc15a8b85017a3ee204cc0390ed20de403e804d01b605f401780c9007202640dd81b5086e10c44d9876f2f7a029c11b873b15f20f4c364879a814f032455f876f13be49a41d9409980fa04cc3b7404d8072006403e809902e20bcc25980a7072a0e4c07182e9021e035ca508dcf0c8e095c026410f80722ce206bd22301ae4894005976d04ae51dc1d941018c9a5a6206bc43102e200bc1bc864501ae095c4ef879b046d038e218843707260e540b8802f06f200e403e81ad00f21224912864715f20f4c0558253032604541c680d7abae1dba055c0ab055e03b2053c0990072488c03e81bb0372043403c8489244a029c0c98359049a0be2053c41506b60edca5840998072488c00c807d087a06ec0dc810d00f2122404c80e902fa068c04083690326117c00d8156813300e421e81b900f248943228647091206ec086843b086a052c911807d01320204017811d0246029c0c981c704a623242f68559004a076ca5097a6814f01f400d89df03c9026621e81b902ba122403e84b32265024e31f8a9680fb01f4049823b007216d203ec0390d7a026403e82f28133024c35e80390032029c0b884bf01ae02640c281af117e08dc10b825700ae5ccc95280e302ae2782071c03900325ccc95281572925026601c801901ae06041ac827704a610640b783fb01a64d64ac580e3058a04fca5c8053035a1d6485f80990811038e1648b5107da318c96a40d7830a0352053c03900fb01f4049c039093d01f600f85ce809b5db4912403980721af401c82130262) (ReplayFast.packedGroup 6 0xb540a69373060e009c20a81cb02c501be25f80f080d71e4c175405ba49217b202cc72f0e4e461420387ab040a059a02ac1970a9e0382028c541013d013e15383b080670f6c019403f8b7a00ee00e805e805300ec1ee8028807736741f18ed880530ebc6ca40238aa60e32005c5bd03fe000a004c19d0505001e014800b01d200a40be81a3007600fc0148007001205f40398463004603f402f8921009e020c1b583df0a36083a027c05f031a0a1496f80438106064201fc21300531af4011c03b00be001c00480db02fa0182005c03b00160e7c1d0817d01d20b3416780430046001c07485eb00521b4c6c18515051a09f2011c2cd059e099c20d82d72756008c2ef87b3025d002e01d803f0015010e0be800700120adc11c89bd01f61184039400b82fa00ec00380090086002c4908449059a0b3c02783cd1b064732027cd9b1b324732005c007001205f47b8800b1ee23dcc16682bd00a1010e01d8149059a0b3c027804280a31474792404f800e0adc02790f11709013e003817d057a0a3407b4043807605240038009008600fc7b8404380760524003800b007f021c02f400b82fa3dcc28d8f76800f03a401d804d00161e4c003939d047e062c10c403387d234e2005c03b00161e4c175800708ae00cc04d8009009a124c9d6939d098e0b3416480830716000c246805102061da2019c0090076002c026817100664d143c985cf05d61bea019c03b00860134074866f06dd002e0ce803b009a00ca003c03b009a03a411f80070076013407481a2800f00ecb8c803b013601340058043000e00fc2898381059e1bb42ee80a6807f03a49c9836e800f00ec021800701360134162841705de067c1bf803f2e2a19bc6eb90ef275a0fbcab582b904de052c0f1400b80761e4c17580070136013400484c709264eb400582c51d8e01442e7808480170024003803b0f260bac026809b098e124c9d684610b7a014473b8092800f00ec0268083059e00ec02680e9034600ecb8c8007009a0262003c03b0f260bac02680830012001c15d93db27420c5a003c04d010616f4139809b09c226f4027804300160e7c1d0905f08360b8c19a82bf274e001a027c04d0106026c263849308c24eb407d82bf0d56106c3b4404d82fa026a021c4c3013500ee004803b008605f402684c700e6002ca53404d808605f401d804d03d20c42026d7ed0075010e01d8043157e0094a3a4043801200ec35e80c90086027403396828077015401d804d009e130c35e404f803a0b3c027829505de0e0202ac05502e2002402d80fd007601540398673268a007416787b305f60c9400e82cf059a1ecc3c280591105016e35e803a80ab00ec026c17d0d7900ee004803b009a036c28280c8809b00ec00e80e9007e0274033804d00d611140be81f50636068c2ef9721059a0b3c14887d1022649340464051848a016c02a403b801200ec04e80510119016e12a824f21ce433a02ac055024a091c2c3910e80ab43ac2c3903e80a30144004817d098e118401d81f5011e124c00e81f70b7a027416682cf055a0acc15a87d100b6417c353805504aa097c073806e80ab00740fb85bd03e20154037c11306e20c42028c0090076019c04e807b095100ee06d817d0116028a004c0e9001205f401d806f00fa00740d180910d421aa416780510a2a0c2406182be80a300240be807d003a0b3c3768050812301f400e800901221184037817d00b60b3a03ec0090122118422f8e3500de05f403e805b059e08cc18d819d244a133c02f4083887a05c203ec00900de020c0488e350d5201f2053c7b306e50246004806f01210266074823e812305f4177819e81071a6c25a88ad034d01f601d8c7480df01bc03e82ce80df0074041806f27f9020e041803b00120bcc18d82e5087a2e12041c0090d361adc25a817d0cde020a03ec07d001205f414a808392520c6a03ece350076002425a80e902fa032c062846109fa01f49118c7480fb0674b93847f0412247202dc0e901f61b94bf94051803a0892027c0e906dd00ee004803b02fa03a434d84b50cea03ec26c916d037a0e0201dc00908ee013c03784b7008658dc01d92250c76002c111404f801205f4040846108c65004746831080170a3c14681a68013002c88180088017002c35e804f08ee002401d809a8013002c35e8008809f48f49e7950f2966014402785bc80a30074030805e809f090c02d858908520ebc7c1400ba68238d491e804f0d424f1c9d7807d001601440418e7b0122202c2394091833a11a434b854f04124d4a041c68128ea500434b4051a75e002c9e3819d1c6a48f40288271039e39bca3b8201058d0146282981d275e01e49e3819d1c6a48f40748e7b170a0c9c04c809727660fcc4db8398809f38d491e80e90106140c028804f2a1e52cc17b805b075e13a412582511ec1013e91e8e351cf62e14282850309ea03a40ce80990612025c15f93b3076e35a431d83bd04f217b42398281170a013c048973302e60e5a04cc2cf012f10f40af409188ba0fcc13393b316a2007412984f1074d014604184f5000a09c43408051157e088c4de80fb0d4a02440ce827906064d5a048c50301d20bdc048801d07ce017a048d4b31d1e38d491e82cd057e0f0c20f8091023a009411484aa812313d42b881b50332017a041c08301221a04049d4010621)))) (q (q (ReplayFast.packedGroup 6 0x4402a805b00561b845c9405b80aa015c0e2804f07ee1e1407a82d3000e016202bc0071686001c5ad8057000e016c2d585bc80b7576402cd6a71381015e003801115f5013e0088007009e2bec02a81c50f0a03d40ca92092b4601b4ba097af02221b8c26f80a2809f013c19d805700da5b5c10c404f809e001c2df8b3e80ab0214030404f832a054c1c48e730b7a57641cd82a5201500ce3c280f500e2016a00ec8c7160a06442448132801305f402a4007803a001c0278389001200cc6b595ff18f500ce1c485fd2892200446f8de51d3a3212004c38904e6001c019801d037e16fc6b58603085a214442987f911aa377cb0c80592d55001e0278075003a0e2400382c100ca0044160838901ea2f3c0e38eef0abe101c6b188511de20d0c8c2802b0166554403091e50dda0d5c3ad81a70e9e343c2318008800f01d400e88b50712101c778802b23ca1cf40034075803a013c1ed838900ea0b0445a8c7b1d3a180477782590056358c3aa8361000f001c6124075871203ac63d80658752188a027c01d007f16fc697401d807e00741c480830056101c778403f803a00fc3e3802a807f00741ed8195007e022c0ad403f811200fc4a1801d032a13d40ec80951b0609e201fc203041a3d342de93cf03350076030803f05e600ac0ae860101761354025801d0fee1ff490d8879088611440d882d502361c940278cff08a60b0444d967b1a71013e00884471771012e2d985bc807f020c14b80110056362c5dc81c7032e153c05184d3002200743fd883b0ffa21e405d86011772012caec8cff09da056422886d303620b5408d87252cf60d0469c96b305810076b78842103a234e418c82c08023027403a804f002234bc041803e802301d400e801100ca0eac2d58e0d0b9e084c015409d803a0184032814b003a004404e802b01fe021c618809d005600441f484132669027603280dd2dde084c2e7407580c20072032c011039a079c032807502fa34940eb802b01763ed203ac0dd013a3f7c03a815c813b01d40f38011039a057401581d701763ea203ac0e90139019600e8089032a03740f38f590d8a3fa200ec01d009f58a48c688511c16004200ec03b003a00fe0ae802b00220b7c36984d5007e34bc0278d392d660b0420982e0807f004405d860109aa07041d581d10ac21574290401d810a017c01d801d07ca00fa00ec9430406037401a8cff24ae20243e5801d0a8203a42068d2f0a9e019419e83c108ee01d429284d31bb2028a00ec20d081a34ba008c0a10022017c00e8b432c524634428836d16190286025801101ba104c0508b0c8023012c03196d300be46344288e1100220374031805f08260284606405588be2754001827a80230374008823301662052027c601017606fcb7887f70ffa2004414887911be151c27691bb08a21c9402740038006015204bc003012d031600181628187000c1ae40bf8006049a05ac00306a502c6001822a815f000c0fc40ad80060ca2054c0032dc9029e001899e8147000c2f6409f8006057a04ec003025d016e00184d700b5012e001852b00950266001825307d602aca0b831b1285024e00181a080a311f434d809500a102463658702811f1ecc16e408d830e04a2045c09503510216001831a8107000c0fd4079832e3b1201ec03d02a9015e02b895880db015cb9f406780ce5b0202ec02f01e5015e1e881e0809f065c2bb404d883e146201cc41f041500a61e082fd021a4bdc4e28b1711fd009e16382d508ce12cc97b804e804b000c0cb81010ada531a00cc02505c6006408f874d003a054c39a9012804b35ac00cc8bb16b61ce409082e30e9a007428b4003833a009400c8057006200ec00e818100064a94b9981891162053c0cc40038032067401285cf02e2017416280310ba20bdc7118027001619dc2ee80032c0e43bc91f933f033e12a2001c05d00320674012800307e2173c01c8415087e174417b800b003a06042f085df295a0f1c15686c90f36089c026830f005101760ce802503021d2a013c057003200e420a819d0ba2009417b800b0cee000c1f885cf0bc2177c38b874f087e020c1a58ffd0512009c16440578072067401285cf101e006201cc19d1385009e00c811d101e00741628027009a026c3c992ff046a08cc58b402780320474013402980320b0c02480cf00ad009e114803a804b00642d9803a8033006401283db033a0172012c181004e2ee200cc0250302009c0ce801915f5009e0ce84a2804b009406e8026804b009c01296c5166e009e0c08bb9033a16f4aa988ed10b606047088a7a804b06740d94015832e00940ce854f041a00bc042806d00f200a42f680390426009c00a81470605009e0869237004e02b412940398a9e065c0ce85ed021a022c18180388117067412d82a9094211c2014c079010a01b401281c711de545404586bd0051022e10992c51b1101e6042806d041a06740ee854f032e06c416387470116072c0e485eb004e0c0c03c93730c8a1a6414980290626025c155408b805e0fac0cb85ed09ea0aac219830102c501b6012930f029a071c0d8846700d90216106802f0a9e06741f58197071e105416b808511ae27e40a682aa810b072c1ec407d8aa215ac3b28699019101ee1f582530156505a039c20d005e0c8c1e086a50a9e06749fa83eb032e11fc10984b30542) (q (ReplayFast.packedGroup 5 0xb9a007c213099a02042cc8593024600bc06282ff060e0792005c00b032a030c02480068017001c02480b5000e0fac0ca96ff0016003c552880f246d003e0ca96ff000e0e3c91b81c704a6106402e80ab0789002e1148003801e024c030800309820b542d9800a801f004400b803c8007001c0ca8021005a008c3c98003006227a40208151275a003c6dc970c8063065401680030042008c0038031243219fc275970c807b16fc5e74023805a008400381950006008a016c021005a103c018c0ad000d00b600380210ed21c5c00b8195270e01ac6dc4023abae00f2010c017032a01140358023000e005c0228031004202b43a64023808a008c0308197012612ec04f86fb0b9d008e0308017032a0bac77b802d00450116030804505fa12ec0494045808a018412e8017032a5b6a022c061000e0234022874d004205fc003838f07d60654024963700ce5012022c061000e003c11b83390cee12ec2d0804702fe1c64033874f1cee13aa01ec74d28f60fc40a5810a8063199c0088426802f001c00983590062065413b89e905c6006400b80f88063001c13b81950062026c109939f01320b02018c031007a0b0201fc07b005e024a01ec007083202a413b8195000627a4b1b84eb273d00ce003835900261bd44a582d91f5900c6003825300265d340ca809b116210640549637008a00c4019800706b216fc4ae4033800e0d6437a8033212641947d685bf017200f2019c007002616fc5ad4031801a001c12982c501d900b62608092802f06c41c2865d05f9002608088c8800f0184004803f000e0b743d981370095001e01f8017000e00b42de8e73168500b6027800902ba001c5a18389005a01fc9de80d91fc20162016c007168600241c480312bb206541cf80092bb21e140e3803f032e153c0518231003a060c25f802d04fe5b82018c093007d002600880091771005e3d980b480130184008803f002e015c16083d7000e2bec1fe8785038a065c0ca84072b0a266c4288031230a486c2a780090146134c02d94cb05fa05740198051015e5a8c0488b931382106c06287f50571016ea65832280af00440038afb27fe00fa00bc0170056013e01f808300c1005e0088bd9000e2bec1c488cf0bfe2e1c02782c1002e1ccc4279540809f004401f800715f6518c059838916ee021c19f852b044900fe008804f00ae2f3c01f8f0117b1015e027800700ae016c1c48b6506162d6a02dc00700ae2d0a002c3f3000a086c05f4057811e013e02b80550906016c02783f706624824af28065040e04d403b80c10b66018401881f3018e11fc034892b07e9019602b805b06760b2a02dc0111772) (ReplayFast.packedGroup 4 0x65400682c5073a25f496a400d800600040c880050016174c0cc8007083202a40ca800d005e071c12980ab07a64ae401b80ad050e002400c80d50066240c164803900a601bc63a80bd08120cb47cb400d800e000c00080428013001c12981c7015a000c00081990322065c049809f005e10e4006800f06fa0024051400f832e001c20c8005032a178c2a780a6801b00bc0cb8007083202a40e380050006065400a8a41014e54eca7f8de0800b00140cb800b8002000c003809703210016002800b000e0d64000828700320b02002c0070016576413b825306b2071c000819507d60e3c27582d7014a1164026800502565982005c01100790006030801100160004006803d0006001c00a80728017001c024800d000e002c0a58003032a054c106838300c2009c014843d0ade0074118400d852e002a000c0070016052c0018195038e004c13b80610002054c97b809301060034017802506be01e42e7801f091201f2000c00704ee0434129807100260654000818f001e00fc5a89282801f001c13b8195021a094c0388001031e0b5c1c783eb0016052c07282c5009a0bc40a680b70f0e1d9400d4001800e0fac030827704a6106400981c70016000c0ca95d9002a2694007924300020bb4017843d0156258c1864001800e1a6c000926f087a))) (q (ReplayFast.packedGroup 2 0x2eb2000c00100bd001e00880031772000402f840700c6004457d959d068d001605880038076000600880010016065c01e400180aa001c0568001050e002400c800307d60fb406a80328007002400380ad000600040c88005087a00346c694c1110a034c716400d800e10640548253038e000c0008191000a) (q (ReplayFast.packedGroup 1 0x1600180111772101c0029509002200040318afa800b0044002800702fa000403188530ff200acb448afa800f000c0088001000e1d6c3ac85bd006a) (ReplayFast.packedGroup 0 0x182cd000e00046bc8004800f000c49e8001043e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35827 : (runProg 6 (evenMask 217) (s35827,get4 s35827 0) p35827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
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
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h56 h60 h63 h64 h72 h80 h84 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35827 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7164,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4556,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5357 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2338 45),(R (R Z6176 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u8 Z146 8),Z3682,(R (R Z7438 u16 16) u80 80),(R u8 Z146 8)⟩,⟨(R Z1119 u24 24),(R Z4941 u84 84),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1812 u103 103),(R (R Z5495 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z6394,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z4083,Z7580,(R (R u8 Z376 8) u24 24)⟩,⟨Z1337,(R Z5076 u84 84),Z1337,Z1337⟩,⟨Z1961,Z5666,Z1961,Z1961⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z6672 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z555,(R Z4254 u84 84),Z555,Z555⟩,⟨(R u60 Z1428 60),Z5215,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2188 u108 108),Z5966,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6842,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3505,(R Z7291 u64 64),(R u65 Z30 65)⟩,⟨(R Z931 u84 84),Z4599,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1604 u127 127),(R Z5388 u84 84),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2435,Z6240,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z195 1),Z3761,(R (R Z7457 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1166,Z4972,Z1166,Z1166⟩,⟨Z1830,Z5535,Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6440,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z475,Z4124,Z7689,Z475⟩,⟨Z1357,Z5108,Z1357,Z1357⟩,⟨(R u39 Z1996 39),Z5715,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2939 113),Z6734,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z579,Z4345,Z579,Z579⟩,⟨(R (R Z1465 u84 84) u124 124),Z5242,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2239 u108 108),Z6012,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3207,(R (R Z6933 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,Z7321,(R u65 Z63 65)⟩,⟨(R Z985 u84 84),Z4666,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5433,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z281,Z3817,(R (R (R Z7482 u16 16) u64 64) u80 80),Z281⟩,⟨Z1193,(R (R Z4998 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1857,Z5591,Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z6534,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z499,Z4167,Z7730,Z499⟩,⟨Z1391,Z5143,Z1391,Z1391⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5759,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2989,(R Z6778 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4442,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6068,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3319,(R Z6991 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R (R Z7403 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1042,Z4911,Z1042,Z1042⟩,⟨Z1750,Z5457,Z1750,Z1750⟩,⟨(R u49 Z2526 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u39 Z316 39),Z3880,Z7520,(R u39 Z316 39)⟩,⟨Z1304,Z5040,Z1304,Z1304⟩,⟨Z1924,Z5620,Z1924,Z1924⟩,⟨Z2768,Z6588,Z2768,Z2768⟩⟩,⟨⟨Z522,Z4211,Z7805,Z522⟩,⟨Z1411,(R (R Z5179 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u44 Z2151 44),Z5838,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3041,Z6804,Z3041,Z3041⟩⟩,⟨⟨(R Z720 u80 80),Z4494,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5318 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2321 109),Z6120,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,(R (R Z7076 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3464,Z7177,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4568,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5364 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2358 109),Z6192,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3719,(R (R Z7442 u16 16) u80 80),(R u8 Z159 8)⟩,⟨(R u88 Z1125 88),(R Z4947 u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1817 u103 103),Z5510,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),Z6406,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4095,Z7586,(R u1 Z408 1)⟩,⟨Z1344,(R Z5081 u84 84),Z1344,Z1344⟩,⟨Z1967,Z5675,Z1967,Z1967⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z6692,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z559,(R Z4280 u84 84),Z559,Z559⟩,⟨(R u60 Z1432 60),Z5220,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2199 44),Z5978,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6850,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3525,(R (R Z7297 u16 16) u80 80),Z35⟩,⟨Z936,(R (R Z4607 u56 56) u120 120),Z936,Z936⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5403 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2475,Z6272,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R (R Z7462 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R Z1172 u24 24),Z4977,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1834,Z5542,Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R Z6448 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z482,Z4146,Z7699,Z482⟩,⟨Z1362,Z5117,Z1362,Z1362⟩,⟨(R (R u39 Z2002 39) u47 47),Z5723,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u60 Z2949 60),Z6744,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4355 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1473 29),Z5252,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6020,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z6938 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,Z7347,(R u65 Z67 65)⟩,⟨Z992,(R (R Z4679 u56 56) u120 120),Z992,Z992⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5438,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z291,Z3854,(R (R (R Z7487 u16 16) u64 64) u80 80),Z291⟩,⟨(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),Z5007,(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1250 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z1866 u108 108),Z5599,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2714 113),Z6548,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z503,(R (R Z4175 u56 56) u120 120),Z7738,Z503⟩,⟨Z1395,(R (R Z5153 u56 56) u120 120),Z1395,Z1395⟩,⟨(R u45 Z2084 45),Z5777,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2993 u124 124),(R (R Z6783 u16 16) u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4448,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z5280,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u44 Z2264 44),Z6084,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3333,(R Z7026 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R (R Z7409 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R u93 Z1076 93),(R (R Z4917 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1755,Z5464,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3884,Z7529,(R Z347 u72 72)⟩,⟨Z1317,(R (R Z5052 u56 56) u120 120),Z1317,Z1317⟩,⟨Z1943,Z5633,Z1943,Z1943⟩,⟨Z2778,(R Z6600 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z539,Z4219,Z7840,Z539⟩,⟨Z1416,(R Z5195 u84 84),Z1416,Z1416⟩,⟨Z2170,Z5845,Z2170,Z2170⟩,⟨(R (R Z3048 u124 124) u127 127),Z6812,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z741,Z4506,Z741,Z741⟩,⟨(R u29 Z1510 29),(R Z5330 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2325 109),Z6134,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3412,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R (R Z7197 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z883,(R (R Z4575 u56 56) u120 120),Z883,Z883⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5375 u84 84),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2362 109),Z6210,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z182,Z3735,(R (R Z7447 u16 16) u80 80),Z182⟩,⟨(R u88 Z1135 88),Z4956,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1821,(R (R Z5517 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2589 49),Z6414,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4105 u56 56) u120 120),Z7606,(R u65 Z441 65)⟩,⟨Z1348,Z5090,Z1348,Z1348⟩,⟨Z1972,Z5693,Z1972,Z1972⟩,⟨(R u49 Z2895 49),Z6704,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z563,(R (R (R Z4299 u56 56) u84 84) u120 120),Z563,Z563⟩,⟨Z1442,Z5230,Z1442,Z1442⟩,⟨Z2229,Z5990,Z2229,Z2229⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6873 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3538,(R (R Z7302 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z959,Z4650,Z959,Z959⟩,⟨(R u88 Z1637 88),(R (R (R Z5413 u56 56) u84 84) u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2485 u80 80),(R (R Z6293 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z244,Z3774,(R (R (R Z7467 u16 16) u64 64) u80 80),Z244⟩,⟨(R u88 Z1178 88),Z4984,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u44 Z1838 44),Z5557,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u60 Z2648 60),Z6510,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z488,Z4154,Z7709,Z488⟩,⟨Z1370,Z5127,Z1370,Z1370⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5736,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u60 Z2958 60),(R (R Z6764 u16 16) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z605,Z4383,Z605,Z605⟩,⟨(R u29 Z1478 29),Z5259,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u44 Z2251 44),(R Z6028 u64 64),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R Z6943 u16 16) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,Z7360,(R u65 Z71 65)⟩,⟨Z999,Z4688,Z999,Z999⟩,⟨Z1712,Z5445,Z1712,Z1712⟩,⟨(R u113 Z2517 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3868,Z7495,(R Z295 u72 72)⟩,⟨Z1254,(R (R Z5017 u56 56) u120 120),Z1254,Z1254⟩,⟨(R Z1870 u108 108),Z5608,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,Z6560,Z2731,Z2731⟩⟩,⟨⟨Z507,Z4184,Z7757,Z507⟩,⟨Z1402,Z5160,Z1402,Z1402⟩,⟨(R u109 Z2115 109),Z5796,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2997,(R (R Z6788 u16 16) u80 80),Z2997,Z2997⟩⟩,⟨⟨(R Z693 u16 16),Z4462,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1498 93),Z5296,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2313 109),Z6096,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3341,Z7062,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R (R Z7415 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z1091,Z4927,Z1091,Z1091⟩,⟨Z1761,Z5474,Z1761,Z1761⟩,⟨(R u113 Z2550 113),Z6352,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4054,Z7537,(R (R Z351 u72 72) u103 103)⟩,⟨Z1327,Z5062,Z1327,Z1327⟩,⟨Z1948,(R (R Z5639 u56 56) u120 120),Z1948,Z1948⟩,⟨(R Z2782 u120 120),Z6620,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z544,Z4229,Z544,Z544⟩,⟨(R u60 Z1420 60),(R Z5201 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2180,(R (R Z5864 u56 56) u120 120),Z2180,Z2180⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6830,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R Z750 u47 47),Z4527,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1530 93),(R Z5342 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2330 45),Z6152,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3427,Z7120,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,Z7239,(R u65 Z26 65)⟩,⟨Z908,Z4593,Z908,Z908⟩,⟨(R u93 Z1582 93),(R Z5383 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),Z6224,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3741,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z191 u84 84)⟩,⟨Z1146,(R (R Z4962 u56 56) u120 120),Z1146,Z1146⟩,⟨(R u44 Z1826 44),Z5527,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2603 113),Z6428,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z455,Z4114,(R Z7622 u64 64),Z455⟩,⟨Z1353,(R (R Z5098 u56 56) u120 120),Z1353,Z1353⟩,⟨Z1976,(R (R Z5703 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u113 Z2927 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u44 Z569 44),Z4322,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5237,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2235,Z5998,Z2235,Z2235⟩,⟨Z3199,Z6906,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z43 1)⟩,⟨Z980,Z4656,Z980,Z980⟩,⟨Z1645,Z5424,Z1645,Z1645⟩,⟨(R u49 Z2505 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3810,(R (R Z7477 u16 16) u80 80),(R u8 Z261 8)⟩,⟨(R u88 Z1182 88),Z4989,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1850,(R (R Z5573 u56 56) u120 120),Z1850,Z1850⟩,⟨(R (R Z2677 u84 84) u120 120),Z6520,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z495,Z4163,Z7721,Z495⟩,⟨Z1386,(R (R Z5134 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u8 Z2045 8),(R (R Z5748 u56 56) u120 120),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2965,Z6769,Z2965,Z2965⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z4407 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2255 44),Z6052,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),Z6986,(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,Z7386,(R u1 Z90 1)⟩,⟨Z1009,(R (R Z4714 u56 56) u120 120),Z1009,Z1009⟩,⟨Z1735,(R (R Z5450 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2522,(R (R Z6334 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z300,Z3876,Z7513,Z300⟩,⟨(R u93 Z1286 93),Z5024,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z1905 109),(R (R Z5613 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z6578,Z2754,Z2754⟩⟩,⟨⟨Z511,Z4203,Z7783,Z511⟩,⟨Z1407,Z5173,Z1407,Z1407⟩,⟨Z2133,Z5802,Z2133,Z2133⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z714,Z4486,Z714,Z714⟩,⟨(R u29 Z1502 29),(R (R Z5308 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2317 109),(R (R Z6110 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R (R Z7071 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3675,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z1114,Z4932,Z1114,Z1114⟩,⟨(R u39 Z1770 39),Z5488,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2554 113),Z6368,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4070,Z7555,(R u8 Z360 8)⟩,⟨Z1332,Z5068,Z1332,Z1332⟩,⟨Z1954,Z5656,Z1954,Z1954⟩,⟨(R Z2786 u120 120),Z6660,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z548,(R (R Z4239 u56 56) u120 120),Z548,Z548⟩,⟨Z1424,Z5209,Z1424,Z1424⟩,⟨(R Z2184 u108 108),Z5958,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6837,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4539 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1534 93),(R Z5350 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2334 45),Z6160,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3452,Z7143,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3460,Z7167,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4563,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5358 u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2339 45),Z6178,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u8 Z147 8),Z3684,(R (R Z7439 u16 16) u80 80),(R u8 Z147 8)⟩,⟨(R Z1121 u24 24),(R Z4942 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1813 u103 103),(R (R Z5499 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,Z6396,Z2574,Z2574⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4086,Z7582,(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1341,(R Z5077 u84 84),Z1341,Z1341⟩,⟨Z1962,(R (R Z5668 u56 56) u120 120),Z1962,Z1962⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6676,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z556,(R Z4262 u84 84),Z556,Z556⟩,⟨(R u60 Z1429 60),Z5216,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2189,(R (R Z5970 u16 16) u80 80),Z2189,Z2189⟩,⟨(R (R u60 Z3074 60) u64 64),Z6846,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3506,(R (R Z7293 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z932 u84 84),Z4603,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1606,(R Z5398 u84 84),Z1606,Z1606⟩,⟨(R u44 Z2446 44),Z6258,(R u44 Z2446 44),(R u44 Z2446 44)⟩⟩,⟨⟨(R u1 Z200 1),Z3762,(R (R Z7458 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1167,Z4973,Z1167,Z1167⟩,⟨Z1831,Z5536,Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6442,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z476,(R Z4126 u84 84),Z7691,Z476⟩,⟨Z1358,(R (R Z5111 u56 56) u120 120),Z1358,Z1358⟩,⟨(R (R u39 Z1998 39) u47 47),Z5718,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2942,Z6735,Z2942,Z2942⟩⟩,⟨⟨(R u44 Z580 44),Z4346,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1468 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2240 u108 108),Z6014,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3208,(R (R Z6935 u16 16) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,Z7326,(R u65 Z64 65)⟩,⟨(R Z986 u84 84),Z4673,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5434,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z282,Z3823,(R (R Z7484 u16 16) u80 80),Z282⟩,⟨Z1200,Z5000,Z1200,Z1200⟩,⟨Z1860,Z5592,Z1860,Z1860⟩,⟨(R u49 Z2688 49),Z6536,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z500,Z4168,(R Z7731 u64 64),Z500⟩,⟨Z1392,(R (R Z5144 u56 56) u120 120),Z1392,Z1392⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z5770 u56 56) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2990,(R (R Z6779 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4443,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1491 93),Z5275,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u44 Z2260 44),Z6072,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3320,Z7022,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R (R Z7405 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),Z4914,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,Z5459,Z1751,Z1751⟩,⟨(R u49 Z2527 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3881,(R Z7521 u64 64),(R u39 Z320 39)⟩,⟨Z1307,Z5042,Z1307,Z1307⟩,⟨Z1936,(R (R Z5621 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2769,Z6592,Z2769,Z2769⟩⟩,⟨⟨Z531,Z4215,Z7806,Z531⟩,⟨Z1412,(R (R Z5183 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u44 Z2152 44),(R (R Z5839 u56 56) u120 120),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3045,(R Z6805 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4498 u56 56) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1507 29),(R Z5320 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2322 109),Z6126,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3397,(R (R Z7078 u16 16) u80 80),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R (R Z7191 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4572,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5368 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),Z6196,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z160 8),Z3726,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u8 Z160 8)⟩,⟨(R u88 Z1132 88),(R (R (R Z4948 u56 56) u84 84) u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1818,Z5512,Z1818,Z1818⟩,⟨(R u49 Z2579 49),Z6408,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z429,Z4097,(R Z7587 u64 64),Z429⟩,⟨Z1345,(R Z5083 u84 84),Z1345,Z1345⟩,⟨Z1968,(R (R Z5676 u56 56) u120 120),Z1968,Z1968⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z6694,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z560,(R Z4290 u84 84),Z560,Z560⟩,⟨(R u60 Z1433 60),Z5222,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2205,Z5980,Z2205,Z2205⟩,⟨Z3158,Z6854,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,(R (R Z7298 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z941,(R (R Z4608 u56 56) u120 120),Z941,Z941⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5404 u56 56) u84 84) u120 120),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2482 u108 108),Z6278,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R (R Z7463 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R Z1173 u24 24),Z4979,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u44 Z1835 44),(R (R Z5547 u56 56) u120 120),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2626,Z6496,Z2626,Z2626⟩⟩,⟨⟨Z483,Z4147,Z7702,Z483⟩,⟨Z1365,Z5118,Z1365,Z1365⟩,⟨Z2030,Z5732,Z2030,Z2030⟩,⟨Z2953,Z6748,Z2953,Z2953⟩⟩,⟨⟨Z593,(R (R Z4356 u56 56) u120 120),Z593,Z593⟩,⟨(R u29 Z1474 29),Z5253,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u44 Z2246 44),Z6022,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z6940 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,Z7351,(R u65 Z68 65)⟩,⟨Z993,(R (R Z4680 u56 56) u120 120),Z993,Z993⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5439 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z6317 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z292,Z3860,(R (R (R Z7488 u16 16) u64 64) u80 80),Z292⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R Z5008 u56 56) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1867,Z5601,Z1867,Z1867⟩,⟨(R u113 Z2719 113),Z6552,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z504,(R (R Z4176 u56 56) u120 120),Z7739,Z504⟩,⟨Z1396,Z5155,Z1396,Z1396⟩,⟨(R u45 Z2089 45),(R (R Z5779 u56 56) u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2994 u124 124),(R (R Z6784 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4452,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),Z6088,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,(R (R Z7053 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨(R u93 Z1077 93),Z4923,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1756,Z5466,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3885,Z7533,(R (R Z348 u72 72) u103 103)⟩,⟨Z1318,(R Z5057 u84 84),Z1318,Z1318⟩,⟨Z1945,(R (R Z5634 u56 56) u120 120),Z1945,Z1945⟩,⟨Z2779,Z6606,Z2779,Z2779⟩⟩,⟨⟨Z541,Z4226,(R Z7852 u64 64),Z541⟩,⟨(R u60 Z1417 60),(R Z5196 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2171,(R (R Z5848 u56 56) u120 120),Z2171,Z2171⟩,⟨(R (R Z3050 u124 124) u127 127),Z6816,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4507,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u93 Z1527 93),(R Z5335 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2326 109),Z6136,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3413,Z7082,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R (R Z7199 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z894,(R (R Z4576 u56 56) u120 120),Z894,Z894⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5376 u84 84),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2363 109),Z6212,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3737,(R (R Z7448 u16 16) u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨(R u88 Z1136 88),Z4959,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1822,Z5519,Z1822,Z1822⟩,⟨(R u49 Z2590 49),Z6416,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4106 u56 56) u120 120),Z7618,(R u65 Z446 65)⟩,⟨Z1349,Z5091,Z1349,Z1349⟩,⟨Z1973,(R (R Z5694 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u49 Z2902 49),(R Z6708 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z564,(R (R (R Z4300 u56 56) u84 84) u120 120),Z564,Z564⟩,⟨Z1445,(R (R Z5231 u56 56) u120 120),Z1445,Z1445⟩,⟨Z2230,Z5992,Z2230,Z2230⟩,⟨(R Z3183 u61 61),(R (R Z6886 u16 16) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3540,(R (R Z7303 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z960,Z4651,Z960,Z960⟩,⟨Z1639,Z5418,Z1639,Z1639⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6294 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z247,Z3793,(R (R Z7474 u16 16) u80 80),Z247⟩,⟨(R u88 Z1179 88),Z4985,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1845,(R (R Z5568 u56 56) u120 120),Z1845,Z1845⟩,⟨(R Z2651 u56 56),Z6512,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z489,Z4155,Z7710,Z489⟩,⟨Z1377,Z5131,Z1377,Z1377⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5738,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u60 Z2959 60),Z6765,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4386,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5261,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6036,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z6944 u16 16) u80 80),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3615,Z7364,Z87⟩,⟨Z1003,(R (R Z4694 u56 56) u120 120),Z1003,Z1003⟩,⟨Z1729,Z5447,Z1729,Z1729⟩,⟨(R u113 Z2518 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3873,Z7496,(R Z296 u72 72)⟩,⟨(R u29 Z1255 29),Z5019,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1871,Z5610,Z1871,Z1871⟩,⟨Z2734,Z6562,Z2734,Z2734⟩⟩,⟨⟨Z508,Z4194,(R Z7758 u64 64),Z508⟩,⟨Z1403,(R (R Z5161 u56 56) u120 120),Z1403,Z1403⟩,⟨(R u109 Z2116 109),Z5797,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2998 u124 124),(R (R Z6789 u16 16) u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4463,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),Z5298,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2314 109),(R Z6100 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3351,Z7066,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R (R Z7417 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1095,Z4928,Z1095,Z1095⟩,⟨Z1762,Z5475,Z1762,Z1762⟩,⟨(R u113 Z2551 113),Z6358,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4055,Z7552,(R Z352 u103 103)⟩,⟨Z1328,Z5064,Z1328,Z1328⟩,⟨Z1950,(R (R Z5643 u56 56) u120 120),Z1950,Z1950⟩,⟨(R Z2783 u120 120),Z6624,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z545,Z4231,Z545,Z545⟩,⟨Z1421,(R Z5202 u84 84),Z1421,Z1421⟩,⟨Z2181,(R (R Z5894 u16 16) u80 80),Z2181,Z2181⟩,⟨(R u60 Z3056 60),Z6831,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z767,Z4531,Z767,Z767⟩,⟨(R u93 Z1531 93),(R Z5343 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2331 45),Z6154,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3428,Z7122,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,Z7246,(R u65 Z27 65)⟩,⟨Z926,Z4595,Z926,Z926⟩,⟨(R u93 Z1590 93),(R Z5384 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),Z6226,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3756,(R (R Z7453 u16 16) u80 80),(R (R Z192 u72 72) u84 84)⟩,⟨Z1148,Z4964,Z1148,Z1148⟩,⟨(R u44 Z1827 44),(R (R Z5528 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2604 113),Z6434,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z459,Z4115,Z7624,Z459⟩,⟨Z1354,Z5100,Z1354,Z1354⟩,⟨(R u39 Z1983 39),Z5708,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2928 113),Z6720,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z573,Z4326,Z573,Z573⟩,⟨(R Z1462 u124 124),Z5238,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2236 u108 108),Z6000,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3202,Z6911,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3566,Z7307,(R u1 Z44 1)⟩,⟨Z982,(R (R Z4658 u56 56) u120 120),Z982,Z982⟩,⟨(R u88 Z1647 88),(R (R Z5427 u56 56) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2506 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3811,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u8 Z262 8)⟩,⟨(R u88 Z1183 88),Z4991,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1851,(R (R Z5577 u56 56) u120 120),Z1851,Z1851⟩,⟨(R (R Z2678 u84 84) u124 124),Z6524,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z496,Z4164,(R Z7722 u64 64),Z496⟩,⟨Z1388,Z5136,Z1388,Z1388⟩,⟨(R u8 Z2048 8),Z5754,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2978,Z6770,Z2978,Z2978⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z4408 u56 56) u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),Z5266,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6058,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R (R Z3316 u120 120) u124 124),Z6987,(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R (R Z7398 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R Z1010 u24 24),(R (R Z4715 u56 56) u120 120),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1736,Z5452,Z1736,Z1736⟩,⟨(R u49 Z2523 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3877,Z7516,(R u8 Z308 8)⟩,⟨(R u93 Z1287 93),(R (R Z5025 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z1906 109),Z5615,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2755 u56 56),Z6580,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z512,Z4206,Z7784,Z512⟩,⟨Z1408,(R (R Z5174 u56 56) u120 120),Z1408,Z1408⟩,⟨Z2136,(R (R Z5803 u56 56) u120 120),Z2136,Z2136⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6793,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z715,Z4487,Z715,Z715⟩,⟨(R u29 Z1503 29),(R Z5314 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2318 109),(R (R Z6112 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3392,(R (R Z7072 u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3677,(R (R Z7434 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R Z1116 u24 24),(R (R Z4933 u56 56) u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1789,(R (R Z5490 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2555 113),Z6378,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4074,(R Z7556 u64 64),(R u8 Z366 8)⟩,⟨Z1333,(R (R Z5069 u56 56) u120 120),Z1333,Z1333⟩,⟨Z1956,Z5657,Z1956,Z1956⟩,⟨Z2787,Z6664,Z2787,Z2787⟩⟩,⟨⟨Z550,(R (R Z4240 u56 56) u120 120),Z550,Z550⟩,⟨Z1425,Z5211,Z1425,Z1425⟩,⟨(R Z2185 u108 108),Z5960,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z6838 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4540 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5352 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2335 45),Z6162,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3454,(R Z7151 u64 64),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3462,(R Z7171 u64 64),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4564,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z6182,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u8 Z148 8),Z3688,(R (R Z7440 u16 16) u80 80),(R u8 Z148 8)⟩,⟨(R u88 Z1122 88),(R Z4943 u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1814 u103 103),(R (R Z5504 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,(R Z6398 u64 64),Z2575,Z2575⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4087,Z7583,(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1342,(R Z5078 u84 84),Z1342,Z1342⟩,⟨Z1963,Z5673,Z1963,Z1963⟩,⟨(R (R Z2835 u120 120) u127 127),Z6680,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z557,(R Z4270 u84 84),Z557,Z557⟩,⟨Z1430,Z5217,Z1430,Z1430⟩,⟨(R u44 Z2197 44),(R (R Z5972 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6847 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3510,(R (R Z7294 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z933 u84 84),(R (R Z4605 u56 56) u120 120),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5399 u56 56) u84 84) u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6260,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R (R Z7459 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R Z1169 u24 24),Z4974,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u44 Z1832 44),Z5537,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2615 113),Z6444,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z478,Z4138,Z7695,Z478⟩,⟨Z1359,Z5113,Z1359,Z1359⟩,⟨(R (R u39 Z1999 39) u47 47),Z5720,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2946,Z6737,Z2946,Z2946⟩⟩,⟨⟨(R u44 Z581 44),Z4347,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1470 29),Z5245,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨Z3209,(R (R Z6936 u16 16) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,Z7344,(R u65 Z65 65)⟩,⟨Z988,(R (R Z4677 u56 56) u120 120),Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5436,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,Z3830,(R (R (R Z7485 u16 16) u64 64) u80 80),Z283⟩,⟨(R u88 Z1229 88),Z5003,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1863,(R (R Z5594 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z6540,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z501,Z4170,Z7733,Z501⟩,⟨Z1393,Z5146,Z1393,Z1393⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5772,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2991,(R (R Z6780 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4446,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),Z5278,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6078,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3323,Z7024,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R (R Z7406 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1065,Z4915,Z1065,Z1065⟩,⟨Z1752,(R (R Z5460 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u49 Z2528 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z340,Z3882,Z7522,Z340⟩,⟨Z1309,(R (R Z5043 u56 56) u120 120),Z1309,Z1309⟩,⟨Z1937,Z5623,Z1937,Z1937⟩,⟨Z2770,Z6594,Z2770,Z2770⟩⟩,⟨⟨Z534,Z4216,Z7834,Z534⟩,⟨Z1413,(R (R Z5188 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2156,Z5841,Z2156,Z2156⟩,⟨(R (R Z3046 u124 124) u127 127),Z6807,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z722,(R (R Z4499 u56 56) u120 120),Z722,Z722⟩,⟨(R u29 Z1508 29),(R Z5322 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2323 109),Z6130,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3399,(R (R Z7079 u16 16) u80 80),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R (R Z7192 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4573 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2360 109),Z6200,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z165,Z3729,(R (R Z7444 u16 16) u80 80),Z165⟩,⟨(R u88 Z1133 88),(R Z4950 u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1819,Z5514,Z1819,Z1819⟩,⟨(R u49 Z2586 49),Z6410,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4099,Z7588,(R u65 Z434 65)⟩,⟨Z1346,(R (R (R Z5084 u56 56) u84 84) u120 120),Z1346,Z1346⟩,⟨Z1969,Z5687,Z1969,Z1969⟩,⟨(R (R Z2839 u103 103) u127 127),Z6696,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z561,(R Z4296 u84 84),Z561,Z561⟩,⟨Z1434,Z5225,Z1434,Z1434⟩,⟨Z2209,Z5986,Z2209,Z2209⟩,⟨(R (R Z3180 u61 61) u64 64),Z6857,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R (R Z7299 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z957,Z4615,Z957,Z957⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z5408 u56 56) u84 84) u120 120),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6284,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,(R (R Z7464 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u88 Z1175 88),Z4980,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u44 Z1836 44),Z5552,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2628,Z6500,Z2628,Z2628⟩⟩,⟨⟨Z485,Z4151,Z7703,Z485⟩,⟨Z1368,(R (R Z5123 u56 56) u120 120),Z1368,Z1368⟩,⟨(R u39 Z2031 39),Z5733,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2956,(R (R Z6749 u16 16) u80 80),Z2956,Z2956⟩⟩,⟨⟨Z594,Z4362,Z594,Z594⟩,⟨(R u29 Z1475 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6024,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z6941 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R Z7352 u64 64),(R u65 Z69 65)⟩,⟨Z997,Z4686,Z997,Z997⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5441,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z293,Z3861,Z7490,Z293⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),Z5014,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z1868 u108 108),(R (R Z5604 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2720 113),Z6556,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z505,Z4182,Z7742,Z505⟩,⟨Z1400,Z5158,Z1400,Z1400⟩,⟨(R u45 Z2090 45),Z5781,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2995 u124 124),(R (R Z6785 u16 16) u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z671,(R (R Z4453 u56 56) u120 120),Z671,Z671⟩,⟨(R u93 Z1496 93),Z5283,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2301 45),Z6092,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3337,Z7057,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R (R Z7412 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z4924,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1759,Z5467,Z1759,Z1759⟩,⟨(R u49 Z2532 49),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3886,Z7535,(R (R Z349 u72 72) u103 103)⟩,⟨Z1321,Z5058,Z1321,Z1321⟩,⟨Z1946,Z5636,Z1946,Z1946⟩,⟨Z2780,Z6608,Z2780,Z2780⟩⟩,⟨⟨Z542,Z4227,Z542,Z542⟩,⟨Z1418,(R Z5197 u84 84),Z1418,Z1418⟩,⟨Z2172,(R (R Z5853 u56 56) u120 120),Z2172,Z2172⟩,⟨(R Z3051 u127 127),(R Z6817 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4518,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1528 93),(R (R (R Z5336 u56 56) u84 84) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2328 109),Z6146,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3417,Z7089,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R (R Z7200 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z906,Z4583,Z906,Z906⟩,⟨(R u93 Z1580 93),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2364 109),Z6216,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z189 u72 72),Z3738,(R (R Z7450 u16 16) u80 80),(R Z189 u72 72)⟩,⟨(R u88 Z1137 88),Z4960,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u44 Z1823 44),Z5525,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2591 49),Z6418,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4107 u56 56) u120 120),Z7620,(R u65 Z447 65)⟩,⟨Z1351,Z5096,Z1351,Z1351⟩,⟨Z1974,(R (R Z5698 u56 56) u120 120),Z1974,Z1974⟩,⟨(R Z2916 u61 61),(R Z6712 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z565,(R Z4306 u84 84),Z565,Z565⟩,⟨Z1451,Z5235,Z1451,Z1451⟩,⟨Z2231,Z5994,Z2231,Z2231⟩,⟨Z3195,Z6890,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3543,(R (R Z7304 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z962,Z4652,Z962,Z962⟩,⟨(R u88 Z1641 88),Z5420,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6296 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z249 8),Z3794,(R (R Z7475 u16 16) u80 80),(R u8 Z249 8)⟩,⟨(R u88 Z1180 88),Z4986,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1847,Z5570,Z1847,Z1847⟩,⟨(R (R Z2675 u120 120) u124 124),Z6516,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z491,Z4156,Z7718,Z491⟩,⟨Z1380,Z5132,Z1380,Z1380⟩,⟨(R u39 (R u8 Z2039 8) 39),(R (R Z5739 u56 56) u120 120),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u60 Z2962 60),Z6766,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4395,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z5262,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u44 Z2253 44),(R (R Z6042 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z7371,Z88⟩,⟨Z1004,(R (R Z4695 u56 56) u120 120),Z1004,Z1004⟩,⟨Z1733,Z5448,Z1733,Z1733⟩,⟨(R u113 Z2519 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3874,Z7498,(R Z297 u72 72)⟩,⟨(R u29 Z1261 29),Z5022,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5611,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2744,Z6564,Z2744,Z2744⟩⟩,⟨⟨Z509,Z4195,Z7770,Z509⟩,⟨Z1404,Z5163,Z1404,Z1404⟩,⟨(R u109 Z2121 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,(R (R Z6790 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z695 u16 16),Z4470,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1500,(R (R Z5299 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2315 109),Z6102,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3352,(R (R Z7068 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R (R Z7420 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1102,Z4930,Z1102,Z1102⟩,⟨Z1763,Z5476,Z1763,Z1763⟩,⟨(R u113 Z2552 113),Z6362,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4058 u84 84),Z7553,(R u8 Z354 8)⟩,⟨Z1329,Z5066,Z1329,Z1329⟩,⟨Z1951,Z5645,Z1951,Z1951⟩,⟨(R Z2784 u120 120),Z6656,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z546,Z4232,Z546,Z546⟩,⟨(R u60 Z1422 60),(R Z5203 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2182,Z5954,Z2182,Z2182⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6833,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z768,Z4536,Z768,Z768⟩,⟨(R u93 Z1532 93),(R Z5345 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2332 45),Z6156,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3434,Z7125,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R Z7247 u64 64),(R u65 Z28 65)⟩,⟨Z927,Z4596,Z927,Z927⟩,⟨(R u93 Z1591 93),(R Z5385 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3758,(R (R Z7455 u16 16) u80 80),(R (R Z193 u72 72) u84 84)⟩,⟨Z1161,Z4967,Z1161,Z1161⟩,⟨Z1828,Z5532,Z1828,Z1828⟩,⟨(R u113 Z2605 113),Z6436,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z471,Z4122,(R Z7632 u64 64),Z471⟩,⟨Z1355,Z5103,Z1355,Z1355⟩,⟨(R u39 Z1984 39),Z5712,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2933 113),Z6732,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 Z574 44),Z4331,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5240,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2237 u108 108),Z6006,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3205,(R (R Z6917 u16 16) u80 80),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,Z7309,(R u1 Z45 1)⟩,⟨(R Z983 u84 84),(R (R Z4659 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u88 Z1650 88),Z5429,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2507 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3813,(R (R Z7480 u16 16) u80 80),(R u8 Z263 8)⟩,⟨(R u88 Z1184 88),Z4996,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1854,(R (R Z5582 u56 56) u120 120),Z1854,Z1854⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6528,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z497,Z4165,Z7724,Z497⟩,⟨Z1389,Z5139,Z1389,Z1389⟩,⟨Z2067,Z5755,Z2067,Z2067⟩,⟨Z2979,Z6771,Z2979,Z2979⟩⟩,⟨⟨Z618,Z4422,Z618,Z618⟩,⟨(R u93 Z1488 93),Z5270,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u44 Z2257 44),Z6060,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3317,Z6989,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R (R Z7400 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z1014 u24 24),(R (R Z4716 u56 56) u120 120),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1737,Z5454,Z1737,Z1737⟩,⟨(R u49 Z2524 49),(R (R Z6337 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3878,Z7517,(R u39 (R u8 Z309 8) 39)⟩,⟨(R u93 Z1292 93),Z5036,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z1917 109),Z5618,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2757 u56 56),Z6584,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z518,Z4208,Z7785,Z518⟩,⟨Z1409,Z5176,Z1409,Z1409⟩,⟨(R u44 Z2140 44),(R (R Z5807 u56 56) u120 120),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u60 Z3009 60),Z6795,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4490,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1504 29),(R Z5315 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2319 109),Z6114,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3393,(R (R Z7073 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z139,Z3679,(R (R Z7435 u16 16) u80 80),Z139⟩,⟨(R Z1117 u24 24),(R Z4939 u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1799,Z5492,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z6386,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4075,Z7562,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1335,Z5071,Z1335,Z1335⟩,⟨Z1957,Z5658,Z1957,Z1957⟩,⟨(R u63 (R u39 Z2801 39) 63),Z6666,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z551,Z4246,Z551,Z551⟩,⟨(R u60 Z1426 60),Z5212,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2186 u108 108),Z5962,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3067 60),Z6839,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4547,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1536 93),(R Z5353 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2336 45),(R (R Z6173 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3455,Z7160,Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3463,(R (R Z7173 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4567,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5363 u84 84),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2357 109),Z6184,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z158 8),Z3707,(R (R Z7441 u16 16) u80 80),(R u8 Z158 8)⟩,⟨(R u88 Z1124 88),(R Z4945 u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1815,Z5509,Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R Z6400 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4094,Z7585,(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1343,(R Z5079 u84 84),Z1343,Z1343⟩,⟨Z1966,Z5674,Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),Z6690,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z558,(R Z4274 u84 84),Z558,Z558⟩,⟨(R u60 Z1431 60),(R (R Z5218 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u44 Z2198 44),Z5974,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6848,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3512,(R (R Z7296 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z934,(R (R Z4606 u56 56) u120 120),Z934,Z934⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5401 u84 84),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2469,Z6270,Z2469,Z2469⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z226 65)⟩,⟨(R Z1171 u24 24),(R (R Z4975 u56 56) u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u44 Z1833 44),Z5540,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2616 113),(R Z6446 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z480,Z4142,Z7697,Z480⟩,⟨Z1360,Z5116,Z1360,Z1360⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z5721 u56 56) u120 120),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u60 Z2947 60),Z6742,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4354 u56 56) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1471 29),Z5247,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u44 Z2243 44),Z6018,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6937 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,Z7345,(R u65 Z66 65)⟩,⟨Z991,(R (R Z4678 u56 56) u120 120),Z991,Z991⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5437,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,Z3841,(R (R Z7486 u16 16) u80 80),Z290⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),Z5005,(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R Z1865 u108 108),Z5598,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2713 113),Z6546,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z502,(R (R Z4174 u56 56) u120 120),Z7735,Z502⟩,⟨Z1394,Z5150,Z1394,Z1394⟩,⟨Z2083,(R (R Z5775 u56 56) u120 120),Z2083,Z2083⟩,⟨Z2992,(R (R Z6782 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4447,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),Z5279,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6080,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3328,Z7025,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R (R Z7408 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R u93 Z1070 93),Z4916,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1753,Z5462,Z1753,Z1753⟩,⟨(R u49 Z2529 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z343,Z3883,Z7525,Z343⟩,⟨Z1315,(R (R Z5047 u56 56) u120 120),Z1315,Z1315⟩,⟨Z1940,Z5632,Z1940,Z1940⟩,⟨Z2777,Z6596,Z2777,Z2777⟩⟩,⟨⟨Z536,Z4218,Z7838,Z536⟩,⟨Z1414,(R Z5194 u84 84),Z1414,Z1414⟩,⟨Z2161,(R (R Z5843 u56 56) u120 120),Z2161,Z2161⟩,⟨(R (R Z3047 u124 124) u127 127),Z6810,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z724,(R (R Z4500 u56 56) u120 120),Z724,Z724⟩,⟨(R u29 Z1509 29),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2324 109),Z6132,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3410,(R (R Z7080 u16 16) u80 80),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R (R Z7196 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4574 u56 56) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5373 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2361 109),Z6204,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z176,Z3733,(R (R Z7445 u16 16) u80 80),Z176⟩,⟨(R u88 Z1134 88),Z4952,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u44 Z1820 44),Z5516,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2588 49),Z6412,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4104,Z7599,(R u65 Z440 65)⟩,⟨Z1347,Z5088,Z1347,Z1347⟩,⟨Z1971,(R (R Z5689 u56 56) u120 120),Z1971,Z1971⟩,⟨Z2893,(R Z6700 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z562,(R (R (R Z4298 u56 56) u84 84) u120 120),Z562,Z562⟩,⟨Z1440,Z5229,Z1440,Z1440⟩,⟨(R Z2215 u47 47),Z5988,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3181 u61 61) u64 64),Z6872,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R (R Z7301 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z958,Z4649,Z958,Z958⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5410 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6286,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,(R (R Z7466 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R u88 Z1177 88),Z4981,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1837,(R (R Z5555 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u60 Z2642 60),Z6504,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z486,Z4152,Z7706,Z486⟩,⟨Z1369,Z5125,Z1369,Z1369⟩,⟨(R u39 Z2032 39),(R (R Z5734 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u60 Z2957 60),(R Z6763 u64 64),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z599,Z4374,Z599,Z599⟩,⟨(R u29 Z1477 29),Z5258,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z6026 u64 64),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3306,(R (R Z6942 u16 16) u80 80),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7353,(R u65 Z70 65)⟩,⟨Z998,Z4687,Z998,Z998⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5443,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3866,Z7492,(R Z294 u72 72)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),Z5015,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u120 120)⟩,⟨(R Z1869 u108 108),Z5606,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2726 113),Z6558,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z506,Z4183,Z7745,Z506⟩,⟨Z1401,Z5159,Z1401,Z1401⟩,⟨(R u109 Z2110 109),(R (R Z5784 u56 56) u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2996 u124 124),(R (R Z6787 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4454 u56 56) u120 120),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6094,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3339,Z7059,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R (R Z7414 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u93 Z1083 93),Z4926,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1760,(R (R Z5469 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u113 Z2549 113),Z6350,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4050,Z7536,(R (R Z350 u72 72) u103 103)⟩,⟨Z1322,Z5060,Z1322,Z1322⟩,⟨Z1947,Z5638,Z1947,Z1947⟩,⟨(R Z2781 u120 120),Z6612,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z543,Z4228,Z543,Z543⟩,⟨Z1419,(R Z5199 u84 84),Z1419,Z1419⟩,⟨Z2179,(R (R Z5858 u56 56) u120 120),Z2179,Z2179⟩,⟨(R u60 Z3054 60),Z6829,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4519,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1529 93),(R Z5341 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2329,Z6148,Z2329,Z2329⟩,⟨Z3424,Z7101,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z907,Z4584,Z907,Z907⟩,⟨(R u93 Z1581 93),(R Z5380 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2365 109),Z6220,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3739,(R (R Z7451 u16 16) u80 80),(R (R Z190 u72 72) u84 84)⟩,⟨Z1140,Z4961,Z1140,Z1140⟩,⟨Z1824,Z5526,Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z6426,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4108 u56 56) u120 120),Z7621,(R u65 Z452 65)⟩,⟨Z1352,Z5097,Z1352,Z1352⟩,⟨Z1975,Z5700,Z1975,Z1975⟩,⟨(R u113 Z2921 113),Z6714,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,Z4318,Z567,Z567⟩,⟨(R Z1460 u84 84),Z5236,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2232,Z5996,Z2232,Z2232⟩,⟨Z3197,(R (R Z6902 u16 16) u80 80),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R (R Z7305 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z979,Z4655,Z979,Z979⟩,⟨(R u88 Z1643 88),Z5421,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2495 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z255,Z3799,(R (R Z7476 u16 16) u80 80),Z255⟩,⟨(R u88 Z1181 88),(R (R Z4987 u56 56) u120 120),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1848,Z5572,Z1848,Z1848⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6518,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z492,Z4162,Z7720,Z492⟩,⟨Z1383,Z5133,Z1383,Z1383⟩,⟨(R u8 Z2043 8),(R (R Z5743 u56 56) u120 120),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2964,Z6768,Z2964,Z2964⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4406 u56 56) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z5263,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R (R Z6044 u16 16) u80 80),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R Z3314 u120 120) u127 127),Z6984,(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,Z7375,(R u1 Z89 1)⟩,⟨Z1005,(R (R Z4696 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1734,Z5449,Z1734,Z1734⟩,⟨(R u113 Z2521 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3875,(R Z7500 u64 64),(R Z299 u72 72)⟩,⟨(R u93 Z1281 93),Z5023,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5612,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2753,Z6572,Z2753,Z2753⟩⟩,⟨⟨Z510,Z4202,Z7773,Z510⟩,⟨Z1406,Z5172,Z1406,Z1406⟩,⟨(R u109 Z2122 109),Z5800,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z6791 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z696,Z4475,Z696,Z696⟩,⟨(R u29 Z1501 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2316 109),Z6106,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,(R (R Z7069 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R (R Z7421 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1113,Z4931,Z1113,Z1113⟩,⟨Z1765,(R (R Z5477 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2553 113),Z6366,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4062,Z7554,(R u8 Z357 8)⟩,⟨Z1330,Z5067,Z1330,Z1330⟩,⟨Z1953,(R (R Z5648 u56 56) u120 120),Z1953,Z1953⟩,⟨Z2785,Z6658,Z2785,Z2785⟩⟩,⟨⟨Z547,(R (R Z4238 u56 56) u120 120),Z547,Z547⟩,⟨(R u60 Z1423 60),(R (R (R Z5204 u56 56) u84 84) u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2183 u108 108),Z5956,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3061 60),Z6835,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4538 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1533 93),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2333 45),Z6158,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3451,Z7126,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3503,Z7281,(R u65 Z29 65)⟩,⟨(R Z930 u84 84),Z4598,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1593 93),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z6236 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z194,Z3759,(R (R Z7456 u16 16) u80 80),Z194⟩,⟨Z1165,Z4970,Z1165,Z1165⟩,⟨(R u44 Z1829 44),Z5533,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2612 113),Z6438,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z472,Z4123,Z7688,Z472⟩,⟨Z1356,Z5104,Z1356,Z1356⟩,⟨(R u39 Z1987 39),(R (R Z5713 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2934 113),(R (R Z6733 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u44 Z575 44),Z4342,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5241,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2238 u108 108),Z6008,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3206,(R (R Z6932 u16 16) u80 80),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,Z7314,(R u65 Z62 65)⟩,⟨(R Z984 u84 84),(R (R Z4660 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1655 u80 80),Z5432,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2508 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3816,(R (R Z7481 u16 16) u80 80),Z267⟩,⟨Z1186,Z4997,Z1186,Z1186⟩,⟨Z1856,Z5587,Z1856,Z1856⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z6532 u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z498,Z4166,Z7728,Z498⟩,⟨Z1390,Z5141,Z1390,Z1390⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5757 u56 56) u120 120),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2982,Z6773,Z2982,Z2982⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4431,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),Z5271,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6064,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3318,Z6990,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R (R Z7402 u16 16) u80 80),(R u1 Z99 1)⟩,⟨(R Z1015 u24 24),Z4907,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1749,Z5455,Z1749,Z1749⟩,⟨(R u49 Z2525 49),(R (R Z6338 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3879,Z7519,(R u39 (R u8 Z310 8) 39)⟩,⟨(R u93 Z1293 93),(R (R Z5038 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1920 u103 103),Z5619,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2759,Z6586,Z2759,Z2759⟩⟩,⟨⟨Z519,Z4210,Z7788,Z519⟩,⟨Z1410,Z5178,Z1410,Z1410⟩,⟨(R u44 Z2150 44),(R (R Z5812 u56 56) u120 120),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3018 63),Z6800,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z719 u80 80),Z4492,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5317 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2320 109),Z6118,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3394,(R (R Z7074 u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z141,Z3680,(R (R Z7436 u16 16) u80 80),Z141⟩,⟨(R Z1118 u24 24),(R Z4940 u84 84),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1800,Z5494,Z1800,Z1800⟩,⟨(R u113 Z2557 113),Z6390,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4078,Z7579,(R (R u8 Z375 8) u16 16)⟩,⟨Z1336,(R Z5073 u84 84),Z1336,Z1336⟩,⟨Z1960,(R (R Z5659 u56 56) u120 120),Z1960,Z1960⟩,⟨(R u63 (R u39 Z2804 39) 63),Z6668,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z554,Z4247,Z554,Z554⟩,⟨Z1427,Z5213,Z1427,Z1427⟩,⟨Z2187,Z5964,Z2187,Z2187⟩,⟨(R u60 (R u44 Z3068 44) 60),Z6840,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z776,Z4555,Z776,Z776⟩,⟨Z1553,(R Z5356 u84 84),Z1553,Z1553⟩,⟨(R u45 Z2337 45),(R (R Z6174 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3456,Z7161,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35827 ok35827)
