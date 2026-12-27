import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s37161 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 828752501456273430) (lf 57349)) (node (lf 1062952877763625100) (lf 6715398554930970476572) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027432137) (lf 139650862661696) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867061) (lf 127555698122856) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 110512261111941) (lf 783720904101576748) (lf 1062950678135930916) (lf 110512261111941)) (node (lf 855785096552530070) (lf 1008901985317683246) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1810635) (lf 698139315229851656) (lf 1810635) (lf 1810635)) (node (lf 136905775456473) (lf 17181638811) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 29139004465171) (lf 13087703092) (lf 118761215098928) (lf 29139004465171)) (node (lf 1564735) (lf 9298077842039919706156) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 85221680922638) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 1062924286098440200) (lf 3187075) (lf 3187075))) (node (node (lf 1351843) (lf 13691805772) (lf 9076861042636729712710) (lf 1351843)) (node (lf 40136939708425) (lf 9371810779537410097204) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 1130512369127571492) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506491) (lf 1153049057351761932) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597579) (lf 3441023) (lf 1107967979624464406) (lf 1597579)) (node (lf 1071961176664260750) (lf 819740899323330588) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832836757) (lf 9372062992111659581512) (lf 14832836757) (lf 14832836757)) (node (lf 16980549861) (lf 138004279394372) (lf 16980549861) (lf 16980549861))) (node (node (lf 11610988683) (lf 13087637548) (lf 9002947946860493013028) (lf 11610988683)) (node (lf 1116998273120780468) (lf 1144024267790205000) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321693) (lf 1130517864806744072) (lf 6510321693) (lf 6510321693)) (node (lf 1024123) (lf 1108015261108060268) (lf 1024123) (lf 1024123))) (node (node (lf 188423) (lf 12215148598) (lf 118760544862278) (lf 188423)) (node (lf 17114325167) (lf 8264952088618760306734) (lf 17114325167) (lf 17114325167)) (node (lf 1990891) (lf 1130533258372415502) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 1044953869933412360) (lf 3227913) (lf 3227913))) (node (node (lf 125906229502117) (lf 1597518) (lf 140753059381352) (lf 125906229502117)) (node (lf 128107132035209) (lf 8265105214304626065460) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 108862053597222) (lf 15906726059) (lf 15906726059)) (node (lf 3227975) (lf 1153011674090078222) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 819744752848519196) (lf 972891878788300822) (lf 10000343173)) (node (lf 1482805) (lf 9150503880653881835548) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 139651667968076) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672243) (lf 1044943975603830854) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5301723147) (lf 918829992434565166) (lf 17180426278) (lf 5301723147)) (node (lf 1564851) (lf 1135030262674980960) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 1130481581190922252) (lf 6510338127) (lf 6510338127)) (node (lf 9445872513899808129212) (lf 8707502788712033533960) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 153933104447496) (lf 12885426211) (lf 1107994367903711300) (lf 153933104447496)) (node (lf 1597507) (lf 105564793733166) (lf 1597507) (lf 1597507)) (node (lf 6778560549) (lf 1044920335634071572) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 738667307924226060) (lf 3522845) (lf 3522845))) (node (node (lf 101166412497032) (lf 1144031966183538774) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928551661581) (lf 112162400469046) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 17181138982) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424599) (lf 8781587005880947834894) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4765048839) (lf 94569275613228) (lf 118758261964836) (lf 4765048839)) (node (lf 134702859460757) (lf 138548935098396) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711885015) (lf 139652339056726) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957968363702) (lf 1062963871671484496) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1712269) (lf 819754099167117364) (lf 1108019656671526950) (lf 1712269)) (node (lf 4094074925) (lf 9150395803058917769260) (lf 4094074925) (lf 4094074925)) (node (lf 193520556818524) (lf 118757658820620) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304359002337) (lf 891787497707978760) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14832345229) (lf 13423370312) (lf 972891882009526342) (lf 14832345229)) (node (lf 56630687948871) (lf 9371954891426951331886) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798631) (lf 118757658902550) (lf 7986798631) (lf 7986798631)) (node (lf 3309863) (lf 140749837533196) (lf 3309863) (lf 3309863))) (node (node (lf 33538393350181) (lf 17047249022) (lf 33538393350181) (lf 33538393350181)) (node (lf 61028197556239) (lf 9372062982216054931510) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203773452463) (lf 130852286480432) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342691) (lf 7674584206371291693076) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3449251) (lf 9076536757075279380502) (lf 77978150488493595035746308)) (node (lf 26941189316623) (lf 8264925057125391384604) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 918844280381472840) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 130854233006190) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033271307) (lf 819749701120606252) (lf 936838887815807012) (lf 5033271307)) (node (lf 1107989974287310998) (lf 12080971828) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1827019) (lf 738675560167014408) (lf 1827019) (lf 1827019)) (node (lf 141303956283609) (lf 1071984265065775208) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 29139004465157) (lf 1135006070465912884) (lf 140751447654448) (lf 29139004465157)) (node (lf 8523358271) (lf 117659287601196) (lf 8523358271) (lf 8523358271)) (node (lf 843843) (lf 101165472792590) (lf 843843) (lf 843843)) (node (lf 3293443) (lf 972886380290555912) (lf 3293443) (lf 3293443))) (node (node (lf 29140078338053) (lf 1135019264605519939) (lf 1062968273274765392) (lf 29140078338053)) (node (lf 57729796874309) (lf 918833285265195060) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 1130533259848810532) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408193) (lf 1153052355886694412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1089541) (lf 112163272884259) (lf 118759605059606) (lf 1089541)) (node (lf 167130062790702) (lf 9297978754052024352796) (lf 167130062790702) (lf 167130062790702)) (node (lf 1098999269854691476) (lf 1117004865827618892) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 9298276040563618513076) (lf 138004682096708) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11610988677) (lf 1135014320024813612) (lf 1062968270321975332) (lf 11610988677)) (node (lf 516157) (lf 1117004869049188428) (lf 516157) (lf 516157)) (node (lf 1843421) (lf 1130531058946473992) (lf 1843421) (lf 1843421)) (node (lf 2056435) (lf 1130537662861443182) (lf 2056435) (lf 2056435))) (node (node (lf 5838921751) (lf 1135007172595253302) (lf 1062963873617641552) (lf 5838921751)) (node (lf 175926223028284) (lf 7084369475098456277038) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990819) (lf 140747891392526) (lf 1990819) (lf 1990819)) (node (lf 3195149) (lf 1153049057083326472) (lf 3195149) (lf 3195149))) (node (node (lf 8412490009117514285188) (lf 138546787237955) (lf 140753462034542) (lf 8412490009117514285188)) (node (lf 1044949476249747592) (lf 9371954894725486215220) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9224444023324234301610) (lf 14496784422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457357) (lf 936826793187737614) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074183301) (lf 918841536836894748) (lf 1071975468637208598) (lf 11074183301)) (node (lf 11363716799950764785684) (lf 1008892084881047580) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804250415255) (lf 1135024762163740750) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672215) (lf 1071965573368102982) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 9961593105863866925062) (lf 963865988708352046) (lf 118761215098918) (lf 9961593105863866925062)) (node (lf 1466539) (lf 17047027838) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 1130493675819008012) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544365527102) (lf 7674512142180183867400) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 18790645768) (lf 1116998271643877440) (lf 1062963868517138500) (lf 18790645768)) (node (lf 680003) (lf 918829986730311726) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 137998775926806) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 7674584201973245181964) (lf 3473695) (lf 3473695))) (node (node (lf 1044936279962452104) (lf 1117015863829921888) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130305886871693) (lf 1008906378532208694) (lf 130305886871693) (lf 130305886871693)) (node (lf 1067481769849749676) (lf 10402431024) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3539291) (lf 140751985033230) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10134610055) (lf 100066833752118) (lf 140748494520356) (lf 10134610055)) (node (lf 9002857885867424759956) (lf 9372080982320913285148) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101272265) (lf 139653010145376) (lf 15101272265) (lf 15101272265)) (node (lf 9372058511608756486326) (lf 1130537660848177232) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1543675923) (lf 900827139937992756) (lf 129754720993328) (lf 1543675923)) (node (lf 8389107757) (lf 7896026213243641315372) (lf 8389107757) (lf 8389107757)) (node (lf 15101321433) (lf 1062934733606715404) (lf 15101321433) (lf 15101321433)) (node (lf 141304358772929) (lf 140746615472136) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 157236471513110) (lf 1144024267454660680) (lf 9002947965552190685254) (lf 157236471513110)) (node (lf 98531217821732469624815622) (lf 9372062977818008420398) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 1071941933532561430) (lf 15638257863) (lf 15638257863)) (node (lf 3211569) (lf 140746884153356) (lf 3211569) (lf 3211569))) (node (node (lf 59926672416781) (lf 1144052852273938499) (lf 59926672416781) (lf 59926672416781)) (node (lf 100948774286038799349235726) (lf 7896125303430559924288) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017663150) (lf 135250333057072) (lf 139654017663150) (lf 139654017663150)) (node (lf 3309929) (lf 118759605043220) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 936831191234166806) (lf 1335429)) (node (lf 61026049810447) (lf 9371729701549977747484) (lf 61026049810447) (lf 61026049810447)) (node (lf 1990867) (lf 117661166649416) (lf 1990867) (lf 1990867)) (node (lf 139104664576181) (lf 17181925560) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13624500363) (lf 918828892922937388) (lf 7674737337554715590692) (lf 13624500363)) (node (lf 136901614297269) (lf 918839888374759488) (lf 136901614297269) (lf 136901614297269)) (node (lf 2056403) (lf 137997836484616) (lf 2056403) (lf 2056403)) (node (lf 136905641107641) (lf 1108013062084804712) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99516339626117) (lf 1144021519816441908) (lf 1108015258624950320) (lf 99516339626117)) (node (lf 516143) (lf 9298167914032467279916) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 891797947900542990) (lf 1925349) (lf 1925349)) (node (lf 3416479) (lf 1153030365385375752) (lf 3416479) (lf 3416479))) (node (node (lf 88255274414894044026257412) (lf 1144026468625399884) (lf 8707908152260916215888) (lf 88255274414894044026257412)) (node (lf 119311039013063) (lf 9150503893848021368884) (lf 119311039013063) (lf 119311039013063)) (node (lf 1117020816129425576) (lf 140748495478820) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3547567) (lf 738668406764765198) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 92369916755996) (lf 891795194289618966) (lf 4630585349)) (node (lf 7717953587) (lf 9150449837458353291292) (lf 7717953587) (lf 7717953587)) (node (lf 1761367) (lf 117661435084876) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 138005219033156) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 13758734477) (lf 878300895061114926) (lf 9076861023945032040484) (lf 13758734477)) (node (lf 1007679) (lf 136350717116494) (lf 1007679) (lf 1007679)) (node (lf 1810637) (lf 1130534357481406472) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675216444) (lf 140753864188020) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118209782145159) (lf 900827140743299136) (lf 1108015263054217324) (lf 118209782145159)) (node (lf 12953575609) (lf 8264961095818015064110) (lf 12953575609) (lf 12953575609)) (node (lf 7852597349) (lf 101165472841748) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 1153052355618258952) (lf 3375385) (lf 3375385))) (node (node (lf 10847144912193109418018) (lf 14362632278) (lf 9076870070726705397868) (lf 10847144912193109418018)) (node (lf 5302231115) (lf 7527136373262611120182) (lf 5302231115) (lf 5302231115)) (node (lf 68726792429613) (lf 129752774836262) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178833) (lf 140749837549582) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1543577607) (lf 10469531676) (lf 9076861016248450646038) (lf 1543577607)) (node (lf 134702322573461) (lf 1144000075715428380) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 16912449614) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775308983) (lf 1107994370387132486) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 9597722761) (lf 11678277678) (lf 127557845188646) (lf 9597722761)) (node (lf 2056363) (lf 9297942734051098345516) (lf 2056363) (lf 2056363)) (node (lf 1040479) (lf 101165472776204) (lf 1040479) (lf 1040479)) (node (lf 141304358887615) (lf 1153003977105915912) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1286173) (lf 1144019866924638272) (lf 140751447654468) (lf 1286173)) (node (lf 42336097181701) (lf 963865983540903982) (lf 42336097181701) (lf 42336097181701)) (node (lf 7449944167) (lf 101165137092630) (lf 7449944167) (lf 7449944167)) (node (lf 3195173) (lf 1153011673955860492) (lf 3195173) (lf 3195173))) (node (node (lf 11745468587) (lf 16644333688) (lf 11745468587) (lf 11745468587)) (node (lf 1062963875027697804) (lf 1144014369366589494) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1957999) (lf 114359611818032) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 1153052356020912142) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1122313) (lf 112163273637964) (lf 936838887815643172) (lf 1122313)) (node (lf 1499191) (lf 1008900885806055468) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570696) (lf 139654620758136) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1693419988264583272) (lf 127557845606504) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12013707411) (lf 107214463942708) (lf 114354578554928) (lf 12013707411)) (node (lf 12953559197) (lf 9371810775139363586092) (lf 12953559197) (lf 12953559197)) (node (lf 15101305049) (lf 1098963530625744908) (lf 15101305049) (lf 15101305049)) (node (lf 141303956119745) (lf 118756382998536) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 1843357) (lf 112163272900684) (lf 1062968272603676742) (lf 1843357)) (node (lf 1035945575462789314) (lf 7896026217641687826484) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1108016365787996358) (lf 90170355662884) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3424565) (lf 1153030365653811212) (lf 3424565) (lf 3424565))) (node (node (lf 130303739125901) (lf 1008898685977493532) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750412365) (lf 9371864829330008408128) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852679251) (lf 12349300804) (lf 7852679251) (lf 7852679251)) (node (lf 3309933) (lf 7674737328758622568468) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1335431) (lf 3539325) (lf 140747554996246) (lf 1335431)) (node (lf 130854635823274) (lf 98966515908636) (lf 130854635823274) (lf 130854635823274)) (node (lf 16443449555) (lf 9371954905720602493000) (lf 16443449555) (lf 16443449555)) (node (lf 139104933028021) (lf 138002668585028) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 42334217805837) (lf 963864889196724268) (lf 972891879727824932) (lf 42334217805837)) (node (lf 106115288703145) (lf 963880282695057480) (lf 106115288703145) (lf 106115288703145)) (node (lf 9224371956932425629850) (lf 137997836648456) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136904835801273) (lf 1071986464089030764) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 810733704834072708) (lf 963870386754863158) (lf 114361557975108) (lf 810733704834072708)) (node (lf 12953575599) (lf 9298276000423524368428) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 118757658837006) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 8781587002582412951560) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 123156241842254) (lf 1153051260938453072) (lf 99517145063557)) (node (lf 119310502125705) (lf 1008905279020580916) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117020815994978472) (lf 12349300774) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3293509) (lf 7305649321597894688782) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 878297595318222876) (lf 7674737329858134196246) (lf 2483200005)) (node (lf 16308936883) (lf 9298059818845317169180) (lf 16308936883) (lf 16308936883)) (node (lf 12618104422856248672326) (lf 9150593979034708475980) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 65428660084791) (lf 936857584546742342) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 112711552966797) (lf 900815587817930787) (lf 14495907878) (lf 112711552966797)) (node (lf 1548467) (lf 14362673238) (lf 1548467) (lf 1548467)) (node (lf 14832738461) (lf 1130538755527983112) (lf 14832738461) (lf 14832738461)) (node (lf 141304224653533) (lf 1152998479547695112) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870385950048390) (lf 963875884313002048) (lf 118760543928388) (lf 963870385950048390)) (node (lf 141300197728441) (lf 7527136368864564609070) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315693637) (lf 891797948303196180) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 972859992279531532) (lf 3391773) (lf 3391773))) (node (node (lf 101716168319113) (lf 1135024762163740739) (lf 1153056760509939822) (lf 101716168319113)) (node (lf 1679437) (lf 109963377180726) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 134150821412902) (lf 139104127639725) (lf 139104127639725)) (node (lf 3162451) (lf 140747018371086) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2617368583) (lf 1135014318951071772) (lf 101166075920420) (lf 2617368583)) (node (lf 101716973625493) (lf 123155772080156) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 123159664394326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310323383) (lf 118761215713360) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14026924169) (lf 1135002774548742190) (lf 17181638694) (lf 14026924169)) (node (lf 4362575925) (lf 7527082324569524437036) (lf 4362575925) (lf 4362575925)) (node (lf 139653010940118) (lf 891797947766325260) (lf 139653010940118) (lf 139653010940118)) (node (lf 9445881521099733975230) (lf 972867688592605192) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1279072875734867980) (lf 109964249645128) (lf 17181638724) (lf 1279072875734867980)) (node (lf 11953940559313576148996) (lf 117659421818926) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986864231) (lf 891797948437413910) (lf 7986864231) (lf 7986864231)) (node (lf 3326245) (lf 140746883989516) (lf 3326245) (lf 3326245))) (node (node (lf 15772016811) (lf 16912449603) (lf 15772016811) (lf 15772016811)) (node (lf 61028331806791) (lf 9371954895824997842998) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438094895) (lf 127553751547952) (lf 69826438094895) (lf 69826438094895)) (node (lf 3162467) (lf 972859992816402452) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13490004103) (lf 1597608) (lf 140748494602276) (lf 13490004103)) (node (lf 11437260579116744491030) (lf 900815594260594734) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1007711) (lf 698134917183275016) (lf 1007711) (lf 1007711)) (node (lf 136905775554793) (lf 130856380489838) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7748434236364146507923) (lf 1008913530995081268) (lf 936857579513495600) (lf 7748434236364146507923)) (node (lf 16980091061) (lf 9298059827641410191404) (lf 16980091061) (lf 16980091061)) (node (lf 15101272273) (lf 140754333827084) (lf 15101272273) (lf 15101272273)) (node (lf 1157564759124213952) (lf 891787497708224520) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 303139) (lf 1008918477656555596) (lf 8707908146763358076998) (lf 303139)) (node (lf 1035945575395639430) (lf 9297978767246163886132) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1621353597059760200) (lf 138001058660388) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3506487) (lf 1044953870201847820) (lf 3506487) (lf 3506487))) (node (node (lf 1062952877763674276) (lf 7895981168451274506268) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513254010252525640) (lf 117660629778496) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16309182643) (lf 114361558589520) (lf 16309182643) (lf 16309182643)) (node (lf 3482023) (lf 140751985082388) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3277175) (lf 7305649325995941199894) (lf 286725)) (node (lf 1433647) (lf 7527055294175667142684) (lf 1433647) (lf 1433647)) (node (lf 15101206733) (lf 9298276011418640646208) (lf 15101206733) (lf 15101206733)) (node (lf 68727329300533) (lf 138004280049768) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13490266249) (lf 878297596391964716) (lf 1107986674409717796) (lf 13490266249)) (node (lf 1107989974287311026) (lf 11678318638) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 2056413) (lf 1130484879457419272) (lf 2056413) (lf 2056413)) (node (lf 136905775456441) (lf 17181925592) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1946329093) (lf 1116991674574110772) (lf 1044949469739221040) (lf 1946329093)) (node (lf 4362592311) (lf 9371864818334892130348) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 137998239055886) (lf 876645) (lf 876645)) (node (lf 3195139) (lf 1098953083654275080) (lf 3195139) (lf 3195139))) (node (node (lf 1400995) (lf 1117004868713644108) (lf 1153051260267364422) (lf 1400995)) (node (lf 57729796874311) (lf 7527172400960118521908) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835915945) (lf 118758262923300) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522875) (lf 9003074034455920082956) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1335443) (lf 3506559) (lf 140747555078166) (lf 1335443)) (node (lf 35737416622125) (lf 7896026204447548293148) (lf 35737416622125) (lf 35737416622125)) (node (lf 16443449493) (lf 963882476215320652) (lf 16443449493) (lf 16443449493)) (node (lf 139104664461493) (lf 129752774836292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13758472331) (lf 1116987276527599660) (lf 9076734923155465437220) (lf 13758472331)) (node (lf 1116994424628740264) (lf 963882481718313036) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8389369933) (lf 118757658787848) (lf 8389369933) (lf 8389369933)) (node (lf 1040507) (lf 1130538762238869612) (lf 1040507) (lf 1040507))) (node (node (lf 450583) (lf 12214362166) (lf 1044943977549987910) (lf 450583)) (node (lf 1581121) (lf 98967723868206) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1071941932995690510) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 1062968268442927112) (lf 3293449) (lf 3293449))) (node (node (lf 125906229436549) (lf 136347495546947) (lf 1099008065946943596) (lf 125906229436549)) (node (lf 128107668906121) (lf 117659824472116) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 138001997414438) (lf 16040943819) (lf 16040943819)) (node (lf 3293511) (lf 936826793187655694) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074084997) (lf 864780749122306076) (lf 8560226081394077073430) (lf 11074084997)) (node (lf 64324987297813) (lf 9298077833243826683932) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 9372081008709192351820) (lf 122610110881991) (lf 122610110881991)) (node (lf 136905775538391) (lf 1130531063107223622) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 43433863536651) (lf 918841538044854318) (lf 936857579513495590) (lf 43433863536651)) (node (lf 1564843) (lf 1144037461929738336) (lf 1564843) (lf 1564843)) (node (lf 8523620447) (lf 698139315498287116) (lf 8523620447) (lf 8523620447)) (node (lf 9335178535360133824700) (lf 1152999579059339272) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18790662164) (lf 12886237248) (lf 140750776483908) (lf 18790662164)) (node (lf 565315) (lf 9371810776238875213870) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1062934734143586324) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 828752500785184780) (lf 3359007) (lf 3359007))) (node (node (lf 127555698237604) (lf 15033720928) (lf 127555698237604) (lf 127555698237604)) (node (lf 100344237589254090412032012) (lf 9150503894947532996662) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 17181925414) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490135) (lf 1153035863346249742) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9597689991) (lf 95668787241006) (lf 1044925280483065892) (lf 9597689991)) (node (lf 134702322458773) (lf 139648446742556) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709622509769) (lf 9298276023513268551766) (lf 123709622509769) (lf 123709622509769)) (node (lf 9372063017957968232630) (lf 1130533262801600592) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1712265) (lf 878301994975412276) (lf 140753998102566) (lf 1712265)) (node (lf 4094074909) (lf 9297969755648862617644) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 138003205947404) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002305) (lf 936823494652772360) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8117414155484147122316) (lf 1117002669690388552) (lf 8560226107782356140102) (lf 8117414155484147122316)) (node (lf 47834057990151) (lf 136351119769646) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 1044920335768289302) (lf 6912794663) (lf 6912794663)) (node (lf 3326247) (lf 891789696731480076) (lf 3326247) (lf 3326247))) (node (node (lf 26941055082509) (lf 1135043456478969976) (lf 26941055082509) (lf 26941055082509)) (node (lf 52232104501263) (lf 109964048269376) (lf 52232104501263) (lf 52232104501263)) (node (lf 139654017663206) (lf 138004682096688) (lf 139654017663206) (lf 139654017663206)) (node (lf 3178857) (lf 1062930883167961108) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1153011674626949142) (lf 1106053)) (node (lf 61026184060967) (lf 95667980976156) (lf 61026184060967) (lf 61026184060967)) (node (lf 5839151123) (lf 112163608428616) (lf 5839151123) (lf 5839151123)) (node (lf 16712114419) (lf 138004682702958) (lf 16712114419) (lf 16712114419))) (node (node (lf 9597722763) (lf 864785697394393132) (lf 118758262210596) (lf 9597722763)) (node (lf 1107989974220161174) (lf 900819992307105846) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2056415) (lf 85221278269448) (lf 2056415) (lf 2056415)) (node (lf 141303956283577) (lf 1130534363923857512) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 99516339626131) (lf 1135014320561684532) (lf 129756868476976) (lf 99516339626131)) (node (lf 4228309039) (lf 9150548925446248644652) (lf 4228309039) (lf 4228309039)) (node (lf 843811) (lf 138001058480142) (lf 843811) (lf 843811)) (node (lf 3318163) (lf 8560181037701221892104) (lf 3318163) (lf 3318163))) (node (node (lf 10773348927599370608674) (lf 1135019269370642508) (lf 1071975472529522768) (lf 10773348927599370608674)) (node (lf 44535120437257) (lf 7896125296833490157620) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108474212521) (lf 1071946881670430756) (lf 128108474212521) (lf 128108474212521)) (node (lf 3440961) (lf 6051198666989325418510) (lf 3440961) (lf 3440961)))) (node (node (node (lf 872488965) (lf 117660831105059) (lf 1062950677196406806) (lf 872488965)) (node (lf 167130062790700) (lf 9371765730346996776988) (lf 167130062790700) (lf 167130062790700)) (node (lf 134154915823764) (lf 1135019264605536332) (lf 134154915823764) (lf 134154915823764)) (node (lf 2023543) (lf 134150821412932) (lf 2023543) (lf 2023543))) (node (node (lf 13758472325) (lf 1144008874291871788) (lf 1071975469576732708) (lf 13758472325)) (node (lf 499763) (lf 1144026466813460556) (lf 499763) (lf 499763)) (node (lf 15101305037) (lf 1062934733338279944) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 1108016360619688046) (lf 2056427) (lf 2056427))) (node (node (lf 3691175955) (lf 1135007169977540662) (lf 140751448506448) (lf 3691175955)) (node (lf 1441187619047702576) (lf 7379517380278345973806) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 1130493676355878932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244301) (lf 8781713103371979554824) (lf 3244301) (lf 3244301))) (node (node (lf 8412526037914533249156) (lf 139646433083459) (lf 140753998905462) (lf 8412526037914533249156)) (node (lf 1044953874296258696) (lf 136351522422836) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1941613) (lf 16846094374) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 118756785651726) (lf 3359055) (lf 3359055)))) (node (node (node (lf 738671712145571973) (lf 85767142006812) (lf 140751985098774) (lf 738671712145571973)) (node (lf 11363716799950764670996) (lf 10469621788) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804116164807) (lf 15033172046) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672183) (lf 1130534361642156102) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 11745222795) (lf 963877534318641198) (lf 1062963868517138470) (lf 11745222795)) (node (lf 1466523) (lf 1144052855092527228) (lf 1466523) (lf 1466523)) (node (lf 778327) (lf 85221546704908) (lf 778327) (lf 778327)) (node (lf 115457101795695841518534718) (lf 675614713446580232) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1286299) (lf 1135012670153392192) (lf 1071971067906097220) (lf 1286299)) (node (lf 1630403) (lf 8265060175009817395246) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 85222217875478) (lf 15906676901) (lf 15906676901)) (node (lf 3490079) (lf 972867688861040652) (lf 3490079) (lf 3490079))) (node (node (lf 1400875) (lf 1135030262339436640) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 12214452278) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135037413930401964) (lf 16844881968) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3318163) (lf 1153049057485979662) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 109962438402120) (lf 101166076002340) (lf 13355835527)) (node (lf 9002839869819446395028) (lf 783720904437121068) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711950553) (lf 9372063005305799114848) (lf 16711950553) (lf 16711950553)) (node (lf 2039929) (lf 1130538760359821392) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 918833290969448500) (lf 135252279214128) (lf 3422724115)) (node (lf 8389107741) (lf 100067101294636) (lf 8389107741) (lf 8389107741)) (node (lf 15101321425) (lf 1130533258238197772) (lf 15101321425) (lf 15101321425)) (node (lf 141304224751841) (lf 74771354484744) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 157236471513102) (lf 1144024269602144328) (lf 9076734941847163109446) (lf 157236471513102)) (node (lf 98531217821735768159698950) (lf 9372080992216517935150) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577847527) (lf 1107970730551590934) (lf 16577847527) (lf 16577847527)) (node (lf 3244337) (lf 7674737324360576057356) (lf 3244337) (lf 3244337))) (node (node (lf 59926403915789) (lf 1144052856904466556) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 112163071557696) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139654017630382) (lf 138005219033136) (lf 139654017630382) (lf 139654017630382)) (node (lf 3342697) (lf 1071957876316946452) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 118757322440726) (lf 1597573)) (node (lf 34637770711055) (lf 6715425576528734748700) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728659) (lf 9298122893429356281928) (lf 1728659) (lf 1728659)) (node (lf 16443662517) (lf 108862053597252) (lf 16443662517) (lf 16443662517))) (node (node (lf 7453250302387237781643) (lf 918841537910636588) (lf 972886382169604132) (lf 7453250302387237781643)) (node (lf 106115288719529) (lf 12886278208) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728667) (lf 101165472743432) (lf 1728667) (lf 1728667)) (node (lf 141303956185305) (lf 1130538761970434152) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537312389) (lf 864791194952532022) (lf 140753461166128) (lf 10537312389)) (node (lf 8523341871) (lf 136350985551916) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 1130512367651176462) (lf 1990885) (lf 1990885)) (node (lf 3449251) (lf 972891877848776712) (lf 3449251) (lf 3449251))) (node (node (lf 99517413531813) (lf 117658683621454) (lf 1153049061915164752) (lf 99517413531813)) (node (lf 128107132035271) (lf 9298077846437966217268) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 140754334023716) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3178821) (lf 738668407435853838) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1409392645) (lf 774708756574732316) (lf 936831191234412566) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 9371810766343270563868) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426781003847) (lf 9150548943038434689100) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440279127) (lf 17181139012) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 95118293049477) (lf 819750800632234030) (lf 1153056755543883812) (lf 95118293049477)) (node (lf 417835) (lf 138549740404814) (lf 417835) (lf 417835)) (node (lf 2072797) (lf 1098963530357309448) (lf 2072797) (lf 2072797)) (node (lf 14020088513050138345532) (lf 140754334679156) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100065692762246) (lf 918839888039215168) (lf 140753327554668) (lf 100065692762246)) (node (lf 141300197744825) (lf 100067235512366) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 138001058529300) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 6051171644292049518604) (lf 3408153) (lf 3408153))) (node (node (lf 10847144907794593103878) (lf 14362001475) (lf 9076897092324469669996) (lf 10847144907794593103878)) (node (lf 15772262603) (lf 864791189248278582) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 138004547862566) (lf 68726792233005) (lf 68726792233005)) (node (lf 3211601) (lf 936826793187901454) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2617319431) (lf 13087506460) (lf 1153051257046138902) (lf 2617319431)) (node (lf 103916265447589) (lf 8265105201110486532124) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 17046683726) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310421719) (lf 1130538759688732742) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1171597) (lf 11677491246) (lf 129756868476966) (lf 1171597)) (node (lf 2056347) (lf 9371729710346070769708) (lf 2056347) (lf 2056347)) (node (lf 15101321431) (lf 138001058463756) (lf 15101321431) (lf 15101321431)) (node (lf 140204310388959) (lf 738665108229881864) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1279055281468375052) (lf 1144021520621748288) (lf 127557845188676) (lf 1279055281468375052)) (node (lf 11953940561512800755778) (lf 11677581358) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7986815079) (lf 138001058545686) (lf 7986815079) (lf 7986815079)) (node (lf 3227941) (lf 936825693676109836) (lf 3227941) (lf 3227941))) (node (node (lf 11611234443) (lf 16643981379) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 8265105215404137693238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324303) (lf 138002668585008) (lf 69826438324303) (lf 69826438324303)) (node (lf 3490145) (lf 1153056754067488782) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4899020807) (lf 123156577935456) (lf 118758262046756) (lf 4899020807)) (node (lf 65424633258023) (lf 11544100908) (lf 65424633258023) (lf 65424633258023)) (node (lf 778333) (lf 139654889193596) (lf 778333) (lf 778333)) (node (lf 206716307161192) (lf 138004280311912) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 14161191059) (lf 963869287243235380) (lf 14496071728) (lf 14161191059)) (node (lf 16980123837) (lf 7527172396562072010796) (lf 16980123837) (lf 16980123837)) (node (lf 15101305041) (lf 1130537656284774412) (lf 15101305041) (lf 15101305041)) (node (lf 1157564759124410592) (lf 1044909887320358920) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1843393) (lf 963882481382768716) (lf 1071975471858434118) (lf 1843393)) (node (lf 963880284776317062) (lf 8264961099116549947444) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908841) (lf 137999715450916) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 972891878117212172) (lf 3359031) (lf 3359031))) (node (node (lf 130304812884133) (lf 11275567132) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750412361) (lf 963875879145553984) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986896979) (lf 16845832260) (lf 7986896979) (lf 7986896979)) (node (lf 3162479) (lf 972891878654083092) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 101165136478230) (lf 1597575)) (node (lf 130853629149326) (lf 9150395794262824747036) (lf 130853629149326) (lf 130853629149326)) (node (lf 14564352149) (lf 136352864600136) (lf 14564352149) (lf 14564352149)) (node (lf 16712114405) (lf 14496784452) (lf 16712114405) (lf 16712114405))) (node (node (lf 9887652997285959254020) (lf 1008900885470511148) (lf 8560226089090658467876) (lf 9887652997285959254020)) (node (lf 136902151184565) (lf 1008916278968844360) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810525) (lf 891797947497889800) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812229816) (lf 1130534364192292972) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237015) (lf 963877534855512118) (lf 14497022020) (lf 1237015)) (node (lf 17114341567) (lf 9372080991117006307372) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 1044920335231418382) (lf 1990887) (lf 1990887)) (node (lf 3383707) (lf 9002947931467330224136) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 123151745400899) (lf 1153052360450097232) (lf 125906229469349)) (node (lf 128106595147913) (lf 12080234548) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 16845832230) (lf 7449976939) (lf 7449976939)) (node (lf 3342661) (lf 7674584203072756809742) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 810737553593761820) (lf 972886381230080022) (lf 4630683653)) (node (lf 12282388627) (lf 918820091125661724) (lf 12282388627) (lf 12282388627)) (node (lf 12617996332616565440534) (lf 9371954907919625748556) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 69826975031351) (lf 1130517868967493702) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7527046286980775231620) (lf 900815593925050414) (lf 17180262438) (lf 7527046286980775231620)) (node (lf 1548459) (lf 1135024765116842070) (lf 1548459) (lf 1548459)) (node (lf 16980353181) (lf 140747891343368) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513900345131228) (lf 6051171642093026263048) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 117659959222406) (lf 963875879145463872) (lf 1044943972181000260) (lf 117659959222406)) (node (lf 17248559293) (lf 864786791201767470) (lf 17248559293) (lf 17248559293)) (node (lf 7315693605) (lf 1130512368053829652) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 8707538819708075819020) (lf 3440925) (lf 3440925))) (node (node (lf 128105521160357) (lf 1135024766928781398) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928820162629) (lf 918834384776822838) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307900154029) (lf 138005084799014) (lf 130307900154029) (lf 130307900154029)) (node (lf 3293523) (lf 972886380693209102) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4764852231) (lf 1144003926019784732) (lf 90164517191716) (lf 4764852231)) (node (lf 134702591025317) (lf 9150593952646429409308) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 9371954913417183887446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 138003206504528) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1712271) (lf 1135014320159031342) (lf 1108015258624950310) (lf 1712271)) (node (lf 4362575917) (lf 810742496161595436) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 1130512367516958732) (lf 1843297) (lf 1843297)) (node (lf 9445881521099197104318) (lf 8707601867903835865096) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10478164998020038557708) (lf 963880284506996808) (lf 140753058463812) (lf 10478164998020038557708)) (node (lf 11953940561512599404548) (lf 9150548926545760272430) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 1130512368188047382) (lf 7449927751) (lf 7449927751)) (node (lf 3162407) (lf 101164465553420) (lf 3162407) (lf 3162407))) (node (node (lf 1417261) (lf 16913031292) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 136351656640566) (lf 44535523106831) (lf 44535523106831)) (node (lf 13503584176538450182190) (lf 138004279394352) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3195235) (lf 738671705299648532) (lf 3195235) (lf 3195235)))) (node (node (node (lf 110512261111943) (lf 136350717468792) (lf 101166076166180) (lf 110512261111943)) (node (lf 11437512784544503578646) (lf 918829992770109486) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12765696389844770111562) (lf 1130480481410842632) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905775554745) (lf 138004682965102) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1220629) (lf 12080021539) (lf 118760543928368) (lf 1220629)) (node (lf 12684992669) (lf 7896125292435443646508) (lf 12684992669) (lf 12684992669)) (node (lf 17248821465) (lf 698140415144149006) (lf 17248821465) (lf 17248821465)) (node (lf 1157564758855778496) (lf 936823494653018120) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 319523) (lf 1008918479804039244) (lf 8781695123058330501190) (lf 319523)) (node (lf 1646665) (lf 9371765743541136310324) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 90170355908644) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3359035) (lf 1062968268711362572) (lf 3359035) (lf 3359035))) (node (node (lf 1062944631225090188) (lf 94568469331996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1513262256791076936) (lf 123158187999296) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9224480056519836713138) (lf 138002669437008) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3277173) (lf 9076861015148939018260) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 90119) (lf 3342711) (lf 7674584207470803320854) (lf 90119)) (node (lf 26941189349415) (lf 783712102304301084) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101206729) (lf 9372062987713613070400) (lf 15101206729) (lf 15101206729)) (node (lf 13724918087124272316468) (lf 129754721378412) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 900812293645844612) (lf 810742501865848876) (lf 140749837729828) (lf 900812293645844612)) (node (lf 9076653869361651925142) (lf 1144009974139043886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810587) (lf 698140414741495816) (lf 1810587) (lf 1810587)) (node (lf 136905775325369) (lf 1062977065811017832) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3557007381) (lf 1116999922052169780) (lf 1062963868517138480) (lf 3557007381)) (node (lf 4362592303) (lf 11543363628) (lf 4362592303) (lf 4362592303)) (node (lf 827427) (lf 85221681004558) (lf 827427) (lf 827427)) (node (lf 3219847) (lf 140746615717896) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 1117004870861127756) (lf 1153052359779008582) (lf 1466531)) (node (lf 44535120453641) (lf 109963242962996) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608430249) (lf 1044925283906158628) (lf 128108608430249) (lf 128108608430249)) (node (lf 3350935) (lf 9076861010750892507148) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3539327) (lf 101165136642070) (lf 1597587)) (node (lf 1369129474381430828) (lf 8264961085922410414108) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134155184308434) (lf 1008918473160114252) (lf 134155184308434) (lf 134155184308434)) (node (lf 16980549813) (lf 138004547862596) (lf 16980549813) (lf 16980549813))) (node (node (lf 112710479093899) (lf 1135001675037114412) (lf 1153035864822644772) (lf 112710479093899)) (node (lf 1116998273120780456) (lf 1008918477992099916) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6241755165) (lf 138003205914632) (lf 6241755165) (lf 6241755165)) (node (lf 2072827) (lf 140754334613612) (lf 2072827) (lf 2072827))) (node (node (lf 712727) (lf 13087719478) (lf 140750777417798) (lf 712727)) (node (lf 1441187619047702576) (lf 9297969756748374245422) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925283) (lf 1130534357884059662) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 1108004264716713992) (lf 3326217) (lf 3326217))) (node (node (lf 6641602578041397330052) (lf 136352529055822) (lf 1108015265201700972) (lf 6641602578041397330052)) (node (lf 1044953874766045382) (lf 123157382692916) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040943787) (lf 114359611818022) (lf 16040943787) (lf 16040943787)) (node (lf 3342663) (lf 118756785569806) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 900827138327379996) (lf 8707800033984021921814) (lf 10000375941)) (node (lf 11363464594523139899412) (lf 9371864809538799108124) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 135804250415303) (lf 1008923970718318670) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775538359) (lf 1062958374113345606) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5301723143) (lf 95668451000366) (lf 118760543928358) (lf 5301723143)) (node (lf 1564827) (lf 16644374648) (lf 1564827) (lf 1564827)) (node (lf 794719) (lf 698140415009931276) (lf 794719) (lf 794719)) (node (lf 2089087) (lf 666607516205088776) (lf 2089087) (lf 2089087))) (node (node (lf 153933104447496) (lf 12885450816) (lf 118761215098948) (lf 153933104447496)) (node (lf 581699) (lf 900815588220796974) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1071941933398343700) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 738667309266403340) (lf 3408159) (lf 3408159))) (node (node (lf 127554691563656) (lf 15033172035) (lf 127554691563656) (lf 127554691563656)) (node (lf 100344827939109294114947084) (lf 9298077847537477845046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413930598604) (lf 12349300784) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3359067) (lf 1044953870336065550) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10134560903) (lf 107214062026798) (lf 1062939679260983332) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 9298275991627431346204) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136904298930391) (lf 136354475212896) (lf 136904298930391) (lf 136904298930391)) (node (lf 9150697582724241866934) (lf 1071971070926241872) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 114358739894408) (lf 864790095440904244) (lf 114361557975088) (lf 114358739894408)) (node (lf 8389107765) (lf 7527091331768779194412) (lf 8389107765) (lf 8389107765)) (node (lf 193520556818512) (lf 1044920335097200652) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304358969569) (lf 118756382916616) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 157234323701774) (lf 1117002671837872200) (lf 8707800060372300988486) (lf 157234323701774)) (node (lf 98530627489893313900199942) (lf 138550143057966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040927463) (lf 1130531059885998102) (lf 16040927463) (lf 16040927463)) (node (lf 3375405) (lf 936825693676273676) (lf 3375405) (lf 3375405))) (node (node (lf 59926672416805) (lf 1144050655733727352) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197523471) (lf 9371846814931498893376) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696983726) (lf 134150821412912) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3211625) (lf 936830091722620948) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 101165136396310) (lf 1138821)) (node (lf 61026184060943) (lf 9150368772665060474908) (lf 61026184060943) (lf 61026184060943)) (node (lf 12470512451469747699730) (lf 13422411848) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905641320629) (lf 138005085356148) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13624254603) (lf 878307491996762156) (lf 1044925280483311652) (lf 13624254603)) (node (lf 106115288719541) (lf 12215189558) (lf 106115288719541) (lf 106115288719541)) (node (lf 1826971) (lf 137997836402696) (lf 1826971) (lf 1826971)) (node (lf 136905641238745) (lf 1099005862830047336) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10537312403) (lf 1144013272338382900) (lf 130856380121136) (lf 10537312403)) (node (lf 516151) (lf 9298122878036193493036) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 85221681168398) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 8707754990291166740488) (lf 3326211) (lf 3326211))) (node (node (lf 10773348923200854310916) (lf 1144026466477916236) (lf 1108004269548552272) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 8265060178308352278580) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835670185) (lf 1130534359360454692) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506497) (lf 6051207674188580175886) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 1597475) (lf 1107986673470193686) (lf 1409359877)) (node (lf 1466419) (lf 7527136358968959959068) (lf 1466419) (lf 1466419)) (node (lf 134155184259220) (lf 1144026463994495052) (lf 134155184259220) (lf 134155184259220)) (node (lf 69827109511283) (lf 138005084799044) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 11611119757) (lf 1144021519279570988) (lf 140751985213476) (lf 11611119757)) (node (lf 1007677) (lf 117659019165774) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 1130533257969762312) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1130538762373087342) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 1144014371850010678) (lf 130856380727406) (lf 5838921751)) (node (lf 175926223028272) (lf 819750794927980590) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 85222083575828) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 9076861008551869251592) (lf 3211535) (lf 3211535))) (node (node (lf 8412526040113556504708) (lf 139651063988302) (lf 9076861061328427384936) (lf 8412526040113556504708)) (node (lf 1044953874766045320) (lf 138550545711156) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 68726792478797) (lf 127553751547942) (lf 68726792478797) (lf 68726792478797)) (node (lf 3408207) (lf 140747018207246) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1105927) (lf 963859940924637212) (lf 1153049058022850582) (lf 1105927)) (node (lf 101716973740197) (lf 1116978477548552220) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 1144037459110920270) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775440087) (lf 1098987171132375110) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11745222791) (lf 1008901984982138926) (lf 1071971067906097190) (lf 11745222791)) (node (lf 2056371) (lf 783720898397323308) (lf 2056371) (lf 2056371)) (node (lf 8523604047) (lf 85221546786828) (lf 8523604047) (lf 8523604047)) (node (lf 141304358953199) (lf 7305586267904576503816) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1269907) (lf 1135012667535679552) (lf 1098992666072973380) (lf 1269907)) (node (lf 1663171) (lf 112161863598126) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 137998776008726) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 8560027917512914272268) (lf 3522847) (lf 3522847))) (node (node (lf 3154485291) (lf 1144037461594194016) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472298815690) (lf 1116992771199713334) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9298226494919463764140) (lf 108862053597232) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3375457) (lf 9076861011850404134926) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355901063) (lf 109964250382408) (lf 90164517273636) (lf 13355901063)) (node (lf 9002857884217955877012) (lf 918828893258481708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711885001) (lf 9372081019704308629600) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393833) (lf 140751448268880) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570207763) (lf 918833285130903604) (lf 17181376560) (lf 5570207763)) (node (lf 12953559221) (lf 105564659515436) (lf 12953559221) (lf 12953559221)) (node (lf 17248821471) (lf 1071941932861472780) (lf 17248821471) (lf 17248821471)) (node (lf 141304224751809) (lf 891787497708060680) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1288081174635397134) (lf 112161125417036) (lf 1153035867104346182) (lf 1288081174635397134)) (node (lf 118210990497927) (lf 7527091336166825705524) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911047) (lf 1130538756467507222) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 972886380558991372) (lf 3277107) (lf 3277107))) (node (node (lf 90673421238059478307651596) (lf 783718704608559132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 9150503900445091135552) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 17181138992) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3195245) (lf 891794094777991188) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 1062931982679588886) (lf 1138823)) (node (lf 61026049777679) (lf 7527082315773431414812) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 9371909869724328706120) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028069) (lf 138001997414468) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1155085) (lf 94568939372588) (lf 8560181053094384680996) (lf 1155085)) (node (lf 136902151184567) (lf 918844286421270600) (lf 136902151184567) (lf 136902151184567)) (node (lf 2056395) (lf 138001058430984) (lf 2056395) (lf 2056395)) (node (lf 141303956185273) (lf 140753058881640) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12147990677) (lf 878307492667850806) (lf 1108019656671526960) (lf 12147990677)) (node (lf 1040447) (lf 138550008840236) (lf 1040447) (lf 1040447)) (node (lf 1876163) (lf 936833944174329870) (lf 1876163) (lf 1876163)) (node (lf 3482023) (lf 8560226073697495678984) (lf 3482023) (lf 3482023))) (node (node (lf 95119098552453) (lf 117653516173379) (lf 8781713142954398154832) (lf 95119098552453)) (node (lf 114912455614601) (lf 9371864822732938641460) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150634525732254580904) (lf 10402267174) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195205) (lf 828752500919402510) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483134469) (lf 878296495806578716) (lf 1044917583901917206) (lf 2483134469)) (node (lf 12282405043) (lf 7527172387765978988572) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003799) (lf 9298122895628379537484) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440148023) (lf 17180876868) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 112710479093893) (lf 864786796906020910) (lf 12348424230) (lf 112710479093893)) (node (lf 11585104751533025017898) (lf 139649252048974) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810589) (lf 1130537656016338952) (lf 1810589) (lf 1810589)) (node (lf 114852565098911132447113276) (lf 140754334695542) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 117657878806662) (lf 918839882200670272) (lf 140753998643318) (lf 117657878806662)) (node (lf 17248559295) (lf 9297978763947629002798) (lf 17248559295) (lf 17248559295)) (node (lf 7047258149) (lf 85222083821588) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 1152999579327774732) (lf 3424537) (lf 3424537))) (node (node (lf 10847144912192639614982) (lf 14362894422) (lf 1153056760375722092) (lf 10847144912192639614982)) (node (lf 13758980235) (lf 105565330604086) (lf 13758980235) (lf 13758980235)) (node (lf 13429720636300764741676) (lf 130852286480422) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3244369) (lf 118756785815566) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764803079) (lf 1116982328255512604) (lf 1153052356557783062) (lf 4764803079)) (node (lf 103916265447573) (lf 117658213859356) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 1135043453861691470) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204310421687) (lf 140750777180230) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14026924173) (lf 13087653934) (lf 130856380121126) (lf 14026924173)) (node (lf 9224227824150015983770) (lf 6715425585324827770924) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114603743) (lf 85221546950668) (lf 17114603743) (lf 17114603743)) (node (lf 9445881521099734106334) (lf 7305649318299359805448) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1279072873654419468) (lf 918844288233209928) (lf 129756868476996) (lf 1279072873654419468)) (node (lf 11953832472922519257092) (lf 1144009971320078382) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274567) (lf 85222218039318) (lf 7047274567) (lf 7047274567)) (node (lf 3260709) (lf 118756651433996) (lf 3260709) (lf 3260709))) (node (node (lf 15772000427) (lf 16644595832) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464460) (lf 117659958689846) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438324271) (lf 14496784432) (lf 69826438324271) (lf 69826438324271)) (node (lf 3514795) (lf 6051207677487115059220) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989884648439812) (lf 123158389915744) (lf 1044925280483147812) (lf 1188989884648439812)) (node (lf 65424633258007) (lf 1135001675372658732) (lf 65424633258007) (lf 65424633258007)) (node (lf 761939) (lf 10402881604) (lf 761939) (lf 761939)) (node (lf 206716307144808) (lf 129756868862060) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 12013723795) (lf 963869282075697204) (lf 127550328700976) (lf 12013723795)) (node (lf 12685058221) (lf 900814488709169196) (lf 12685058221) (lf 12685058221)) (node (lf 17248821469) (lf 1107970729880502284) (lf 17248821469) (lf 17248821469)) (node (lf 1157564759124410560) (lf 140746615554056) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 15033958556) (lf 963882476215304259) (lf 1108004268877463622) (lf 15033958556)) (node (lf 1035937878814244998) (lf 100067638165556) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282196222757368004680) (lf 90170355744804) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408183) (lf 8560226075896518934540) (lf 3408183) (lf 3408183))) (node (node (lf 130303739076749) (lf 6715389547731715719196) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 1008911876090347584) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577896691) (lf 108864000450630) (lf 16577896691) (lf 16577896691)) (node (lf 3244399) (lf 8707800032884510294036) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 936831191234248726) (lf 1204363)) (node (lf 1071961176664260750) (lf 9297969746852769595420) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443400341) (lf 138551887888456) (lf 16443400341) (lf 16443400341)) (node (lf 136905641205941) (lf 16846094404) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9887797112474035109892) (lf 1008913530458210348) (lf 8707800041680603316260) (lf 9887797112474035109892)) (node (lf 136901614280873) (lf 13423149128) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510321741) (lf 1130512367248523272) (lf 6510321741) (lf 6510321741)) (node (lf 9445854496202495295672) (lf 1099008061853302892) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 188435) (lf 1008906383028650038) (lf 129754720993348) (lf 188435)) (node (lf 12819292335) (lf 7527082325669036064814) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 1130531059349127182) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 9076734907762302648328) (lf 3178761) (lf 3178761))) (node (node (lf 125905424130181) (lf 123158389325902) (lf 1062977069904658536) (lf 125905424130181)) (node (lf 128107668971721) (lf 1135006070466002996) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040960235) (lf 10402431014) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 972867688995258382) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 878300893853155356) (lf 8560181045397803286550) (lf 4630814725)) (node (lf 16308953267) (lf 7896125283639350624284) (lf 16308953267) (lf 16308953267)) (node (lf 12618104422856248672278) (lf 136353133035596) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113038991888536552793096246) (lf 118760544624710) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1171471) (lf 900815587818102830) (lf 114354578554918) (lf 1171471)) (node (lf 1548443) (lf 15033761888) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 140754333794312) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 7674485120582419595272) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1543675913) (lf 1008911880586788928) (lf 1062958370958917700) (lf 1543675913)) (node (lf 17248559289) (lf 7896071250339426730030) (lf 17248559289) (lf 17248559289)) (node (lf 7852564549) (lf 936833944576983060) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 1153003977374351372) (lf 3473693) (lf 3473693))) (node (node (lf 128104447385737) (lf 1144031964036055126) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535388872717) (lf 7896125297933001785398) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 135250333057062) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342675) (lf 8560181040999756775438) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2617434119) (lf 1144000075715338268) (lf 891802890870767652) (lf 2617434119)) (node (lf 134702591025301) (lf 9371954881531346681884) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272279) (lf 136353804124246) (lf 15101272279) (lf 15101272279)) (node (lf 135805189939383) (lf 1044949473161969744) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1155209) (lf 1144009973803499566) (lf 140753326932006) (lf 1155209)) (node (lf 4362575901) (lf 7896017206044386557996) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401457348688) (lf 936833944040112140) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9408965512754617893054) (lf 8781388844198808289288) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10537312397) (lf 1008916280780783688) (lf 1108015258624950340) (lf 10537312397)) (node (lf 1630279) (lf 9298122879135705120814) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 936833944711200790) (lf 7449927719) (lf 7449927719)) (node (lf 3211559) (lf 936849886958714892) (lf 3211559) (lf 3211559))) (node (node (lf 26941055131685) (lf 17046986878) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232238784527) (lf 138550679928886) (lf 52232238784527) (lf 52232238784527)) (node (lf 13503516619794991923246) (lf 129752774836272) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3260771) (lf 738671705970737172) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11342520453) (lf 138549740724348) (lf 891813892295540772) (lf 11342520453)) (node (lf 135802102669463) (lf 95668786544686) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 698136016694919176) (lf 1827037) (lf 1827037)) (node (lf 141303956300009) (lf 138005085618292) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1946329107) (lf 12080930868) (lf 1044943972181000240) (lf 1946329107)) (node (lf 16980091053) (lf 112161729380396) (lf 16980091053) (lf 16980091053)) (node (lf 17248821457) (lf 1130485979371716622) (lf 17248821457) (lf 17248821457)) (node (lf 1157563659344150720) (lf 118756383162376) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 352291) (lf 13691543628) (lf 9076843028238220197958) (lf 352291)) (node (lf 44535120453701) (lf 7527136372163099492404) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621361843598311496) (lf 137999715696676) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3391803) (lf 1108004264985149452) (lf 3391803) (lf 3391803))) (node (node (lf 1062952877763674252) (lf 9297933718055750565916) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513262256791060552) (lf 136352327729216) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2007157) (lf 14497022107) (lf 2007157) (lf 2007157)) (node (lf 3309941) (lf 738672804811276310) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 548871) (lf 3424633) (lf 972867689532129302) (lf 548871)) (node (lf 26941189349391) (lf 7895990175650529263644) (lf 26941189349391) (lf 26941189349391)) (node (lf 123159329734856) (lf 9372081002112122585152) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724936101522781798452) (lf 138004548485228) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1006739467) (lf 878300894926897196) (lf 891802890871013412) (lf 1006739467)) (node (lf 1107986675685277846) (lf 918833291304992820) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1827027) (lf 1130485978969063432) (lf 1827027) (lf 1827027)) (node (lf 141303956283625) (lf 1130533264412213352) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3556941829) (lf 1135006073083625524) (lf 1071971067906097200) (lf 3556941829)) (node (lf 532543) (lf 1116987273641574444) (lf 532543) (lf 532543)) (node (lf 876647) (lf 137998239137806) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 7674737322161552801800) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 1135019267223158860) (lf 1044953874765250640) (lf 1351717)) (node (lf 57729259986953) (lf 9298059832039456702516) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899593) (lf 1062939682415673380) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375425) (lf 1153051256375050252) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7158066364012550996100) (lf 100066497421366) (lf 936849887629803542) (lf 7158066364012550996100)) (node (lf 167129056133164) (lf 100066027552796) (lf 167129056133164) (lf 167129056133164)) (node (lf 120960776290452) (lf 13690847308) (lf 120960776290452) (lf 120960776290452)) (node (lf 16443547829) (lf 130852286480452) (lf 16443547829) (lf 16443547829))) (node (node (lf 112711552835723) (lf 1135001672419401772) (lf 1044953871812460580) (lf 112711552835723)) (node (lf 1116998273120764072) (lf 13691584588) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 8389369885) (lf 1044920334828765192) (lf 8389369885) (lf 8389369885)) (node (lf 2089211) (lf 1099009161364930670) (lf 2089211) (lf 2089211))) (node (node (lf 5838659591) (lf 1116992774085738550) (lf 118761215950928) (lf 5838659591)) (node (lf 1441187619047702576) (lf 9371756733043346669614) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990851) (lf 1107970730014720014) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 140751984984072) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113757855906) (lf 138549404860494) (lf 140753327816812) (lf 8412526040113757855906)) (node (lf 972891882211819656) (lf 9150593965840568942644) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15772246187) (lf 138002668584998) (lf 15772246187) (lf 15772246187)) (node (lf 3391821) (lf 140747018125326) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 918823944650850332) (lf 1153035863883120662) (lf 11074117765)) (node (lf 11363716799950764785700) (lf 963856087936253980) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 119311441649815) (lf 14362001486) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204444672231) (lf 1130533262130511942) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5301985295) (lf 107214061289518) (lf 1044943972181000230) (lf 5301985295)) (node (lf 2056383) (lf 16912810108) (lf 2056383) (lf 2056383)) (node (lf 6376054863) (lf 738675560435449868) (lf 6376054863) (lf 6376054863)) (node (lf 14093884496544902398014) (lf 7305577260705321746440) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18790662152) (lf 13087801408) (lf 1044949469739221060) (lf 18790662152)) (node (lf 614467) (lf 109962840309806) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 85222217793558) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 7305649320498383061004) (lf 3440927) (lf 3440927))) (node (node (lf 127555698237576) (lf 15033983072) (lf 127555698237576) (lf 127555698237576)) (node (lf 130306155323595) (lf 9371864823832450269238) (lf 130306155323595) (lf 130306155323595)) (node (lf 1135037413930598572) (lf 16845832240) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3391835) (lf 1071975468100337678) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13355786375) (lf 98967322124340) (lf 1071946878649942052) (lf 13355786375)) (node (lf 9002857885867424759972) (lf 9372062967922403770396) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136903762043081) (lf 138553498501216) (lf 136903762043081) (lf 136903762043081)) (node (lf 9372063017957162926262) (lf 1130534362313244752) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1204243) (lf 878307492533633076) (lf 14497022000) (lf 1204243)) (node (lf 4094009373) (lf 819749695416352812) (lf 4094009373) (lf 4094009373)) (node (lf 193520556802128) (lf 1130531059214909452) (lf 193520556802128) (lf 193520556802128)) (node (lf 141304358969537) (lf 1062924286098194440) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 157236471185422) (lf 1135017070347386952) (lf 8781587036667273412678) (lf 157236471185422)) (node (lf 98531217785703672605851654) (lf 139649654702126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577798375) (lf 1062934734277804054) (lf 16577798375) (lf 16577798375)) (node (lf 3178801) (lf 118756651597836) (lf 3178801) (lf 3178801))) (node (node (lf 33538393350157) (lf 1144052854756982908) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465414) (lf 918839882334961728) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407344877742) (lf 138005084799024) (lf 131407344877742) (lf 131407344877742)) (node (lf 3228009) (lf 118757188304916) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 891795194289373206) (lf 1204357)) (node (lf 25841409253391) (lf 9297942725255005323292) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761491) (lf 1135017065582280776) (lf 1761491) (lf 1761491)) (node (lf 16980549875) (lf 138005219573878) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624270987) (lf 900827139401121836) (lf 140748494766116) (lf 13624270987)) (node (lf 101717107974313) (lf 1135007172930797622) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728715) (lf 85221278351368) (lf 1728715) (lf 1728715)) (node (lf 136905641238713) (lf 1130537662458789992) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12147925139) (lf 1144013269854871604) (lf 17181638704) (lf 12147925139)) (node (lf 8523341879) (lf 123156845821996) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 137998239301646) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 9002902895471056437256) (lf 3350935) (lf 3350935))) (node (node (lf 10773348927598900822020) (lf 1144026463994478659) (lf 140751985573968) (lf 10773348927598900822020)) (node (lf 57729796874249) (lf 112162266251316) (lf 57729796874249) (lf 57729796874249)) (node (lf 1117020816129425608) (lf 1098968479434702884) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522881) (lf 1153003977508569102) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 136350381572163) (lf 140749837615126) (lf 2483101701)) (node (lf 3691421747) (lf 105563585773596) (lf 3691421747) (lf 3691421747)) (node (lf 134155184308372) (lf 8265105227498765598796) (lf 134155184308372) (lf 134155184308372)) (node (lf 69827109511255) (lf 135250333057092) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 13758603405) (lf 810743601377476654) (lf 9003074047650059616292) (lf 13758603405)) (node (lf 516147) (lf 1376334) (lf 516147) (lf 516147)) (node (lf 15101304989) (lf 1071941932593037320) (lf 15101304989) (lf 15101304989)) (node (lf 14020088513050675347516) (lf 140754334629998) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 118209782145171) (lf 1144014369366499382) (lf 17181638840) (lf 118209782145171)) (node (lf 175926223011888) (lf 7896026214343152943150) (lf 175926223011888) (lf 175926223011888)) (node (lf 7315726437) (lf 85222083657748) (lf 7315726437) (lf 7315726437)) (node (lf 3244303) (lf 1153051256106614792) (lf 3244303) (lf 3244303))) (node (node (lf 10846928735012479320070) (lf 1008923970718318659) (lf 1153052362060709992) (lf 10846928735012479320070)) (node (lf 1663051) (lf 139650057355316) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 138004279394342) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457359) (lf 1071957875914293262) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1006706695) (lf 10940022812) (lf 9003074039953478221846) (lf 1006706695)) (node (lf 99517816152213) (lf 1134992876326469660) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 16643981390) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440055) (lf 1130537660177088582) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 95667109314694) (lf 1008913530592428078) (lf 140751447654438) (lf 95667109314694)) (node (lf 1400987) (lf 95669054717996) (lf 1400987) (lf 1400987)) (node (lf 778319) (lf 137998104920076) (lf 778319) (lf 778319)) (node (lf 141304358887647) (lf 8707538817509052563464) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269899) (lf 1144019869408149568) (lf 1107999865461932100) (lf 1269899)) (node (lf 1728707) (lf 9298077843139431333934) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 101165472858134) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 9002749775282748817420) (lf 3178789) (lf 3178789))) (node (node (lf 3020251147) (lf 1144037459110920259) (lf 3020251147) (lf 3020251147)) (node (lf 990906280989769868) (lf 1135007169977630774) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1135037413527748780) (lf 138001997414448) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3408225) (lf 1153051256509267982) (lf 3408225) (lf 3408225)))) (node (node (node (lf 891795199122014343) (lf 112161461657676) (lf 891802890870849572) (lf 891795199122014343)) (node (lf 9002857885867424645268) (lf 94569274916908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930377) (lf 138555109113976) (lf 136904298930377) (lf 136904298930377)) (node (lf 206716307161204) (lf 140754334384208) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10134659219) (lf 918841538447507508) (lf 108856349327408) (lf 10134659219)) (node (lf 12953559213) (lf 9150449846254446313516) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474265) (lf 1130534357749841932) (lf 141302345474265) (lf 141302345474265)) (node (lf 141304224555201) (lf 936823494652854280) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1581213) (lf 112155421147203) (lf 1044953874094161990) (lf 1581213)) (node (lf 127008023044231) (lf 819754093462863924) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 140754333909014) (lf 16577781959) (lf 16577781959)) (node (lf 3391797) (lf 8560181039900245147660) (lf 3391797) (lf 3391797))) (node (node (lf 130303739125925) (lf 918826693429919772) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 9298077853035035983936) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986913395) (lf 17181925424) (lf 7986913395) (lf 7986913395)) (node (lf 3244397) (lf 936830091722784788) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204359) (lf 3506557) (lf 1107967979624382486) (lf 1204359)) (node (lf 104465350082702) (lf 7896017197248293535772) (lf 104465350082702) (lf 104465350082702)) (node (lf 14430134419) (lf 123158724870216) (lf 14430134419) (lf 14430134419)) (node (lf 16980582645) (lf 114359611818052) (lf 16980582645) (lf 16980582645))) (node (node (lf 24740957888523) (lf 107213927071788) (lf 1153030367264423972) (lf 24740957888523)) (node (lf 136901614297257) (lf 109962437705800) (lf 136901614297257) (lf 136901614297257)) (node (lf 1663131) (lf 85221278515208) (lf 1663131) (lf 1663131)) (node (lf 141303956054201) (lf 140754334580840) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12147925125) (lf 900819991971561526) (lf 140753998102576) (lf 12147925125)) (node (lf 12953575607) (lf 139649520484396) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 1130517865209397262) (lf 1876131) (lf 1876131)) (node (lf 3514795) (lf 8707800026287440527368) (lf 3514795) (lf 3514795))) (node (node (lf 125905692598437) (lf 117660831105102) (lf 9076861048134287851600) (lf 125905692598437)) (node (lf 128107668906183) (lf 963869282075787316) (lf 128107668906183) (lf 128107668906183)) (node (lf 1117020816129196200) (lf 16844718118) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3227973) (lf 738668408778031118) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630618117) (lf 783715955829489692) (lf 140747555242006) (lf 4630618117)) (node (lf 12148170899) (lf 109961632350236) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 123158993305676) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975260759) (lf 17181925444) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 112711552835717) (lf 878307492130979886) (lf 114354578391078) (lf 112711552835717)) (node (lf 1564861) (lf 1008923975550238806) (lf 1564861) (lf 1564861)) (node (lf 16980353229) (lf 1107970729612066824) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719085) (lf 7674476113383164837896) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 117659959222418) (lf 105564055650368) (lf 936857579513495620) (lf 117659959222418)) (node (lf 12953559225) (lf 9371765740242601426990) (lf 12953559225) (lf 12953559225)) (node (lf 7852630117) (lf 137998641954836) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 6051207673089068548108) (lf 3375389) (lf 3375389))) (node (node (lf 88859811120685952352403462) (lf 1135024764781297750) (lf 9076897093423981297774) (lf 88859811120685952352403462)) (node (lf 1053954476615417994) (lf 9371810780636921724982) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639757) (lf 138004682096678) (lf 139104127639757) (lf 139104127639757)) (node (lf 3342673) (lf 1044913185855406094) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1543626759) (lf 1134996726765027356) (lf 90163175014436) (lf 1543626759)) (node (lf 134702859493557) (lf 9298122869240100470812) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076770979996205891734) (lf 1144052852273938510) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310323415) (lf 140754334302278) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171593) (lf 1116988376039227438) (lf 134154915053606) (lf 1171593)) (node (lf 1548349) (lf 7379508371979579588652) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 137998105083916) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106302) (lf 7674584199774221926408) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1279072875734867988) (lf 109962102161480) (lf 130856380121156) (lf 1279072875734867988)) (node (lf 97926681079912863791333380) (lf 8265105211006091182126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 137998776172566) (lf 7047274535) (lf 7047274535)) (node (lf 3309861) (lf 1098955282677366796) (lf 3309861) (lf 3309861))) (node (node (lf 11745452171) (lf 16912769148) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472298815628) (lf 123157516910646) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 69826438291535) (lf 16846094384) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539297) (lf 675621311187435540) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11342520455) (lf 1376419) (lf 1098968476816900132) (lf 11342520455)) (node (lf 65424633159703) (lf 819750800967778350) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007709) (lf 130852286586990) (lf 1007709) (lf 1007709)) (node (lf 141303956300021) (lf 138004548747372) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14161207443) (lf 1008905283517022260) (lf 17180426288) (lf 14161207443)) (node (lf 12685058205) (lf 109962706092076) (lf 12685058205) (lf 12685058205)) (node (lf 141302345441489) (lf 1130538755796418572) (lf 141302345441489) (lf 141302345441489)) (node (lf 9482770506747171569856) (lf 118759604944904) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1335331) (lf 963882483530252364) (lf 140751985492038) (lf 1335331)) (node (lf 8486466154191170060422) (lf 9150404814656219037748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621361843598311524) (lf 137999715532836) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3424567) (lf 1153035863212032012) (lf 3424567) (lf 3424567))) (node (node (lf 846771849111306380) (lf 7527046286976412385308) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12396644407632502292552) (lf 12885540928) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577880275) (lf 138001998348358) (lf 16577880275) (lf 16577880275)) (node (lf 3285391) (lf 1062968269248233492) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 118757322522646) (lf 1335435)) (node (lf 130854635823246) (lf 7527091322972686172188) (lf 130854635823246) (lf 130854635823246)) (node (lf 16443482329) (lf 139651399532616) (lf 16443482329) (lf 16443482329)) (node (lf 16712114357) (lf 127553751547972) (lf 16712114357) (lf 16712114357))) (node (node (lf 9887797121270128132100) (lf 11544059948) (lf 8781587017975575740452) (lf 9887797121270128132100)) (node (lf 136902151184553) (lf 1117002670025932872) (lf 136902151184553) (lf 136902151184553)) (node (lf 8389402717) (lf 936833943771676680) (lf 8389402717) (lf 8389402717)) (node (lf 2056315) (lf 1130537662727225452) (lf 2056315) (lf 2056315))) (node (node (lf 5838659603) (lf 1008906378532118582) (lf 936857586492899398) (lf 5838659603)) (node (lf 17114325175) (lf 7896017207143898185774) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 1062934733740933134) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 1153035862943596552) (lf 3211529) (lf 3211529))) (node (node (lf 99517413499013) (lf 639043) (lf 1071984269159415912) (lf 99517413499013)) (node (lf 119311039013001) (lf 1144013269854961716) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726091) (lf 16844881958) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 8560027918612425900046) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 819740897712562204) (lf 1153030366324899862) (lf 9463472261)) (node (lf 8929043885775664726162) (lf 112160655638556) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12618104422856248573974) (lf 138552156323916) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 113039213249465437307715638) (lf 138003206422598) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 3154239499) (lf 900827139535339566) (lf 14496071718) (lf 3154239499)) (node (lf 2056381) (lf 1117015864165466208) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 698136016963354636) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345000124) (lf 972855593964519432) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 153933104447496) (lf 1008911876090257472) (lf 1098987168514752580) (lf 153933104447496)) (node (lf 1153027620231151800) (lf 8265006131814288850990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 138003206012948) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 738667307253137420) (lf 3490077) (lf 3490077))) (node (node (lf 128105521160329) (lf 1144031961552699459) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928820162573) (lf 8265060179407863906358) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 138005219033126) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359063) (lf 972891878251429902) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764917767) (lf 1144021518205829148) (lf 936838887815561252) (lf 4764917767)) (node (lf 103915996881045) (lf 136349911810076) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384969) (lf 138552827412566) (lf 14564384969) (lf 14564384969)) (node (lf 9372063017957968363734) (lf 1130531063778312272) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14026907785) (lf 1144021519413788718) (lf 140753461166118) (lf 14026907785)) (node (lf 8389140541) (lf 98967589650476) (lf 8389140541) (lf 8389140541)) (node (lf 1585320401457348688) (lf 1130517865075179532) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002361) (lf 1153011673687425032) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12684861589) (lf 13422362691) (lf 140753326932036) (lf 12684861589)) (node (lf 47834058006599) (lf 123156980039726) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798663) (lf 1130517865746268182) (lf 7986798663) (lf 7986798663)) (node (lf 3227943) (lf 1062950676525318156) (lf 3227943) (lf 3227943))) (node (node (lf 59926403964941) (lf 17046683715) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806735) (lf 139650191573046) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485231) (lf 138004547862576) (lf 140203773485231) (lf 140203773485231)) (node (lf 3309923) (lf 7305649324896429572116) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13490004101) (lf 139649252352126) (lf 936849888569327652) (lf 13490004101)) (node (lf 135801968418967) (lf 963865989043896366) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 1130481580922486792) (lf 1810643) (lf 1810643)) (node (lf 141303956299993) (lf 138005219836022) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 3556941843) (lf 12080144436) (lf 140750776483888) (lf 3556941843)) (node (lf 16980091037) (lf 9150503889449974857772) (lf 16980091037) (lf 16980091037)) (node (lf 9445746397716005191888) (lf 738675560569667598) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162371) (lf 1044909887320522760) (lf 3162371) (lf 3162371))) (node (node (lf 417827) (lf 13690830915) (lf 1153049061244076102) (lf 417827)) (node (lf 57729259987013) (lf 105565196386356) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361843598295112) (lf 891802896575283236) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3440955) (lf 140751985016844) (lf 3440955) (lf 3440955))) (node (node (lf 8707709974640019669132) (lf 6641611578635998052380) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085556937) (lf 138551351017536) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727597867123) (lf 16846094520) (lf 68727597867123) (lf 68727597867123)) (node (lf 3211639) (lf 738672805482364950) (lf 3211639) (lf 3211639)))))))
set_option maxRecDepth 524288 in
private def p37161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c3b081b3040615a4838934b84164d1c84f53498b3a17229a3c59d0bcd4d16218827102714d0e82f8053264a1c7c4068795267e42229a0c20b20e14cfe1a1803106b14cf634a90a4a6771ce43a2533983b20b5295ed2bd0f294cde0bd856104ee06d299ac56906960e5c1ba533382f6158c0da445988b2427a998c3592111176e2cd85daa65f15942f3532d841206ca995c34502f6158c0da836904e210c433253298406033a993c80b0e3a4c9603a932380624222990c7a3263206ca98fc0e702714c7627d8470a6274c4c238531b82520da298cc7cb0ec14c5e34b90a4a62b12241e6531389f64292988c17b036a4c140d982712146080c2b586cd25a614842f6530fa53e1f8a986c3e5213d4c2e10581b2a6130d0c29e835888b31b34852445788ae121c22c5307881e1152982c27725d94c0e1bd857b260314cc84452ff8abe10dc1b452fd8f961c8a97dc06501090a262b7806706ed0a1e14382c105114be62a2868d0b294bde02b808700114bb60bd92eca5eb1d7c397c8010e5d4bce2238376a5e3003c0058132a5df002c09a52ed8aae01740da52eb8bea19ec332437186960dc2137c06b06e909ae13782b904d54ba622283708277120c23e831f0db104de09d8017026d4b9e3259260a5cb060402381a4a4ff0c1c262927e8b9f03bc08c45cb8b9e14442e552e38aaa15ea970c31d05014b7e2948026a5bb03bc09a4c23824a308a96dc7850fd509461288118831b05e401a81eb03194b6608a82688ccf1a9c35286f68cc7198c28d8666a45f0c6491752d7904a1e0e15a87910f054b5613d88210eef20243bb52d38ad61b3433052d1882217ea967c11908514b360c181d3004d4ac602a92b0a597080c2f352c98ac60d9e1a28366a58f0d140308368a58b1d543fdc7f70ff54b0e15e82cf03ed4b062f5871ca55b0e1495652bf80ea1d463a892bd901a1c7a3b5c8010ed54aee2bc92b983664ade2f587e2a56b202c3b352ada54e4ab403a52b3a53e1ec2958c34506ce4abe03a879d255b202c38e52ab871e0e0c64e52a983a2085a2fbc52b0d5217dc24c52a7868a05ec3ad879d036a18d41b448118aca1642193c305064d1c464088711254b1f3c27052a3860a0ca2950c2dd0651201e40a866f0e271c4c403435786860d5a94fc80b0f394a762428497079d4a6e0bc818c8d5f1a843575299842e179a94bc6a105ca1aba94ac5650b1d4a4e1a1853307120d5a948c72b0ea54a3e31286be87870ec424e83c2a4ff49fc270528d89620f3a945c6a709ae196c36c5289861a048c0b452878622031c0b55257860a495a942c6210c1e14aa941c2e90b661aca940c4e324ff0cac93ec7d30faa1e32360c6a70636135437486d90ad60bcc25686c10b3a49c293cc4d524f149ee35284b30c2e1b0a93cc6a70dd249de18d86daa4eb10f43e08746a4e712dc36052718d4a1afc36085f50a9214aa937c1810086153412d81b903551c1600487050e0549b62d183b686f301b41bc526b8d4e190436c84870bf549a627186c90e6b206c3e6444f90121cd21bcc34b089e15bc1bc526786421b72932c5510af9498e29a818ca4870d2c9215261863e1b5a92fc44506ed49062a28590800f001c0009240a4bb08f416a525b86960e4c2b48376a4b308d4141525785be0caa92ac80b0fc5494e07781388dbb1a9c36e524986964922928c40f09311ff60e881f68fe7202c3f9470b8e161ff2927cd251a461262926c7cb0f31492e4068750a493111c1c88372a48f0e4c922c5692479490e223839106ed1d6607882d48e1f1c3c3ac4093829e024a920c5330af648441ac523f86960dca91ec34b06e948ce2b682189623129c2508b108e8748cc3a1523b8ba208721f4c3e924731c543a452378b3a178a91ac0ef026548ce40e87cca463044c0868026a45f074410e522d8962109a915c34b06f148a690d84e2a44f12ac1ff83cea44b103c21652238f2e1cae400872aa44330dc3708c3e8f5720743d547ef90021fba90fc6a50d81487640687948f7f20743df47af8e721f3a38ac7150f5d486e8e687ce8f871f543e147c18e261f023bcc7c30faa1de290cc7990f961d5a90bc4b707a9485617791f6a4271dc4404873a8daf1a9c36b52118f2a20343f2520f8c020b94358520d8b3a171a905c1d1043148262b3858e8b33143c33045978b2e143c2cc52078a3614842f152058a1e14442f15203865e205a900c0950b5647da8ffc56b0cc147f640d880ea3e30b8c8f851fb85160b2411051f98306061416a51f783a207f28fac75b10161e4a8f9c6a505fa170c36147d98d421f628f8c6a1094e180435851ef860647428f6d1d3065147ae3c4873990261ce28f4d1d3064d479e0c982f503ed47963c4876f90261dba8f1c34d069e12628f0c24d23ad477e07d85fd085147760368374a3b708d48eb51d985be0b7451c51d783a20bd416a51d5894e055a8e9d1cd0f111c6e38d87bf08794746117827a8fb3129c358478f8e9e17ae405875a8bd317a428c85ea8e331c643c747018e021f6428651cf881e10a28e6c8131021472e3c391c9903a1d0a8e3c8230e971f543a5481b903a206a8e2c09503f9470e15c8282a3830bd40fc4717903620743c3432f8e2e1cfa196c32f05520cb28dfc4a105ba055a8dec4c5060e05a28ddc3b30799139e61e83f1189d1396273847309c9) (ReplayFast.packedGroup 6 0x401482f828921310dd6299857885131c8c9ac872306ea017422c82892146155c13b92ed0ec61e143f58f490cda4284844875d101a1c0c3ce84231fc13d26988857706e91e76391817b01d203743ce8f48a1130d0c844509f80ce48f2838c0670eb715b491e428987320d2c222828888b30dd48489343213241c43ad931106ea42442aa84592146417c953880b0fc615e283fc59d0b891166988907f213e1d6c335837521221554224827d20be198c95d8458a13f41c48488375268640141ba905f260242443ad866b213e429292ac55525724954971479d80664bda3adc37521224d0c83887232622417c0bd83752122155497187e310161d6c0d9820926b106d60bd8555068a4b8c3f1880b0eb61e7498d81b4a3b70c748ed534386fe422239fc73f056a1f543c05311a6020dd284fc3750aaa4aec84f931126864d163c28762a57305ec1a2875b0f3a06d49a28368a4cb05ec932820b25714d5606b8722a5d715ac975534386ea15543f58578a57705ec10592baa64b4adc2bc532389ae499a990c03b26854c3e9878578a63b1a5c98e52e98ade4ba298bc6b70c510d661a1853306b11c8e3919070a6270d0c1ac530b82f606d2981c17b0a0a085499052eb8d9a197a84ec15d0231426e25484fe8e474264391931720fd3b5e0bd930a8e473b5c1ba8723071a4222391d09d21323b5c3918fe12136111c992509b9dae42649b8909d0e463f8483f9383005a04f4802931325d6428c03a909b0e494bae036856f26aa09f419b82a302724bac07a826ca1371e143f5909a8e47427484c93711dae0dd483f8723088a111c85190050aa601449918a9f26fe4c0a991c3750cda4284852825d067a0a9a391d09920fe42749b88ed706ea1c8c802806d01de04e4138827d20be428c0bd855700a606d43b187850fd6426c54f84230cda4282391c37500a2417c391856f0ada108c851909f214219b498292b724c91c8e991872300e94dfe97990888e470dd42ab87230f961d849a9937ea707014c82f53818aae4cb29a9c06b24554cf629985510af1427684c8ed706ea42441c3909d20fe1a1434890a321424dec3f487cb0e464cf43359352a6ff4cb47cd535380aa0dd41c3935321124bcc971537b8a6219b4971509da1223b5c02a909ca6ef167436685e2a67b4cf47f0537186ea4d3e2b981c4a67b01541ba8387005a01d2979c03125b71fa48eec7cb0e4601d284ec3750ae60ea4989932306ea42442aa8345070e10c49578368a1370dd4844853306f6154c2bc463f8d6e1712226c72525b615e2217d2db0e490dd683f909b267a426c9a78569069610bc1bd844d06ea3b5a226d09b269e15a41a5842f06f6477431f905f04ee4ddc851444b889a112a402c7630a1a1e143f047db80da4bca31fc42f213641c49bd90890686150c84e8545214214b482f805302f64d3c2b4837b26e201ac7cd8209035e1d743b1880d0f0a1f6c4029377214615842f7850d0b36427c1b884310c7e1b14902441b883612629bec56926f30d2c9bc51dda3ba40129bdc42f06f6426c9a785690b1d4dde84c909b269e15a41a59377085d0dd60338374a6f30dec1ba537786f64ba29b8d34f085e0dec922909aa4d3130c93447ed901a1fb29a7d09b269e4dc29b9c53d0c094dc6848937120fd1fd640087f4a6e3426c9b881bf26e54dd60f4853907824d429b9c42f06f6165c84d53719dae10bc1c09088a6df4ad411353318406089a993c17b266606cc1388203026600740675325827a4012114c17b04511e5602080848ef720743bd82b4885f426c217879500d63e6c0338ed720be013400d909920e20e5c2b493250e461f2c3b0932d0ac24ba48514795885e426c848907f264e4cf484c905f00c63e6c8388209009a0194802856302f606fc06e8f4926623f849a98795036e09c4152833d21494cc6074803326614c9e217909120be158c76b936f20e201a47cd804d265a4c9c3ad532d82f64cb29b7ced7200a4c8c848905f009a01d42b183450e4a1c8c3c287cb0f4a1d841b4812926654db62fa865ea6d7150c9a445058ab60f941b3442f8a0a3b5c84d842f26d30d2c2b4839b06e94d9e97a80c8a61b1944143442fa1364d3c986442b885611fc217536585de07da9b1c65108ad4c3684885051dae426c83f936526c6401482f81bf010a422401481bf0ac601840bd92f101ae09c48388f9b041206dc3b193430f0a14b43d28595259215949865363a6c64d961d19098a6c706fc0428029008200fc7f08f4901d2035c8388f9b20be4cc62b1806102f60d1410492f70e1a1c243c287cb0f4a1d841b4812d036d1e561a2875d101a1e54998803721114d861b3935f81921cbc3d0535d8a22179a9adc2c9042d4d6606b8f9a845306cc11492b5a56a1d6a9abc2bb042d4d4e2119352a6ab09f415253518b3616d2979c56906960e5c979534d8a3a147c013534b868a09dc97f933326334c643d1444b889612629a1c3450eba20343ca8358a4bf0d2c2b3839724bd141684d850526854d06320852a8a0b141428093512682417c029934ca6831414280909100aa4d2c2b2905f213e4c8c03a87230f961d849a081b2a697424402a9351264601d482f90710a0a140439187cb0ec206cc101934aa6a7428429e9088a6a3427429c90888f3320343ed850c8e171c2c3cc534fa67a41fa9a6d3250e46)) (q (ReplayFast.packedGroup 6 0x1f8c1ba9086a14f01641cc839b01ba3d2c85390732156021c2ab92fea667136c0ba532ba40a204298fc80b036d4c762b285430b2142ae84980672155422e1dd9292a10f422c1cc9086a63715142b386790b214c6618f82d4a62312b435d53038a5e15d293bc06525b9498e2b6922aa1570f7c915856d215541ee2548426a0cf016493143dd87ba4baa7fec4ab07993e561ef922b0ada419a7c6d21d06b53d1690e835881f3043c07c4f37806e49da09cc1391ffa41ec7ca8f451f39079e06e8f368273079c09c8ffd1f1a4a1c7fe81c31f3a4c747d052bb82520da27fec1e702720a249538ffd024a3042801c08725fd3ff680183db1ff94a1e0928a988aff14cc3fb41e783ce15fc14492bb250e3d140f38f94a50f079c14492bb20f706fc7ca4f458d32165a0f3c57f02720a2495381e726064a2c06e900b00ae4a1c1be83db20f61a642388173054a09c47a2906d010e416c406c5630412203283dc289254e41ea004c00901914c0e0f381bf0afe4a2c84241e7a54e079c14453018aae158c84a52ff841247ca2bfc57f051149b63d1812506d541f634985969ffb3ff402c900324da3ffa83dd07d06fa41ea5a8cb51025a2cb297bc5670cf24db297ac50106ad00263978008a593109c95bc48f079d20263da87968aff204c033880921160e24853457d8afe14042be52ad8fc615d2953c067247d49ce1da80929b0335fc6c08498a3f70c748fd526585920a2a846c7090ec141d690e8354a0d70ef41ab505986ae14041b34f478a86164a7a1c0fd0e0904e609c800f00ca04d2396cf3f077a416a1fdd21106e90f7695b837483cf42347a1413980ca0a2491f8139010a06fc83590591f2a41f42b1805904120f6c1fd413980ca0214032923f05121cb406e811b038604e40f383db1f3a0f7427d8fa087bb11c414b813683cf42547cc905d20de3d1c2ab83dd00b2082497582290ebe0c1c3b58169044e47240f38f938f0e0ca27c5c3750a6600ec3f28f4da43a4c4a396c065247e0a2496480dd0e5a0f6c7a1d0950712421a1fdc1b30ebe1cbc064808701ba3d0a09cc1391e9a0fec7c984db0cd611c49394f4da0ae3d349538f8b04e2494a7c9cf9324ca3e7a7c9c72324da49948314f4d8e460d147c990571e8205ec84892a7010e00cc3d28271263e1c32396d2c920ea04e41c1872320c61cb47a643fb87f63e647c892ad21210fee1fd87b10bd64a7c97a90952122418a97ad2eb20ba1c8c2aa8366a5d701649c052d18aae06ca964cf9f07063e6283ad06f070641d295dcf9f07123e5a95cc55506ce4ab695983faa54f4244947d3192141470e8e1833ea51713ec3498470a50f4a1c2388693212d4a1e27d9096a507150c2c7527987b61cb610480870ac647ca09ccf991e8e021c82e906f0412016439680c901de1cbc09c875f04e206ba93bc3bd252542361c1837d211949ce3918f9d20e64184936c5630412207640e9090a4cb15542be87e30fce4a7c3da836707f2016c79983bd1f2d3f7e01987049fb71624340868d0bf614aa396d06f1f3241747ef8f4702f6082402c8033010e0324396872f0ebe06bc0d982710a1204e407387049f171c8c7ee8f8b1fb6498e852856304122072924d2052529490e90392eaa41f09c433451f381924bd40d9481d8f4a4d140d94813a1260df4845480da6ce06da405c271026d20262b483769007018499548018ac24ab23fcc31f043d1fde2ab92ba8fc3155c93247df8ab64c0a3eec04f27011f56029932c8fa701849a547cb868a4bfa128c0f104a105e60bc92628f931a8494147c78d4a4a3a360c6c124f10f0e1f883c28d6b1a8435a418b82f2062a0c8c1790321063e0bc818e86a70d0c1a9435586860d521adc34306b506de0bd81b6835f05ec0d74369868a0da20d9c17b036506c60bd81b08d971a8c36546c78d461b1a3c8c6a1241d1ac635086b086cb0d141b2436b868a0daa359c6a10d651b2635186c88e9b1e443a647418f221d023c2c7d50fa51c363c2870c8e4b1e14392477d8f961df2384c7cb0e111e8e3e587a28f531fe43d4477190121dc23c0c8130f011c1e40987068f4f204c3d347b9903a1ee23b9c81d0ee508ce3fb82328f8b1fdc40147b590021ed2394c80d0e511dfe405877e8dff202c37f450d8fc214323dec7df0a191eee3ee850c88f71f2423d47b98f8a11ea3c0c7c708f510363de840c8eff1ee4206477d8f76103215ac78105691db63bf82b48e0f1df415a42338eda08ca004c70700111bfe37f80088e131c24004470d8e1a0022852c56300c20f6c1b350a38ada0dc2282c05b0a094286030933284df0d2c13750998d524b420c6c53b0319424603092c8a1130d34936505f8d4a49ca802c4cf250d3f8635392769f3701b49244f4980da490a07cc14d01f117ee35485fa8dab1a9c36a46d98d4e1b6236dc6a70db50ede1a683b682c7052c0b141ad830206b20d5c1810355069e0c081a6835306040d445a98d5616a235fc6a50d7d1af635286bc8d771a9435d437786960dda11fc185047d06960c081a48d871a9436147d985d61f623cec31f25151d8e25b91f28e47016c0308f9088b30b24161828285130a24848845900b61d8a1b9c40f08a10a26391828907324262144c34b0e460a240328373088e42623b1d3551f351c0e28185dc84031bec30b86f883f707ec15d82008513) (q (ReplayFast.packedGroup 6 0x14c09e8ffb009206d23b2d0a71e5a030c86d8053001601ac034918120a21d948d6838722624dfc0dac1ab0a5a06d433582a7067a46d23b2c0c300d24144005854726fe06aa061c0c3214e3cb47e6804f22ba00c403a871d0bd6436c3b280c3214e3cb47e6804f22ba00c403a871f243a14049894765a65a4442109c087035e07b60958704818745748538f2d070246048d291b1071a46b42b2837b0716465c1b8844327b2030c89886990b1e13e42108511240a179c19086d9042e0cf437e82bb0d8503b629a802f0aae013c38f871d249617ac0bc818f0fba4b44985822f05c2083c109877b0eca07b2075c0470351030e7fd91a5214e3cb409e8fcd26be46b48538f2d005a013c86d8f4900ea1c742f592d102f6155c9858213018646048d8856d20a201b4223922a818700b402780750e3a4a7c38f834525620da41f180c30e0a03a407680eb04f61de421e4f49a14e3cb48d8838f070e465c8c0856d1e924e029afd0a71e5a00b486d8fcd009e4e0c8c0856322224cb43b092fd26be01d29efc04927554f768ae854120b94f6e3478810a7b315141bd858f0d1a46929ebc04904be069417d85cea7ab4c4c8ae53d38092153413181aaa7a314d49b64f4d9e9a1c7a9e7c08d21114f363c48328a7971dac11353c98aaa0e1c01793c58a6a4f0a9dfc5350aa2490c9b653b980564e560278074a3634f149df93b91f0a46c49ca91ad0aa2429c79693c9009e3f3406d919707f645729e4d3bf214e3cb49dc8f85278f00ac03a53c5a5fa1fa49df91b1272a46b42a893b6a787113403a53bfa72a46b485393bf1e594f06221844109314ee69ca91ad214e3cb49dc93bf871a45729dec3b906ad4eee85380751e594ee69da90a71e5a034c7e6804f00ea46c49ca91ad0aa24bf43f493b786ea45729dad0a727663cb29d6c25902314c3e2a883d9261d4e569d690a71e5a4e548c093b7070a4ed29dbd15d23624e548c0855b214e3cb49d6803125620f649dac0db232d4e568538f2d272a4ec602990daa72b4eb49c39197214e3cb49ca93b1276700c48ae53b1a22246c48538f2d00ea1c742f590db1daf157476b53af85160a829d6d1112362429c7968fcd275a17ac9d390daa75b44c49d690a71e5a444402791b10e3a1d3c03a93af1f0a021c9d88ffb270646042ad83e525fe436a9d8d3af1f0a0dec8538f2d22ba0e048c091a5084646cc29e936d248a42c400593aaa75f45748538f2d071603848cb53ada14e3cb4014802f005a42c47fd93ab8376151c9d4c25903554e9e2ae87d4a74b1514343858ea74701b492253a187724e7e2a08356a70f15a49c353918aba00ac9c8506b8a8241aa9c5c55b00564e2a2d4c3b30b514e7611a8284a73746cc29e9399a6264e5e3cd872500e94e568538f2d071645729c9c55d00a64e4610a938f80ea4b040d9538d8ab64e2e1ec92b0a7131a641ce8596a70f0e4c13753858ad21a641cb8594a707429c796813d20a21f6c8d25381827a41429bfd0a71e5a04f489882591ff54dc68538f2d26bf0e048ae50a781ba429c04190a72262436c888937120a201740df91ad0aae06e48588f85006a078c0bc874f0bd64cb47e680630366082c8d8924b0fca4d7c3ad918124f203648cb5279870615e2853d0a71f0a469493c937f010a0dec1cc83a323024e048ae537f9f0a4444021915d216207ec0f1937ea4f34444026806700c6460486d92791f994dc67c291a522ba4dc41bd8399073e0e8c8c09197270346b42aa83faa6e33e149b8915d22224bec02190b103f6078c853937f87da0ef41e88a6ca6e344c48d29111037206fc85891ad21b614d40f1855726da1d3c3a9924b0bd61dac3f292eb1f9a03648cb8579044e0dec1c1820b230246c422390a2a61f4c3c1b3500380b2400a9b6c03503c64a6a9b4c3a3008606f497d536788620daa9afc53322b94d662a681aaa6ab08d418e8284a697143c91e53438086021298fc0b107a14c062b28592a573151c0d45243a4961f942bc522387b64ae2853c0e3232d41be03085631dad41b602c82090aae08a2831c2c303f941860339368a0bb00f498943dd8aae0f721ebc6fd0de60ccc36e43d187a212041eb505b8d9a490a40ec56300c2082c1ec881ca0b300ec1aa43fb87f63cda20dc42108353ffe304852a9fbf1f342704f9f862e0cfa7cbc037077a3e5a7cec4e11f331e043e74f9787f21ecc3d8921d253e41627cac05b0a0a08349af4f91846a099279fc23d21313cce0ec852a8e5b1f942ba41e78a32171209cc1e71f220a2409c8f331f32158c1bd8f9d07463e7c3968f969e670dec1cd8f9f1f2e155c396c3750fca487479b80dd1e65079e09c837b05123cfc1ed805b03ce41841d190630aaa0d9c3d087b501ba1cb27a0c61f08491cb639683f883cf3cfc02d813906f60a2485287a5268a158c7a08209036e048c79f805b02720dec14490a50f4a4d142b18f4104120f6c3d0872f0192021c98f81e69e833cfc144813906f63e547ff906d01ba42943cf817b00b60d147a08087006e3f7608e87049f2b42943cf817b00b60d1403280dd1e82021c96e81351fba039c7ef4f3f82720dec144906f20ba0e6c0338f9520c6037482d872d1e7e0fe44048f36a0df04e414490a720de0e8c84950aba43a0d4a843c539010e00dc0f4809f24460d5a837d06f06f6425498092eb0bd6) (ReplayFast.packedGroup 6 0xb1494c545f829e033c101938ea8bb06a40c08515004d225615e82cf03fa514c242849707aa225444880db112d516e1838328912305340a788911126009a44bc897077e0eec66a489799ba0f0470b4895859e0534162814f042e220c44b8027112a516c4484897912e224ca2dc0c71a1a0f0465f5459859e0b142f3945781b6085aa29c14d029e33a4a2980270302361c0f182bd059e07f444f5453857a0b3c0fe8db119d2053c1a58e231c8a00dc2b1806128a6361c0f185412536515c3a754539b620d2c72280610ac6388c01b8515029e06a40d694531d0a06f4655838100ea1c74a2bc5eb265a51560d993291a3d514e6d8834b1c8a388c01b837f0a66514ca2a924d262551562b187610fd24bac93c8d1f01b23982a29ce23069639141bf85731b62018401b8cab038e096c03a8e9d0e3e4874984545180aa01d2921d24302f1513e0f288a0910705340a788831102009aa26c1e5198d059e09281668f8f12cc17c87c6834f096c0d3473d813205621e2c3f1093a02640ac873d0789512e2a48424a893127c8f686b2a88f1ddc3c554458d56510e2d18498a883060c10b543f89424602a1ec40f08b550ee207845f084d50e60eb821ca86f0d341e643c5893a0f12a1ac6110c4614aaa19c4c30f521cd42705431875a0e9c2b4922a8f530c3c3d4542f8f5e1382a16c7af09c550ae3a184e4a85302d40b1542782d6458e3a184e09e2b451c78a838122c5509625a86eb0c2e5082a11c59f076d508617f86bea79f4f3c24c53f589764fd2a0fc54d03595076190941b8c92087e26b86d88437087c161821a8f93127491487c8a8330c74a0bc459043150562a381aca8271354372941186421b6aa07c7170d8d500e2569402a81b15340d4540b893e1e42a04c2f3243d501e18a84d10d9150162a581a8a75703ec9d554038dde487a96bc6a30c6208bc96b86c6a803077412253ff8c5e201e40387d88d9719bc86d86c682db1b2c8e3816ca47702f491d53fd8a96069a9fdc7070eea09e29fcc54d0a961b0a3d4c4c30f514fde2d984a30d694fd617f921e8567128c3e442478566077412343c587620f129f9c6eb27e3186435f47098e121ef29ddc4c927754fbe18486c6a7db1f0c21e53d9895a0bf426a86e1063e487c36c86db0b724f629f3c0a927cd4fae0e8832104394fa60c98264a7cf028401353e5832607029f1c23504d14f8630b93dca3d347a4358505189a241429eec2fd0dd612b435f53db8eee1d1a9ecc56b24e14f5e40d86c8a7ab033410b53bb8c5e1b1a9dbc4cf018e05b29dac2eb094e16ac35953b38326099a9d8c40f08a54eae2fe8268a70303ec135535f8f0a1372990c0b103f948e691c83eaa36b471c0b551b18ade0dc28d6c5d90d914696318863b18b946060828156a2bb47343c845a783fa02442d383b6a26303ec21351118b66298286dc7131041106620c8498a1630d7c21f50a78c761b1a828c30f0f5318c4363473d8f521cf23e1c7c31045205640a87130ce9403e1db84989ff71ce43994fcd83ee07542e240f3809203ca0d2c04903493e1608d862b05093cb614982950b2d3b862a381a69d9b2abc0638a829d9701b491f4ea39d463b34030805f1d953b367518ee100ba3b32751c05100a6015480746d18a824db20dac54701e3010c0d440c38a8a4692045c0c30e3e487488893dd0115030e88893b50185022e04580f1036916962b181b28187030c9dd4339a57e4db2078d0b1037644c2061d0a727623cb2045d0a71e5a4ec49c0918101163fec8d8856d018601ac7e6408ba14e3cb49c0918101e2022c7c2802b235a46c42b680c300d64de403a92fd0fd215f2045d15d264242c402481810696030c035808b004e03bc82891b1235a15b49bc90a71e5a00c4299935f25fa1fa49d540f18cd644c499090b1235a4e048c0825921b6155c19c87e30bd603c219cd1ad21b6155c9c09181235a46c42b680c300d64de49db40f1a5a24c2c1018271054246c42b68ea31d4217a42f391b50da214842d2833905aa03c411f53aba35a46c42b680c300d64de42bd855721b54e068538f2d2766429c79691ad070e15549dd871d0bd64a7c9c08368a73701a409a538188624e0482890db2707202c85053818252428486d537f82524282079c0f302314dc601792bf27a14d7e8538f2d264f014403a5321a14e061c0e281b4a597155c8d9c5350af106d68d990db2222429c79681b5216200bc02980750e3e48749ea51b3836a42c429a91ad236214b429f91b3236a46962b286870b21465e26a86d8a223030c8d8837b0eca4dc48c0476580d61d6a0dad1b1214e3cb43b281b506f61d6c8c08387235a15942a38592836b1d948d881b5230215b43ad922b08be46927e6d22b214e3cb48d28447270106d689890a71e5a3f347fd802d036a46b42a390db00a645749cd93db23613f360da91ad00924eac89841b5a262030c86d85630eca429c7968053036a4dfc12c90511ff64c9c8538f2d005a436c0298779a3ba1d820dad0db0ac6429c7968053036a41443bc8ffb234a3f348d98691054609c48ae930b0a664c827e6d05121b6158c8538f2d00a614c47e681ab25e24574138932126153f3629890a71e5a158c02991b10a1e14448ae93211e934b2c0d947798eca0604061804901de4f5c0d581a50a2a009c966808b03f906d68538f2d21b6)))) (q (q (ReplayFast.packedGroup 6 0x38c7228e6106fa0f6c57a4e99800a22546a18cab1d3201fc3ad4e99800a22546a18cab0086361ca268e2319d200a474c86d128aa1d4c3b594751d0a0e24730947901b2347aa3ac005112a350c65580431b0e388c674802926fa51563688757249a41ac7a6c0e31cc1350e00288951c4633a401494751b0e01246a18e85071a3d34a468db09e9b001444a8e23005233a4a3a8d870092350c742838d0a66347c7a693b89d3b0e443ad4d439c46350c1bd8381248a39126a1ce2328ea361c6a1949d0e3e1c7490e85eb26123a74a4d949f1c8a36c40a785630faa5152a4fc5470ad2524c34683970b2a06ec702549d827a01d473a8d6700aa1f6c72254758da21d5c97e949d1d0a51d47228055070201d2a4ec6d10eae4bf41c680752937014c6d854758da21d5c92692fd26fa4ee48358d1f270e3982a28c041084d422e043809e912f125c242949a800b0af416781fd112a5144002908b03d2125c242889728ea526e1e98c9f29330efc57e5475800a0af416781fd112a514444b908b03d200a4a3a85390782036c63e8087013e1cac3cb835aa8eb0af416781fd112a51440028c97112f422c24b848507aa038c0f4889728e9422e0148c790086010466a944d198e422c6728565290a524c1d192f9037e3342a49c4850926109aa48c5450d1a163a845c53902f21d5c925924d0fca422c66e8ce1073e1d6c66c837f0aaa15e2002d451112a0014a4c8cd9292233942b68029292615b491e839119c1524e66a838d0a5e3374845921d0fca15e42a9922b19c2111467a5491a8a20014a4c8cd90ada225424292472922012491e943b245552460028071112a00a4a268cc70a765244a495499800a2254a4c8cbf29360e0466a549b8052015403a871d0bd6332c2b1932ca93300a406d8cdd070a520aa49d44d2536331aa41c055199651de2b1945e800b514444a8029057a0b3c0fe8005290651dc02a94932786346c6d6856328be52561c08e1ea787015429783870aaa4f0aa49c44d1c3e0e04843444d8a5e0e1c2aa844d277151dea4981e9092e12141ea94771c25524e24b84850ada48f41bd83d52926036ca4a54979c3e52346ce549583d251dc6865493809e421c70f8d9d04124b4496093b8a907225ca4154918ea61daca47c2270406518c0725483892e12141e982bd059e07f4a41548d80a6155ca2f548383d22bf26c7c37b071e1d947204005a8a222540148d8f0a76520c002805506720e04a33c3851c2d00160388029000a0dec072876528cd001629d936d0ea61cac0f48339000a225c04f54839b1e14ec44a8029248e520c19c948b80aa521e0298da0a9070deca3383811c36121424b83d51c6613dc20354678a764db43ab924d0052519aa3ec6931ca9519ea338e129b1f51440f48895057a0b3c0fe8497090a51f46c78049033206ec1ea9483290d52260a5810513ed521e0a589f715b234c60828d30a90b1214249842ca9070f046f84d8f83d201c401482bd059e07f42428d710382014ca4286c31b1e520c0388497090a0f545808d910d2a2bfc300804b022e2b62a42c5450d1e520c2b2858f1af60dec29c939706ad520e1e08d7aa8fb07a415e82cf03fa29ca843c3c1210d514616782c504325142a3bc3c115f91fc63f8924d06ad51be9258768a7974f2c3a95451912a5144a26946f28ee51f464492b51ae152062629426a8ff036c63e547da8fa2254a28946f0b36513429d818d0ea61fbc2da83bf0ed651e4113820b1a02036c6d2547da8ee2254a28946f289a00a46638c790a764a6c3a785eb199651ee0298ed6a8ef2254a28946f289a51dc663853b0b3600a494d87530fde1dac2da889701b251e465f5477890a125c44a83d5057a0b3c0fe945128de166ca2694770a7606343a987ef0ed64dd42da889728f203646865479841a089aa3bcd7b078251d603e8a6ca8df362c29d8ced031a1d5c926946ea8e7033c927546f99da00a4713946787820d6aa28c895057a0b3c0fe84970296121402483d528a2389c6768d45078207a44fb8a6d0332041456c5451912a010c014945103d2519c64b8d9d256b082c2ae8053044e4ad40d95467878214e49ba87f128a749341ad54518b3601240218c791986332c0a7820b0aba014c0d9875f0fea177467080cf197e0f941ef8cd9027a33747cd8cc4912b0b3c0a682c5029e2254a29818128a2009ca33946f03d233b4665821928e3082c46a546f890a125c1ea82cf02960b146748e99043236c410588c3013220e2a36c05528d701d42178374a8d3036c10e5467857a0b3c0fe945328a22254162821928cd514e44a82bd059e07f4162945304325134a33c883029e033ca32544da8ce5134674546783c607a46c35465a8ca08341048db4a8cb125c246848509263404105924ea8c7053c0675453857a0b3c0fe8497090a3774a298ccca8c3033c6824895857a0b3c0fe8497090a22546ee8ccd28a2514e1ea8d7503d622441e08dc8a8a333346ee82bd059e07f424b814d090a053c0c09453004e0f546e4834b078214e401b8dcd28c225541ab80830f36323c3929450a8c30dfc1c08dd9037a323aa2ecd9d04123432a29c14d029e517244ad453092e0534242814f112a07940f48cc70302009c1ea9461112e2602a30c1e90696336466a8ccb28c201842b180d918f200c41c0945ea8c3148c28e9299859e) (ReplayFast.packedGroup 6 0x19b42e286b71c9952e60159487a90e01d2697cd3d265215cc71e8d2f0eb552de2ce854b0302123416294b71c7a0d2c2b6852b2456178c32986d8a96f3a7472a546d9c363a747095329912a167431f8081146a34f4a47802b0a96155402a80750e3e1c7439092fd0e524a7c3b587e9294610c4a368e1b296e14c47158e33029e13dc34486b70b8e171437e81db07720c8c845822526523432a5bc555029a15ec3358e3320b638bc3e581351aa951b631f8d3d291e00aca36548fa972338269eca35010218fc2b98d3d0056523ca6294b72986360aa5bc391296b071454e548f8aaa0154604807525fa1fa41ba8d7a9a7b33846638535005e4f2474e8ced0aa215e421794b6946b18fc51a94b519c128d631f94bb146a125c242814f029a52ec1e788950a96060431f834b004e34f42ce85c903b60654a6094bd0e421daca478080a98f080ca3154c18ae60eb454e4d3d892e1214a5d83cf0c7e15cc69e94c11c360eb41de8c0aa98318fca6094ba9a7b396469e8e16a977020431f94c7298a532ca5d94c2a99702041448d830c7e531ca6294bd0e3e487479b8d7aa9931d9407254c78056155402a92b126e20a241ed8cff28be35c2a62c497091a12142498d81290e4dc2a4bce13181235ea51ac02b0ae6125c24283cf075228d47098e170aaa4ac41ed94971a1928d60158a351c7251b62aa946c946b06040a6814b029e0ef41fd8955152a28d42aa8027033201245c181051a71530e9b880531b5153061a5814d029e060401380491a7a52fe69a94a990de04f46aa4d3d869652a43f2921d1a7a3cdc09e886f1ab952a699e83750a9e154ca548eaa9a7b05340a78181004e012469e8f371a6952f6015807500a601444378d46a977078c9e893710ea6013c028876b044e080c437946319f552d6a5a94b9198e00bca5b871f243a3354663802f0a6a4c4aa5bc07500a252daa5cd4b5069605340a78181004e0124661813d296f21bc66254b599b2155402a8cd5006251aa9e4ccc719b2302602a93c88c7f302431f8caf0aa2020464b8ca318f252d41fd8c9ea96b0e4406d8caf059e0b1463e821d041a2d1a604c0810c7e32bc63c857319363e5463e80db193632bc64b8c79092e121464f83cf07520ef41ec8c08a95701843fb4f95810e0f947ca463f912a32ec64b8ca318f2020431f8c9f29560fea31fc59d1d3a326c2aa94b1196e18fca5a8061191552d60a687cb06d23214a59c431026918fe01b85330f3e1e8c90e924b0fd20d5c9e8937b07723224659854b0c7d52c62b59376a95f016c9b054ad8db2178aa55c54f0aa6155465b8c9b295311149154d2f830205342428493029e34bca53c0270092109aa52cdb50ad636f2a51c05506d13a6607183a49a5f0d2c1d540819d3237640408d2f191e52861c68dc8a64f14642e44d2f9b920e240718dd090df0534223813481033a646ec886f294600a466684970296121499380430082038c6e48d751a5e37441e78f37077a1e6c387818f020a27bc0408a34a64f3a646ec886f294600a46479327294201d2a51c5331b91528638f921d00524c4c6e45491833e07da437c14f029a21bc013834b1b9a524474c8dd91b920dfc0718c8f00aa14cc6668037273121bea488dc91d32376466682cf057a06040fb886f071a038c647486f8302052c07181c510d621844188099080221ba96fc14d029e149c96f5491912a0b3c0a682bd029e524401381810a2e14940fb949ca93f13ec19e8174a923374474c8dd9199a125c242834b1b920f3c6e68389077a25541d48f370f2e1ed41de838901ae0fe41ed8d049d33125c0a68485029e3a64a488027293e37441e78ccd1b920ef44c0549f9d324d3444a949b1ba9200e4018d949b8b06ec6e254919d324d3444a8543059e0af424281810a4a07dc6ea949f073a52242e39453a922514aa4fc2bd059e06040fb8525112a150ca4ec497090a51d61e785c8a69b05340a7934ca5e3150c9788590a8c308640674e999d323752993c0531b293a666e48ccd059e0b1474c85650ad237846ca82191b9a4c9c64780e30746374494e83bd06fa01f454a532780c2053c1c0939128c13a666e48029112a333416782bd1d3201040248c8f03ee35d4a3a8de1264e3744a4dd2f129114c9e1c5938b20d637343cd87db0e4a4c9c6a5548d86f60e5c1ce8dcd27163742a3ac543092e12142ce94750b920e741e74e999b9200a444a8ccd1d3251d41bd8397073a0e8c6e68dd1191e01541de948580ea41d438f4e999a5e372444a8ccd1bc252140218c8f25e252246e8838b27163a646e654898a860e742c75485912a150c02583a325e2163aa3ac0110026150c165849328ab16742c78fdb0b25514e34986bea89b053409a4895800a22546e452f18d2637b274cc7db027a352a44ac005199a377444a853907823a640f58d751baa010c6478029289a0d5c3c985eb009234bc0218c8f029a04f46a592f1026a09c42238d9521423732a26c37b071a0e04a268dd89d33121424b83d5000a33346ee83c1112a0af416781fd1d3201246e294851a5e096ca448ad89d3300146668ddd112a00a474c8d74a89b49146e64e99878214e41ad879b0e1e06320c8c1911a87514c3ab4005912a0af416781fd092e12140028ce907aa388c6a18cab0086513474c807f1c8a515468f80d91cc20ef41be8af2a8ab)) (q (ReplayFast.packedGroup 6 0x146c2ce85c90b8a07dc0c080270a56065498e86090bf619f435f451b80560d2c0a6814f0a360604013804911be014c03a871f0e3a48742f58ed71cca389c6a283bd20b1237e28d814f029a0d2c0c080270092236e696813d1a8e1f6c6d4451b8056146c6d28d9d1ae220e6368921920d5146e015805300ea1c7c38e924b0bd63b5c6c586d11c4d0ce6074863f010233946538e5d1b5a387c029802b077a0e2c03a871f0e3a48742f583570a021f540d994c71a3503a631f80810672146c6728e89194e20e40748dad00a63b5c3ae876124964bf468c8d1b11b64d340248e1f0da2361246dd379277103a6040863f0a36329c41c83391a32339468d8e891a82387c6d68343010e013c015817b1dae1d7473887051f3603a46b148398c7e146c41c8e40919f05340a58049275920e631f851b194e0ce47448ce50102387c1c08f9501b6346a28dc3390102225416782bd058a150c28d81f7107231e465788cf11b6326c10c8cbb11be0dec2c786931945237e7ca946318f9233e9a681950092524c1ce8d3d0b2d20e6167833901020b1406d821d119e237c1ce883928ca29e246fc08101b60b3c19c82c5043a053c0a682bd0a3607dc0c084850926237c75194a69e5b332c6da8da11f2a3402751d46510c9237e19c80db01020b3c162821d029e053415e851b03ee06040ca802728ca235246dc181029a053c1a5839311b5233e0a7814d057a0b3c28d81f7030222542a1837b119e3a741a5856911b7009c0ca8592919f0af4167851b03ee22541bd8543262e20e42c98569116f37d41c08df09073225415e82cf0a3607dc98b83390102036ca3282c5043a06042a185ab029a052c246814f032a064c9a680270b1e20e44588cc70d260b8c46d86db067e13e446f88b7119e0c54a244e018a860af424285930b2e146434686930d7e171245fc02b0062335228dc339059e0b14a34945928c60ce40409465112a380499483390802100c92394630a3622fc79686991d465224025934c9e5b0af4162833f038241f2751c48d0d323cb4a448471246a159ca1e48bf912a150c040814d029e3a7445f88bb14f2009c0e0829f24123a8a28dc14d0926053c0c0851b1d3a22fc01380492459146e15e82c5262e0cfc3499489269a012428d531783764e2228dc543090a124c34994890b2e146c0cc931708595166994814b080605d2994c4852652124ca2c947d873a1092a2cd329112a150c2e485cb090a1464249858f198e1092994c0db2651514e6c58d7f0ab64ac2994c2cf06720b1410e8081265250eea328a82a6534ca41c9839d06720b1424688950b961adc36d814f029a150c2e485230a4a009c28c8521090a124c2c694530cc24bdc229827d03820124a1d545386720b149948393073a0dec44a85cb0d6e053c0a685430b92148c29280271c02020415e814b080a3a8c19f81749d47124c2468451005205340a581bb28ca05d409a83231d4601d4390876b044a33840f18d8b19fe4e446b85329912a172c2a185c90a32185c2c74e01867232bc63c8081059e0b1464582190aba518c63e808700b24bfc1f29247193519e6948809e867322542ce8e010cf20ce274ece3d0702386a663c2bd090a514a3f5c02f0056331a33cc5432692171c2b282bd091a0b1424285e30802163c36f86bf0cf21b6219cc8951c0218fc0408ce5194e387c01587eb1b0a150474e833900a636b274ec37b07021d6c72047eb994e152c3f5854b269236b420080530eb601d4720871d01b6158c74ac5eb0faa346a700c8950c7e020416782bd03ee4ca4a2c8ce503b6152c3f58e7100563a7472080551c02153c9a680491a8204f403a8d630e3a513494f84312945380674e8e4100563804748855f00aa053403a871d253e1f2ca5194b31ac5380674e8e411c0251f41918e950d9a13dc37d547d80aa00ac03a93470e42080c3b582249c031a1470054798aca178aa2cc8950b3a1594a2c53298c7e22546539329194551b60dd8c92a653159469e94888fd70dec3ad87eb194e15942c78ca31a7b1a4c65d47eb86f61fac1c08e411c7a1594a3e858e8fd70dec70f85650b1e386c3498e328c7f18fc3f58d3d06f61d6c51a838d070e51b269ec7eb0c7e0dec69e8c9f0706532464d4d3d8c7e1fac1bd838f070e532471c4d2f9a5e327c1c48c969a5f0e341c78e168fd718fc04087eb1a5e0e3466a8e271a3235ec68681e327a251bca3c4d2f8fd6020463c8caf1912078c9e887530ed651e468c8c7c946b326c1bf8c968fd718fc04082cf058a28d46578c9706fe326c68c8c7d043a08340a7814d03020d2c01380491902052c3f54a35829e05340c08081071a0e1c709834b004e28d468cc2cf058a053ca304a35809234d471382cf02960b1410e8d0d041a1fae5418a0b03320414591463f8c7e28d469e948f005634bc3f5932900aa01d438f871d25fa487494f87e901b634641ac8e269a334cf42828d0c8fd734bc31f8a351a7a523ca5b94870fd61c9406d8d18a96f020416782c5029e0e4410c80cf28ca2d1aa43ce79267a386a68cc02b277201d468c805110de33ea994c02b1c92384c99e87e925fa521a697ca351a7a4ca4a36863f0102523c01588950a9652dc6978e9d2972153c6d0805328be01d4688871d0bd61f72a5cc5330b3a00ac9bb8e510aa652e438f92fd243a1fa41ab857b0772) (q (ReplayFast.packedGroup 6 0xd1463c8087017a323c074804d059e052c1628c8b042e01bc0bd85630412046c07283ed09f203241f183e5195e17a4397813704e206dc3ae921d02820d7c04d8c810846325c65980372611026e39480330e0a03f404d809d03b607a40f183b9195632242a593488283281c5ab84a109be1f44227814100663d0a397c14b09f205d424682c508921b6419e8c92819308242b1880d019209c439781370f424d9a69cc1e3280a3222678c64908a133760a6814b005a1fac9d68cc2950f00f42a08a870da1335627e86be997f148c28a84010b9103a604080e301d12a1e90c835692db0e0c1c48e1291874f2c9e848919c260f6471347b18a2a148c2e4463f99ca078c6c2433991863352040c63f0101069e24b848d090a124c66c81e31b01020616787b1034e020444a82c5042e224419c94650e46220c46093d10eae493479b945c9183346c1048dac910735c41048cfe8e471674997433991220b141678217057a1ec40fb814b0672220441b8099253a230219cc1a7058a0b3c10b872301d2125c0a68485029e0f3c19c8883004d224616282cf042e1c8c0d380e9010233646658cbf04120d2c0a6814f11064d34013923d0106218a441c497090a0f3c03f807d14fa29e41f78a7a8e47069c0748081059e0534162814f110618fc10b8723199632fc1ed820914fa231403e80268e470b14167863f042e125c44182bd0f6207dc0d380e90102121466e83cf150e0ef4448872303c601fc57947239ae21c8c67f856307b6021c1049360912305340a78027112225b40f183db19fd33761be8a879af634346ce81e307b6082456649ef86fa387a461c1e31af5220e29182bd059e1ec40fb88950a2a52723d8c1a701d2020444a8497059e05341628485029e060402183cf269a009c19c863f042e1ec4441934728c9220e46188c7077a1ece1ed8d0c8f63332c65f872187b60824463463f81ae03a219cc34b01d2020466c8e13077a035c1a58da1059e0b1410b8d110412230a0d3c0e9029a053c0d38e3906960ce40c08043004d0ce66d28cdd01d2020416782bd058a07dc14481e301ae085c68a820914d601f444141a79b4a03a40d38cdd01d2020444a856300c2053c0678d15010e4cb497f875d07ca492c732859d0bce15949a68e5d00864f4414441a7859e0b1406b821681d30b3c162814f01d234e439088950b3a18fc074833920b215942f381a7193e38e402a88bf059e0b1410b94771b491c860748339034e38e464f83811c2d1c0e2b192b0834f1c0c45f81a706721c841f787b1077a2a1c66c47b19c2601541ed8d0d28ee3672390c70306721c8466c838501d2520c07247218e06069c1dc863f01d20ce482c8895077a384c1c289ef034e0ef415e82cf03ee06040a6814b029e292c4d080270092067c69a810517351c0e0d38c79077a325a0d3c895010218fc074833920b2125c24281a718f21c8464483cf192e1c0c9b58565030205340a78981004e06546788c928e07326c1be8037029e32bc1ec855b1f2a366463e87b30f62033c90e87f304061c0c1ab4721859e03a4162814f0e4234e6a3080e48e430af4167818703ee225431f80e906721c8482c4d098a8634220d3c339034e0e141c58e129a1316742b285c7198f331c2c741a78672069c66c8055117e335403a871f243a0d5c28092b1150f0f6ca418cbe834f020431f80e90672416444a8497059e0af4242802b034e061c41c81f7079e384c4f7d36b2716389a0d3c0e90c7e0ce482c8895092e0b3c15e848d090a124c0d381f71b024e2c6c58721a53a4daa0d3c1a701d218fc19c9059092e12141e7872113de29b60dd8df493df053c0a68181029629b44f78871004e01240cf8d39020a2a1a390c02b00aa4abc074863f0672416444a805500561c846848e4d20d642441b392f51b3941ae24682c507b20f6c753859d0aca4c7434a868329593a9e24b82cf091a0b142428493029e0864a394e4d80aa4e5a684c055005634226ccc3d907f13426a428df08e4301540dd8d99214a158ca2f8d08834f00ac04080e9112a18fc19c90590a86125c24281db03c641ac38f871d0e42487494f87b520fa0f3c9b581a7037641d46fa41a79d4e0fe41ec8df51c26069c9848e4c9d4f389c7049309034e3a9a83ec497091a12142498d8100aa35c4852856328be33fa83ad38b03b600ac24b8485079e4dac83a8e26a0d70ce4a4593c6a0b333946538e5d1c8200ac1c2805520b2521470f5059877a387a41cc38b10713a8e30485fa91bf386c1c58e588a3707dc2e5433981d20ce42b4834b092e05342428493029e146c7518181004e0f3c02488df072e109a751c8950672146c2ce80e90a86125c16782bd090a07dca3a451b8a36322c0748081059e0b1410c8caf0416351664f8c79092e12141e78c97077a2d32678c5430596124c2ce931d0a561a3c34185fa8a37020407483390ad222542a1834b092e0b3c0a682bd090a053c28d8ccb00a635141e788bf19aa01d438f871d243a17ac76b8ced0b3a17242e281f703024c24013852b19e20654304931c9ce301d49608ed69a8b146c0748cdd0716335228dc33926fa146a69ecda507163672696ce650716389a46fc8950a860b3c0a682bd029e16742e4859303ee06540c080268a37020407483390ad222542a1834b092e0b3c0a682bd090a0b2c249814f079e) (ReplayFast.packedGroup 6 0x3cb42ce85e70bd2347ca5286d926f636e435b85c51b3a0ee46a2c53306ad2a06074804d1bb2339468d802b13da01d438e85eb1b5a29ee2b187d494df167436685e487c70b3c162821707c629ae03881c48e5f27b4720857f871a384a1f1c7eb25860ce42bf8d4507c627b40d38d110e5e29aa4f6c38729290f8e19c87eb0afe351424b848d00e2039496180e9009a052c242849300ea1c7494f8a6f13da0f8c67f8d8093db27b45358a79080a10041738a81078a29ea1f1c7eb1a8a4b0c074804d07c64dc40f1872f1a3533fe67f85051b1529be3f58a6f28a6078c1f14d459a8a37346828dd91bc2154431fc3e5256115fe19c87eb258603a402683d30b3a15fc6a28dd91b9201d4299871f243a0d5c2f383b90a1e4d222bfc33925860f8c53981e31d9a33fa19cc07101d215fc0e282c500d60b3c10b804d07a6203419c8dad1ae23654665863f1b390ce6074804d067237847448d8b19da389c31fc38d26e10ce63f592c301d201342ae876125fa01d48f9821514d6337419c838d0c7d3376a508dd88abb157476b81b3119f0854682457f858a03a403582cf042e01b4026800b00e20f4c74281c7101a15fc6f08dc91b2a34146ec8ccd071a4e422bfc8cf19ba348c68d8d010afe343266eccdd0e3a4bf42f587e91a821f749d38e889a8336b46da933d1b39233e6a0838d1aaa233c09e8d34a3e7346c1c68d0c9e9b01ac0724d419ac6233c09e8d4099bb01d49dc8cdc9d0b3d346ec8ccd01d201ac6828d95009a52849c88e851bc13d3607482c500d60b3c10b8e8528753a8691486b29d0b0b14074806b059e085c40683d29ceb3cb46ca4e45808e3912730c6950b211c2e38593728d1b0e74346859693df27bc72e4e458a9607d40d44e2380f202026eec0d101d136c610a83e516a127be4f78e409b0f0f94a574d67829a053c2918525004d020607180dd0101347e2b585e699d30dec9894cab80aa00c49cc43d387a6388a44ac0e107a90f4e6ee8d87112a01346d88f4d195600c46748e450ac639d41e98e610236036c0374ce99bba36c47a68cab0062361c44a804d07a63984035806d1a3e359c10480750e3a0384095808719d139d66b380691a3e38163bc87d49b0f3d34655838d070200c47428e451cea38146c38541112a36c46c3806d1ace01ac68f804d1bba08247508ce9010e4db4095874e9c0b151c70281bb27093d361e98f4c9d430f4c0708e60959b1e3c94d489587a63984390c0e101d10f4e3908d871c46150401e83ed090a125c1e688951a3e0f4c6748acd19560e2c02793989693052ca4f4acd859e0af40a5814f007e07e405d4a058a8200f495f929a8e430f4c674814d029e06040238db1140a2b340138e230696391403085630e420344655803128bd1c861e98ce9029e011c0a68acd1bba0604013834b1c8a36c416782c51a3e085c3904acd959a359c7508ddc959b2b347228a051b62046c44a8d1f16923772750cacd1c8a28146d8806920ce347a5a4c2cf058a02f41ed820900de085c03c8b44959b01345028db100ce01ac6558d1f1c4600c46ee820907ba01d4742871d0a8e15a42f581b30ac23a84702868303761642502cacd1692019c5024b4987a633a40238181029a053c013834b140b388c1be8e44912b0f4c0698ce887a72d246d88a0519560f4c68f8095112a00ac02980750e3a4a7c2f5806b00d239146b390918ac64aec8504b49940a2b368f98caa940b0f4c68f809521210f4e04a92ff19560f4c1ed8e4500ce22521e9cdb1017a0fb424b8485012a0f4c16782bd02960b140fe8ddd042e08245028b4901322b3297fc0bd07da0254960c07101c947ce1c58e228a1308542ae83df23e504ae0bd85eb036606bc284812b0dfd4abe1c785572789491e06680e8a44713440b5509180c6225283ec06b28c5363e1c28d8ea0eb20241ab506b8a5e15e282ccd2f28d6385a828cdd11cca3b5c6d24f43894e0bac3594e4d9ba20f646e64df5825a18ec6b54d99a3960ca26a2cdd9070e373269cc38d1c3532ee54b80c714f132ce68d83831a21324e63c83df07b63922640c4a70d6531e624b848d090a124c68a924f07b234425abc3832445225e2689051238e4a221f1d3c919c9032627c81748137323c04d8c7d057a0b3c06481fd01b631e465581e9112d08a69bb9270819303240748c79191e002c11481e307c651b46444229819203a404d8c7d1916323c0268acf195e15941144acf84164dbc76b47a18a86006400d82cb09261594a2a42298b3a03342f340c981d2026c63e806b1936322c2b18c79194e032464f838307f6325a0a0c1e929310326a3f809b98f2323c074800b19160824064809b194e4bac3af876b0f4232ac1f182268137026c64d80c9192605042a19385194505060648c8f1916082416280bd059e085c63c82bd03fa32ac0f48a6a8193323c6458209058a02f4167821718f20af4064809b193605046478c8b04120b1405e82cf042e08a41c98d44845305042a1809b193615a4074806d0b1e15a4246849306e232ec33e869308a905060748c8f1916082463c804d00160af40a58485194e07140e3855725d61d7c3b581410f4232ac2a58229044e0c8c0ed8175035a100c27e825b0d7e172a406c56d268d1e860f482268e5f031c53743e383b634e20a0c0bd01c903260fe8cab03d22b3a04dcca306ba))))) (q (q (q (ReplayFast.packedGroup 6 0x3a4076807107a615f41f193350ad20114005833911be014c023802907a601d438f871d243a17ac76b850106ae360c73c83b9140a076c9b54501808e0f4c28085410366362c10180110026150c15e84850b3a14ac2f28a6f0fab171405b85c686730ce469a457f801649122bec0ed001603a402288da87c715a400580e9008e150c0a6848d09260e4c92d8f470b1e070434182970d3204cc22a4339a952386a076c07107a60ce40768cdd07c60e1c1c7838d1a5e34e42818e130afa002c02294be8afb0f4c0a5814f0176367406a81db03ea155c6868d7b0faa00bc3c7817887c703b419c8e1f0716038472e40ed81da376470f80311b5a15fc72083e30ac6014c03a857d1d2a1c721f1c0ed1b5a014c19c8e1f006201c41e983e300ea361438f854b1c8a07d40d6921d038e096c9848e8c8aff03b46d680530672376470f803107a6052c0a7857f001601ac1f18d1b00ea361438f871d03ea48742f580bb265a1f761dc92f48aff0d2c0768339029a053c2bf8d850f67060402380268aff03b46d680531c3e00c403a871f243a150498943e39c3e0d662a080310296053c03a8a050e3e076c90e93bd017503b619c807107a60f8c2bf835906720f4c3d980ed119e0ce42bf87b31b3a21bc02980751b92519444840ed87a6140c04a814b029e002c026806b017607d46bd807518ea36740768d0c8f6715fc1ac833907a60b3c0a582c5029e1ecc005804d00d6085c3ee83cb101a02ec0ed81f500ea28146ba888311211f766e887dd1b491ece2bf835906720f4c3d988cf9812369402988ce98130b3c162880d01aa085a467c557119d1f7668a87790fb9233e1e982cf058a2034a2f82168f6714cc2bf835906960ce403882cf058a08643d98d951ba237840298c09008e07146ea83911a32233c53c4c0987a60f2c0a6814b029e009c05d818103b628146ba47b390de51943d9804f00ea224638e92fd0bd61fa49688d408f6734043d980530fed21be03880bd0f6603542a88da500a641623d9c497091a1214249924f01aa39922bfc57f00161ecc1ac889100ea014c0288d4710de36a2448c3390afe011c00887b306b24bf43f488911812014c9574c09a5fa1fa438f921d06960f4c6ce8d410b3a15b498483751b72154c2a48dbd0bea14aa448cd7b1ae214cc3a8c5570af115fe3d9835906960ce41e9814d029e1d441dc8891181201d438f871d243a17ac2bf92931af636740c087dd004e01ac6864c09829a053c0268053004e06046b8489186721ecc3a8889107721c7c97e921d0fd24a4c9658d9c8ea30d643d983390296053c05d81db0ea205e43ab92fd112301d4029804f01a634023a8c3d3029e052c05d81f51aea35c4029855700ea1c7497e85eb0fd21f7496883750ea11ece19c807107a60f8e0148031005e00b41f147519a1a080c83e43e39af634d42a58e4503ea06b412c81c686b30ce41e983e306b200a4018802d292e34d42a581f5035a09646f843598f6622441e9875100aa01d438f921d06b20ee46a2850286b3015403a871f249648741e9814b029e02ec0ed81f502f20d646bd475187a6052c0a78e390796035405d8d1103b607d40278d7f00ea1d440bc47b38f661c7c03a8055009e034c68847b3a43a0d6470985552562034c3d9489187a6167405480ab008e0114448871f291601d2448c3d324963d1469a8d7b0a6a063c2e482430a9238aa2bfc3b9079637449498dc88a070f2c70b43e386720f8c02985570a0637346f087df1a0a15fc95887f580623722397c1f5017515fe06a8e4c8afb014c005802928bd140e1f18053067202542818c770afa002c014804700ea362c0768ea68afb140c63b8053012a0f4c0a5814f0afa0f2c05d80d503ea348c6c5802f01da01d22bec5031c92125c24684850926399483380d3249d140e2ab805307a6052c0a7820b1dae1fdc567875f0ec2140c29981db0fea4bf42ee8075005202ec1e588911c2d0f8e19c807107a6052c0a78da11b6a01546048d710a9639140fa8047038e06b405d825b079636e46d28531261d0ce6074804d067215f439783e3199600ac03a92fd0fd235021f1c3e30afa0ce4397857f117e155c074804d00ea1c7497e85eb0fd24b44662820b06ea3722662c0e9009a155c03a871d0bd64c2c138929f058a01a42468e491ad239e43e983691d5610c470486850cc62d2436d457f81d201346ec8ce51b5a3a240158e708afb0f8c06d83d30b3a03a41f18069067215fc923857d1c8236b46b187d31a3e3a422bec33907c615fc074804d0afa1d8497e88bf00e915f619c83e3248e0f4c2ce80e900d24d1c68f857d1b4235649828e508afb03a41f18069009a15f24f6cd4b0f9637a22bfcd8f1cba0e1c71c457d8afe00ac2be89ed1b5a358c3e98e908afb153c1c380750e3a4bf494f87e90afa0dd46628d471aba20046b54cc58f9638ba2bfcce5198a332c67a83870fa50f8e19c83e30afe3902537ca8114de49c2540c48d058a0b2c24985fb0d6e1b622bfcd111b9a33642bf93b90e3a17ac9758da087c70f4c1f1854b06722a0445f807101d201bc2aa8387009a01d438e85eb253e0da42188d8127063402693cd270ad629bc6944d81870e1554074804d00ea1c7494f836908624bf43f485eb0e3e487416282cf042e01c403785051b024e0c6ca4d81870e0f4c24682c525d6) (ReplayFast.packedGroup 6 0xe04713421380e2084c074806b01ca03b40f6821301d201b41e985430ad20dec2c7848d092603246fe868308aa0dc2064c2bd058a1a4c34c833f02960322109c0d307a603b416782c5042e1de40f6837b01da4e8c1a5863f28ca0b14167821703da0dec16580e11a7a237c69692e90516084c1c58d0d1aaa38bc1ef822984ee2cb2109cdf9169239b20f6c63f06720f4c0768543059e0534162814f07f21cbc114834b0ad20e4c9c382170b1e2034a3288bb004e013403680e1058a0b3c10b9465117222f416580750e3e1c742f582130aba332c6808d471b8207b434a82811655084e24b848d090a124c6768db5249e084c6b4422987a603b419c83f90e5e140c31f85431c260d64074801b0032013403a871f0e3a48742f58da11dae39242ce85650bc614ac2f38229040617143ee81b286b30f4c0a5814f0796035405d8d1103ea013c1ac8d7e87f3140c1fc870307a603b43da8a6d1c891ed61fc85031b42014c31f870307a603b46bf802f00ea1c742f58ed71c9216742b2880287f31c0c06983f900a6013c68043f9858a0d2c19c82cf042e18fc0a7814d0f6a009c0c08d670e0603b42b485e707f11ed638180ed07a60ce431f82cf02960b140a7804d00d6085c3bc83f91c8a07d40dd80bb077237c401894848ef315a49a343f98f6a0fe470b905100621de23dac14b029e362c713802f140a01d40ed871f017648749d043f98296053c3f581db01760ee44378ed70ebe1d843da92fd07f201d41ef80311a1921be6b88d9d005e4e5c9cf47eb959e35c45028d9c8e0701c40748f4d0c7e140c074929d009a006400d83d301da150c66c802b00ea1c742f58da11dae39242ce856510dd140e0768703005600b428187eb19864f7c66845038e0600bc01885031af521be2f185c5045214aa281c3d306721c0c018863f0296053c0fa80bb0a06367483380d31a191cbe01780310296053c45f8d7b07961cba381c05506720f4c0a5814f0e0627b443783cb01aa02ec0ed81f500ea1c7494f8cff140a34342828e2690df27b4381863f01a6236c1ae92b118f2324c4378da493db03b42b283d30b3a1c0c401c2cf058a179c3fac0d3042d08a62ce82bd090a08a2381c0e907a603b438187f500d215942ce805500ea1c7494f85eb0bce178c10185a51a8e1f2c6de86cd1b811fd62b2859d253107b604381ec8e07200c02a80750e3a17ac31f80ed0fea015403a871d0bd61c0c4f683d91dae36941ce8da893db015403a871d253e03a446d836900d217ac6da937f1ad1236e2ad85631b69200e02a80750e3a17ac07480ed00e20f4c3ea880301ca01a4828938d253e17ac02a8db5212235a2401c3d301da03a43ea805500ea1c742f5863f01b61fd61ae8e7528ca1692381c7032562156c6da47d58032006c2a1859d0aca14ac2c785e3091a0b1416584930c821b649d285fa8c7f0f4c07685430c7e37842b288030b1e167424682c51baa178c34086930db118fe3fa88db0c7e37343ea855b1811200e46d8dd1067218fc6e687d501da372401888030ace27b49a6480394de03b46e4803111b618fc6e687d51502200c6ca856318ea006400d83d30a860af4242859d26ee14ac93885f50b8a171c6f283b903b607d429e8d75122f0d5c90c929a900703b448b8a810d02372401883390c7e37343ea805525be01d438e85eb253e200a63acde1181339349584a818c7e373402a87d511b637446e4803113da37a42af814d1b2a1f4c6a5944d08620da409987a504e24d1485049ed9bd2157c02a807525621c741ed929f1a0a01a44f64a6f81da245c46d83d3092e0b3c15e8485199a0f3ca468de10aca4dac9788dc503ed245e46d863f00e20e9a46dc0ed11b60e746ea48db87a603b46e480310c7e37343ea805511b60f2c07480750e3a375494f87a11bc2141406d8d0491b73754448c4f9080d1f561c08dc88c7f37543ea837b0c7e01ac68283391b2a014c076856907a61e846f08891199a021c2848dd1291211841b8489186f615a4038814b029e37241c58dd10796522470080bb11071a640fa81c08fab18fc0358d9500a603b41e98dd5072e1e846f0855d0ec21fd48ee463f86960ce4076856907a605340a780e9004e359c6e4863f1baa365416282cb24be1f6c1cb8de90516352c13b89168c7f150c1bd838b1ba237541e58cc70b890ce607683d30672372431f8381071637346e88dd50ad2526a31fc3390c7e373400580e9005203b41e98d950faa37849c980d31a091f562b4800b01d2004400985430b3a1f5231fc00b01d20ce4008801307a603b42a18055112236546f08d190fbe34122bec0d301d10ce62be8339001603a4008801307a603b42a18891001636746d08381005236d468c855b0c7e34022bec339001603b41e980530afa3a744418d1928ca236c38e85eb1dae06cc2b18e4891b700a403a48cf891a0b1437086da9107002c07480110026150c448457d8672002c074801100260f4c076854300e215f42808883112316742b287d58a561f542ce801100260af424285e3045308a454048838052002c68c886f1a22345440e8d2290df014c03a871d0bd64a7c76b9051214a3922280c00b01d2011c2a183cb073a14022bec00b01d2011c2a1807106f60f8c1e585019c02070434c94890a3202a42e443e387c60e041c58e3887c7519c70943398016)) (q (ReplayFast.packedGroup 6 0x331a67ac2c90576099a5e9c12517a533b611c85fa8e171c2c48b4ce584ce09a402481a8913b226c44e852a9387270c4e3852a99c719249914ce1846e009a66ec2f523ae47e411c852a98ef12c463b842499b312e40b14cd19c8a09b2666c5fd04d9323e32c8c8e99970c8435386590caa331e8fc8f3305a9331618283031661330e289850f0cc92a16542826c994f0bd46534cbb9b324a2265bd1cb064932ce0e882f5005247840fb4caf833e07ea653c1f9193f093416a4c9b822a058a64bc5e10a55324e12681fe991f19542954c8b88221092644c719065132163ec80fb0bfa10aa63ec5df0b5131e609684cb02d131de24783cc98eb0bd408a80b902c530260d4804307592d2632782829657066c2954a85859207fa327c6450c9e14aa540c1d103f129fe1be8f968d131a8c93443e38d120f8a19cc3830671142602c850894fb155c8354a6f85be51221e2c2e70789091e170824694db0e0c98749ef8aaa49e21fdc38907f50e4e298839286d714fc1b543f987f227ba41cc02f1071059e2658166946b0b8c8c049ed85ea4eca4b6c05926591df61a4877c8eff0d243bf440d86921032119c17f04651cf6173873c9173134445c4891861e22423d0c2eb0f41255e01e939e8b4b01842d2491780764c2246fc2e927ed236e1a592e88f97017c3e547038a961c0a463c2f32805231625d9420836b06f40da48c1862a472440d84d1117205a4315811b08a91cf6252873c917f129419491eb0e7922f625082e309c21ebca1f48bb8226058a45cc3150d8d22de17584a70e7247340ab93ab0fb1224626490a691071324184862f281e0cb2437c4d5063e1b62432c4c309c110a630f8428903b0bd40a580ad23b6120c0b1480d824646f2401c4bf094213823f5cce319c212623efd27502d11f7616182b703f11f56265812502d11f4e05e816a8f6b138439a86c68f670c7410b47a1894e05623bcc5c320bd1cbe26786d90daa0c042e8923902d51ca632393408e07011c0fa81ac8c7f014c968457f8ace1a042ca455d829a053c3d94503888a198a280c56d0bc50f8e35b83dd89ee1bca1c9c5530cda15ea1b5c243031d0ce6030930e85974c940d940ed8c2e1afa064c069019d00a60648029194603b40318ddc81db03b4040806701c600a4114ce3d1c360df472c40ed80520204167848d058a124c033807900ca01dc10b845314f24a1c6a58d47041233ea01fc541072500a601f802900ce020204dc0b10b8900fe064803f0052325c1cb8ca7191e0dec645855707ba0dd463e87e300d617ac04d856d20fa48ac101844703660174642409b80d6346201fc0c901360f4c01f8ca701da3224a368e4481db032404d80d301920f4c014803f194e0ce464f87db190a323c1a582cf058a0b2c63e80ed1a1232bc10e83df041a4ba465b828b0452322a076c7db190a015c1e98c97007a15040ed929b0e9e322c2f5932d1dae15846578cb70f42497a01fc0c9013600fc0708d2e807f032404d802907a600fc65380d30afe31f404d80e1193e323c1a582cf029a0b140a78c8b042e082445d80270f4232bc1ef8b44807f032404d8c97191e322c06983dd18f900a606483e3013603841f180c906d600fc51a8c970a66326c2aa8c9f24f21f943f1929f01da48742998029262503b6064809b0a02013407683668a031404076c3db01d90f8e1f180808a0305340a7895712b2009a1fcc96d1c720dfc70b43e381c600fc1b582cf058a018c10b83f91c7234444b683e287f30dac01f80e307f20b141678063042e123424b806507a6121424985011a2a340467d8383103a1f4c693924e8a030dac01f80e3058a0b3c031821707c60dfc1c18e1687f30b141678063042e37346e88d0507060f8e03b8cba807f00fc0648ca701c600fc72080c9194e376416782c51cba020403183e31966085c46083db00ee29f21b5ce2306d50f8e0318dad20ce346a1c9c03d122d0dae01f83a901920ce6070809a81db034c63e403f819200fc1d18c8f073a0f4c076859d0aca0ce494c43598ac601842f58f48867303241d180d3013500fe1e98543007e15943ea8d090b26163c07481f50d32084e06e81c0807f0f4c2a180c9059e123416282cb0926086419c803f001601341ac806300ca519403b8f470b2e159c34c86dd0506116c109435981920f4c0a5814f013632bc6458ed7192e03b43ae83cb249602ec0ed81f51912069e01e8541253500fe06483d30a860ce407481a7007e140407641a787a603a42a180c91ace4d3466385c50796069a19cc2cf058a08641658493191e37346f08d9511b60ce40748d19007e34146b3934d07ca08542c9858f118a231c7ed43399b9a01846f0806300ca34142ae8d4b07ca49b43b04213950a29fc6fa8a76834f34640d38dcd1ba237846ca8dc91a0a01841be87de834f069c07441ed829a053c4318865004d069e06e80ed9936327c6578c9719160df440e40c987a603b40f682131d3a0dec2a18071019215943ea8d090b26163c44180e8819307b41098e9d034e18fc1ac820b0191069e6d083811b3903260f6821307c607b410983d301da0ce431f83590e5e0dac1c08da100a63b5c3ae872906f6224406d80e1077234440648cd92116165c0d381bb116d0dae70980551b3a16943b087a311b6036c709805506f634341f2836b08624a2c71943599c92) (q (ReplayFast.packedGroup 6 0x407c778813d1fcd3d363c284e49a83206c8e481d1063a3502107c311041d182e3058f4ca70b1cf48f58e26a4f312cc93c4773824a0c443b9538386221f52972d3fd25ca0f42991c4b3250a1afa640c2eb0e7247343d08c81012a4c8a9c0c1250ee7388c3ea420fa3921dcc3bd8165041e09e29bfc40f118147f68fe86b2a6fb08bc9a44bd382462f4a9a6c30d269948362a1920ca6f715343145379852e11643d95377896a109a8c0c30323014dce26b86da8c2b16fc30a86bca0b30c3482c52518966109286dd0db0ce5336617d8cd89177048c92840b3896a0bec05988baa4030c7490053718ca204d296ac31725a94b66179831725b14dbe17980eca6cf085485d536185be1aca102c20504f117de2b785f6a6bb35fc318934d8e8e36063bb8d80a693073417087069b0308bc6c051fb823647ea6fcc3151bf24eea9a0d20d0b3a4b42746cc671d1a2c3a3bcc2fd0ef14ce617e86090d7d4cd617e82d4a65f0a5c141532d8a961712994c08f076d4b2e32492caa64b12c421653238b5607ea835c0fb085929ae2b98a6a8e7f08bc39f45f985c604148358a34847f17e420b823e9e933d2435e51f386320bbc8f94e91862a3a4298ec23d05054c5e18e920a904b0c24412530f8a3e14942f152ffa392206c6a052f58b1a11b41d652f185b24b128ead1d50fb203ec92f52e99b9a28d296fc18103854b6637692d5852a0cfa076c4b301d936566ca8c68a53b1bb494e40b7832a02dc0fd4d959b2a2d7a968c50f0bc948a60949228a59711849835213a4261e1a962c30906514b0e3c3881b277542361a2908ca57f04940a152bb8e72054a94cc4b725314ac60e3947904354abe2fa8660a55b12cc35f529d853e0cfa94cc5bd0c2a1aea6b3c31f1acd3ffe25b905f0d7e16dc2de8ffea5270c5c149833ea51715a429552798c2e1aea93ac7b3043639661648e58a11b018484685a4a48b0c7414992450e96208c45c94070c561744a0b524585260c542688ea702d202f408d92450f6549b618f864b24d31b9c36c525f8bfa379292dc3170dce192c8e15251861a47240b29247817a085a922c2c925c1387e70f873aa47715840d951b5a36a46b2914c30f0c764b544485223860e0c9290cc5470355484e8e48ea6a403472440d8d4b059235028f9c1d12122207c3a28d40a3df16442a2842aa3c3151c0fd51dd8b560f428dac741103247c28c0d18123dd186e30d860b192d46b62538a34a303511c19250a78f1235c2848c2eb094e1ce48e690909a830c546a050a58e6e28d2020c041023131e61868c78a1231e8490086b2a0fb1ce40ab506b8e761dc41225067802e046282cc12d099609ec9ed8168a0a315143144fdb86320cfa7cbd21304913e1640b832f14693d3630d852a8d6b129c17586b50f413d260fe81f9008e4d627a3c34f084937d66fa8786992f177c64b4dfd85f237f43614f4584d201241334f33a38e35fa796c4d1062a05a2755c2f90c4a12cc3614ea7862a488a74ac4b107aa123c2164e918652472c6bf4e8d8b6630da744c1d7014a49ca742c5fd270139e62a3854504d539d62e880bd043539c622787469ccb117c207922c9cbb04440d1c1a304d5209641286c89cb31b341414e51a5c201a410d4e4d89ae1b72724d407062a13448da4e4184ca38240d44d839b0635fa71ec54b0b8d187611a861d169138e635593389b73103c22f8275896210920e5c81b1b721a8c18691c91036488c13a80bd0ef6072c10e4e2f8962379213ac30f09a222e413a81689c5712c49284d278c321b7c46247c389720bdc69344398f8610e2713c2db065534363128d0c9c471d1c70fc44f0285386e4bc897b004d380630f84b51c0103ae70480eb04c9384e40786b29a97134418a91c91036352a704c2650a9a09a2595c1151a1a09ac11c8b2a9c0304546f24dfd84ce152c6724df990461d2c3ea4df5903622e26f8c309065537a608782689bcb11848e74de18c960a12357d1d30d5d37768e987d89bb30c2c1898bd88d6b1d0435a4dd58922120c2134da18aca36826e6d1eb06511f7e26587de9b933fec0a44dc58d4a0bd465381f9090a096c3614dc18a3a148c2f14dbd85ea188c2df86bc9b731744a03464385d64752306c4150c8618346764d55862a13446aa94069b6b16746534dad86fe3c1a6c2c3151b0936a611a82809b4b0db49d84d8b812a362a69cc2eb094e34e235ac8190d6936862b386dc98eb12d463a4d9d89960c54448812d1aa936562ec8c4a849f093c16a4d8f8ee61cda6c5c32f0f4136160e88217241602f42e892231b07471ca034cdd864233726c0c12304f5326e25a8c9a9aff13449444d7b89460efc3594d758e024ab26b8c3030651333607d8ccc9ad707540fc4605a58a18126b4c2df0d61359e32d86dc9ac7064c0fd4cdd8bc2177c66e413b8dbe192c09d86be9abb0f944ce4d59899a46b2412cc89104935568e381689a9722e47c281689a8f06146704d41a80e48ec9114d3d8782446269cc6b324061e8269ac6ab03aa0b52697c573038d336605c8cd89a5b08b43bd4d29829a08dc8eb4d23894e0bac69181569a4f0444a144d23a4061f620b0c16101724f3a68dd1cb02c934662fe866e9a2b12c41e64d11860e36643ea4d0d85ee4b62684c2f50592093c0fb4d05a39240146254d018a1e4d7267fc129028533ee16482bb059e) (ReplayFast.packedGroup 6 0x200410b8d1d0bda153c702480181b62002a86c7a50e4a4dd2a82d5091a5e06eca6a8ca91b5e014ca828ddaaa1700c49ba4801aa1234bc0dd94d5195236bc0298ddb100254167458ed70ec24bf403a80311c41200669781bb2a1254146d786ab0d4e14044004c21867a199a400c1bb29aa390c6109503100130860dd94d50ad620067498e430ac632a472f80530d4e38841d4803126ea200438e8c210bd64a7c985863b258d542669781bb29aa32a46d78ddb05a20b1c1bd8e2129a20e2c72f8e732a0e0864745820b1b5e0b1c1668f9b11b635941458e9304ee2ccaa83c6ab05a20b1c353856d0eca085c2f655059a5e06ec74b86971ce5540e35486a70cbe19842188271251d54063178eb4a9ff13f472d528fa51e4b1a945c6ab0d520d2c94554fd81b63282a7dc6ab092a0b4c24584831c6238541a585f69a5f34bc6f954f98ad2071aa38cdff29d23842697d4d5038e535464a8d2f1bee0e046cd82d1058e06042a38dc728e216142b282191c1653de1058b46a8e3371c6cd86ab05a21aa4163852b29ee0864a388e0aa9ef1a9c6e04d2f8d561aa40c0834b1a5e380c2a3928a9a5f535469754f587820d5aa79c6ab0d4e1402334c4450cd153c61c68e14a9df395ca76ce37070232f2a75c2771aa553a635286a709f61bcaa71cca51c7e0e0470e54dd9c3a0e2472d54d5a9c653540dc94dd1bee0dfc6f954dda9c653540dc80e30d560b4416386a701ba035c10b94eb29ba53a2a75c3891bf553a66cf8cd71c32343c71480870a11539e5898b6304462ff2a72d4e507060e2470a54e59c760dfc70c54e3837206f470154e18d561a9ca6e54df87be2cb2a6ac1b9037a380c06b81b929aa371c2f58d9b25d6342aa6ec56d0bd953563f181b9037a535470154db8ad617b2a6ad4d529b31aac3538df3267a140470554d79d364cf471254d58d4a1a9c6fb8df3298a14cc33589ef1bf6384427e86f2a9a715542ab8da2a9a3390c71083811951533e29985311c5941d61dd853920ea0ff23c7c56312da1e3c0d3549f85e6527aa66c0610595532e0f2929aa99300541db54c780b208241654f4b83ca3d2aa62c53306fe4b8aa61c5570af54ade95b842c8597155c16554c1860e0b641178325041e1e1a940c307098a4a0266ec6a719b94fce17c84ad27e549a618d9268a97f048c7119288a97b00c429c9312832315040c854b7a96e45daa5dc96d21161d7e395875ea97309c485054b3a96645daa5bcf2707024562a59d15906fa463aa57c0af07a14dd60298074a58f158c96347f1878200dc3f89374a3eb0d6c8fa81b6a95b1ce432154a989620f52a53c4a90849225644a8d148903123c2408424a94b12a42128683890e13fa340c67d0d021a0c8974a7582ae0b9c53a5315880612ac98a84fe8d7b0bcc35e54a182460c3464f549f8dde1afa8e7c4a908ba473a542c2f503262a12649c2f50592324aa4ec4a709ba486c3ec51dd8f9e1ce48e687a11e8602548ee533b8c864cec0b4549b946a4cec3ea5229845e48a2909d2130659322664487d69e9b0ca47a6878ca6df1bb49b7549986421b5aa4bc56906e1525693e92c48e6b1cd427245a98b6e16a2a49c5bd0c421b0aa47c2d9065148e60639238a91b1b8c3ce548b897e1382a43c2e302ad43be317843e9de70c4c3da4d599de60e341c390ee96af016c5ab461585fa185263ec1d918f90dae1898d58807300e41b5543f85c650faa3bc2cf005216ac15e81fca7af00bc144525580c24952095c05702554b5e18792d6900301844004ea1893e3a82594c30f1651443616e9476a1ab130c9eb84e086ef111c1bb50b986120c141818b369f573bf41c48f209f4b42e47d28fc704163eaa85cd0d5221a42e2a42c2e90d61520e1738158a8ff005400580baa8ef37340ac5475a1e23bbc1c090f8a8e7480c159546d860e1f52a24c7390f42025417a81fd059222da8e2c8b70f420b248e245fb8472184c2fd52a1860e4a828b1c7cf09c50dde0368376a1eb458c2714ef3a1ea0e0487e4eeda88e3bf4a248f209dd73bcc775837f1dd951ae1738156a8d30be4361535fa6be208a9ebd3d70f99519e16082b704cd51962729463a4fa0cb2a30c61f0859514e0c09452a8bf12ec361545d893e128451c4237801e08dc0878e4099370bdc64d40f9882603e220fc239083d51661c69144917f0b9c45f545585ba0562a23d44722a60e048b75453830607e2a26d4471dfa51261bf8f08a88f0e1c1c691389be30b7c6f847c58f8a18f2a1ec5ab005150ee18a9480a84f472c7135073861241caa10c2f9286a1b0a3dac4c30f69503e25b83cca8070c4464f53fd830207029fbc19900954f6e63c8938a79f02ac01340f9846e03e2078c54b01e14e8612c93a0a793189c1334a43893e128424e8a42883f184c84c4419883e10626f4c6131bd134f615b86dc95df34f48944a3197da2bbc39e8a30a78b0c4459c53bd863e195498e53b387822bca9d6c2df065127f616e82db05be27f28b1c74302d1327e262916302d1094e1298c9ea6331a9c11a9318a7570b2415d826ca74f0b6c16f88a4a743096c2154bef893e12745f7539fa3924a22670d1f919c20b528f4c4c509c54356106820921a9443610a910ca0e70b7c8f44f559eaa07ac8395399898a0c1c9cbc4e30e8605aa9c9c4c50f914e466cc816aa717131418394269fcf)))) (q (q (ReplayFast.packedGroup 6 0x3272031c53100c609bc071806500360dec00386ab05a21aa416382cd0302085c1f194e50af638ec6898da31ab6373c72182090a8e15fc295828b1ca6159413b94df1c9515ee298826f01c6539400d86ab0d5206042bd81b50a8e14ac0ed82c705a2018c10b80650d4e17a43d18e3b1a26368c6e78e4b07be20123d1c2c705a2085c35385e90f461fa46a48d4d1abe33f41ed880584122d4a3f4c48b058e0b4410b86a70bd20b3424887e91bb6341c6cb8de30ace0a2c22d8db08fd31a9c2f487e91b4e340c6db83db041a2d4a3f4c6a70bd21fa468b8d2504160f645a947e98d4e17a424582c7059a124410487e91d16399c2b383db0516116c5a847e984120f945a947a38706374c68b8da70a1a399a2bdce2106fa397a298c37b10150f8e70e8e3f06fa396a137c37b04de15ec00387e884df09bc3a88e2104de0e3c1f185310cd61aa43538e1d0cd21e8c71846698cd619b46f987611c5914c670c8e1d1b3e155c02985770fc617ac98582711f3614c46ab82771c610f8e13786a70a5e386470e94cf1c4a0f8c71b457b993209be1a586ab05a2125435482d309160b1c24186a7059a06041a1857b0a660e3413785f70a56153c2b68669009a01b4035806706de321c145822118fe323465c8cb104ee08540bd8b2f165a2cdc0db85d30c6e2012334c57b071a0604137837b0712202c64686a90d560d2c295856d0916120c24a82d30bee32e46508ca5000e0b1c1668f9b190e0a2c13b8cb1191a0b4416382190cd23242405c0072685143602c8ace84df15ec1c6837b0a9a152c287853306860b1c166826f269601340368067190e32346528cad196a31fc2ab95071962166c10a850d197206c414085308a1b05ec2f782770a1a4d140db4801800e02122bdc0070ea215ec654837b0fd3019c9a147518302151c945457b87160dec00382d1058e397c7398e0303623a4c7cd8d650af636bc13b95071d16376c10c8669841629da2bdc1b1058e0b3414545318d521a9c2b7866883eb1aac3528e3d0b8a07d41dc8c7b006e3512281c53125c619aca384007a9aa34bc4008007191a367c2bd8da31b56140c6df86850fd21f9490e87508fd314cc35286a713de369c1ee8dc28ea3001c40094d5191a536c6cf45039b5634dc6dd838d0a0515ee1c68dab1a6e36ec0d88dbf0a0701a41c941b18d521a9c34287a280d31f9490e94da800f53542bd8c990af653546978c9110021d443f185eb25d631fc0038c9d00c23b5c65885030b4a080c0d8856b19724c1464380690fca4874299837f24aa32940778d3719062d6c65a41b18d561a9c2f640078a0615eca6a88010ea21f8c2f585570fd206c4a7082031932001c0d941b18af653546588cbd29aa34bc2bd8c910ea21f8c2f58ed7000206c43f487e5243a1a2c65a930919311fa62bd94d5192220043a887e30bd64bac63f806b06f61d946588ed700ba321c6528447247d06c66978761036209f62418491084906c640094d50af634bc2ab8c910ea21f8c2f592eb18fe06c4281929f04fa32e49828c870fd23274030880b08620da495594fc96b70dfc48b47e980d2111c9318c9105a20b1c35382191962082c5b4863b16b506c60d890a10406082c64e94e11961140e3a887e30bd65354697857b192220043358761196a19b465c8ca504fb140c138827d25da321a281c6a90d4e140c8ff8c9d20de32c23a8d4d50af61d4464c47618d521a947024751a9aa34bc2bd88010aae14cc3a88cb50aee329435486a70cd619b465c8cbd0ec20dfc64e87a38ade111432f47618d521a94353933d19621bd414991fe8ea315ec69794d51a6e32922bdc8011a5e15ec3ae921d26f620042bd85eb0fc61d441c38a7d0ec24bf402993c70d561a94a6787a3072633cc6f58e9e8f4720042bd85eb0fc61d441c392e30cd6014c69787e90fee29f43b092fd278e1e8c96384310d4e379c67b86630ad60a3ca6b870319dd33de35586a5011633dc6f5c1f51c79379e35586a70bc6540c75647e9870e014c6e587e9298a379c335866d2a0a540c6f547518af61d7490e88011a5e1d449bd94cf2a1238729bdc6a90d4a096c9bd868b1c6e536e29995088ea334bc69b857b0bd61f8c40094cf29b61d441c7838d1c31536e6978d370af617ac3f1875d243a20042ab94cf29b654261c6933ea9b7533c35286a71c2a38b42bb866b0cda38dc71884f70a060a4c37b457b80a620042bd837b071a0e1c6e58ed71c2a541c71452539cce38ec3b28d169a6f1aa4352825b0d224dea2bdc8011a5e1aa4352857b04b64dec3458e370fd300c4908457b9a5e2004979857b0fd24bf4a8580531a5e200497987e925fa1f8c94f8ed725d6155c98582710c7e080c7148d0f29b64c146ab806929c23854963843124a601d40168d36a9b738a435586a729b638c22bdd4cf00a63b5c2ab930b04e218fc101857b0cd654241c9950f00624dd438f921d267d543e35486a71c6247fc71455098d4e17a475452f38aae014c98582710d521a9c6e580310a6648446f392f30af60e4c3358deb1bae198428195051b9d484629986a90d4a096c9bd866b26264844a6155058d4a1a9c298839325c637ac6eb866b0ad637bc6f186f314da13dc6e9442f8af210bc9ba4e0584b64dea68ec6a70bd12006a8295091a5e06eca6a8ca91b5e014c6ed86ab05a20b1c3538e210062) (q (ReplayFast.packedGroup 6 0x48742998063000e2a741c883951cee152c39681f5077200c41ab41a58d561a9403281a51b4e000471d87511cbe0d4c73483391c321d4472f853300c6530c3f2921d0ec2337c6e994c701a6345a1a9c00727a60d4a1aacd371ba90ce63368e6b1bf606c472d406985a20b1c35382170bd1000e02d83db14fd0006001800100ca1aac3528069265a3892034c063000e2a7400080691c4214bc2aa8063000615e43f185eb06ba1aa435383a50672143c1aa8e311b3e540c8508467241d0d5600080691c4214bc2aa8063000615e43f18065000e1a943538354867301a400180011c4214bc2aa80630af21f8c03280070d4a1a9c19c8e3106ab367c94f85eb068a05ec85092c70c7218ec3808acb0b5a2aaa19cc00100d2388429780031c321aac35481810a0a14ac2b58d9f067238a2034c0010006018c00386ab0d5206042a3835500d238c42b388790a550d5670c86ab0d5221b429585651c520f6454b40698a8e001c35586a9030201a4003806300021a9c56486310c5e4a3c6cf406990f215ec5624001800601940038069050a000407d80030b020d4e6ea8d371bf50a161dd8aa680d3000c03286ab0d4a01a40d2d32d1cc501a600080fb1baa000407d800300ca018c0038483092210b40348285034a0d4c54a846d15510d4e0038063050a06941aa83f106a50d561aa8a9f08d62a6a1aac46d08d22afa1a9cab108da2a5a142c45f1539069603180070d4e06941428353153211a455b83f115590d4e353862f154211a456183f115690a16555862f154506962a686ab0d4a17143538e8725ee022a034c5551f150006001806500c6001c24186a70922157c9e984250a06000401b83bd152a21c4555835508da117c3c9921d15522a8c2f587e50c5e01a414281a50aaa0fea142c6ab0d521a940c085470a56159c2e2808a80d3018c0348799034b1a9c7498663297236ba000c503000e157c9e9849109061094001806500c61a9435382850afe00041dd8a9506a611b4234921d0fca01a43798e9680d315541ba4001800e4f4c142857f00c61aac35380690a620964287854b034a3a1c0ed8ddf13de1f943f3921d0ed64c4c0008a6d1d364cc42f64069800e4f4c38582850aea381c03180071c8a31ec0348ce68e17001c74f8e4519e515fe299853d1d1d0a1600393d306ba1e64142870b0f46391429e8e9e850b4f7c2a38063000e122c16386a7059a12441d19369154215fc22d828515322a2c092863b1ad91e8e03180070e1639146558cac8f33151c03180070d561aa435286a703020eec54a8871155611b422f84690a562aa455185670c5e1bcc75a45038abe000c2818e5f27be37ea281c55f000601943968e630aaa001c9e98e690a7a018c2bc87e5243a4cfc3b08799194101a603485028f33037466f4761806e53d2396c6ab0d4a4cb2385c5470d561a942e28cea8aeb0374669455f890612442168dd51a6e34ca001c55f1bfe15d42af800309ee1a3433f8e0e8d1b1a9435386f28aeb38442afc55f000615d41cf8eb48c6f1a5c61045758aea157a2c0c483092241aa2bac6850aea13dc61045759a6e120c248842d0d0a018c00385310a1e540c6e1455f8006120c2488e7f084a19ec3b043dd89061244216439f8d2e0f72015c6a50d4e0cf427e86f88007000c03180071539000e2af802b0aea0f7434b8e030abe15d41ee86970cd60e7c0018df30b02347470545818406366c64a863f0bd61f8ca624575800600ac1ae8063000e1a9c7398e1d1cf60eac0218dff24de39f42f7866d240a14c40d58d3f04821c2a2afc0030056018c3538e971d5e38dc29985e9040653346e1453180924ea2001c62b0ba200ac1ae85710006060435486ab0a5614160038878800700ac298854d0b02152c296855f00c6000c74385750fc64a7c28280db1a41000e01585310a9a1604296855f068a018c2cd80031c4238b42ba85ef0fca1e640bd8d9e800700ac298854d0b02018c001846108be306a2c0c66b07ba3a5c3368eb287bb1a9435383dc8007153429685310056018c00386a50d4e000c74b84f70de61a5c70140038b36157c1a286a70aea1f8c94f80030e0217bc2c086371591160660894a3073e32d2001c55f0aea1f9490e8003262514c62af862b00560d741a28063091612447398e1d08a214cc298854b0a9a39dc73e859b0bde19b42ba87e50f3205ec6d545318a66018c00386ab092a1aa424584830d4a1a9c24881810a5614c473b8e450b8a1fac1dc803706ae27844da921d0c5e1cb2298c59b105a27844da862f0c6e35d2015c02b073a09be13e800727a63752015c0db01c2001c2a39301058e0b4410e80630056333c6778cc1041a0f945a2402b800e151c98082c705a2087429880630d56125435482bf0916120c2488181005607f495c80130a56153c2c08de3249e38a48438e9a805700ac003854726020b1c168821d00c61aac24a848b09061a94248826f0b2638f41dc854f03b616046f18db72976493a2c0c5811b2e341c04382151b0d16067ca8d03041629e2298c0e3000e120c24885310b0251f42cb45818906124465e8693084915ee2c0852a8a63001c9e9868d1ba909be35586a50b890196003849509060f3c72283cc80c7018c13794e300ca001c1bd85970d2653ba032c06500c609bca68406580c601941c3837f19310196137806329e2) (ReplayFast.packedGroup 6 0x129c35685230a2a100407080e301b617147b48f051f72457c226915b073a16843e791e8885f18cc27e84f3085d18ce8a88e191c2e16d22fbc0fb0c8516b627d915087f714bc1fd85ad08d2176a2d6c3fb094e17dc3e785ac8bef1ce48e683ed0f423d0c04a85ab07a215d2093c0970b5e1bfc380812706c618cc21f45ad88be16b2281c97b0962140a2d6c5ad09c11776041859087f70fec29885db8a46147428a8527138516d627684f523c516b626084bf132d16061758739239a35ec3d043fb87da0fec2bac9a107e22602297c57512ba1604272852f0f9e168639c91cd190a190a2c0c57512ba14bc1f6895907e20fec4aa457f877a0eec69c457ba4063d0a2bac52f0a630d3c2548531084e157e2fe80fb1a4514c61a794a68a5f14bc2af84a90a621d140b9946d1261153635384d523c514c61a78739239a190c3ec80fb0bfa10b2297c52f12aa14c4253854c8abf14bc4aa8531094e256c22e854d92ba13843e78739239a190c3d0873d0fb23d0c07d8095111e17f42d58a3511d22a1443645318a9a256c22e85308a9b131c4ac452f8a5e153427c85308a9b140c255853192ba13044ac452f8a620fb427c852f12b914c62538503095625748ee84e08a5f1394a4e87cf0bfa1ce48e686430f423d0c283c0fb0a0b02542d58e948a070d34a1b83cf0b56122e04a8d38885f38cc71b84eb23c50fee1a6834f0962109468a83cf0bfa16ac04a86b48743123c68a439f8d1e18a21c9c0e301ba3dcc14481e322010d562ce85a104390d4e287932685a725b428385b485973564775428583c600d41df818d2522422a137c3bd150d096e29c876083eb0fd41f98c26834b266406388cc82f7167496885c48283487c9fa84ad02e90366256949e80cb0bac8f68f4280c713ec31b400180ca00043a8814101b2018c0bd852f034a372c6cf805305961fdc10194e11c51069606c81f500c905ee7108daf006214e41dd835306ad019600087510282018c1378e251d0e00c42998db3000f155c2174001828201c406c83ed00ca000403180071c2a05ec1d481a51c8e391466d83bd152906960008e1502f603641f6814100e20ea40328063000e0eec54a417b8282000470a803100e203641f6806500c6001c35586a90302151c1378e470a720eec1ab87970fde05ec0ed93511c96159429589551022395c34983a682f7000470a80d904de391c1dd81410062018c29c83570f26151c1a180070d561aa40c08ee12572004c295817b1c9e096c6fb414181b20fb4032800105a20afc0c081410a8e1d4470a8c9d036a09bc72381fd077606947258c2701a20a120d2c6ab0d5215944c0852a828300040a081a519390a161ef8d12834b000406c8e151c86069406e8cda84df03641f680650e590696a6983fa828303641f68065028206943968cac834b09bc0338043000e06920a0c14100ce010c0038285034a3872142c0d903eb0eec1f68065000e2a9a0d2c399010905060a0834b01b2018c35586a9030232a46588c990a5e15b41dd852b0a9a32d40d281f5260609f685587e483eb32a42ab8c8c834b19b465c8ca5036232520a0c141192203640a08c99077617441f6806505a20b1c1c982191699050606c83ed00ca018c00381a503ea0a14297814101a2343ca638d9e828316ac16882bf03fa050466b41f580c603641f6806503ea153424184911b960eec6058399084907d602180d90ba20fb40328007058e1a9c0d48dcb24160eec6208b4d0bb2309a0d2c0d91c420eec6ed80d907da019403184830922302c1cc81a50a9a10920d2c06301b20fb40328c0b0ba2001c1638c091b5e482c1058b4c81b307d40d280d90002018c003827d1c2a390c1a185390a8e0b4c9ef83551a76393c48b879302f6398472b417b8a9e15942b38e4b1ca6368c2cd85ef02f61c0213ec1a503ea1d446ed94f31d16018c00382d1058e36bc10c820b14f20e4473941f5834a00040fa82d306aa09f41cf8e5685a700046fb41f583ea069416994f300563aba165c05305950b4e0fa81a505a60e44a838e0a85a707d435586a70a0239ea0fac1a503ea371c16983a10fc617ac2454355800e4f4c1aa448b80c632449798d96874303640318a7d1b2d0b4e00083a11b9d07d60d281f505a60e860218067072a2002169c1a50aa20364297806305a632642bc87e30bd6367c105863e85a7018c99e87e30fe61f9490e81a503ea154406c859b000e0b441638483092252f47c58393190617749e985db05a60e44212439384163232169c5d10bb2086453c41f581b214bc00080631c2a1fc466d933d0fca487406f94bd1939036600081f51c2a391c0038393193a03c40ed8e4519b600dc1698e4300c61cb41dc8d450f2e1cac84580d91a250e4e0038e4519b600dc1698e4300c61cb41dc8da31a8a0d4e95e937485a7373c03182d3193a368c35586a700a64dd438e85eb1dae51e472542d3800e0e842cb8e570d2a37da0fac063000e1aac354818106961d440fa8e211d0e39142a58ce70a56376c01b8daf0a9e15b4745820b05a6038c65442d380a64e3a0fac6ab0d4e14040fa800100c6001c16882c7030238947148dcb0a9653ec6cf82190cd2082c3f08a7900a60e5464c41f58696018c00386ab092a0b4c2458483030207d4a6b933d1c8a152c67785f7006e36dca6c8ead24220e4c75441f58fca))) (q (ReplayFast.packedGroup 6 0x7ea27ac1e31ef5119e233914506fe461a233c38306fa454a1b0c46706c20d2c89083812235119e1a58361288e0dec28a851d0b1e1a54a5b444d89ae1262217c61708cd064601e819086c30dec28e834b06c251342178f2086c316bc1bd844d06c2101a233c34f24a110be9d294b68113135c04443618696538c217844d069a0d3c1b0444d8696113477e8f0906fa3c4a226c34b089a0e141c59138889b0d2c8a2838122c110be1a58e9d19450f8e262830d21e900ce01d8033045708ac1a5834d069e0f8c29784fb09d213c41be8e551cae12621f1c34b07c610bc233822887c70d2c1f183ed089910be1a5834d069e16d4a59836189e613ac24c422b86960d341a7842f07da08aca5984f509da0f8c1148498845713ec27484f11c6e38cc8f140338b2a00ec1bd86ad0a3a14541a5822b00660e2c2bf837d07120d842818f110d6a3c2a281c38906fa148c28a834b01ba035c2d08503037a3ef47b7917f218e021c284803722f614f40ed81e90b8e45e229ec20900b214741a585272976422c2b0872722fa17ac366867f035e09c4330450386fa0e2429e85030b430d2c87f870121f914f61a590950e02425a281c0d701ba0e241be834b007a150428181bf1f7a3dbc04381e30cf24db2281c34b22461c048924361845600ec019838906fa0e2c2ca834b1e12049e8b781bf224100ce11585950b4200ec1a58033024e45841c0837f1e26461c0de82892192440406b83930f1e3efa093c5a100760dec28a834b024e03740c68f1506c20e0478f8693252a3c640698d5d1d790d8604a87a10e82206401d837b01ba168428a834b22da3c1c349929522ce140ca3a82b3256a430a0c6c38d1b59049e2d085950076148c28e85150696149c28181270e8220647a182b30b560f0444e8f6b07020dfc0fd8eb7037a3dd2093c5a10a06165425381510a46147428a85270c861cf407d889d146a23e40c982f523ce0b24132829902e900ce01d834b09ca1f3c39c91cd024e190c3d087d91e8600cc04a853d0b560f441ad879b0e1e063414491ad11de064c44981e921f251d41bf81bd220508ae2d0836122a20d2c89b914500760dec28a822b012a037406987a11df63ecc39c83870f9e451c2728693252a35748a5422b86c2148c28e85150a4e08ac39c87cf0cd108ae32185a106c2198c8a4803b21e21c243ec8f6503d20f441a591370b2a0bac2538a3501fa1c2c4d0898106be08aa385c5230a3a1454293889d1ac623e2384c5230a3a145429388170f0a19a627289c28cc71ab429185150b5617147a183b9102e1e14272850286c3168401d86ad0a4614541a5834d06c2198c89d838f1df20374334928d0b8919a61a58f630b4200ec89e83d1077e19a44b8466386c20d2c01d91390e02450a1b0c03b070a0d8478280dd01ae3da486090f71f72158c1ed900286c300ec2d08383070a0d343318eff01ba035c7db83db133a0fd41b046638076165433187018a2a0dec28e86b58d26163a334c0250036004c01083ef07e6386a331c383070a3bf48a981bf223518ce06e8f668b2b00ec1bd801b002602142d0803b0cc60dec28e8515069616547898efb1e3e3c1c1bf86328b2b0dec28e8515069619a41be83891e123c442ca8f0a8cd30dec28e851506963c1477e8ef90706165477f46638b4200ec1bd851d0a2a0d2c43a86630f9e13941c58385071e450c89c85952275198e39c91cd0cc61e847a180950b560f44438466380760dec28e8515069616040939151226e0e1c8a286339e2a165634985948af715ec32145db846a0bd49f445a18b42176a2ffd4730e79168601d837b080e16843e791cd1e8616ac07085f1869a52a22d0c3ed09c908ae26084e50fae1c643e686a107621f243dc85f10efe1d9c11592a3044d14c60be817f0e0d14be27c84fb09d213c47368e6f23c5119e27e8e80889b53fc741403b8a5e00ec234853087f712c420083ce86c70bb411a828d116d096e2fe8d22807700ec2ed408986960d3c678403b87f61394044803b0a5e1f3c39c91cd0f423d0c04a85ab012f10041e84089812e02243e781278e7247343d083c11e8502261fd84e480770fec2728829012e0fec29783410f9a1f3c3d587bf0e72473432187a10fb23d0c01d825b0a7a11342d087930f2e261422f87ef0e5617fc4bb80fd097e25c4093809f010e02249a883ea812f025c1fd842f0a5e129c233844d0f9e176c1b184e28b5f12c47a34467897a0fec253846709c61f3c297844d012d119e1fd842f0bb50d8e1a5834f097e1304261899706c626b2226c46d0b410d8e2338cf0812f0fec21785db0cc60254226834d0c66025c1b0d28d12e1025e1fd842f0bb6113404a86330cd20d2c89b852f094e0d0426084e30f9e1ce48e686430fb23d0c3c880fb006617f429b85ff0b560f4441488ef0b42117c4bb80fd06c20d8c35a8893012e16bc38446b587a22a144384669894e26144d283d1098216ac271921b1e8518ce4ea83fb085e176c27283fb085e02642269151094e1f3c8e68791239a3d0c2d586ad0dfa2284480833d289111361fd842f0bb614bc25386ad089a18cc334809508021bf44c080991142268417784c123ee138c46a87cd0cdb4724802466987f610bc2ed86638f4218e639c86378f9e1392319c3fb094e16ac7a188170f0a47a2226c34b22860fec21785db0a5e) (q (ReplayFast.packedGroup 6 0x2162485c1610a4614542e385c90682242c17f88c5084623e2485c1610a4614542e385ab1b82242c4e380291055242e20d933292030dfc79448598052478a374c5230a2a24042e446d38d4e135427885230a2a171c1a691e307aa16541e9441b82de37040b086a70a46145400d834d1216106c37486e30b8e1b4c8f183d30b2a212639083cc8da7271c25886d3106a21249c988588da712c424d89c7006622a44c584c50da5246e42986378066276a2cac59513b5106e4858dc10d4e0d0431b841b096650f4a04463782c2148c28a85c702de246c25484b10c6e271a48dc91b02e6271a48dc1611216370435391e302de006c1a687211a2a246a485cdc109aa271c367847d02de0584485891b8a4614542e494090c6d242e291851d1b8213544e380890682135c238837b004a006c09a86cf02c214541a58013069a10049468d1501ba171c1d482f30f8e164494981ad0512242c81990390a8241743c983592021242e26b891a900b12d48f183eb89ae11c20b0c3eb02de0582334c3590e9e16ba0b0c1611b82148c28e88050bcd05866e083eb095e19a417d83410a4614742f3816108fa269417d890b0a4614542e288c5084620f6056816282c3148c28e8dc107d6179c48582fb02961a9c28a834f0fce17140b091f6905712b42a6452f8dc61de21f5cdc10a5e271c42985d10a4614742f389a10982074419084a10066137c4ed87cd0fe21eac4c083b1248e0faa402c1d10642515a297c52f06811e6600081f88c6f18dc3cc47cb8a4614542e48eab1079177617c93f088370d341a7841b083220121a0c5230a3a178c2ee8085068210044b043418076271c2ee83410942036c291851d0bce0c841f692a91342260445084c10da750b439e434190a6148c28e85e302de00ec1a08669938e022436787e70df90d062ee80db01c6038435380850a4614541a58fc922ee4564793910f1efe016c0439087234e0d0453e87e70b890d068ac8031069645dc0428341004a006c26b86d3026a46ac82587cb086e1e7c4158fdc8bbb00ec4e3851d0a2a0d2c6e080890bba19a248ac2f30dc60cfa485c34d097202e41e745dd874e17741d24901896e171a1e2c4b912f5022600d8025011204cc54b83c512161b7c48584db124a05d2044c915078a0c7c044941b12012ac62508a84924b0bfc0764901928e240444e89b491cf0a5c1434089922a0f1436f80890d0b276c558868505be0b944734685898a24942ba8684924b0d3405784b907aa0f3c2d583ed1d4124561e280250036245436f8925004a006c1488811026a02262308088924b04cc54b890a922b2494148801b004a04cc54b8914924b0f14012801b124a0c7c0998a970f8e242a54bc34b069e135c324845a94ff127ca50491b8246049448d4925804a006ca0d8135102224561e284db1216349c0ba490b898a24548e5890a922b251c492878f13b5242e9448abf060e2452342c947136a276c24f8a7e878b0c6c3738a7702de214c373831b0d0a0cfc17985230a2a0bbc2e382d7098a0d34250890b152e137c3e7873902b202541ea8a350789242e25086e706361a1419f84c5096215d454283c585e60f144854a97869a0fb41e685748d0b00940b7801302321a14934847d069e2a5c21346858026009408c86850cf610aa561c6e7063629de1768a76957f4a243ea891a956f128416e9280956b1b9c96a4ab18066214a555c3871df52aa6191817495470d7c1f34a7f94fe51b2550c125193d2a7e27082df19112a661f884e2908b211454288e8922f045448b4a97804a004c1a7829b0d221a1408c842d08fa49a241ec8ef110e1cf441e4a95a2ba1f3a542c4df0f5e50fa53fc74309bd29f60a584b923c529e6188949a94ef0a6c19f4a6d820a050a4f7c7cd09c9269605691f6933b0524227878b06512616a3681251c4525ee05783ce92ef02bc64d4967896650224aed1d328b5237ea2d91d311bd245e1a784b528c123e625c80af02c5227616c8d1090030c24400488f869e4dda43cc2ff02c521d6190920a90e30a347cf486d85be3442416c0ad19351e8e17687a290530be41344811846a0c7c6f0480b869e1894402c4b30859200616c92c325891fce117863520b11fc61a685c30162485a3f5c34f0fd312cc21347e78d4a052c25d91e28fc747ac0ab47e1a2a20f047bb47a3846a0a3413447999092216429185150026008405d85cd106a0acc2d9881722be3e1c3c283bd09c91e3e16f8d708eff0c5c14046378066262c29185150026008405d85cd1152026439e8f691f0e1ce41dd86368ec30fc43e44751a92a21922dac22b08d216d2396c3090f691c9e08d862b08ad0f1617782ed110e23bc47885b307891c2608d91bc8d6b135484d442f837a06aa01dc03b085e1ad428e85150696163c2c884050e111c2e25684d50dc213fa384c083074d12be0a584af0a991c0628a851d0bb900ee04289db007605c442946b5869619a474c83aa8cd302144b045b592ce00cc4224595930216cc450445389a6114a2bfc1e30afe1b42233c31925510d861dc835a824f14eca654085824e1654042836108ce06fc2da466381ae3efa2dad11b06fa449a2d7c1e5034d0f961f289a08b4303747b64127869644e404283610b2a45841c481268b2b038c1b0457fa8de089229ec31f24e902161b0837b0036004c042450381ba) (ReplayFast.packedGroup 6 0x4eca28ec40f08ba109226cc31b1c9912be0f188c2886f1a042cb43f5800a028c9e7434b800a15740744341801e4bba0fac1f5181508ae00293bd192d08761fa83f1181906d60da821d1ee60eec7b3421d877e0f048a241b5a3123dec1de9154810b0dac8e3900480770b746b840138f0e516a002c013128e001401d84af138e12d4353814b23c6135c04287cb0aea13943e691c928da26d2042c0050076004c04281b5126100ee002801302ea00ec41585b4836b1a9c0a584af096a478c4e384d70682256c27280898e8651b2042c0050d4e004c042822b138e05d4044814b100900160098947000a06d422e89c708c2004c22f8175043a0d0427287d70e32516c16f82d905b610dc1a588e886830fb41a086ce886f0b7c16c82db069623c4482888707e6225c27288e30da61f342ec8d4111610d2e64d8115015a202c454421d800a06d4009845d138e05d422f8953135a25ac18383f309ca1f5c38c832905be0b644f58911022a202a0dac013010a00ec4e38175098a223c08a81b512a624444b582d90f96264424e945b24fa1f820dac013007605d44e384c5000a1c0418a888f022a00ec4e38085069606d43c387cd043a523c474421d8f961f8424e92f111dd06d68e4881b237a1c9c9f74025893e2a7a00dcc8909c1001600980050036265c4248025138e05d426c814b096a1f9c8f181b5058e0b4405e80c7043a232a012c4690456256a00dc8490036271c2358469045625946fc896a8037009400d81350026136c0ba84d9029612d43f391e3086e245c3424437802614741a585270dee197c72b8d6f086e3ad2424c0130076271c0ba84d9111e1f9c08a8684908b0c249d6482b800a233c41547f1a71649fc10690d48fd7135436a47e18aea138a3e5c40106811ec616e92c48e03004c4a3434d863e1b6a009c70102e6271c26287cb00260bbc00284e30f621f444f08713011227540b7891b00421b8c23e86bf069a17f4315866e8e0305cc4e384a10e011ec618a8173138e13143e58013000a138c3e691c9103605ac05e922f0f6223523e5c01302e6271c2ba816f0fe2246a3d8c36b13411b5e18a942b0fa918e618b86d68be30a3492c45238636245228acfad26ce444a1f5c31924150f4e8db90e1041644521a7c0ad03ed0b2e9af87a8806703ec0ab40218dc63f82009c8a102e6271c38084a100420fb40b7803326de148c3e787390966147428a834b00260d3c173948302ae025407d842d0fd6202c0d683eb07a6130c31c84010be2163c42286b701c60b2c0f18edf212e0e04847463980660fe43e543d387da0f4a1f5c2f3004205cc00286e3243e3f8465f83ea8a4700841f6817309ca271a019c4a10a4614542e38033115218e439e9483131602542f8470182de214a36bc28d2739165618a87d48a9b127ca4243e585e64a721a6c31b0dad00864508021069a4a3404a8173138e05bc42989a109421304a179482836b26ec4e0849f287500860b989c700421b3c010851d0a2a0f942c983e50042147428a81b5053e163a0dac1b50f6244a21f2c5230a2a17240da8021069645948a4919106fe25820dac3e5004216ac2ca896102e6271c28a8013130206d42a643e58042147428a859526de163a0dac8a103ca0a2475581ac804314541a58013111a06d41d480210512020c0d440218a4614542e4888d0e0200843f0888d000a0f94a27910687cb1f841a581b50752223445081eb03ca3d4c87c80d107ca3ea23f0c5230a2a1724446833d22511c061a581b50a4614542e4888d06f600142ca9165232a45248c88541220a52ac86541b58a4614542e4888d10be1c040da859510e21a5489441b5911a217c380834b074e06d414485230a2a172437680208e030d2c38083a68043004c01093f5233202ec3f088491eed21c629185150b92224a42fc87102de217a438c5230a2a17244468871112716548cc48718a4614542e4896690bf0e8c4468173138e21c419e80bd09ca1f343e791c90e72224c3718ea710be264439e88ac9127148c28a85c90b2a44a2446c1730aea271a438c013004203940b780ba90b31c44359484983d6224a41ac001051207946e9479985a21e62374c383071e3be2369c4c306121cd436446cf8d9e25c41fa89588d9f0fc41f989548c6f32dca36454d86960fd488190f106fe43e2277c2ed10e1106e0f28f5087f318e4a1f43d3935a217c48884c115090f1678289011e2105868fe9406800b0d3400283ed02c2271c1e983f9096e503c1e785c3012a02bc26283c510a50fe631b83d3000a0fb41a0885287a705844e3857500090f1625084e10f9e1ce40ac82e711410d061a683c482c30d046e0800507da11a44b0851d0a2a0d2c23584a90b1e0fe42a64005800a1ba40b08dc10682004c1a6802107a612bc20d86d30176100c7fe441b895a20ac15e921e87a71ba420d8161138e13943eb871909de0f4c44692a110690f4e48d834d07a612dc44a44ef8836370400286e902c20d3427784b9015e0f52277d3f50296271c3538595233212d48f184d701c2326c34240058dd2106c0b08dc106821b3c00284ef138e022425986fc87a713943e7873910a61cf44c040058d4e006c009802123c6052c1e988490176165400286e1138e13943eb8719128e0c1c55b8e271069212600d834d10911ba60b08dc10d4e16ac374890b0d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bac0578bc11016138c1f88bca901705bc5da82db1015216696288c10f0d214e8e59004864f088c193484986c21b6241ac6570ca60d6238bc30927761c5c3d8482b85fe12ec089942890171f5c402c71928b51fde25987ef8c2e10923f1c2dd0fc61ec23f3c739239a47523f2c0fb29591f8626b86d48f970b643cfc4a725d11e5625686170a391d0e18387299c4605a2393c739239a190c8ef86b08e031b8417c86be8def135425686d906c21b6a369d239200907ce0178053159a4c2a0f7c1ef03e60b52367c4a90a39027e0f4809e8d83189491245398a320a4411a850f0a7103c607883d08d570bf499c8615243e16e41ac43618ad6487c2ce83608d33192c437468b80d648fa342c59d0ada0d621b9c4d306e519a626290f4811b167c04683b6800b0014a104667800a351a32fc00519c1193e00293228c170014305463f800a3ffa30ec0050c39186e0028c968b9b001430d45b5800a2caa2bcc00519b915de0028cc68aeb001467d455d800a323a2a9c0051995154600287288a7300145a44535800a193a295c0052869146e0029230890700149f34447800a4f62217c00525990f36002928486eb00143604361800a49c21acc0050a55009e002802686730ce47e383db22e50ce61ec83df1f750b1e021842e807f53ac6cd402b858e0ce4015803f06b2035c64a838f1bf50d6606d82c7805600fc16882c7042e00042b981c31b36342c6e3820915050ce601f8573005600040e18a9c84fb127c261885884df03bc84e41b1975a2b7c2d98b8e82f705cc37941798d0e4142034c0011af238341218d3280c700040348d77199e07ac6ef403f80c600fa06fc0230265018e06f80630d2653a2031c02b1bfd00fe701802b807e00ac06f403f81be00fc0318dd680d30004034855d1b1101a60f281e319d500fe1ac803f0a72037a01fc27d01be000413782891c32150401f8e670aa60004144803f1cce01a42a88e190a8200f416382cd29ca53741c681b10d2e32840bc93d1031e337c12080d11a2e369c953906d088e0c8c9d7417980020a242a0803d0d561a943ab924b249a1f942bb83391cd215241b085cc80d300041448e19007a076c0bc87530ed6369c1058226807f386400082890d4a1a9c0348ca1071a00fc0ed85cb26820ee410189570f2617ac1ba403f871a0004144803d0d4a1a9c01f817907721d3c0bd85eb04060dd631f8da680d301a400082d1092a0afc24186a50a3509be13e80df00020b4424a82bf09061a941e6853504de146c034c0d100d109be1c4837501ba09ba1bac3750aa20e2424184910aea018c212457580021aa4352868b0a9218a412e8f8b1a550dd62a8838906e9146e1e7851a84df00046c6826f19dd14d606f83590a6a0f322abc171146d154e2ba933c8a6b0e2400094b4879b00046be8535079a078c66b8d9f0aa632641c7802f000d154e6cf80011afa14d42a994c701a2343a2a9cd9f29ca537434b80d11a1e41b4191866708ba4a9a1e6c0011afa14d41e68c99071e00bc0038d9e879b0b4415f8001079a07dc2a98e291b3e03442868d0e8aa734746cf80011afa14d416882c70406085c3b28e1529ca53321e6c55315ed09f61ac80df04fa38841e6855380c653721e6c0011afa38940f282d1057e07e457b427d86b216d42418495079a000416882bf03f215e413e85530aae197c6d383bb15e607946b9465f87125394a6e81b11cd515e606f83590a73018c739427d8a72000413e837f07120e341448835194200f40bc874f0ea617ac3f7865f0782337c06885791a2d197e41a935124a615e64b68da684fb14e4000865f05120eec13e85788cbf14e401e81e5248516d67318e8707123a1c2da85571b6516d60008d8906eb15041ba85758aea1f922aec1e919910d661ac80de8a4f311c5ac85d918c10d6635286a70d2a0cf437a41ff837e165a06fc0df1d2e38442ae8e5703fe38dca76837d037e39bc9c48e8283ff370c0028e110aba395c06f8e9703fe197c35586a90d4e0d6475785651bde149c29585b512d1197e34c8e828b6b10c435486a70cbe54044b145278aca00046c986ab0a8638dc3348ea486b3174416882c71bde0864a7b41ff8aba395c0ff8eaf06b21e949a28dc300c23b5c6f741ff800a037c74b855d1cae38440008d930d561aa42b281ff10d614ac2968e370aea1e7c1acd2c71b8507fe0008d93037e370c65e92c7005e543206fc0df197a157472b83870aaa00046c991b3070e00046c98055005e4b6a06fc55d1cae370c03080011b2614d435582d1057e37bc2da87f71d5e38dc2938e6f01be33e40fb81ff150e1b441dc874f06a60d622dac55d1cae0dfc71b4575a43a41722aec55d197a15d40008d931c6e3a0c6f785b51d2e1f6c6b78051140a07947528e831c221a642b492828b6b157465e85750002364c71b8541007a001c6e1455d8aea38dc2ae8e970b6a39bc6f785278002364c13785268b6b00046c9907101be3abc67c93bf1bdd15d671b80011b2615d474b838d071232f473790711d5e037c67c8dc31bde082c25745758002364c71b8541007a3a0c70885690d32157465e838b1cde52247528def0b5e1d5c926835b0782038467c455d8ad23a0c70884830922019c0df879525f210b2293c0dd19f10f56287865e83ff38dc75280011b260b4424a82bf090633e40ff83d503d6) (ReplayFast.packedGroup 6 0x147c330830102f6240c3188123066240b20bdc6a3045e4d249ae88a281b30204351803f062e0c0406c936f114a4df448340d9a6de24a2040c03f09a2207c180874502d602f418086c9066a0e7a031c03f06320c5c18d830101b2018c45289e7120e24a404088d880c705ec01f8319062e0c6c18086a1098a018c48688ab125a237417281cd045e1c1c3a2928880c7077401f8063062e0c644598019004604cc0918331205d018e0bd84c503ba127c031866b007e0c5c18081770032008c19986c7280e17bc2ac85d511fa180c09983dd104e1eec55087c487bb0f7485d827720450f76105812320310e7e2e88515041a082c7d3433382f600fc18b88230e960ccc6bf88e08667207c39c803f062e3ccc0b7943f1081077619a803e82f7018c12d803f06320c5c18d83011136273448e88cd010223da06cd36f00c5020611786a326921d146bf40638bfa00fc18b831b0602240406c8063115622144518889113618c43d48d811041018e4808529007e0c6c18b851f0cc227442fe82b7255a0c6c18b83190bfa0364031833313ba2484261818111fa18c417092d721d607748414063939a2474466806311ed01a6258851c80c70b8426881cd25ad00fe040817b007e05bc01180110232145c29486a50c520f7201fc03f053e2184040806302f6096c01f829f052a1a7c35286a70302219c43e887f10e621a4172849f045e0c3c6c98def03ba07943bd8e1280c70cf401fc17b01020afc19f803f25be21da01fc5250a2e1a942e3802b002214a40c281790cfa1634141886100c6219c43480691c1e09bc01f41ed822a348c41841eb85324b7a0bdc081057e1a942928517030a06042e3817b04ce0a64146817302de07ac04a86a502e605bc488417b81020afc30f817b067e13bc0b7825d02e600ac28b86a50bfa14942e384950022007c0f6845f073e018c05d80e11a290e7e35286a7114a20cc45188ab27fe22620f6c5250a2e1a942e384910022007c91680bb03d7018c419889b16225284444417b8d4a1a9c0bd40818306061404082f305aa00a42d5888f0022007c00c80e90176125c390940e8103227c0f681eb01010bc64eb85b312f902060c18019030a020416a41eb867607b417880dd030207ac20d8f5903d706040f581e920f10cde19b81eb03d241da19bcf4f03ca3d5a0f6c337122e0bc428b801103060064294818503020b5419f814b01d2053c0b9809503da24440e28299073e06046f68d911d62079444641ed8296004400c829f052a0a6c418887d10c207b4434886705ce1a843d081cd06221cfa48bc183030a0cec16a833d003203a404a814b27fa05cc488c83110fa1e8443984c5094e50ba178c02905e247e23bfd08121d2078c7af42f1866e0bc41768071109e1dfc0b989111396128408289159b9228d2488c77f1217129c7c28f428eff241c0b984a711ee13143888f42866f0604485887d05e220c425382ed10ce0cdc0b98873146a131439b87412392206494491f110d21dfc43d490b866e0702482c183030a0bbca29943d05a9240647e89d10c02275a478c9c911ee18044e548d58b860bf4a29486b8b8a514a3bfc0190046061418b886b0efd20ee64090a68eff06143bf47cb9a46210212dc25b02e205cc3e5802300220464478810511ca11ac47782dd11e651b48e4878711aa239434c8d7111c11f2e12d817302e2240441d87cb1085240608288fc84b705c40b980230022046412d88f19076210c23582d911de22b6688884c8f970b6423586e509da516c688885b0f0e4dfc426425b82e205cc0118011023222b412d87cb1296129c32184a90e6e472447886e51a46253c2fe83151bca526c49c48f188d623bc45889390d321f5418a894e8f97006401187cb08d623bc4db8135024a3f62477c4a9081e109a3e5c3070f9523a6254846b09fd096e45688e5120e12a43218737239251b4479825b1bc9238e3c4945a91ab1ec448648ad88d622b2467c8cf11aa3fc41c58fec91ab0e041c28fee919f3b1c762837d1d91232e1ff84fe9187031c7d748b1a7b6244a456c6eb095a004401188ad09fe121c30b9425259d22b630b86eb095a149428b86bb27ba100c2e448a98c2e3792140c0230502060c00c818511520b540998123066a40ba454c019004604cc0918d5291430b8c974489589ae4b2a140c01900460a0409988950246353a44ac023050200440a588930232210469888e085030b1400c8023030a0a02449c1850302187c133488f82961a9417f91f8911b228c44286011149221e4428105106521c64b989831266220c4c64281850221ae9b882828feb1574930414f829a053c013857d2881199e18c81d10cce1fd4a3b466790e221ac18c91d703a20bb40fb819f110e199c0658216910f0c6406692a890e3034c233486b85da0b34000826706320cfc35286a702e6187c379485f9c3e190a405cd9902d116a6254922708d2123c21341d984464e120b1c1d90b51057e0b88bd702c60bfc5ee849f02de2ed44058c9b16ea0b6425a815f1a22516c5ea8789239a1e446b4925f17b5058e0b78bb51016326c5ba82d9096a05c45eb8bcb098224840b183071a22516c5ea87870f1a47243c2900502d205ac2728b33023602f41f683f107e62f045dc8e89251a117c28d84891b49202e405817117ae12740578bc0901705c45eb84c5015a)) (q (ReplayFast.packedGroup 6 0x145c294801f0c520a84447831f063a05b405f89cd056a069490940bf807e0a1400f80330a2e14a431480d90542223c180831f063a05b40f683290f0e206c8e4878904e205dc0c084c5237a05ac02b851d114620bc48189e511ae344408e86a327de1b241119349017e156410a82310c7a415c3ff81890e09147601f8285003e00cc28b85290c52036417f82a1111e0c0418f831d02da07b419484c50f1a1e142fe833312fa23e407d83290f161c4c0c0899d14d619d2199c49d09c1007e14281710066036401f828f04ba095c47c801f122624f44998123061a127433483f1126d007e06c803304ae0a1412e88f9051e05c42fe80110032008c00f8333274e147444d89cb11be386a28ec30706521e1c3c491c9239a106c4948497898a4a2220dc49f1ad10cce3128032850b0a1419989d087bb4dfc3c343338666185c01943338066036419985170a520a3c14b8628866700fc06c80330bfa0a141ee89fd08360a7442a89e30666249a24acddd0651106e01f80330a2e14a4314825b02e90f764a4888b1086252c14e829705ce129c4728913146a04141178f96850b00cc2fe80d9007e145c294866b050a18a414783dd1086252c3ec8913101e472494484cf126d0f762fe89fd060e0ca43c38789239247341ee88331082215c944847329090f762fe87d912524a2426789a6866737746b8428588360364142828f03da0f7401985fd06660c1c0118019026a125418f831d092e088c1928787239251b48028992892f23746fc88c8892b06140c0828b0c5626c4a3681250e8e113c389814714d619c2142c03301b219ac01f828487bb00cc01f81750c4a0f7223bcea71cea501a20dc03f12850f760088023023201a219bcf27209604f47fc42b59136088c46642858c4a0a820e7c4d308ba13fa019c1cf00662742034c45d11dd00ce0e780d9007e00cc03482a102e20a1415a81ed060e073c0c1945b0f0e1e243c691c9239a1e1419b89cb098a05ac05e87b311b240144d3433783020e9447b889b11e24a5c1598337015e25e21d2c4c505e3127c2704285918a223c18f86fa80d300cc17b828480670ad406c803f0a4a145c0c2818102ea0bc414784a900660be4a3487c704da1b8407d85c9130a01a448c8897137900ce15a89fd1a22516c3c3878923921ce401983a51082246432183d381f6473a1d2d289099e1b3c4c940339252215c4db9289239e11cc01942f1856a07b40118011023200fc0ba81cf239e0ccc17888ac8667221c4c2889885e3473c199810505e10cce68888f285e306044c282f1029201c40e283330e72238a199d1cf0a3e145c39e815312e602542d4858e85e3113c3c5945a856b073c06c803f00220064011818111160ad449e817110860b9c178828f11ca046408291cf127204d40928fd71faa050c0f192bb0e650bc600c8023054204cc489812309520bc407d851d122624e44588e7119fd0bc648989490a3e14a40c2818104da473c17c8665127222c44a586350e8a129c81090090e72078ca4142b5898a136c4a48175056a252c24f94a109c2244c3e7828f239a1e4447242b585fe223c14282a1063e0c740b64285830a060408a826c84f3085410690b6839f036401f829d052e096c142888b11ca244c117893d061a1314091817525121d143a3874b089e1ddc3e08279098a0b840bb84b5050224e4550847708ea051c0a182b5269210ec01680ff039e4232142c0d9053a07b414b825b007e05d41398d11123212d4140c40f08c21092139c0d9053a07b414b825b03d6091e6b88787239220320f6c2d905b622120f5c8f7123a0c1c16c81231016133c4cc41e1a87e20da0eec847287e23aa0bdc3a7037e0e920b6c94f116a021449b40d981b202069fe92df0a3e145c04041458f0e389a06fc4bb10f103669fe803f0306036403180d7042e086c190930e81b34b7c06c869321cd03669fe803f0a4a145c0c1818101ba038c06b80d921da018c10b946704b605d446285c7225644cc8428fb1050a3d8206cc0e301ba185c44f85250a2e06042e383d105e21dfa031c8d1113e088c4a1403f807e0c5c03180df056e0a6c14080d881bf0364031803f06320c5c18d8301056e147c00c80230a5219840b688ab11ba037c09981dd053221fa06fc1cd030a060443f829927fa099403880df01f6048c8069001205a35440a2827303c2113c3b6416d8a5200fc18d83170a3e198406c806306320c0400c802302f60a6409981eb09a2218c43d86310246405c104820b02d907ae43d8631024640820eed0eb203609dc85a40df8032037a0bdc181007e0adc031818504ca099c0bd862501f617f40f6887c82f7018c28b93fd03d6147c04040d980c600fc18b82b7030a0604434829904ce099431280fb0bfa24a408a87ca80c700fc18b806312410206041858e80c702043568063007e0c6418b831b0a4a147c28b85290bca0364330862913ba23441e9863113a103660408063007e0c0412d80d9007e0c6446840d9913e23f411782e50d42149428f85170a5207343c188190a9a270a040c081007e0c6c4ee408180c600fc18c808111020c5c18c88b3115e1a8c00c80230266048c06c87451e59036618b8319116608bc17083010ede1c1c123833120350206268803f062e020406c817b11c205cc0b7891d117a21020bdc023062e006409985290636) (q (ReplayFast.packedGroup 6 0x252241bc2f52631095619082549067103c22e84549063065c540482f8c1612d428d8de4904f18bc86d93ba9043071c02181c280af435c35b90d88013015c04380088d5f0b7c3574819824e07949e5447b89460ec423d481185fe517a402c14d090651da3ffc4c3104901a6034943e8fcb130425f8aac8fc71e1c3d847cb863a4aa23e2c4d70c921b7c19086d88f3f3fa409e8ef68f330c749ad4783817233642e1876327a607ea3bfc4c921dd1db618f8e588c3b0a4430e41ef800207ba360c4b30d8107d610e81f4831b0e240c642c185824d6a0e7c4a9039d1d0625988a886e711741b9473f85de3f6a2f8c3170be109be022826e8e430a444084709896e524a168c2c305a11a660af8a2687931b9434c408d87920232163c547058d0afe15f87988e0b0e54838461d863a187237bc2d923011b26186935c8d8f08e46f442538002094a2bac29524b50b4616885748d6b135c933816310691a7e26b88350db11a3e1f984e48cf7135c33cc2f3063619c63718849004103b636f80ec8cc348043c3462986361b9ca0d45f7855635c22f2c8950a531bf43ce439f893e2b1a0d2c413084d05de37086f680470bf42e193208023227c292851f030606140c081a500220bbca2981f70b5600a4031802308ce1794198833502ee034c0f0c39f1fa2082486f417785de060c0c081f701ba4ff4431406383060614353831b05a9008e177809a8023227c0f0945305fa0bec0bb818103f60254a2982fb10860bf44a587a10e8220640c191c100c6129c3c889490fb217f464087cf04b624f4421801100460464401893908c210aa0f0c1a5113e060c0c085ab128617dc15b830103ee02540f088d5069e14a22fbc5ab0052060c0c281e108cf1a9499a41e18302060c1a7809b109e0b5c17a806303c20c143cf89d683c306040c1834f0032213c46c88cd1e86205c19781e0834b069444f81830302250c17785f708cd069644f818303020d3c427818103060d3c16e83070baa516c3c4878d19021e1431481a5094218f626284e08c53060c0c281810d4a0bf446a945303ee16ac04a802908360b54190898c8c070c8416a45f781a607da1a7c2fb069d17560b6945a8b533a9c10694068a9b133c405409b8a4a145c0c1818103ee026ca294035806a19e494d4529909e25f420dc4a522190a161cf88d084c3241401f425784ba0a8212ac4d50db508c6421885510b6220c4264215a7e6096a0eec2dd094a055a0d2c0191395018e03188e48313127c550417780322aa2034c7390f9e200a031c019109e23dc483806302ee01a43e687cf23921ce48e691bf083603ec2fe81a528da23ca034c1dd00d217f40c4841a83bb0044011811880d305dc25082dd00d207740ac406982ee01a40eec7372392069440188f2834b103c2308de50ca211f4384845480d30b740c480691e8506262d4881880d3128440188f323aa12c403481dc82ef238418184a105ba12546b88065221a17f43c485ab012a1ce48df80fb02ee3a54475417785ba06042ff883b110901a61df91e880c7006447b884f120e0c1c25082dd0c0649fa00cc54d08ba1534427801900c601a40bb81850302069410a8231056e0a0c32d818913c908c60c0892105ba0c0c6b88231092905de031867080d3018c00c854d109e06140c083070cc201a413280fb02ee0b740c1818106521e2439c828502a505de18382dd0a4a145c4528329117e1e244c3873902a6025420185c707a101a62a680630cc20bd445282bf057a153418384d3109e22fc4c384ab081e05dc24c406393ae213c2a6801904b6224c15b82f500d20c8c12d86e500c61752034c32304b6134c0c0941b00d2018c130406984aa12ac20184fe80330064034862b04ae153200cc54d0a2e004401185290c52213c2a680690c56134c00c8023081e11540998307051e0b7419487890e7223bc07d864310f90f4e24a81eb0c85095e12d829104b6134c00c84a9081e187c6f2923508a901a6034854d109e0c1c26982dd06521e2439c840f08aa046c40584730c7a055c0f5c5fd07a501a62a6884f00d2096c324867b03d6275a12ac98d0bfe22aa0f5c9dd03d609548e740698a9a213c16e825700d203ec347865b12520c1c091803b10161e24239907c84af153442785170022008c294862905ba06140c08257060e0ca424a87890bfa1ce42fb826c84af095412b91ce8d1f279c3d8878710364fbc26689a68ce31534330c5170022008c29486298c5204648e7463d85ba12544eb4603894e0b740c08329092a0194886878903d2320444645d5830209844ee454d8a9a213a2d4c2dd1009153616e8d111361147637286b4856b1b9426a88e8850b02540fb4273851e4962031c18300c64c3c10c4261894e41cc6f882318bfa1e243f2826a842b06140c081ed84ce157c13241a586120b7425381a483d70c2416e81850302129c24a8ccd0fc5069624a8e850fc5062616e88e3094e060439c91cd0c861f643c880fb0bfa2434135828f10fd05de0088023245a1204130811882db1e1c06cd1c9103611da05fc2df28b500ce16f895d0f21007e0c080d9006617f41428171003e0a7414b868f0d22071406e8617017e05b418381ed06521e248e6841b04e624a20b6c023003204cc01f81811116244c0918f39200e078c80f40bf807e07ac49e401f850a05c401980d9007e) (ReplayFast.packedGroup 6 0x130c4288277068a26e417f831509ba25d40b788f91276045447a82d9291e20943c3878d23921e1475384e507be265226ec6a30d810d16428816f13b20bc42a68851108225141a284dd07da0d0c4198db9133e0fcc4af44dd89ca1f5c38c92f10d3d0d1618484c30d460d241a38345106a12747cc84dc906b13943eb83c70e32523c47643458612130c41a83c711da0b64a4788250f0e47241a2896e906b127441a484190a20bfc178854d0d46210442882ff11f21534421849d12fd210e17888350a99210636088f912691b0624e884a85e30bc42a6c01313890f1e08a86c085e3210c24e897f1082103c42888430936153413b82f1109a05bc17f86a508e6052c384884f09ae12641d983f5128a0ed417f88f9017203ec057840f0e86046c22a845b0846019c0358811078e0392427c8510a9a09dc1788841108621340b7895105fe11cc18380af11f2326c07d890f05b2523c4ce87870f1a01c48e4878502d6139405e83ed01c9213624e847313d226240b7894d00262134294892a909b0c0c426948f0652242416d8c75114d21369cf8786908721440b78945098a1a5a420c27713650bc6420801305e226ba3b0c4c10ec121061788013139e004c0b7884108e624fc16f86ad060e202c0918529123d2106009816f127e0c1c16f86a106920d1c1948787109a1ee22a6c85104ee004c42088430a9a213c17889af0c5224fa42ac49f1095213e4dc8629129915364ec801305e215344d7484d899e266a2a6c54d023622522a6c30705be004c2a6899a90872144420884313d1212e1a48347098a3e72421c01305e2273a420c9250dbe277a41ac4c30d2d0bc6262834706921a8424f87810f9e0bc234bc349068e138434b87cd055a1ee2419c423295e1adc8ac482f8b864c7a34bc349068e006c1588f9c8a4b12cc292427784ee21440b789448d231a4434b86be8c9f0a443274013802605cc4a243d3a80e0d161ef8ea683d7473439c864303d61f62009c833068a0c1c009866b02e2100c42582dd04ee2654269845d105e0ca44d587890e161ce41e989a89067213c42083450806073c27d84d305ba133c183832910161e1c08d81231246103c40288c10cb6277a402c4d310650d161a2897e8027004c4e944398c4a1d8a009c345002611ac21c84a90cf6263c20184ab02e2004c183885d05ba09dc4df81cf0dd627a43f393cc802710e40b88841039e1bac42889d909a2129c0094439868a100c4bf434582e210e442882dd068a1b844ec83071a2212544d9945b0bfa1e248e787390c3b03ec0ee434589522144252843909aa210c1a2834709fe0fb44cf8307099e20d446994110ba20f9c3d687390c3a28d435088ff0f8e276221cc9df100a210c184884d0dd6274c21c89b3081e215475588ff09a60b6442c48558d6e1b3a426c8050f8e23fc426884f82e22142426c30910931294450401385be0d1c1a486a3002520164ef89d90d461344402484388ba210613b89b2900b0d241a384a3100920d606388348def0b1415e81768c370c840bb44c982521bda21cc349068a132431784392775122e30d85fd18ee12042d5848b251920d61a28347099e0fa40b5482f9346212c38b87b107ba2652414c3dd0f6109de265946d0e8e1f0413b48058f721ad23fac8c10d6b1e1c05f46ab81064bd234fc11511fd1a1625588ca80271ee4009467b89aa1b9427f412d8c6a0c3409687de84ef0d241a28125087507ce13b81f28cf33aac3128cd08ce319c48ad838122fd19c61c68387228516a68e4881b0b51193e11a88288c7f28d46c791d08c3b0d1c1a4878082a70b640828dcd02a5186e2588d230fb203ec40b8d8b2591182e2db803e8c0b12cc28f45ed863a0a4ca0b452b86360bcc25b852a8b9b012490c45b58dca1faa02cc20900b206ba2aec605031d15462b3867d0b1d14e62a4859f007d0046008882e8a6b0044402452b802219c2292c0110cf1147e008867a8a37004434f451780221ad2241c0110fe9111e008868487eb004441a436180220d821e6c0110d5505de008817686eb004429c435980220fd2115c01104550016008800486630044327429f8022182a142c0110c7d0986008861c84b7004430d42318022173210ac0110b69084e008855c830b00442a84183802214d20c0c0110a5502e6008851a8137004424140818022111a031c011079901760088374807f00441ac40278022009a00fc1ef0351006602e93368023006443b801f0306061404d808105de514c2d5802900c6004419a84670de500460408877007e00440c08def04c20cc4109409b81360206040801902e9026e43b8181007e0a7c109408190ee007c0c18181069d00660b88877003e006417e945301021adc367801901021b840c088770306007c17e81f711aa03740e28573042a05cc0c294530b5600a42338301012a00444208231083621c2040c019042a21dc00f818103060bf40fb80d3010205cc0c294530b5600a423380110f8e149428f82a110860c742f682852225006643b801f04b602e404d81730031026e43b801f05ea026a05cc5250a2e0bec05c886a84b721dc00f8183030200fc8f381f705f6006600c825b109d004643b801f03b60042420c94f1292209c49c425b9296096c42088e4807f060c0c09365007d211e4299256806b021c01a48438d4e0c7c8fc4841a36a)))) (q (q (ReplayFast.packedGroup 6 0x1c86a50815e8cdb041499d418185f2060435f46698222137e5f583f117ed0c9e262866909be048c3e6866d17990446193811112221c8446688a512020c1c26284e30fae1c64a478909108a2c92484c4c509c61f5c38c8307105a21144848ad09203233426284e30fae1c6405f8b6a914b233426284e30fae1c6495080bf141d1c86488811126661c8424e8b4c8e430c1c26284e30fae1c64a4783c7164504461938111060a1c8445294650b5227ba452c49d0942127c6218a451e9a0f1c16c8b948e43044439084c309c6224e3eb87190f9a16a4196472182220c9c9cc8529818e314a193c911098a0c1c1938893119a138c3e687d723921c640b4811b101a523c29480bf166a1c845924529817e136c2948b349127244419388a5060e224c24f8a4328ca088c7a68b0105b202b464d8b92914b1274449c911060e131427187cd239205a408d87d70e324e6406383271202196c18f889305be138c3eb87192545224e44988a51565240626284e30f9a472440687d70e324e6406380bf179d0c9e488832712020c1c5e0865b063e3d3455382d904e62e3a480c4c528564a22193c3271222131424e84e30f9a47244068b330cb60c7c18384c5093a138c3eb8719291e1f348e481690236228c59143279222131424e84e30fae1c641938307291e1f348e4880d02d2046c4808aeb0cb60c7c56f88a514e52406488849d2732031c18384c509c61f5c38c948f0f9a472440682fd120202b406f8bcb02162e6a152c2f519020a9443c491182222d02487c6cd1b7a0fd2088cbeb093a243a085c14b063e196c98c8111021610bc09888a2921f131427187cd239240145fb42a583260a92486caf1146617fc5f8490985b63d32483c2f510f124165838c550bfe2932481c2db25892406182801b05ba292a47fc65b11450c9e16d83268597130c16548fd835a012402380de91ef00b49e1423f847e1132459c45f260d21e68e693b510f1145601f8881116507ce2b081f283c3078428a48f58a9209b215fcfef027a40ca151c2bf05de329c19f421f85de17a4353831b067e087c15181d51b6923ce18d851a91e350cc546421f8bd2347c10f445b89ae1b3422d48ef98ae29fc5e846b98d7216e4807425384a607da476c65b0be11136353844c8fd3103c3f448eb8a864782472c4d71acd1666289859891c72834507879113fd23861cb8399038d22d60e388b50381237e9d1845091bb0b9450c41e78a1e079a249c493047d0d5618c81d105de485446883550b891d660a6875891b33f340fd48d7832633d48f348d59fe63c4c09e904091a7046c42148d183fa152c0fb45c18d521702248c131261908fe248823f05a9233624f849d169d1cbe1d880c70e5d15e626b85b90b7e15e41fa9266814f04c409780a684eb189c13a48cb881e1144036930691930c241828b54800b12dc00248bf84b6145a2afcdb90abe39923fbc461081e1fda45ac5470b1d22668e486b4814f22640538026916707540fe46038d4e074430148b1818e4e2a457c4c5272d22b62b0854103e522ae2bc82188b47168c99448a99a3e1b6a453c131025e009a452c28f2739228e11a828a8b8317042dd803e91332264013424f8002093a450cf15031a2aac89b489f86120c4c594489b97023014a058c068ce34d6421243c58ce20f1244cc42f24e522563b2920a882f007420b900e9127523c5ce488f8476119a446c6fb1189222e1b683a68e07507c3818810911317448fd46158c2a0612443c1852931221611d80268c8f1b7c30a83cd2672096c32394988c83190412d454d88261532441c4a1093a28f2440c5bf0b7200fa01dcdf5007521fe63091a517a921f617181588027004c5ac487ba39240145f948798e72471243bc3ff08d231da354c6a924b921ce2678cba802731841b58c468013004c004470d80261c3237fc0130dfd1ef600987bc8f77004c3dd48718f66035c0e3486ba4560ea2434d005188d219e27c8f2690c713f427c915890c32c2c2ff8c3290bb2e8ca1f8a5490b7128452b4859846a22da42bca23146a2dc242ac4cf1889214614692010f991dde24f8a95074908163a287470e0e1ddc102484f85fa05da426d34d251107b617a8193046a07b2425c2a7050d1c4638887908d770a6c3334697860e088ca1390048a9b043491643478e8a207c45c8f2d055b18ac08d863884ef1cdc3e6880f0f4235ec271401384ee153425084c500260ab442584e10d420ac43e687cf193e472439c811b109a25340928a35251226e4484892b0687196c31c42ad802615341a38277094227a4350884a80271534262834704ee128442584e1055a1f343e791c90e72055c07d8013146a4a24487892f0d2e18943d1895080270d0c13b84b30a3e004a15ec4d7081e12cc35286bb243e188415b82bd0a36510c36d484d864609dc009c151002605d21a4c0fb08550d0e1a382770a9a12840a8801310960ac464f8175068604944df434386861b8c71a43478a9a130c13b84a106920d1c3518f9c9087194431c48418966018c35d48358c3e1e8a11ec23d1d4520ce14686668d8312cc35f86bb057216f42db82130906426412d469f85e61b8c35f4415882a33b226ec40f2889120617d883c816b07540e9900e814b029405a8026868b15142a1881085e3100424083ce84ef0bc42a682770d46215213bc2f10a9a) (q (ReplayFast.packedGroup 6 0x1274a508bdc902b131445e480f83a20bbc18c849d1066203ca4687cb019a14d4233822d0476026c0fb81870bf22eba407c4c5093a13843e78739146a2eb23c8c4c5063212742aa87cd0f9e472440d92ff0e724a2479688b903a228d439e811b0c562b7c31c8aea8aab131419941cb8aaa013c0e58629098a1e4440791c925121a6414a920114c5203e40788148f2318a418c81d114c6131497f87cd04be292a0e5c2eb0bfe18a418c84c50f222c5c13b92ff03960b2457588ef852a352a13bc2eb093a09da3c8c4c50c520bbc84891f30f9e097c62947618f9a1f3c8e48739251228d45bd4555809e1d843c887a50aa9205615989fa8f4b46d42ff849d074a52843e78adf06c62baa3c8c3a505de1f3c848849d29421e44333828d0d311e461d287cf239a502c50c47618ec2127417784c509ce138c3e7909114bd1d8652f85ff1625160640a87908aab292c3b089fa8a3f16cc63942a389ae0c6c36c86570ca6147c2428fe1121e22040ea82a2873b041408d933a86274dbc521421f8942126c521851f1489042e313842a809f013c5a68313009e042c10f849b093e30fc28f8c40843f0c4c027810b043e0cd63148c40843f042c02783130622087c1938c2b0c0a30b210fc311043e0c9e0639480843f30a461683a52942327c3e78bbb0236473432d821e8627013c5a6804f010a309a165cb1d146a280a10fc63928162e22027c21f07e22d4c10f83f102160b2c3148c530596087c1f8804f021631441f883130b020cd2189c31309861d146bf81691796046c19342cb843e013c08582cb07e212742738c5118a6500c1d294a102361f3c5e591cd0cb6502c48942cb8d8a155410fc2cb043e127426284e30f9e1f348e4839d25122cca1cec10b0c521ce418b829502de0e7422bcb23287e282a1cec2351a962d9a1c8c7ab23920ec41f3835d08a2115c204811b0f720ac40b442cb843e0b2c1b4c49d12110b2e085804f043e0da424e84c509c61f3c8e6816f021623b41654369898a1e941ce421f893a131427187cd2392042c188900502d2046c10f928917960c9e3288295050d087e24e84c509c61f348e49005009e042c1b48391120a05bc19382ed093a131427187cf239a1f348e48917056623bc48c833d1cda087a193c10b009e0e4424e8326920b0e441b4849d098a138c3e691c9200a1f3c8e68917056623bc482816f05de1f348e490050f9e0384a3b821f123321e49448a20843f135c19e8299043e3f8248bd4a1179d23bea508ae687230da4262849d09c61f348e4831102d2046c3ce865b067a0a1a1b4c369098a127427187cd2392401426d86f311de09c40b7839086d3131424e84e30f9a47241888169023640143e791cd103622e4315891d18a2225c3c88369122718e45cd439d893a138c3e791cd16d62da43e489130f222b4c59382ef051a05bc1ce47a582de12743d24911862e0a5496a82b91a95237617588dc920b05bc19348e3a94228aa3d4c2b3120a502c56d439da39a2dac5b48a110566502c5698879164d0e4624e8391073909e606b891104f23ea41058fa28e4b0394037809a8e07528454541a38c4e045c0d1432789ca1f348e49005062252841938a2116de46d45e742cb893a238c1fc8b22809f042c9b7804e843b1a6439e8aea83df099c2d5802903dd013e02787030216127410e8725123a05bc16583910f4b13943e6881b2392282c48483f91e5a22e41568b22872313943e6881b06d62f2c1c88317051a246a392c04f0e06087427287cd2392245a027c10b26de1c0c027855587e212740858c4f18a62d4c44b84c30626327c5e58ef309c2046c31587cf0c721ce45cd8a35066b05bc525404f82164dbc381810b066a013a1ceca5129420fe45e884ef173d013e48e849d0862247c27287cd103647242f4816f01c2038c06d804f122e1ea41b484ef0722176448c439197360fe4525436992120dac5e5404f86f646a47e88f891e620e441ce804f230a46bc2aa83690f4a1c949dc491f88be463a48ccb2307f2282a48bc91916cd0cd6381810b02de0cf419a8916923b127448f491789ca1f3448e891b16ce282c6a583f9122d246e27287cd1036472448d491d89ca1f3440d91c9093a2474484891906d63bcc3188bca9243292c50585d914c5247e26284e30f9a472448ecc4f200a2d8a48dc91906d6292c1fc8d4b046a2e6a48cd00518a5245e11a8b229227528459b4911a20e43341048fc09213528459947038c0a042a35ec6e31102346435e467998861314012464585b60b7c58042f189620bc22a5c2f90cf111ee350847a803f152c00f425f893a2a62127c25f049d011e02387028c2b1b7c30a423d8c8a08f2139c31d04e50dd618e83748fcf0bac3f3449585ba1252405c3071015053e162814e800f0e3c0034669870a4e32106c0ad01bd042e0858c27041a042c3348b4d187e226480249018982233661f88c9860e0092106c10b041a309a422c11b116508360858669060e13045a68845200a47243c383c7291e2e3a088c307098a006a085c1110cd20fc424e810b18a213141838a9e821704441f88b530cd204441f8810b119212741f88c5321aa5204432820d28c5042e08883f116a60444334830526660bfc24e83f1098a528400d8bcb05b60b645828b9b015a042c06f48a585ba2092422cb4d147e0c1425082dd0035) (ReplayFast.packedGroup 6 0x4fb211fc23f06c605bc600436386c6008424e822117f10d8e0b7823e86274a24597423f847e30040108a63093a131463084e10f9a4724189836286eb199c19e87c686c731e45ef4313893a131427087cf0e7228d439e8313175e20cc58b4313893a31840278b66847f008426d8175093a088452a831306c6130c24e84e10f9a1f3c35e92011a821ce4488823e86c712745ac84c309c2500c77987cf023618ac39c863910b909de5ea92892392317c13b8a5486271274160d4a117a9095e58f8ab1140d08fe24e8a350e7a2c2c56e9433051a2ba211eca290f9227d2110c315154108769b781748263127409888030f9e1ce439e821d14620d8c58c413190c2318a027c311154100860988313009e0084671840f096a11841188424804308fc02783130262139c0108221047a2c0c16d8374847b008418984e7026208fc11e8e0103e908f6010831309ce013c11f81310582088612b82ff09760c7420784610e8249ec11e835328961724168859d0226088212bcc41025e095c1e3c16d25e10dd61838bc704c3131465d412f8ca20c740a582f705220dd411a860d0a36124471c803f025e09847048e5d004e099c0eb824e84af2e4c06c86b4847f013c1898131047e1f1467185df0b8908fe027831309ce008411f80b304ae0b640108313026238045c74257860e0ca43c391c904ae0b06748815e847f074405682fb03fa16ac1838a6f187d07d616d82d915b104c627383130262008402784db03ea175411f82c105b60b641e38ad885830c1c1948787239213141604257901a2f1a11fc2ff09761a940a581d1015a1aec0fe80df0b72095c26b8321090a0f8c11f83f50eb2124c1db9267002a04cc22d88b30eb5095e05680df0df6223412b8423225d091e57f82db048d175601084e7060e13144184247848e2f0a19ac307197507d627383130042013c19a80b30baa2bf416d8c4109ae196c42881f5098a2114405485185b60c1c7a645d5809e0c4c19a80b309ce008457e82db0ba90cd627381310042136c37e879d066a130c184883192020094615476d97de52845d8467985ba128408845dd8eb20462273c02102622faa1fcca3516f90f7e25094a0866b2fc41838678862704c4999421f8dda1772098c02102620cd40b781310626130c02780211fbe0c648e492ff25120b244778bc0826305bc1ef8021043e52845e08021098a013c10f84e10f9e28fc45e8b8f106613bc39c821f02621b8c1fc8b02826320cc277828d05da1ce426d86f3106223941a194830eda04c404a80e926310fe6173888087bf013c01083f909ce05bc44b83df10a22eea1efc3df094228fa428c4c31476128445e84e110a22e221fcc02102de0fe2440c15701f618943d143f9987a13943e691c910363cb445c811b07f2225c315863917810fe651f83f9171d0f7e18a90d507be5202418d1cd160227dc57f940b10b22b6240ecaeb103a13043e48bdc839310243dc41998332072240ecbcf0bfe28823b0c08301c91bfe14c8fda8d7b0cf490045c585f602b48fb85c50d770bec0e880ad11a115e637f871c8227044c086844d819603340134021893a13142708021098a15e43e691c905834a240af4181819a086a010c4c5093a0084270409181662202010c091060e013c3e687d723921c648de948f0236008432888e70a362a22010c04f0af2131404883070f9a47240b580bd0f9646f408d831d0296008426d82c105fe113411a8e39030223fc37d444d809e1f3404884c5060e47240b580bd0f961f5c38c948f093a2b7c16d801a872349943d942c1898a0c1c3e691c902d602f43e5849d09b61bf43ce80d90d7902462bc8391004213140488332830312ec9fa83530301024602787cd01b20bfc25d86a5063a052c2078c0111ca11342ef85a3076e024416082d481670c740a581d10f96119c05980cb019a22121c8c4c50af2008402786bb103a20c43e68651098a127423084df17ee22043b08c0709ae338c2e8839091030bec0e880ad23ee23442e2859d262d20762628021009e2074418c25f17ed207640e87cc8d7715e4010804f09b61bf43ce85550f9a1f3c8e686bb009e20766a0880f898a1e4626f8bff0ec31f2457646bd8036009416d8b1a8d770c740a58c0711360acc57881d1103a093c1a7457980424cca28dc29126a9121619084d72822177c28d86d90ca617840e882fd07c622044188f4887c70bf419081d107c6121401485ab23821b0c10c81a10c22096a1f1c32103a215e48e081a1115500860b7802085471f343e791c90e724a2451a873d15a9072e51a873d15c5008601081cb009e18a4151936f18e50a8e151936f14c10a8e9b784c506320a8c8e492ff25120b244778bdc8547127439b8a350e7a2eb435d8b14843b28d439e8ae08043072c24e8021043a0a8c1f1860511c50f8ea508a2885472984a468a62843b013c2aa80d90f99008626281cb009e12743c880210546528427087cf0e720872151c4c5093a0a8ca4684e10f9e1ce439e8b168547131424e881509c21f3c39c873d163623b45714021898a013c18c849d03a2203c48286a5054613843e8871300421d843338d291b8a16ac65993d50135008618c84d70dc6008436c85e10c56194c35e42a3893a243c51a82a30246139c1f142a397c22ddc37182a2921f131439b91c925122f6a482c04f101e))) (q (ReplayFast.packedGroup 6 0x2cc0fa84e48397008401682a3061e0b2c6188125097e0c4c3a391c9089e1f3427281cb03eb137c0fa880a839702b40e54313a8da4f143ea4047804200b4151830f059630c43e691c928da2df409287d10e26113c18992bf028e03ec03880df015a038402384df0512090c33a934f15210c3e151802d004205bc618830f004200b41518c3102de522c3e691c906a90c3e24f8bef113a2e4a165c16f05470a8c26d82cb02ea03fc37184ee859700b451f802d00421284165836929161f343e791c90e7228d418743698cf22fa2165c4a1054603fc18f86a7005a008437182f31862522c3e687cf23921ce40278167059602f429284b3091a1a7ca04860f0c421f2c3cc83530aed0a8e151933286ab51b45f54313a8da2fb2187d46d16f90a8e010802d18620a44146823505da290ca4587cf187e22dc51f4291948600840168c3129161f3c39c8a43147e28d45c740ff805a310407f802d004230c45e0823f89860c3c31d82a308ea1ed207fc35501fe08fc189802d17d6041c016889d171d08fe189823f01fe0d5401684c305220f8c07d8125062a1ca2148c221094228b444e8a14847f03fc1aa802d0042136c37d87c7047e12845168a411002285211fd48b05221ebc11f42ad896618946fe40ff86aa00b401080ff06d200b49b782ac86d32ef444b936f186503fe0b78355005a03fc51f83638942088207fc02d098600844418a3d01fe4b646194355805a0d5424f8c3e86ab0884189c02d004230c2158c30d0c6a1f7a156cd9d1bf22f0a151c89102520d8a148c29129161cb43eb862f0e324bc45c8429197160b643a8427782de2fa212fc1d7004d08fe1fc8a2c82230a4442c40ff862a50cc45e87b5193e2ef41568b8a81230b641924089820a387a016c02d093a008411f809101fe02240884257851e36a2088c49d098a044427087d70e322c2416d945a8223131417f814b015a097c06f87cd0fae472438c81110166180c1838d09291e20345b84111898a097c3e691c910d22d6207fc02d01fe0b6c24e811081ff03fc0168021093a0224586823d898a232207fc0ff092600b207fc091005a08fc010849d098a03fc11e85c50bbe21d211ec8c916b903fe18284c5004a22c46244091805a0c8c999402d893a03fc390802d012203fc083c235022a326c686828f0a9503fe07f9332812303fc048880e81ff08fc016809101fe0ccc0b7823f0636041c0d8c6e714ed041e24e84bf09c21f3c8e68739020e1cf40d882b307e2293a0d8c7c914c1041e4fd8b150f4a2c4a07fc02d012208fc199823f004205bc1768277098a097c3e78739239a2ad407f873d0566295a07fc9f9161a1e94585402d847e00b40b780ff0362041c076c2ff01d9041e0838b7e8397037c07d92be820f127455082b1097e13843e691c902ce04943e88713089e1f3c3d3894117ee2ff41d880c501823e7495f81470812102c07d8107096a037c38685fd012a1e6c33a94db078506c607f8091005a05bc25f879082630dec9ca40ff804200b40b78bf8805b136c0ba8091047e0084098936f0b3a12740d886e3039604dc15184bf09c21f4422787cd2392136c09294a102ce4afc0a3904b107e284c06280c1005a11c407f837b08ad072e2ce84bf093a138417986e30362072c50587cd2392059c05e84e70ff1072e24e804e8363127425f84e10f9e1ce439e8a3515bd04c6010823f0b3a12fc24e8aa109c21f3c39c91cd03621f3415894a10f5604c452583b107e21ee440e86e70c960a5497385d107ce10cc89a41b1839628d40d88f42826300842ce849d097e13843e78739047a095c24e81310f4a072a151d4a1144108f624e84e105461f3c8e6873906260fc4a50823c862712743d481cb149d095e8e6873906d22864a058a5e8123095c416809104ae4ccc0b7851b06260dd41aa43138626146e11f802104ee0cce37187c684af024412b849d29422ed212bc09104ae0ccc24e84bf09c21f348e482ef047e0d543718167017a4fac273c5df0bc20cc21aac49d097e13843e787390f9a472455094a102ce0aa405e8355012a056434c4333804213140b7849d06661f343e791c90e724a2442b425781220084189825686d32eb4a1f8a6086271274027836884af05bc2aa849d098a095a13bc4c504ed095e3e687cf23921ce428d8312812308fc35384db0122095c41991db029605d212bc2570042139a12bc16f0122095c146823f0a46127425f84e10f9e013c505828d05ea21e45b2425781220a3411f816f0a46155401087cf05ea295443c8c5e8123095c04882570042167411f849d097e13843e691c903a20c7c92381668b3b131419987cf0e72217212bc02104ae05bc273c4e7093a15e60278b4089cf2cf4262833310f61f3212bc02104ad115e2bc807484af095c24e84bf09c2013c3e7873908ad095e2aa87cd0f9e472439c849d04ae0fc42734257898a127412b851ba00a139e5238a35172d12d625a842c8037131416d83070035124e24e808889230c1ca47423f892208fc010849d18c2022625f808909c112462738490846708cc3dd4491892608fc26180210922240c584449189221e32249c493047e12740108221105a146c3d88a548a3712743c6878510c9124e11f80210926139e24e822089272e8c18484c3093a0b6400d44918f0a097e12f8c4687c7186432743638c76) (q (ReplayFast.packedGroup 6 0x37c2e880fb242e0ebc0a281ef060a092c5d241ef97ea0a14369414596422cfc16c8285101502ce0548cae815b02b43e380b3028a1bb43718bd709be31a20a2c107015a08d4059828d062e0bf431281ef1d55050e24d8a08816705d4056882d020d02b6056936f015a041c05982fd028605145b98ba7112e2ea43718485174218d482c822d0a4a12343014145841e050c05680b30632041c0e8816f059605141a786c91872129445d90a4828b02b40598319020e07440b78c6b18762f646268261094a08bc0a28c5a869f2efc25292ff21490b2e512847b14b9083e0a180b3020e02b40b786e3090a2f4c1078285020a52fc2e48bbe841f296c51287f314a5050e05680b30632041c21981431b0a2ea20a1c107015a05bc0598433063207443e580cd0a6a119c11682fd0596026c0fb81871b0a297461d84a50bf102ce056936f174a02cc0a1848318c9050e0598143015a05bc5b08a5d18762f646ec84a5045e29741718a3502461cdc8e4840b041d050e05980ad02de18145e98a59174a04142e481428167124c0598c68848b002c08c4145946a1cec3b8810505c6041c17e86a50bf209240c385fd03ee12cc05485dd244902ce056816f291a29645d281050166050e5a58773185d02ce252814518b102b65fd817502860f9408380b3078e2e9408380ad03a20d3c0c380df01f60b6411782450ede429a1e3c45716e60f1c5ec43e5820e050c0e8834f030e02cc18380ad01be03ec25a84bb111a17f412583e48977041c05680df03a20c840898216896b052c17e8b7305b20ca412587890bfa1dbc4468245045a180a0a1c14317f5127624c86b90b4d050e5d2849d0286331425a4143820e127405680df01f60b64662948f0f16113c2a5812302850da61838369291d092e16c824b06511276249849c896b30dc5d2884914b112765fd84bb060e12d424e8a0910922c8224ecba5060e0b6424e8849149112ee08380ad01be03ec4c28c590976052c18384e709ae1e74472840f288a179c2b6845b02361ca42678c4a896b30945c684b51695139e5d48b6105b2139a2e4c4a50111154e065943888f71b2452d426182520982170c2e10ede500438343e5974e225c5d4417f86b20f42083c17f18d2041c5fd855308f60f940838bfb046a0a34156447b82fe31a40838bfb08f6154e5eb936f09bf225c63243e5820e2fec1f28abd174a05fc634847b09071b245eb447b820e2fec0bf8c69248a124a1f2d36f18c905fe55e810717f60c6c37182f325260f945eb8c6502fe181462c446d88da0bc2130c10519fe18d4263808904c21cc20b6c1051fd503be277828d046a0bcc3128eab0f463d14a5880ef1ca211ec10d4145824a0222083c5531552041c2418c6906122e94a47848318d205b40a24483961e0b6c24184df17ad17162278a6c89bf312c267833489072c3c0a28c4b099e0b6c688830718b2196ca2d880b0f0e046c8e487d30a45105620a86c10b6e16f4307825b090505165878b5f09be0c140a28d0516bd16a620087608a2f034c06d865f096e189408b92b6882b31f436088410c4217842414005800a16dc2de88bf07ea184420a4005896e51a463e80050c46178428b459d9e7e096a142c4cb10a9058e19086df2532167414282b90b52096c0b1803e8b531b7c304926a8b3b14642f088868aab16dc2de821288f31e1c23c939e8aa70c1c5878bd705b621cc625454b966212745e44523863a0e4228dc2ff09764fe447e44e7893a312a26fc223161d12d616c849d90a6516a24dca5d010a292224ac6610651124e5af80851895115e36f845688f7032c01344578642191c23e94110db2177c30a443383a20c8417e87cb01a603342be88d10d52096c43a440b88f205a20bfc7f30f8e2e920bec17d02fe1dea1fcc28f04cd0be617c817687e3131c1d883ef15450f8e26886a3039223021efc2eb0e4d0f0e38c847a86eb1d3423d42b185620dc21b4c5a90f0d092e8f2824a86ab084c36e4313894a515201dc63100750c3e17e85bf0a8a1b0a158c68b05610b2e0e8831d111d0ac62b6821a85470eb42b483a684ff002c067427791b20b2447a42478c02125210ec11b0cb62012106c6490b69072e08d8804831309fc2a94089811228d2023c0ff0396062410e81f5008e00b401082771a4e049410682a3193602b4148824685470a445f6420d976234444c282db01f608345724277977a2fa418184c519760b6c64d80ad15f5098623a871a843b4ccc0fac1cb03120ccc07f41898396011c0168021043a07d417b8261097e1db41838189294232ec4c2849b0c8a03ec41e418983122f12130cc35177a2fa418382df04c108760b781f5948600b402394a11781072e0e5804701fe00b4010813703ea0bfc25d816f04ee1b7c10e812520961a448174277805a011c010821d024a09dc5b68b9105230ac423a94a084ef22745d887f317d908765de8b8b17d2048c26282d9101507d60238021005a136c10e81f5097e0a4413b94bf117a287a148cb6d07be285213bc105143e1fcc52041f5947a20545c541cb8522011c010802d039607d40b7889d0ed907d65b68a7f1725072e61a8bbd17160b9409184c5101609da09dc49f26c1011e02382a3020e1314165802d119a2faa023c0ff05460c3c17f80470c2e04ea023c021005a0a8c18782cb1862049425f81cb008e) (ReplayFast.packedGroup 6 0x4a341e880e50766171c2a180cd0a1e21aa052c31d05da0a3419f409d8ebe0272002c97709b61a34120802102ea00140528235067a0c6417680e904e6095c29e828b031203ae066857c81d308d418c82ed014608dc2f886cd0caa1964728835901d2009c0d18576814b136c120802112ee05d40028235067a0c6437982ad04e603bc12b40a383ae032c1da80a3012501be066935a800b25dc120802109b605d41768319067a001409b80f900de0294075811504d503ae2a9818106b2009c08b807d27ed029626d897702ea090401082ed06320cf4002813700de0ccc052862701d611c4205842a81d70294313850f000a090401084db12ee05d41768319067a04dc03784c5066603e4200814f01d6150c73c83d101f602540cc8475093e12841a78a29025a29920ccc4e10f9e1ce40aa82d4829f035c03c825e81d7100426d897702ea0cf4120802106320bb41d4935304fe039410b80fb01d5029626d897702ea090401082ed06320cf4002813700de0ccc05289770bfa043e3f289f3073e13843e687cf239247343ec8abb18f22a3a052c23919c901be07c868d0de63aac31284390b560ab47a2826904ce00a412781d7004e03340e6806e800b136c4bb8175067a0904010831905da1a340878005014a045412e824d0b1d029612e831905da06640e380d700ee03740a780a50cbe009c363836a849b097418c8db90c26096c1e340058482008426d897702ea0bb418c833d021e0014258824d0c4e4894205c0fb04fd0b56a50869884ff27cc1cf827f0f9e18f213fc73904fe29d2126c25d0816107c126410f8d1a1bcc75586250b5616dc0148439055a3d1413482d5021e075c01380cd00ee4ac221cceab0b5600a4164935b0196033428b41158336070c0e0854501ae0452219c3411c8110c656488f11589102e19086cd0ca60f1a12ec5e10cae136212ccdb904ba399200fd40d003d093612d84d880df01dc037401f8962093412c801f074210b21f2d42f02ad0f2e9199352878f0b4410c419980fa06621d7c21b042e1594168437587e62aba08ac1bd0229097e10b825f05923d1212fc25f042d03ae16480ea86d70b2414582d086870b9c2508156862f16142c5803e839b073410d426b84b610441354239859208e414bc25b043109ae82d85fb04b5085614491511eee15fc884420785da1bfa0e6c217240e48142b682d08353074417a9490828b3f248bb83db231d045667a8216814b075c939407b86ea0512010c021052e0b2c03d80a5039a20d2052c311009e1f543a588230942127c023807b043e2b0c218816f040e29a203dc04705da013c24f84a100f60a340e693e30c4a25dc530407b886204dc02784a1093e011c21884db01f202943e386e3022a10e403d411586221f543a58823009e1284218820714560a4453340a582de28a41488a6480f7326c05287c3022a326c17687c71d561894384833d0b6e0f2c13581a9042a10ac23888e100f50a164168174839b03ec18884bf024a1ca2016c3b90059008616582970042073425083112902031c62341cd82de29520b6ca63010a292a010c021052d05ae0b492890236210c5ee4021859605bc1a18021093e0c44262948109c2031c3e687cf078e0bb418b8235051a352c45b8a50804305bc0b6816b018e314421c802082db05ac063816d0942292a0b6d4a1098a13843e683111496314c5828bcb0d4607341738317051a05b20b5c4c5062205ac3a58823290212841428a62868705bc1b58311075e031c24f8c9f02360d0c1e3d4a117950ebe24f831129010dae01084d70a560dac2508a6086d7008426b852b0622327ca4094a10236031c1a18bce869f127c42d4347a00a292a170c111068d0b2e59182cb052e07d410f8ac302de2d9424f84c509c20b843e787cd05360bb418b82350222352c50842e1893e2422165c29716c6136c165834f0de613bc0b782e0869f07d421c84c502de18941708317046a0a343d180fb1416128427087cd0f9e352c39c946b15a50b8617084a112110b86500889714210b2e0b782e1074a1f3c24f94a105da2ccc11a828d05950b861998b64859722dc5054291824a0a4203dc58500f60ea214bc04712ee4cca10fc4b7043d0a2e0cd93c8850f17645fb428586d6292a13fd1cd0e720bac3d086430a0e1aca100c0fb0401098611189fa841f100424542078d32224452a4205893e128450e42018c3e38ba0f7c123040a0594104820727f5065e183863681eb0c7414b864b277a4de41439419265e096c06580cd01ea1624410802682db34b46a5414586224eda0a1c22f0d4635fc1708744820f3eac78940c980da04d205bc00d04fd02b603f8079004d029e8b9919f1f8e2d5c8c54023820e02b42e18eab020e02b40118779067a041c056802305fa02c42e191f70a5e36542f4816f014e02dc0b68142816f041c17e8023015a02c42e191f70a5e36542f48763084644b2053cb99164202145d44023820e02b43bc87630402041c05687790dbe041c05680b10b86008c6b180a68047041c0568023014f1e0c0ba4023820e02b42e180b10ec6008c16181d503a6029c150806302ea037c05c8077242e071c2448da0814f041c05680b10b8607ec0cb81870046074c0ea82c3059202dc17e87630bfa47dc109806308b20a2c0dc81bb023603242d480a701ca3b2c0ba83ed0ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x5b207ac06f010a008407a8b9b18a2011c05780df01f60c4426282d911264e4405e899d040a139207ac08502de011c07a810d01da0a1c0c48735280d04360b78bf281eb05bc09282871aa901be0b78021002201bc5d78311098a004416c8529272103b6057840103e903060b7806f80223002034c49f09861c42027c8a708a90046002801117361304027806911922eb2034c04f002201a433c8a1880d3011c03480111736130402781d715be0b6c0a883071a22202c19a8f4d1746046c34c83f309ae196c4598b84809f00440278b7e80d300441658069004201bc2628305004a2eb2037c06f00d2008400882cb15be1a5c5cd406f808e008400882cb173640148e487cd09ca0fb441740698022013c0108b7e804f0a045fc401180d201bc11e8047004e03b4008819880df009c023806f0023192426b814b0d4e103c715846108a20ecc1da88cb002202e42b68d3d11f101be037804f17f2013c24f8027018252845da80f51525030624f857880df009c076806e804f136c02781750182080402382ff098a23e407d8709015e52fc0b3810d05fe1c24415814b009e1a9c5fc84d7081e38ac1d983b507ea009c4658423102223140af88e5114e3cfc223845a82cf52fc023804f257e04949c087310e66113c15482af062247243df876f0fa209240b3948b09ca17f423a8189087610f41fd83db0c5612245d98b3b0b3a499a060c2d9008e080405782ff11f203ec18380c11e9a267405e820587da4b020fac3fb076a07d2100c205040208f40278bfc840b1ddc100c19900de01a418382d91e9a0fb402384d702961a9c71583b5035207d6732845f0a9a02b444580b8833302c403741638902044c3e540b1913a317a037c04f17fd01a6999804f809e011c0b78069016201bc297816303ea066410294a116e907d605881d105de07f42dd88d106361b9c0c286d908fa1224a2b83ce833301a4023852f0401058e18d81990bc20faa034c047009e05bc00280690dc614ac0b184d703ea081c50d8a17052210545094207809e011c03486e30a56135c0fa80050942081ca50841516e1081e250804f008e01a417986e302c6417c0fa84b70d3e16dc00288030fa21c4c10394a1082a2dda0fac1f500d1081e2fe86e30cde18aca4c85e100c507d6023852b09ae12f402781630dc605bc45e8a5514be0a440fa4069800a05bc10f8069040a081c02780470c521b9c0b78a1917462374550830d02222dd425880fb24da4b9c24382310859081e1038069843e18a4262816f00d2127c270816f043e18a402787cd0f9e472439c943f14aa31e434c80f513e501a6530806918bd087e002804702de080410f8bad07da28648ee83a4843f0804002816f040a087c002804702de286456f88dd098a0e94088949d0f9e03ec2fe8739239a520c28286b2843f0804103c005175907d620a869883330744177921528ee1702027c19903ea0b2c023816f004214ac26b8ba31432128402741f583ea066429584d7040e05bc52a936f040e06640b786e305e6297c1488699252627ca103c19903ea14ac25e88bc8333008410382cb02de081418881992901081e0b78207043e08043148a548403087c100816f0eee297a10fc201042b0414172849f0221080640a8200840f05bc0348207093e013c505420780d208060b78a6083d31ce443e41d78162170c17e91f68393100435541b1913a37e4601418983122fda0d4cc5107e630720d1c3f3168d06660638b9a83130fcc5f140c5913e2d0c1858bb680772ebc5bf803b16e9030626283072721002600483e1018a03043dc870d086a17cc2064181898e42c20b5c4cf0da5055605481a880430904010414f860a1fc20a6c14d082d04e629f855c822b04547aa81e91e95045685484f52215044626283e4821f16cc5ff40f985fe4fd42db833081e30e2c78740ef862a1a8c250868909c622bc3e687cf07c207241ef40e98e6e1ce48b191c910360f4a055d12903ca4392052c261141501be35383211a520bd4058806f28ee180a037c0b1014606a40378026800b136c1208021000a011c14282f503a20c6433380b128ee094a00fc559239a1f642f791cd0d420bac7a187d90a621dec29b859b04650016023897709b605d41208021000a0294176801f015603a424f80ef14c6318440194a10f9e04445ef40ef893e088452a80ef058103a662f8a6106c631ca055c24100420014052801f098a03a46398a63093e02aa074c005003e0c54074849f01e2528464f88d30d3103c624f84c5015503be17682e081d313145308b1502d61d1439c8201068502ae25887e72549029618c81b0803f011c4bb8005043e4cca002c0470482008400284db12ee05d4103801f0b2e029410180ab026e11c4825910f234203a479380d701ba038c0788139095e3dfa074d287070e0ac48bb40ab8482008400284db12ee05d4103801f014a0c8c3e382030156037407180f1073e08541ba87028157103c1208021000a136c4bb8175040e007c2cb80a506321f1c055937309ae177c36c88f304ea11141e28a8b28ba5282055c2410042001426d897702ea081c05287c7073e10c200fc241004200143e384db12ee05d418c82ed067e096405180a5026e03e405680e90156034c04a8401040e131410b82cf13e6043c00f80ef0bfa03ec9d540ef894250bc0aa40e98802) (ReplayFast.packedGroup 6 0x15b41628425288a0a7a0dec9fb020a132c0de8b17079252fc57541bd824a27ec2ca85c50e8d06de267884c8363048c1968479298106a658b851f1881068e4fd9111147d0006166800104c9042677681c70211062601186fc822b04548099049159e407a0c0c03b236a03e20b4c4cf02d10546a7c8370818f040c802810681830e2c0c440a7863e0a5a01dc01f014e031a00fc0c11432029c5bf830702a2007c27c803b1746132c09287d50e8e113c3e0846b08d22eac5c28717175e051c0c08b75026e0a8431a9027070a10fa0c0c15110de18ac0c08b9a8077054400f84f9039d007e0a880a716fe030450c84a9003e2e8c0e7840f08062e3c5cd84cf00762ebc3ce8b7525121d1439c913103b900ee0a8801f1746073c5cd8403171e0ec406d80a70182286436281a315be037c5d6803b010a2c8a01dc0c114321fdc3e5803b1755068e0608a19171e12940a884d30e7a0f8c39b401f82a212a40608a19014e2dfc18387d523921e1c00f87b1175d007e0538b7f060e05443ea87490e2a135427f840508062e145c78b9b07e2007c2e882551645029e0b98150800b00140534199800a3652011c00500450626002907483070014746417d800a2d5a0b6c0052441059e00283f682c70014633415f800a0ff20adc00518b105660028bfa82a300145d2414f800a2ea209dc005161d04860028a70823b00145604113800a27c2088c005154904360028abc8213001454d4107800a312a081c00516bd04060028c3681ff001452c40fd800a2f5a07cc00518c903d60028c6881df001463640ed800a305a074c0051831037e18a84d103d6207c3a288b902d218ac0e540c7800a2e940b8800516fe2e9450c82dd1a22516c5d187870f12134c22e840f118207ac5d786e1175903060028171174902b62e7842a809f196c0274093812602b205cc427074e104c06440af8a8641fa051c4ad0dd613fa04ec46f080a1472037c2df0669015e372805700d10046256801080d30c848cb40578c82504a023c8b50b2d00b615b9062804f151c0de8592800f00c42998006804b1c343db4021894e02641598817065e44c40ad401f899640141d8835f07de031c1f4401b820e006c8c3838b22a5006e1c7945880231bac1e64009850e2d02002c005004e130c012801b0942011c008801f044200248f988fb17462b7c258855f17362e1401083f3175611840774009804e130c00d84a1008e004400f8203175a075c56f82e7173603a41a18159020603f40048fde804f004408640258036004433c8b7e80430ba418a84c30d460e9486a87b5193e520413e87cd0bae174c316811d07c216c43de877d0f71006e00d8a1900230094023801b098a00440138021005a127c514823f297e125c52b80fb239239943e68a4f0d1e28e2016c2d5004f131400f820309420b8c08884e1021204043e687cf001207a2010c011004a00849b7801b0d32225c52f40258022130c45e80248013206c8e486a3062a3a9c7969407117205f400440258042007c008801b248a27ca010c01b2665004640a801114c6006e0128021000a009c00d849f1759009e0138021000a2b7a013c057004a004407f80af003e008425c80050902058c05181130b56009c10d849f0ba2360c5bc402580ae007c0028021004a01a416d8e9116ea130c00880ff015e037c08980fb05fe1c240b7802d09b6027437d927b0b6e060c3ff88890e8501a600880ff03ae2b7a02bc011004200145d74027804a008400288650f9e473409d94a116f1006e00d8025800a05bc5bf8021804e0b64262833502be009c16c945b0f0e206c262802127de18ac41285d1060e007c9c880bd23f6202a010c02705b213141839391017a202c08d8335113a004400f802500422f7c18e86510721009600880ff015e007c262802705b20c1c9c880bd28b61e343c2880b02420cd444e8323005a054410184db0df60084076802509ca06a407c80df118a4fd42a785fd0846015a013c16f018201bc03482e517fa127c261801101fe13843e791cd0d6217f405c84b9004d02e6037849f04420302051c2fb23ed01be0378bff002203fc05780df01f6030426194bf02bd01be037801101fe007c07a8bff015e028c17f882b0e12037c30b927b017216dc0c18f3f007e2fe423088a706de4d8a07ac02d002203fc00f84db0df62ffc04ec0af014609c40a8820301f223149fa80df0a9e17f421181130172013402bd1591efe015c7e48087006e02740db406f818201bc00880ff0dae2ffc057861708da0622037c0c124520014016801101fe007c10184db0df606c446293f50ef203e417f851b0bfa153c05180af11f202e4211804d1efe42b402b9159006e15048fa40218022318200fc01f0596131445e8021003e282a010c01f00420b2c262804702de01bc07a80ed029e12443c6878509ca068c5a9414f82de2d0207ac16f0596004459e82d90a4e2092037c2cb113a2d02010c01f00222d9a00fc4c5062203d424f806f00420bac0a7811121aa1384a508ef3290203f43e687cf0422007a0a7c021042a03d2010c06f010a00845cd80f500de0044172816d093e02140b7814f17ed01be07a849f004201bc175810d020a0442037c01100de298a086c011175d03d607a810d0042021440a8b9a821b03d42508311098a00841938011117a2e7a07ac0f50022)) (q (ReplayFast.packedGroup 6 0x4362d58095000203f418682010d4208b4649870703be04ea081c201094e473435987390f42000407e830d0d4222dc116870703be241c09d40d985da000407e877504f608b413482990219031e07c8201000203f431a830d0faa132c82c9381025a1d143a382ab08ea473422787c10e261acc0a3843f11ee19ca042c159018e02143c340c7840200043c780fc810b000407e91c9008f053c9444001810a00ec000815905b2058c0234001818e03d4268800102060c44042816f01fe080401d839d008d031e100808502de03fc2538001020600ec08980f90c5229e40ad4085818e05d40638159023a03e410082df010a34440ad408581b2045c07a812f02060214083411d8046047208bc2f702964c6432d8458818f008c08b4047840200ec090816f008e03fc8d687372392031a090c20100760b9401181590242056418380d901ea1be424a90ed06d2040a06cc179040204cc01186f901b104ce099815902f30a5407c81138046044a099c20105be04cc0b1c11b1016053e267810682670804011812185be0c8c68885e502b5047608981630cd61bf406cc15905be3444a2d815b0f0e1e7407a91c901b2031a089c117022600ea08bc16f01fe011c146823505da058c45b8745018d044e0b191b5009504461e581cc815b31c48d28bda814f04cc1c483832061011e0b98000801f144c1ea4001821a0a4c0008047014d0006149800f00020c6419f873f05720aec97087b304320de406b80db0ad6071c0e08547035a0d042248651074e22d2053c16f0526008c0078001014e0b2497086f30ca219dc33f83410159029e01187b301ae071c33e86f2808f003c18c93bd0aea196402392930a7a1b3406b8219038e07042a382d0808f4ef415d87b3014e21c406b858b008d003e0b98023001e058a084c4ad0045003e084800f052a00040c0400f82e6003c2f6810c821305cc025c16f01fd003e18e91c308b2012c19d800e81df013c53985b3158d012e18e93d4801f1164084800f01de012c0b9802300020c740b78459263a085c06b8111038e07040bc8049033a08ac37986930855044608e8121022617fc088404b8f660424007835901de05cc011816f0002036c06b811702fe07042d5804b023a081c0894117a5ca071c90683d081df05cc01185d1063a05bc00081d1013647dc46892a90b5608ac05e8e4901fe053c0774109863a0424164823b089a085a084c31d050500062f8800102e6008c277828d063a36a408b86cd04664b7493b806d0de619fc33e810884671b3401186510de5045e11a828d0002045c2b5865d1ca24b72000c28d05da20cc18e85f1000215ac10d80d70ace08ca000c2ed046a17c414682690bea3824000831d0aee0b440758216846708d432e8da9038e10ca08bc235051a3944176831d046608d41468e51063a154c96e8117114d04261d58108846700047c882691c120d2c309857682bf0ef479b880902bd08c67b69171078244e2110c5bd0c15087e17a821f03f502ce17a80b3033e087e13b81f6842b0a3c2ed414f9216053a109c1cf188d06362c882a30b2d00260048c0082db0c7c10988a31095053618f835482030404450818d0dd104ce821903d06fa40d2094d11d22520ef47af41158d3610dc34e4101914204041c5837d1e15040677f8385227502d616780b4814728bc52f820514a9013e080804d02e62faa026c101009a013c16e845d1a2230c2027ca3f02e20402026c101009a3104613804f080a028c61884d3025230f408a821e825301346208c270202013c20280a31862103c25487ef02e230fc06f8a3e8147302c2668101024a51b41af874711321f0461f877f087612b461e84090fdd013e0268c410202013c0b88a3f022a30f40518c3f01be22642ca8c30822b1c5c3d883dd1861013e080830909a630c4a36874b10464eec61e8899187e1bac30b94a4809b040402784050099013e08081290952135427f816d02e202fc51f81eb0f1101360808129184e103c25484d50d4e04cc00a800b009a232c027862b0cae194c5e08303029a133c0918729109a358481480fb0076038424c93a1239e14e48448114829b0c0c20781010952046c26791310e5104ce08081290952135409993b106e6196c2079235084d04ce25484d50d4e1d6c91e88e50a32195c0a68133100904a60948214843f05c451f4129986204041e48bc1025212a433d8405026e302c1068c2706be40ea10acc3102ee0292108c4d5058607440ea88a9232d08361b891b10ada16d2103c0fb0af5081633580a482ef0b7468840a5814a008c4368162814b029434c81770c6a51b48e490590f0e17da0bbc17114bd02960b88a5f060e51b48e4874b0f0e208c9dd8a63014a02fc53040a589520c7c26a86a7024a0c1c37b86e102ee213c36c834d05ae0aec31581970fbe029420484150932168c3d942018046058a0fac4ad0e0107a630f91ce83af041401d41bd83d22c2409d84cb03ae27ec0fa8aed060e04940de803b27e62c5499d861f069107d609d86f103ae06f401d82ed053607d4180833e83eb04ec0eb81bd00764fcc58a829b161204944fd81e909964cec07d8835026e40a20f4c46b0275075e0b8813a837b11ac4fd8105037a2c240e58b17062a13440eb933b0f2a2c520ebc11b024620143288aea8397103c26984a90dca1924106941b06e6) (q (ReplayFast.packedGroup 6 0x7ca4b920910260284209841d0e4a03c405b853f023209040c587550ff6181c2f780f51e490286084808d084a189400d8023022e0c3c031805d27be05c417e80a101ca04843fe8133023102864178109011a109400d830f0046045c031805d011e04742c785190012525c00f822902e20bf435280a101520edc1288499019a13b490f40cd8c4a023400d8109061e008c08b806300ba023c08e8009292e007c1148051105e05c435b81f102e6119c027803b01460c041f784a52936084a047c60f1915018e0c6801a80bb008c04680090212006c187811702e20bf49f2805d0a4214642c78515286202a4833405d8036023c212860f00c60c5c2b4805d003d023e07981c08013032c07d8109011a006c18780230e1620bc08b82fd0d4a134c0e786cf081e04049d888050dde17f4312860f016a15a498d8551255e0c5c0fc81fd023a0db40c380d30a6a026c3e594450eb20c0401d824b00122d044618bf680a30424046801b061e008c04780cb00a2073c36788050c1e4c6c2a8811d224d014604780cb011a006c0ed912727be0a2400d8f13228a41040288a0506f60e04a4b91608197032c417810900460bf435284d30d9e103c0808625016a09bc0fe40cb8046023408b817105fa4b741a0813700da173c1d38625046a03fc1fc810c811f0424046801b061e008c385811702e210ac3f481a50c4a05cc46a80b9273604dc94a80e50f96462c04a812e811b042401182fd0d4a023c07284fb09d2487c35f85ab011a00a420c408f811e03340658023105e045c084845d08d20ac4074830f0b1e14641db84e90a6a042401182fd0d4a106409d408f80461174234868b0212008c17e814f0a6a1a94067808f09f613a40a5414f821203a4187802308d2045c2c78519105e0bf43528015076e034c27d84e928ee052e20c86be828f0494293413b89f61afa099c01d002e033a097c009060e00ec0a98920816f02a405b412d810240a2090c195016f1ff405b411d85fa06ec18b85b91ad5045e9f080228037006c1d6801e82274a9c0a8410d803e165c00d4081804605c4051810d024604945ea8081022631848e487e2822704947538c60821b04945fc4107809e028c25281dd02ae2fe4154938082070efc57741018d9e1adc0e740ff8326067c2cb92fb01d103e61af801e81e303c407c8f03070a4532078d16901e244fa07cc37d07023c6a07ac38507164502076c1291eb60eec7ae40e98752040400f40d99dda007a02ed121224e0e1477b401f803e2f8c026c1730001007e026801f00ba03b407c84d50dc21f1c06c83ed08062d1c01d804f181a0b640cb81b10e5e03a460840d981da013407c86e1060e007c0e78171146e0b74192878723921f54608404d803e017460e8b47108e303200fc05d01da03d400f8c1b168e3074182822305be2bdc54e817101b228da00fc01f009a03b415a8c1e81eb017402680ed168e307c11186e115ee05c40408779146e2ee40278123094a02243e38b84803f017402680ed07da100c5a38c1f009e303411184d515ee2a7400f86e1095a0bf4040921f177216fc2dc872f07ea06146088c1b0f8e1fcc01d401f81da05c451b82dd00ba2d1c1828c1d003e306c06cc0f501b2064c41d8bb8803f03b40268c1f02e201745a380ed09f2007a074c65b177101760768171146e03e407482db181a133c07f86e100b903fe07c832101da03a416d80ff170a0be402ecc1d10da0174a2d40ff81f20c8407684d50db218ac082884d130a2ee43ce8c1081fb1ce43c492a081f3013460f40f5983a091c5c240e9809a307c0768171064203b426a8a3705ba03a4370884f05f21b6c36c8af515ae15ac2ef8307099e210419a88491772155457940e981d21e249508a3681d328dc16e80ed01d22be40238b87181e133c19a889d1772202c10e8c1281d31ce457b8047235a2e1206cc28f03d9017602e8788809b03b42ab80ed009a306c0528c1109a61ec43c3845d26fd029638b80a4809b036460e804d01d9036616f80e901da05c406f8a3680bb30440f58c1c809b0c8c9f9803b17c611ac375942500ba1e5406c8a370c2e0c24608949b094a013420194a481d3344460840d9982a036451b80e902ee2f92074c17301d103660b880e8818f11fc34140a7814e410c819837f2071007e1e48bb90dca0c1402e91d9018e088c60e8a9d15ee1a840f7822d045e007c14e861f13d9031e372805d018e476451b83c9060a135419587890e7223a40e580e3026e013c30e8fe6818f12ac201867a80bb28dc38580c727c2100c02e83c917720c2c9f980d915ae07645c140d9895a0f245dc86170d7e0adc8cb941b0c5630440de82230991017602e8be2818f1c2c06d8b4706424d5c30d408589a60002035c6cd083e096a025c06b24c5011e0aa86a7064234a422692a88003000407e8123061a021402381070402133c336804a808f00ec04280c705da080400080fd008e0a6c186816f01fe0bac08187451afe1f5407a862902b5031e000812301f9011e063815b01f20bb400080fd112e03d426b831b021a036431586d902de03fc19e8103008d043610082eb0095011e3a2804681b308040b780ff094e000407e889701ea0c341768023100e217c2fe80fb01b21ce48e687a10d6602542d58103021a09b40898e950305044e18d82ed28ee34d40d0833d11e5) (ReplayFast.packedGroup 6 0x2f6a032c00100d201945fc8bb517ee18d407c810509ee45d2032c001027205c452a806518bd04e60bb8204825b00042a286ce81df056c2a2858b037e02e409680ef0a8e002414480010b12143c289852d0d9e19941508105048205c42f7818f014604e43aa87fb0c0e01945fc86351769019618380650782106a0a9c6e1262104b600084fd000234040df85470a8615142c585890ae6050c09685990d9e003e056800f222e42cc871820b103104b600085450b12135436a86cf198504862a2858b0a1e0562004c5430b160004004804f02420eec09681bf02ad04b600083bb07da055c06e80ec8243162c0ad8121037e04b40a3412182b6162c004804f07da04840a9815f01ba04ba0afc0dd0259054e2a181b4825b00040af81528243002402780010a8e150c0e080dd09f604b4090415b8b16143c2a2815a82a705940004121a2be13ec8aa40098a86151c2a2858b0a1e054c1f6800107a20ee406980dd02c6023c0908ef51dbe3b0c0048ee882430374069812109f63afc76c80091dc9058e00083ed07a203740b18f0502cb13ec77e416380020fb41e880dd02b6057e05b814709f644e20adc1590001054e2a183ed00020f442a2858b0a1e03740a981598d9e0dc20abc0c51e5e13ec7914155862a209a090c4fb01ba04820a9c153014a02dc7804153a27a031478640818c4a0202078d1cd056603c20a8c4a3094e28b20a7c0a9018a459a0a5c46f074d05263759278801f46bc8dc800f2411051e0a380a5016e3c120a3cf11018a450a077c0ef22d23c6c054914c82873cbc8c180a922bd04fe7919155003e467209dc04f18a216cc5824129815245c2081c28927ae00f477d40ef81de44fc05b8f0281df031407740ad815a21fa076c129020603b2087caed021e013a09bc2dd05b627ea099d18922ca0ddc822412fa2b2463c0628f26825b0efc7b44121a1e644040628ef0823b43dc87f80a91de9045e78f80a922d9045677880a921e5043615b9356820f14cc01b8ce8820b453c8b580a91e3903be78780a51e3502b605680ef0c5e2f7a080c00503cd032602d83db01e6032207fc0c708a503d619e86fc81e74acc06740f183d627ea077c635015901060208b6281d30bac17489fa80eb0dec03a40cf86f6059a066c37b06ad032e1bd836681930dec1b2401f871a007a062c38b003d03061c4801e81730d4400f407380e6007a05bc385003d02d61c1801e81530e0400f40a786fe007a052c37d003d02861c7801e80f7133c03d40998712057a048c0510419023e01880c0811b12cc0474089a1720312040c1f5004501f6084946880ef4fcc0114071894e0f7a037c0170489010e0288a5517aa010c5fc405180a2000202bd307081e237a021c00109aa1b94091827100ae010ca0e8069026e18ac037803b27e6011c0de88e901c2100c02785cb013203bc79d406f824601da021c0570002135437280711506010c23588e9000a01bc56391ad007501c6091830d0e6e4724766816480df0004372821105ea1b9430f840501c204549d081f680af000426a86e500ae11ac47483ed080603840e5804f00e200ec9f9829d0c3e235c0374071894a000426a8123061a18fca4d862b16b21cbc623405780021b94091806900ae18ac3408071007601de0448473109901c614e819b038501be0218b6500de133c5a940438002010c11181bd00a311940e5404385ba06c4911819700761e1c3c491c90e724a24802847302ae03ec00081e9188d00365fe800d18de0b7c19a84cf189d00365fe8043001a0014589400d85b600343e3404397fa00ec16c800d008631c40288b6303620014a734051800201a431581b7189d010e01d8bfd00020c346bf91c90f0e024400281711626297c0828142801b00043708e9118e100260f2853b0412089c3b487670fda17ac1694005800a038c011800502120bf466a8023000a13ac02186250012008c002840302e20424352842700a216ac2dc802909320edc0068063803a0462028c1090046001417e805080870014011810905fa010c028c4fd243d010e011800500121adc202801f081e104c20e8337019252da020cb5916ce02945a04009804613e4002c00900e2045c011817102e6001427d877908ba1f1c05181d700a1001641780050086008c276800901ba042417e86a5081e02d408081fc800b002400280fb004605cc08b817100e205247fd8106800b0014312842a800b002406e8043004613b4031870b022e05c417e8041000a10ac31086b703f607f40d58077085d018ea3b810905fa1a9400e84130939010e0118009021213fc26980430106007c95394b280a3028c027803b094a2452021c023021213fc26982fd243e16fc0638779001203740b98071022e05c4a2887c7035607dc0e880a3009e00ec2528105290e1cec227813f1d9a0202002c0a900fa01fc021834103ee007c9538597016e074405385e9028e0012004c11700460424046801b061e018c004842b0fd2109c0d280c70d6e01440118109011a002421581730c4a06943f4811702e2039404d80a1017201b400f88cf0076041405140a18212023400481a50fd2023c08b801b061e018c02e811d292e1c9202ec79f205101460118173017a034c9cd81fb037604b2004c109011a023c011811700360c3c031805102e20bf40ed86ad0196002402e93df023a)))) (q (q (ReplayFast.packedGroup 6 0x2017c00109fa00ba065c10106a502e6274800081630f642ad8038815b000425585650e4646ec2f340ab800212a433840a982e20002045c4fb000101961d580d880c3165c004858e80b3414c34a902a80a7173400d40498382071c0249414807303cc065402f9e4e218c00f91a08057165c00492088047051c011401987fe12ac1d184ff01ba1224913401783a2225410b400da2b20034793400b8b2e4a54004c009002e002c2a191290032005c005800921c900662a180090016005c2a3828903ca00643a9876b0e9e17ac287858b0382427c0158589005e09e4113402f9a02080c1128323005e062427d90c8805f169488f401980324462015c5470012005c144800b0a86162c28781c1213e46648a890cf221245b400c81e500c21d3c56785eb015a466a011c11722a1006605581a6802f038c005858b0b12143c45a400f90ce218c006c0a922ed002e006800f0b164e8c287923d292e150c0178023005606fc2a385450b1214442968ee721a64054832803111b6110c094813d1a023f8c00582410172063a005c00b002e150c2a281190d9e0d141eb90dc801b162c2a285430a8e06fc058802b001e008c01793a3001a14b400c80392346413c85788db011622b40f180e11f0500e6011852d0b16150c2a381bf001e00bc9d1800d0162014c287923d003200c41ad87930f3617ac387896d0ac2022c46d90a900721b440c78ff71ef609040ae806e80333b6c7678f23007a236c04580191f1a1d72017c053004600ac05881bf0a8e16242968059005e3b7c00680e103ca00d475c405981aa008c0188059001e1f6c0298023005602c42a38589005e41a4805820900ca03843c98f51010e04aa06ac02b0b1200bc07a8023016206fc2a3852d01aa3b7a07ac547215a0166058802300620412029c02b001e4e1c2c48053005e3f22029c5890b1600ac007805900a602c43ed93870a8e14b401784f908e23e847d38f8f088a07940f98fd280b34e1c2a1802f1f9d014e011802b001e4e1c05881bf0a8e150c2968ebb01aa3b02011c589016200ac007802f270e04842a385430a5a457c8478fb903ca008c07088eb1ed2060c1dc8034805f0cf427e8188801f003c01584fd0046003c2c480f4801f162c2a18547016200ac0078053037e050c8a18f05211e00bc093874f01b617ac53d8fb880a7430408190be801f003402c800f0062162c054802b0162151c2a1852d0206350c029410389ee0002077c4f9000102e63ab924d00c9014e84b85af2305003e2c58059015202c40df85470a86162400790c5212616bc029874f0bd651ec8b99177249234043668203247645d202cc1bf0a8e016476a80b10a863c342d78757249a00f4032c52d0171016605881bf0a8e150c296806500b23b4c77380d5807a0352032c7930056151c296800d00ca00f41ad4065837e3b6400084f71dbd01662a381bf016201842f585a51dae080c6808edd007a02c40df85430a5a340406a8f2a805702c40df80090a8e150c2c582890206019402c802b001206fc3ed80ef057e3bea077c05906ba00ac00485430b16143c0778115026604f47fa41158012151c0df8103051202c4082c52d01a903be02c802b0a8e00240df82890162150c2a28f171e363b240f28243001a064202cc547001206fc08182890162150c2c585890a2614b48a280591e2e03560938757249a02e6006835a80b301cc8649189024e1d3c2f5947b23161d947df805912da09c42b0918d25a604ba039d1451e2602a48b0402b8056151c0048289016206fc081858b0a86019603281270e9e17ac039406580ca4522039c0b1037e00242c580b90b12162c00481bf016201cc08a947b01aa340410181b3035e158413880ef0209045685e80a9218503be289947b01aa340496982030b4a45b206ac14f229502e677d8f071dc602e4056c5a504063402015c4210fb6151c00481bf02060a2405885430b16162401583b9292e236c402852d01aa079405640d5a5361d5c926835b1df642f481981f3229d00ae2c5802b01aa002470b800d009d03562c585110a1e0352058c1bf0012162c08a90f11ba244047778dd301621f6c80e813d1fca108407781bf0b160454004910121e2151477780b10fb6407409e8fe50a86143c1e8815d292e48f403782990d9e05d208ac11d037e162c08a85890a8a143c91e910f09fa008c37e829902de01bc215411d8a8a162c2c485110a1e0474a4b923d11b6110c0948d01025a13dc01183d6825b14442c4858b0a8a0474287923d0252340446d94970fc213e40cc91128253525c221844111b64e1c094821b080e492401183210db21bf414c816f00de4c9208ec4f9037e162c2c4811d004603d208ac11521f504a627b821b0a02236c03440ef8a22143c8808eef015243e406ad497247a53249e040b981723c1c771906f1e3102e6054814f28f6430a058ceef015243e2056c02301ea4662032d16501523c5a007c1291e45003602680010a8615142c48573001a0a3c01d800f02a602b436780b10946019444e8c5c815b2ff45ff84a300cb18042c0400f851e00ec2c48573025a003c5fe8bf902aa3002007c001060e21240b880a2801b056c000858b017206fc00485470a8615142c485730a1e144c077812d0cca0034056810501160f04902821b001e035427b8f7c801b00040a98065001a) (q (ReplayFast.packedGroup 6 0x415400480ae804f408c7688031018a0fb400d8337225e4f7c80588390a823cf40698f8f02621c7c90e8026808b0214094815e803300640b74041a8b60c1c68d403f877202c201ec2eb17fd00b60058121022e0572013cce9007a00c476f4017821601aa008c00b029d0026008856500c204ac00b8011000a4dac01380090aca04240058139005a02142f192070bd2137416280eb075d00b60058011000a4dac00b80270aca00b4030817b2862012c07280a928fd009e2b2812f004d00b609781bf004f490403e82a6802f009c00585650022018400b812902720214084932b03820e9c2f1836d0696137200bc00526d63aac2b2801100c200140958017058e151c77081ad0092017200bc0a9002d009e005800526d6037401340178aca0044030812b002e00b404191ee805b002c09c801103824caa00bc00526d6002c013804500c602ea008c01700224dac0a44017825a003404e804d0022174401680a9002e06a403981a2802f00fc2688016807f31cc09b806912ba1aca016c5d1021e2ffc05480e9121a05440b040118aca0044057812d001a1634093803f005a01fc7a080ab0a0500b6096800d0016159400880af007e052c093812d001a02742c6800b0aca3d04212816500a60a7c06187dd03aa00b408885e8807f04b40068565002202bc04e85870016123c063840f0826104433e8695007e0754044809101a6026c049806d224e17a4291804100b2013c1dd90248127123c00584130112052a048c00b01ca012c0a5408981ba035c049407389a22292034c4a709462912032c1270256045202bcf050142456a020c12502462f5201ad04701824132017c179207d00b60428129022900660458019011600b405280c122fd00660ad8019232500b60ad9143016a456a013c0ed009d0066053916c802f04dc4124015809a2ffc087857a801b006400b800b001a035c83080148033002c00d80170cc6002c00d801701ae3f140608fb4802f0034005801902de019c0178017004e05fc04385090eb6467c0609156804f03740064019801a4184006802f002e002c0b8801922720f6c2b190030c6500660058171001a00d4013802f014a006401685a0806b00bc05e85690aca086c7d2833916a500be006800b006a463c01781ff224d00d600b800b001a05bc84f800b017a4404104856d0436462c2868a83224e06e41c9402f80161a54893400d8016006c0398569001a002c00d949700e5005e00590c9217e03048688017217e03148308ee4805b15040f18034802f42fc00b80a52189005e00590c8802b3ed47dd80a51f7d003e09b8328801b053c9d2813c801703bc08e8181002e003400785d101c2046408e83ed06ba1c1485195070eb6021400a81050152040c84480410bd20244005813f057a00bca3b802d08961b62020c00f023204743ad80152112040c054810521460214a83876506ba005c00685d1009a03841f6810d028247dc01780290896232a017c04f034604ec1d884cf07ce1eb439c81dd01f605d200bc00f0232047405b80cb268e48dc1908069002e4dac2e5810906c20aec077802f0eca085a00bc11d0232003c0659347246e0c8400280af002e015a017c0e300c90036071810501de0474017800d009a2fdc08c804f0762003c2e883ed02d62d040548a2f01b6133c070811d06ba15b404883e7021a48dc3d691f70e721cf4576402f809a003c05480e301de0474005806521461d6c54981c502ea04f4131806e801f0104007802f00af04740778056805f047484f80ef005d0106077804080af038c06c40418082041406d81e08083036c10d8a830436003c08c804f023a010402b92a716b2044c0e280a92742282c01d81250b91015e2b78b53009a2d04042836f081e054c08d816501f6015c5b384cd0e85015e28c850f029a48d2020c00f0ae2086c5a981190196013c070811d00822d6407c8230808318ac5a9804d0a32143c326865d07ea2d8c0448b67099a1b2c2fe813c801f013408e800f0ace03bc08280f301b6056410d81830b063e9402b80408307086c7d28a82801f0474030868101de041407980e3001e015ca4b405d868201720c0c10501c6003a0bcd037014a411a0bbc0610aca086c0ac81e1008105ce0a7923e816f05e40bb8105011602dc34a8172816f05e405b8176806b0ef401a417f9ece03047bc417982f20414045801b0196427a0bcc569274a04f4a4b4177820a022c0b740b781960182039c073016e3bf40528f08816f01cc05b80c5227105d6207816482e7448489380a5223505c687d9101014a43ca0b7c16f228a44e405a915282df05bc8b080a7230d05be05280c122dd006614480a52125000600c800082cf21dc00040f181e20002007c00f000105260a480008297052c00040ff81fe00020b2d07b0001058e0f4800082bf1a1400040c7818e00020aec8e9000102460488000813b027400040df81be0002008c011000101a6034800082b716b400041598fd600020abc1eb0001055633d800082a72014000414f839e00020a1c3c9000104f6367800082731c2c0004133a62a0002097c8c7000104b62358000825711a4000412988c60002093c4a90001048626a8000823b101400041198806000208bc6e50001045627f8000820b13f4000410389e60002080c4f1000103d6276800081e713ac00040d58956) (ReplayFast.packedGroup 5 0x13418f88371a6a074c453816c8027000402780a916122c5c078808116290036003800b0106085414780e5161202f4094879f008100260038009025202144144009860e0b747c986c52392206c23b800880030034026800117fe004c003812b041d004e006804d015228ba006c013001a16ac0548007000200640e489f2803302a4530804d014604f42fe86af017d004e00080190026022c09086a705ba00342d580290016122c1838d112542317c3c3813d1c56472462885490b3e05a41fa811b02a5006600c82dd000e002c095848b1a22317a00cc007008a013437a81c9000e04a4003820f158d004e00381210256057a000c00d000e002c095808d04420a8c00080dd0d6e0bc2006c00702560032008c0a9149500360058007012e037400d82a302660e8406a91bb0152059c916868724820c5c30985f504de01bc0a994308013472440d8013270616545b34007801a022c004400385ba00f2000c0030016031c008800300160004005918f0007002c003801900120e8c0058007232645447378e6d000604a403f80790106037408080b9026a3ddc00e80f700560f0424c83b928464662003c0dd0006007c0048129074601e406b81350046039c02d83db02fa456c7c08037077a021c0038025019d000e06b801f000600241d1800b01ba009c8c991511f863ddc017879b020d00be005919322124d1497590ce8057021c01b85330016442406687970f361cac387908b013e4f440ed9199280a0a22013c05f00460f6c0be915b1f0200dc1de80870192001c067811f004b142c01240239f963cd404c8fb8803f00241cc83a3001645b48a1917f0132007a00cc0d71f8500460b2814f24ed0006004801122b2006407f800301ba035c0008f7f028a0ef4611401f81ba3dc200cc009072a0e6c008c0dd231e45648d080991efd0026008800900ce002c0b94011801a04b400580090022006402680d7005605da004c00d01de0024011801f01424542011cf1f01823c12004c0231e3e051c01180091e51008e01380232325009e01380238012008a013c0c500ad000e001800b208d000e00190368013053ca4b400780b60022001c3ed000e000c01780011da200c40138397207e015401a807520aa1c742f590190b4a080c056402f800e0fb4062802f20c23b4201ac055007e000a003c007209a026479e400987b600e2003c0dd000d000e0048035001a037479e80030736026482640038012037479e80d71f1e000c81f403580120fb4024803520c200ba024c399074640fc826817d1f1e02640688f3c80133b440628031011e414c0138009000f3b448268007203100261cb903f0cd2))) (q (ReplayFast.packedGroup 4 0x28bc03b8a61009e01440048a630812134405f83c30021002600180a9009a28bc03b8a61025a021402887f514c5000e000804d000e00240018125099600340278bf7180212941d886a3062a1654a4d87450e9600ec39c878110461cf42048aed000a2ffc9dd933b17fa03ec093812b085100360008003024a002402680070016013c5fb81270256055409c8bfd17fe46d42ff803b15da011c5a0900500f61d1420480708007013400680130016001c0048bf9025204e40018bff00a22ff45fb8127081e01c401091b50e8a2bb401d9005008e2d02006c01302420024000804d000e002c5f38be9099e04a4028813917da2ffc8da8b7d001a055c3a2900525122ce45d8804711ca005407d80168027004c04580f500120004026804f17ee2fe460084a507620f8c39b873d15da001406f8bfe80270024026800b029e2fe2006c00700160192004c0090002013c183804d0152212401d80fd03ba03ec9508787239251b4006816318c2050c021400d80020c1c02788490076002407e873d25421e243c391c928da004c189809503ba03ec002821f0326013400682a5158d00360048001060e013c424803b01fa1cf495087890f0e4724a368013062602540ee80fb000a087c0d0947701660b740068ab9000a013400580190dea053a00cc23505ea) (q (ReplayFast.packedGroup 2 0x11c1a38a0a800b002400180a9009a028c53180070252021451783070016053c20786f5118200143c3800e8013000c054804d145e0c1c0968009007600b4531800d010a0f74a47400d8152000c0268a2f001200ec16c800c8013000c054804d145e01dc53082df001200366888a548013000400180a9009a) (ReplayFast.packedGroup 1 0x18001009a02a4003800b145e013c0048a5f014604a4002813914c2128c05f80330f0e1e2401d91c901e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37161 : (runProg 6 (evenMask 217) (s37161,get4 s37161 0) p37161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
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
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h20 h28 h44 h56 h64 h72 h76 h79 h80 h83 h88 h98 h103 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37161 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R Z7309 u28 28),(R u1 Z3 1)⟩,⟨(R Z1147 u88 88),Z5103,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u72 Z2069 72),(R (R Z5749 u56 56) u120 120),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2959,(R Z6510 u28 28),Z2959,Z2959⟩⟩,⟨⟨Z183,Z4314,(R Z7517 u28 28),Z183⟩,⟨(R Z1407 u83 83),(R Z5335 u20 20),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2315 109),Z5962,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3086,(R (R Z6650 u44 44) u64 64),Z3086,Z3086⟩⟩,⟨⟨Z465,(R (R Z4456 u56 56) u120 120),(R (R Z7660 u44 44) u88 88),Z465⟩,⟨Z1553,Z5479,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z6118 u83 83),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3318,(R Z6843 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4608 u56 56) u120 120),Z7789,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,Z5607,Z1822,Z1822⟩,⟨Z2662,Z6368,Z2662,Z2662⟩,⟨Z3595,(R Z7026 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3883,(R Z7341 u88 88),(R u65 Z30 65)⟩,⟨(R Z1200 u83 83),(R Z5130 u103 103),(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u106 Z2175 106),Z5787,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z2989 106),(R Z6548 u98 98),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4356 u56 56) u120 120),Z7543,(R u72 Z276 72)⟩,⟨(R Z1462 u76 76),(R Z5381 u20 20),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2333 45),Z6000,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6682,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4498 u56 56) u120 120),(R (R Z7698 u28 28) u44 44),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1594 93),Z5516,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2515 113),Z6152,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3353,(R Z6863 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z927,(R (R (R Z4636 u56 56) u103 103) u120 120),(R (R Z7822 u44 44) u64 64),Z927⟩,⟨Z1863,Z5638,Z1863,Z1863⟩,⟨(R u113 Z2714 113),(R Z6414 u83 83),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3645,(R Z7094 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4142,(R Z7370 u44 44),(R u65 Z63 65)⟩,⟨Z1307,Z5162,Z1307,Z1307⟩,⟨Z2217,(R (R Z5813 u56 56) u120 120),Z2217,Z2217⟩,⟨Z3026,Z6578,Z3026,Z3026⟩⟩,⟨⟨(R u15 Z315 15),Z4386,(R (R (R Z7596 u64 64) u83 83) u98 98),(R u15 Z315 15)⟩,⟨(R u93 Z1489 93),(R Z5410 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),Z6032,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3208,Z6743,Z3208,Z3208⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4537 u56 56) u120 120),(R Z7739 u98 98),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1659,(R (R Z5538 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u49 Z2532 49),Z6210,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,(R Z6947 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),Z4692,(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1943,(R (R Z5676 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2779,(R (R Z6446 u64 64) u83 83),Z2779,Z2779⟩,⟨Z3719,Z7148,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4254 u20 20),(R (R Z7494 u44 44) u83 83),(R u1 Z104 1)⟩,⟨Z1352,(R (R Z5188 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u106 Z2271 106),(R (R Z5859 u56 56) u120 120),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3047,Z6610,Z3047,Z3047⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4422,(R Z7630 u83 83),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1505 29),Z5440,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6074 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3293,(R Z6809 u83 83),Z3293,Z3293⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4576 u56 56) u120 120),(R Z7769 u44 44),(R u80 Z712 80)⟩,⟨Z1782,Z5580,Z1782,Z1782⟩,⟨(R u49 Z2590 49),(R Z6266 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3505,(R (R Z6991 u28 28) u64 64),Z3505,Z3505⟩⟩,⟨⟨Z1106,(R (R Z4720 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1993,Z5706,Z1993,Z1993⟩,⟨Z2831,(R Z6478 u88 88),Z2831,Z2831⟩,⟨Z3774,Z7207,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3861,Z7318,(R u1 Z18 1)⟩,⟨Z1154,Z5110,Z1154,Z1154⟩,⟨Z2083,(R Z5753 u103 103),Z2083,Z2083⟩,⟨Z2973,(R Z6518 u28 28),Z2973,Z2973⟩⟩,⟨⟨(R u1 Z201 1),Z4322,(R Z7523 u98 98),(R u1 Z201 1)⟩,⟨(R Z1411 u83 83),(R (R (R Z5348 u20 20) u56 56) u120 120),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u109 Z2319 109),Z5974,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3090,Z6658,Z3090,Z3090⟩⟩,⟨⟨Z476,Z4463,(R (R Z7666 u64 64) u88 88),Z476⟩,⟨(R u29 Z1557 29),(R (R Z5495 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2497 49),(R Z6126 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3325,(R Z6849 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z900,Z4615,(R Z7798 u44 44),Z900⟩,⟨Z1830,(R Z5617 u103 103),Z1830,Z1830⟩,⟨Z2669,Z6384,Z2669,Z2669⟩,⟨Z3615,(R Z7033 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z35,Z3938,(R (R Z7346 u28 28) u44 44),Z35⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5136,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u106 Z2185 106),(R Z5793 u103 103),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z2994,(R Z6556 u98 98),Z2994,Z2994⟩⟩,⟨⟨(R u72 Z285 72),Z4364,(R Z7547 u44 44),(R u72 Z285 72)⟩,⟨(R u29 Z1468 29),(R Z5387 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6008,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6692,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z522 12),Z4506,(R Z7707 u28 28),(R u12 Z522 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5521,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6166 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3373,(R Z6873 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z932,(R Z4643 u103 103),(R (R Z7829 u44 44) u64 64),Z932⟩,⟨(R Z1867 u98 98),Z5646,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2731,(R (R Z6422 u44 44) u83 83),Z2731,Z2731⟩,⟨Z3675,(R Z7110 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4156,(R Z7379 u44 44),(R u65 Z69 65)⟩,⟨(R Z1330 u28 28),(R Z5167 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2225,(R Z5826 u103 103),Z2225,Z2225⟩,⟨Z3031,Z6586,Z3031,Z3031⟩⟩,⟨⟨(R Z323 u8 8),Z4398,(R (R Z7605 u44 44) u83 83),(R Z323 u8 8)⟩,⟨(R u93 Z1493 93),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),Z6048,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3235 u64 64),Z6756,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4542,(R Z7743 u98 98),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5551 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),(R Z6244 u83 83),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3464,Z6951,Z3464,Z3464⟩⟩,⟨⟨(R Z1041 u88 88),Z4698,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1960,(R Z5682 u103 103),Z1960,Z1960⟩,⟨(R Z2783 u120 120),(R (R Z6454 u88 88) u98 98),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3741,(R (R Z7157 u44 44) u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4266 u20 20),(R (R Z7500 u64 64) u83 83),(R u65 Z125 65)⟩,⟨Z1356,Z5192,Z1356,Z1356⟩,⟨(R u106 Z2279 106),(R (R Z5865 u56 56) u120 120),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3051,Z6620,Z3051,Z3051⟩⟩,⟨⟨(R u1 Z408 1),Z4432,(R (R Z7638 u28 28) u88 88),(R u1 Z408 1)⟩,⟨(R u29 Z1509 29),Z5448,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2468 80),Z6082,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3300,(R (R Z6817 u64 64) u83 83),Z3300,Z3300⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4586,Z7773,(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1789,Z5585,Z1789,Z1789⟩,⟨(R u113 Z2604 113),Z6278,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3546,(R (R Z7000 u64 64) u98 98),Z3546,Z3546⟩⟩,⟨⟨Z1111,Z4731,Z1111,Z1111⟩,⟨Z1999,Z5719,Z1999,Z1999⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6486 u88 88),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3799,(R (R Z7241 u28 28) u44 44),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R Z7324 u83 83),(R u65 Z22 65)⟩,⟨Z1164,Z5114,Z1164,Z1164⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z5775 u56 56) u120 120),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2979,(R (R Z6532 u28 28) u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z239 65),Z4334,Z7531,(R u65 Z239 65)⟩,⟨Z1443,(R Z5364 u20 20),Z1443,Z1443⟩,⟨(R u109 Z2323 109),(R Z5984 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3094,Z6666,Z3094,Z3094⟩⟩,⟨⟨Z502,Z4468,(R Z7680 u88 88),Z502⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5501,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2507 113),Z6134,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3331,(R Z6855 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z908,Z4620,Z7803,Z908⟩,⟨Z1849,Z5622,Z1849,Z1849⟩,⟨(R Z2676 u120 120),(R Z6398 u64 64),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3620,(R Z7082 u83 83),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4126 u20 20),(R Z7353 u98 98),(R u1 Z39 1)⟩,⟨(R u29 Z1261 29),Z5145,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2189,(R (R Z5803 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3006,(R Z6564 u98 98),Z3006,Z3006⟩⟩,⟨⟨(R u72 Z289 72),Z4372,Z7559,(R u72 Z289 72)⟩,⟨(R u29 Z1476 29),(R (R Z5394 u20 20) u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6016,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3181 u64 64),(R Z6706 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z558,Z4516,(R Z7725 u28 28),Z558⟩,⟨(R u80 Z1638 80),Z5527,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2524 49),(R Z6190 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,(R Z6880 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z4678 u56 56) u120 120),Z7844,(R Z958 u20 20)⟩,⟨(R u45 Z1873 45),Z5654,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2752,(R Z6430 u83 83),Z2752,Z2752⟩,⟨Z3689,(R (R Z7127 u28 28) u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4175 u56 56) u120 120),Z7390,(R u1 Z90 1)⟩,⟨Z1343,(R Z5171 u103 103),Z1343,Z1343⟩,⟨Z2236,(R (R (R Z5833 u56 56) u103 103) u120 120),Z2236,Z2236⟩,⟨Z3035,Z6594,Z3035,Z3035⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4406 u56 56) u120 120),(R (R Z7612 u44 44) u83 83),(R u72 Z380 72)⟩,⟨(R u93 Z1497 93),Z5429,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6058 u28 28),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3246,(R Z6778 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z671,Z4551,(R (R Z7747 u64 64) u98 98),Z671⟩,⟨Z1725,(R Z5560 u103 103),Z1725,Z1725⟩,⟨(R u49 Z2576 49),(R Z6251 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3489,(R Z6958 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4710 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1973 u98 98),(R Z5686 u103 103),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2787,(R Z6462 u88 88),Z2787,Z2787⟩,⟨Z3760,(R Z7169 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z141,(R Z4280 u20 20),(R Z7504 u88 88),Z141⟩,⟨Z1360,(R Z5322 u20 20),Z1360,Z1360⟩,⟨(R Z2293 u76 76),(R (R Z5870 u56 56) u120 120),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R (R Z3076 u28 28) u44 44),(R Z6630 u44 44),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4440 u103 103),(R (R Z7644 u88 88) u98 98),(R u65 Z440 65)⟩,⟨(R u93 Z1529 93),Z5463,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2474 80),Z6090,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3309,(R (R Z6822 u44 44) u88 88),Z3309,Z3309⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4592 u103 103),(R Z7777 u44 44),(R u80 (R u72 Z818 72) 80)⟩,⟨(R Z1812 u103 103),Z5592,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2626 u83 83),(R Z6350 u83 83),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3566,(R Z7008 u64 64),Z3566,Z3566⟩⟩,⟨⟨Z1131,(R Z5083 u20 20),Z1131,Z1131⟩,⟨Z2032,Z5724,Z2032,Z2032⟩,⟨(R u49 Z2901 49),(R (R Z6494 u28 28) u98 98),(R u49 Z2901 49),(R u49 Z2901 49)⟩,⟨Z3816,Z7257,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3879,(R (R Z7331 u64 64) u83 83),(R u65 Z26 65)⟩,⟨(R (R Z1196 u83 83) u88 88),(R (R Z5123 u56 56) u120 120),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R u106 Z2165 106),Z5782,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2985,(R Z6540 u98 98),Z2985,Z2985⟩⟩,⟨⟨Z267,Z4346,(R Z7539 u44 44),Z267⟩,⟨Z1450,(R Z5376 u20 20),Z1450,Z1450⟩,⟨(R u109 Z2328 109),(R Z5992 u98 98),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3098,Z6674,Z3098,Z3098⟩⟩,⟨⟨(R Z506 u76 76),Z4490,(R (R Z7689 u28 28) u98 98),(R Z506 u76 76)⟩,⟨(R u93 Z1581 93),Z5506,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),(R Z6142 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3339,Z6859,Z3339,Z3339⟩⟩,⟨⟨Z923,(R Z4630 u103 103),(R Z7811 u64 64),Z923⟩,⟨Z1853,(R Z5627 u103 103),Z1853,Z1853⟩,⟨(R Z2680 u120 120),(R (R Z6406 u28 28) u83 83),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3639,Z7086,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4136,Z7362,(R u1 Z43 1)⟩,⟨(R u93 Z1287 93),Z5155,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2210 u44 44),Z5808,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3015,Z6570,Z3015,Z3015⟩⟩,⟨⟨Z293,Z4381,(R (R (R Z7571 u44 44) u83 83) u88 88),Z293⟩,⟨(R u93 Z1485 93),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2364 109),Z6024,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3198,(R Z6730 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R Z562 u76 76),Z4530,(R (R Z7734 u44 44) u98 98),(R Z562 u76 76)⟩,⟨Z1645,Z5533,Z1645,Z1645⟩,⟨(R u49 Z2528 49),Z6198,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,(R Z6925 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z1029,Z4687,(R Z7851 u64 64),Z1029⟩,⟨Z1924,(R (R Z5668 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2769,(R Z6438 u83 83),Z2769,Z2769⟩,⟨Z3697,(R (R Z7136 u64 64) u98 98),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4184,(R (R Z7490 u28 28) u83 83),(R u1 Z100 1)⟩,⟨Z1347,(R (R Z5183 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2240,(R (R Z5853 u56 56) u120 120),Z2240,Z2240⟩,⟨Z3043,(R Z6602 u44 44),Z3043,Z3043⟩⟩,⟨⟨(R u72 Z386 72),Z4414,(R (R (R Z7617 u44 44) u64 64) u83 83),(R u72 Z386 72)⟩,⟨(R u29 Z1501 29),Z5434,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6066,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3260,(R Z6799 u44 44),Z3260,Z3260⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z4560 u103 103),(R (R (R Z7753 u44 44) u64 64) u98 98),(R (R Z695 u13 13) u16 16)⟩,⟨(R Z1736 u42 42),(R (R Z5573 u56 56) u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2586 49),Z6258,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3496,(R (R Z6981 u64 64) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z4715 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1983,Z5701,Z1983,Z1983⟩,⟨Z2807,(R Z6470 u88 88),Z2807,Z2807⟩,⟨Z3765,(R Z7181 u44 44),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R (R Z4300 u20 20) u56 56) u120 120),(R (R Z7511 u64 64) u88 88),(R u72 Z174 72)⟩,⟨(R Z1381 u28 28),(R Z5330 u20 20),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2304 45),Z5954,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3080,(R Z6638 u44 44),Z3080,Z3080⟩⟩,⟨⟨Z455,Z4452,(R Z7652 u88 88),Z455⟩,⟨(R u93 Z1533 93),Z5471,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2479 80),(R Z6100 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3314 u120 120),(R Z6839 u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4602,Z7782,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1817 u103 103),Z5596,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6360 u28 28),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3578,(R Z7016 u44 44),Z3578,Z3578⟩⟩,⟨⟨(R Z1143 u88 88),Z5096,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z5739 u56 56) u120 120),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u113 Z2939 113),(R Z6502 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3830,(R (R Z7277 u44 44) u64 64),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3855,Z7311,(R u1 Z6 1)⟩,⟨Z1148,Z5106,Z1148,Z1148⟩,⟨(R u72 Z2071 72),Z5750,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2964,(R Z6512 u28 28),Z2964,Z2964⟩⟩,⟨⟨(R u72 Z186 72),Z4316,(R Z7520 u28 28),(R u72 Z186 72)⟩,⟨(R Z1408 u83 83),(R (R (R Z5336 u20 20) u56 56) u120 120),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2316 109),Z5964,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3087,(R (R Z6652 u44 44) u64 64),Z3087,Z3087⟩⟩,⟨⟨(R u12 Z470 12),Z4458,(R Z7661 u88 88),(R u12 Z470 12)⟩,⟨(R u29 Z1554 29),Z5480,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R Z6120 u83 83),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3319,(R Z6845 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4610,(R Z7790 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,Z5608,Z1824,Z1824⟩,⟨Z2663,(R Z6374 u44 44),Z2663,Z2663⟩,⟨Z3596,Z7028,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R (R Z7342 u64 64) u88 88),(R u65 Z31 65)⟩,⟨Z1203,Z5132,Z1203,Z1203⟩,⟨(R u106 Z2178 106),(R Z5790 u103 103),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2990,(R Z6550 u98 98),Z2990,Z2990⟩⟩,⟨⟨(R u72 Z277 72),Z4358,Z7544,(R u72 Z277 72)⟩,⟨(R Z1463 u76 76),(R Z5384 u20 20),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2337 45),(R Z6002 u44 44),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6684,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4499 u56 56) u120 120),(R Z7699 u28 28),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1606,(R (R Z5517 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z6154,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3357,(R Z6864 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z929,(R Z4639 u103 103),(R Z7824 u44 44),Z929⟩,⟨Z1864,(R (R Z5639 u56 56) u120 120),Z1864,Z1864⟩,⟨(R u113 Z2719 113),(R Z6416 u83 83),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3649,(R Z7099 u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4146,Z7371,(R u65 Z64 65)⟩,⟨Z1327,Z5163,Z1327,Z1327⟩,⟨Z2220,Z5816,Z2220,Z2220⟩,⟨Z3028,Z6580,Z3028,Z3028⟩⟩,⟨⟨Z316,Z4388,(R Z7597 u83 83),Z316⟩,⟨(R u93 Z1490 93),(R Z5411 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2385 45),Z6034,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3209,(R Z6747 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R Z4538 u56 56) u120 120),(R (R Z7740 u64 64) u98 98),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5541,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6214,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,(R Z6948 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R (R Z1037 u83 83) u88 88),(R (R Z4694 u56 56) u120 120),(R (R Z1037 u83 83) u88 88),(R (R Z1037 u83 83) u88 88)⟩,⟨Z1946,Z5677,Z1946,Z1946⟩,⟨Z2780,(R (R Z6448 u64 64) u83 83),Z2780,Z2780⟩,⟨Z3722,(R Z7151 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4258 u20 20),(R Z7495 u83 83),(R u65 Z115 65)⟩,⟨Z1353,(R (R Z5189 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2273,Z5860,Z2273,Z2273⟩,⟨Z3048,Z6612,Z3048,Z3048⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4424,(R (R Z7632 u64 64) u83 83),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1506 29),Z5441,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6076 u44 44),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3294,(R Z6810 u83 83),Z3294,Z3294⟩⟩,⟨⟨Z722,Z4578,Z7770,Z722⟩,⟨Z1783,(R (R Z5581 u56 56) u120 120),Z1783,Z1783⟩,⟨(R u49 Z2591 49),Z6270,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3506,(R Z6992 u98 98),Z3506,Z3506⟩⟩,⟨⟨Z1107,Z4722,Z1107,Z1107⟩,⟨Z1995,(R (R Z5713 u56 56) u120 120),Z1995,Z1995⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6480 u88 88),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3793,(R Z7222 u83 83),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R Z7319 u64 64),(R u65 Z19 65)⟩,⟨Z1155,(R (R Z5111 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u45 Z2096 45),(R (R Z5757 u56 56) u120 120),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u106 Z2975 106),(R Z6520 u28 28),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u65 Z221 65),Z4326,(R (R Z7524 u44 44) u98 98),(R u65 Z221 65)⟩,⟨(R Z1412 u83 83),(R Z5353 u20 20),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2320 109),(R Z5978 u83 83),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3091,Z6660,Z3091,Z3091⟩⟩,⟨⟨Z491,Z4464,(R (R Z7668 u44 44) u88 88),Z491⟩,⟨(R u29 Z1564 29),Z5496,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2498 49),(R Z6128 u28 28),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3326,Z6850,Z3326,Z3326⟩⟩,⟨⟨(R Z905 u20 20),Z4616,(R Z7799 u44 44),(R Z905 u20 20)⟩,⟨Z1831,Z5619,Z1831,Z1831⟩,⟨Z2670,Z6386,Z2670,Z2670⟩,⟨Z3616,Z7039,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3950,(R Z7348 u28 28),(R u1 Z36 1)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),Z5137,(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z5794 u103 103),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨Z2999,(R Z6558 u98 98),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z286 72),Z4366,(R Z7548 u44 44),(R u72 Z286 72)⟩,⟨(R u29 Z1469 29),(R Z5389 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2357 109),Z6010,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6694,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u15 Z524 15),Z4507,(R (R Z7711 u28 28) u64 64),(R u15 Z524 15)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5522,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),Z6180,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3375,Z6874,Z3375,Z3375⟩⟩,⟨⟨Z933,(R Z4647 u103 103),(R (R Z7832 u44 44) u64 64),Z933⟩,⟨(R Z1868 u98 98),(R (R Z5647 u56 56) u120 120),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2734,(R (R Z6424 u44 44) u83 83),Z2734,Z2734⟩,⟨Z3680,(R (R Z7111 u44 44) u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4159 u103 103),(R (R Z7382 u44 44) u64 64),(R Z87 u98 98)⟩,⟨(R Z1333 u28 28),(R (R (R Z5168 u56 56) u103 103) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2229,(R (R (R Z5828 u56 56) u103 103) u120 120),Z2229,Z2229⟩,⟨Z3032,Z6588,Z3032,Z3032⟩⟩,⟨⟨(R u72 Z329 72),Z4400,(R Z7607 u83 83),(R u72 Z329 72)⟩,⟨(R u93 Z1494 93),(R Z5417 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6050 u83 83),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3237,(R Z6766 u83 83),Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4546,(R Z7744 u98 98),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5554,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6246 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3465,(R Z6952 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z1042,Z4702,Z1042,Z1042⟩,⟨Z1966,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1966,Z1966⟩,⟨(R Z2784 u120 120),(R (R Z6456 u88 88) u98 98),(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3756,(R Z7162 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4274 u20 20),(R (R Z7501 u28 28) u88 88),(R u65 Z127 65)⟩,⟨Z1357,(R Z5313 u20 20),Z1357,Z1357⟩,⟨(R u106 Z2280 106),Z5867,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3052,Z6624,Z3052,Z3052⟩⟩,⟨⟨(R u1 Z414 1),Z4434,(R (R Z7641 u28 28) u88 88),(R u1 Z414 1)⟩,⟨(R u29 Z1510 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2470 80),Z6084,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3302,(R (R Z6819 u88 88) u98 98),Z3302,Z3302⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4588,Z7774,(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1791,Z5586,Z1791,Z1791⟩,⟨(R u113 Z2612 113),Z6286,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3547,Z7001,Z3547,Z3547⟩⟩,⟨⟨Z1114,Z4732,Z1114,Z1114⟩,⟨Z2001,(R (R Z5721 u56 56) u120 120),Z2001,Z2001⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6488 u88 88),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z3800,(R Z7244 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R (R Z7325 u44 44) u83 83),(R u65 Z23 65)⟩,⟨Z1165,Z5115,Z1165,Z1165⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5777,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u106 Z2982 106),(R Z6534 u98 98),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z244,Z4336,(R Z7532 u44 44),Z244⟩,⟨Z1444,(R (R (R Z5369 u20 20) u56 56) u120 120),Z1444,Z1444⟩,⟨(R u109 Z2324 109),(R Z5986 u28 28),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3095,Z6668,Z3095,Z3095⟩⟩,⟨⟨(R u106 Z503 106),Z4470,(R (R Z7684 u64 64) u88 88),(R u106 Z503 106)⟩,⟨(R u29 Z1568 29),(R (R Z5503 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z6136,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3333,(R Z6856 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z920,(R Z4626 u103 103),(R Z7807 u64 64),Z920⟩,⟨Z1850,Z5623,Z1850,Z1850⟩,⟨(R Z2677 u120 120),(R Z6400 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3632,(R Z7083 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4130,(R Z7354 u98 98),(R u1 Z40 1)⟩,⟨Z1278,Z5147,Z1278,Z1278⟩,⟨Z2203,Z5804,Z2203,Z2203⟩,⟨Z3007,(R (R Z6566 u64 64) u98 98),Z3007,Z3007⟩⟩,⟨⟨Z290,Z4374,(R Z7566 u64 64),Z290⟩,⟨(R u29 Z1477 29),(R (R Z5395 u20 20) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6018,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3182 u64 64),(R Z6708 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4518,(R (R Z7726 u28 28) u64 64),(R (R Z559 u76 76) u79 79)⟩,⟨Z1639,(R (R Z5528 u56 56) u120 120),Z1639,Z1639⟩,⟨(R u49 Z2525 49),(R Z6192 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3433,Z6887,Z3433,Z3433⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4679 u56 56) u120 120),Z7846,(R Z959 u20 20)⟩,⟨(R u109 Z1905 109),(R Z5655 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,(R Z6432 u83 83),Z2754,Z2754⟩,⟨Z3690,(R Z7129 u98 98),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4176 u56 56) u120 120),(R Z7391 u64 64),(R u1 Z91 1)⟩,⟨Z1344,Z5178,Z1344,Z1344⟩,⟨Z2237,(R (R (R Z5834 u56 56) u103 103) u120 120),Z2237,Z2237⟩,⟨Z3037,Z6596,Z3037,Z3037⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4407 u56 56) u120 120),(R (R Z7613 u44 44) u83 83),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1498 93),Z5430,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2409 109),(R Z6060 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3254,(R Z6793 u83 83),Z3254,Z3254⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4552,(R (R Z7748 u44 44) u98 98),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1733 u42 42),(R (R (R Z5562 u56 56) u103 103) u120 120),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2577 49),(R Z6252 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3491,(R Z6974 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4711 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1974,Z5693,Z1974,Z1974⟩,⟨Z2801,(R Z6464 u88 88),Z2801,Z2801⟩,⟨Z3762,(R Z7172 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4294 u20 20),(R (R Z7505 u44 44) u88 88),(R u12 Z150 12)⟩,⟨Z1375,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1375,Z1375⟩,⟨(R u45 Z2297 45),(R (R Z5871 u56 56) u120 120),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),(R Z6632 u44 44),(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4446,(R (R (R Z7645 u44 44) u88 88) u98 98),(R u65 Z441 65)⟩,⟨(R u93 Z1530 93),Z5464,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2476 80),Z6092,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3311 u120 120),(R Z6823 u88 88),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4598,(R Z7778 u44 44),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1813 u103 103),Z5593,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2628,(R Z6352 u83 83),Z2628,Z2628⟩,⟨Z3572,(R Z7009 u44 44),Z3572,Z3572⟩⟩,⟨⟨Z1139,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1139,Z1139⟩,⟨Z2035,(R Z5726 u103 103),Z2035,Z2035⟩,⟨(R u49 Z2907 49),(R (R Z6496 u28 28) u98 98),(R u49 Z2907 49),(R u49 Z2907 49)⟩,⟨Z3818,(R Z7265 u44 44),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R (R Z7332 u28 28) u88 88),(R u65 Z27 65)⟩,⟨(R (R Z1197 u83 83) u88 88),Z5124,(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R u106 Z2166 106),(R (R Z5783 u56 56) u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u106 Z2986 106),(R (R Z6542 u44 44) u98 98),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R Z268 u8 8),Z4350,Z7540,(R Z268 u8 8)⟩,⟨Z1452,(R Z5377 u20 20),Z1452,Z1452⟩,⟨Z2329,Z5994,Z2329,Z2329⟩,⟨Z3101,Z6676,Z3101,Z3101⟩⟩,⟨⟨Z512,Z4492,(R (R (R Z7690 u28 28) u44 44) u98 98),Z512⟩,⟨(R u93 Z1583 93),Z5508,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z6146,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3341,Z6860,Z3341,Z3341⟩⟩,⟨⟨Z924,(R Z4631 u103 103),(R Z7814 u64 64),Z924⟩,⟨Z1854,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R (R Z6408 u28 28) u83 83),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3641,Z7087,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4138,(R Z7363 u44 44),(R u1 Z44 1)⟩,⟨(R u93 Z1292 93),(R Z5157 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2211 u44 44),Z5810,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3018,Z6572,Z3018,Z3018⟩⟩,⟨⟨Z298,Z4382,(R (R (R Z7577 u64 64) u83 83) u88 88),Z298⟩,⟨(R u93 Z1486 93),(R Z5406 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2365 109),(R Z6026 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3205,Z6734,Z3205,Z3205⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4531,(R Z7735 u98 98),(R (R Z563 u76 76) u79 79)⟩,⟨(R u80 Z1648 80),(R Z5534 u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2529 49),Z6200,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3454,Z6927,Z3454,Z3454⟩⟩,⟨⟨Z1030,Z4688,Z1030,Z1030⟩,⟨Z1936,(R Z5672 u103 103),Z1936,Z1936⟩,⟨Z2770,(R Z6440 u83 83),Z2770,Z2770⟩,⟨Z3704,(R Z7138 u44 44),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4186,(R (R Z7491 u83 83) u98 98),(R u1 Z101 1)⟩,⟨Z1348,Z5184,Z1348,Z1348⟩,⟨Z2241,Z5856,Z2241,Z2241⟩,⟨Z3044,(R Z6604 u44 44),Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4416,(R Z7625 u83 83),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1502 29),(R Z5435 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z6068,Z2435,Z2435⟩,⟨Z3261,Z6801,Z3261,Z3261⟩⟩,⟨⟨(R Z696 u13 13),Z4568,(R (R Z7758 u64 64) u98 98),(R Z696 u13 13)⟩,⟨(R Z1737 u42 42),Z5574,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2587 49),Z6260,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3498,(R (R Z6982 u28 28) u98 98),Z3498,Z3498⟩⟩,⟨⟨Z1095,(R (R Z4716 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1984,(R (R Z5702 u56 56) u120 120),Z1984,Z1984⟩,⟨(R Z2809 u56 56),(R Z6472 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3767,(R Z7202 u83 83),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z177,(R Z4302 u20 20),(R (R Z7512 u28 28) u98 98),Z177⟩,⟨(R Z1383 u28 28),(R Z5331 u20 20),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5956,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3082,(R Z6640 u44 44),Z3082,Z3082⟩⟩,⟨⟨Z459,(R (R Z4453 u56 56) u120 120),(R (R Z7653 u44 44) u88 88),Z459⟩,⟨(R u93 Z1534 93),Z5475,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2480 80),Z6106,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3315 u120 120),(R Z6840 u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4604,Z7783,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1818,Z5597,Z1818,Z1818⟩,⟨(R Z2652 u20 20),(R Z6362 u98 98),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3589,(R Z7017 u44 44),Z3589,Z3589⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z5098 u56 56) u120 120),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5743 u56 56) u120 120),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z2942,(R Z6504 u28 28),Z2942,Z2942⟩,⟨Z3847,Z7285,Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3857,Z7312,(R u1 Z8 1)⟩,⟨Z1149,(R Z5107 u103 103),Z1149,Z1149⟩,⟨(R u72 Z2074 72),Z5751,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R Z2970 u42 42),(R Z6514 u28 28),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R Z191 u76 76),Z4318,(R (R Z7521 u28 28) u64 64),(R Z191 u76 76)⟩,⟨Z1409,(R Z5339 u20 20),Z1409,Z1409⟩,⟨(R u109 Z2317 109),Z5966,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3088,Z6654,Z3088,Z3088⟩⟩,⟨⟨(R u12 Z471 12),Z4460,(R Z7662 u88 88),(R u12 Z471 12)⟩,⟨(R u29 Z1555 29),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2494 49),(R Z6122 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3320,(R (R Z6847 u64 64) u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4612,(R Z7793 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,(R (R Z5613 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2664,Z6378,Z2664,Z2664⟩,⟨Z3613,Z7029,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R (R Z7343 u28 28) u98 98),(R u65 Z32 65)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5133,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u106 (R Z2183 u98 98) 106),(R Z5791 u103 103),(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R u106 Z2991 106),(R Z6552 u98 98),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z282,Z4362,(R Z7545 u64 64),Z282⟩,⟨(R Z1464 u76 76),(R Z5385 u20 20),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2338 45),(R Z6004 u44 44),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6688 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4500 u56 56) u120 120),(R (R Z7704 u28 28) u64 64),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5519,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2517 113),Z6156,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3359,(R Z6867 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z930,(R Z4640 u103 103),(R Z7825 u44 44),Z930⟩,⟨(R Z1865 u98 98),(R (R Z5643 u56 56) u120 120),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2720 113),(R Z6418 u83 83),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3651,(R (R Z7100 u44 44) u83 83),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4152,Z7372,(R u65 Z66 65)⟩,⟨(R Z1328 u28 28),Z5164,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2223,(R Z5823 u103 103),Z2223,Z2223⟩,⟨Z3029,Z6582,Z3029,Z3029⟩⟩,⟨⟨(R u15 Z318 15),(R Z4390 u103 103),(R (R Z7598 u44 44) u83 83),(R u15 Z318 15)⟩,⟨(R u93 Z1491 93),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6038,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3211,(R Z6754 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R (R Z4539 u56 56) u120 120),(R (R Z7741 u44 44) u98 98),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5543 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z6218,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,(R Z6949 u98 98),Z3462,Z3462⟩⟩,⟨⟨(R (R Z1038 u83 83) u88 88),(R (R Z4695 u56 56) u120 120),(R (R Z1038 u83 83) u88 88),(R (R Z1038 u83 83) u88 88)⟩,⟨Z1948,Z5678,Z1948,Z1948⟩,⟨(R Z2781 u120 120),(R (R Z6450 u28 28) u88 88),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3733,(R Z7152 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4260 u20 20),(R Z7496 u83 83),(R u65 Z116 65)⟩,⟨Z1354,Z5190,Z1354,Z1354⟩,⟨Z2274,(R (R Z5863 u56 56) u120 120),Z2274,Z2274⟩,⟨Z3049,Z6614,Z3049,Z3049⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4426,(R (R Z7635 u28 28) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u29 Z1507 29),Z5445,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6078,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3296,(R (R Z6811 u44 44) u83 83),Z3296,Z3296⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4580,Z7771,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1787,(R (R Z5582 u56 56) u120 120),Z1787,Z1787⟩,⟨(R u113 Z2602 113),Z6272,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3527,(R Z6993 u98 98),Z3527,Z3527⟩⟩,⟨⟨Z1108,Z4726,Z1108,Z1108⟩,⟨Z1996,Z5716,Z1996,Z1996⟩,⟨(R Z2835 u120 120),(R Z6482 u88 88),(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3794,(R Z7230 u88 88),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R (R Z7321 u28 28) u83 83),(R u65 Z20 65)⟩,⟨Z1158,Z5112,Z1158,Z1158⟩,⟨(R Z2107 u42 42),(R (R (R Z5764 u56 56) u103 103) u120 120),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2976,(R Z6524 u28 28),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z227 65),Z4328,(R Z7525 u98 98),(R u65 Z227 65)⟩,⟨Z1440,(R (R (R Z5359 u20 20) u56 56) u120 120),Z1440,Z1440⟩,⟨(R u109 Z2321 109),(R Z5980 u83 83),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3092,Z6662,Z3092,Z3092⟩⟩,⟨⟨(R u106 Z492 106),Z4466,(R (R Z7669 u44 44) u88 88),(R u106 Z492 106)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5497,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2505 49),(R Z6130 u98 98),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3327,Z6851,Z3327,Z3327⟩⟩,⟨⟨(R Z906 u20 20),Z4618,(R Z7801 u44 44),(R Z906 u20 20)⟩,⟨Z1834,Z5620,Z1834,Z1834⟩,⟨Z2674,Z6388,Z2674,Z2674⟩,⟨Z3618,Z7054,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3958 u56 56) u120 120),(R Z7351 u28 28),(R u1 Z37 1)⟩,⟨Z1254,Z5139,Z1254,Z1254⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5795 u103 103),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z3000,(R Z6560 u98 98),Z3000,Z3000⟩⟩,⟨⟨(R u72 Z287 72),Z4368,(R (R Z7551 u44 44) u64 64),(R u72 Z287 72)⟩,⟨(R u29 Z1472 29),(R (R Z5391 u20 20) u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),Z6012,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,Z6696,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z531 15),Z4510,(R (R Z7714 u28 28) u44 44),(R u15 Z531 15)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5524 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2522,(R Z6182 u83 83),Z2522,Z2522⟩,⟨Z3384,Z6876,Z3384,Z3384⟩⟩,⟨⟨Z934,(R Z4648 u103 103),Z7835,Z934⟩,⟨(R Z1870 u98 98),(R (R Z5648 u56 56) u120 120),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2742,(R Z6426 u83 83),Z2742,Z2742⟩,⟨Z3682,(R (R Z7117 u64 64) u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z88,Z4166,(R Z7387 u64 64),Z88⟩,⟨Z1335,(R Z5169 u103 103),Z1335,Z1335⟩,⟨Z2232,(R Z5831 u103 103),Z2232,Z2232⟩,⟨Z3033,Z6590,Z3033,Z3033⟩⟩,⟨⟨(R u72 Z332 72),Z4402,(R Z7608 u83 83),(R u72 Z332 72)⟩,⟨(R u93 Z1495 93),(R Z5423 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2396 45),(R Z6054 u88 88),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3242,Z6770,Z3242,Z3242⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4547,(R Z7745 u98 98),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5555 u56 56) u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),(R Z6248 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,Z6953,Z3467,Z3467⟩⟩,⟨⟨(R u29 Z1044 29),Z4706,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1971 u98 98),(R Z5684 u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2785,(R Z6458 u88 88),Z2785,Z2785⟩,⟨Z3758,Z7165,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4276 u20 20),(R (R Z7502 u88 88) u98 98),(R u65 Z129 65)⟩,⟨Z1358,(R Z5318 u20 20),Z1358,Z1358⟩,⟨(R u106 Z2282 106),Z5868,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3054,(R Z6626 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u1 Z415 1),Z4435,(R (R (R Z7642 u28 28) u64 64) u88 88),(R u1 Z415 1)⟩,⟨(R u93 Z1527 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2471 80),Z6086,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3303,(R Z6820 u88 88),Z3303,Z3303⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4590 u103 103),(R Z7775 u64 64),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1800,Z5589,Z1800,Z1800⟩,⟨(R u113 Z2613 113),Z6288,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3559,(R Z7002 u44 44),Z3559,Z3559⟩⟩,⟨⟨Z1119,(R Z5074 u20 20),Z1119,Z1119⟩,⟨Z2030,Z5722,Z2030,Z2030⟩,⟨(R Z2839 u103 103),(R (R Z6490 u64 64) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3811,(R Z7248 u98 98),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,(R Z7327 u83 83),(R u65 Z24 65)⟩,⟨Z1167,Z5118,Z1167,Z1167⟩,⟨(R u109 Z2121 109),Z5778,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2983,(R Z6536 u98 98),Z2983,Z2983⟩⟩,⟨⟨Z247,(R Z4338 u103 103),Z7533,Z247⟩,⟨Z1446,(R Z5373 u20 20),Z1446,Z1446⟩,⟨(R u109 Z2325 109),(R Z5988 u28 28),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3096,(R Z6670 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u106 Z504 106),Z4472,(R Z7685 u88 88),(R u106 Z504 106)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5504 u56 56) u120 120),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2509 113),Z6138,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3335,Z6857,Z3335,Z3335⟩⟩,⟨⟨Z921,(R Z4627 u103 103),Z7808,Z921⟩,⟨Z1851,Z5624,Z1851,Z1851⟩,⟨Z2678,(R (R Z6402 u83 83) u88 88),Z2678,Z2678⟩,⟨Z3633,(R Z7084 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4132,(R Z7356 u98 98),(R u1 Z41 1)⟩,⟨(R u93 Z1281 93),Z5148,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2205,Z5805,Z2205,Z2205⟩,⟨Z3009,(R (R Z6567 u64 64) u98 98),Z3009,Z3009⟩⟩,⟨⟨Z291,Z4378,(R (R (R Z7567 u28 28) u83 83) u88 88),Z291⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5396 u20 20) u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6020,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3183,(R Z6712 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4519,(R (R Z7732 u28 28) u64 64),(R (R Z560 u76 76) u79 79)⟩,⟨(R u80 Z1642 80),Z5530,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2526 49),(R Z6194 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,(R Z6900 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4680 u56 56) u120 120),(R Z7848 u64 64),(R Z960 u20 20)⟩,⟨(R u109 Z1906 109),(R (R Z5659 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2757 u56 56),(R Z6434 u83 83),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3691,(R (R Z7130 u44 44) u98 98),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4178,(R Z7394 u64 64),(R u1 Z92 1)⟩,⟨Z1345,(R (R Z5179 u56 56) u120 120),Z1345,Z1345⟩,⟨Z2238,(R Z5835 u103 103),Z2238,Z2238⟩,⟨Z3038,(R Z6598 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4408 u56 56) u120 120),(R (R Z7614 u44 44) u83 83),(R u72 Z383 72)⟩,⟨(R u93 Z1499 93),Z5431,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2411 109),(R Z6062 u98 98),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3258,Z6797,Z3258,Z3258⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4556,(R (R Z7749 u44 44) u98 98),(R (R Z693 u13 13) u16 16)⟩,⟨(R Z1734 u42 42),(R Z5565 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2578 49),(R Z6254 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3493,(R (R Z6975 u44 44) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z4712 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1975 u98 98),(R (R Z5694 u56 56) u120 120),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2802,(R (R Z6466 u44 44) u88 88),Z2802,Z2802⟩,⟨Z3763,Z7174,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4296 u20 20),(R Z7506 u88 88),(R (R Z164 u8 8) u20 20)⟩,⟨Z1376,(R Z5325 u20 20),Z1376,Z1376⟩,⟨(R u45 Z2298 45),(R Z5915 u98 98),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R Z6634 u44 44),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4447,(R (R Z7646 u88 88) u98 98),(R u65 Z446 65)⟩,⟨(R u93 Z1531 93),(R Z5465 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2477 80),Z6094,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3312 u120 120),(R (R Z6828 u64 64) u88 88),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4599,(R Z7780 u44 44),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R Z1814 u103 103),(R (R Z5594 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2649 u56 56),(R Z6354 u88 88),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3574,Z7010,Z3574,Z3574⟩⟩,⟨⟨Z1140,Z5090,Z1140,Z1140⟩,⟨Z2041,(R Z5727 u103 103),Z2041,Z2041⟩,⟨(R u113 Z2921 113),(R Z6498 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3821,Z7267,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R Z7335 u88 88),(R u65 Z28 65)⟩,⟨(R Z1198 u88 88),Z5125,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2172 106),(R (R Z5784 u56 56) u120 120),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2987,(R (R Z6544 u44 44) u98 98),Z2987,Z2987⟩⟩,⟨⟨(R Z269 u8 8),Z4352,Z7541,(R Z269 u8 8)⟩,⟨Z1454,(R (R (R Z5378 u20 20) u56 56) u120 120),Z1454,Z1454⟩,⟨(R u45 Z2331 45),Z5996,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3104,Z6678,Z3104,Z3104⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4494,(R (R Z7692 u28 28) u98 98),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1590 93),Z5512,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z6148,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3351,Z6861,Z3351,Z3351⟩⟩,⟨⟨Z925,(R Z4632 u103 103),(R Z7818 u44 44),Z925⟩,⟨Z1861,(R Z5630 u103 103),Z1861,Z1861⟩,⟨(R u113 Z2708 113),(R (R Z6410 u83 83) u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3642,(R Z7088 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4140,Z7364,(R u1 Z45 1)⟩,⟨(R u93 Z1293 93),Z5159,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2212 u44 44),(R (R Z5811 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3023,(R Z6574 u44 44),Z3023,Z3023⟩⟩,⟨⟨Z300,Z4383,(R (R Z7589 u83 83) u98 98),Z300⟩,⟨(R u93 Z1487 93),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R Z6028 u64 64),Z2382,Z2382⟩,⟨Z3206,Z6740,Z3206,Z3206⟩⟩,⟨⟨(R u12 Z567 12),Z4534,(R Z7736 u98 98),(R u12 Z567 12)⟩,⟨(R u80 Z1651 80),Z5536,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2530 49),Z6202,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3455,(R Z6931 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z1031,Z4690,Z1031,Z1031⟩,⟨Z1937,Z5674,Z1937,Z1937⟩,⟨Z2777,(R Z6442 u83 83),Z2777,Z2777⟩,⟨Z3706,Z7139,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4187,(R Z7492 u83 83),(R u1 Z102 1)⟩,⟨Z1349,Z5186,Z1349,Z1349⟩,⟨(R u106 Z2269 106),(R (R Z5857 u56 56) u120 120),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3045,Z6606,Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4418,(R (R Z7626 u64 64) u83 83),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1503 29),Z5437,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6070,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3263,Z6802,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z708 80),Z4572,(R Z7761 u98 98),(R u80 Z708 80)⟩,⟨Z1765,Z5575,Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z6262,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3500,(R Z6984 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z1096,(R (R Z4718 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1986,(R (R Z5703 u56 56) u120 120),Z1986,Z1986⟩,⟨(R Z2810 u56 56),(R Z6474 u88 88),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3771,(R Z7203 u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4306 u20 20),(R Z7513 u28 28),(R u72 Z179 72)⟩,⟨Z1396,(R (R Z5332 u20 20) u103 103),Z1396,Z1396⟩,⟨(R u109 Z2313 109),Z5958,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3083,(R Z6644 u44 44),Z3083,Z3083⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4454 u56 56) u120 120),(R Z7654 u88 88),(R u12 Z460 12)⟩,⟨(R u93 Z1535 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2481 80),Z6108,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3316 u120 120),(R (R Z6841 u44 44) u98 98),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4606 u56 56) u120 120),Z7785,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1819,Z5599,Z1819,Z1819⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z6364 u98 98),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3591,(R Z7020 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R Z1145 u88 88),Z5100,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5747 u56 56) u120 120),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2946,(R (R Z6506 u28 28) u44 44),Z2946,Z2946⟩,⟨Z3848,(R Z7307 u83 83),Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3860,(R Z7313 u44 44),(R u1 Z11 1)⟩,⟨Z1151,Z5109,Z1151,Z1151⟩,⟨(R (R Z2077 u103 103) u120 120),Z5752,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2971 u42 42),(R Z6516 u28 28),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨(R u1 Z195 1),Z4320,(R Z7522 u98 98),(R u1 Z195 1)⟩,⟨(R Z1410 u83 83),(R Z5343 u20 20),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2318 109),Z5968,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3089,Z6656,Z3089,Z3089⟩⟩,⟨⟨(R u12 Z473 12),Z4462,(R Z7663 u88 88),(R u12 Z473 12)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5485 u103 103),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2495 49),(R Z6124 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3321,Z6848,Z3321,Z3321⟩⟩,⟨⟨Z883,Z4614,(R Z7797 u44 44),Z883⟩,⟨Z1828,Z5615,Z1828,Z1828⟩,⟨Z2668,Z6382,Z2668,Z2668⟩,⟨Z3614,(R Z7030 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3927,(R Z7345 u28 28),(R u65 Z34 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z5134 u56 56) u120 120),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u106 (R Z2184 u98 98) 106),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨(R u106 Z2992 106),(R Z6554 u98 98),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z283,Z4363,(R Z7546 u44 44),Z283⟩,⟨(R Z1465 u76 76),(R (R (R Z5386 u20 20) u56 56) u120 120),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2339 45),Z6006,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6690,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z521 12),Z4502,(R (R Z7705 u28 28) u44 44),(R u12 Z521 12)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5520,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2518 113),Z6162,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3372,(R (R Z6868 u44 44) u64 64),Z3372,Z3372⟩⟩,⟨⟨Z931,(R Z4642 u103 103),(R (R Z7826 u44 44) u64 64),Z931⟩,⟨(R Z1866 u98 98),Z5644,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2726 113),(R Z6420 u83 83),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3672,(R (R Z7106 u64 64) u83 83),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4154,(R Z7376 u64 64),(R u65 Z67 65)⟩,⟨(R Z1329 u28 28),(R Z5166 u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2224,(R (R (R Z5824 u56 56) u103 103) u120 120),Z2224,Z2224⟩,⟨Z3030,Z6584,Z3030,Z3030⟩⟩,⟨⟨(R u15 Z320 15),(R Z4392 u103 103),(R Z7599 u83 83),(R u15 Z320 15)⟩,⟨(R u93 Z1492 93),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2393 45),Z6046,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3234 u64 64),Z6755,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z4540 u56 56) u120 120),(R Z7742 u98 98),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5547 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),(R Z6242 u83 83),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,Z6950,Z3463,Z3463⟩⟩,⟨⟨(R (R Z1040 u83 83) u88 88),(R (R Z4696 u56 56) u120 120),(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1953,Z5679,Z1953,Z1953⟩,⟨(R Z2782 u120 120),(R (R Z6452 u28 28) u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3735,(R Z7154 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4262 u20 20),(R Z7497 u83 83),(R u65 Z118 65)⟩,⟨Z1355,Z5191,Z1355,Z1355⟩,⟨Z2276,(R (R Z5864 u56 56) u120 120),Z2276,Z2276⟩,⟨Z3050,Z6616,Z3050,Z3050⟩⟩,⟨⟨Z406,Z4428,(R (R (R Z7636 u28 28) u44 44) u88 88),Z406⟩,⟨(R u29 Z1508 29),(R Z5446 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6080,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3297,(R Z6813 u83 83),Z3297,Z3297⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4584,Z7772,(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1788,(R (R Z5583 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2603 113),Z6274,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3545,(R (R Z6994 u44 44) u98 98),Z3545,Z3545⟩⟩,⟨⟨Z1109,Z4730,Z1109,Z1109⟩,⟨Z1998,(R Z5717 u103 103),Z1998,Z1998⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6484 u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3795,(R (R Z7231 u44 44) u88 88),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R Z7323 u83 83),(R u65 Z21 65)⟩,⟨Z1160,Z5113,Z1160,Z1160⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5766 u103 103),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2978 106),(R Z6528 u28 28),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4332,(R (R Z7530 u64 64) u98 98),(R u65 Z233 65)⟩,⟨Z1441,(R Z5361 u20 20),Z1441,Z1441⟩,⟨(R u109 Z2322 109),(R Z5982 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3093,Z6664,Z3093,Z3093⟩⟩,⟨⟨(R u106 Z495 106),Z4467,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u106 Z495 106)⟩,⟨(R u29 Z1566 29),(R (R Z5499 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),(R Z6132 u98 98),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3328,Z6853,Z3328,Z3328⟩⟩,⟨⟨(R Z907 u20 20),Z4619,(R (R Z7802 u44 44) u64 64),(R Z907 u20 20)⟩,⟨Z1837,(R (R Z5621 u56 56) u120 120),Z1837,Z1837⟩,⟨(R Z2675 u120 120),Z6390,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3619,(R Z7067 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3963,(R (R Z7352 u28 28) u64 64),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),(R (R Z5144 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5802,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨Z3005,(R Z6562 u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u72 Z288 72),Z4370,Z7558,(R u72 Z288 72)⟩,⟨(R u29 Z1473 29),(R (R (R (R Z5393 u20 20) u56 56) u103 103) u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2359 109),Z6014,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3180 u64 64),(R Z6700 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z554,Z4511,(R (R (R Z7717 u28 28) u44 44) u64 64),Z554⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5526,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2523 49),(R Z6186 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3385,(R Z6877 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R Z957 u20 20),Z4675,(R Z7839 u64 64),(R Z957 u20 20)⟩,⟨Z1871,(R (R Z5649 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2743,(R Z6428 u83 83),Z2743,Z2743⟩,⟨Z3684,(R Z7124 u28 28),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4174 u56 56) u120 120),Z7389,(R u1 Z89 1)⟩,⟨Z1341,(R Z5170 u103 103),Z1341,Z1341⟩,⟨Z2235,(R (R (R Z5832 u56 56) u103 103) u120 120),Z2235,Z2235⟩,⟨Z3034,Z6592,Z3034,Z3034⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4404,(R (R Z7611 u64 64) u83 83),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1496 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z6056 u88 88),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3245,Z6774,Z3245,Z3245⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4550,(R Z7746 u98 98),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5557,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R Z6250 u28 28),Z2575,Z2575⟩,⟨Z3488,Z6956,Z3488,Z3488⟩⟩,⟨⟨(R u29 Z1050 29),Z4707,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1972 u98 98),(R Z5685 u103 103),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2786 u120 120),(R Z6460 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3759,(R Z7166 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z4278 u20 20),(R Z7503 u88 88),(R Z139 u83 83)⟩,⟨Z1359,(R (R Z5319 u20 20) u103 103),Z1359,Z1359⟩,⟨Z2285,(R (R Z5869 u56 56) u120 120),Z2285,Z2285⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6628 u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4436,(R (R Z7643 u88 88) u98 98),(R u65 Z434 65)⟩,⟨(R u93 Z1528 93),Z5461,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2473,Z6088,Z2473,Z2473⟩,⟨Z3306,(R Z6821 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4591 u103 103),(R Z7776 u44 44),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1811,(R Z5590 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2615 113),(R Z6292 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3564,Z7003,Z3564,Z3564⟩⟩,⟨⟨Z1128,(R Z5079 u20 20),Z1128,Z1128⟩,⟨Z2031,Z5723,Z2031,Z2031⟩,⟨(R u49 Z2895 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3813,(R Z7249 u98 98),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3878,(R Z7330 u83 83),(R u65 Z25 65)⟩,⟨(R (R Z1195 u83 83) u88 88),Z5121,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z5779 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2984 106),(R Z6538 u98 98),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨Z255,(R Z4340 u103 103),(R Z7538 u64 64),Z255⟩,⟨Z1448,(R (R Z5374 u20 20) u103 103),Z1448,Z1448⟩,⟨(R u109 Z2326 109),(R Z5990 u98 98),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3097,(R Z6672 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R u106 Z505 106),Z4474,(R (R Z7687 u64 64) u88 88),(R u106 Z505 106)⟩,⟨(R u93 Z1580 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z6140,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3337,Z6858,Z3337,Z3337⟩⟩,⟨⟨Z922,(R Z4628 u103 103),Z7810,Z922⟩,⟨Z1852,(R Z5626 u103 103),Z1852,Z1852⟩,⟨(R Z2679 u120 120),(R (R Z6404 u83 83) u88 88),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3635,(R Z7085 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4134,(R (R Z7361 u64 64) u98 98),(R u1 Z42 1)⟩,⟨(R u93 Z1286 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,(R (R Z5807 u56 56) u120 120),Z2209,Z2209⟩,⟨Z3011,(R (R Z6568 u64 64) u98 98),Z3011,Z3011⟩⟩,⟨⟨Z292,Z4380,(R (R Z7570 u83 83) u88 88),Z292⟩,⟨(R u93 Z1484 93),(R Z5403 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2363 109),Z6022,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3195,Z6723,Z3195,Z3195⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z4522 u103 103),(R Z7733 u98 98),(R (R Z561 u76 76) u79 79)⟩,⟨(R u80 Z1644 80),Z5531,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2527 49),(R Z6196 u98 98),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3451,Z6918,Z3451,Z3451⟩⟩,⟨⟨Z962,Z4686,Z7849,Z962⟩,⟨(R Z1920 u103 103),Z5662,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2768,(R Z6436 u83 83),Z2768,Z2768⟩,⟨Z3696,(R Z7131 u98 98),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4182,(R (R Z7489 u83 83) u88 88),(R u1 Z99 1)⟩,⟨Z1346,Z5181,Z1346,Z1346⟩,⟨Z2239,(R Z5837 u103 103),Z2239,Z2239⟩,⟨Z3042,(R Z6600 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4410,(R (R Z7615 u44 44) u83 83),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1500,Z5433,Z1500,Z1500⟩,⟨(R u109 Z2420 109),(R Z6064 u98 98),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3259,Z6798,Z3259,Z3259⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R Z4558 u103 103),(R (R Z7750 u44 44) u98 98),(R (R Z694 u13 13) u16 16)⟩,⟨Z1735,Z5572,Z1735,Z1735⟩,⟨(R u49 Z2579 49),(R Z6256 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3495,(R Z6979 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z4714 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1976 u98 98),(R (R Z5698 u56 56) u120 120),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2804,(R (R Z6468 u44 44) u88 88),Z2804,Z2804⟩,⟨Z3764,(R Z7176 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R (R Z4298 u20 20) u56 56) u120 120),(R Z7509 u88 88),(R u72 Z173 72)⟩,⟨Z1380,(R Z5328 u20 20),Z1380,Z1380⟩,⟨(R u45 Z2300 45),Z5939,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3079,(R Z6636 u44 44),Z3079,Z3079⟩⟩,⟨⟨(R u65 Z447 65),Z4450,(R (R (R Z7651 u64 64) u88 88) u98 98),(R u65 Z447 65)⟩,⟨(R u93 Z1532 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2478,Z6096,Z2478,Z2478⟩,⟨Z3313,(R (R Z6832 u28 28) u44 44),Z3313,Z3313⟩⟩,⟨⟨Z830,Z4600,(R (R Z7781 u44 44) u64 64),Z830⟩,⟨Z1815,Z5595,Z1815,Z1815⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z6356 u88 88),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3575,(R Z7015 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R Z1142 u88 88),Z5093,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2052 u8 8),(R (R (R Z5728 u56 56) u103 103) u120 120),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u113 Z2933 113),(R Z6500 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3823,(R Z7273 u44 44),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R (R Z7336 u44 44) u88 88),(R u65 Z29 65)⟩,⟨(R (R Z1199 u83 83) u88 88),Z5129,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R u106 Z2174 106),(R (R Z5785 u56 56) u120 120),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u106 Z2988 106),(R Z6546 u98 98),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4354 u56 56) u120 120),Z7542,(R Z270 u8 8)⟩,⟨Z1457,(R Z5379 u20 20),Z1457,Z1457⟩,⟨(R u45 Z2332 45),Z5998,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3105,Z6680,Z3105,Z3105⟩⟩,⟨⟨(R u12 Z516 12),Z4495,(R Z7697 u28 28),(R u12 Z516 12)⟩,⟨(R u93 Z1592 93),Z5515,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2514 113),Z6150,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3352,(R Z6862 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z926,(R (R (R Z4635 u56 56) u103 103) u120 120),(R Z7819 u44 44),Z926⟩,⟨Z1862,(R Z5631 u103 103),Z1862,Z1862⟩,⟨(R u113 Z2713 113),(R (R Z6412 u83 83) u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3644,Z7089,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4141,(R Z7369 u64 64),(R u65 Z62 65)⟩,⟨Z1304,(R (R Z5161 u56 56) u120 120),Z1304,Z1304⟩,⟨(R Z2214 u44 44),(R (R Z5812 u56 56) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3025,(R Z6576 u44 44),Z3025,Z3025⟩⟩,⟨⟨(R u15 Z314 15),Z4384,(R (R (R Z7590 u44 44) u83 83) u98 98),(R u15 Z314 15)⟩,⟨(R u93 Z1488 93),(R Z5409 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),Z6030,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3207,(R Z6741 u44 44),Z3207,Z3207⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4535,(R Z7738 u98 98),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R Z1654 u88 88),Z5537,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2531 49),(R Z6208 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,(R Z6946 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z1035,Z4691,Z1035,Z1035⟩,⟨Z1940,Z5675,Z1940,Z1940⟩,⟨Z2778,(R Z6444 u83 83),Z2778,Z2778⟩,⟨Z3716,(R Z7145 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4188,(R Z7493 u83 83),(R u1 Z103 1)⟩,⟨Z1350,(R (R Z5187 u56 56) u120 120),Z1350,Z1350⟩,⟨(R u106 Z2270 106),(R (R Z5858 u56 56) u120 120),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3046,Z6608,Z3046,Z3046⟩⟩,⟨⟨(R u72 Z392 72),Z4420,(R (R Z7629 u64 64) u83 83),(R u72 Z392 72)⟩,⟨(R u29 Z1504 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6072,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3291,(R Z6805 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z4575 u56 56) u120 120),(R (R Z7762 u64 64) u98 98),(R u80 Z709 80)⟩,⟨Z1770,(R (R Z5577 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u49 Z2589 49),Z6264,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3501,(R Z6987 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z1105,(R (R Z4719 u56 56) u120 120),Z1105,Z1105⟩,⟨Z1987,(R (R Z5704 u56 56) u120 120),Z1987,Z1987⟩,⟨Z2828,(R Z6476 u88 88),Z2828,Z2828⟩,⟨Z3773,Z7206,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4310 u20 20),(R Z7514 u28 28),(R u72 Z180 72)⟩,⟨Z1402,(R Z5334 u20 20),Z1402,Z1402⟩,⟨(R u109 Z2314 109),Z5960,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3084,(R Z6648 u44 44),Z3084,Z3084⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z4455 u56 56) u120 120),(R (R Z7659 u64 64) u88 88),(R u12 Z462 12)⟩,⟨(R u93 Z1536 93),Z5478,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2482,Z6114,Z2482,Z2482⟩,⟨Z3317,(R Z6842 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4607 u56 56) u120 120),(R Z7786 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,(R (R Z5604 u56 56) u120 120),Z1821,Z1821⟩,⟨(R (R Z2654 u20 20) u56 56),Z6366,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3593,(R (R Z7021 u44 44) u64 64),Z3593,Z3593⟩⟩,⟨⟨Z1146,Z5102,Z1146,Z1146⟩,⟨Z2067,(R (R Z5748 u56 56) u120 120),Z2067,Z2067⟩,⟨Z2947,(R (R Z6508 u28 28) u44 44),Z2947,Z2947⟩,⟨Z3852,(R Z7308 u88 88),Z3852,Z3852⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37161 ok37161)
