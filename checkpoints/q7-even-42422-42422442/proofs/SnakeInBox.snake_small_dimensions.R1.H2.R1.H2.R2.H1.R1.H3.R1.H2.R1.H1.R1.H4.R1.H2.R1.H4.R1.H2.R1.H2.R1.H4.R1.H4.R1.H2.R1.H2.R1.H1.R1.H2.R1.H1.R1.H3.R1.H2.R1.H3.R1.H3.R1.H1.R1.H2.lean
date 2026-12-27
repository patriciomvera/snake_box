import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s28560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441023) (lf 57349) (lf 57349)) (node (lf 59926403964965) (lf 810727103535677456) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 8855337980866691924032) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856700463) (lf 8707836061681529323540) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1006739467) (lf 107214061027358) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 6715398552731947221016) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511405016791359471638) (lf 10403086356) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577872054) (lf 7305793449980110340134) (lf 16577872054) (lf 16577872054))) (node (node (lf 3556974613) (lf 864790095440904244) (lf 3556974613) (lf 3556974613)) (node (lf 12953526425) (lf 900814488306286622) (lf 12953526425) (lf 12953526425)) (node (lf 16980353237) (lf 16845946950) (lf 16980353237) (lf 16980353237)) (node (lf 3195157) (lf 135252279214136) (lf 3195157) (lf 3195157))) (node (node (lf 253969) (lf 116554004594755) (lf 253969) (lf 253969)) (node (lf 614467) (lf 1080987063388209182) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 1153051256375050252) (lf 7449927751) (lf 7449927751)) (node (lf 3391821) (lf 9076897093423981297774) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 878301992559493136) (lf 1597587) (lf 1597587)) (node (lf 846771849111306380) (lf 8265006115321614434320) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1728595) (lf 8855392028460266979400) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 8781478923887937257494) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552835723) (lf 13086867486) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460773) (lf 8855247886883911794712) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288969) (lf 1130533259848810532) (lf 6510288969) (lf 6510288969)) (node (lf 1693418338862694456) (lf 1153055656166457382) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 954862087250813060) (lf 107214598225974) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2056383) (lf 1135002771930857502) (lf 2056383) (lf 2056383)) (node (lf 1153045214564942040) (lf 16846323828) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260709) (lf 127556503011396) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 6346364587667236257808) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 1080958476085805100) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 8560117990604973473806) (lf 1908841) (lf 1908841)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 1135014318145765392) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 8855391997673941401616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400632852) (lf 1080987063388209230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541480) (lf 91270471270436) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 25840603750407) (lf 810742501865848876) (lf 25840603750407) (lf 25840603750407)) (node (lf 93696104703966975552176150) (lf 8855301930079440338968) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 680011) (lf 138001863180336) (lf 680011) (lf 680011)) (node (lf 9445872513900345131196) (lf 1107994367903711280) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100065692762246) (lf 105564055715904) (lf 100065692762246) (lf 100065692762246)) (node (lf 1024061) (lf 900825483422728222) (lf 1024061) (lf 1024061)) (node (lf 1892515) (lf 8781289767206029213708) (lf 1892515) (lf 1892515)) (node (lf 3211569) (lf 9076770970644182138950) (lf 3211569) (lf 3211569))) (node (node (lf 10846928735012479320070) (lf 819734300642754576) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 1008901980485697582) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 9076870019049658892302) (lf 16040943819) (lf 16040943819)) (lf 3211625))) (node (node (node (lf 13356032135) (lf 954870333587488792) (lf 13356032135) (lf 13356032135)) (node (lf 11215908654132681342992) (lf 954846689523646488) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834406036) (lf 1130537656284774412) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 129753378816036) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175854093) (lf 1080971124496269356) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772813337) (lf 1008889885857792024) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956932425629850) (lf 1130522266074546232) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141303352131776) (lf 1099009158747635760) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 14563877015) (lf 1080973874818842696) (lf 14563877015) (lf 14563877015)) (node (lf 12953575599) (lf 112155958018078) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 8707691942095406694412) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 134156257230956) (lf 3350935) (lf 3350935))) (node (node (lf 1908901) (lf 8264916043329066860560) (lf 1908901) (lf 1908901)) (node (lf 1663051) (lf 954862082821095476) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 7305739396888977145876) (lf 139104396091597) (lf 139104396091597)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 734170311808974864) (lf 1138821) (lf 1138821)) (node (lf 59926672416781) (lf 7084369458605781860368) (lf 59926672416781) (lf 59926672416781)) (node (lf 990904631520952460) (lf 1135012667535769664) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449927727) (lf 1153055654958497812) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 100060054863902) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864341) (lf 783709903281045528) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287348821) (lf 738675561106538518) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913385) (lf 1153030367398641702) (lf 7986913385) (lf 7986913385))) (node (node (lf 83418980840614172431630340) (lf 954862087988478004) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 516147) (lf 1008900880973791262) (lf 516147) (lf 516147)) (node (lf 6510338127) (lf 1130531063107223622) (lf 6510338127) (lf 6510338127)) (node (lf 3391773) (lf 9002983986652628320312) (lf 3391773) (lf 3391773))) (node (node (lf 4362330137) (lf 123151745466435) (lf 4362330137) (lf 4362330137)) (node (lf 1663171) (lf 783720898934194220) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 81373390077966) (lf 6912794663) (lf 6912794663)) (lf 3359055))) (node (node (node (lf 4630618117) (lf 89619861979152) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763625100) (lf 900799096083251216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839151123) (lf 8855446071655795523656) (lf 5839151123) (lf 5839151123)) (node (lf 1657386792662171752) (lf 108861718052886) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 774698310208405636) (lf 13086933022) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002839869819446395028) (lf 7527091320773662916632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622493337) (lf 137999849750566) (lf 123709622493337) (lf 123709622493337)) (node (lf 2056427) (lf 972878680487821360) (lf 2056427) (lf 2056427))) (node (node (lf 47832447000599) (lf 1080963973643788342) (lf 47832447000599) (lf 47832447000599)) (node (lf 2056363) (lf 98961281417246) (lf 2056363) (lf 2056363)) (node (lf 140752589668568) (lf 1044953871208480856) (lf 140752589668568) (lf 140752589668568)) (node (lf 3211559) (lf 135253084520516) (lf 3211559) (lf 3211559))) (node (node (lf 1368227) (lf 7084234350616960499728) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 819750794927980590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282160193960349040712) (lf 108861181181966) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440987))) (node (node (node (lf 4764852231) (lf 774708756306296856) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176664260774) (lf 1134986279256768528) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530389) (lf 9298239993616737894484) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577896691) (lf 1062939679261065252) (lf 16577896691) (lf 16577896691))) (node (node (lf 81605370723237347941498886) (lf 864785697394393132) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 135802505339063) (lf 7822320290746845429784) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810635) (lf 2056240) (lf 1810635) (lf 1810635)) (node (lf 210014640652382) (lf 15838576688) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 48929945346069) (lf 1008911876090257472) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058221) (lf 105558888153118) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 6789140486433576091660) (lf 1990851) (lf 1990851)) (node (lf 3424565) (lf 127557845188696) (lf 3424565) (lf 3424565))) (node (node (lf 88859811120685952352403462) (lf 79170071937040) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 1008901980485763118) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722712141) (lf 9076473705580984451092) (lf 62129722712141) (lf 62129722712141)) (lf 3195245))) (node (node (node (lf 1253511) (lf 1008889885857701912) (lf 1253511) (lf 1253511)) (node (lf 11216124835161333661712) (lf 1134990677302820888) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48934106587207) (lf 10403037198) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513849524) (lf 17181212708) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 9731948684) (lf 819750800632234030) (lf 9731948684) (lf 9731948684)) (node (lf 4362543157) (lf 8265096191712208519192) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1130538758749208632) (lf 8389402717) (lf 8389402717)) (node (lf 3227907) (lf 140753863868464) (lf 3227907) (lf 3227907))) (node (node (lf 119309428007061) (lf 112163272966220) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543153) (lf 116553870327838) (lf 4362543153) (lf 4362543153)) (node (lf 15638241445) (lf 8707754992490189996044) (lf 15638241445) (lf 15638241445)) (node (lf 3195205) (lf 135255903092846) (lf 3195205) (lf 3195205))) (node (node (lf 3154485291) (lf 7379481334988652527632) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 9298167918430513791028) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 9002839851673342902292) (lf 139104127590573) (lf 139104127590573)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 107212047630352) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651596) (lf 819734302790434832) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097415308) (lf 1008911876090413120) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192058031) (lf 882787994900496406) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5167489035) (lf 107215269134366) (lf 5167489035) (lf 5167489035)) (node (lf 93091568025198314593337364) (lf 9297942723055982067736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288983) (lf 972862741730230294) (lf 6510288983) (lf 6510288983)) (node (lf 7986815033) (lf 130853024677926) (lf 7986815033) (lf 7986815033))) (node (node (lf 99516071190661) (lf 1080962877555081268) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564861) (lf 819750793317302302) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 14496784472) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 9003074058645175894072) (lf 3440927) (lf 3440927))) (node (node (lf 532505) (lf 138546787303491) (lf 532505) (lf 532505)) (node (lf 55531042086981) (lf 7527136367765052981292) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 747675606690611214) (lf 15638257831) (lf 15638257831)) (lf 3375445))) (node (node (node (lf 1155205) (lf 1008895936393117712) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 7822338300747308433424) (lf 26941189316623) (lf 26941189316623)) (node (lf 1089987672217763986) (lf 8855392030659290234956) (lf 1089987672217763986) (lf 1089987672217763986)) (node (lf 132507192107241) (lf 127553416003606) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828891447050372) (lf 131952334995486) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339772796967) (lf 8855256894083166552088) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159866671256) (lf 11141341222) (lf 123159866671256) (lf 123159866671256)) (node (lf 1711436585662906428) (lf 1098979471933243440) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 84023517546404981246148614) (lf 900827140743299136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575917) (lf 1080962874132037662) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 1130534363923857512) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 118760544075846) (lf 3326247) (lf 3326247))) (node (node (lf 10773348927599370608674) (lf 7822104113566684741648) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217785703672605851654) (lf 7379562416274619760686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 129751902421006) (lf 15638241481) (lf 15638241481)) (lf 3318163))) (node (node (node (lf 1171591) (lf 819744752580083736) (lf 1171591) (lf 1171591)) (node (lf 35737416622125) (lf 774702701744472088) (lf 35737416622125) (lf 35737416622125)) (node (lf 134705007239381) (lf 1130484879725854732) (lf 134705007239381) (lf 134705007239381)) (node (lf 2007157) (lf 9002839860469435924516) (lf 2007157) (lf 2007157))) (node (node (lf 783705509597364358) (lf 918841537910636588) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135801968320663) (lf 9298059816646293913624) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 134150821412912) (lf 1827019) (lf 1827019)) (node (lf 1720439936224313406) (lf 2097200) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 3825410069) (lf 1080971125838446656) (lf 3825410069) (lf 3825410069)) (node (lf 532543) (lf 918844280247222302) (lf 532543) (lf 532543)) (node (lf 7315726437) (lf 9002749775282748817420) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 135254426697816) (lf 3424567) (lf 3424567))) (node (node (lf 8486322024707295297670) (lf 1080943082922557456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 7084369478396991160372) (lf 13490512069) (lf 13490512069)) (node (lf 68726792233005) (lf 6789149498030877360148) (lf 68726792233005) (lf 68726792233005)) (lf 3285391))) (node (node (node (lf 13490069637) (lf 1080971123154092056) (lf 13490069637) (lf 13490069637)) (node (lf 12282405043) (lf 7379472332187444281368) (lf 12282405043) (lf 12282405043)) (node (lf 65426781003847) (lf 1098963530759962638) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896983) (lf 1153055656032239652) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013707411) (lf 107214061289518) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 1080947480969527320) (lf 106115288719541) (lf 106115288719541)) (node (lf 761941) (lf 13154607172) (lf 761941) (lf 761941)) (node (lf 3449251) (lf 7969885253729721565240) (lf 3449251) (lf 3449251))) (node (node (lf 1269899) (lf 1135019269370642508) (lf 1269899) (lf 1269899)) (node (lf 106115624304824) (lf 138546787237918) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 129751768203276) (lf 16443547845) (lf 16443547845)) (node (lf 3211591) (lf 17181884534) (lf 3211591) (lf 3211591))) (node (node (lf 15772000427) (lf 8264925050528321617936) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 8855337975369133785142) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167084) (lf 108861583835156) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3416479)))) (node (node (node (node (lf 1204363) (lf 878297594512916496) (lf 1204363) (lf 1204363)) (node (lf 130303739125925) (lf 7527136352371890192400) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920480632667160590) (lf 9298167925027583557696) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 131957436268718) (lf 1071939182068629526) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5167751181) (lf 112155286855710) (lf 5167751181) (lf 5167751181)) (node (lf 134702322573477) (lf 7527082313574408159256) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287332425) (lf 1130504672546062372) (lf 53332287332425) (lf 53332287332425)) (node (lf 7852466233) (lf 9076770953051996094502) (lf 7852466233) (lf 7852466233))) (node (node (lf 954846693886673028) (lf 918841538581725238) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 2056381) (lf 954858784151683102) (lf 2056381) (lf 2056381)) (node (lf 1843297) (lf 15838961772) (lf 1843297) (lf 1843297)) (node (lf 3244321) (lf 8560181070686570725444) (lf 3244321) (lf 3244321))) (node (node (lf 794689) (lf 1135030259721961539) (lf 794689) (lf 794689)) (node (lf 97926681115943859833552900) (lf 8265060173910305767468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 972855590743572494) (lf 16577781959) (lf 16577781959)) (lf 3359063))) (node (node (node (lf 10000375941) (lf 1080953530431176720) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810471) (lf 1080943082922950672) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995510293) (lf 9298239989218691383372) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153054011731837160) (lf 8781623039076013375510) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 43432789811215) (lf 138546787147806) (lf 43432789811215) (lf 43432789811215)) (node (lf 30239992635415) (lf 864774696573861912) (lf 30239992635415) (lf 30239992635415)) (node (lf 761939) (lf 1098969578946330662) (lf 761939) (lf 761939)) (node (lf 141304224653533) (lf 1107993268392067120) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83573018345606) (lf 105558351306816) (lf 83573018345606) (lf 83573018345606)) (node (lf 499765) (lf 954863182198259742) (lf 499765) (lf 499765)) (node (lf 1876131) (lf 1130538762373087342) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 134153707094086) (lf 3457327) (lf 3457327))) (node (node (lf 12148056197) (lf 9297843639466133225488) (lf 12148056197) (lf 12148056197)) (node (lf 109964519030918) (lf 900815588220796974) (lf 109964519030918) (lf 109964519030918)) (node (lf 7449976939) (lf 8781623034677966864398) (lf 7449976939) (lf 7449976939)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 918841536568459288) (lf 10134610055) (lf 10134610055)) (node (lf 62125695688721) (lf 864774695634059288) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704738771093) (lf 85221546786828) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852433461) (lf 7969885242734605287460) (lf 7852433461) (lf 7852433461))) (node (node (lf 95667176464518) (lf 94568939438124) (lf 95667176464518) (lf 95667176464518)) (node (lf 9076626847213796245654) (lf 8265060162915189489688) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 1130511270958104632) (lf 2056403) (lf 2056403)) (node (lf 141303419248833) (lf 1108004263508508720) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10268893333) (lf 109964249645128) (lf 10268893333) (lf 10268893333)) (node (lf 4228243487) (lf 1008916274136809502) (lf 4228243487) (lf 4228243487)) (node (lf 7315693637) (lf 972854491231944716) (lf 7315693637) (lf 7315693637)) (node (lf 3359035) (lf 134155988795496) (lf 3359035) (lf 3359035))) (node (node (lf 15637880999) (lf 6715389541134645952528) (lf 15637880999) (lf 15637880999)) (node (lf 14564270277) (lf 8265042163909842763828) (lf 14564270277) (lf 14564270277)) (node (lf 139104127639725) (lf 972858889278455828) (lf 139104127639725) (lf 139104127639725)) (lf 3457393))) (node (node (node (lf 1646737) (lf 94568939094046) (lf 1646737) (lf 1646737)) (node (lf 16308953267) (lf 774702704563159064) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 85222083657748) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 1107976775717486630) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 1080959579020197934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 9298239960631389061144) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 1130531062973005892) (lf 15101305045) (lf 15101305045)) (node (lf 3383707) (lf 127555697705016) (lf 3383707) (lf 3383707))) (node (node (lf 2080563215) (lf 131952334995534) (lf 2080563215) (lf 2080563215)) (node (lf 140750441922744) (lf 1135023662652096542) (lf 140750441922744) (lf 140750441922744)) (node (lf 7449944167) (lf 17181016076) (lf 7449944167) (lf 7449944167)) (node (lf 3342663) (lf 9076897081329353392216) (lf 3342663) (lf 3342663))) (node (node (lf 1417261) (lf 7379508356586416799760) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 8855392018564662329398) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007367613317292) (lf 127553281785876) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3539325))))) (node (node (node (node (node (lf 155659) (lf 3473791) (lf 155659) (lf 155659)) (node (lf 59926403964941) (lf 8264952072126085890064) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 9298059838636526469184) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960527) (lf 9003074038853966594068) (lf 7449960527) (lf 7449960527))) (node (node (lf 9597722763) (lf 98966985670686) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 7084333434206809341976) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215052822) (lf 1130531059751780372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135805928259766) (lf 107763280150566) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5704458261) (lf 918833290969448500) (lf 5704458261) (lf 5704458261)) (node (lf 864792845495992472) (lf 918828887084204062) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353229) (lf 972886381565771846) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 17181376568) (lf 3277077) (lf 3277077))) (node (node (lf 532511) (lf 1080980466318344259) (lf 532511) (lf 532511)) (node (lf 680003) (lf 1135030259721961502) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 9076870017950147264524) (lf 7449927719) (lf 7449927719)) (node (lf 3440973) (lf 1153056760509939822) (lf 3440973) (lf 3440973)))) (node (node (node (lf 7158066364012550996100) (lf 864780748316999696) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 8855301925681393827856) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5839167571) (lf 9298113886230101524552) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946225) (lf 9076626829067826954262) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 95117487743109) (lf 116553870237726) (lf 95117487743109) (lf 95117487743109)) (node (lf 6936804533563976614036) (lf 9297969744653746339864) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288921) (lf 1098968479434702884) (lf 6510288921) (lf 6510288921)) (node (lf 1693418338057388088) (lf 1153056755678101542) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1237015) (lf 1008906383028650038) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 819754091852234782) (lf 1466539) (lf 1466539)) (node (lf 123709958095064) (lf 16510050422) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309861) (lf 129755526299716) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 6420151563962208682000) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 8855446056262632734764) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584161893) (lf 9076626824669780443150) (lf 7584161893) (lf 7584161893)) (lf 3539287))) (node (node (node (lf 13221798021) (lf 89620398456856) (lf 13221798021) (lf 13221798021)) (node (lf 131403384971407) (lf 9298113855443775946768) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400518164) (lf 1080980466318360660) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140753663525096) (lf 891802890870849572) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 43432789794823) (lf 878300894926897196) (lf 43432789794823) (lf 43432789794823)) (node (lf 93696104730989123407757334) (lf 9298023787849274884120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1558297154291384394) (lf 108862053597232) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 9445872513900345000124) (lf 140750776483888) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1253401) (lf 105558888177728) (lf 1253401) (lf 1253401)) (node (lf 12953559221) (lf 918839882200645662) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 9076437672385918910476) (lf 1990891) (lf 1990891)) (node (lf 3244337) (lf 9003056051943247773766) (lf 3244337) (lf 3244337))) (node (node (lf 10847144912193109418018) (lf 864770297587548176) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 48933166964805) (lf 1080959575597367342) (lf 48933166964805) (lf 48933166964805)) (node (lf 15772246187) (lf 1153052356020912142) (lf 15772246187) (lf 15772246187)) (lf 3228009))) (node (node (node (lf 10268844167) (lf 83568655622168) (lf 10268844167) (lf 10268844167)) (node (lf 11216124835161333678124) (lf 83568655319064) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9002984002601856041108) (lf 747682759824424974) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664330421) (lf 130852890460196) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3288473615) (lf 1135001675037114412) (lf 3288473615) (lf 3288473615)) (node (lf 3825655861) (lf 1080947480969461784) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 1130531062167699512) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 1108016358136594480) (lf 3162371) (lf 3162371))) (node (node (lf 119309428007063) (lf 1135017065582231619) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819292335) (lf 1008918473160097822) (lf 12819292335) (lf 12819292335)) (node (lf 15906709733) (lf 107761535320076) (lf 15906709733) (lf 15906709733)) (node (lf 3522881) (lf 135255768875116) (lf 3522881) (lf 3522881))) (node (node (lf 1908921) (lf 8855211853688846254096) (lf 1908921) (lf 1908921)) (node (lf 5302231115) (lf 8265096207105371308084) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091565) (lf 101165002326036) (lf 139104396091565) (lf 139104396091565)) (lf 3424633)))) (node (node (node (node (lf 1204357) (lf 878285499884830736) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 7379517363785671557136) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 954868679890862144) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449731119) (lf 90170020102166) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 107214597963806) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 783709903817916440) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106603593) (lf 85222217875478) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986913369) (lf 118758396592166) (lf 7986913369) (lf 7986913369))) (node (node (lf 99516071190675) (lf 98966985949236) (lf 99516071190675) (lf 99516071190675)) (node (lf 516139) (lf 1080958476085461022) (lf 516139) (lf 516139)) (node (lf 794719) (lf 1130534361642156102) (lf 794719) (lf 794719)) (node (lf 3490077) (lf 9076770962947600744504) (lf 3490077) (lf 3490077))) (node (node (lf 4362330129) (lf 131948912230467) (lf 4362330129) (lf 4362330129)) (node (lf 1728707) (lf 8855220876281263800364) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 675618012652552206) (lf 16040927463) (lf 16040927463)) (lf 3408207))) (node (node (node (lf 2483200005) (lf 107212048023568) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 8265042144118633463824) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 9298167929425630068808) (lf 16309199059) (lf 16309199059)) (node (lf 13577312605488510992432) (lf 7969885235038023893014) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 918813498284261508) (lf 123156241842206) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857884217955877012) (lf 819738700300075032) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307448473) (lf 1130504672680280102) (lf 119311307448473) (lf 119311307448473)) (node (lf 2072701) (lf 1044936275599491120) (lf 2072701) (lf 2072701))) (node (node (lf 30238650327047) (lf 1135007172595253302) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056347) (lf 954862082686615582) (lf 2056347) (lf 2056347)) (node (lf 140752589652184) (lf 1130531064315183192) (lf 140752589652184) (lf 140752589652184)) (node (lf 3227943) (lf 17181474884) (lf 3227943) (lf 3227943))) (node (node (lf 1400995) (lf 7379382255796850196496) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 819750795464851502) (lf 1630279) (lf 1630279)) (node (lf 16175145191) (lf 7969885230639977381902) (lf 16175145191) (lf 16175145191)) (lf 3473755))) (node (node (node (lf 2617434119) (lf 878296495538143256) (lf 2617434119) (lf 2617434119)) (node (lf 1071952929991475342) (lf 8855446040869469945872) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470319301) (lf 1080987063388209238) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 1098968476816900132) (lf 16577880275) (lf 16577880275))) (node (node (lf 81605370723245044590043142) (lf 900814488306475052) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 135802102669479) (lf 900803494129762328) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 138003205521456) (lf 2056413) (lf 2056413)) (node (lf 210014640652350) (lf 15972810800) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3825410071) (lf 1008913531800387648) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 1008911876090232862) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 7305649320498383061004) (lf 1990819) (lf 1990819)) (node (lf 3522869) (lf 129756868477016) (lf 3522869) (lf 3522869))) (node (node (lf 12282355879) (lf 954842291477135376) (lf 12282355879) (lf 12282355879)) (node (lf 1477237857281687620) (lf 1080959575597432878) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 68727060930637) (lf 90169885884436) (lf 68727060930637) (lf 68727060930637)) (lf 3244397))) (node (node (node (lf 1646727) (lf 1008913529116033048) (lf 1646727) (lf 1646727)) (node (lf 1466419) (lf 6420241640352802766872) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 16845488142) (lf 65426915254343) (lf 65426915254343)) (node (lf 1103514964915290292) (lf 8707836070477622345764) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1204243) (lf 864786796906020910) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 8855392002071987912728) (lf 3825639449) (lf 3825639449)) (node (lf 794717) (lf 140749837656120) (lf 794717) (lf 794717)) (node (lf 3293443) (lf 107764488110136) (lf 3293443) (lf 3293443))) (node (node (lf 14564139161) (lf 1008918473160097859) (lf 14564139161) (lf 14564139161)) (node (lf 11806208975238779568176) (lf 5772001310) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443613413) (lf 1153030365653811212) (lf 16443613413) (lf 16443613413)) (node (lf 3293509) (lf 17181818990) (lf 3293509) (lf 3293509))) (node (node (lf 3154468875) (lf 783705505234534416) (lf 3154468875) (lf 3154468875)) (node (lf 1053954476615417994) (lf 864791189785149494) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307497500845) (lf 9076626827968315326484) (lf 130307497500845) (lf 130307497500845)) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 774708755769425936) (lf 1204359) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 8264961079325340647440) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028197523471) (lf 1080969471202082880) (lf 61028197523471) (lf 61028197523471)) (node (lf 131957436268774) (lf 891795194289455126) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3020038157) (lf 109955994902558) (lf 3020038157) (lf 3020038157)) (node (lf 93091568025196665124454420) (lf 6715425574329711493144) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973401673) (lf 1130531059885998102) (lf 5973401673) (lf 5973401673)) (node (lf 7986683961) (lf 134151559610406) (lf 7986683961) (lf 7986683961))) (node (node (lf 117108257235077) (lf 1080962874132160564) (lf 117108257235077) (lf 117108257235077)) (node (lf 1548467) (lf 864786790262095902) (lf 1548467) (lf 1548467)) (node (lf 778319) (lf 16846094424) (lf 778319) (lf 778319)) (node (lf 3490079) (lf 9076870042139403075640) (lf 3490079) (lf 3490079))) (node (node (lf 794649) (lf 138551552344150) (lf 794649) (lf 794649)) (node (lf 46734412128261) (lf 8265042159511796252716) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577847527) (lf 91268994875406) (lf 16577847527) (lf 16577847527)) (lf 3391829))) (node (node (node (lf 1220741) (lf 1008885487811190800) (lf 1220741) (lf 1220741)) (node (lf 61026184060967) (lf 8265060158517142978576) (lf 61026184060967) (lf 61026184060967)) (node (lf 1744981) (lf 1008918473160179788) (lf 1744981) (lf 1744981)) (node (lf 141303419363565) (lf 129752439291926) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 918828891648401540) (lf 131948912074782) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772698647) (lf 9297978751853001097240) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311240331416) (lf 16845684774) (lf 119311240331416) (lf 119311240331416)) (node (lf 1711436585126035516) (lf 1107986671322202160) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 84023517546408279781031942) (lf 918839888039215168) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532541) (lf 1135006070465789982) (lf 532541) (lf 532541)) (node (lf 1925349) (lf 1130537662458789992) (lf 1925349) (lf 1925349)) (node (lf 3391789) (lf 127556637229126) (lf 3391789) (lf 3391789))) (node (node (lf 10773348923200854310916) (lf 684626313969074192) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 864786791201767470) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145161) (lf 130851414065166) (lf 16175145161) (lf 16175145161)) (lf 3375457))) (node (node (node (lf 1237127) (lf 864780748853870616) (lf 1237127) (lf 1237127)) (node (lf 26941189365777) (lf 783709901133430808) (lf 26941189365777) (lf 26941189365777)) (node (lf 121510599237781) (lf 1130485979237498892) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679253) (lf 9076626836764408348708) (lf 7852679253) (lf 7852679253))) (node (node (lf 79174434898054) (lf 94568939372588) (lf 79174434898054) (lf 79174434898054)) (node (lf 7010591510958326464662) (lf 918817892102406168) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056415) (lf 138005084799024) (lf 2056415) (lf 2056415)) (node (lf 141304224686305) (lf 1044953867785797680) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 5972893717) (lf 1135012670153392192) (lf 5972893717) (lf 5972893717)) (node (lf 4228309039) (lf 109956397858846) (lf 4228309039) (lf 4228309039)) (node (lf 7852597349) (lf 91268860657676) (lf 7852597349) (lf 7852597349)) (node (lf 3506487) (lf 17181638744) (lf 3506487) (lf 3506487))) (node (node (lf 1368229) (lf 1134986279256309776) (lf 1368229) (lf 1368229)) (node (lf 14564270279) (lf 8264961099116549947444) (lf 14564270279) (lf 14564270279)) (node (lf 110016382146554406048989228) (lf 91269397528596) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342703))) (node (node (node (lf 1253509) (lf 1134996726496591896) (lf 1253509) (lf 1253509)) (node (lf 12148170899) (lf 7527046284777389129752) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 1130538755930636302) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896951) (lf 828753594659766310) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161191059) (lf 954858789453594670) (lf 14161191059) (lf 14161191059)) (node (lf 101717107974297) (lf 1134990677303279640) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369933) (lf 16845930564) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 9076689898154307928120) (lf 3482023) (lf 3482023))) (node (node (lf 172045) (lf 116561319460942) (lf 172045) (lf 172045)) (node (lf 1153027620231151800) (lf 116554004594718) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 130851279847436) (lf 16443547813) (lf 16443547813)) (node (lf 3227975) (lf 9003056061838852423768) (lf 3227975) (lf 3227975))) (node (node (lf 11745452171) (lf 8855220860888101011472) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153092) (lf 8855355989767643299894) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 8855504637150434525356) (lf 7969885233938512265236) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3441021)))) (node (node (node (node (lf 1335435) (lf 810737552788455440) (lf 1335435) (lf 1335435)) (node (lf 130303739125901) (lf 864770298527350800) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339945998) (lf 8855355999663247949896) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131957436235950) (lf 1107967979624464406) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 81000834017446539126980612) (lf 112163272884254) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916265447589) (lf 810731501045317656) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288981) (lf 11007123492) (lf 6510288981) (lf 6510288981)) (node (lf 7047159865) (lf 1153051258119880742) (lf 7047159865) (lf 7047159865))) (node (node (lf 954862087250813074) (lf 100066497511478) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564851) (lf 95663283355678) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348696) (lf 16846258284) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3178789) (lf 9002902928456405270596) (lf 3178789) (lf 3178789))) (node (node (lf 4362280977) (lf 1135039058432458864) (lf 4362280977) (lf 4362280977)) (node (lf 117111747322053) (lf 1080958476085739564) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577781927) (lf 1071934784022118414) (lf 16577781927) (lf 16577781927)) (lf 3408215))) (node (node (node (lf 11074117765) (lf 1080971122617221136) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 1134986279256702992) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135043605) (lf 1080980466318344270) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 9076770944255903072278) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 43433863553039) (lf 138551552344094) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424633159703) (lf 7822284261949826400280) (lf 65424633159703) (lf 65424633159703)) (node (lf 761931) (lf 1130537658029604902) (lf 761931) (lf 761931)) (node (lf 141304224653501) (lf 13288128560) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 100065759912082) (lf 107215269249088) (lf 100065759912082) (lf 100065759912082)) (node (lf 8389107765) (lf 100061329932318) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 1130538762775740532) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 135253218738246) (lf 3506479) (lf 3506479))) (node (node (lf 8412526040113556504708) (lf 774698303697960976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 8855337970971087274030) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960235) (lf 9076770939857856561166) (lf 16040960235) (lf 16040960235)) (lf 3195235))) (node (node (node (lf 11208351879) (lf 89620398850072) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446957) (lf 900803493189894168) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704470204565) (lf 10403020812) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329169461) (lf 8707755005684329529380) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95667109314694) (lf 94563771899948) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651826838) (lf 8855355973274968883224) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 1130512370469748792) (lf 1728667) (lf 1728667)) (node (lf 141304157569248) (lf 1108013059601662000) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 101715094462613) (lf 109956934729795) (lf 101715094462613) (lf 101715094462613)) (node (lf 516143) (lf 1080973869248479262) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 1098955282677366796) (lf 7315693605) (lf 7315693605)) (node (lf 3391803) (lf 135255500439656) (lf 3391803) (lf 3391803))) (node (node (lf 1908903) (lf 7084324422609508073488) (lf 1908903) (lf 1908903)) (node (lf 15638012101) (lf 8855337974269622157364) (lf 15638012101) (lf 15638012101)) (node (lf 130307900154029) (lf 1062930883168043028) (lf 130307900154029) (lf 130307900154029)) (lf 3482023))) (node (node (node (lf 1646745) (lf 107213926793246) (lf 1646745) (lf 1646745)) (node (lf 16308920467) (lf 8264916047727113371672) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 137998641790996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 101166210285606) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 1135002774548742190) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 783720896249823262) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 1130537660042870852) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 129754720993336) (lf 3195149) (lf 3195149))) (node (node (lf 4228112399) (lf 131954482479182) (lf 4228112399) (lf 4228112399)) (node (lf 140750441906360) (lf 123151745466398) (lf 140750441906360) (lf 140750441906360)) (node (lf 7986815079) (lf 8707836057283482812428) (lf 7986815079) (lf 7986815079)) (node (lf 3375433) (lf 1153056759033544792) (lf 3375433) (lf 3375433))) (node (node (lf 26941055131685) (lf 7527082309176361648144) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1008906378532274230) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 129752305074196) (lf 1957999) (lf 1957999)) (lf 3359103))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055082509) (lf 8855247882485865283600) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 8855355995265201438784) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960495) (lf 1153051256911921172) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476770955) (lf 98960543219742) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 7379481339386699038744) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 1098963531162615828) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577773750) (lf 108862791794726) (lf 16577773750) (lf 16577773750))) (node (node (lf 5704425477) (lf 918841538447507508) (lf 5704425477) (lf 5704425477)) (node (lf 516157) (lf 954857684640038942) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 1130522267014070342) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 8560262128882793775160) (lf 3162391) (lf 3162391))) (node (node (lf 794655) (lf 1080980471888609364) (lf 794655) (lf 794655)) (node (lf 1614019) (lf 1135039055815114782) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 1153052355886694412) (lf 7986798663) (lf 7986798663)) (node (lf 3457357) (lf 1153056760912593012) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409392645) (lf 878307490117713936) (lf 1409392645) (lf 1409392645)) (node (lf 1062944631225090188) (lf 9298023783451228373008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7718215763) (lf 1008916274136924232) (lf 7718215763) (lf 7718215763)) (node (lf 62129856913457) (lf 107762206408726) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112709673787525) (lf 116561319460894) (lf 112709673787525) (lf 112709673787525)) (node (lf 9002857885867424759972) (lf 7084369463003828371480) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973286937) (lf 1130537657895387172) (lf 5973286937) (lf 5973286937)) (node (lf 2072827) (lf 882806686598234160) (lf 2072827) (lf 2072827))) (node (node (lf 30238650343447) (lf 1008906378532118582) (lf 30238650343447) (lf 30238650343447)) (node (lf 2056371) (lf 864790088797028382) (lf 2056371) (lf 2056371)) (node (lf 1153045214564942040) (lf 16846340214) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326245) (lf 130855037943876) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 6641512492847125954576) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 8264952088618760306734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258185) (lf 107761669537806) (lf 7047258185) (lf 7047258185)) (lf 3359067))) (node (node (node (lf 1105927) (lf 83567380250648) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 1008885487811346448) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530437) (lf 8855446078252865290324) (lf 119311307530437) (lf 119311307530437)) (node (lf 1990771) (lf 11006246948) (lf 1990771) (lf 1990771))) (node (node (lf 43433863667727) (lf 819749701120606252) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957911) (lf 7527172385566955733016) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827037) (lf 138001997414448) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 14496235568) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1677910037) (lf 107215269314624) (lf 1677910037) (lf 1677910037)) (node (lf 12953559213) (lf 105558351282206) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 9002677717688710758412) (lf 1925315) (lf 1925315)) (node (lf 3375413) (lf 1153049061244076102) (lf 3375413) (lf 3375413))) (node (node (lf 10847144907794593103878) (lf 900799095143383056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259987013) (lf 1135002771931119662) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234301610) (lf 1153056754067488782) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309929))) (node (node (node (lf 1187975) (lf 107212584960024) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126800) (lf 1008889885857398808) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002017000365523092) (lf 1130494775464869902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 134151425392676) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3288473613) (lf 1135014320024813612) (lf 3288473613) (lf 3288473613)) (node (lf 4362543159) (lf 1134990677303214104) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 1130534360702631992) (lf 6510321749) (lf 6510321749)) (node (lf 3195139) (lf 140753461166128) (lf 3195139) (lf 3195139))) (node (node (lf 12416393365) (lf 1135017070347386952) (lf 12416393365) (lf 12416393365)) (node (lf 1581121) (lf 1080976068271767582) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 108861046964236) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 17181802604) (lf 3547567) (lf 3547567))) (node (node (lf 127555698213028) (lf 9297933711458680799248) (lf 127555698213028) (lf 127555698213028)) (node (lf 99740291179273090748661770) (lf 1008905279020646452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507057627309) (lf 8707691946493453205524) (lf 132507057627309) (lf 132507057627309)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 89619861585936) (lf 1335429) (lf 1335429)) (node (lf 90673421238059478307651620) (lf 7527091316375616405520) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464460) (lf 8855392024062220468288) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110620845065368920025317422) (lf 747680004737122326) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7453250302387237781643) (lf 105564055535646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 8264925054926368129048) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401685) (lf 10403102742) (lf 5973401685) (lf 5973401685)) (node (lf 7986913337) (lf 127554489745446) (lf 7986913337) (lf 7986913337))) (node (node (lf 117108257235091) (lf 1008905283517022260) (lf 117108257235091) (lf 117108257235091)) (node (lf 417835) (lf 1135001672419213342) (lf 417835) (lf 417835)) (node (lf 6376054863) (lf 1130537660177088582) (lf 6376054863) (lf 6376054863)) (node (lf 3522845) (lf 9003056044246666379320) (lf 3522845) (lf 3522845))) (node (node (lf 6509813777) (lf 131954482479190) (lf 6509813777) (lf 6509813777)) (node (lf 1613893) (lf 8264952087519248678956) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 82472901722126) (lf 16577798375) (lf 16577798375)) (lf 3457359))) (node (node (node (lf 4630683653) (lf 954870333050617872) (lf 4630683653) (lf 4630683653)) (node (lf 26941189349415) (lf 8855337954478412857360) (lf 26941189349415) (lf 26941189349415)) (node (lf 14295916691) (lf 9298239987019668127816) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662171696) (lf 1153030366324899862) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7527046280383705464964) (lf 123151745310750) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002857885867424645268) (lf 819738700836945944) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622395033) (lf 1130511269750145062) (lf 123709622395033) (lf 123709622395033)) (node (lf 1711436585663037532) (lf 1062950674377408560) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 47832447049751) (lf 1135014320695902262) (lf 47832447049751) (lf 47832447049751)) (node (lf 9224227824150015983770) (lf 98961818288158) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 876647) (lf 1130538760896692312) (lf 876647) (lf 876647)) (node (lf 3260711) (lf 9076770969544670511172) (lf 3260711) (lf 3260711))) (node (node (lf 1466531) (lf 7526956208386795044880) (lf 1466531) (lf 1466531)) (node (lf 47834058006599) (lf 8264961095818015064110) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638257865) (lf 118756785979406) (lf 15638257865) (lf 15638257865)) (lf 3490139))) (node (node (node (lf 4764917767) (lf 783715955561054232) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260750) (lf 9298167898639304491024) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319253) (lf 9298240000213807661152) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880243) (lf 101166076067876) (lf 16577880243) (lf 16577880243))) (node (node (lf 96216999387275) (lf 900827139401121836) (lf 96216999387275) (lf 96216999387275)) (node (lf 135802102669463) (lf 8265042148516679974936) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 138004279394352) (lf 1810587) (lf 1810587)) (node (lf 210014640521278) (lf 16375513136) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5972893719) (lf 1080969474624847936) (lf 5972893719) (lf 5972893719)) (node (lf 16980091053) (lf 1080969471201902622) (lf 16980091053) (lf 16980091053)) (node (lf 8929278100447367282850) (lf 90169349013516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359031) (lf 130856380121176) (lf 3359031) (lf 3359031))) (node (node (lf 15503581351) (lf 79170608807952) (lf 15503581351) (lf 15503581351)) (node (lf 12101532535098123534404) (lf 8855446057362144362542) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 68727060930605) (lf 8707601874500905631764) (lf 68727060930605) (lf 68727060930605)) (lf 3309933))) (node (node (node (lf 10268844165) (lf 1080953530968047640) (lf 10268844165) (lf 10268844165)) (node (lf 3691421747) (lf 6641602569237720039448) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1071941932995690510) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041811574325428) (lf 9003074047650059616292) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1543675923) (lf 878307492130979886) (lf 1543675923) (lf 1543675923)) (node (lf 4362543129) (lf 9298113859841822457880) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 891820488761327684) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 8560172056890246201400) (lf 3350935) (lf 3350935))) (node (node (lf 972878684850667668) (lf 1080976073842098252) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 141300197744825) (lf 123151745400862) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906676933) (lf 118756651761676) (lf 15906676933) (lf 15906676933)) (node (lf 3342661) (lf 135256305746036) (lf 3342661) (lf 3342661))) (node (node (lf 11745468587) (lf 7822203192758487072784) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 900819986804178998) (lf 1679437) (lf 1679437)) (node (lf 139104127393965) (lf 107762072190996) (lf 139104127393965) (lf 139104127393965)) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 878296495001272336) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307602444) (lf 8855256889685120040976) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920488879339946054) (lf 1135012667535835200) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1080995317913796782) (lf 10066722838) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5167521805) (lf 109962102112286) (lf 5167521805) (lf 5167521805)) (node (lf 101716973740197) (lf 7084360455804573614104) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106505241) (lf 1107970730551590934) (lf 48934106505241) (lf 48934106505241)) (node (lf 7852597337) (lf 135251071254566) (lf 7852597337) (lf 7852597337))) (node (node (lf 117110136316053) (lf 1135006073083625524) (lf 117110136316053) (lf 117110136316053)) (node (lf 1548459) (lf 900815587817930782) (lf 1548459) (lf 1548459)) (node (lf 6375989279) (lf 15570526312) (lf 6375989279) (lf 6375989279)) (node (lf 3522847) (lf 9076897063737167347768) (lf 3522847) (lf 3522847))) (node (node (lf 532497) (lf 1080987063388209219) (lf 532497) (lf 532497)) (node (lf 97926681079912863791333380) (lf 8855337969871575646252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 7969741115451901263886) (lf 16040911047) (lf 16040911047)) (lf 3424597))) (node (node (node (lf 1351813) (lf 1008913528579162128) (lf 1351813) (lf 1351813)) (node (lf 61026184060943) (lf 9298077826646756917264) (lf 61026184060943) (lf 61026184060943)) (node (lf 46734814781461) (lf 1080976068271849548) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363561) (lf 130851950936086) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1171471) (lf 131954482479134) (lf 1171471) (lf 1171471)) (node (lf 65424767508519) (lf 7379562404179991855128) (lf 65424767508519) (lf 65424767508519)) (node (lf 123159866572952) (lf 1130531060959739942) (lf 123159866572952) (lf 123159866572952)) (node (lf 14020088509751603462204) (lf 13153894448) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 100615582834835) (lf 918841539252813888) (lf 100615582834835) (lf 100615582834835)) (node (lf 8389140541) (lf 900819985864507422) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 1130538761970434152) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 129755660517446) (lf 3457325) (lf 3457325))) (node (node (lf 10773348927598900822020) (lf 8264825971336519286800) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768159698950) (lf 864786791738638382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080992019110461640) (lf 135249460641806) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3408225))) (node (node (node (lf 1368199) (lf 878307490654584856) (lf 1368199) (lf 1368199)) (node (lf 62125695688749) (lf 810731499300306968) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771141) (lf 1130493675819008012) (lf 134704738771141) (lf 134704738771141)) (node (lf 8389566549) (lf 107763145932836) (lf 8389566549) (lf 8389566549))) (node (node (lf 783705509597364358) (lf 107213927071788) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653869361651925158) (lf 7822338305145354944536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826971) (lf 135250333057072) (lf 1826971) (lf 1826971)) (node (lf 141304224686273) (lf 1062968266563715120) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 48932092846101) (lf 918844280247222339) (lf 48932092846101) (lf 48932092846101)) (node (lf 4228309023) (lf 954873077803057182) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 891789696731316236) (lf 7047258181) (lf 7047258181)) (node (lf 3522871) (lf 129757942218856) (lf 3522871) (lf 3522871))) (node (node (lf 15637733541) (lf 6420241635954756255760) (lf 15637733541) (lf 15637733541)) (node (lf 15638012103) (lf 8265006135112823734324) (lf 15638012103) (lf 15638012103)) (node (lf 139104396091627) (lf 828743699055116308) (lf 139104396091627) (lf 139104396091627)) (lf 3375473))) (node (node (node (lf 1253521) (lf 1134990677303123992) (lf 1253521) (lf 1253521)) (node (lf 16308936883) (lf 774702704026288152) (lf 16308936883) (lf 16308936883)) (node (lf 65426781003799) (lf 738675560972320788) (lf 65426781003799) (lf 65426781003799)) (node (lf 974935) (lf 11140464678) (lf 974935) (lf 974935))) (node (node (lf 12013723795) (lf 95663283527726) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 8855446045267516456984) (lf 12953526455) (lf 12953526455)) (node (lf 761933) (lf 972885282054144068) (lf 761933) (lf 761933)) (node (lf 3514795) (lf 1153030368606601272) (lf 3514795) (lf 3514795))) (node (node (lf 761877) (lf 5772001347) (lf 761877) (lf 761877)) (node (lf 1153027620231151800) (lf 1008922871206674462) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369543845) (lf 134149814779916) (lf 15369543845) (lf 15369543845)) (node (lf 3260743) (lf 9076843038133824847960) (lf 3260743) (lf 3260743))) (node (node (lf 15772016811) (lf 9297942718657935556624) (lf 15772016811) (lf 15772016811)) (node (lf 12249052438445024641036) (lf 100061330128950) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 9298240007368015970476) (lf 9076689878363098628116) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3473789)))) (node (node (node (node (lf 1597579) (lf 878300893047848976) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 7822284257551779889168) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322920488879339913230) (lf 1080973869248528456) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 131407344877742) (lf 7305739397988488773654) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95117487743115) (lf 10939383838) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 810731501582188568) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973385289) (lf 16845668388) (lf 5973385289) (lf 5973385289)) (node (lf 1693418338862825560) (lf 9076870032243798425638) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 7822230218758660702340) (lf 954863187500105782) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564843) (lf 1008901980485435422) (lf 1564843) (lf 1564843)) (node (lf 141302345490649) (lf 15973179502) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195173) (lf 9076689904751377694788) (lf 3195173) (lf 3195173))) (node (node (lf 10625756967207314849808) (lf 1135039060579942512) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 125908377247941) (lf 8265096202707324796972) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 1107963581577953294) (lf 15503777959) (lf 15503777959)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 1134996725959720976) (lf 13221601413) (lf 13221601413)) (node (lf 91277957943850287122169894) (lf 954842291611795472) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 102762974726248130400632900) (lf 123151745466446) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507124990184) (lf 1153052356557783062) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 25840603750411) (lf 783720904101576748) (lf 25840603750411) (lf 25840603750411)) (node (lf 93696104730989123407855654) (lf 864774697110732824) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778323) (lf 1130538757541249062) (lf 778323) (lf 778323)) (node (lf 139104664527037) (lf 972886377069330480) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 819738705199775878) (lf 954868685058244672) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 499757) (lf 1008906378532012062) (lf 499757) (lf 499757)) (node (lf 1990887) (lf 140753998405750) (lf 1990887) (lf 1990887)) (node (lf 3522863) (lf 17181491270) (lf 3522863) (lf 3522863))) (node (node (lf 1368103) (lf 783705503086919696) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 8855355985369596788782) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726091) (lf 8781695092272004923406) (lf 15906726091) (lf 15906726091)) (lf 3309923))) (node (node (node (lf 13355835527) (lf 107212584894488) (lf 13355835527) (lf 13355835527)) (node (lf 62125695672337) (lf 918817891967811608) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834406084) (lf 16845471756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664576213) (lf 118758262374436) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1187857) (lf 1008900885470511148) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 9298077831044803428376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 12349300792) (lf 2056395) (lf 2056395)) (node (lf 141304157569216) (lf 140753058463792) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 119307280507029) (lf 109964249710664) (lf 119307280507029) (lf 119307280507029)) (node (lf 516127) (lf 1135017065582231582) (lf 516127) (lf 516127)) (node (lf 7852564549) (lf 101164465455116) (lf 7852564549) (lf 7852564549)) (node (lf 3440955) (lf 17181769832) (lf 3440955) (lf 3440955))) (node (node (lf 1515685) (lf 7379472327789397770256) (lf 1515685) (lf 1515685)) (node (lf 15638143177) (lf 8265060178308352278580) (lf 15638143177) (lf 15638143177)) (node (lf 139104396091621) (lf 1098959680723877908) (lf 139104396091621) (lf 139104396091621)) (lf 3506547))) (node (node (node (lf 900803498022584452) (lf 95668450738206) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 8929043885775664726162) (lf 8855211858086892765208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 1130504671472320532) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577872102) (lf 7969822193439333613606) (lf 16577872102) (lf 16577872102))) (node (node (lf 3556941843) (lf 1135014320159031342) (lf 3556941843) (lf 3556941843)) (node (lf 106115288703129) (lf 810742494416699422) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980386013) (lf 1130538759554515012) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 130854232637496) (lf 3244301) (lf 3244301))) (node (node (lf 10551960982613777367054) (lf 138546787237955) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 131948912230430) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 9002983962463372509196) (lf 7047274567) (lf 7047274567)) (node (lf 3244363) (lf 9076897090125446414440) (lf 3244363) (lf 3244363))) (node (node (lf 59926672416811) (lf 810727102998806544) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 1080963973643943990) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211023) (lf 130851816718356) (lf 7584211023) (lf 7584211023)) (lf 3383707))))) (node (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (node (lf 59926672416805) (lf 9297969740255699828752) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464516) (lf 1080969471202017344) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7449927759) (lf 1153052356423565332) (lf 7449927759) (lf 7449927759))) (node (node (lf 13624254603) (lf 100066497314846) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 7527055291976643887128) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 1130537656821645332) (lf 1777753) (lf 1777753)) (node (lf 135805928259766) (lf 7969885243834116915238) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5704687637) (lf 98966985883700) (lf 5704687637) (lf 5704687637)) (node (lf 499755) (lf 94563771711518) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 1044943975603830854) (lf 6510338135) (lf 6510338135)) (node (lf 3277079) (lf 8781623057767711047736) (lf 3277079) (lf 3277079))) (node (node (lf 2080579601) (lf 1135023665269669972) (lf 2080579601) (lf 2080579601)) (node (lf 1630403) (lf 783720898397323308) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 1153055654421626892) (lf 7986798631) (lf 7986798631)) (lf 3490125))) (node (node (node (lf 2483134469) (lf 918841536031588368) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674252) (lf 900799095546380304) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7718232147) (lf 1080973869248593992) (lf 7718232147) (lf 7718232147)) (node (lf 62129722695729) (lf 8560172038198548529174) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 112711552868493) (lf 5771911198) (lf 112711552868493) (lf 112711552868493)) (node (lf 9002857885867424759956) (lf 7379517368183718068248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622493385) (lf 91269867372582) (lf 123709622493385) (lf 123709622493385)) (node (lf 2056435) (lf 12348489776) (lf 2056435) (lf 2056435))) (node (node (lf 47830836387863) (lf 1080963977066709046) (lf 47830836387863) (lf 47830836387863)) (node (lf 1400987) (lf 900818886352863262) (lf 1400987) (lf 1400987)) (node (lf 140752589668572) (lf 2097403) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162407) (lf 134153572876356) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 6715299469142098378768) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 7379517380278345973806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584161865) (lf 8560172033800502018062) (lf 7584161865) (lf 7584161865)) (lf 3391835))) (node (node (node (lf 2617368583) (lf 107212584501272) (lf 2617368583) (lf 2617368583)) (node (lf 855780147877691534) (lf 1080943082923016208) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 9298167936022699835476) (lf 134704738771155) (lf 134704738771155)) (node (lf 13651122103080490516530) (lf 972867685371478052) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 81604190059559036492267526) (lf 878301994438541356) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802102669491) (lf 900803493592891416) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810643) (lf 1269808) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 15570108464) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31337759301653) (lf 1008911880586788928) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980123837) (lf 954868679756480542) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 82472767504396) (lf 1925283) (lf 1925283)) (node (lf 3391797) (lf 1153056757825585222) (lf 3391797) (lf 3391797))) (node (node (lf 10847144912192639614982) (lf 918813493921300496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57730333745223) (lf 8855392014166615818286) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 82473304375316) (lf 1941613) (lf 1941613)) (lf 3342697))) (node (node (node (lf 13490069639) (lf 1008895936929988632) (lf 13490069639) (lf 13490069639)) (node (lf 11216124835161333678096) (lf 1080947480969068568) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9003002018649834291348) (lf 85221681004558) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980596) (lf 135250937036836) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956877) (lf 810743601377476654) (lf 9731956877) (lf 9731956877)) (node (lf 3825655833) (lf 954846689658306584) (lf 3825655833) (lf 3825655833)) (node (lf 6510321741) (lf 1130537659237564472) (lf 6510321741) (lf 6510321741)) (node (lf 3219847) (lf 1108019656671526960) (lf 3219847) (lf 3219847))) (node (node (lf 14563877013) (lf 112163272900684) (lf 14563877013) (lf 14563877013)) (node (lf 4362575921) (lf 1135019264605519902) (lf 4362575921) (lf 4362575921)) (node (lf 15638241477) (lf 7969885229540465754124) (lf 15638241477) (lf 15638241477)) (node (lf 3178821) (lf 134156391448686) (lf 3178821) (lf 3178821))) (node (node (lf 1400875) (lf 7084333429808762830864) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 8855446060660679245876) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 8781478922788425629716) (lf 139104127590605) (lf 139104127590605)) (lf 3539321)))) (node (node (node (node (lf 1597573) (lf 79169333739536) (lf 1597573) (lf 1597573)) (node (lf 90673421184014633310388236) (lf 819734302253563920) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854107422429315212) (lf 9298113881832055013440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 828744798566744086) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1155085) (lf 105557613084702) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 8855220865286147522584) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106603545) (lf 16845553686) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986815065) (lf 129753513033766) (lf 7986815065) (lf 7986815065))) (node (node (lf 117110136283283) (lf 1008905279020490804) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371881738282) (lf 810743593928343582) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 778327) (lf 1130538759688732742) (lf 778327) (lf 778327)) (node (lf 3359007) (lf 9076843020541638803512) (lf 3359007) (lf 3359007))) (node (node (lf 204817) (lf 138549404860502) (lf 204817) (lf 204817)) (node (lf 46734412161093) (lf 8264961094718503436332) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 90169483231246) (lf 15638257863) (lf 15638257863)) (lf 3539279))) (node (node (node (lf 4630814725) (lf 107212048089104) (lf 4630814725) (lf 4630814725)) (node (lf 34637904994343) (lf 9298059812248247402512) (lf 34637904994343) (lf 34637904994343)) (node (lf 16309182611) (lf 1080976068271784012) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792662138928) (lf 118757322850326) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 918828891648401546) (lf 123158389325854) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1499191) (lf 8264961083723387158552) (lf 1499191) (lf 1499191)) (node (lf 123159866671304) (lf 1130512369261789222) (lf 123159866671304) (lf 123159866671304)) (node (lf 1711436585663037500) (lf 1071957873766367280) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 84022336846697872777953286) (lf 900825483422752832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1548349) (lf 1008905279020367902) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1130533264412213352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309863) (lf 9076870048736472842308) (lf 3309863) (lf 3309863))) (node (node (lf 1351717) (lf 684626313432203280) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 8855256906177794457646) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175145189) (lf 127552879132686) (lf 16175145189) (lf 16175145189)) (lf 3539291))) (node (node (node (lf 4765048839) (lf 810737553325326360) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 9298239956233342550032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510599237829) (lf 698136016963354636) (lf 121510599237829) (lf 121510599237829)) (node (lf 9224480056519836713138) (lf 8707691955289546227748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 96216999387271) (lf 918828892922937388) (lf 96216999387271) (lf 96216999387271)) (node (lf 100617327796375) (lf 8855337958876459368472) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 130852286480432) (lf 1827027) (lf 1827027)) (node (lf 210014103650366) (lf 16509747248) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 48932092846103) (lf 1080969471201927232) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564735) (lf 1135012667535654942) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 7969732107153134878732) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 134154915053656) (lf 3408183) (lf 3408183))) (node (node (lf 100617059360903) (lf 1008885487810887696) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125765) (lf 9298167915131978907694) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722466349) (lf 9002749779680795328532) (lf 62129722466349) (lf 62129722466349)) (lf 3162479))) (node (node (node (lf 1187973) (lf 1080947480969371672) (lf 1187973) (lf 1187973)) (node (lf 7717969971) (lf 7084324427007554584600) (lf 7717969971) (lf 7717969971)) (node (lf 65426915254295) (lf 1130534357884059662) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 1153051257985663012) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 918841538044854318) (lf 10134659219) (lf 10134659219)) (node (lf 11511056563710617616408) (lf 1008889885857857560) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8389369941) (lf 1130512371275055172) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 108863999754296) (lf 3416479) (lf 3416479))) (node (node (lf 1269907) (lf 1135019267223158860) (lf 1269907) (lf 1269907)) (node (lf 141300197728441) (lf 131948912164894) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676901) (lf 127552744914956) (lf 15906676901) (lf 15906676901)) (node (lf 3162439) (lf 17181868148) (lf 3162439) (lf 3162439))) (node (node (lf 11611234443) (lf 783705505771405328) (lf 11611234443) (lf 11611234443)) (node (lf 59928551710789) (lf 8265042165009354391606) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167116) (lf 9002893894868871446548) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 783715955024183312) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 7379562399781945344016) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322848423038629232654) (lf 8855446067257749012544) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1080995317913796782) (lf 972859988790083606) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 42334217707533) (lf 109955995164702) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517816152213) (lf 7379508360984463310872) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401625) (lf 1130538756467507222) (lf 5973401625) (lf 5973401625)) (node (lf 7852597305) (lf 8781623047872106397734) (lf 7852597305) (lf 7852597305))) (node (node (lf 810731505810817156) (lf 864791194952532022) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548443) (lf 95662746484766) (lf 1548443) (lf 1548443)) (node (lf 778271) (lf 16846225512) (lf 778271) (lf 778271)) (node (lf 3178785) (lf 108864805060676) (lf 3178785) (lf 3178785))) (node (node (lf 794641) (lf 1135030262339436640) (lf 794641) (lf 794641)) (node (lf 97926681115941660810297348) (lf 918828887755554860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911015) (lf 9529851918) (lf 16040911015) (lf 16040911015)) (lf 3539285))) (node (node (node (lf 1613957) (lf 1080943082922598416) (lf 1613957) (lf 1613957)) (node (lf 25841409253391) (lf 954842291477528592) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327403610181) (lf 8855446073854818779212) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419347177) (lf 135249997512726) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 25840603766799) (lf 138549404860446) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424767508503) (lf 7527136356769936703512) (lf 65424767508503) (lf 65424767508503)) (node (lf 778333) (lf 1071947981182058534) (lf 778333) (lf 778333)) (node (lf 141304224719085) (lf 972885277557686320) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 819738705199775878) (lf 105564055650368) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4094074925) (lf 100060793061406) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 1130537662727225452) (lf 1876163) (lf 1876163)) (node (lf 3359023) (lf 130855172161606) (lf 3359023) (lf 3359023))) (node (node (lf 12148121765) (lf 8855121781696298680336) (lf 12148121765) (lf 12148121765)) (node (lf 126457260597442) (lf 8855301942174068244526) (lf 126457260597442) (lf 126457260597442)) (node (lf 1925227) (lf 8560262105793049591822) (lf 1925227) (lf 1925227)) (lf 3490145))) (node (node (node (lf 1630343) (lf 900803493190197272) (lf 1630343) (lf 1630343)) (node (lf 62126769446959) (lf 819738698689265688) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311307415701) (lf 1130494775330652172) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566517) (lf 108862657576996) (lf 8389566517) (lf 8389566517))) (node (node (lf 95667176464522) (lf 954857689941966892) (lf 95667176464522) (lf 95667176464522)) (node (lf 9076653869361651925142) (lf 918817892639277080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 138005219033136) (lf 1728715) (lf 1728715)) (node (lf 141304224555201) (lf 1071975465952673840) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 5973155865) (lf 918844288233209928) (lf 5973155865) (lf 5973155865)) (node (lf 516151) (lf 109956934729758) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 9395634188) (lf 7047258149) (lf 7047258149)) (node (lf 3178809) (lf 130857453863016) (lf 3178809) (lf 3178809))) (node (node (lf 1515687) (lf 6641602564839673528336) (lf 1515687) (lf 1515687)) (node (lf 128107668906181) (lf 7527172400960118521908) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873101) (lf 9932505108) (lf 132507057873101) (lf 132507057873101)) (lf 3408241))) (node (node (node (lf 13490135185) (lf 1135014318682636312) (lf 13490135185) (lf 13490135185)) (node (lf 12282388627) (lf 7822194189957278826520) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 1130493676355878932) (lf 52232641372183) (lf 52232641372183)) (node (lf 974903) (lf 972868784883105830) (lf 974903) (lf 974903))) (node (node (lf 14161207443) (lf 1008901984982138926) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719513) (lf 9298167903037351002136) (lf 106115288719513) (lf 106115288719513)) (node (lf 1024093) (lf 1044942876092203076) (lf 1024093) (lf 1024093)) (node (lf 3547567) (lf 118759604551736) (lf 3547567) (lf 3547567))) (node (node (lf 1279072875734794252) (lf 123151745400899) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 140750441922748) (lf 1080980466318344222) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892455) (lf 135249326424076) (lf 1892455) (lf 1892455)) (node (lf 3293511) (lf 9076870059731589120088) (lf 3293511) (lf 3293511))) (node (node (lf 8633859947400709554314) (lf 7084360451406527102992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285601153036) (lf 1080963973643878454) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9298226494919463764140) (lf 1153030366190682132) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 819744752043212816) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 864770299064221712) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 8265096218100487585864) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1974385) (lf 7969822184643240591382) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787531) (lf 5235040286) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025301) (lf 8264952076524132401176) (lf 134702591025301) (lf 134702591025301)) (node (lf 5973385241) (lf 1044925283906158628) (lf 5973385241) (lf 5973385241)) (node (lf 1693418338862825528) (lf 9076897053841562697766) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 954862087049461892) (lf 100066497577014) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564827) (lf 1080959575597105182) (lf 1564827) (lf 1564827)) (node (lf 141302345474265) (lf 16846274670) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227941) (lf 118760409858116) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 684626310210977808) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 1008900880974135340) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 7969822180245194080270) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473751))) (node (node (node (lf 11074183301) (lf 1134986279256612880) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 8265096187314162008080) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762089264516544363790356) (lf 131948912230478) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140753663541484) (lf 1153056754604359702) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 43432789794827) (lf 878297596391964716) (lf 43432789794827) (lf 43432789794827)) (node (lf 93696104730989123407855638) (lf 8265006119719660945432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778315) (lf 138001057775664) (lf 778315) (lf 778315)) (node (lf 9445872513900345131228) (lf 1062958370958917680) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 100065759912070) (lf 954870336271843392) (lf 100065759912070) (lf 100065759912070)) (node (lf 8389107757) (lf 1080963973643681822) (lf 8389107757) (lf 8389107757)) (node (lf 1892547) (lf 78074720927756) (lf 1892547) (lf 1892547)) (node (lf 3178801) (lf 8560262136579375169606) (lf 3178801) (lf 3178801))) (node (node (lf 30239724199943) (lf 810727101253795856) (lf 30239724199943) (lf 30239724199943)) (node (lf 126457193447558) (lf 95663283617838) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906726059) (lf 9076842997451894620174) (lf 15906726059) (lf 15906726059)) (lf 3178857))) (node (node (node (lf 13355901063) (lf 954852741401444376) (lf 13355901063) (lf 13355901063)) (node (lf 62126769446929) (lf 83568118448152) (lf 62126769446929) (lf 62126769446929)) (node (lf 8117540287063797563540) (lf 1130533258238197772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706483601589) (lf 127554355527716) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1140973581) (lf 1080958479508570156) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 83568655712280) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 16845832248) (lf 1663131) (lf 1663131)) (node (lf 141304157438144) (lf 1099008059235991600) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 12416393367) (lf 1008916274136809539) (lf 12416393367) (lf 12416393367)) (node (lf 12953575607) (lf 954875276826345502) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 7969822179145682452492) (lf 7852564517) (lf 7852564517)) (node (lf 3522875) (lf 130857722298476) (lf 3522875) (lf 3522875))) (node (node (lf 15637880997) (lf 7822194185559232315408) (lf 15637880997) (lf 15637880997)) (node (lf 1044953874296258756) (lf 1008905279020580916) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057823949) (lf 1107966880112836628) (lf 132507057823949) (lf 132507057823949)) (lf 3252619))) (node (node (node (lf 1138699) (lf 95662008287262) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 9297933715856727310360) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1130512368053829652) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805928259766) (lf 9076626837863919976486) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5704425491) (lf 819754099167117364) (lf 5704425491) (lf 5704425491)) (node (lf 12416622745) (lf 864785690750451742) (lf 12416622745) (lf 12416622745)) (node (lf 14832804045) (lf 13288824902) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 134152767569976) (lf 3244303) (lf 3244303))) (node (node (lf 253977) (lf 138551552344142) (lf 253977) (lf 253977)) (node (lf 581699) (lf 138546787303454) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 9076770938758344933388) (lf 7047274535) (lf 7047274535)) (node (lf 3375437) (lf 1153055660595642472) (lf 3375437) (lf 3375437))) (node (node (lf 24741897609229) (lf 7822230214356251344912) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960629957) (lf 8855446061760190873654) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 135249863294996) (lf 7584210991) (lf 7584210991)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p28560 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x43862a18664a1bf0a2408450dd8d32399280ec0612039436e1be804d078a11e41de8775026143662b8845520c13ebe1c28faea1af0aec86750d58d361a54726829f1cc91dd61548774877b161423c83b285b7166402b83bc85b30b6418d82daa1a700c407390a4a1a3199413a85f8a19f068486150cd834208c40e280c721971cac864c7df0dfd431e0058007026d43160038138a18715fc02581c6a1830e1c1db42ad834203b40a382b3038e04c439682a98fa21c1a09fc2ad06260aa209dc13f002604ea336c0ef022d19a627c84a70a4517e633685350cd117d62fc85330be942fe27e86d30a4d42f63fa87358fb61cd285dc6dd0a5142e62ba81baa16f0b4416681e48977097425d4fdb84ba3f6a85ac083015142ce27e86dc85930b24163832ca1630d8c16950af81de04e2856c5310a661852855cef91dfa188477d4de382ae054c6f150a98ada3fda77fceff1eb23d2434c8ef8a11f15f42bf8e849dff3bfc7a786971ded3bfe34d86951dfd34fe8478d3f01ca365a853c08301a1429604180ac8d0b1a9436f46818d0214f434250a39d923b2c3108ec6a14306a40e8c59b03a1427e0c7818114cd42761b09014a12f0c74111452b832e425a294c52b098a14a284dc8070ebf0c3c3b2875ea1330afc40087518fca1d4284bc18f0302299284ac5310c29424e1b08614a12306540c7818114b1423e07180df1aad423604180aaa11705c405550898856193a831c08301a540d68318ec69d5740d47555087835607bc0115085933e06144da50839f1a0c0408b5081856a071a83fc36106e141f600a854c9ef33de434b86951e153de678a869b1ef141ee2ca8612a0f30dfc02783b2a0ef09c41964f058d1a1a2c782507580820462839c1a90b2e1532521c05101d1281e5218a070caa27fa521c6570cb2290a838c44520c11d0e3ef8742a0df16a40e286190f7d41b63f4873e8ff71fec3fe8790a0d7004c00c80d2a0d307b41234c8799ce0a146435067887a41963f987958fca1e52831cecd0d123b3a830c38507b200dc1d3505f944641760c189d0a0b71534353864b09c141661bf81a10e4e1dbc0e386790765415e5258181170141563f987e38d421bc637887e2a0a70df41ca50518fd21dba0d9c19f0365413e0ca818f15814136029807ca097267c0c189a8a093091c30b50479366269c096899ea08b162c2da40b38cc61b0a057c0af001202ca821c4ff07361022820c6610cba153281fc6750d9140f619f85d10d65126627284990a351c4627985cb1f2d1b16801871086f7140c36241218d4a1b0c36286490ad6153208dc11b001604821bcc37b06220de281dc04107451b9e00286e70dc940e62e083eaa06f017c8084edb9f221eca755ced31d561a4c76d5035a06a3aa43488ed8a06b1a6c3478eb29d33155c0d94e7f8b32192416686829cfb09e41964dbf89fe10326dbce7d0d1e39fa6d1c69b0d223a626d0c0190271367e6cf8dbf1b761a6c6d14d9f9b4236dc3488d9e9b431a4c3478da0a0670e140d38043004531be0f682208f9f1fa43e74c6d98de31b427050318aea010c1d2502f8f621daa38ec7eb0e3940b632486828e4b03c419646ed8dda1c92046c171011940ae04480d2a05336a4813c387077140961c383baa04716542ce8248a03b0e1c80e4fa9862a09323c6cfa90f1940862dd8612a03f105c3c487eca03b16741dd501b8352074280cc0ef026d044e08681130045405e2a18666a02b07b4126501389fe117a808c599077f0e1c1df500f8b3a0efa37ec7df0df940361a383768f131ff43c447038fa21c0a3e5c7df0f95402e32486648e9713ec20446f78dee1d2a804c6a50d89401e3f587688f331ff43cc46f38de61e32399c7f10e6540167ca87b48f431ee43d050038de21e72800c76b0f621c8a7ffc3451f953ff63b487eb0f813fee0b880d29ff3195c19d86b09fef16ec2f84fdf9fbe18b27fac7490fca1fca7f9c7fb0ffa1d127f8c1ed04913fbe2c685b49fdb1594333853d0b693fae298867e9fd314f42a186129fcf14c429986129fcb144c7cf4fe38b2619fa7f0c5fd1fa618bc7efc7fb0ffa1f527eec5fd1fb71bbc2e687f50c5a1f6637987d88ddf0cf43774a27944e06045a94fd98d9a3f5e7c887ec9fab1ffc7ca8fc29fa7144c2fe86c89fa30d141b84fc386723f0a7e7c34506020dc27c5c2fd1f153f360d581ad06593f2e0f682269f930fa42704fc7862a09227e2c6a5069a17b43634fc389ee195c35847098fe21c227e0c1b7069208823a3c7f10e8d3efe1c4838b09c13ef613682909f77123421184408fdf108c23f46f980be0eea377c4f70b9a1aca25dc33f0b9a18b43ea87d70df21bbc3c487ef0d6612dc25d4fb9944e03144e24fb7832a060c4e24fb584da0afa7d9c4f70d613ec62b285b49f5f15c41d3461b8e3618663f4872681b3186429d861a81af035c00880d88ec71bdc3b1473d8dee1cf27d6c5ff0cee1b2a7d5c5fd0a2619dc3644fa98fb6200a7d3c6cf1f4b08fc40187398fb61ce27d1c5ff1f43145c3674f9f8bfa1b3a7cec3610db93e6e11f87d50e6f1ff439b4f9981de008a7cbc62d0d661f5c7cac7f10fdd1c3e3fe870e9f272014389c7b90e253e463fe87fa9f1f0c4c16a44bb8976106a7c6c2fb1f170d0c1b8470b8692088a37ac6f50e153e266b88d570c4635ca7c3c3e7080d) (q (ReplayFast.packedGroup 6 0x8c06e80e70e5201fc6a687eb005208241f886fb01350bbe72f80f50aca159c00183d50782058425984b509f21194216813881eb437c00181611c8239347228589009e06841ea83c11cbe0bbc6c78231038a1c9c3f4873f0d0644242da858d027604e407a82d506be0d8c1b4871715051a0e06e80e100fa00c46a642ef8006058485782ee8c97013c7ce42efa1be000c0b08e411c9a391402783d50782397c6e586830c96399c15a85870e4e1fa439f87570e02037487885b506d2054429e858b05de398c346827f046639a4732866704ce1adc3118e608e0301f401891108c9705842c684b3096a13e433e86490c961192341cdcb006e04ce03e80e72221000e86f8e411c9a39142c4804f06fe0f541e08e5f1c160acc8a187290e4e1cac39687eb0fd21f7c3e887690e021d5c37f87070d06153c2b385650ac639547328e612192372c8a080dd227e363c1188179219a032c00183ad026544fe0738d4d02960da401483f105de19641cc50c98aca39942b38e55028e445c01690c88d07437c720804f1c9a391470591430e5a1f4438387270fd21cfc39887610ef216241bf83d50782397c3418e6705b211e415683b51b96059c019914101ba44fc6c78231082644248228e62a27f0acc1ea83c11cbe43c42da853f0a82162c0a58e63026208cc075913f15011a0e86f8e41009e39347228e0b22861c9c3f4873f07aa0f0472f858d0b6a1a0c6c78231228b038c884c61f220b0da4133468387aa0f0472f858d0b6a437c720804f1c9a391470591430e4e1fa43ab873f056643c48a08dcb028e1a0c72a90d91cca0a2488246839c16393486f83d50782397c7208e45009e450c39387e90e7e16342da90f122821a0a878c61f01ba039c6a6836904ce09a4119820921e2398a341ce5f0b1a437c720804f1c9a382c8a187290fd61c046e58147005a03b488486832289442670580ed1c9a051c21981090512442280cc56520310f5e22b83d68eb31ff43ac830ea1bf076c72f50c981da437a1eac3d500ae0f5472f81e32191445688a90611ca944ee73185b91cc143e60d090f8a22f159c2b291171ca9432672b80551c82162472680531c160dfc02290c900d2015402880531c1639341ee814b1c82393470582b31b1e2a9c722823122762a12864ce5d08da43228a2ce65051210ec08446838aca192433586650d0609c41a582a2a19343248a1c2b3220545060b38467806601f21eac46707a916b6157868088cf037472280e301ca363c8318d4c87ab397c2d683bb870e163c1ea83ba88c7118c2638466a1e7013c879513f819a008a89ec345044144de6e58e4d1cca04fc1448a968b5b397c0f185aca26305146e550f7a222372a3b5c385074d16b63b585aca1e318c473050c9a1e20eca3b5ce4d02961dac7054f9da2061dce157813c8ed7050c38bc151215e372a2d6ce570b5a1c5a336d0c90ee516b62a78e4d03b63904722866d0b5a16cc1ee83db00f601e472e8e55101620242ac855d0d2639847328e691cce1adc324854d0b7616fc731823313463e74124466da26e382c0ed91310cd91c5e72b8717227a1dac70550198d1a39923b5cd4d1c9a0dfc0ed8e41009e19b42d683dd07b616c472e8e550d321a4c7328e691cce192480c876b0f621cbc87b501980520e541cb83f10866442c730466d9a9a19b44d58159227d19b67228e4d00de01d41b48ab50cda0c6c188835f154e406417182a3152d19b67268e4506d22ad47c6866d227f05cc6e5513da26e395a887c58d221d44ee85883630646091a89bc04d024639341bf81db1c8239140d085890566071c39887610ef20ecc2368e5d07ba44dc505912d06d2285a89bce451c9a01d4553912d06d22ad238bce5703b61c5c89b8e0aa2730714133906da0da1c9a89bce4d226216b41ee8e5d0d261a648848e66a26b3f8c73151319c9a44c40b08e5d0d261a647338e652267163488351319c9a39141b48e4113562ad40738d8f04622a141b0837122570c5412347179c8216240278e4d06fe0acc88187310e4e1d843f487790e2e0ecc236912b1cb944be29a867ca2570f747208e4d0566048c72283692256285c505912d86be0b4c1898370a25701d407384b51b1e14640bc819ca2530acc0e3511b870a00f488d51278826183288ac45708b2445472a5125859a04ea879d0f321e2161e0d08586a24716e42e9512181ba035288fc42d09c1447629f854100450b16162832c877b0dfc15d83bd220643c68788776a237100c1d2440188020fec27051198b120dfc15782cd2206382c398846d0ec21de41d951178876399288ac55d1cc9444e8108e62a22305cc6a650818fd61eec29745878b0e4202887c6931ccd056e0ad90188c2f18c42c5861687af0e141eb510da1c217ba885c6490d6e1992884ce65220f192433e510586d20bba1ebc04107ad440e0d08589038d4406097800500fe02fc06d8d8e87af0f5c1d350ff846643f673190fb8c6a39a287cc231038943de0d08589038e43d61578682a1e70dfc2c2846b07650a7e3408e66823b116414f811ca1e31ec439750ef89a2101a876c1a1078a0df42d4861f0c42398c87587290e621fac3b087bb0ed21de41ca83bd0b92399c29785930c8a19f2875c1a1038e435c0e282af1cce08ac874c5931fc6439e2a186148d0f164c34390e58a861872871c2330389) (ReplayFast.packedGroup 6 0x15f434b86911cca399c73484590c9243ec73081c71c16442439887610f8e16a431086711cc5071e0e48167000615f402980ef038e19c43f48e630f7e439a163c717053f075c72641c783421c9c3b981c683a30fa420641c98006153c2aa91148263000c72b8dcb03a207243478e670d02000c1e3857d06fe0abc1668e0b08da04c43ba83b283931de472081d11cae000c72e81c907820f1472a800321b2399473486891cce00dc1c2816b1b96327464d87d31c1603b434082af058e433c39687d10e0e04bc25984b5089e111428e84e101f205e46c780510112008c2a585410cf907260e88e5d0ef239046e58e57053e072470546718b2619f20e4c0030afa0ef47228e67039239942a983971cc6164c32287610e6243fa322c0030afa0ec63e3875683930ef473380ed000615f486c86491caa155401681c9055e44d41cbc1a1076107260018555077a399c2be837f219e072439490ed0fd639843b4856b1cd20e5c219910a853f372c0918003053e35322dbc7d31ccd0ec6119862520dd0a7e7228e5d0342000c2be837f21b239542aa802d053e0ecc3b887770fd61ec43dd87690f8a0e5c2d484330c4e39a473085b70ad61adc3228664853f06841d89103055e19e414f43b19cba436472a802d000615542be87290e6210d43f587610ce21eec3b487c70b6e39a20e4c1a1000615f41bf87c10f7e1fac3f486e50e0a1c9c3b78005025e07241d880bd045644040288d8e8ef3075c0e8c1d121b910e634d8e5c83a339340018e5703a20f1472a90d9219107462438e4d1b96000c72b857d03a2382c0b08bed1caa15548168e4103421a4473384350b5a071a21ac02d06fe1ca439887eb0ec21da43bc8395072e0ecc1d88439086a14341f184c30f3a11fa816c1d11c1639343e4c0030f92000c2d090b70b3643f25f6d0d907b244da0e8ce4d1b96395c86d8e4100aa395c5f68e4503a2363c071817914b601e44cf41d19b96393486d8e411c8a06a407680030afa0dfc81683d900f20742816d02d01ce43da86dc0030afa0dfc1de91090d2e399c39487311cca1fac3b090d90ed21f1c72a8555005a43b41cb8e61086643ec73441d19caa1554016911321b6399c2cd81d1048a398c31285a90f821fac3b483970876438a86dc2b721b5444e0e580d68eaf1d5c2d4502d800616840f28e4d00fa44dc0049113154e0adc733859b2059444e0e580d097db01ec03a8e4d0006395c2d08e4503ca43dc5f68d8f01c605e44e24bed80f601d488986811cce0adc23c8beca227072c85347938fe21e4a873c6210b51437686e8e5c8df3439c33e45c9834208ec0e245b780060df42aa83950a5e16a41f685b70c3e1724730856b0df144461be8396a21f06840e35109834215fc89450ff8b5a433a87ec0030d2e438a87dc56b221543c6001869521c740b473250dda1ba000a86fc68f1ccd437634d8e4ca19b068487150c98d2e399280cc4c30f3b1e743f287a8a01f15fc87c4f9d80ba0efa72fc5550af218942d44d4d9cca1f4c3448e668fa70b3434047c98d22399a3abc0030c3e189c31291131cc11c5e00186970d22399473386490e03166c33e46ff870e018480746fb8ad616ec37cc6b70bdd192e31385a8826303b40a4813087ab0f0481243b788921382156c3870df1000e72f80030b1e0e1c15683d4874f13fc23042ad87820eda001c64b1cae000c02a8e410b1201446c780531c1601141bf8e5f1c9a450c39887610ef20ab472e86fb0b1616347318e67082611e41da42ad8006015472080531c16001c00b8e5707aa0f0472f83c31caa159c15683a68df7000c0298e0b1c9a39140288d8f1cbe1bec72a806500d243640648e651b9604fc144814701c6269237dc00300aa39040298e0b1c9a395c2c480511b1e01141bf8e5f22861cc43b087790df6399c23c83b50826398c80c83d50782397c87d85b48df7000c0228e5700a6382c02a8e4122861cc43b087d300a2363c11885891cbe1bec2b185af1cc21c0420985b90c46183237dc003008a395c0298e0b00aa39048a187310ec21f4c39487eb0f7601446c782310b12068400a801706fe0f541e08e5f0b6a1bec32286491cca15742978e690c6a18dc89d46fb8c3e15342db912721f91a0e3f587c88007397c0f180028c97078c72f43d7841215641f8912282c741b4132413382c6449207ac01901b5000e72b80031cbe0f5472e83c31caa159c1e08385006e0e9c72680f51c9a397472f910f1c9a437c7208e5d07aa0f0c72a8e5f0ace0f047228589009e06842da81331b1e08c40e287270fd21cfc8a2413387aa0f0472e83c31caa372c01b813307aa0f0472f8e5d078639542b385b50c3e393486f8e41006e39142c4804f00ea0da41eb80e51a9a43f40418589009e068411981c50e4e1fa439f826303f202a21ebce4d1c8a0da430f90ff05df068489c42ad8b12013c23682ad1b9603d622d90dc8007000c72b40c98ace0f5a001d0df1c82162402781a11c9a0dfc1ea83c11cbe3914001816101ea14dc29c85631cc20bbc6c782310d06071439487270e561fac3f487df0ed21cfc37f91090c961bec6e580ef0066008c03f80c908261c067f38e628df7159c72a854f222e00b41cc464b86d209842e7826685df397c07a85631cc2159c72a85390a6e437c00181611c8239141ea83c105de03bc01991410c96))) (q (q (ReplayFast.packedGroup 6 0x439e0bf8b76a1c73f5c35850df8d4243763788800a1b7108c36890d58dd62012866d09b0da1432e1b08376a193124c7a050c386c20932223c44709c1080610086e4a17319ec36650899f224162837c51320b30d5c149c6770d9907fe0ff8292a07f133c22e503b866e13b404c9039820e05da292c4f90a4940c618083788e7b1cf43c7502d8f4220123adc75b0fed403e1f584e09ffb1fd43a683f69fa3118422e80410f0d3f161ae817d0d9a048c33782d69f33072c123405f80be409a782c35f05ee0dd274cc561004d39fe0ac90ae9cd326bc4d180c5133d399e02c8f989ccb16240e24e63865a03c413e45bf80b616fa07ac05901ea0502730c05d053d39762ab80269caf15d402183a89cab0d7c7c5464f810e193a726c5570af218945d48026821304240da43cf879e4092722c4570c891eae02087aa8e0f1d343834e418b064332705c2870abe06d2208c27105ad042620881089b9705848264db786be3e326d1c0750969363e8298ffd0b51009e01382050365353601682850369327602582b3221d1c5e3ca871699370d247e54bed814e102a5ecc3611f192ea638e87c10b511ff627c845f0fe3133c29147eb808e08c42bf82ee8f63162c3d84721868a0dc418e82268e07426c36543bb80ae0eea208c7030e41102e20584c908211fa62f2863c8b7f09142cb901a88a710bc32680f8876f114c1db421b85ee0dc2042c21b0b7e02121b9c35f06e51f9613882a283eb07d42a647df81f2008a3eec67515bd1f6e22d83a883ef14ec2f74085810a07da3e9c4fd08611f461b08374829f053c15b846f15591f2627d84068f8f043c07c47c58c9219c23dec0370f77159c1d247b989a2149a3dbc18517b11ec631a85b48f5f2efc0968ba88f5b28540968a468dcf09dc07c40ed89f61024040c4d10a450096076802501021b9a3d5c45b1f5d1ea61f4808c8f4f021c1fd864e8f4b011c807479d8aaa16a2065c0470462071486580ca8f0f15b41d24785874a11923c0cfe720891df67f486708ef31b641bc47778ffe3e5437747758b1640823b9cabf030629921cbc57f072d192e2a8864a8df3164c37c47719b4636da1ebc62307ad1dbe02791428ed31a247824765833e3a62059c6a501651d86287903e8363067c0d841b5833e06d21ccc37d073107060d081c087670dfc1d941c5834207120e1c1a103850ed61bf83b48eab1d943aa47158eca1c52386c7650e191bae3dc86ea8ebb1ee43db475b8f721e1a363c7b10d8d1d5e3d887768e9b1f6c3c247498fca1d22374c7f10dd11b963f886e48e631fc43c046fb8ffa1bea393c7fd0e990f963ef83e48e331f7c38c46e38fd21b8a323c7dd0c8d14be3de852e89871ebc26147178f52130a383c7ab09851bee3d284c28dd71eb426146e98f4e130a1f2c77d07c90c3e3ae830e8dcb1d6c18740058dd20012371c6e300091b1e37580048d87150c2f846c1809e440a35fc1a721711a5635390888c9f0e2481c437b8d4a0dea322c385207517161b08fd081f305bc07c45b78d4e193a0fbc1ab03ed0fae1c483ea8377069c0dd43a3870a0e8a1d4c3850751167635485c488731a9436144358d4a1b02218c6a50d7d09f60d6827c87ab0e2c21843b98d4a1b1a1d8c3411f650e961c283a487430e141d042c7870a40c20adc5031f890476191831d05a9000e0018e57023a013c1638e408007056c0298387000639741e983b88453187c309400382b6000c34d868f0d2a39347338e7f1cc9056e1d880551c16056c0268e570b3a409400184351c9a382c0ad804d1cae0f4c21c415b886a0ec402a811d02b616741ea4225844a0c54114443583ae0ec67058e4100960474001857f034216dc1e083d11caa155421a8e45072e430c73187310b2a1d841d844359c163904025811d086a397415782bb1cce166487845b78096047421a8e5d00ae4094001859921bd10d6025811d077b0f4c1cac057204d056e0ad90dc83930064054415b823a000c0ad81c71cce15ec1ca8e63039239041cb8e44872b0f4c16dc057053f165481241c987a640720e3c3d302630e1c16d411d8006395c0e4811d078e0f1472e8e5521b2399434b86890b6e393208ec1c9000604c4726811d1cba1a3c2db411d9c8a07240988e4d023a372c0ad80031cae15f41bf81c71cce1a247348e6521b23954016829f1c820e5c82c8e630fd21d9c3df83950c9616a41f68e610c3e1bea166c5bb0bdd0a7e098829e838f04c472687d3039104c60e481230262000c72b857d0d361a5c34882e71cba39940ad90d91caa1f2472081c7220610d46e541c98262382c8988e450262050c72b800303920f041e383c50dca39720e4ce0b1cae000c1638e41077a399c166854f0aa615540e48e651caa397422d864921aa19aa166ce5700060ef473381310afa0dfc1cb8e630b2619143b08731220604a41d987770f621f1416647058ada446a0adc0030aa6155473290d91ca904c672b8003026239741e3869b0d1e393473381d71c82446434041318262395c001816702b60f041e286e59caa113e22b84b282b704c40e48e57058e39040e38e4d023a382c1de8e6702b61fa43df8e45059b000c2be83970b52398c30f859321d619143b0873082b7071c726811d1c160ef4733872721fe000a08ec1670066000c02980ef023a39943448e67059a056a0e3c1c90006) (ReplayFast.packedGroup 6 0x1ddc52d46f782a60b7c39b8b5b1f6e2d045a886f682a71cdc5ad8fb71682054c52d889316a22d62580c28102ed224e8c98a5a82a71cdc5ad8fb71682054c3bbc1930def1de45ac41539f6e2d048c88fb716821ddc07e8b0102a62d7419f8677232e040432b826d0ded1dde24b8b568e6f03f4580815316ba3edc5a087370eee465a3c7c8010fe6416425b86b28eef0b7c2e6833f0cae1abc3f9874906020bd452d8b3502023ef239bc15316ba03f45808fb716821cdc1b8836106be2cd43bb86770f1d1cde07e8b0102a62d7437787ed0e6e3e44188831311262cd48cd82d50cde3f4c5a9478f962a1e3c2ff86caa33706f40e58b150f1e07a412a919aa253072c124489381fa2c040a98b5d0dde1fb47c8835711252d5613682e3051d054e07e8b01067a054a2d1c6d506f1054e7db8b4102a61b5c2d14b51832e01d44e24b2785fa0de20a9cb511f6e2d041a38503087219445aa8b1523461e3c7db8b4106f23edc5a082df06020bec17a8a5b164e2cd433b826d0d961ffc40087470de20a440a986a096ab1c545a04b519f6e2d445aa87ff22522d645a086d7068e07ac59a83570cee0ddc1b08b150d96468e3058b52a33717fc11e512996aa1ffc7db8b410326296c1a3821b231a2cd25aac0fd160202647db8b410e622d5436b86d516b22d6c27385cf23352d567db8b4106f20c0452d8b5509fa064c5ac4b5581fa2c047db8b4116aa2d647db8b4106f20c040c98a5a96ab1c241a386d7013213d40bb83790602296c0808103164e02cc5aa4fb7a2523eda8d0c5d109e61ad28cfcf911fc940f6279903ca33b0c340fd828ea3370fdc1f18b52a3330f8c1fb512980ea44a28b0c423091a11fa7efc3510fcf17f42898fde81fb03f41b29161224d1bde14886a10dee1f9a8cac7950881458603a8fb701f945161a891258a1e4582880c651076126ae1a886cc91273f945a940fd935603f42d1cb590326065c4e2807514b5086e1af821a81fb26ac5a0834522022d7436b914509fa2d6c21c865101fa2cd40f5c35f06ed03f68a98b150bfe1e3c44b889303f219dc36587ff10021d4437880fd164e06fe17d837881fb1d1c19c826d05c61b941478291057a1a7c0f5802b01fa06fc2d186e30e3606ca880c9ab1682465427b8341068a44042e283710ef22c543c7835f16b617fc59a86770d961ffc7ca86b30b8e44940538720a20326ac5a0910123230bd459a510193560b7c5a0919114b644048cbc2fb164d440627b9100a32b26ac5a089c5031e296c8c8d19116b6464e1808778a3230d1418085c506e22c543c7831b06be17fc59a86770d961ffc7ca90ed07623f0c5aa8651228e2c9a898d02d08fd1f5e7ef862d097e44c43eb518f85ea0dc28c6c50b20b1462e33b86a08ff7108c246867508821fec366518986ba45827ecc51106ba19d47ec90eca30f0d348a2518589f6148a8bec0a322f93e7e28a835d1f3d460e0db82a2a30316442da517f8bfe1b3a8bec09d004545ee05385ed17ad45e6268840ca2ef15b43b547978dee1e5a4d5c183135545d628b9058a2e7135c206517189fa10e250bc3e307e526ae4d5817f156a060403a8a16a2df06f415e515b8676456a8a2c4fd228945b62b883a4a2d719dc36690dd0d3d45a60c18181142d459e21680f8a2cb1c343cb51458da645128b1c6d30a51458633a86cca2bf1fb47fc515d8a2a03140be515b85221d248acc7f30d6128ae0c28181145527e61a084f70b8e1aca4d5c18113f226ac03a81851455455e0db91550d6e088a8aac1b70549454e1a290ca985b06146144c21830a2fba60fcc1f07622fc608a8bdb8ca20a9a4fcc9ab206226ac18086d90dae145c1a289f9185a0dc418d835f17e241643ff8f9507623f0c328865517b60a9c08a8c2093f3171428b835d13f22b1436751519f16453e08a831b054d27e636b89f9030201d4517514387c6106a4fcc7ff1f2a27e41a084f70d66171c3904bd7810210324fcc08f0ffe3e54384834506e20c6c8a68bd7014e0d040c083b11f8613dc0bb8651228627e28a6c4f30b96452e1a086b2a28f04541534bd79f2a1c241d88fc3068213dc0bb865117ae450e07d82a69937016c0114bb98bfe3f7a562c5ff0bfa2ee24d5c17f227e05fc8a18acf068a0d7428b81811356451c562837706f2432c1af8a85154e03643678ee510021d443ff82df05f619dc54b826d06721b94564c22d05792b168a386d715a20d0427b86cf0ffe3e547e183b10d662a5c32a85c70b962b2456284f9014e10340748c9b07d2452602880daa28f17f4563514382fe450c89f51458bc640228a1c3450db20ddc1af8aa70cee04ec3408acb025a38fa89fc185159944ee3fb875d0a3544e633b90df20b144de2778ff8a26b19dc15f4fdf9fbe1b3a898c73107ed449e89391298322060c52d5127956a05fc5a0512596b6172c5a8511b8e7208f2866c67b04da43323c7c35b06ba2c5238ac347219511d606285150c16106c3c5878f0de61ba438a880302fa11d436851198f1a105288bc513222b0f8c2e151138b8e0fda885c60b0d9d44268758414a20714ec2da510184da0cec32b8ff902023fd67fa8290a1ff1ffc87ecf951ff1170e367878d0835022e113808b0b860faa155c2ab0646088a84bd09706e143ee0478176a1ef3f5c1d850f189de195435850ed8caa0ec2875c78d0da1)) (q (ReplayFast.packedGroup 6 0x34728f8c2d30d0147be06b89eb18d247b62098cfea3d7163c8605049864e0c7c824507d802e41f265bc5810b1232da829d053200206ca8f4c773030a29628dec619237935362b08d4ca3cf041c08189a4a3cb069c01d80229ff7001c7fd51e38aaa414a8f0c5831c82071411d8c66a3bf401435951dd996208c463451db830622824a5c183129547664488199115d475e0cb8c2ca3ab20c40c088aaa3a73fec8e8c0e701c11ebe11d84130f5e2c5a8e7c17f13914736003803101c1412e848904a8213157c1458108a3970c9c18b8171015602bc01d822280c305bc0b881a900c2008a8e4c4df099a05c405780a9007a101a8e3d11d204947168e18b4502fe2ae28e1c1910306297a8e0c00701b546fe0bf89cea37b331c68e8e411961452e27b914aa37704b433d8c94a373214c0bf888ca36f279c0c189bc992312540938c90985b30b40cc8183139d46d672e91b198da09928cac62302c708cc0b18e4098b316b43604c4f81c2313c62c80df00a2319a627c0e501c601446274881830a2202683c62512c1278e1b889e299eb05fc4d04ced830626ea616cc2d144133766768cdd078a0f246814ced99da33dc1e38cf499bb33746834d29882623c2691c17f0322064c5a54cdd878634a2070c0e119ba076c68a4cdd81c206a48c88cf10aaa316c2078cdd0b76137c2668409198e0c9c0b7831702e2074c1108003004e1c743e0919500460e1c29b8cff0be60f142be861f0f39337607081a92322331c8d881d703a6316c6788d1d1a2a33740018e4d07920f146888cff038e1a4469151b183b603824a5c1851295185e2dd8616a32305bc0b88385006e008a819c327063e464243dc07901f92066435817f115d03860b78171206633fc1c380e1034e00d401140e190f6316c6638ffb18d2038440c503398b6331c07291b102de05c443d9033236a33c243dcc5b198e0c9c0b7831702e208840018205232a21ea8cdd19b10f146d60f080791a2a46ce1e280fca3633fec40cccb118b6331c193816f062e0c7c0b8824718d208c440c8817004600d41108003040a27528d7c2210be94646124919099d70da467551ad862e0c7c1b849e3a35a278c4ed82551445278e128825713c546b64ea91ad13e5405e80b85f0a35b096c4f351038ac6440c2f951ab813229f21cbc04f072d46a63198593204141ce2dd9072a34f0b2c33f51a59156060c4a3511d82de05c488e51a38a7617da207c40f18b64656019817319011f363e6902f20a531b638e874098c7318c11a8231196d318e26f84d5099a136c631823318d946460b880da881f331c68c840f0412316a207cd19062e0c9c11384df099a4654207919102de05c446788d1004546468c88c5a90f7468c011887b00ea05fc42551a390f201d48cdc17f1091465618b8327044e137c0b784cd02e20e140119195081a233c03c8813012a316a8cac17102de0e14011853909be13348ca5197830a23728cac40d07492ea65d48764a3230fc467848bf82de05c445f88bd004502ce280834b016546262eb85df0a9945a60e6859ea2c306ac0d48246a27f142c27586e8a24f0e141c484069f6f139c8cc421583d202ec10a4fa38a7a14c4335479f8de61e7a10ac25306b6182c7d3420f842a0c1c1074c2d832e30ae0c289c282a7072c12540fd81fa054c8934c298b7a0faa612c423091e1102611c64f09c130862798ffd2341224e1ae889286630cc41288c22849f15cc0dd424b849e0c74125415381fa30840a94c2383d20842610c07522d1307e2f08406972b14448c44b4188461bea563c1cb05b128be33782d4823b072c08e824893bb173c7ef47b78cea458239bc6570cb2308a07ec0fd02a61cdc4ee87b6945b13f45634a2b8bf606f4513c3610491282e2748ff88f6f0c043db8b950ef22d023dbc3011416289c51585a3145a0d0c3db4a2d8602086c1b8831b069e1edc19e8c21030a145c33b8c2b0d9a1ffc7ca90f1183d28ae5138c2c9417282c513d0310db2060403a8a2c941706141808c290b4630ac1ae85171f861fb47c886cd0cea30924eec1531f4628ac0a987371f46282c51780fd02a63e8c4ee86ef0fda3e447cf8a26945f28bc514c3470dae3c12505c1531f4628a40c08a0a945328a42fe8fa3144d28be0c08a2e945303f40a98fa314523eda7dec34720113ede4ee8b5d0ffe3e540c089e906c21bbc5178fa5868e1b5c1bb4a2982a63e8c7d28a5b030228a27d2c1531f4602dc7dc49dd8302277252dc51706ba19ec52d4fa380ea1cda7d0c34305fa0dd27c9c30120fd2e4e8ca87f296bb0d747d04b59895214a25a9c6db06f12d461ac8fa2968306145c94b35818a1cf611f873d08352b3e1b08f8a95970cf481d865b0e1a1fe48d04ac78dae4022562c4f30d6529c633b826d21361b323bbc1fb05191cde39b815301fa1ddc0bf8a71158a2b4437787ed1f223e7c5634ac586ba0d1c36b90cb158e2b145428fe503d209540628fa48e770d0c1ba473782a61cdc0bf8ace8e6f054c3bb877905be1b6429484870e760d1c1a1873702fe2b2c5688657162b19d4553d05507612a5e35090dd0d991cee0a990cb06ee0d7c39d817f0a2e0d745638acb150a19dc062860b14b704b436888939f2605f23bbc17f227d1cee0bf8aa68e6f05fc54b430f8ea20c3a37bc7130e75054e7db8b410e6e2d6c0a982df0dee) (ReplayFast.packedGroup 6 0xde2926ceb1202e3ab23f1c7f305d61f8a925c035049d49261ab867b2132327a80bc56b202d0b3e1678246a2d745ac3fa524784ee0cb2922c5fb0ec1490e3f68fc2a48306bc147523f9f8648f67eb9124a11342247e146a184da1ffc40087470ea21bc414882bf02921a8291dc033022d48e62988666a46f13dc91ad0ff22e948ce2b28666a46313dc8ad522f8036003405551f98cee47e2916c361191948ae1a88fe48233001c08c522986ae1f9a02dc24d0492016c8315227803a003c05452258696198c28083b8a4470d0c83f5221825204945bd50138736404a90fc56b0be148760d581a9049118ae3ec862aa17b42f4109521b839a092a90cc67b0da1485e29d85f0a1131fb42899088807700e401d813ea42b001c06a5213a05a11ea908c123037a0b4a39ec35b0176182c28983e30e79483e19f8211217a1ad2906c1e500aa406a905c033023108e61a98f910e4e08e43ac444389e2110a904c35b047f17fc11f44438206127c221520789fe101a23fc67908461234096847e8faf09641ad85ff0fad170e28985c2a40b014402a8246a4070d4c7d65201820630928ffc53f0a8a184a8fec00f0042046231dc6d50bc618ea1f7c3ef087947ee0f2863706f147e633a8bfaa33f0d5c8cf51f78ff21ad28f9d1f3044140368068220a3eb1fb47c88c9ea3df16ac2a6470385621c0a8f2c32304414786018807ca3bb03ec15151d78b4e18ba1eac3d509c147561ad91248e070d4c15a82370e0504f6029813ca143079402a90a08fdf00cc09f448f891e1fba8e9c125057d0b7609182dca3a304a433d82c0a39b02d40a9423984721b2a8e3c115027d46f60db8224a343179411251578696455a1bdc5e106f546762f28222a217144c8855181898a45e28bfc31b05452f6e18d8bda84730c3411c82bca2f740f43ad8f08a2d702543a69198a2ab13fc7dc510d8736102a784c4f30ba23c2287cc34906460a5c11041f586460c5419381f4a1732bbc0968a64a1630c8c18a82a4a1172abc5fd81271679414e27f839b1cca1172824d16f0491411608a8f9883eb3f340fa832ca0670e141c383de9fd714d47f54f7986923de2806c1ef01a93ee61cd84069f330e6c25584629ef3088c14ac29506593c2604b919886631cd41984e7f869206dc1554e6589ae101a562c5cb1589183e30786110a9934561ab916a9a230cdc8ce4cff89fa45ea67bc35b22fd13562af84d48343068468a4ceb80b6474a10ac513042933761a49154999f011c87c43e587020f9265bc517196d327e1ab8c9e998f013c7324cc380a639fa306c33f234116e620986230b0208d42dc860c945b3de434486910d1e3c223edc5710fb51ef61a38a2c8d7f0f6c3de404380861afa65bc35d0d9932c61a581150cc60a9a653c1cb2161327e28790b8993713ec2904c91863a0c441114c8d8daa4032640c3631f31130e1f184ed0985319e1918313036e088a631c249049a020c64d4c5b866a43c2627c5ed06f50ffe23886e885870fe41ff84e085830b0c18482c08fb701043ed49e980a603bc397c159027917ae0b7817123c9176e2b5910c89ab0a2c0da406180b2036a022c05123a1009668c8025008a018403283c1239a038488e8705204a33fc67883c31a21018643d804580c203848e68d19198601141e0908b080605c405481f907da33c4035c9e3000501860358045804a01140708c4f063e01541938051048e1cbc02989e913de26f40348c91134501168e680251a3205c40548cc30e0a07e4030911d008a015c02a800309aa33742c58c6689ab05c405481f921160fb44f18cf080c334648e681710e0a330c012816f09aa13342f585db00fa318c1c3806100460794180852318b5318e8458d1902e202a40fc83ed1986009466e8ca7193e33dc4f1c56113c5176e8e6908b1a3205c405485db03f247d4022805500a2412463345eb9a3247348fa908b02e202a42f585b498b7475c8ea4025804a015c1e991cd238d23b605385ee876b01f40b581e4804b0ed44768d19004a038438280fd034333fc1e28cf0804b33fc0288c6911da0ed4663831f00aa0c9c028824700a601148e68d1902e2009465b8065189e1c1405480ab198633c40fc83ed18c500961bf8d19078a33c46588c8d0ada418438281a10f4a115c62d8729004a320265bc0651f7227a21dac3b51a2923b61da83d9239a345465b807911d9330e0b88cc291db34640b888ed1987087c0544cb791da0f0403c8ca782e202ac1f680a903f233c4631c5550006278e017905291db01ac070472fa3ba331a1dac3dd1a32158c476918111da34642b1904511da34642b18327063e09241da872f00a2318c65389e300ca313c193831713aa078411049e3989e0c5c18f81f900ca078c4f14ca78e5e001c0b88ca703f201940544ca79a321cbc00380450e0a0194633cd1902e202a410f800319e21d5c8de871a8eaf00bc2b081b28e5f03840188d1911da158c39743b5864e0c7c1248cc3194e32dc1da80e100621cbe88e85b4876b330c0278ccf00a2014c63391e11916104c11d872f162e1d5c03483b5024e2a22476cd190c6218dc8f781db198e40cc193831f049203840b7831702e2318c018837703c633ac47588ed004547be68c800723de01948fac171015247ce2f280aaa3df3464318831f064e313c0288055048e331c6318a4323de)))) (q (q (q (ReplayFast.packedGroup 6 0x3194654822b0492164c2ba8cad23c60fb41b4822904ce098c07281f921a6315a654ccaf01fa0124632807901ad2ec65d8807b15051a3e0e981dd0d1e3164971804f0d22343a62cccdb009e32aa3b8ccb3009e3402347c1d303ba1a3c62c46ad8ca2171c356468f877a1a3c3b84c83864207741de838703c21aa4353831909a6132c0d385950c2615342b7864306e231ee29186848d1f0ef463d868f19d131ee1de82b50d3634b262cc1d30ece186462c81c3196531660e981dd0ece1efc354822b18b232f41198d390b2a187262cc1dd077a1a3e348868f19c11efe30c8ca9197e1a4466b869b1996071c62c8cc48ecf07740f086a50ece1efc6668cbf0d2e334c2b9869119ae1a6c66590d91982402c2aa8433222211640168c7a8f7f07840e981dd0f7e16a468b4bab8d4e19f25d3c5310cf92a062c9861c8aeb1aa435381a7070a15d42a6479d83c2345a338c22b0c39055665a82b506520c842ca82491a6208cc5d3807b07a62eac5408d2b08de055464989e91905192e1c38cb519c61aa419484dd0d4e0cac269832109960c940d3857507a2416c2a68d3505aa165415a82491a6208cc5d345a98d52137419584d30996069c2d483870c9615d482d8ce68c971aa43258cab19b215fc72f879d19ca187c83d464b870e1aa426e86a70656134c26581a70c96416c2a685950ce21a4467e46719cbe1a4469c464b8ade15cc325857f0d2e32ea325c64b0d2e34da2d4c5a925ca15f466f86a725ce1a443388cfca5cf1e74348861f0efa34922bec57d0afe32ba972c6a90d4e069c1c285750a9a164c67352e38d2232f2673cce719df1a6c3478ce899cf33bc6708ce921b21a263448ce699df1a5c6778d0d8d2234b2677d0d90d2234ea2d4c5a919b6342c72f86970d3633bc68690d91a0916a668f857d0c4a397c2d4855319e6337c34d8d1321b2348230dc589199e186c3ab5261868e49820d9c20703654b8607187ea9a9f081c6a752df840e1d5c636cc6d04d10b3e19182cea5af179431f43ab87563cf2836c04f04663904836826287573d4c1d592d6a5bb013c0b152db80a201f283cc58920f11f361f880290f9a0f5a96cceef07863baa96bcf2b07863cf2800c02f20014b561d68c08a5a70a1c79352d18ffe3e548a552cf8bfa2b928d5d1ab15b504660098118a59b029c1125001a0020e62930c6d70871451e136926085e709c41799146a5970d1410d5137868e1b541bd509b8dc2313a5c9c1e9213633da32dd1370cb62e4a94cc35d02f94a5e33a848288ff144423f526d86aa4a5a928c2f924a14876285926ca2170d6c88544d580561352217c27b085d433619380250b8e0c5c1134fc58a2e3f12631d21d18c51fee28787fa9d2f0d5c8664a7186ae29c223ac35d08e939de0c28193108d36e60c98a569b330a943d582a29b2b39dc6ca8db90466366273bce97253239da964c33f0d614b1e18882d6a547066495152c58022001c05852c38ae20ea2960c011000e02a2954d2a908c94afe1a583b8a57b0c6c18882a4a14b069c85252bb9bf205cc6b747c7885a1f1a95cc42d0281114613a8450a56708cc95950a58356088a01dc03b21494ade2e380248c8b0b1c1d086450ae204fa870c56b21c217da95ac555072d4ace2c182eea563159c3b552af9cae0a92956c1850a3214ac0c9899e8937124424d8b72a557140c20352a9858e04fa953c0a500451f1e13987c6a34714e42a385f68cbf14c48d144518cbe1a52223c451088d4a963c9843ca547061444642ab86920aaa950c1850332064c52c529f8ada0e8214dc4a305351f7e0b2815f0fbd4a7650e865514490a6e248849b15cd0a5614d8294a53719545534c2b832e06646154e97846a08c474b529984763b5a723c53d0a6219926accd590416391a610c5d1067e308294bc511025a05f2315c62b10054a56584817f14f54a4e280904108714a468e9826d24f61d3a918ccf71fae2b1285cc6572461422e7eb86b2988f09b493d4be9a172422a5f1cbe3188e2fa25f1c65717c509f617a82fb04f94a3e02c8138a51b15bc0dd5221808606ec2b78406a173488485c528b8d2e3d7290ac00924294a26004800701a5457e0f2807b0b69439628980bb21c940e619c84f120713fd67fa915ea50b4a149435251826a4942943c19503022d2a88ac5130bfa4452942c379060214aa941d0dd0d454a060c08b1ca4ff04b4924473b85f61cea5f1c65517c549de2e692769feb0cec11c46b59fea1ad282dc59920b549f618085a2a4f707a419b86e4a4f313cc7fc52778cae1aba8e9c26d05c2474a872c60b22851ad619d86b48e6714f4872428381b2167a106c7330dca0a0c10650959fee16ec84a42cd9fce0b32627c34d189d49d61a6832ca3df16bc8f7527380360054068475b8eb6466290cc2e1057d0fee27f84e107f61192623c659188d0a3e136828e8b6f072c1b18ff0885f10bc2db509986ae486433d8129213149c62a085470c2549be00c800b015549b62878513187949ae36d9152a31f0d7c8c752198a1e486211cc26d047149a619d8ac4a4cf069c0d481e4a4cb17f45e05263806202aa930c1292491497e1a28376847319dc11c525d8bc210c292dc31500b5492e92581e4a4b3041c32c8290a483194492052578c923e8c33f5253a4a6320292ac24905f2494e1918ca6a4a309dc653524f85ea) (ReplayFast.packedGroup 6 0x205640a8cc50b6632a240ac815195214fc29b882180f216d240ec5fd114217fc0c588f122a624ea40ac5450a7e20543098ca90a6e14a436b85b503c6076c03d8c6d103a413c41d481d903a24ec450818b105520760e28387103a17f479b8f4d1ed243cc748481d8bfa3bf240ac1c5102a258440e80791075207640a81c512c2063c03d8870902b151429b8389070a205440e84fb195a10242f880a711760604420481d902a25fc2fe83851996151429f86130a6e003c00e85ef12e23d7c79283f11ae601e405548158a8a32a42d0853707120e1440a881d195a10242e385f1014e452c3fa87d9104220ac0c088a0904317f4314481d8042005c6548529199601ec09c881d0b96452c3f68f9100f2005c00e92630dba034c0f181db225a34fc41091751021207644d817f0302316240acccb0a5232a403c85450a6e13ec2f784f90a92007493186dd0cca01ec0f181e123fa1c8409f8cab22961fd43fb874d0dea2164413882d102a40ec40e4859831e217442c8f091095332e64e8ca8998b071407e4cc1995625b42e888e09957172c2e688d0995307141c3838507be03f2649c26d24fd315e62b8ebc93271a9436e486b931a25121d5cebf1c86082c6aa426386c241a20e2c1c5070e098c4c983c307923cca131ccc1038a0e1c007801d19520f0c0f080031d7621ac13187571d3207e40548d6484c70f040e28cc119520f0c0f08003070e3aec1c281db1d0a14fc29b871f0e8616d41d58c930c3e18dc79b8f350466081c131486b83c601d41c2838725b2055c42a837919561b64250886a99530e1c1c28f17070e0e141d58385195218dc79186351e4a187c75a8cc103c2076c0018e83040e41b2660c1c51982264c1c2838703c64b641b48eb4998307141e1838719820da475d4cc1838a0f241e183871e66078c7774cbd832a060c4084993870e0e1478b83c71e4107161c281c51e3d16261a38343246507161c28cbd13260f0429f85370b6a32f40e28f4b070a264c1c386370755071665e83851326076c7458589009e078c77b81e100063b141e08017003a081c65f8caf0e361c7c6d686190e8607141158369193a187c8908268997f081c3ab4caf840e186a49fc20b195d24d649a838f127d25ee209897a903339dc40c4cbd870e3cc265ac2051af532be1f888d093273c7c1e28f48931b0eb449d496992d226342e58992995b13ec8934cab870e0e1478b83c91e6632a61e08c9d8a7e14dc2da4c93870e0e1478b83c91e66121c1d583c10a6e1ec2647c271034b0d248c141a3834606943724c839f22442a63fc5fd1ebd31ce251887098db14fc2a4867c98cb147c28e8fbe98b3216403b882681ab41f406a41638c4a058a62bced908f2385a612cb65030630122e9c5310a7617ca296cccf0a5a174a5d8c36925c12eae6db83d28abf157c10291b1004d28862af828706d231b40d849e988be45b423041b38ab606ca4a5c94b02f236bc6d683c71b51252e7188e29078e38ba490c4f90a45224e1bc8371068e1b6a3e1c94b23b11efe01791108f3b13f49304773814e03a23b8c3d107291d9e26984cb18f5165e35483290642184c06c8597048d1a6e2cb861c8d1f108c38b8c248d131a9c2cd91a68d0f14ac95691bf136919c61958d168c9708d45c545ad8d5218722d4cd1f1a023984635457d8a2e224a2bac675124103d618c83210d4a0dc436e400183a6077407a8575000115de2be8d128aeb0c9419091f08383116433240018f3a00040ee8577038216a42d685750d22336a2bac3c50ae916b668783c519f916a686c85a919d21a5c69d45a98d221a222bec3c919e515de00083c1072915d667e869119b110de6159287139e060c51043d3a5421dcc156c17f03222d2a07ac0010782017c07a415599de055207ac79d000207740e980f505590cae68083c519e50ab6692869119bd070668083c702ab343467040f581ea05541e38d1282ab336c34d8d0481eb15f41e080351b96037407a8cdb198a32bc5d585931a1618941198681055e070c3958743220903d61e086a7078a19f401a8dcb01ba058418c83250a62164c2598cc90ee232cc68f8cf30c4a436422b8163054e07e40dd400183ba074c0f08321064a1d9c30c800119c632d466681c1192603d4684832b038e0f4c69a82d502aa0ab207ac00103c21d9c30c81dd19c6074c65a8ccd0382324c0278589198e1b047208ccf04560abc07a86871a610cae0f081d303ba0004666864b070e1d9c30c8ce3196a1aa419484dd0656134c19084cb034e320c1248d310b0608cc0e18437056a416c69a44379a6233e46958ccd099613642b785731a5e34cc22e84370c4618f45e341c18d52012c64e82b31c8215dc0e086711a6100063b3861903ba074c35487bf000215d42bf8c8f0096327486b81c51c823394674822b15010006000857f0ae900060e981dd0ece1efc30c80010aea1e940e2910f045603d430c85ad221d03d615787670c32390482881dd01ea33a46728c8319b619ec83c40f58ece18642c380f518e515d60e98cb280031a3c81b868f03a607743b387bf0c321aa4000804f0aea16a41198a811a1516a60278c5906320c840e182af06e20da45d8815113d231fa2bac3290d4e0c8411582490386164c87a400183a6077462c868f00021d9c3df85a90f861d0c3e090070d520ca41908caf0092)) (q (ReplayFast.packedGroup 6 0x24123e6c537072e18842e3838b0c7e174436a8021106a16040e28487199a142c28d87b31f224634496800f003a36dc0dd80b1000602641038d568c430e5c64e4551872e0c7c1c58f57070a3c842a88ec68aeb23344ab85cf12c115464ce85c70a6e003c311896d12c223841c78207130a000c91281ba872f151429b800f070a00741e087cd0be6202c40e800303a601e4056882b0aa20e5c7908d6f0aea3b1a2a8c38b1ae63b2c104884a872f1544007801d015a0e1c310896d11c220ec04b8d651aae0e5c6a9482b87160e1c1c28f351ebe3c8c7aa8e8f256a3b2240ec80b0f9a0e2c40e882b1eae217447085fd11a921761038ec6905720743e6838b1056211c765484b87160e14792800f003a23441f88079015a35ca423c2070c4e2382415c81d070e1f3431088e10416081c6ab8ebb21a625ec6cb481d9016151429b87cd0be63d541c58f5f0782003c00e8ec9016239346b8480b8f9a008441a83dd03c2000c2a285370be60f041c5800f003a01ec03c80ad103a31cc7c4880b04160814764481d87160e1478f8f4b1d8a3d342ba8d6c9017128c42547cd8b660c7a2bac5590f990c7e1c585450a6e190431e86d50bed03562ba831f01aa071418c832109960e241c2840701fa40cc31b8376863f132c35285450a6e17c4893831e8b03255c46685d112c9035624384cb0d4a008441a838b070e0e241c28575080e171c68f8d0101aa31ac209897f11aa142c274833f23be146a06ac4cb070a0e242ba840901ce0e1c680838b1a3e16041c28cf30002000c35285450a6e132c1c484070be2187c1f683190a7e152400e80d5219618dc68b867119d115d635285450a6e17dc2ba8d1b001e00740568001070a000c679893f18b915d62a286a50a6e17dc68d857510162344408c0010006081c664480b87160e1c1c28d1f19e6340420983f118d6039c62e457592fe259c2e888d4863f151435285370bee267468d40218a8a14dc40a80210db21b5c28f851d063e17c4656899d1a32346c7df431f863e0d1440a80210a3a147c36b86d90aea171c0128fbf01ea205400b800f10c2205425684a71022211a2bacd0b195a472c3d78fbe863f0d1440a80210a3a147c36b86d90a8a14dc68580a70bde1ebc632831f0aea0dc23d7c32919cd15d6010836d0db21b5c2a28537102a147c28e8d0b014e17bc1c5857519c23fc484e8ceb18c915d640a80210a3a05ac36c86d70a3e342c05388710f5e0bd42ba47af8a7e152433e8017003a0e2c06d85450a6e17bc7b1896911de1ebc41586011a723efa3d7c97f10ba2282010c8150042005c3d7834506ee0de41af816b026e20723d7c7af09fa14dc1c584fb0a8a17dc31f8cc08f5f25cc2ba80211016005c0a0853f0a9219f438a87ae92e7202c1a381ea92630d7c7d2486182d601f242ec8151fb225cc0bf84a910b9202e498880a908f211c430493187160de40f18640902305fc0c7881090570e2c1c38c6923da3472405c82b197a151429b8021002e003c00e8139101617bc40e80b1133a36040b98e04903b14fc2a4867d068a454c1bb835f1261202e438838b102a151429b8389070a32b420485f1014e202c40e8f6a9057205429f8537095a16d44154ce5814e102265ec8150042003c1bc8169037e045a498c5750f5f005c29f901b003a036c1c583871f063d1c71f8dc50f5e3a8a435cfd720790e2e47e8835102a47fc4358cad0c6618c41c584ad1057339407e438b904e0e2c8ff886b11fa20d4656863306f205ac40a438b91fa20d443591ff105632b431985e5070a0e2427d8409244e14fc2a2861d21960d0c010800f022e0e2c40a886580f212ca1c5c5370a92199c1c5484790ca21dc7ec884690d724c48ff88fd106a21ac36c85450a7e14dc30e915306f217dc49ac1e30c8524c68ff88fd106a21ac36c85450a7e0d1c677486b997a23f441a88150a7e0e1c2a48385104e12a425689450cfa24d4498867510d63c7265eccbd00ea209a452c3330306229487888ba9a17005c0708fbf06320ca400082209a133c0c1b48ed091fb23f403a8e76926b24d44984d05830a22820e0c1c1054533f677c8eeb078a3bba67cc387070a3b1c75a83c51d750ffe1ff841486e70d0c1b94cefa1961872674c555005e363a66ed08b16b922d604780e890e322d40bf887092a325440c188b49983151429b85f109f63d944ceccc1133a23942e78970992f0bec87c8cdc992b3c14340482f84ba18b2405c80b102214fc01080170a9219f441781390cea049c64a8e3f192e319436d45758cee15d2673c001044533961c383851e563cf41e28f5c99c7098c0eb85c499c3000419483190445336e2a2853707120e1491384090816140c2f848fd830a336a477c8ef0b9623f24c6c945131a24c266dc197102133661d6841499af146c87e87b4999b13a4273897087170e141c58ccb89fe1192662c2f106e932ae33b8f628f870d943e14ca989e219647dd4435869a178c21a482b8a0620aa636c50118cf1b542f18fbc98b308140bb4c1f9fae2d7249dc6d5016520d641a881886e70bc41b94271868609c2478c6e1250920d603a8834915f19d47ea8cb6906b20d40c088ae9137319c66e427184e20bc41534827904e22440c8884690b3255c04c88cc90ab3e447e9470d9db6146a261c70d098520ae1c48385183d209e0c1817f10a9) (ReplayFast.packedGroup 6 0x34842d48a208b5b108c277865a8af700dc1d1457999061fb20aac5570382009c353870102a915be7eb8cb68aaf009c00081c10b4207920e0cd17004e349c000831906420c941b88557054a07043b345579a2e349c190802706320dc44c98557001e18dc35386a923de00041948319044616a4460455786420c641b886a70d4a09fc919856f1326003c13f855702ce00cc35486a70b5616bc2a6801f022d15be190831906e21d9a2abc0010aae3264652828918ed155e6438287051631f2269c563076b18dc2f8432b82fe26da114c3852529009e66481e31a4e1aa4352832b0af2009c2b687050be2187c31981d718ba000468f80031a2e15bc659402781fa0cac2bc83290642009c02a80511966091c0328c6b046216a45c389d501722bea013c1e31a2e349c0f1832b0af217ac0eb84d3006e00041da8cb30bde03740b583290642155c01382470b2e187c63582310fd616a457d818914d5009e06e90d9006e1aa426e84cb01ce10342bd83a5074614c422b80270e3e1d0c2d6822b04520992013c027036231841458c508bdf0ca4190863d0492345c325862101ce17ba269c5eb0c7216a401b868900fa037426984cb0d4a148c3b3836505ea1b6c30f82690e821c7409d84cb09a6148c2d480370af2137439b840d074a0e142a78be9004e314a39bc4d30996148c2bc80e712960e14584468989a6132c1808c7a8c73345c0eb8cb303ae15e419483210c72091c14f864b8c7a18842d48d1f0c9631aa31cc3290642398431e82490bee17bc310c6271a3517de07390a68bdf15ec5c582331a3d16a64088d1a8af700042bd8621194115ee103820518bd15e600083290632088438287ae8657078c1958d168aef18cc84a432b8af6349c00086a90d4a000c679802f0ac216a468f85790c4a15dc1958e5f19d21f041f690070e3a17dc3df81b50ad610cc39b8d2086570e5419545778c4a00040018cf3005e0ca418c81f904421d9438f871d0e861f0472f832b0aee00c402b816b03ae01f465980dd046609922d4ccf30002000c31986390d520c8435280d90b5214e48b08ff70bde39840fc83ed0656278a31cc0010652137418c84cb0d4a10248d745a98b52165c0078031064a136407380830fbe01f22d4c0510b2d15ee6798d1b0c7216a42bd857f1a4a1a24659463983c6345a2d4c55909961374203800106520c6411186270c720f140018811005e1d9438d871f0c321f2c2d483f118ba434c6358ccf03ae32ca2d4c8112246075c2d48ccf196518e600080030c4e15640178207175118861048c548bd7000400145758aea182c2fe8bca8aeb2efc2ff8c3e8adf08cc07285488383000435383190d4a0c942b281c12465154619183150545152610291b48a7f003c04f92a68a6f003c2b790728933003c2f580e08717002c86243879e9635b41f88f1e870b06140c98a5083430eb479d400f8c42205424c84a90aea14fc2a485370b6a154400780fd12a2476c2fe922b0ffe3e5445286a5102a0e2c1c383851ed6068463246218f8615422a4c5510a92060c454454991fa20d429f85490cfa15441a88675224a1ffc7ca8815093212a42a88f710da622922bac5510aea1f0a2a8c4990c4201dc2a845758aea1262310c00f0a7e0e1c2a489450cfa19d44c68f3a8b031e543c14575895a20522a8c00f104a060444845458caa13bc3fd44e38e1a33da257c4cb09a6149a24cc00f104d10461a08176880b09641ad8bb885df0d7c17743978a1633da1c4c3611fe102b600e8d9c80433e0474f82331dcd007673c823b1dc5005e1a28f92801f02b400783451f26008441a800f015a0d1410d8389002e007406d8d050a7e152433f838b11020614445860b0cee37021c4c0170a7e406c2a4867f071622040c2888b114219dc3058ee304623a7218fc70d23190bbe1788410838b0d6c5c940d59ff2124489d400f801e01ec056c0211031003e00780ad12c20e2c29f854912b217f433e895d0cea3da2056c0ad001e336c0e280211b45003e07e81c5004202b41c48385001e481c257400f8b8e009407e81c5090e008441a80ad226e035400784051f7e141417784e92276452a177c1851175003e00780fd038a121c0108835015a44dc1c483850812138c285851b0f6a3e548a5819300ea21da007c0fd004220d40569137001e0e241c2801d0152102420584ff0b8e0bbc420882d0a16452c802849885df005c00e80d381a634fa056c2ef03b602b418f83851e460e5c001856107163d7c1c38f351d1e013c76482331c821ca438e80271ae2434c6d8824b1a510e5e0f082ee863f151429b85f70be6168c01085450a6e17cc1778637072e0c7c0e2830109690c7e007801d016221646bc42ef8a8a14dc177831f0be50bbe056839707160e1c1c28f351ebe3c8c7aa83c5063e341c76440ad8b0215442e3838b015a189c85140ad8b020e5c1c585c70c4218e42ba855106ca14dc1c3800f070a00744b688e119f2211c10480030376074c912908f130a0e3c7928f171d06358c0278233015a037417746398daa18e2310c581063e26722c0c5c7072e008441a838b0c4218fc36a8ccd0b02071424387cd11ca142c28d87b30f6a3e447ca90591ff2231c6db88c28f9b008441a86210b8e0e2c31f86d5072e16040e28487199a1f344b8850b0a361ecc3da8f911f2a41647fc89191b6e))) (q (q (ReplayFast.packedGroup 6 0x24aa35ac0d31f1a14e42a586a50cce101c18c837709be1b6c30f87010cae0dc435a84e9067e142c3b28657067e1a94145802709ba132c3b385d11f72240a3b3c6570d661fb47c8905905ea23fa3b2c1a90356171c31986b304921fb44738f9123aa242a380c02707821a942a381a9034e329465d8cd3040a081c6308d372346134c1f684031a6633ec2bf8ce88d6b14e42a586a50cce150441d82f50cfe248c33b8d3a89bf034c18c8377080e14e406986a50a8e1b642f885a8880f3e3429c854b01a61a9433387bf1a41059617d926681a7034c1a3816505f60dc21a9c54100f23ec20b2c0d3001a006c00a81ab035a0d1c19680e1016244dc26680250b8e0ee426f85410a72152c33581651f620e6c955416581a6003400d8015035606b41a3832d01c202c401285c70f7a212c0b2919710f10596012834706e213342e383b90a72152c335801501c2137c2a080e702ca4aac1cd90d901fa409418081a7004a005400f82f5026e1d944a5884281a714e42a580d30d6a1c041a9834306de101c33381650f5e078c2e386430ece382408087c08f5f171c3d788350b9a24d4420483582fe22da203c3010d690d4e38086b501a6171c29c800d035600542a581ad00360cb426d84cd09be038442580b1080e0bec0b2866706a605ac03b83a70ed50d4e0d385390a96199c0b28015003e0d4c17a81370f5e1d963b2820718ea0514644476598f2051464547018d6a1c0417e919a8e031ad40698539035200340d580150a9606b4380832d01c2212c33380e7048e22fc3df8cd1197208c463847018b8e0dbc49a870082cb003400f8165022d1c061b788df0a72152c33387bf1dd2189c0f18f7e8d6b034c2e385410a72003400d83710d6a238c933876511be172c38088ce8ecb0d0c46088e324ce06a40d581ad06f21de431a88dd1f8609243f6850b117a3e441ad918d0d9a28bc46246b586e2034c197834306f21d942e6854b24ce48cc41a85410a7200340d3801b108216d435a8079015120d62a59267246606a40d587790c6a092441a890d02eb065c40d807502e920d600681a70036213c03a80a90d6a20d40cb883a909f003400f8117109e20ec43382eb020237a2427c1930a1606a40d687af109a0ec40f4835b0fda29c47c88851145e1b323b2d2670eca1de44cb8197032620f43c1c07510e51d962e385410a72003400d899b0b9e25bc380c5b500f20f6c054840a8d6b1ad410582091c951ad66a882071ab50ed677482071ce10d4e00f800d022e069c6688c851946081c3c1428b8eca195c38041758326213a069c0251f9a0d0c069832f05160dbc1da82df001a007c03a82f5210621c429c854b0cce00947e6832f0d6a05d41a981a71ce11ad64718783118a13dc13686570d6905d60ba83538f5e05fc32b88b682eb14e42a58667004a3f341978ecd0a72152c33381a9035607ec1028d8701ce091c7048281020221cc428884d02ea0d4c3af91f6876b14e4006801f0a96069c00d80a91036204c18090831012199c41a81011a8a373c1028ddc8517003400d8379051602a441e914b0fee1bd427b88131036151c29c854b034e499c1da923310ba20d4430485d9c9e3ab41028d6085170de42a38539001a007c2a581a710ba499c03a83b52466045c7888e4f1bca0a2c438c84f02fe220a42ec85d24cd218676f8e6d050a316242ec3790a8e14e42a583b5246601d42a08539001a007c0d3811710c2216442e884f07ba064c2da8779121921860d38151109e0a141448e6c90bb069c700885902ae213a42ccde51c060a1c6e640d3801a006c06e80a901ba005400d80d29097003400a801b01520382423c1ab035a0d1485292b7065921064888657133520ee4868657132d20d641e8657103520b62f6834d214920ae95191a4904f041c4274825832606444a3481d868a00340d581a7003647cc852481981ba1f0c0ca888c902b24044a692691265204627d8bd69017237c4bc821511f11fee0c088b08d1319ec34447df801a006c0548c4f245d1f3627e8c9b0bc245e23e1c1830302208a3e0c9150b9a24423dfc8c10cae238a3d7c84f0cae21ca3c1c8c1020221223b3c86d0b9a21ca3b2c9150cb2261a39bc31105a51c0632a89088d1309b490c46858cee284a0a7ce111d723a940a78eb68bd7000419487af044218cc2f546718022001c055465b825a0b8c33c83551f69192e1d690c88a6f14341d6841c827b04f40058dca856f07b480a82471f9614dc110421d869610e210cc219043a0cb2159c2b7056639e215ace1b056a383204dc209013504862c990090b76048202ec05d204d18e62dd859501e9010e20580430005188627d85268c1f15c41dc45bd8b7a021c1f5400f801e399a2f7c00f252507d600781f48bd7003c6314557801e41ca2a6c00f0c1d044e00781128643003c8c44245801e45f20e0c00f210d055600790408243003c09040f5801e1532011c00f0045009e2ab80fd048a349c01381c102aa168480e867121b2332407a861f06320c841b886850bd6035c06e80e718ba000466f80031a42081451045eb806e01542f5863d22ee1c1425480e900f917ae354869a848b349c0138155038203f400785a1203a19c407a81a90d521a9c2f582450c7a15b40e6854c8bd7407419085a10ce2436466480f50c3e0004194824d18d618cc0718cdf0006) (ReplayFast.packedGroup 6 0x19fc4588887113a19dc2fe8f6889bb127c0ae44d981ce0882159c2b32371132e2568528831b06344128852893f150429c84ca841b08340ae85410a72127c1b684cb9042499a24fc6a5054b211c00e420d868e0ddc38a835f0a8e150430a82a5069e152c81881bf06f219fc16f820d032605fc455887d110e220c3ce8fad0cee0ce432886a0841b213410685ff1f050a96458903102fe21b20aec2bb02ba0a94411415d857620340ae81851061057636b87df057620341a386a50a8206ac2a581ad093e2024514881f0cfe19dc69e832d06c249cc0ae8816893f0aec0bf880c82bb08ac41c85470a8217fc30a8d851b8605cc0bf81791c0e14a4404815d1c79101e885893687bf178c85243b586c2211a1a9c67512810aee40c82bb0356069c1a3822100390aee06e800d003602a441680aa856b08fc48042b38322060c42142a5830606544064293a4e2092211fc1950306064442180751019083633b885083f7248427c903e831b20940cc886682cb3e54505412b847608d473a40d383c60f7a068c00d002a01f2056c0ad104e217a056c1030202242200ec01d05f6152c069835f0a8219fc056801d062206a40d681a7054603440958165031a0ad4707418d85760acc73941659d660acc70d412b802a007c39740d1834e034c188801d035a0a8c1528651015a0d3c29c854b02ca16840958665022a03442d9818d116e210c44a867705ce1294553418d8a2e19dc36687ff10023e54378869f05ce21cc424833f1f650346069801d0a7205941b085410b6a01e4068412b803a05940698311035a069c15283610b460d4c068c0d1025622f412e88168257095412c881281a3202c41c40ad803a034c1b0835f062206b40d388c5110e23a417d8165054a0a8c0568663080e034412a85a3124d034648e8851093e168c47485470a8214e430a89270b6a17fc1ee8ed6815b14e42a58665022a083200ec0d306be0d840fd88e911fe231409580ad0d5600742a085390352152c0d38667047e0db4933818d22be16d403c80d0831b499c11f81a70db2248c31b829305d606344288075103d0a4e7288eb1040e3c4211fc33f0352069c7748ea1076a08cc60f86ae83f702b4355801d01a60d841af85410a72152c33f866703f6239c17186771e2a0db47c241fb8a72152c05686ab03f6199c00e80d30043152c1af85410cfe06a433b8f8500420db431a926683f702b4355801d01a60d841af85470a8214e42a586150cfe199c2a385390d5617c40fd88bd11f2173465541fb835219dc010412b815a1aac00e80d306c20d7c1a788791106221c43e812b110e150429c854b0cfe199c33b8ee6825709b40f4833f04a6203403a884305c21d6419f812a815b0074069836106be0d3c0568879116e220c443887d03d209b419b8407108605a6170875902571d140fd40ad803a034c1b080ad02d208fc45e40d1803e034c1af8015026e0d8400d80d1069e15042a5867f0256207c0c38850825706a409580b70526094c0c38848852736446ce82bb1b1504ae40d8813101219dc94840ad8526034c1af80ad0302207a056c54b01a60d7c2a0867f0a2e0a4c2658361002a006c068834f06ca06a426c881b102619dc171826d24f61ffc3a792030da20afc15e85fb02564acc05644d98a96034c1af85410cfe0a4c2658361002a006c068801d016e136426e825904a649f446f44dd8cee367226cc5390a96238c333867704a63b9a265c0d306c223ec203c5410a7206a40d383010b46457a149c01d01a60d840b488bd00ea08fe1af836111d2239c136834f109a0494170823f0e9e44d211fc35f06c223a4170826d066e1d1c0fdc101052105a60b480d306c20d7c1a781fb0a96150433f8547002a006c30e80db047e246c48f860b018a19d46e0423f84da49ec469817511b107ee47f8907121605d630580c514b505a628b80d306be0d3c3ff816911fe19dc368860b120d05a6069835f069e05a40ba81fb041b05fc42841fb8e9e1ffc28b86770da2474c305885a82eb034c1af81750ffe145c069834f052505d629c854b12561e7436b8b590cd505a628b818511ba1374491401d8ca2034c1af834f0622150429c81a9034e132c3ce801d118221e446288dd0cb219dc8c688d7100214043a8843923a61b541b6915f1091007632884cb0f3a034c1b0835f062200741dc850102d2101a00ec4cb0a96034c1af85410cfe171c328879d06c20d7c1888407003a10e428081698a1605d419b865911e605a448e401d86be0d84328879d080e0d3c2a385410daa0db4849850b003a249c47f88e904aa33dc19b81e9041a1ffa00ec50b034e19dc8c688030e7207ec0d488e7122207a412a801d047d07ee33b833705c629c475981fb1ca5101e455892311ee101c48644cb81a60d841af87bf099613642e3835f09be1ad428b92d120b113662a5835f0a8219fc1b085a910821c042e684d88e03245445b892b11f6145c19b826d038916a61af83610996137c2d4818510751ad632b88fe8b53151c2a086d90c3a18fa26fc6571105137619b816889b33d8c32b867711fd132e48a88b7125623ec203c3370633145c0b4c1e914e1034e06984070b523e3406986a50d6a245429c854b0cce101c18c837709be1b6c30f87010516009c1b882df09ba132c26c91a32086100c232845d02d20bd4439898f228e)) (q (ReplayFast.packedGroup 6 0xf9c068479f8db214a2383c49d0e0d16063cf83510b02060c453479f887e03f220fc79f083d1efe0898023073e117a350c03d1f5d160624986a0890b144c4ba443187424a7c2b8843087e70fcc2c0843c88870e0c1c0850f21aa327a21fc443090a10fc45387bf00ea21123dfc49706a21a861c1837f0cea44942879212890b12140ca84428a831ba42a04485887e203a221c43f0d4210fc242837d07060dfc27e86d70f3a149c2948651114e141433a8487094e12b423d88a3108a1e6c3c984428e7b194435985c720a51c5e3c8843c8d43121435088b88e0f13dc1be838321da195483346a189ee10fc1c183810d42228c87687ed0df6144c44f46a1887e0e0c1c084a70cd214a428288a70db2227c3758675116620147e9468b8db2497a2a5c51306fe0e042fe8414890b223c21fc43f06fe0e0428b854b0dae1b4c0c1894f1272250c2fe8f9f1002200c80186f3090a19fe0bc841e890b0e0c1bf8675090918e62fe85c28bdf3e7c2fe91188a9b1c1c1fa443f82fe10fa2a0c7ff224910fe21f85410a2e0e0c1c084f70df61ba43f687ff07621a2c65b454190ea25f44c88b9510061bcc2a08077107d150628a837f070202e420b443f8a8226442a08183087e145c1c18381128625d427b86eb100a14a47cf86d91315152e21f85288a8f14fc25c44078dd2101a21fc487095a10fc43185418a220e0c1bf85398cea11f629f847a887f129c29c8793087e121c288847d0a7f400c4008b94887f2604278843e8a73129c243879b0a7212dc23e84f1130114e625385390a2a14444ba45398f36121c1c1838108fa260438b843f890e0df41c18103087d11f61c1837f024e11f2203c79b080d137e26f80bb016e2dba26fcbc301722c7a10bc217045d13761c083830dd112e625c84b7080f19d423d43dd85ca0b9c1718a94864313f41dc42bb89d243fc8c6411d86c60bd408e42b783d2094c39e42b388de11ac70e42a5814e4602145ce1d1c4611ac70f400d801a0ada122c00d0d4108fe00686388243003409041ab801a14fa007c00d001d06a600685ee834f00342a64155801a4642089c00d0225053e0068320826f003412240f5801a0552068c00d01e9008e0068022815b2864055c183138d01ae281925c804305e4532401f89d212842848cd6803b0d6c7d3401b876e12ca00ac5172271003611f800d002a02ac00e82bb00ea208a00ac0ab003a0aca006c539001a06ac00f854b034e006c203801d0fbe0d140fc8223245e0fb4201801506020bec06881170cce0f040108463094e1a1a010c5390a96199c006801f022e069c056828b1b9e278c6f740158036101c00e8345034e06ac11187df245e100c1f681f9103a150429c81a9002a007c2a581e506e20d7c010915f0b6a19fc09b83c107ba01ac0a7401b8f7e06a40d581a7003a0d1411184dd23f600741a284dd09be0a941b6801b0456151c2a081e30c3a19023efc1ab034e44f400e47cd8b9a13a47cb47c3818a1f060f492088f7f01d415947af98b61fb43c1cf9122891d9e8718b948b7719042dd86428ecb19d4892849725051d3e01a81e4827b058409e47038a620e920d9c1b3040e46c2380c4e90cae41547fc46af85ee1a02350c16f048a43322f5c16708a619f22dec0fb02ed0ade1b181ed048e073c352834d056e09140b79246856f0d34352836303da433473e82b68b53143c94b4219800208622bcc6d30f9915be0838ca8859f0c6c167449f85c2451a1efc3450fa10ed628b929883eb0c740fa435387fa16f215ac2e30d410a5611d87028527143c74b4281866e49da117c001052908b60cb9286841b0d548e941f5865207d20c6c35f19190576216845e804316a401080ab87be0572010c0210b5206a40d5820d01560c441a28349031a0ad412485fb047e254c44684f721fe2d72055d0a50b8e006c11f8953111a452c1a9856e8037003400f801b21960d842f583b48037006c426817f10f9006e85281ab034e0884006801b0bca01d4055420d804216a410684dd080e1abc40b818110f908360d481ab06220d14149818d847e23aa010c5a90352069c010820d0af2063411f894d02ba13744a9832f069213dc15a849f044a023c0538933102a172c3f687f71d3639bc37a822d045e05dc1408758893f05744a9894d0b8e452c3f68f91093e0e5c4a3449f893e42ec0b582b2831b16a42bc80210e0201d40c643df869a0f7a397c0a723411c062d4820d004214e42a59187047e254c29482b30952199449e86551edd15e60108406841b008410684078f8608fc446420d804206ac0d3882b041a461c11f8953080e1ffc7ca914b1f86171c3858900841b08340ae84dc841b0d3436e41ad8af23f0a010c1ab034e0d1485282210b8e009410685e5245e008431b81ab035a137c196836d24cd137e03c80268043069c0d58345214a088410685e30bca48bc2e383770e024b441af802123aa247a010c1bf0e0214e42a5866722ea137c0104701916e05fc3c1420d868a42942e3820d09ba1c048a587ed1f221cbc12c87fa8e5f442c4144701903a20f412c899a8d6b1a9493a46af83520e2440e92708b530074464818310f113762a385390356069c11088ed2149057626e820d02ba127c2d4891705be0acc44682ff120209b493f89408b530be415944dd841a137415982f90306151c2a086130a96) (ReplayFast.packedGroup 6 0x3b2c74882311b65025e12e809683b318dc0ec47c384aa1f0a3e0c2550f8114be1ab852e8e670bec2fc422f8b8a07b41b090cd068a08ba344cce11ef114be0948688821300ac08443eb8c4e4b7a1c9c7330cd50e461c983910a5d07c60f781f107d5212e7ca914c89cb139c2728ad490932a448a68a8e908f0d6c305870d0d9d211633b8aa4908728e42ff89ea908317fc603483f9e6e3d5c1e28f24907b391c31b920c907728b47b94839806e0ea241ac345231d20ce27f839d08bd18ee1a285e30c76077c11148318382088235cc6b90bb2403a416c65916f108be1178220905717f45444829898a43ba2a8c1b70aa23f022f7c0370066117a2cec5010bde0ee42ce80f4904f188c7a64821816e2082412c037258507de29881f69047428c312c8231eaa18947af48238c46189c7ab482181722f12392c16f0e49187633891e089d313a42738adc8b7719042dd861c903f02dc05d8a5e9037207c40d8b44903f02e405d8b12903b131c732481b816e2eca3d4c0370f0d02863d480a1004520668f389b1020227fa40bd01d1d1500fe1138225007e070240ac0c513d917062e083dd81120faa176c2ed07ba2052176c3dd05da0ba45494815954a0bac5e847a98f52008a220c65508811ea60e087a88d6b09dc35a4813a1d23aba407cf8b0ca2453a363c5850f461b5c36346af836e3f0411286b72161084657885fd15bd025e04b85cf042117be2f485d901a11616388837d0d8e1abc8c9837d0b0a17bc0c08b7d04ba2c1a405c67717d51f361b191288bdf1c443d183451f261b1c2c287110f460df48c981810bdd1e3633b8bfc8d5f06040ca8b48863f142c18f45ef963609645be458586fa16140c08b7e8b0b1c441be86c70f4616141b0878d0db21de47c582f70d5e2d642f7478d86fa1e343e68181160e3f745b546c38a6a1b0a404c053028117be2fc85ee8f1b1e8c2c280170e2117be3c688091dcd161636387110f460df440786d901ae161440581810bdd202e1a28f051015203e1be80d701b216142ba8d9a90171a046ce880983020e023f0c4ad23091f360c08b7c8f470df40ca837d03022d223cfc34109ee172c8b58ac48f1b195c32a8be08d8f0df4203818116f514be363852e8b0b161458d80bb16d51b8e04a8093172d0bce371871a800b0bcc00246e385e61b8a297c2f30a5d1d5617990808d8f0bcc363473d8cee2fd2388c70707bf0df40c08a628393072409c42c586c20d140f682c50b8907661ef81d907110c1e2ff85cb04b21c443168307060a3e6a383c18f06f917be58d8b6b042a2c1a2c2c0b701722efa25dc601017612ea2c0c6070d92161420a4485890a4392284c50915bd152e19f87cc89733e544fc4407832e0df21c1c73d0d610e0633b8b3a86fb0df450f818313990df61be83810dae0de44e6817f060226ca1c0ca4909ee0d041c0838314020d0c6db8f8b05fa284418d89cd22ea1ffc7ca90ed0d622fc451e4383939a0df47e187ed1f221c3c91b8b5d142217ec1af821b05ee0c4c18a87791f8a291c05a8b51049a27ba1c0c9b302fe27321bec37d14890dfe8788fd723190df60c289cc85e70df40c98199030a13ac1c18381111e2114285913f0dd61ffc3fb918d11120dfc45c83411f860ec487888850ca2228c1a182f286ff0df40c28193108a06644478383070244fc3ff918d11120bdc1af834706ea41fc36a887f072e22ca1bec37d06fe25240c188ac86ff17bc25c837d13120dfc4348407092601dc4af44b986fa152c4c4437f86fa0dfc4c4444385e2488a1bfc37d06fe25ac27a8497080d0dfe1be897706fe26242218999226e265433a84971fa6101c81684b8888713dc2c087ed06fa110c7e1890e88870df46db84428bdf0df42f788328a9713dc4cc84f512d644dc4ca867512ee152c3c68fd28bdf0df40c088ac8887110c492458186fa17bc4c4454780e6494403480228a73069c31e44dd83d20072242c6f31006442a21fc20d0ea2151a1bec43f01fa12141be84f10916101a242c5810a720df41bf838109e2121426e878b12ea105c20a80b50bf6182c47a83611f52432a2c0c53906fa10fc36b858106fa13c438345818b02256a383c48d080d160638389908a73160429c888e8bdf0e0c1c0850f0df514e62c089430a1e0e0c1bf843f125e124c29c4547900232da1bec5810bde0df4407888f06fe160421f892f0926151a1bec5ef06fa0dfc3f08493080e1d542a388988eab10fc2f787a30eaa1e7a3f0c43f0bde1e8c1be89550eaa258a3d1c50f07060e0427b88128eab17bc33a850f087e0e0c1bf86d70f3a44dc4058651101228a407e849308f61e8c3cc87550fc220344c188b3125202cc32d8912901b169c34e48099012124c24b8856901319d4287838306fe11ec801880110123f4c2a3889e901322cc0bf886e8f3f17bc21f837f12c622e42498547080d17be4c088a70b02250c40489750bde1e7c4c5437d89ea203c1be880d101613d41c1837f0702229c28b86e912ea1e2c20b8415016a03142fd909d11e9202e21f880a9027101c37484930ffe2e5444b480d887e236c40688ca901f160421f892f12862036249840686fb026427a843f06fa202e203854d892603f21bec4f506fa0e0c1c088a70a2e1532404c4a902fe218a203c38306fe0e0428784068ff71b5c62745ef8a2e0dfc1c085ee8fbf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15cc56f43f594be2e5456f433595ca2bcc5348aed07c6144c1ae854086630d745ca82ab0ffe212c53e42e586620d741728251a47a0942172ca7915ce2b2c54e4257a07a13cc3ad418b884611020a9d04b02a6008412b818a855721ac8924257957a2adc12b8a590a222b0c1a08ab709ea3f641ae8767224a2aec32886570ffe13e454a87091f2a40f48a58a6f0b8e00fc55c83e30dd21084135c26b094e118201fc34901f6043c0bb808f148600fa135c465058e0aaa12bd0bf22c647142828abd230e29bc04c83e314b20d7436984fd09ea19d412b8abb094e2ad41d684751506017479d868104d617ec87584c284d70f8c31f85c707ee1dfc3c4841684af02641f184f5066609ac3bf8a950696444c804415382a6412a128c4f3207a3fe45364153890a00840c5815306a2461c3eb84f3066a1d8c89287ff0e123e5435986b11ff2171c328877705c9054e0c5802102fa09443eb903d0fda3e44387825702a509468e183e30da642fc8b1850504a2227c1fa84a701fa017479e83ad0ec7060c53143f586a2060c531854114c109460f4825107ea182c401801d0de6031453184c310f505f60c18a5082a70d448928a631516145c65b8b5d22ea19bc2fd8aad06c6072c0a98249016a0c8c0be45c38cee2ab220bc3e3075a130c20b85fb23990fd688587dd13550fbe8fa903c866321a45284257830629442e8903d01320cc43fa418b8042095c0c5436b80de008a199c50d1681095e825830704ae0ccc55b888714b10cce12b8485066a2b143f68f9124564712172c18314a9095e12b8ab715862ae452c835d0bfa0f8c2e180b5018a2a0c00685171fca200c379841510021bc427a87ff0dd21e4c3988179069a211445085c71f960c84047865107ea0ccc17280fc86670f0c40642e5908a296428b835d05ca2af409d868108d238ea172c487094e2aec55e842307de150212bc7d7090a095c44f834d09ea0ccc8e283e32456144c2fe83510b86201c05a8763001a223c172836b114e171c31383210ca23452453d22b0ffe1cc4450c3e3116a0fda12bc22b04ae03642ff8eca913f060c529488f8306295a3f3c099233117a62ff8cdc8317062c55b8485830629720c5c88f0316413c4db418b831629bc52c89a904ba173c1ae87e71571062e2f484850bd2062c4d085cf1fbe26ba447c88f060f0c1c533454189da1502447c88f14de173c55c85fd14b20d747f288030fb218a42d3887a911f060c528825b09091f5e0c18a688d5b0f8c452448594ce296452889dd14bd0c1e0c18ac085730ae41da402194ca0f4c010830715b213cc2428aaf22ea1ffc7ca8ff9153e18360db82fb1f1a324435692bc890b29946db8a9f0676195c3b38aee860f2b641e98a7b067e1744279888f153e195c183860d0fda1fcc3fc870f1f221d242428aaf06aa0b8c1368d110ebd121619f835f231e0bd418983151f8a337405a82350bf6093454643078cae18343f68f91060e195c30687ed1f220cfc2e884f3090a07a45468cdd196e17ec337811c890b17442798099241d00861e9802115ee48b436a8c8d06f20c7414e8af707a6008453d86d506f2121417d8a9e890b0f4c0108c8d06be2abc33b922d151a299428b834f10c21ffc24286d08eef39fc8de86cf81f643ea261c50d07c63362242c60b15c10c1e8ba8aae84d740ec21184c2845f29c4136877680432b641e988a100422b841f189b515ea12142fe8a8d045e2abc1ab85c3016a338a117c3d3106a228210cc4f30b960c1c06f87d680430f4c450834515ea2b64367836103da171416f84f515c20f8c0108af70b960d048a680250fe61fd43a4874d2332023c0b98fff045e088454f81af04d60862010c5c505be2bd428985fd113e200440187510de6106c05a8263001a06f4557867700420b02367cad915c20f8c36748a5818a170a367caf5151a2b84289835b0c021b3c40186f3082a2bbc1d680791599228e33b82e3111a09b456448a195ea2b6453d85cf09ea026457091990efe3e4444fc5fd0ec22bba2b9c5150ae5227617a8778913319d453c48978cea2a2a2d9c4b31f4616ca44ac67515e516ce2d985ba912313e4230405d80ba43022a0c4230a81223e6db8aaf10d645d2446c33914e11c5636b8714880b101425b87d68bd3096c12f89a08b2b0d342f485650771017602e85948d6b07b41b186b48b2b165480e824a9117025404c89a0905717fc415488994ae041c6db8a54910f2ae47cf8fd7229922169678af88cf319e438048678cea219a33dcc9f025219ea441c343198922061119241077121fe0948127138121ce0f9887290fb06dc8ee467b8cf644c21ffc3e30bfa0ffc7e94879993e47545884877a2f6297a426ca51207a1fd43a685d1109a02647db4875961617445c2487386c641da438c09913750a3606680cf004509ae135828c90df0e3c50b486d81d200c4058454b8c0209542a5463b81320f8c32b8c208bc7064c0c28a528ae709540f4835907c6180459a42dd95c62b941a0923082fb0b740be4393830a295214ec6d5068e10d42f18c6d044615cc14e83930c7521a65348a5515962982433c50b0e1a1b2242dc85b0c85218e0cb89d290c30d6c623485f863a323242dc65f0b7521360c98a5e825721340958d970466364a42bc5cb0b9e29fa429c5cb0b9e2c32428c35b14a5213e2fe8b16909b) (ReplayFast.packedGroup 6 0x741e99137068e1b540a98501087219442d98021066e09b41ab90cb0be607a40b44153a26e0d1c36a85b306ae008419b82e104da432c33b85f303d21d64106874502a62dd2092c01d07a644dc0108543003a06341e9401d803a08bc5ff82ad024a108460b82fd1f1a0c6c5c08677196232dc6228801200611fc6254125803a2bd4156801d0842305c17d822f17fe2f645e682e70cee2e0465b8125100220143a8871305820ed411d82310bed0ab6210801d182e0ab45d18be7066e0d1c7c9918f179a2ffc18c8b80855b00745f38af50842305c1a3918f17fe0a5624f8c4a841b09b4187820c845f108400e84b9182d007603a822f055a2f6411482ad045e3e341a782fb0a5e18ec5328a8d155e145c5a8825503d217fc19e8677003a200c39c823d847a0a542fb463b8a860b9c33b85f304aa17fc2fbc8131d65150e0bf8b3c8a5f0ab46db822f84520ab4297834720fe0b7c1b086a50b660cdc8c7854302fe2db459e85f70202144c7d586771fd229c43ff8fe303ce1d1c1178cd51cc6377a2fbcb6d167a144c7d5826d06ae19dc538880103ce1d44824454394ca2abc136927f15dd14be156852f14f62e3422184b9171e09b41709099173d14be2e180d9088614bc5d28bd304aa19dc3408ee28a5f150c221868123f2487477186c904aa20045e48bad0ea214ba2a1ca8d155e150c570448585c212122a1c1e90a8516ce2d98a9e8be705fc58e45d58a2e29c22e1c4b9055916ce0bf8b2e8ae705fc5b142b5856a1b32156c07508420ab455f45438a262232261c49705c912e61a3918e890b0bac5e944438bfe4992220d11b1005108603a836507a5105e2b7879702a50e7e205840d073e0fa4011409780d207bc04b433588fe1b14936410b8e8e1b940f3810a85cb19d486f91d4855701d401042378cee223413682370579054e19c9258822340e48b2856e82170d34440409782160444011403f8216008a010c02102a600fc04b425189721ffa10cc2e31fe9025e17280970e221b6415582190d16454c1af80d7082d0866155809704321c4436c833521960d0c128835d10ee2942155c0970e221b644cf89af05561a2c8a9835f134605d44d342ab933e0d7410c87110556268210cc0970db2086427c8331245a0d1c8c380d7015e222c19a837d135e39a44d186750c16350c0908d40882f095c34086751b89095e40f8a890172294a10cc2e5012e0864388877905be095c24682570cea4a6a1fbc35d10a1086604b8331245a461c1358257066a08641be43358302294c52f82b714a108664cf89af13460d7410bc3e30c160cd204bc2e501ea085c198858507ee086420b83410f3e45343f687f51f221cd464f8aab0a1e19d436686c9061617ec04b85b714e9105e3cf8a8887ef19d48a687ed10aa26ba1fac65706761d9a198c9b9030229a210bc21705cb26b40c08a5c84af29840c089b0842f03d436b83f722a60364498825681eb427c4db403f82a600fc01086d906f20b7c294848701ea085c56b8a5d15ba19d416ecb950ffe20047ca86f10d4616844fc8642842f00840a9803f0db2085c3459153069e0d7c34082e505ba298a172c68105ba2a2c56f83e30c16229216ec6751ee1085e0108153007e03d436c8529042e129c07e82dd14be298c1d686751ee204c479e42dd804200fc0a986d901ea085c29484a701fa0de41ae82dd219601741a182e5113a1a040d0825115c90b9653c8af315be18ec54e42dd83c6216a10bc6d9037e0b945518af314fe0b7457640f5a45a3e941af80f515ae085c52e40f59f4a0d7c1a7826b230e48b407a8a5f14c6294c5288a5709ea0cf41f1860b03d20cc41498a611276295207acfa506be1a0413587bd0bba17543ce9187245a1b6429483f5127603d4253865d01fa16ac32085fb047e105c1f181a1151629e454e8aad018a21843c5841a834319d40d0441795be29d45448a9b15560cf40f4829287eb48b40df85b2866b13b4198c67521b50b762b791652075084627e86d70a4d00fe0a98021007e0842135c50f0a262b7a10bcad3150e05d4554403f8662085c56d8af114ce2be4571850f06ba13cc1f183411fb244943b38aeb0ffe194432b84f90e123e543748aa1229610842e3803f04d5085e198834505ba0d842e281ed066a2b5c52e8ad315ba17f41a084f719ba1d9c2e386571ffe088c54c8217088604ec34091bb15510cd619a8a6914be298c8a6867510aa1fb219ac33507ea2bca19ac33507eb0d042e584f3158a33743f685fd1f220fd219ac35d0a2e221444a8ae5066a2d7488b83e309ea1ffc40180b50dd21bcc84e84c3082a1df45688469094e3d4216ec2dd15ae29745698a8715ba05d41a084f715521d9c6db865715310b7616e8a6914be294c1a0851324610b76415851706ba2d743ff8f9510921ab416e43318e2a1b5c7d280d906be095c5788a6715c62a3c0ba8ab084af1a044158f830cea170a108c1530042084456d8a7314ba2b4c7cf87ff10063e5439c87c3150e1c543778adc84230fdc1088af114ce0cc457c421190ae08445288a6914be026412b421190ae105c53c8af304220cfc2798cdc882f215c5ca83310ffe2b9453f873109ea1f9a1fbc7150f7a1e7436b85d30ad617cc2a1867d01b20fdc5788a6723562b8c54786750c1603146c18dc1258a17da1fbc82b1f0619d444c889714c6)) (q (ReplayFast.packedGroup 6 0xfd433a87010fda295c16f8f9120fe1f5c364401f81aa282c3f68f9123aa01d4544801f00f22a12083c0a70bca10fc39040d5835a033489b8075030a29a2066c18500ea064c06a84e514ba298c0668507020e299c28d87b30f6a3e443c483ff14bd041e03a819301aa298c0d6820d14c204940838a69191a1b541af829a81ab01d406a81ad0326298c2838a6714ba0aac534854b09ad0aae0c98a5d09ce0d1c2a5831f231e295a0ccc1991579035606a81ad041b01d40c9922d14d229744268075032648b45348a6309d214642e282df0a962c5432b831f14aa194c52b41ad80ea4a8206ac2e701aa01d40c9812509d629745288a5307ee07a41068a69191a152c1af831f1b7103561738c6d00ea064c09284eb03260aac06a85c315be06b457945c389220d6c0c982ab0a361ecc7c888470fba1b3206ac1931522035454542e780ea13ac0c98199156e170c2858a831572182c42382e7221504960928a548d6b3e543848341229605dc2e3808f0e41180e30187bf163d135e27584d685cf1ffc40186f305cd08de3a282368c0f0614303439f89fe0e7a0c5c4ef031519ee287867a8c63191c82b461389e248022cec50f0f6d076631881d889cb13940104581868e184a2b9c16f0d6913a627480208a5f14bc5d2412584fe0492251c6a50d7112861a6859c8633144c2c0406d863206140364319830a01ec03a85730d9e01d43c584a1094613ac4318ff90fee1d7418c47d78bf60c548944573832e2712251c75524fa1d5403a851906021f5c25185728faf191c1cb85ff10061f6412a87d1a3ae01ec07e406d80ea01b23dfc603109d1ebe0c288628c8f0614323479f8f3e35641048d4e8f3f39ac65a8ed48f2f06143c5c197137d12261718c92820f041c24442f3972a30520cfc1cb249500b6016819f05e635323bbc31124b51d967aa8f2107e235ba0a9c35d0c7104d609a81528eab01d4615474582e21d12147d18d1fe60a3a127c24f1d591d1627f84e107d208da39bce371ea211b479d47319df6081c75342e78a0e0b9a388d1d502cb05943ff470f9086182c2fe89f28e1b0be456345ad892216b233cd19f0fd916b61718678891312242d6441784da0b8c20b46cf8d9e1b1495046cf80ea1b146154067811a019a362c27f17b20492067cfd721d901b60cb89ba80c7023403180cf00da008a329c36105e2194c44146af8b8e009416146ad812a024c5814673888a0b0a329d2230dbd184e36a87d08bc705c4439454b8922178a066ca610912298a046c1f3019a0fa404f808c89c73e1c30944b1a0d64a3a251c361112510d68118f9c884b131c8b941b983721fba14dc6810cea1464258829b1ef5101e71784791e61049609284350a5d0a9e52c8a610f5e29a212bc2571cd104962128343080e36dc24d82fd024a3e2c18d818516fe2cec1a0837f231a0a9c5b9449b830a178a203c4250a5e06145be840716c2139c2f182fd1f160c6c28583970ffe20147ca875d229a146c5bf8cb10935101e5be84070326298c25180a71f160c747e044a3960e152c27584a30a16138a2a5cb7f0a962daa251c49b094612843318a63208a2d5a031c0e900c606aa323c19713a118ee0c98a688c0f064c53346038c1617fc5b7422fa2161ffc40188050e721c4c11745f3818a02dc51d45e9a29203a22f1c19314c517462e6833f0bd110960cc8185169109be32984250ce609bc32345c383262af22a1c0fb202514be2978185161d0a9e3ff81151f2a4404153452f8bc614bc2a145b3830a15ce0cb89bc8a5f061429785731caa2c422b9c4eb063d150e0c28199162514be2488b1a8a13206c4f344d7a2764532242c53d247110fe0ee872e886b141c27584910e1a4752210d21525b50f960f2874f25190ed63058840870719d440543198a16146a187d2a50f350b9e1f1913f08d21052170c4ff22aa0e6c88684d70d9e1192160c49110cd0ab633a878c8557141c2844295806242d213bcf950705093e6ed8285051239241278ede842705dc1428212841b13dc19b8099041a40f43f687f70eb21bd4580423b86b2457211bc4ff0f7d08362e88099217a40f2038c6030c0e1d52030c40b1b7e0e743ef405980b23684030400980124702033c07100ce008a00ec01d041a0ab413b420d841a09dc0df8277041a007417d823b04e608da11dc2fb22ae0c747c642378d5e019409b420d841a050c2d985c304ee08dc00e922d041a12142a1857304da0d5c33b8295087e2db47f29115100202d43a8916f04c508de13b820d0286170c11b85b30daa007421a8c6d041a050c92b811b090a083400e81010a8619dc11d8dea846f170c106823717ba2e945e98be706b619dc2ff920305ce20043a880d917be44543408be51dc608c48e842378b860834242820d0b8647e411b8bad093e2f2211bd21d06b61b3440088030ea21bcc1558bfb186630f42ba823722850aae24f876517fe169c03c8bee800f001c08b408b89c21ae404541f183e2138213bcd23041b09dc10682aa8573108c80c847e84ef09dc155801d055b17b4053822503ba1c8214ec2e3114617da13bc01d21360aaa11dc85f053908be1ae81e90c16031437282b90481083689b820c800b0f9400241258daa2c9a00ec01d041a049436a81be841b01d41e9418d88aa20a20b4c3130e6d054e13b810d22cd049603a8229024a) (ReplayFast.packedGroup 6 0x30450a8a23000a02f440090030ffe3e5440c879d149e110c1be868108fe29040bf83b1136e0bf425491c703c20aaa060c4431b6e288a05ec44322ea02f2002c005144502f66db8a14800b194440c837d000a1b5c5ca90f7149d00161be86750ca20d7428b844306e628543d6885f149e198c52084910b3a1e6c80187a10f26200413786d106561234211844306e6285428b88371f420d8427889f31f760ae421e8175017a03043048605020a03fc1c8800490bf285487b9174843b13f410e485d82ea28e242dc5292166148a33cc6790ddd1cf633a873c8c730d4431c48578cea16748168fd290ab3d343be8f5090a706043df485183021fba427c1810f6d21360c086c8909706042e7462b8c561d82334d15509a219a2424c531242d1e467188ef9028e37e2271d02109c51e364298b030b9a2d9a347c87516c9184e0b8816f008a3fec02880228a2b1b64865449981c212641938317004a171c11191c887e705e470c409d903e17cc10a883c812f0d148ce403f812e01cc647809d00d200fa1edc7b303061e5a19ac31323c90c3e05385e50815085e1ed80370ed506b6243834b0872194480485c7035a301c6068c05182613b41f18423042e3004256802106661e44309421787c613b41c783f2835b121c1a5868f00420bf451484ad192a0dd4322834f06c206b45bb8c3b18862fe40ba8bc6835b0c3c19a8217035a2d9219ac0d9186a1e346138575071e3cba10bc515066a2fcc10b8bae866b0cd406281ad17790c3e5b78c2f183a30fc5fb84ed071e108c187847e8d1f439c347817f16dd1a3e278810302fe2df45b2850d07c61a3a221cb31030205fc50280751541007e00f8442803b007c00e4021803e0082342c01f0d09211e00f8be8908b007c5f14843803e2fea420c01f14c920f600f8a7a9077007c509482d803e27c2410c01f1639207e00f8a8c9037007c5e74819803e292a409c01f1899203600f8a329017007c5e94807803e28fa3f7c01f16e91f9e00f8ae88fcb007c5bd47df803e30423eec01f1895067600f819c8faf007c5b147bf803e2cf23dbc01f165d1ed600f8b4a8f67007c5c047af803e273a3cbc01f182d1e2e00f8b8c8eff007c5ee4769803e280a3aec01f153d1d5600f8be48e8b007c5ea4721803e2bba388c01f155d1c2e00f8af48e03007c57b46d5803e2782367c01f171d1b2600f8b088d8b007c5cc46b9803e2e8a354c01f17391a9e00f8c408d43007c5264653803e2f22323c01f179918ee00f8c368c0f007c5ff45f3803e2b822e7c01f16d9170e00f8bde8b7b007c5c145b39fd63fba2d6ce471f61168e08a866308c1146650385188a9737b428dcdf9078a37c228cc8191c11142e037828c8a0f129c72b40838106039c93144eb803e064401044e983220bca272cb4f05e6060451242f385e630521a4c3ad1e6d0bce5a7834918064b54274848709ca400c40082f2841b0d742fe86750a1a1b44400880320061bcc106847a89d330541a48c0318120eb424986751e6204c47a8434986922d3a272c01f0cea144460c85a908f6049c2118ac30952303a1a4c07702fe2b0a12cc6a70d52034204bc1b706923f0404b87e480db0d141808fcf259640c400b831b063a01b40db9157257a0a8c3858115107a1b6a036d2cb002e1394036868101ba18c424d82591d9d13967e7834f0602168c06e8585003e0604597923f1705126e00f928088eb217410382091a910e5e00f923f183106b627a83e3035a11d41cb41ad977606b45e3439796b606b45bb423989f2204404785bd04710e4e27d8ce4854b0a943104385890e0b921bfc39b22aa1adc22e42e78bc201ac41486a123010b061608b2b0caa2cca160c65710590aee155883b145a3c343498f7c855719443b48a2d1eea1a64787428f8b9e2d0a11cc7f1074d066632686110cf9065e33a835d152d064e0e59254830b1234832818a82cb47d435840d585c608e2066c01f11e102de00f80b9016e2f02036d1f9003f01b40668197003e126a066c06d030a064c06a819702ca1b3c52a8361019a146444982bb05ea13a20b2c06d25410356036819301aa0664066816515150666036819301aa03340c2871114a5065e956806d80da141c3aa806d068a086c0cb807506fa03341a081850b66270443c871106fe1ffc3cb89cb1f2a0bf47c5811517b60ec2066c4e5255a0334147801f0326066489b8af2833313940c992ad051e007c0cc428f89ca0a3c275851907a60aac1b086cf068e142c1b8839305be0ce48c782e706ae09b48c6867714e220040f38751057a06f412485fb0582126a147c4e50326035495681850a320f4c1558a530c0e0d1c1cb87ff051e0e14430918f1b710a3e0c9851907a6035419c80cd014e056c2f684b90e42194496682e705be06bc14744e580da1394283c0170ea913963aa80750f5e16cc93e819700ea191c2ff837d09d60b021dac3b509c913a603a8a5689cf029c7ff44e5976e17f45d9416582ca442c56f44d793a6135c590443f904210fa1c9c1930725135e05d80b716e112465208335142910fe2f989f487ff36d46c684791b510c7e029813885cf06146dc42ab830a18ea14dc313258d08362608414835b0f8c199877f10dd04962f68bec803f064c03a801f035a1b141c940d5830a049200fc075035a13ac06a801f06c2141c2488a0b0b5a))) (q (q (ReplayFast.packedGroup 6 0x6548f440b7816e208405d85ce8343051c02e814d24fa08b2089c0dd022505362de8181028f051c35080bd00ea1c020a3c0bd00ba051c00e927d2109051e00e8c2c822702542e486c4817b05fc2de817f003a063c3d7405d80ba1c2c0bf87b280bb017430380bd088609b408940bd85fe02f2089c0bd05be017430387dd24920174303812d0f6502f631883db017a1f7402e860706ae327c3ff87091f2a044c3238acf0b8a110c1a086b904da13dc8a583b10dca080c3d981770512324a089c7dd00ba181c35381750f65017602e83db06be224a078c2eb0885017602e82f90e1606443cb405d85ee1c2c178844305be063c0028717017a191c32b84c30fb9010e0218313231d010e0e582f506c60b542e28db706f2463c18a83470a860922005c00b007317140f6834519c6077426c400b8086129c07e8043094e0e5421a86d906c2002c18a83710086078c28e871700721a040f98329064e3e9402e80e910da075c1258fe702260f145ec80f0822741c4200405d83c60c8c285813b0d021f1c8b3845701e20f12021c4c709f21c5c01c813b0d020d84005831506e20b7c0f983231f4a17bc5ec806500f2075c0f1802300ba459c07d80fd01e20f1471b845b085e3d440a68021073a07d42cf82431296068452a403980160c547c9400b80ea010c01c84f9086a1b641b08fa50e2e04ec089800b0f8e10b48b3831304f60dc403c81d704923f9c333878482271c5c021803906c210d436c81130a161e6a089c13b004201e4037828d048e09340ed901d1fce0e94079c0fd00c7051c67e404397b2010c01c84f9086a1b641b08fa50952018c03c84c708c205bc01380f31066199c4088fe901ce0932021c043011b0234084c06506d5010e38b813b086a1a0401c84330db20d847d2816f01d6459c2168313064a09ec1b8879b01e6044c28e81cd07f603c471b804302120ae60a28dfe821337fc0848f6c81e3127c07841cd890a039c0304113874e20cc33340f3a02e0e9c665851d058500e627c84350db20d847d2871701f600e40468033240a008c089816f021e03cc0e68849202e138c22e851d094e009c81283b707ce134c34080fd078a03c40bf82b90f71138e80b88490d02115c854839d073609242da81d7057507360468361240a00cc011810f0e2e10d434084f90db23e9433480270e4a0dbc2ef80e7048e09340e681db1fce3fa4271866708ae0aea2efc40b08ae204224fc17f06ef19d41c042b985d60682078c675155a298c54e923715e500e61b0920500de00e41b0871700ea03a414680f117b200840708fa5086a1b642fa8079004e0ddc196868106de16fc12481db093e115c15c449f81f61ee40bf8823167e0b8c24f45bf8b7e3f9c3d881bb8376079201cc039016200645ec8075022d10d61bc8301023701e408d4377a046409208dc36106f20ddc18a87170f36046c189806f051a10d409d9166886b12cc2944309820205fc57e41a7824e04a459b411b86c21cec08d84f906ee0c54189837922a63e9438b86810f421a5418485290a4e115c253805d0f5a10d40d385af0c86177c01087b98d0203f43dc83c4886b1a042218fe71fee20a401084350f7305fc33b8b228f5b075c12447a186c21cec08d84590a510c261b0873b023613e4293836106ee0c541bc83090f37075c1234309861214a221acf6302fe1e32184c3610e76046c2688457094e0d8439d811b06ee0c5421a871701f60de416f8fa509f203f40d0817f0042039c20441a18d020c2424f8b3703422cea24fc26d093e1e6a184c30914d11e6e85c8b7e8a4b046c1db85248eb714d45d347178eb61c5c1b082f506e21de43cd46598cae1964624479b862a1df489447938f1640f43bf475ba49e0bd40e5801d0e2e36dc1b083710b8a0c5489485438b26150c0f2874f225e06ea2a1c6350db5124e0bf85bc8613195c01084f714c62c5491f848709260c2426380fd0a86456a3a9c4fd00391c5e17a87168afb15f47cf471786c6192e83f831303960b5231dc17f0f6d172604980991019160e2c185c88c1f3a9c0a88dd68c13040422143a187424a7c30743c59e763d6c1e28f288a37078c0ed8e7a828f1e4428d8ded028e389228dc3c50a36051c71446059dd63bdc1e48ef88b3b0fd40bf8191238a1804589450782fe06445a144f182ae062630181890769055e2788157029638e2278cf07029a3882264c7db01e21f1c95744c7898e1fc2248d17710210ace1598ef2887b43640ad43f5832205fc5a6439183220e0a1a4c507058d0cce2e5875b22990cae2b883208573116c15d42ab89ee3372137c0d904dd07c619381f084df2d243018349168906b626487b881031324040410586661c5a03bcb6500ee03fe0bf80208183063c0104077984a03fc22180c100ed03fe03a80ff032a001207fc63b180a04145f98a29187203fc5b24105986a2d9431d865b0ea61e8423f8c31095214a407f86d7187103fe4578c3480ef01dc002818116c901de31d836517e601dc61880ff187213f436b81ad0a5101de5f9863b0cee12a403b8c1b186a1a041ca864b185d03fe27b83410caa059461a40c19b6e309205ec01d102500164e880bd000a293a05ec0bd06fa417c1a380c1219627ca060d05f103205fc4db8a2910ba2852002c4f706fa0fd400240bd86fa417c00288190dae22bc5274005a0ba) (ReplayFast.packedGroup 6 0xf32056c0ad032a0a321d1c037092a0e8a24ec18103064a7224ac4f913d112468d98f26878315341e0448b8a9a10fc5b94483892203b222fc529230a133c27d80ed10221adc230917681bf359c06f8daa889306545a243cd832a2d1a1e0c38f1e810ece1e083b281fb0f3407e43cb879603f21e4c3c901f910fe24e80fc883b125407e4419891603f21e3c3c701f90f0e1e180fc875f0ebc07e43fb8b4a03f20c5c48d0315028e051928885ab13bc16a43c581de132201fc2f9007d090e121822c876b14042d143ab8286049214ac0e70529011e023858287430bcc512433386660c9210bc567042d087610e832487231c5400e427f87564afa127c27f049d0d362878540869705842f540078026001a196c25504b62ed2195c43f09ad0c7620e84bf08310c1637b823a8593060c50e42bd8306286a14fc18116990a360c08b428507051c7c5852a81ab1edc3df828d00da1b2419b80d505050a3637086df0c3e0d2a141c2830a26173a141c7ed0f7e1edc171826d06ae19dc53886cd10021d4415e81bd050621047e181e70faa05342de861f003a1b840a3806d0d9209740f4882106c209242fd87d085071efc33b835705c609b436688010ea20afc0a1884684df0d0427b817f0f7e1edc7fc80d50fd9091662b846d08d6386a111c2070ab608c413287410e7e1a0c30c852c83e3384c62b846f1d8107be0f6834506c20cb20cdc3b503361c3a0c5c5450316195427783050f2a45620e0c53701f906a63c6868e827318f44118004824b42440c880f182fe270a06dc6810575022e0c18c0a810b0a34125406383222eda006c075063a007414f8125004203c48c38753069a01bc03c832b001a14a4263845f03f6330c35b806301b20fec0f1882280c7007400684c70ea60a7c1a6812500de01e4195845f03f6198c91d86610a520e5407e831d00420e442b987b106060bb4302400d869a0074092806f00f20cac14f839500ca091418e8021001a018c24f83910ae604ec3e382ed1e0610b43a9801d0d4a1474611808a80c701e4006829f010a00748c380d903520d34092806f06560e5407e806500421d4c06d86b708920eb409c81370442078403141a9803a0a7c092802101e20d34190822303c242ac0a884a481b700748c3800d024a01e41ca80fd063a00840bf8d0904dd0216032806f024a1d4c00e834d0d4a07b40f781c1085a07c428e900901b60214074400d869a0074092806f00f20cac1ca80fd063a00848c381e3001a07b406c8482801b075c03c806503ba00748c381e3053e0e54122831d024a1d4c1a686a5044608842ec8353010604dc21684e10a3a02cc0d48303001a0b24141431d803a0a7c8c380390dae1e742208fa501b214a40d6865d03c60c741af84a709421a041ca81d70b3d0a7e00e829f0dae2194294429f853e00743a981250042461c1a6807901fa0e841ca8391078a120e2ce883e878b0d3400e9187024a00843a98865053e01e41d08395072207e42d085951fde078c0ed83c505b2330c02c8de309050f1609d84f0872303f42db839103c2076c637808304950e463408390853f00748c381250042219403785291fce1df406c883900ca01e414f849f01fa1ec42b9839187220f1224fc137051a03a221ec5a701f903c603a843d10ca049400e8753069a01d424f86bf01e20ee421c81fb089207841d6806f00ca128e09b883081e3049403a849f07761d4c2ca8021003a461c06e81f90cc610f4253845903c616d40ed858b0c1203c46e88de71baa4b746f0443d824a01d400e8021230e12dc2944125803a33fc21e81248893007428e85c7004a1a9422483b709460d4c25ec08901d1127e00e91870042127c25bc6d707e9129625390d908b203f41ca854a893f00748c38753069a10e429480b321b2116425380fd072a18242a544839d8a3d240ed81e10905022e8668753069a1a9400c842d0115120e0018dad1e623a2c30d8f1e890305fc301445d8032004c06d4441803a1b5c1bc43fb81b213c2051c0a318de00221edc6d70a510eb6216846486571e1c19583a4864b007419243ab8ea613f4192438f875a03f2144c2891035046e36c811a870719d41be437b8d023dc21b5c6110b5645a2104c3ab0412352c1038d68841308141048e5a86ab06541c1434b8d560532199c34b0da60dea161c2c30f0d0c963438147086e090c17e8325042a212a194c38f01f90c9e24184bd0901065e2888196864b488c24d4323894a03f2178c44510390ad625b835705690b5632a816485030a0432b87e285631ab443889c6853b05fc5a4419386c6064a144c821115e194a126c1f90b9a0974926424381ba2134343806d80ea01b40a34203a0721fba0f9c0d5248507162e7910b1041035633b835705c609b47c8872701aa1d6436582bd1042079c5154147886e1a1c12186a1068e051c7c9882c828f1ebc21b82430d421a1c101814720621a1465b88010ea2145c30f834710760d5411585ff06020dc418d831d038a1b548ab829d0ed107162ff822b0c3e0cf40f48255038a07cc15885f684870d0427b820310761a1c21b87af246a45d43b487ff06860bf47ca90ed0d62203c40342038d0e10dc3d782f706be36dc1b88769068e1a84457837c83eb0c0444941f386b6110436841cd8cb2110a0d0c4f70665053602e80bd028e05340d08021226e)) (q (ReplayFast.packedGroup 6 0x1b5c5ec85f909f2464c00b901700f603742c2901d046e199c2b8810d02da05740a0410d804e03740ac844d021908de06e830106f21b5c2c28bd90bf2464c00b901700f6009c215828302b2116c086c10d046e02bc1644237905208da141cf93062a0c048c9816d028241ac7f490c284a7035418083790dae428490682531c8e12147c58343022a45fa129c301002a0aea088d2b9112103561458111045a03740c08821245a0c047c98bd90b7a0de418a884f1f8603543f687cd1f2249142c24111845a01b4129884c802b005425680dd086e0054256806d02222134129849a8223005425684ab01ba0d84141829f01ca2144088884e853f005425680dd0516161418085808517017412e8242802b121c145829f056a01b4426885304ba094c0a6849b17b20c0442783790cae0b8c00a80d4856b0a2c14f806d05ee086c426831304a6126c0b08ca6853f0394071828b01ba05840b5877906f21b1c14f83bb03b644b42d983ff0566351c6b284791aed0a7e06e816b06f21b1c36b816109520a7c1598daf072a36a41ff91b30eb641846d242b380a20a5400b90a6853f34fc6ae8d6f1a8e014414f8d65236611e46b18d770eb6418214fd0251c8e1a5c6ba4291832a0a7a145c29101ba1e8c034902701c60a2c6d4429180d2039406e87a3204e418c6b2828b871e06660c084488327064c3868199194d0a26326867c850b0a24297424d857a272211ec38f0b85086633a8584841f060c581420d860a1f0a067c0cf224907ae081813083934b445ca4177851605dc77884791e1505de23682b282930e2c96081c8812b05245828333168e1fbc0bb8b79230e02545bb417786662d1c0a48b050fde0d148c78b390cee1aac0bb85150ef2464c58c82fb14c22cac160833b056a08620bbc333168e05245828345231e2ce45bb829114c20c047c98fcf16320c6c27b920304321ffc595887d0d6905260a489cb02ee07ac5bc820d16ee12ec5b4420d83d605244e5817704a60ccc5a387ef0db21de417d873305823ba20f5c333168e1fbc3de85c70dae0d1c0a489cb02ee094c11e81eb16ee083459c417786662d1c3f78b1906c205dc7d28b7882ef0ccc5a3814913961fbc0bb8b77031e464c53041778b9a05244e5825d0c3e0cfc3558333168e2c641b084f70dde024c0c787f50fee298439a86f51f160c04107817716560b04142824c852305240c789ca812b05244e587ef0f7a1b5c62785c722a62d7c58c8095080908f60a489cb226e48b45af8b19056e2da2106d22916d1052611e8b2b08fa2ce41368357041a2ddc2648b79096e2c142e6833705821e3c17186770e921d4437882bf0522462c0a4834c88fb08345bb84c916f212dc58285cd08fa2d1c11e8717163217fc12a82f5058217e477083790aee3b7a264c20d16ee12dc582847d168e0e4458c825501b2180c3f786d71dc912de0068333168e00e458c834516f213dc11e8b2b231e086459c423d841a2ddc25b8b7906662d1c1a18f8d05f6463c5ec834f16722c6433b92030ffe200c7ca8739047a2c1425fc4f70c1908f62ff833f03d2095411e87c0896f1fbc25f86d7037d127e328869c841b1fbc1998b470db206fc1068b050fde0ccc5a3868b06be2ce401c8b19230e2de427b8219165508363f7820d0ef2127a106c4b7099208340df8b4689931fbc36c849f968e083624f820c896f1fbc59584b70db21b4c5a38b7906a248fc5b944b7896e12fe23e8b46896f0b7c3f78435163207a4294848716560cdc25b8b79191a2da41af8b730c160a4c59c44b78cae0b945b9449f8fde464c1998b4688fb06441a6c07514c10cce0c88a6106ca01d4146420d832229820c2cf3507863c8a098c18521e102662a6820c811f02640a389c306fa286c33a808f0666287423e848d1fb204c41d04333828e270c1be833307422e543ff8f9502fe26a4254849e8667051c1be84d10132023c821854d0cea286c07889a9095204c62bc80050bfa2152047c9c3096e023c1998a1d028e0df44e184a90262023c1998a1d028e12a48b1834c89430e3c7984333869a02641be89c31fb204441d0833313ed0d361be8675143600142fe834d143a11f4247c48d10a90d36002814706fa286c4e1834d090e129c106c38f04190d3650d80050bfa0df433a8855028e270c1ae837d224a1ffc7ca809909a21314267854d092e26a424f83a106fe14a204cc14713860d741be8a1b0a0a28641f18099091e00142fe8675224a0d348848805143a0e3c253885508d213d43754099828e286c50c83e313860d741be85050cea13d404c80050bfa44941a687ff1006287437486f3082a11a41c784a710a9026650c837d14360f8c4e1835d01320d3450e4099828e0df44e180f1135212a404c813187422e547eb849e8133051c07889a909520df433a8a1b230e1b4c4ed8099099615341c78d67026235fa247c1471386128450e848f095212de0bf89a88943286c50c83e313860d741a6837c891f023c50c814706fa270c26780af09ea461c1d08b9506821ffc3b387090ca205dc07d889088fb28740a3848706fa108c4e18a1b0a0a19d424789a9095a0e3c23e448f86fa19d44e18505024e14fc247449f828e133c1d88fc30ca227dc08a8890892b0b040c08a0687a30f443fe43cd887a0012164cd651ada11b46a3428d851a0b244e5428d8302) (ReplayFast.packedGroup 6 0x2e420cfc191053904c60c8817f026105d63ad8fee829319d489290dd0d3904c657f828f169904762ad85611e45046e21e854d0d45007600e814682173be477591b31ddd037e1f485e881a7195c26140b986b20314305910b1006201439c87130482484411d409d82fe17ca044d1b31eb9019e1c78f3280130084004913700ce0cc40108009226e019c2c2867500861b6405c8021001244dc0338585013a22bc0c089a480cf02740448021001244dc021811b00ce034c5798a8b14f20d04117889d1559034e010811b226e034c5488175113a2aca069c6750db214a4243877905be0b7204ec0890042002489b80430db2298c5348675013a267c08d8529023a0fdc04a923f094e29541c7839506e61a047a3409d8042002489b804314d2298c33a86d9013a295405cc37306f5027627b83410cea008432b923f1f860c2c3f687f30fea1fdc7c886f10e6a1bd43b085fb0c7e190496b85c70b42294434f8093042502260108009226e010c36c8adf14be2b9445781bf1535019e2f286d905490026021802109f603d40048a5f00ce29d43fd8ae5068213dc0c089af0072029c41585e9013a3372033c0df00122b7c0338a5f01ea022457286ef0fda3e4464f818115561c5c4d7408981be002456f806714be0e440c089ae80cf297c28880f51512095441580d907e61372004c0f50012019c04485cd068217f47ed82ab133d022607a80430012019c1ef80df004217f433a876110061f64198879d0dae1ef42f385c7105e267c04c808901720bbc7c190211fd2155c11f8fa305b2129c1cd80d281730d1c02186d7004213ec0908f6a81131a048238e3e80cf002402180f50bfa019c5ae87ff1002200c7ca90030e721f0c04480b90e2e002c3778af3156611fc57640b98dde2a42044c0430f3a1b5c1c884410ca214a454582df090e065a033c043001203d4531806714d21e7436b839108821944294808914a5019e33c86ef14ae1fb438b8f912216294a004c04301ea008427d8067001229443fd8039014e29a41fb85e91fca09440e8400981ea010c01080670bfa13ec5ae87ff1f2a002453c87fb0072029c57985e9229602762e381d08013010c010806700121e7436b87fb07221104328852914d6022616f83848013010c010806706ba13ec04e81310072029c07485e9001202240e8839300f245da04ec0430042019c07a85fd16ba1ffc7ca800b01b2027453f914b0b8e19a404c409d814e03a42f480890726410c3b8838f1e6d019e02180f5004217f403387fb0b0a02744cf89b916ba3f6404c84f706821ffc4d884a704ed027602180210ff6161407a85fd04d6060453486750ec21ffc4018f950de63f0c876914b14aa02542e3809d016a095c84e8361244607b43be868901c6335204ec41b03820f848aa406793420604528404380861c44085883d013a1c0419f87210be60b543f38067103e05d442040678e221c8464f88050e26200480187510042210409d88470cb649b43ae80b90f8e051c033838f0a9a16a2021cdb70eba027438085f31faa442c021881e813b042c41e85f30e4200841928503003a44dc1a3875d028e03d412e809d0cea17f47e98fe10ffe200c2d087d90c5a171c1dc865102920bd40cf41498e8e0cdc388835704da08045aa410b8be61c8401081490e020c942818c670bda1d7407a85fd0ec21ffc19c81e70e220d5c13682e30215079e25c8700829317cc390868702921c4438b881f06b636dc91f875c829300841a080a7068a327c3ff8f952296171c2738227103e079c3058293237a1d72098ca7f019e29da08ec34105aa222409840df81be08342f940df81ea008406f81490ff6161401c811c82930f7c09d835f0e2e3e9453c8af3151613dc2e88a6281bf037c0a481cf935e060452f414981be04ec1af87171b6e3e941fb8ae5247e2a6a08ec0a700b203a206fc11d01ea037c02c80d900f217f412b8db2823b073c141820d01be048c09d87170962052438b80210dae03d408e840b073634fc129411d8d862124810867d0239073e01c813b09620b3c84e82630b2e073c24c81ee841b03d410680f5028e048c42080b90af9083609180210276210438b8059103e08343b9883c8507493c09d425390ae26c206fc54d071e017c09d80df0e2e03d406c882b1e6d037e1c58dcb096204ec013838f00be03d46818dab04ae0b140a480df0132267a07ac0f500ba0c1c5718af114ce0d741418ab102ea2a3c005839115d6094c57c428380ba0d7c6db8fa5088648fc57c42539fb2299a123c3112255044e06e811301aa091a089c0c101ba01b405781131aad091e010818f028d086639b840708de11ac71441599b5a36bc1e38da8821b086408680d506020de436b919301ca005406e807b03c216cc15982371fda05646af82471af9056606e8158848f1a346bf42379f160d0c18d92bd054604542d6421980f603541808379232604342d986d701c6005406e81591b76037410c41598a9a1612086c0d5021a005c8c980dd01ae036407181591b7a05760c0860282b3043400a801701ba035c0718dad021a01a403d801701ba035c07183c720510436180810d00f61d3c06a8379232605641b08bd91f260c5412485bf048d056618080e3002a037406b86811b3d05067f582ba821b074c34080d504a60c0403481e501ca005415d830106f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2dc07d812d1f861fb47c89175115e210a096c61f007e053405d826f013a007c00e877f0eba202c33b91750ffe20047ca9003076219444228f9903421d54096823d064d06862a68754816f0d7430f814d003e051c05b80750eb902de27b8341003e051c32b8fc30fe61fdc3fc87490dea104405b875f04da01d438840b7861a07fa04ec3ed007e02ec04e87ed1f2202dc036802102fe03543df40b7807e0fb430f814d016e0084114817f0f7e0fbc3f2409d87da02ec30f814d1f860ec4876903d0ca2027411487930d520d0c089c2fd22a103fe7c880d5a0de173a04ec61f029a3f0c05d806d004212fc31d403f817636dc01f801f003a02ec0a38717013a16f405cc0d51f85027601f801f003a02ec0a38717050a01d400f801d013a442c3ff817f1f2a3f0c380403f803e007405d81470e2e0a1401f878b03d21edc1af82f5231e0c4c05c85c2819b193c2e080e8807f033401f8baa819b00fc00f8147019a041c38b811301fe1f5c3db80d524f103fe00f8147020e03fa089c01f028e041c010801d092503361e9803f819a007c00e92cb0f6a0d7401f8745072e1f7a01fc01f007e051a06acfd7038903361b280bb87a602de00f8075028d024e03792b0803f08b400f852b00da060408991370486212c2de809309ee02dc6db821b05ee213c18a83790cae4b243fb82150dea126c10184ff1902151c3e682950c66074205bc181045a090c049801f022644dc2de884b0a5601b406a87bf1aae0a546cb80bb03424224427401f831e007c0c08840803f033406a81f5019a017406e836101ae02dc06c801f1b35068617e92231041061e0c38602818f0d7428886d11002200c80186f308f60c9c260867e81570a44002409b851a026c19480ac81373bb47138da702f2026a048c79f070e0702024c04100920d0456287ed1f2227245ca837c80930d0456287f50fb21d343f687891f22172c27a83e31f3e17f428981a11fa60c648859143142e1bec3148415012246cc2388049018e19b41d94041938e145c1318a3504ca283482c87ff1f2a0ec48768651146209744fd80ab1432271c0a3817f00420bf408a84a90082118a132c25d13f602ac6db8a1884c709744fd80ab1432051c36b826306e62832131c25d13f602ac50c81470dae02cc51889c70cee32dc400900308fe0df212ec9c704ba060c50c425d84ba00840bf89c684bb271c0a3825d146212a41be88af07b628d212ec14704ba28345148a35067643c43f987950ade0df212ec41706f9065e50c8329143904468af800f03c9033e1be814719da276c0cb89d70222277c211848d019e0dcc12e89d906c227544dd847f20060bec400877924060012067c1470dae2794067835d137509760cb89d706e63e844ec867b1341044667689db032e275c4dd8b950ffe3e5467a814705fa12a408a816d07b6014c4f283b10ca209c40884197832e279445789ba832f065c4d081471452276424489ba832f0bac24b825d032e26ea12ec1470ca2195c3ce89e48477014c11d41058846106408240c5857a03140c1850884af05fc410425386d23bd2128cea903c63b4a122c0090ec62af20bbc0092095050632a809481b7003c3d840418686051c12280410282036c13983c50545050627c84a708ae111422a92a881b7036c1a19075054604fc18d82750ae20dd436b866481b712b425486448083091406d81770fb601041d485671b6e05020bbc825027d036e6db81770fb61afc06d4177828e09146db8343054604fc139844b07460f441be8681070620240b68177004205440a58dc8848b051c72b8349048a0a5c14c84c7112109161a18245028e0d246db8bd90ef201ec06c870f004204ec0ab4245858e3662120c34305f63e340db92bd0bb6425a11fc65513a507c612281f08477431c03e420b81ce102c2e04185830a3d2a0dcc00f0b6906c67918f5523663cd204dc36901c6270a03fc8271d8900ee1f8820b038100a611881b2801f076c2d885312182078c2b1800f1df615947b085690006159c791802f1c161c6c30c8e8f0b5e3cd40278cc700523904120400f801e16c429890c10075011e7418f25008e369201dc5690006078c2b385630aca00ec394871d04763ad201dc1e300533a9c73a8ebb009e1b042c382af1fd63b3a007c5690006078c2b385630aca16bc2d885310a9e430400780dd1fce00a411580d7025500a610381b10e3618640148e7b198e3bba014c0dd040e06c438f87cb0e361f3c30c8029198e3c5c79c8f37050e011c31183d7224636a42218d6507da226c01d402981ba3a0c7498e851d220f0c14385b90c463a2c6c98443002a06e496d400f8a9e15942b1856703c615a4001820703621c7c3a1871b0c3214c42d890c10b5e003c00286231fce09447928f371d223bf4115812b07861dbc2108f4d02c238d2007c54f0aca158c2b381e30ad2000c10381b10e3e1d0c37e871b0c3214c42d890c10b5e01d40378fe704a204ac073840b0042003c11f851a801f0da4134814b02a2188c7c48e351bfa3c9401483f1013601fc007425184ca188c79b8cc71d2106c611d81b125a63baa120c22b215a3d7a11fc2331df908ee01787570e62382c76682071ec108be0bf81a8844f05fc3644213a00232fa107c02f073108360c08b1284031e0436e832106223f1a0f3c36106e21e047e341c1841e) (ReplayFast.packedGroup 6 0x374283819f09d204640c4c01f028a05e615f8df88233009401383b708b20f8408c801f09e6052c1a086b30fee006c0bc8eef1e663cdc75d81dd03ae045c00182330abd05e623b84730dd5046627983411ffa1aca072c013025a0eaa04dc013010b04b4045929f057a05f409240839d8e3c8400180dd1b5e03cc0bc81d71df21d5c0a583690e3e1c640ce403f9d7646cc75a401b9eb2124479c40138026020c3d48395003600fc0458051228201f695d808523663aec03e8d64810b358c75a807d81ca0f32033cf3b1eb646cc794403f80a2440c0dc81e103ee020c35d8c6f2019004e00d86c7072a00fc00b8113002617d200bc1990582019a009c03f0116004c010816b02fa4a7c00d86c7072a121c03e8113068a20d41b881f704821a041a783ff002e483410f82a31a7e10f4503814880fb066416080ab0cea026c7f0403f8036004c01086c7072a171c2d085631fde036c0dc859105260ffc90d812b02260a8c106824d0c55004e00d801301b606e490d81f70226066c71a81e302963bf2009c1430116006c042807d007e004c0c441179d0a46cc74140f39e423ccc7638e8d0c3636ba009c0130ce20464092811708b2325a01fc3950036050c042807d00aa1ea407981dd007e062616485f4807f19c412f803f01b23cdc7ab91b31e4902160a1801b072a1ea4019803101e6075c0928d3f02260db400282cd0bea3fc421e803f1ead006e04581370b8e00940c38027010a059c00d413786a612f46144085856e0e5404582bd0176035409b85f502261adc8108075004212cc8e2819f075a03cc1c7806f03ae3cdc0428188826f003403282b7072a022c15e818701aa009c03a8021096603cc09b81dd01d20cd405a916701460cbc1b784e9238a0fd4283819f158a0f8c286838f203d028e05184a2826f171c0128353223e04da164c1130249022e045812d022607dc860808b025a044c0fb81b905d5022e3d482c905ba0b8c2b18fef037207dc12e80c30d6e3f4404586c685d71ea414342e38f520b3a16ec7a905b90b860c7804085931ea416482dd8c6e0b3e1ca828685931ea405d82b721820a1a163c38b2099022e33a80ad01160a341948f2c858b15347ba42c1887a02aa12fc24718dd08368db825f04190afe6f891b31bd90af60378786856f18dc05d81b8856b1b1c1c7854d1e610ace0968fee852f10742504287852e0a1a147c28f1d890aae05f840b081218dc26880ea824b049482542a586aa0e0a126c1990bfa02aa0ccc19904990a8e26f8004853f0a7c78c855d1e850a7e2aa85531e3502461128090853302a4057808704e90a5e14b82991e410a7650d83a1141219e44ed429987863cca14bc287078e0f2478b4171817e05c47e442938c6e07dc03d81b8847f127411f828c852310fc146428f9d760f0c75a428b9eae3d341e38f368117122c2a6843f01150a1e78f8f3123663d2200ec7d300390806100801c850b464c00e42398472007213bc45f003909d63e4801c84e7224400e426fa2e20072136c483003909ae252801c84d3149400e400b80160072132c4350039098e1a4801c81db03b400e41ad835a007212ec4c700390206040801c84b7216c00e425789960072121c89d00390846108801c847b1f8400e422d86420072114d1850039089e408801c83f707ec00e42158c420072101c4af003907fe3ce801c83eb3e9400e41f38f7a00720f4d1870039074685d801c838b1de400e41c1a17e00720d0c74b0039061e28e801c82fb12a400e4153894e00720a6c4f90039051e256801c82831b4c00e412d8db20072089c6d70039041e294801c81ff149c00e40f58a460072075c5210039035628f801c818713f400e40bf89f6007205ec02d01e902ee2e9800d03ed00b603c843d005902e63399176805b0e540048021005a171c05c808d1e66078c0f08eef00064b341b4820714dd02e675d808d80120232016c395001200b475d808d848a01b61c791c4805b0e540048245238a0e3c7998f35005a010c30b86011e6d00b61ca8021048a00248e2838f1e6600b41c68403079603a43bd80b50f1217f418e402d803a091400491c5071e0e5401084fb1e2e00b405a80e700da1022016c009004203a46d480a703c202e40018a5900ca02340f180bf018605e40758eef005a38a48578df0813b365c75d8ec70826027205cc25b02f9027606d8eca80db0f848e2863902a6296202ec0092389010e44f8a82807f061c387401f9c4a38a48d98e30803b02ec00f805d008600fc00e926a80bb02f4036805d01721eda02ec09d0175010e06a801f028e02ec38b804302fe1b2401f805d003e00742de87bf0cf2173a07dc1451bf5035606a82570085035601f805d01f6095400f814700f200fc02e80d5003e007421e86db1db902f605e804281f7089c021409d85f6027206ac01f028e01d40f1803f003a1b6c1bc83d2816f0d7c7c7821a813b00fc00f801d16a500fe01f806d82fe010e05d801f028e01d4021403f807e02ec0368343013a187c0a684f706821efc3eb8677016e0ec48a586510282171c06a87ff0e120b8434087e50a9a044c423813b096a38ea05bc03f0f7e03fc3f6406d8c3e00fc0a68341017601b43df81f30f6d01b630f803f029a02ec13780b701f601b436792370f1503ee00f81470042041c11440b78c3e00fc0a680bb04de)) (q (ReplayFast.packedGroup 6 0x81c5cd829717410166016807f0e0a0e540218075017a18f404685fb020e02f40a080091d7a017412286750ec2031c7a087ff14b229a415387c50e120d9c27b8238805b0e5403a82271ada00b40e981d71dee016405e80090bca04a475e8e5906d20814537412980ea023202cc07f006e01d4074802d03ae3bdc136814b0252002c02c8e2e82530e5403a802d03ae3bdc0a8814b00da37cc6618e2a805b03a403f803704da041c1ca804300ea04a4016812d0016036402c828b043215d2016c02d025201d41ca806d033e19d47a0402d825201fc01b8075008609b41ca8d6d044e041c05e8009005a18cc2f2828b0b3e053c22883e506060abc097412980ea089c02183951ada041c8d4868105160abc094802d025f0234097412980ea01fc01b826d01d21a04094800b05ea0164896412f872a010c06e8e871d7a3cfc119857f038615243958e590e86077413383691ded04a61ca8075023301b47984063a4a62a04929869b05b1010e021813d0f01010e03a8063048a1534031807500fe076c35f8043030a092c1dd8d9509422a22031c07f03b61afc0218185049604cc1dd8063083a0a5c6ca811880c7010c099819e808701fc0218cc300ea085c05e81e302ae018c2ba800b033d018e0ba804319860eec10c4043826e018c099807f0d7e06140978149077601d40218129033d061607381070c6e089a099c12d020d04be03a81db1b2a06340694063826e01fc10b86bf0266133c1d384d1017e01d40ed80bd03c6061420680e703c23ec429e812f00c636540c6c41d033d018e03f82170d7e04cc26783a703c6061426880bf081a029c0f08fb10a7a04bc03a80bd026e05241dd832300c60672097c1f30b120dc48bf923280c701d405e8063031a04ba0cec075017a168412881511bb1061603f82170d7e04cc26783a703c6100c0c28106831b04a419641859f621adc42485510909052603f86bf006e076c10b800b0496039c083822704ee18dc0e84137826e04f631a8106826f162c03f82170d7e04cc2678fb1074d04ce03f82290d7d04be0948b8881f309ec09d868101f21eac2174129852e04660c88bb281db05bc216840081a71534122407f820e034c16781290232039c0768013070e01dc09781850f0201fa097d1eb059d04660698dad01a604640de80b502523c7c7628231059e04bc29d858f0b161634798824b1e9a3d442098bc300fe3d4c7a581e103c6000c77b868d0c363d3c0fc86b7243d04be09782ce81a704a403a80d2825f04a40dc4119823204bc74183c907863a341dd8e84825f076c80e82868233205c143812902323a2a094c2cf0102041c31b827500ea0084191808104ea041c096861f0c6a0eec09481e1012104a60f080e7051e061406e81db1b2a000c0d9802f1e3d04662c881b881a70c8c05e406b8a0e0fd42e584e8809704bc035810702fa012c06981f506be1a040048129023104be035810702fa012c06981f506be1a040ff845900120ae4094c17f070101ae083817d02a6012c06981f506be1a040ff8459016600241ca812f071e01ac09481270cea2c8c0808df4825f012c06981f506be041c0be8009034e04ba069c10702fa012c00480d302fe09945bf8b6b163613dc88587ff1f2a3fe40df8b2c81a7012c1bc82df020e05f40048265026604dc5b88b1701a606fc5944137820e05f4025817f001104be340873d0233041c0be804b050638da035c10702a60e540be804b050638b2025c10702a6012c035813d169204bc5a2406b8292041c0be814d01fe046403580bd02a604bc09b4149820e05f40a680ff023201ac0cf80bc8233041c0be802102a60e5408c413d820e054c0be8395027a008408cc119026d04f60a4819f027a0526083814908ae054c025817d072a121c05e8abd157219d41c78df7018e05cc2fd8d6b0e0a18fa0a4c1ad020e054c02582f302fa09d42e3814903922af20a4c19f027b04dc099c10702a604be1c783951e7901c60bf8b6a80db01b40cf404b86ca053407f8505020e05f41ca848703220d4404691c5048a3b0c1298675228a0da41b38f470ffe200434081330596068c80186f1055e38b4744847b0d46012c8678429084e0fec394872d00e20aa4063812e80d717840c6806a826f050c8e241199e7a0e3c0cf40f7887a0522072c703079d026e010806f0026208c04d8263074a15ec22a85350a6208bc1fa867d1ec60ab413882f508862164127815108ea0c2204dc013045e06c2045c42d096500ce7e786dc8027009c2e3808b01aa061c0098033004a04dc02fc16109c203dc18f40338066004c6e5808a806700d4009808b0066044c2fa806f106a04f2019c0130116058401982b7024900ce009805f006502166fc81511df100ce01880330f5200d4037807c806b026c2e380250026022c0c380d5004e00d418f80f7026e138201ac0130c6e0394045808501361b1c11d8dcb006a42dc33a806681cb017c009409b8026058404540138116004c09686370282026c072802102fa0464363816b02ce06740d2801b036f05f4056828d047e0ca400a8eb4834b05f40b58167033a407486081c703ca197c16c81b7034a281c0fbc0150cea3b3a0d2c2a51ed906762b590d10bf20694870419b8ce2409a08cc0e500ea0082072c3950116061c2e38013028612cc30f812d0c6e0504319809b01ca) (ReplayFast.packedGroup 6 0x10e00c817d17b217e2019c01902fa00cc56785f880671a040218585159e00cc33a8f6c806700640a380010066454c04c403386c200040198019028e000404cc8490372005600c817d0086281c00a86812069010e00c817d008500c62fc8681055a07347b6401980ea0c0400083790d8e006400280a90142086c1a280cf0e1e036403d803104aa26f404c89ea814301d400c830106f20e0c34080a90002001436381130e1e03647bb8f1301ae3704050832b1fa61a6487b40a986020d841b8831500ea171491180010152091c12492891fce01ec0f381ba815301d400c830106f21b1c0008075000a01ec0ed81cb0d020e0c21e82c4803302bc05f801901e900c62a68ed680330c0403a8001018e036400c83450436043405980c280330c0403a80c701ae34fc00080d9258200643409011006204548964031815e031c06280190d0201d406b8d3f006202fc26892210152163485b40a98602006434082d1015e031c062807501ae34fc01880bf09a24884000811080330c0403a80c701ae34fc01880a90032000406c80f7101202dc37f811580f6076c0ae828a81ef0c041bc8075018e035c69f80310152006496080c50d8e044c0b68219023e1dc41df848503f5031e1b0830106e21714911837900ea044c00080f7052a1ddc123877d1fce3fa433380c681ef0d84057830106e20c542e2922306f2134408980010342089c2b68ff7202e1b0c4248a270cfa031e0ed82ba815f01d41808379022600040578d3f01ae17140c085f5056206a46b840af80ea0c041bc86c724de02bc1a2821b0d02043440481f107763aaa062c2fd00ea000406c83791b6e1b1c05980c50186043405040c585fa01d406b8db706f2000406c80ad0d8e1a0405980c3021a0e0c7bb8dc1091a205404a40c38d023b5c75786931dc502ce0ae870e815b01ec051c11502fa02cc051802d00021b1c1ca80ad029a074412e8bd908c2036406b865105160564387860302f6137c2a680f6816705f412e83b481470bfc0be802d016616140568001072a0de405140ad85fe04540be800103c204fc331823703a1028e01682c103320e3c2a68f3e8143044c51d834109ee02844fe82fd068636dc7c58a0f06360b540b28bf1146d028645789c880bb000402e81cf00ba01c60c791ce80bb031c02e80a100ba040c05180ad031601c2056c05d02fe2dc2051c0c3015a03fc28280c5090e028c0e28c8d03fe0b7c1a7835f0ca21cf454b40c7815a012a02ec00100b9031608380ad825a028e00091c4814305fc04a4091885612ca040c4b30059008e092800180f600040508133072a00b43d182f902be1a0410c4001838a0e54050802d0f46000433a83c10331000604880a1010200dc063875b0ed601a43408135004602b41cf85e50bae0fe400081e50b36441c77f4001814200dc3b580bf005a02b400081d32442045405180d10b26048415085e301ae34fc0ac812b018a26f2090c11504ba0e9a063c0910142020401b83a50ae23bfa040c1e103b6024404081e4812302841ca828703c202840568287005a1e8c2a682ab012218dc7a94081806e02840408107015a085c3dd86371b7d02b605080ad050a00b408382b5033102b6056802d2582409a056c0ad05b647ac3f440ad805a066a050c0c7024202b40b581c502ce058403a814702fa04f40e386810eb6418480581410c6e16340c980d7081601cc034834b01420a6209ec075028e05ac0e287a30cea0ef40828f3a818f01d40b581c5027a05f4063816b0f46051c0be86751e023ca4767801506d2065a09ec17d018e02b403a816b038a1e8c0a381c70eb6402c09e838f036e3ce20a0c1790216006c146869708763c8209ec16b038a0662090c14700ea05ac0e287a3077a3cf4082c38f033102b603a816b038a1e8c0a3817d0186050407f82e70242087432880ad03320a341f184ed06520412090c1410186051c0be80ff05ce10c41de816b038a058403a8143028a05243218641027a1af40904149a266076c0b4826e828b050406182d90536402421c85dd1f4619ac13c82d706c6076c2dd41439a121a043d181f7011d04f6085928b0035028e215864904e5016e02d80ef063d025e1de814b021501fe010815100fd016e0a8817880730d1403c81e103c6425c00983788023004401c80e701ad00e6309803906c200440f6805b0b16003c12c81ef20d64a2484685c503be09f404b8fe880230d140088fff03da076411081d50eea0e22008c34501ae11742f4801103c2028a09bc17f163d046608c8675157904be299853100161852094c15300ad046633a819e81f7067c12240e59dfa1a347b3404380f2010a01ec03d0f764ac41788400814f029c22b815301a60e540d840d39c66052c0f18efa818f0f642bd40a781f638ca03fc0210296371a02bc057006e0392033c06706463d4403f814309650236313822280ff3d6c22b8dff028a054486c80371e023db471b81d703ba372c74a80031d9e135438d86190f4a36d40b980e71aed01660c3804a807f00fc763404380ea12ca016c059005a01d40108395023201fc016857b020e00dc1d2807500420e54021812d00163f9c240828a805b00b402cc0750646034a016c3951e620164021802d01ce029c03f8705020e01d40368365025a3d24021839502b203747628f4b0c4e1fac74581d30006))) (q (q (ReplayFast.packedGroup 6 0x159c12c8073013229e4025c1e10411010600e8093008218dc0254041803a0104022c6bf03c21cba020c093003a0104021c12d009501062b3801d005a024c2d58259088a016403787bb02e2010401980e880830074016806f0f76024c06485670b560964222805902e2026422a85a1071a121c084829501fa1dec3cc8061090e10bc337845302460c9c0cf403d8a1a107c193401d812600b402c8445003a002c013806f0f7605c42f4803381da042200ec01d00de1eea00ec02d037201642228027008211542c88171006600741168201062e00f42f440338dba00ca020c6af017500fe03c803380ea01a2004c015001100a601485fd00e100a62fe81ce8037005c259801b00b2009c003844500de00a401282c3002e02f41fa843d1ea900a600d8017017a0fd40368f330c4e3aea00fc131001a01aa00dc0170249001e01f806300260a1c0138187002e12cc00d81b1004a001c8f0835300a60edc0204007850e004c019802900a6007c0218017000e049400482fb012d010e0098287002e01060c481768053004c143801708ce02da00dc01300360a1c00b802900a24784233807c8053171c03180130d8e006c1438017008601140718005027200a4313838f075e0104205877d135e4784033805308f2007a020c287002e0084020876523c201540298e8d003e049c06540459b5246cc6d740439e42369431380e30009004e0318027050e061c00b84b3029a037401f8043002606c402d810b03ae07740268cc3063e05e41d6816f088e000c103804500563c5c7908e830c4e013c8ca81b31e4a08c42e08da4809b006c1438017017a018c0c4801f00b6042c0ee81d70086004c0d8803f01ba009c0c384b30006081c0228cf11e2e3c8474183b7009a058c0668f2480b7006c1438017015202f2022c28700c6037401f8043002606c400b84b3030e009c00d804501ce00a48d980bd035e081c079808303ae007c6618084805336a4799862700b6000c1f5802906d2075c085405b83ba074c0858bb1022d01160d8803f050e01146b283f100ee189c799404580ca103c0748559002e02f40a6843323661d9403b82130c4a000c2e081dd076e017c3c84043850e019401f8063004e061c00b84b308660fb4018805b03ba000c0218561042600bc1cc81b10eda01143768e990065010e143805b03ba000c0eb806500620fb401f80dd00c6009c0c3801709663c8408b80430e521c7472e8d6301ce01146d2808d0361010e0218f2100b6075c08b804f003600fc6638e4104560364792404380b607740018287002e12cc0318187004e01940188043008a06841f481091aca03a400d80bd007e037410280890e3e1d0c0c8826104561172021c287002e12cc21980430361022674c8e5d1e31016e00d8287002e02f4085809700b501160a681ab07fa447a021cf171e6615541f6803f0b8e189c109840b0006039c0ee81d31b52042c5d88e848037010c00d809c8087018c0218287002e008400981b1008a18741708d6507e23c5a022c063002606c414380170042010c30f80dd007e02bc022810b1b52075c0ee800300533c5c742802f0051018e79e80891e5500ce0598d648037010c00d8da90002019401883ed050e12cc02c803f01ba0534219861f0096009c074812d035610b427083e706a606c431e803308b2043c661829f0186018c0eb81dd0006088c1098e808067000414384b30096006c074814d00ca00c402c8027035610b427083530c7a04b401f8043075a1f1479d811906d2000414384b3029a019400d80e903560eb43288179009600c402c8027085a13841a980a1036200fc06e84870c3e042c0ee800300560b940d9401b80020a1c259804301ce359405b80e703420fa4084840b1aca0c3c037803f01ba0a1c30f8459021e006c9468032808b000404e82870966009c0218f3d008a039c6b2803f0c3e02bc08581dd02e609ac00d8033806608ac2af8002808b01141438187029a000401080130c7a082c1db805f0311030e00082ed0606042a04ec09d004502de0b98178813b010c0968f3c8087000404c8043013a1b1c2c2837d0c3a07a43718d78816735bc8d98d628087026404e8042806b00d43d380e8815f0004054c14b00b7016c00f40a1800204b407d409d871e017204cc0010102012c096805d071e03ea01ac0350d7e170431e409180021a0407c836b01a101ce000814f01221abc232406980960202021c7a3226e1612019c0df034100c60b780e10356126200cc0150a9a1e8a00bc07500320054000817d028e061c06a80270f460e5400b81b900e601a429e911d006240ac83583d4806300040a38075072a006400a87a3002e076c06d85a104960664055809d0256083200bc0150002005a00cc075020e0ef403d80150f46041400a800105821e8c33a8f4702ea3d1200ac031006601d400a8019028e05f4000804303721e046db8e47092a02cc7b340438132010c1808075002a000406c80b31eae1a4477e409980660c0403a80150032051c0be80010df205d43ad900b01663d5c77e86971ecd00c603a80310d02010e03a8015000203640598f688067044c8184031870606041bb401586c207d400c801505ee3e4c0e5816102d1005600a83610032051c00081b90f0216447e38f92802b000400c817d17b200c40218033002a3b347b086271eb1) (ReplayFast.packedGroup 5 0x4ec71b40118b320a22006c3e30829002e1af829b06e1000e03c83950026006c00581b9000602ec0f9878100ea02f48e283f5003e31fa005c01303c600b400d80130372000c05d853b00ea02f4019802700160de48d680d50072003407483dd09c2017c045822f1df6029c905807e801b000c009800b007200b41bc80d5235a009c00d81b9017601d405e803301ce08bc4368efb010e052c02f8e328017006c36e803e8007006c00981b90a76003c00580330006102c074821500221b7400d80130016000c205801d00661e040f1800d042a05d435b85fd01ca3da200ec0330036004c00781b90a76002c001840b01d20074008c211002217c200ec07523890036009801b000600cc10a80e90016102c0dc8075017a0034424811307e9003600680110db9000e01680250006006c009809f003a00ac01380a5017e0fb40dc8591001600cc03a806501ce042488e808b09c20ff401780ef1be237b46e98dfb195e3622017c00b023a006c009878103721644095824b00ea02f404081370866034c31182131e4900ae009801b00ea02f40f181091d4e183c0a580ef1c2900960f08012803b004c0f083ed0026006c0dc85910f0201d405e800b000600ac0818101003a04740da871b0e461864817820f01ce011a00ec027013e02fc03a8033005a171c1fe802509c2022c08440138016004a00dc00b0026026401f86370c6a187c79a8f37003a006c0058f171d76037401781b3046a039c6d4401d807e18dc04c8f3500163c5c096840b1aca078400d82250075006e0f08002801700c400d802d001601d4010801d00de15ec1d2875b0252019a018c0310016007403782bd074a3f9c411401b806200b40058e45003a00cc03a803f006e15ec02b806501aa0e94156844502aa009c270801b025e084441a809b010e02c2018c00b005a0074019803f0af61ea406a84450c7a009c0328155006a1382005c02d00ea002c019802700de136c05c84250116027c084400b805a01d42598033004e1abc0b88395003a042407680e9006218f401e800b08b900f600d802c806300cc0138171005a042407680e9016a02fc032803109c20f9c1f08457073a1abc86c8395003a121c03a85fb0082002c00d809900ba14e4048842f0dce19bc091803d01f5010622e80e8806700b403a8059010100768f58033008a0072019c567003a00b404985ab04b2111402c8075008200840b88033012600b400e80750082010c04c85a1071a121c026804b14de03f43c1877a8097024c0a6802d08aa00742d580c900b2159c12c80750082008403980990095013600e807500820084049814d005a11542d580c900b2)) (q (ReplayFast.packedGroup 4 0x1e42008c35f203a0b4c00882d88033000c00a82c680270004001801d0026005450489c3049a2d7440086f1001a000400180bf002e03ac11e801505821b7433b815b0ca2006434e40138006004a00ec003003a004e0098124803b003411e80010006001400a8a1b13863e7c40187d910021bc42fe89db14120a7419e82c10cee18bc31485c703fa17544fb80a304fe0a4424f401380060e0c009400f801e0aca00dc017089d00060068003003a04b40e2801b01fe053439980010406133417d81ad04d214640068001003a04b407f80bf01810076001802280370704006c003004a006c002801f001a00540148f6b0006006c0128005001a00540148009003a125c00f81871e990096006818f0011006e00e800d0486006a00fc01d001a03641b0877d00360bd4325401d8006003438380088037006c006c003003a000400f80170f46141426884c5099e066412686750ec21ffc40188051f2a1bcc01288550a9a123404a80ad164a3f0c272800d16860dfc12b400d89ea0f8c00684690dd50096001801d0002007c3d1824d0ec220043788675015606540128333015a26fc174807b0235009600187a3003a19d4000824d002e123a00fc1810006060c047401d8006049200dc6750027004c00180090036063c43f401b80061c1a009c681002a) (ReplayFast.packedGroup 3 0x5000e000400b8002800f001400440038006412a000c001001a096a002c18f001a002c10880010006001c00280490016001c00a800f0041002e0018007001600440788020802300040068010801f000c007400b8016003400083650023005c12d400b89d6001e00682290006005c00383650249001e0018013000e002c00b80f11351002e0068228800f0034114800d0006001c108815300120df441a8003019e000c005800f82fe274a005c0010006125c33a8005067e0a040f58db713fd001e17a80190022002c0068001000602fc07f8005087a002400780070036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28560 : (runProg 6 (evenMask 217) (s28560,get4 s28560 0) p28560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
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
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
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
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h40 h60 h63 h64 h68 h78 h79 h80 h84 h88 h103 h104 h107 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s28560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3883,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1102,(R Z4832 u107 107),Z1102,Z1102⟩,⟨Z1968,Z5713,Z1968,Z1968⟩,⟨Z2797,Z7273,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z195 1),(R Z4200 u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,Z4967,Z1315,Z1315⟩,⟨Z2213,(R (R Z6202 u40 40) u104 104),Z2213,Z2213⟩,⟨(R (R (R Z3048 u107 107) u124 124) u127 127),Z7588,(R (R (R Z3048 u107 107) u124 124) u127 127),(R (R (R Z3048 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z471 14),Z4426,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u84 Z1456 84),(R Z5212 u79 79),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2361 109),(R (R Z6572 u40 40) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3413,(R (R Z7710 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4651 u107 107),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5303 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),(R Z7030 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3672,Z7849,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1142 u88 88),Z4854,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2083,Z5770,Z2083,Z2083⟩,⟨Z2841,Z7349,Z2841,Z2841⟩⟩,⟨⟨Z283,(R (R Z4224 u79 79) u103 103),Z283,Z283⟩,⟨Z1351,Z4987,Z1351,Z1351⟩,⟨(R u60 Z2259 60),Z6384,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7631 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4492 u107 107),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u93 Z1492 93),(R Z5233 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2482 u104 104),(R (R Z6620 u40 40) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3493,(R (R Z7742 u40 40) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4736,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1759,(R Z5495 u107 107),Z1759,Z1759⟩,⟨Z2628,Z7122,Z2628,Z2628⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,Z4885,Z1174,Z1174⟩,⟨Z2159,(R Z5828 u103 103),Z2159,Z2159⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z7493 u40 40) u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z317,Z4318,Z317,Z317⟩,⟨Z1384,Z5008,Z1384,Z1384⟩,⟨(R u45 Z2306 45),(R Z6456 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3206,(R Z7658 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R Z4530 u107 107),(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5258 u79 79),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2514 113),Z6897,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3546,Z7780,Z3546,Z3546⟩⟩,⟨⟨(R Z957 u20 20),(R Z4772 u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1818,(R Z5561 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2719 113),Z7168,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4096,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1222 u20 20),(R Z4930 u79 79),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2185,Z6092,Z2185,Z2185⟩,⟨Z2989,(R (R Z7541 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨Z356,Z4356,Z356,Z356⟩,⟨Z1416,(R Z5031 u103 103),Z1416,Z1416⟩,⟨(R u109 Z2328 109),Z6508,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7682 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u68 Z600 68),Z4576,(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u93 Z1581 93),(R (R Z5279 u79 79) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),Z6987,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R (R Z7809 u40 40) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),Z4808,(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1871,(R Z5632 u107 107),Z1871,Z1871⟩,⟨Z2774,Z7239,Z2774,Z2774⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3974,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1111,Z4838,Z1111,Z1111⟩,⟨(R Z1972 u104 104),(R Z5730 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2805 63),(R Z7291 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4207 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1323,(R Z4971 u103 103),Z1323,Z1323⟩,⟨Z2243,Z6238,Z2243,Z2243⟩,⟨(R u60 Z3054 60),(R Z7604 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z483,Z4442,Z483,Z483⟩,⟨(R u29 Z1473 29),(R Z5217 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2384 45),Z6580,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3452,Z7715,Z3452,Z3452⟩⟩,⟨⟨(R u16 Z783 16),(R Z4675 u107 107),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5425 u107 107),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z7045 u40 40) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4018 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),(R Z4862 u107 107),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2096 45),Z5779,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7362 u40 40) u104 104),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4232 u79 79) u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1357,Z4993,Z1357,Z1357⟩,⟨Z2281,(R Z6404 u88 88),Z2281,Z2281⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7636 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z522,Z4499,Z522,Z522⟩,⟨(R u93 Z1497 93),(R (R Z5239 u79 79) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6630,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3500,(R (R Z7746 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4740,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1763,(R Z5524 u103 103),Z1763,Z1763⟩,⟨(R Z2651 u20 20),(R (R Z7137 u40 40) u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1196 u88 88),(R Z4892 u107 107),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2166,Z5848,Z2166,Z2166⟩,⟨(R u113 Z2921 113),(R Z7507 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z323,Z4326,Z323,Z323⟩,⟨Z1393,Z5014,Z1393,Z1393⟩,⟨(R u109 Z2315 109),(R (R (R Z6464 u40 40) u88 88) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7662 u40 40) u88 88) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z569,Z4535,Z569,Z569⟩,⟨(R u93 Z1531 93),(R (R Z5262 u79 79) u107 107),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),Z6948,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3566,(R (R Z7797 u40 40) u104 104),Z3566,Z3566⟩⟩,⟨⟨Z962,(R (R Z4776 u79 79) u103 103),Z962,Z962⟩,⟨Z1832,(R Z5572 u107 107),Z1832,Z1832⟩,⟨Z2737,Z7186,Z2737,Z2737⟩,Z3811⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4103,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R Z1227 u20 20),(R Z4935 u79 79),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2191,(R (R Z6138 u40 40) u104 104),Z2191,Z2191⟩,⟨(R Z2995 u124 124),(R (R (R Z7545 u40 40) u64 64) u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4374,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u60 Z1426 60),Z5037,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),Z6528,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3321,(R (R Z7686 u64 64) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z607,(R Z4600 u107 107),Z607,Z607⟩,⟨(R u16 Z1623 16),(R (R Z5285 u79 79) u103 103),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2552 113),Z7004,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3633,(R (R Z7813 u40 40) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u29 Z1044 29),Z4816,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),Z5645,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z7245,Z2778,Z2778⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3984 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1119,(R Z4843 u107 107),Z1119,Z1119⟩,⟨(R Z1976 u104 104),(R Z5738 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2820,(R Z7333 u88 88),Z2820,Z2820⟩⟩,⟨⟨(R u14 Z256 14),(R Z4212 u79 79),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1330,Z4977,Z1330,Z1330⟩,⟨(R u60 Z2248 60),Z6266,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3061 60),(R (R Z7608 u40 40) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z499,Z4454,Z499,Z499⟩,⟨(R u93 Z1484 93),(R Z5223 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R (R Z6602 u40 40) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3463,Z7724,Z3463,Z3463⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4687 u107 107),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1729,Z5455,Z1729,Z1729⟩,⟨(R u113 Z2605 113),(R Z7095 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4030,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1154,Z4869,Z1154,Z1154⟩,⟨(R Z2133 u107 107),Z5798,(R Z2133 u107 107),(R Z2133 u107 107)⟩,⟨Z2867,(R (R Z7371 u40 40) u104 104),Z2867,Z2867⟩⟩,⟨⟨(R Z298 u78 78),(R Z4238 u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1362,Z4998,Z1362,Z1362⟩,⟨(R (R Z2291 u107 107) u124 124),(R (R Z6418 u40 40) u104 104),(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7640 u88 88),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z536,Z4516,Z536,Z536⟩,⟨(R u29 Z1502 29),(R Z5243 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),Z6660,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,(R (R Z7769 u40 40) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z905 u20 20),Z4744,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1788,Z5532,Z1788,Z1788⟩,⟨(R u84 Z2670 84),(R (R Z7147 u40 40) u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4074,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1203,(R Z4922 u79 79),Z1203,Z1203⟩,⟨Z2174,Z6036,Z2174,Z2174⟩,⟨Z2946,Z7519,Z2946,Z2946⟩⟩,⟨⟨(R Z347 u79 79),Z4336,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1406,Z5019,Z1406,Z1406⟩,⟨(R u109 Z2319 109),(R Z6482 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R (R (R Z7666 u40 40) u64 64) u88 88) u104 104),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u16 Z577 16),Z4540,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5268 u79 79),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2523 49),Z6956,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3575,(R (R Z7801 u40 40) u104 104),Z3575,Z3575⟩⟩,⟨⟨Z988,(R Z4780 u79 79),Z988,Z988⟩,⟨(R u68 Z1848 68),Z5587,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2754,Z7216,Z2754,Z2754⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4108,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨(R u93 Z1281 93),Z4956,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2203,Z6158,Z2203,Z2203⟩,⟨(R u60 Z3002 60),(R Z7565 u64 64),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4392 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1440,(R Z5043 u107 107),Z1440,Z1440⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6538 u40 40) u104 104),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3333,Z7698,Z3333,Z3333⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4616,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5290 u79 79) u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z7011 u40 40) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3644,(R (R (R Z7817 u40 40) u64 64) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u93 Z1077 93),Z4821,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1943,Z5668,Z1943,Z1943⟩,⟨Z2782,(R (R Z7257 u40 40) u104 104),Z2782,Z2782⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3996,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1128,Z4850,Z1128,Z1128⟩,⟨(R Z2000 u40 40),Z5745,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7339 u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4219 u79 79),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1342,Z4982,Z1342,Z1342⟩,⟨Z2253,Z6360,Z2253,Z2253⟩,⟨(R u60 Z3068 60),Z7616,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z507 u78 78),Z4480,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1488 93),(R Z5228 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2435,(R (R Z6610 u40 40) u104 104),Z2435,Z2435⟩,⟨Z3471,Z7735,Z3471,Z3471⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4703,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1737,Z5476,Z1737,Z1737⟩,⟨(R u113 Z2615 113),(R Z7111 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4034,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1161,(R Z4879 u103 103),Z1161,Z1161⟩,⟨Z2154,Z5812,Z2154,Z2154⟩,⟨(R Z2887 u104 104),Z7379,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z309,(R Z4247 u79 79),Z309,Z309⟩,⟨Z1374,(R Z5004 u103 103),Z1374,Z1374⟩,⟨(R u45 Z2298 45),Z6438,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3198,(R Z7650 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R Z4523 u103 103),(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5251 u79 79),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2510 113),Z6696,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,(R (R Z7773 u40 40) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u84 Z923 84),Z4749,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z5543 u103 103),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R u49 Z2682 49),Z7154,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1211,(R Z4926 u79 79),Z1211,Z1211⟩,⟨Z2178,(R Z6054 u88 88),Z2178,Z2178⟩,⟨(R u60 Z2962 60),Z7532,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4346 u107 107),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1410,Z5024,Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z6496,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3310,(R Z7671 u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u68 Z593 68),(R Z4560 u103 103),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1567 29),(R Z5272 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2528 49),(R Z6975 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3589,(R (R Z7805 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u84 Z1024 84),Z4801,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u68 Z1859 68),Z5612,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2769,(R Z7231 u88 88),Z2769,Z2769⟩,Z3829⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),(R Z4194 u79 79),(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨(R u93 Z1293 93),(R Z4960 u107 107),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R Z6186 u88 88),Z2209,Z2209⟩,⟨(R u60 Z3009 60),(R Z7576 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z455,Z4406,Z455,Z455⟩,⟨(R u84 Z1447 84),Z5052,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2356 109),Z6548,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3341,(R (R Z7706 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z729 16),(R Z4634 u103 103),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5296 u79 79),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R (R Z7015 u40 40) u64 64) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3651,Z7830,Z3651,Z3651⟩⟩,⟨⟨Z1095,Z4828,Z1095,Z1095⟩,⟨Z1956,Z5689,Z1956,Z1956⟩,⟨Z2786,(R (R Z7266 u40 40) u104 104),Z2786,Z2786⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1105,Z4833,Z1105,Z1105⟩,⟨Z1969,Z5715,Z1969,Z1969⟩,⟨(R u63 Z2801 63),Z7284,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4202 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,Z4968,Z1316,Z1316⟩,⟨Z2214,Z6212,Z2214,Z2214⟩,⟨(R (R Z3049 u107 107) u124 124),(R (R Z7589 u40 40) u104 104),(R (R Z3049 u107 107) u124 124),(R (R Z3049 u107 107) u124 124)⟩⟩,⟨⟨(R u14 Z472 14),Z4434,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1462 u124 124),(R Z5213 u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2363 109),Z6574,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3417,(R (R (R Z7711 u40 40) u64 64) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4659,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5305 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z7032,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3674,(R Z7851 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4006,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1143 u88 88),Z4855,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z2084 45),Z5772,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2844,Z7351,Z2844,Z2844⟩⟩,⟨⟨Z285,(R Z4227 u79 79),Z285,Z285⟩,⟨Z1354,Z4989,Z1354,Z1354⟩,⟨(R u60 Z2261 60),Z6390,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7632 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z512,Z4494,Z512,Z512⟩,⟨(R u93 Z1493 93),(R Z5235 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6622 u40 40) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3495,(R (R Z7743 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4737,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1760,Z5499,Z1760,Z1760⟩,⟨(R u60 Z2639 60),Z7126,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4054 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1190,Z4887,Z1190,Z1190⟩,⟨Z2162,(R Z5839 u107 107),Z2162,Z2162⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7503 u88 88),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z318,Z4320,Z318,Z318⟩,⟨Z1385,Z5010,Z1385,Z1385⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z6458 u88 88),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3207,(R (R Z7659 u64 64) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z565,(R Z4531 u107 107),Z565,Z565⟩,⟨(R u93 Z1527 93),(R Z5259 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),Z6899,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3547,Z7784,Z3547,Z3547⟩⟩,⟨⟨(R Z958 u20 20),(R Z4773 u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1820,(R Z5562 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2726 113),(R Z7169 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4099 u107 107),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1223 u20 20),(R (R Z4931 u79 79) u107 107),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2186,Z6118,Z2186,Z2186⟩,⟨Z2991,(R (R Z7542 u40 40) u104 104),Z2991,Z2991⟩⟩,⟨⟨(R u16 Z361 16),Z4362,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u60 Z1417 60),(R Z5032 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2329,Z6512,Z2329,Z2329⟩,⟨Z3317,(R Z7683 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z601,Z4583,Z601,Z601⟩,⟨(R u93 Z1590 93),(R Z5280 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2549 113),(R (R Z6993 u40 40) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3619,(R (R Z7810 u40 40) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),Z4809,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R u45 Z1873 45),Z5633,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2775,(R (R Z7240 u40 40) u104 104),Z2775,Z2775⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,Z4839,Z1114,Z1114⟩,⟨(R Z1973 u104 104),(R Z5732 u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2807 63),(R (R Z7312 u40 40) u104 104),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4208 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,(R Z4973 u107 107),Z1327,Z1327⟩,⟨Z2244,(R Z6246 u88 88),Z2244,Z2244⟩,⟨(R u60 Z3055 60),(R (R Z7605 u40 40) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z488,(R Z4446 u107 107),Z488,Z488⟩,⟨(R u29 Z1474 29),(R Z5218 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6588,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3456,Z7716,Z3456,Z3456⟩⟩,⟨⟨(R u16 Z785 16),(R Z4679 u107 107),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5427,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R Z7056 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4020 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1148,Z4863,Z1148,Z1148⟩,⟨(R u109 Z2115 109),Z5781,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2862 u64 64),Z7363,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4234 u79 79),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1358,(R Z4994 u103 103),Z1358,Z1358⟩,⟨Z2283,Z6408,Z2283,Z2283⟩,⟨Z3158,(R Z7637 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z529,Z4506,Z529,Z529⟩,⟨(R u93 Z1498 93),(R Z5240 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6632,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3501,(R (R (R Z7747 u40 40) u64 64) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4741,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z5526 u107 107),Z1765,Z1765⟩,⟨(R u84 Z2661 84),Z7138,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4064,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),Z4894,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2170,(R Z5853 u107 107),Z2170,Z2170⟩,⟨(R u113 Z2933 113),(R Z7509 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z325,Z4331,Z325,Z325⟩,⟨Z1395,(R Z5015 u107 107),Z1395,Z1395⟩,⟨(R u109 Z2316 109),(R Z6468 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7663 u40 40) u88 88) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z571 16),Z4536,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1533 93),(R Z5263 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),Z6950,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3570,(R (R Z7798 u40 40) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u84 Z967 84),(R Z4777 u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1841 u4 4) u40 40),(R Z5573 u107 107),(R (R Z1841 u4 4) u40 40),(R (R Z1841 u4 4) u40 40)⟩,⟨Z2748,(R (R Z7207 u40 40) u104 104),Z2748,Z2748⟩,Z3813⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4104,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1254,Z4952,Z1254,Z1254⟩,⟨Z2197,(R (R Z6140 u40 40) u104 104),Z2197,Z2197⟩,⟨(R Z2996 u124 124),Z7547,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z406,Z4378,Z406,Z406⟩,⟨(R u60 Z1429 60),Z5038,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6530 u64 64),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3325,(R (R Z7689 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z611 68),Z4603,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R Z1628 u64 64),(R (R (R Z5286 u79 79) u103 103) u107 107),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2553 113),(R Z7008 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3639,(R (R (R Z7814 u40 40) u64 64) u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4818 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1920 u103 103),(R Z5657 u107 107),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2779,Z7246,Z2779,Z2779⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3990,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1120,Z4844,Z1120,Z1120⟩,⟨Z1996,(R Z5739 u107 107),Z1996,Z1996⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7334 u88 88),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u14 Z261 14),(R Z4213 u79 79),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1332,Z4979,Z1332,Z1332⟩,⟨(R u60 Z2250 60),Z6272,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3062 60),(R (R Z7609 u40 40) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z500,Z4455,Z500,Z500⟩,⟨(R u93 Z1485 93),(R Z5224 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z6604 u40 40) u104 104),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3465,Z7728,Z3465,Z3465⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4688 u107 107),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1730,Z5468,Z1730,Z1730⟩,⟨(R u113 Z2612 113),(R (R Z7099 u40 40) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4031,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1155,Z4871,Z1155,Z1155⟩,⟨Z2136,(R Z5802 u107 107),Z2136,Z2136⟩,⟨Z2868,(R (R Z7372 u40 40) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R Z299 u78 78),(R Z4239 u79 79),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1368,Z5000,Z1368,Z1368⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z6420 u40 40) u104 104),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7641 u88 88),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z538,Z4518,Z538,Z538⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5245 u79 79),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2507 113),Z6664,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3528,(R (R Z7770 u40 40) u104 104),Z3528,Z3528⟩⟩,⟨⟨(R Z906 u20 20),(R Z4745 u107 107),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1789,(R Z5534 u103 103),Z1789,Z1789⟩,⟨(R u84 Z2673 84),(R (R Z7148 u40 40) u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4078,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1204,(R Z4923 u79 79),Z1204,Z1204⟩,⟨Z2175,Z6040,Z2175,Z2175⟩,⟨(R u60 Z2949 60),Z7520,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4338 u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1407,(R Z5021 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2320 109),(R Z6484 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3304,(R Z7667 u88 88),Z3304,Z3304⟩⟩,⟨⟨(R u16 Z578 16),Z4546,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1564 29),(R (R Z5269 u79 79) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2524 49),(R (R Z6963 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3578,(R (R (R Z7802 u40 40) u64 64) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z4782 u79 79),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R u68 Z1853 68),Z5593,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2757,(R (R Z7219 u40 40) u104 104),Z2757,Z2757⟩,Z3825⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4114,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R u93 Z1286 93),Z4957,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2204,Z6164,Z2204,Z2204⟩,⟨(R u60 Z3003 60),(R Z7567 u88 88),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4394,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1442,(R Z5045 u107 107),Z1442,Z1442⟩,⟨(R u45 Z2337 45),(R (R Z6540 u40 40) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3335,Z7703,Z3335,Z3335⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4624 u103 103),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1654 u88 88),(R (R Z5292 u79 79) u107 107),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2557 113),(R (R Z7012 u40 40) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3645,Z7820,Z3645,Z3645⟩⟩,⟨⟨(R u93 Z1082 93),Z4822,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1945 u40 40),Z5676,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2783,Z7258,Z2783,Z2783⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3998,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1131,(R Z4851 u103 103),Z1131,Z1131⟩,⟨(R Z2001 u40 40),Z5757,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7341 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z270,(R Z4220 u79 79),Z270,Z270⟩,⟨Z1344,(R Z4983 u103 103),Z1344,Z1344⟩,⟨(R u60 Z2254 60),(R (R Z6370 u40 40) u104 104),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3072 60),(R Z7626 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4482 u103 103),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u93 Z1489 93),(R (R Z5229 u79 79) u107 107),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R (R Z6612 u40 40) u104 104),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3488,Z7738,Z3488,Z3488⟩⟩,⟨⟨(R u16 Z794 16),Z4714,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1749,(R Z5484 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2616 113),(R Z7114 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R Z4881 u103 103),Z1167,Z1167⟩,⟨Z2156,(R Z5819 u103 103),Z2156,Z2156⟩,⟨(R Z2888 u88 88),Z7381,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z310,(R Z4248 u79 79),Z310,Z310⟩,⟨Z1380,Z5005,Z1380,Z1380⟩,⟨(R u45 Z2299 45),Z6440,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3199,(R (R (R Z7652 u40 40) u88 88) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R (R Z561 u79 79) u107 107),(R Z4524 u103 103),(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,⟨(R u29 Z1507 29),(R (R Z5252 u79 79) u107 107),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),Z6704,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3542,(R (R Z7774 u40 40) u104 104),Z3542,Z3542⟩⟩,⟨⟨Z934,(R Z4769 u79 79),Z934,Z934⟩,⟨(R Z1814 u103 103),Z5547,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2708 113),Z7156,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4090 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1216,(R Z4927 u79 79),Z1216,Z1216⟩,⟨Z2182,(R (R Z6070 u40 40) u104 104),Z2182,Z2182⟩,⟨Z2965,Z7534,Z2965,Z2965⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4347 u107 107),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1411,Z5025,Z1411,Z1411⟩,⟨(R u109 Z2324 109),Z6500,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7676 u88 88),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z594,(R Z4567 u107 107),Z594,Z594⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5273 u79 79),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2529 49),(R Z6979 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3591,(R (R Z7806 u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z4802,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R u68 Z1860 68),Z5613,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2770,(R Z7233 u88 88),Z2770,Z2770⟩,Z3830⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),(R Z4196 u79 79),(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨(R u93 Z1299 93),Z4961,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,(R Z6188 u88 88),Z2210,Z2210⟩,⟨(R u63 Z3018 63),(R (R Z7580 u40 40) u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z459,Z4414,Z459,Z459⟩,⟨(R u84 Z1450 84),(R Z5208 u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2357 109),Z6560,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3373,(R (R Z7707 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z732 16),(R Z4636 u103 103),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5298 u79 79) u107 107),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2577 49),Z7017,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3652,(R Z7832 u64 64),Z3652,Z3652⟩⟩,⟨⟨Z1096,Z4829,Z1096,Z1096⟩,⟨Z1957,(R Z5693 u107 107),Z1957,Z1957⟩,⟨Z2787,(R (R Z7267 u40 40) u104 104),Z2787,Z2787⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1107,Z4834,Z1107,Z1107⟩,⟨Z1970,Z5721,Z1970,Z1970⟩,⟨(R u63 Z2802 63),(R Z7286 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4203 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,Z4969,Z1321,Z1321⟩,⟨Z2215,Z6222,Z2215,Z2215⟩,⟨(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R Z7597 u40 40) u104 104),(R (R (R Z3050 u107 107) u124 124) u127 127),(R (R (R Z3050 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z477 14),Z4436,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1468 29),(R Z5215 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z6576,Z2382,Z2382⟩,⟨Z3422,Z7712,Z3422,Z3422⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4660,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5308 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),(R Z7033 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3675,(R Z7852 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4008,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1144 u88 88),Z4857,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z2089 45),(R Z5774 u107 107),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2847,(R (R Z7354 u40 40) u104 104),Z2847,Z2847⟩⟩,⟨⟨Z286,(R Z4228 u79 79),Z286,Z286⟩,⟨Z1355,Z4991,Z1355,Z1355⟩,⟨(R u60 Z2262 60),Z6392,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7633 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z518,Z4495,Z518,Z518⟩,⟨(R u93 Z1495 93),(R Z5236 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2484 u80 80),(R (R Z6624 u40 40) u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3496,(R (R Z7744 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4738,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1761,Z5516,Z1761,Z1761⟩,⟨(R u60 Z2642 60),(R (R Z7129 u40 40) u104 104),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3733⟩⟩,⟨⟨⟨Z88,(R Z4055 u79 79),Z88,Z88⟩,⟨Z1193,(R Z4889 u107 107),Z1193,Z1193⟩,⟨Z2164,Z5843,Z2164,Z2164⟩,⟨Z2893,(R (R (R Z7504 u40 40) u88 88) u104 104),Z2893,Z2893⟩⟩,⟨⟨Z320,Z4322,Z320,Z320⟩,⟨Z1389,Z5012,Z1389,Z1389⟩,⟨(R u109 Z2313 109),(R Z6460 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3208,(R (R (R Z7660 u40 40) u88 88) u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u16 Z566 16),(R Z4532 u107 107),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1528 93),(R (R Z5260 u79 79) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),Z6914,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3563,(R Z7786 u64 64),Z3563,Z3563⟩⟩,⟨⟨(R Z959 u20 20),(R Z4774 u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1821,(R Z5564 u103 103),Z1821,Z1821⟩,⟨Z2731,(R Z7172 u64 64),Z2731,Z2731⟩,Z3799⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R Z4100 u107 107),(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨(R Z1224 u20 20),(R Z4932 u79 79),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2187,Z6120,Z2187,Z2187⟩,⟨(R Z2993 u124 124),(R (R Z7543 u40 40) u104 104),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z367 16),Z4364,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u60 Z1420 60),(R Z5034 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2330 45),Z6520,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3319,(R (R Z7684 u64 64) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z605 68),Z4584,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1606,(R Z5281 u79 79),Z1606,Z1606⟩,⟨(R u113 Z2550 113),(R (R Z7001 u40 40) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3620,(R (R (R Z7811 u40 40) u64 64) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z4811,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1894,(R Z5638 u107 107),Z1894,Z1894⟩,⟨Z2776,Z7243,Z2776,Z2776⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1117,Z4840,Z1117,Z1117⟩,⟨(R Z1974 u104 104),Z5734,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2810,(R Z7320 u88 88),Z2810,Z2810⟩⟩,⟨⟨Z244,(R Z4210 u79 79),Z244,Z244⟩,⟨Z1328,Z4974,Z1328,Z1328⟩,⟨(R u60 Z2245 60),(R (R Z6262 u40 40) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3056 60),(R (R Z7606 u40 40) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z489,Z4450,Z489,Z489⟩,⟨(R u29 Z1477 29),(R Z5220 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2393 45),Z6592,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3458,Z7720,Z3458,Z3458⟩⟩,⟨⟨(R u16 Z786 16),(R Z4680 u107 107),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R (R Z7060 u40 40) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1149,Z4864,Z1149,Z1149⟩,⟨(R u109 Z2116 109),Z5784,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7369 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z296,(R Z4235 u79 79),Z296,Z296⟩,⟨Z1359,(R Z4996 u107 107),Z1359,Z1359⟩,⟨Z2286,Z6412,Z2286,Z2286⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7638 u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z531,Z4508,Z531,Z531⟩,⟨(R u93 Z1499 93),(R (R Z5241 u79 79) u107 107),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2495 49),Z6648,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3503,Z7752,Z3503,Z3503⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4742,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,Z5527,Z1770,Z1770⟩,⟨(R u84 Z2664 84),(R (R Z7145 u40 40) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4066,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),Z4896,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2172,Z5864,Z2172,Z2172⟩,⟨(R u113 Z2934 113),(R (R Z7514 u40 40) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z329,Z4332,Z329,Z329⟩,⟨Z1396,Z5016,Z1396,Z1396⟩,⟨(R u109 Z2317 109),(R Z6472 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z7664 u40 40) u88 88) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 Z572 16),Z4538,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1535 93),(R Z5264 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2521 113),(R (R Z6951 u40 40) u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3572,(R (R Z7799 u40 40) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4778 u79 79) u107 107),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1842 u4 4),Z5577,(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2749,Z7210,Z2749,Z2749⟩,Z3816⟩⟩,⟨⟨⟨(R u68 Z178 68),Z4106,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨(R u29 Z1255 29),Z4953,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2198,Z6154,Z2198,Z2198⟩,⟨(R Z2998 u124 124),Z7558,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4380,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1432 60),Z5040,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2334 45),Z6534,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,Z7691,Z3328,Z3328⟩⟩,⟨⟨(R Z614 u80 80),Z4608,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1639,(R (R Z5287 u79 79) u103 103),Z1639,Z1639⟩,⟨(R u113 Z2554 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3641,(R (R Z7815 u40 40) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u93 Z1070 93),Z4819,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,(R Z5666 u107 107),Z1924,Z1924⟩,⟨Z2780,(R (R Z7249 u40 40) u104 104),Z2780,Z2780⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3992,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1121,Z4845,Z1121,Z1121⟩,⟨(R Z1998 u40 40),(R Z5741 u107 107),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2835 u127 127),(R (R (R Z7335 u40 40) u88 88) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4214 u79 79),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1335,Z4980,Z1335,Z1335⟩,⟨Z2251,Z6286,Z2251,Z2251⟩,⟨(R u60 Z3066 60),(R (R Z7610 u40 40) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z501,Z4462,Z501,Z501⟩,⟨(R u93 Z1486 93),(R Z5225 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2397 45),(R (R Z6606 u40 40) u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3467,Z7730,Z3467,Z3467⟩⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z4695,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1735,Z5469,Z1735,Z1735⟩,⟨(R u113 Z2613 113),Z7100,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4032,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1158,Z4874,Z1158,Z1158⟩,⟨Z2145,(R Z5803 u107 107),Z2145,Z2145⟩,⟨Z2871,(R (R Z7373 u40 40) u104 104),Z2871,Z2871⟩⟩,⟨⟨Z300,(R Z4240 u79 79),Z300,Z300⟩,⟨Z1369,Z5002,Z1369,Z1369⟩,⟨(R (R Z2293 u107 107) u124 124),Z6428,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,⟨(R Z3183 u61 61),(R (R (R Z7644 u40 40) u88 88) u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z541,Z4520,Z541,Z541⟩,⟨(R u29 Z1504 29),(R Z5248 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),Z6668,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3531,(R (R Z7771 u40 40) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z907 u20 20),Z4746,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1791,(R Z5536 u107 107),Z1791,Z1791⟩,⟨(R Z2675 u124 124),(R (R Z7150 u40 40) u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4080,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1205,(R Z4924 u79 79),Z1205,Z1205⟩,⟨Z2176,Z6048,Z2176,Z2176⟩,⟨(R u60 Z2958 60),(R (R Z7523 u40 40) u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4340 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1408,Z5022,Z1408,Z1408⟩,⟨(R u109 Z2321 109),(R Z6486 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3305,(R Z7668 u88 88),Z3305,Z3305⟩⟩,⟨⟨Z581,Z4555,Z581,Z581⟩,⟨(R u29 Z1565 29),(R Z5270 u79 79),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),(R Z6973 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3579,(R (R Z7803 u40 40) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u84 Z1019 84),Z4799,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u68 Z1854 68),Z5603,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2762,(R Z7227 u88 88),Z2762,Z2762⟩,Z3826⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4115,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨(R u93 Z1287 93),(R Z4958 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2205,Z6178,Z2205,Z2205⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R (R Z7570 u40 40) u88 88) u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4399 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1444 84),Z5047,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6542,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3337,(R Z7704 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),(R (R Z4627 u103 103) u107 107),(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R Z1655 u80 80),(R Z5293 u79 79),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2558 113),(R (R Z7013 u40 40) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3647,Z7821,Z3647,Z3647⟩⟩,⟨⟨(R u93 Z1083 93),Z4824,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1946 u40 40),(R (R Z5681 u103 103) u107 107),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2784,Z7263,Z2784,Z2784⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4000,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,Z4852,Z1139,Z1139⟩,⟨(R Z2002 u40 40),(R Z5764 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7344,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z276,(R (R Z4222 u79 79) u103 103),Z276,Z276⟩,⟨Z1348,(R Z4985 u107 107),Z1348,Z1348⟩,⟨(R u60 Z2256 60),(R (R Z6372 u40 40) u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7628,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z509,Z4486,Z509,Z509⟩,⟨(R u93 Z1490 93),(R Z5230 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2467,(R (R Z6614 u40 40) u104 104),Z2467,Z2467⟩,⟨Z3489,Z7739,Z3489,Z3489⟩⟩,⟨⟨(R u16 Z802 16),Z4716,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨Z1755,Z5489,Z1755,Z1755⟩,⟨(R u113 Z2617 113),(R Z7116 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1170,(R Z4883 u107 107),Z1170,Z1170⟩,⟨Z2157,(R (R Z5823 u103 103) u107 107),Z2157,Z2157⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7394 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z314,Z4314,Z314,Z314⟩,⟨Z1382,(R Z5006 u107 107),Z1382,Z1382⟩,⟨(R u45 Z2302 45),Z6444,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3202,(R Z7653 u88 88),Z3202,Z3202⟩⟩,⟨⟨(R Z562 u107 107),Z4526,(R Z562 u107 107),(R Z562 u107 107)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5253 u79 79),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2512 113),(R Z6710 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3543,(R (R (R Z7775 u40 40) u64 64) u104 104),Z3543,Z3543⟩⟩,⟨⟨Z936,(R Z4770 u79 79),Z936,Z936⟩,⟨(R Z1815 u107 107),Z5555,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u113 Z2713 113),Z7159,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4092 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1217,(R Z4928 u79 79),Z1217,Z1217⟩,⟨Z2183,(R (R Z6072 u40 40) u104 104),Z2183,Z2183⟩,⟨Z2978,(R (R Z7539 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z353,Z4350,Z353,Z353⟩,⟨Z1412,Z5027,Z1412,Z1412⟩,⟨(R u109 Z2325 109),(R (R Z6502 u40 40) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7677 u64 64) u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z595,(R Z4568 u107 107),Z595,Z595⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5275 u79 79),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2530 49),(R (R Z6984 u40 40) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3593,(R (R (R Z7807 u40 40) u64 64) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),Z4803,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨(R u68 Z1864 68),Z5620,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2771,(R Z7235 u88 88),Z2771,Z2771⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z189 68),(R Z4198 u79 79),(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1304,Z4962,Z1304,Z1304⟩,⟨Z2211,Z6192,Z2211,Z2211⟩,⟨(R (R (R Z3046 u107 107) u124 124) u127 127),Z7581,(R (R (R Z3046 u107 107) u124 124) u127 127),(R (R (R Z3046 u107 107) u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z465 14),Z4416,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1451,(R Z5209 u79 79),Z1451,Z1451⟩,⟨(R u109 Z2358 109),Z6564,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3375,(R (R Z7708 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z750 u13 13),(R Z4643 u103 103),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5299 u79 79) u107 107),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2578 49),Z7019,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3665,Z7840,Z3665,Z3665⟩⟩,⟨⟨Z1099,(R Z4830 u103 103),Z1099,Z1099⟩,⟨Z1960,(R Z5694 u107 107),Z1960,Z1960⟩,⟨(R u63 Z2795 63),(R (R Z7268 u40 40) u104 104),(R u63 Z2795 63),(R u63 Z2795 63)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z4836,Z1108,Z1108⟩,⟨(R Z1971 u104 104),(R Z5728 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2804 63),(R Z7289 u64 64),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4206 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,Z4970,Z1322,Z1322⟩,⟨Z2242,Z6224,Z2242,Z2242⟩,⟨(R (R Z3051 u107 107) u127 127),Z7598,(R (R Z3051 u107 107) u127 127),(R (R Z3051 u107 107) u127 127)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4438 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1470 29),(R (R Z5216 u79 79) u107 107),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z6578,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3427,Z7714,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z782 16),Z4666,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5423 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),(R Z7035 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4016,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1145 u88 88),(R Z4860 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2095 45),(R Z5775 u107 107),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2853,Z7356,Z2853,Z2853⟩⟩,⟨⟨Z289,(R (R Z4231 u79 79) u107 107),Z289,Z289⟩,⟨Z1356,Z4992,Z1356,Z1356⟩,⟨Z2279,(R Z6402 u88 88),Z2279,Z2279⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7635 u40 40) u88 88) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z519,Z4498,Z519,Z519⟩,⟨(R u93 Z1496 93),(R Z5237 u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R Z6628 u40 40) u64 64) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3498,(R (R Z7745 u40 40) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4739,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,Z5522,Z1762,Z1762⟩,⟨(R u60 Z2645 60),Z7131,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4056 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1195 u88 88),(R Z4890 u107 107),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2165,Z5845,Z2165,Z2165⟩,⟨(R Z2916 u61 61),(R Z7505 u88 88),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z321,Z4324,Z321,Z321⟩,⟨Z1390,(R Z5013 u103 103),Z1390,Z1390⟩,⟨(R u109 Z2314 109),(R (R (R Z6462 u40 40) u88 88) u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,(R (R (R Z7661 u40 40) u88 88) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z568,Z4534,Z568,Z568⟩,⟨(R u93 Z1530 93),(R Z5261 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),(R (R Z6924 u40 40) u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3564,(R Z7796 u64 64),Z3564,Z3564⟩⟩,⟨⟨(R Z960 u20 20),(R Z4775 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1826,Z5568,Z1826,Z1826⟩,⟨Z2734,(R (R Z7180 u40 40) u104 104),Z2734,Z2734⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4102,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1226 u20 20),(R Z4933 u79 79),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2188,(R Z6122 u88 88),Z2188,Z2188⟩,⟨(R Z2994 u124 124),(R (R Z7544 u40 40) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u68 Z380 68),Z4370,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u60 Z1423 60),(R Z5036 u107 107),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2331 45),Z6524,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3320,(R Z7685 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u68 Z606 68),(R Z4592 u103 103),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u16 Z1620 16),(R Z5283 u79 79),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u113 Z2551 113),Z7002,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3632,(R (R Z7812 u40 40) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z1042,Z4815,Z1042,Z1042⟩,⟨(R u109 Z1905 109),Z5643,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,Z7244,Z2777,Z2777⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3983 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R Z4841 u103 103),Z1118,Z1118⟩,⟨Z1975,Z5736,Z1975,Z1975⟩,⟨Z2817,(R Z7332 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z247,(R Z4211 u79 79),Z247,Z247⟩,⟨Z1329,Z4975,Z1329,Z1329⟩,⟨Z2246,(R (R Z6264 u40 40) u104 104),Z2246,Z2246⟩,⟨(R u60 Z3060 60),(R (R Z7607 u40 40) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z495,Z4451,Z495,Z495⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5222 u79 79),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6596,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3460,Z7721,Z3460,Z3460⟩⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R Z4686 u107 107),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1723,Z5449,Z1723,Z1723⟩,⟨(R u113 Z2604 113),(R (R Z7087 u40 40) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4028 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1153,Z4866,Z1153,Z1153⟩,⟨(R u109 Z2128 109),(R Z5792 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2865 u40 40) u64 64),(R (R Z7370 u40 40) u104 104),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4236 u79 79),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1360,Z4997,Z1360,Z1360⟩,⟨(R (R Z2289 u107 107) u124 124),Z6416,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7639 u88 88),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z533,Z4515,Z533,Z533⟩,⟨Z1500,(R Z5242 u79 79),Z1500,Z1500⟩,⟨(R u49 Z2505 49),Z6656,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3505,Z7764,Z3505,Z3505⟩⟩,⟨⟨Z883,(R Z4743 u103 103),Z883,Z883⟩,⟨Z1773,Z5528,Z1773,Z1773⟩,⟨(R u84 Z2667 84),(R (R Z7146 u40 40) u104 104),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4070,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),Z4899,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2173,Z6030,Z2173,Z2173⟩,⟨Z2942,Z7517,Z2942,Z2942⟩⟩,⟨⟨Z332,Z4334,Z332,Z332⟩,⟨Z1400,Z5017,Z1400,Z1400⟩,⟨(R u109 Z2318 109),(R Z6478 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7665 u40 40) u88 88) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z575,Z4539,Z575,Z575⟩,⟨Z1553,(R Z5266 u79 79),Z1553,Z1553⟩,⟨Z2522,Z6952,Z2522,Z2522⟩,⟨Z3574,(R (R Z7800 u40 40) u104 104),Z3574,Z3574⟩⟩,⟨⟨Z979,(R Z4779 u79 79),Z979,Z979⟩,⟨Z1846,Z5579,Z1846,Z1846⟩,⟨Z2750,Z7212,Z2750,Z2750⟩,Z3818⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4107,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R u29 Z1267 29),Z4955,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2199,Z6156,Z2199,Z2199⟩,⟨Z2999,(R Z7560 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z434 65),Z4388,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1434 u20 20),(R Z5042 u107 107),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u45 Z2335 45),Z6536,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3331,(R (R Z7697 u40 40) u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4614,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1645,(R (R Z5288 u79 79) u103 103),Z1645,Z1645⟩,⟨(R u113 Z2555 113),(R (R Z7010 u40 40) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3642,(R (R (R Z7816 u40 40) u64 64) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4820 u107 107),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1930,Z5667,Z1930,Z1930⟩,⟨Z2781,Z7254,Z2781,Z2781⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3994,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1127,Z4849,Z1127,Z1127⟩,⟨(R Z1999 u40 40),Z5743,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2836 u103 103),(R Z7336 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z263,(R Z4215 u79 79),Z263,Z263⟩,⟨Z1341,Z4981,Z1341,Z1341⟩,⟨(R u60 Z2252 60),Z6288,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3067 60),Z7614,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z506 u78 78),Z4470,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u93 Z1487 93),(R (R Z5227 u79 79) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6608 u40 40) u104 104),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3469,(R (R Z7733 u40 40) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z4702,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z1736,(R Z5475 u107 107),Z1736,Z1736⟩,⟨(R u113 Z2614 113),(R (R (R Z7110 u40 40) u88 88) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4033,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1160,(R Z4876 u103 103),Z1160,Z1160⟩,⟨Z2150,Z5807,Z2150,Z2150⟩,⟨Z2877,(R (R Z7375 u40 40) u104 104),Z2877,Z2877⟩⟩,⟨⟨Z308,(R Z4246 u79 79),Z308,Z308⟩,⟨Z1370,Z5003,Z1370,Z1370⟩,⟨(R u45 Z2297 45),Z6434,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3195,(R Z7645 u88 88),Z3195,Z3195⟩⟩,⟨⟨(R Z559 u79 79),(R Z4522 u103 103),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1505 29),(R (R Z5250 u79 79) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),Z6680,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3536,(R (R Z7772 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u84 Z920 84),Z4747,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R (R Z1812 u103 103) u107 107),Z5538,(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,⟨Z2681,Z7152,Z2681,Z2681⟩,Z3762⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4083,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1210,(R Z4925 u79 79),Z1210,Z1210⟩,⟨Z2177,Z6052,Z2177,Z2177⟩,⟨(R u60 Z2959 60),(R (R Z7531 u40 40) u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4342,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1409,(R Z5023 u107 107),Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R Z6488 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3306,(R Z7669 u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u16 Z584 16),Z4556,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5271 u79 79) u107 107),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2526 49),(R (R (R Z6974 u40 40) u88 88) u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3581,(R (R Z7804 u40 40) u104 104),Z3581,Z3581⟩⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),Z4800,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z1858,Z5608,Z1858,Z1858⟩,⟨Z2763,(R (R (R Z7230 u40 40) u88 88) u104 104),Z2763,Z2763⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4116,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R u93 Z1292 93),Z4959,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2207,Z6180,Z2207,Z2207⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7571 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4402,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1445,Z5049,Z1445,Z1445⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6546,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3339,(R (R Z7705 u40 40) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4631 u103 103),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5294 u79 79),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2575,(R (R Z7014 u40 40) u104 104),Z2575,Z2575⟩,⟨Z3649,Z7828,Z3649,Z3649⟩⟩,⟨⟨Z1091,Z4827,Z1091,Z1091⟩,⟨(R Z1948 u40 40),(R Z5683 u103 103),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2785,(R Z7264 u64 64),Z2785,Z2785⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,(R Z4853 u107 107),Z1140,Z1140⟩,⟨Z2003,Z5769,Z2003,Z2003⟩,⟨Z2840,Z7346,Z2840,Z2840⟩⟩,⟨⟨Z277,(R (R Z4223 u79 79) u103 103),Z277,Z277⟩,⟨Z1349,Z4986,Z1349,Z1349⟩,⟨(R u60 Z2258 60),Z6378,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7630,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4490 u107 107),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1491 93),(R Z5231 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2473,(R (R Z6616 u40 40) u104 104),Z2473,Z2473⟩,⟨Z3491,(R (R Z7741 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4734 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1756,(R Z5494 u107 107),Z1756,Z1756⟩,⟨Z2626,Z7121,Z2626,Z2626⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1172,Z4884,Z1172,Z1172⟩,⟨Z2158,(R (R Z5824 u103 103) u107 107),Z2158,Z2158⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7397 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z315,Z4316,Z315,Z315⟩,⟨Z1383,Z5007,Z1383,Z1383⟩,⟨(R u45 Z2303 45),(R Z6452 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3205,(R Z7655 u88 88),Z3205,Z3205⟩⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4528,(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,⟨(R u29 Z1509 29),(R Z5254 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2513 113),(R (R Z6893 u40 40) u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3545,Z7776,Z3545,Z3545⟩⟩,⟨⟨Z953,(R Z4771 u79 79),Z953,Z953⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5560 u103 103) u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u113 Z2714 113),Z7161,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4094,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1221,(R (R Z4929 u79 79) u103 103),Z1221,Z1221⟩,⟨Z2184,Z6084,Z2184,Z2184⟩,⟨Z2982,(R (R Z7540 u40 40) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z355 16),Z4354,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1413,(R (R Z5030 u103 103) u107 107),Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R (R Z6504 u40 40) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7679 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u68 Z599 68),Z4571,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1580 93),(R Z5278 u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),Z6985,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3596,(R (R Z7808 u40 40) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u84 Z1030 84),Z4806,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1865 u104 104),(R Z5627 u103 103),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2772,(R Z7236 u88 88),Z2772,Z2772⟩,Z3854⟩⟩,⟨⟨⟨Z194,(R Z4199 u79 79),Z194,Z194⟩,⟨Z1307,Z4964,Z1307,Z1307⟩,⟨Z2212,Z6200,Z2212,Z2212⟩,⟨(R (R Z3047 u124 124) u127 127),Z7586,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u14 Z466 14),Z4422,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u84 Z1453 84),(R Z5211 u79 79),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2360 109),(R (R Z6570 u40 40) u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3385,(R (R Z7709 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R Z4644 u103 103),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5301 u79 79) u107 107),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2579 49),Z7020,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3671,(R Z7841 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z1101,Z4831,Z1101,Z1101⟩,⟨Z1967,Z5698,Z1967,Z1967⟩,⟨(R u63 Z2796 63),(R (R Z7270 u40 40) u104 104),(R u63 Z2796 63),(R u63 Z2796 63)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28560 ok28560)
