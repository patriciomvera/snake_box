import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s33968 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457393) (lf 891794095449096212) (lf 57349)) (node (lf 62125695688745) (lf 123158187999296) (lf 62125695688745) (lf 62125695688745)) (node (lf 12618104422856248672278) (lf 9298239982621621616704) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986896947) (lf 2056240) (lf 7986896947) (lf 7986896947))) (node (node (lf 4899282953) (lf 16912449571) (lf 8560036937906308562980) (lf 4899282953)) (node (lf 7010591510958326464662) (lf 918829986595848232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523620447) (lf 9150666047623862812768) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957968363702) (lf 2056272) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118209782145171) (lf 918834390481076278) (lf 1108004266729979942) (lf 118209782145171)) (node (lf 17114341567) (lf 819749695416352812) (lf 17114341567) (lf 17114341567)) (node (lf 7449927719) (lf 1098963530625744908) (lf 7449927719) (lf 7449927719)) (node (lf 3326211) (lf 1044936277747367944) (lf 3326211) (lf 3326211))) (node (node (lf 57727112241161) (lf 13690830888) (lf 118760543928388) (lf 57727112241161)) (node (lf 1044953874296258696) (lf 9372026949020989390894) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057823949) (lf 1071941933532561430) (lf 132507057823949) (lf 132507057823949)) (node (lf 3473729) (lf 8781388847497343172622) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1335435) (lf 3416479) (lf 738672806824542230) (lf 1335435)) (node (lf 16308936883) (lf 117661435084876) (lf 16308936883) (lf 16308936883)) (node (lf 9076798001593970114710) (lf 1008918473160114252) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 2056376) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5167489029) (lf 112155286634531) (lf 1071957877390688292) (lf 5167489029)) (node (lf 499763) (lf 1080963973643681832) (lf 499763) (lf 499763)) (node (lf 123709958095064) (lf 747682759421771784) (lf 123709958095064) (lf 123709958095064)) (node (lf 136905775325369) (lf 1130538761970434152) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 156136825651220) (lf 112163272900684) (lf 14496071728) (lf 156136825651220)) (node (lf 581699) (lf 8855355984270085161004) (lf 581699) (lf 581699)) (node (lf 66528037642313) (lf 85221681168398) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211535) (lf 130851011411976) (lf 3211535) (lf 3211535))) (node (node (lf 1417261) (lf 11543412780) (lf 16509747268) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 963869282075836468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856929839) (lf 1071946881670430756) (lf 62129856929839) (lf 62129856929839)) (node (lf 3440973) (lf 108861181181966) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9463472261) (lf 13087637548) (lf 1062931982679670806) (lf 9463472261)) (node (lf 134702322573461) (lf 16643981396) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810643) (lf 9372062994310682837068) (lf 1810643) (lf 1810643)) (node (lf 1117027414004498612) (lf 138005219033156) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1216014783430647814) (lf 819749701120606252) (lf 1071975469576732708) (lf 1216014783430647814)) (node (lf 1466523) (lf 1008918473160097832) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 1130533257969762312) (lf 1892547) (lf 1892547)) (node (lf 2089211) (lf 16846340214) (lf 2089211) (lf 2089211))) (node (node (lf 88255274378863047984037892) (lf 131954482479182) (lf 1099005860212703280) (lf 88255274378863047984037892)) (node (lf 98530627489893313900199942) (lf 8264952088618760306734) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117024664621465828) (lf 16845488142) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227941) (lf 972867688861040652) (lf 3227941) (lf 3227941))) (node (node (lf 130303739076749) (lf 131953073193006) (lf 127557845188688) (lf 130303739076749)) (node (lf 100949364644900102929465358) (lf 9298059833138968330294) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192058031) (lf 138003206160422) (lf 132507192058031) (lf 132507192058031)) (node (lf 3391835) (lf 738671707312914452) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4764917767) (lf 639043) (lf 108861718052886) (lf 4764917767)) (node (lf 65424633159703) (lf 139654620758136) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510321741) (lf 1144052852273938510) (lf 6510321741) (lf 6510321741)) (node (lf 113038991888536552793096246) (lf 1107994370387132486) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 172051) (lf 1144008874291871788) (lf 891813892429758502) (lf 172051)) (node (lf 1024061) (lf 1080987063388209192) (lf 1024061) (lf 1024061)) (node (lf 7315693605) (lf 137998104920076) (lf 7315693605) (lf 7315693605)) (node (lf 14093884496544902529086) (lf 972867688592605192) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811084653856798556166) (lf 1135024764781297750) (lf 13289062470) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 9371846805035894243374) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722712141) (lf 1098963531162615828) (lf 62129722712141) (lf 62129722712141)) (node (lf 3211569) (lf 129751768203276) (lf 3211569) (lf 3211569))) (node (node (lf 91277957943850287122169870) (lf 105565330604086) (lf 15571026024) (lf 91277957943850287122169870)) (node (lf 5839167571) (lf 7896125303430559924288) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695761) (lf 16844881968) (lf 62129722695761) (lf 62129722695761)) (node (lf 3309923) (lf 1071938082557001748) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 548871) (lf 3309941) (lf 118757188567060) (lf 548871)) (node (lf 62126769446957) (lf 139650862661696) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110881991) (lf 918844280784126024) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577880275) (lf 138001998348358) (lf 16577880275) (lf 16577880275))) (node (node (lf 109960357789828) (lf 17046986878) (lf 90164517273636) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 1135002771930857512) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321431) (lf 9372063005305799114848) (lf 15101321431) (lf 15101321431)) (node (lf 9372058511608756486326) (lf 130856380489838) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117659959222418) (lf 1144014371850010678) (lf 130853024677926) (lf 117659959222418)) (node (lf 1581121) (lf 864785692092792876) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 10403020812) (lf 16040927463) (lf 16040927463)) (node (lf 3482023) (lf 74772159954952) (lf 3482023) (lf 3482023))) (node (node (lf 57727649128457) (lf 15033172008) (lf 14496170052) (lf 57727649128457)) (node (lf 7181279307) (lf 9150449850652492824628) (lf 7181279307) (lf 7181279307)) (node (lf 132507057627309) (lf 747687708499165220) (lf 132507057627309) (lf 132507057627309)) (node (lf 3178821) (lf 972868788506902542) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 90170020102166) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 138552156323916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 136904298930377) (lf 1008918473160163404) (lf 136904298930377) (lf 136904298930377)) (node (lf 112434676543674628493180980) (lf 16844980292) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13758472331) (lf 13086916648) (lf 118758262210596) (lf 13758472331)) (node (lf 417835) (lf 1008911876090232872) (lf 417835) (lf 417835)) (node (lf 827427) (lf 101165472743432) (lf 827427) (lf 827427)) (node (lf 136904835801273) (lf 1130537662727225452) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1835200) (lf 1008918477656555596) (lf 118760543928368) (lf 1835200)) (node (lf 1663171) (lf 1116987273641574444) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 85221681266702) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408153) (lf 5534689831825006821388) (lf 3408153) (lf 3408153))) (node (node (lf 26941055082509) (lf 136350985551916) (lf 1071965570347958342) (lf 26941055082509)) (node (lf 120960038027404) (lf 1135006070466052148) (lf 120960038027404) (lf 120960038027404)) (node (lf 69826438324303) (lf 16845668388) (lf 69826438324303) (lf 69826438324303)) (node (lf 3211601) (lf 127552879132686) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 13087703092) (lf 891813891356016662) (lf 11074117765)) (node (lf 101716973625493) (lf 131955757547606) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827027) (lf 136347495596110) (lf 1827027) (lf 1827027)) (node (lf 69827109511283) (lf 108862053679174) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 9597722761) (lf 94568939372588) (lf 8781695104366632828964) (lf 9597722761)) (node (lf 2056347) (lf 1144026463994478632) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 1130538755527983112) (lf 1925283) (lf 1925283)) (node (lf 14020088513050675347548) (lf 6124985639985762959368) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229502117) (lf 139651063988302) (lf 16509747248) (lf 125906229502117)) (node (lf 127008023060679) (lf 7896026214343152943150) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621449416) (lf 1130494775867523092) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3211559) (lf 76971183046668) (lf 3211559) (lf 3211559))) (node (node (lf 1062952877763674252) (lf 100067638165556) (lf 1062977062656868432) (lf 1062952877763674252)) (node (lf 53331750412361) (lf 100061195911222) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374758) (lf 1130533259983028262) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3318163) (lf 747678905225494548) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 688195) (lf 1044953870872936470) (lf 11208302727)) (node (lf 11437512784544503480342) (lf 900814488306286632) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389369941) (lf 1080987063388209236) (lf 8389369941) (lf 8389369941)) (node (lf 140204444672231) (lf 14496784464) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5704687637) (lf 918841538044854318) (lf 1071957877524906022) (lf 5704687637)) (node (lf 12685058221) (lf 1135039055815114792) (lf 12685058221) (lf 12685058221)) (node (lf 15906709733) (lf 137998105083916) (lf 15906709733) (lf 15906709733)) (node (lf 140204310388927) (lf 747672310303211528) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 127005875364007) (lf 1135030264486920288) (lf 130854232637520) (lf 127005875364007)) (node (lf 57729796874309) (lf 963865983540903982) (lf 57729796874309) (lf 57729796874309)) (node (lf 68727060930605) (lf 738675561106538518) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391797) (lf 81373390077966) (lf 3391797) (lf 3391797))) (node (node (lf 131403384938639) (lf 12214501430) (lf 135255768875116) (lf 131403384938639)) (node (lf 1089988771729391762) (lf 963875879145553984) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577312605488510992464) (lf 14496784432) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3228009) (lf 101165002522644) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1044953870738718740) (lf 1204357)) (node (lf 11216124835161333678124) (lf 117661166649416) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 135804250415255) (lf 1117002666804363336) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007157) (lf 16846094520) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 107213926793256) (lf 1071946878650023972) (lf 13624254603)) (node (lf 136902151184567) (lf 963869282075574312) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401457348688) (lf 130852286586990) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1693419988264583272) (lf 2056408) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 153933104447496) (lf 918844280247222307) (lf 14497022000) (lf 153933104447496)) (node (lf 1441187619047702576) (lf 9371810775139363586092) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577847527) (lf 1130485979371716622) (lf 16577847527) (lf 16577847527)) (node (lf 3178761) (lf 108860778528776) (lf 3178761) (lf 3178761))) (node (node (lf 3154485291) (lf 17046683688) (lf 134148203872324) (lf 3154485291)) (node (lf 1053954476615417994) (lf 900818886755680308) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 101166076878884) (lf 139104127393965) (lf 139104127393965)) (node (lf 3293509) (lf 118756785651726) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 3441023) (lf 747680006884605974) (lf 2483101701)) (node (lf 11363464594523139899412) (lf 15033172046) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1117015867454570696) (lf 9150548943038434689100) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104664576181) (lf 138004279394372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112711552835717) (lf 136350381572136) (lf 1098968476817063972) (lf 112711552835717)) (node (lf 1548459) (lf 963880277192015912) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 891797947497889800) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531562716496056) (lf 1108016360619688046) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 352291) (lf 1117004870861127756) (lf 127550328799280) (lf 352291)) (node (lf 97926090784102505085681668) (lf 9150548925446248644652) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803303) (lf 1130531059349127182) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375389) (lf 6051207673089068548108) (lf 3375389) (lf 3375389))) (node (node (lf 90671650296583557193433100) (lf 100067235512366) (lf 1044953874094161990) (lf 90671650296583557193433100)) (node (lf 129757137707148) (lf 9371909858729212428340) (lf 129757137707148) (lf 129757137707148)) (node (lf 69826438094895) (lf 138001058676774) (lf 69826438094895) (lf 69826438094895)) (node (lf 3375445) (lf 828744804740546580) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1006706695) (lf 12885450816) (lf 1071957876451164182) (lf 1006706695)) (node (lf 134702322458773) (lf 131956428636256) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728715) (lf 1144031961552699470) (lf 1728715) (lf 1728715)) (node (lf 69827109511255) (lf 1044943975603830854) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 9530605704) (lf 1008900885470511148) (lf 101166210220070) (lf 9530605704)) (node (lf 4362575917) (lf 136347495546920) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 1130481581190922252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104664527037) (lf 7305577260705321746440) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1026915284114751620) (lf 136350381572180) (lf 127555697705028) (lf 1026915284114751620)) (node (lf 1035945575462789314) (lf 8265006131814288850990) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 137998641954836) (lf 16040960235) (lf 16040960235)) (node (lf 3457321) (lf 1044936278015803404) (lf 3457321) (lf 3457321))) (node (node (lf 61026184060967) (lf 12080234548) (lf 15570108496) (lf 61026184060967)) (node (lf 62128917192781) (lf 1144014369366638646) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788341934) (lf 1130537658029604902) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3473761) (lf 8560036929110215540756) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355835527) (lf 15033172003) (lf 129752439291926) (lf 13355835527)) (node (lf 105015777091735) (lf 1008900880973791272) (lf 105015777091735) (lf 105015777091735)) (node (lf 1024093) (lf 1117024657037197396) (lf 1024093) (lf 1024093)) (node (lf 136905775440055) (lf 129752774836304) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12080816274) (lf 1135014320159031342) (lf 972886382303821862) (lf 12080816274)) (node (lf 4362592311) (lf 783720898397323308) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 118757658820620) (lf 15906676901) (lf 15906676901)) (node (lf 1148555359906676926) (lf 101164196954120) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1035923583015338118) (lf 1144052854756982908) (lf 1769656) (lf 1035923583015338118)) (node (lf 128107668906183) (lf 1135002771931119662) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016382146554406048989228) (lf 101165472858134) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3424567) (lf 6125057700878335901710) (lf 3424567) (lf 3424567))) (node (node (lf 1071952929991475342) (lf 136351656640566) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308438262509879316) (lf 963875879145603136) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192107241) (lf 129752774836272) (lf 132507192107241) (lf 132507192107241)) (node (lf 3195245) (lf 1098979474081218580) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 134150351650836) (lf 1204359)) (node (lf 3691405331) (lf 138551887888456) (lf 3691405331) (lf 3691405331)) (node (lf 8191327264458147414166) (lf 1144024264971288648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727597867093) (lf 130854233006190) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1155085) (lf 107214597963816) (lf 891813892295540772) (lf 1155085)) (node (lf 136351858475188) (lf 918834384642424872) (lf 136351858475188) (lf 136351858475188)) (node (lf 193520556818512) (lf 1130481580922486792) (lf 193520556818512) (lf 193520556818512)) (node (lf 136905775554777) (lf 1130534363923857512) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1269907) (lf 1008916280780783688) (lf 135252279214128) (lf 1269907)) (node (lf 12953559225) (lf 918828887218683948) (lf 12953559225) (lf 12953559225)) (node (lf 16577781927) (lf 85221681004558) (lf 16577781927) (lf 16577781927)) (node (lf 3326217) (lf 1044953869933412360) (lf 3326217) (lf 3326217))) (node (node (lf 15772000427) (lf 105564659515436) (lf 1769540) (lf 15772000427)) (node (lf 59928820162629) (lf 98961684283444) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368015970476) (lf 1130512369127571492) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3227975) (lf 1071957875914293262) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630618117) (lf 136350381572163) (lf 91269531746326) (lf 4630618117)) (node (lf 101716973740197) (lf 17046683726) (lf 101716973740197) (lf 101716973740197)) (node (lf 1007709) (lf 9150593979034708475980) (lf 1007709) (lf 1007709)) (node (lf 139104664461493) (lf 138004682096708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 43433863536647) (lf 139648916504616) (lf 9002902910864219226148) (lf 43433863536647)) (node (lf 1564843) (lf 1144024264971190312) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 118757658787848) (lf 1876163) (lf 1876163)) (node (lf 1040507) (lf 1108019659154571380) (lf 1040507) (lf 1040507))) (node (node (lf 1400995) (lf 13086916686) (lf 127557845188656) (lf 1400995)) (node (lf 1630279) (lf 9298167914032467279916) (lf 1630279) (lf 1630279)) (node (lf 132506789388489) (lf 1130534357884059662) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490077) (lf 738667307924226060) (lf 3490077) (lf 3490077))) (node (node (lf 95119232770189) (lf 11677581358) (lf 9003056051943247773766) (lf 95119232770189)) (node (lf 61028331806735) (lf 864791189248278582) (lf 61028331806735) (lf 61028331806735)) (node (lf 110621361578709332299202606) (lf 1130512369261789222) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3359063) (lf 82473304375316) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543626759) (lf 13691543628) (lf 1044917583901917206) (lf 1543626759)) (node (lf 9002839869819446395028) (lf 136355548954736) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1663131) (lf 1117024657037197390) (lf 1663131) (lf 1663131)) (node (lf 69826975260727) (lf 1071965573368102982) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14161191059) (lf 1116987276527599660) (lf 1044926379994775590) (lf 14161191059)) (node (lf 499765) (lf 131948912214056) (lf 499765) (lf 499765)) (node (lf 7047258181) (lf 738675560435449868) (lf 7047258181) (lf 7047258181)) (node (lf 1139548160517701820) (lf 828744803935240200) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 30239724216359) (lf 139651063988308) (lf 1507396) (lf 30239724216359)) (node (lf 1035945575395639430) (lf 7527172397661583638574) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 1044920335634071572) (lf 16040943787) (lf 16040943787)) (node (lf 3457325) (lf 108861046964236) (lf 3457325) (lf 3457325))) (node (node (lf 34637770711055) (lf 131953475846196) (lf 16375513168) (lf 34637770711055)) (node (lf 12396716473473078771788) (lf 900825483825446976) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856946225) (lf 16845684774) (lf 62129856946225) (lf 62129856946225)) (node (lf 3162467) (lf 81369229557780) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7305658333200028598407) (lf 16107462768) (lf 828753601907441700) (lf 7305658333200028598407)) (node (lf 135802102669463) (lf 1144008871808172072) (lf 135802102669463) (lf 135802102669463)) (node (lf 138553499295948) (lf 9298167937122211463254) (lf 138553499295948) (lf 138553499295948)) (node (lf 140204310323415) (lf 138005084799056) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3691175955) (lf 1080962877555081268) (lf 1098969576328790054) (lf 3691175955)) (node (lf 8523341879) (lf 7527082324569524437036) (lf 8523341879) (lf 8523341879)) (node (lf 7986815079) (lf 1062934733606715404) (lf 7986815079) (lf 7986815079)) (node (lf 3195139) (lf 101164197117960) (lf 3195139) (lf 3195139))) (node (node (lf 22542605918217) (lf 12080021544) (lf 15839199340) (lf 22542605918217)) (node (lf 127557845983430) (lf 8855446057362144362542) (lf 127557845983430) (lf 127557845983430)) (node (lf 139104127639757) (lf 1130512368188047382) (lf 139104127639757) (lf 139104127639757)) (node (lf 3350935) (lf 7305649321597894688782) (lf 3350935) (lf 3350935))) (node (node (lf 26941189365801) (lf 112163071557696) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426781003847) (lf 8855401031261475225664) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175186156) (lf 138005084799024) (lf 16175186156) (lf 16175186156)) (node (lf 3244399) (lf 118757188468756) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 972886381095862292) (lf 90117)) (node (lf 62126769446959) (lf 131954281152576) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748167) (lf 9372026958916594040896) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896691) (lf 12349300804) (lf 16577896691) (lf 16577896691))) (node (node (lf 9740205152082650513412) (lf 16912769148) (lf 8781397866791225835556) (lf 9740205152082650513412)) (node (lf 9076653869361651925158) (lf 95662746484776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054863) (lf 9298240000213807661152) (lf 6376054863) (lf 6376054863)) (node (lf 9372063017957968232630) (lf 127557845606504) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 118209782145159) (lf 963870386754863158) (lf 14496874534) (lf 118209782145159)) (node (lf 12819292335) (lf 7896026213243641315372) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 1130537656284774412) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 1062950676256882696) (lf 3350935) (lf 3350935))) (node (node (lf 26940786647049) (lf 639016) (lf 1098987168514752580) (lf 26940786647049)) (node (lf 127557845983368) (lf 819754093865517108) (lf 127557845983368) (lf 127557845983368)) (node (lf 132507057823917) (lf 1098963531296833558) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506497) (lf 9002749776382260445198) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 3441021) (lf 7305649325995941199894) (lf 1597579)) (node (lf 12282388627) (lf 123158993305676) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509769) (lf 1080976068271784012) (lf 123709622509769) (lf 123709622509769)) (node (lf 112434676557187077582389332) (lf 108862053597252) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5167751181) (lf 112161125400616) (lf 1098979475154960420) (lf 5167751181)) (node (lf 1007677) (lf 900825483422728232) (lf 1007677) (lf 1007677)) (node (lf 843877) (lf 1130494775062216712) (lf 843877) (lf 843877)) (node (lf 136905641238745) (lf 16846225512) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 156136825651212) (lf 112155823800355) (lf 127550328700976) (lf 156136825651212)) (node (lf 614467) (lf 9371864818334892130348) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 137998239301646) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244303) (lf 135249057988616) (lf 3244303) (lf 3244303))) (node (node (lf 26941055131685) (lf 117659287601196) (lf 118760544010310) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 1008905279020630068) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574799) (lf 1098968479434702884) (lf 69826572574799) (lf 69826572574799)) (node (lf 3457357) (lf 9530114062) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 11678277678) (lf 1071939182068629526) (lf 10000343173)) (node (lf 103916265447589) (lf 16912449620) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810635) (lf 117653516222542) (lf 1810635) (lf 1810635)) (node (lf 1135041812513980596) (lf 1269828) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745222795) (lf 900827139401121836) (lf 1098997067341004836) (lf 11745222795)) (node (lf 2056371) (lf 1080976068271767592) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 1071941932593037320) (lf 1892515) (lf 1892515)) (node (lf 2056435) (lf 828740405888663560) (lf 2056435) (lf 2056435))) (node (node (lf 88255274414891845003001860) (lf 136352529055822) (lf 15570108464) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 7379517380278345973806) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461640) (lf 698140415546802196) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309861) (lf 8560027917512914272268) (lf 3309861) (lf 3309861))) (node (node (lf 846771849111306380) (lf 136351119769646) (lf 130856380121168) (lf 846771849111306380)) (node (lf 44535523156041) (lf 9371846809433940754486) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735727) (lf 1044926383417786406) (lf 140203907735727) (lf 140203907735727)) (node (lf 3473755) (lf 7305649324896429572116) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4765048839) (lf 1597518) (lf 118757322784790) (lf 4765048839)) (node (lf 11437260579116744491030) (lf 139654889193596) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8389402717) (lf 1080981565829988436) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672243) (lf 1130538759688732742) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5704425491) (lf 810743601377476654) (lf 101166210482214) (lf 5704425491)) (node (lf 12953559221) (lf 1135030259721961512) (lf 12953559221) (lf 12953559221)) (node (lf 7852564549) (lf 101165472776204) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902398014) (lf 90169080578056) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811120682653817520134) (lf 1080987066810892384) (lf 14497022032) (lf 88859811120682653817520134)) (node (lf 57729796874311) (lf 8265060175009817395246) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792478797) (lf 1107970730417373204) (lf 68726792478797) (lf 68726792478797)) (node (lf 3244337) (lf 6051198666989325418510) (lf 3244337) (lf 3244337))) (node (node (lf 96218744414351) (lf 109963377180726) (lf 15839461484) (lf 96218744414351)) (node (lf 16309215443) (lf 8855355995265201438784) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695729) (lf 108862053597232) (lf 62129722695729) (lf 62129722695729)) (node (lf 3342691) (lf 9932505108) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162487) (lf 1044916484390387732) (lf 77978150488493595035746308)) (node (lf 62126769446953) (lf 112163608428616) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610110881943) (lf 8855355999663247949896) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577880243) (lf 12349300816) (lf 16577880243) (lf 16577880243))) (node (node (lf 1006739467) (lf 17046683715) (lf 891802890870849572) (lf 1006739467)) (node (lf 9076653868811560468630) (lf 900818886352863272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114603743) (lf 9372081019704308629600) (lf 17114603743) (lf 17114603743)) (node (lf 2039929) (lf 138005085618292) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 107215269249088) (lf 12348588080) (lf 963870385950048390)) (node (lf 1441187619047702576) (lf 7896071249239915102252) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16577798375) (lf 16845471756) (lf 16577798375) (lf 16577798375)) (node (lf 3514795) (lf 118756383162376) (lf 3514795) (lf 3514795))) (node (node (lf 10920940892388331929636) (lf 16107044904) (lf 127550328799300) (lf 10920940892388331929636)) (node (lf 15772262603) (lf 9298023803242437673012) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 1130494776941264932) (lf 139104127590605) (lf 139104127590605)) (node (lf 3195205) (lf 91268994875406) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3359103) (lf 747680004737122326) (lf 1089541)) (node (lf 1482805) (lf 139651667968076) (lf 1482805) (lf 1482805)) (node (lf 123159866687688) (lf 1117004865827668044) (lf 123159866687688) (lf 123159866687688)) (node (lf 112434676557187076642734132) (lf 14496784452) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11610988677) (lf 123156241842216) (lf 1044925280483311652) (lf 11610988677)) (node (lf 11585104751533025017898) (lf 918844280247222312) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 876647) (lf 138001058430984) (lf 876647) (lf 876647)) (node (lf 1121531563521933528) (lf 15838961772) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1335331) (lf 1008918479804039244) (lf 1044943972181000240) (lf 1335331)) (node (lf 1728707) (lf 1144008871808450604) (lf 1728707) (lf 1728707)) (node (lf 108807751456828358694338600) (lf 137998239399950) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424537) (lf 828743704692031500) (lf 3424537) (lf 3424537))) (node (node (lf 59926672416805) (lf 138550008840236) (lf 1098987168514834502) (lf 59926672416805)) (node (lf 129756131049612) (lf 1144013269855010868) (lf 129756131049612) (lf 129756131049612)) (node (lf 69826438324271) (lf 91269867372582) (lf 69826438324271) (lf 69826438324271)) (node (lf 3244369) (lf 130851414065166) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 12215148598) (lf 101165136740374) (lf 11074183301)) (node (lf 134702591025317) (lf 136353804124246) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827019) (lf 138546787287118) (lf 1827019) (lf 1827019)) (node (lf 66528440377431) (lf 138001997496390) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1171597) (lf 107213927071788) (lf 9076843009546522525732) (lf 1171597)) (node (lf 9224227824150015983770) (lf 5637783592) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 10402988040) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675216444) (lf 666607514862911496) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125905692565637) (lf 117660831105108) (lf 108863999754308) (lf 125905692565637)) (node (lf 118210990497927) (lf 9297978763947629002798) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 85222083657748) (lf 1925227) (lf 1925227)) (node (lf 3227943) (lf 9395634188) (lf 3227943) (lf 3227943))) (node (node (lf 1062952877763625100) (lf 105565196386356) (lf 1071984262045827152) (lf 1062952877763625100)) (node (lf 62128917192783) (lf 1135007169977630774) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017710) (lf 1071947981182058534) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3375457) (lf 828753600833699860) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355786375) (lf 1597524) (lf 14496743446) (lf 13355786375)) (node (lf 101717107957927) (lf 918828887084204072) (lf 101717107957927) (lf 101717107957927)) (node (lf 761941) (lf 1117015860944044116) (lf 761941) (lf 761941)) (node (lf 140204444672215) (lf 16846094416) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 5704687637) (lf 107214061289518) (lf 12349390886) (lf 5704687637)) (node (lf 16980091061) (lf 1144046255204073512) (lf 16980091061) (lf 16980091061)) (node (lf 16443580645) (lf 891797947766325260) (lf 16443580645) (lf 16443580645)) (node (lf 1148555360443678942) (lf 972868788104249352) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 127005338427527) (lf 1135039060579942512) (lf 1507408) (lf 127005338427527)) (node (lf 44535120437257) (lf 1008901980485697582) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722466349) (lf 747682760361295894) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424565) (lf 6051207674188580175886) (lf 3424565) (lf 3424565))) (node (node (lf 131404458745999) (lf 117659958689846) (lf 131404458745999) (lf 131404458745999)) (node (lf 64327135043605) (lf 1080969471202017344) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225344864161882050265136) (lf 16846094384) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3309929) (lf 118759605043220) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1098997066267262996) (lf 1335429)) (node (lf 11216124835161333678120) (lf 123158724870216) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 118211661586583) (lf 963880277192114248) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867123) (lf 127555698122856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476787339) (lf 95668450738216) (lf 1098968476816900132) (lf 11476787339)) (node (lf 136902151184565) (lf 1008905279020367912) (lf 136902151184565) (lf 136902151184565)) (node (lf 1585320401457348688) (lf 698134917183275016) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 206716307161192) (lf 1062977065811017832) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18790662164) (lf 918844288233209928) (lf 127555697705008) (lf 18790662164)) (node (lf 175926223028272) (lf 7527172396562072010796) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 738675560569667598) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 118756383260680) (lf 3211529) (lf 3211529))) (node (node (lf 7181033515) (lf 95669054717996) (lf 135247849717828) (lf 7181033515)) (node (lf 1679437) (lf 900818887158333492) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 90170355908644) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342661) (lf 9529851918) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 972868789043773462) (lf 4630585349)) (node (lf 11363716799950764785700) (lf 16107044942) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 136354476007624) (lf 9298122895628379537484) (lf 136354476007624) (lf 136354476007624)) (node (lf 139104933028069) (lf 129752774836292) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 918828891447050372) (lf 136352529055784) (lf 11006410788) (lf 918828891447050372)) (node (lf 1548443) (lf 1080973869248479272) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 1130512367248523272) (lf 1892581) (lf 1892581)) (node (lf 1121530463204868280) (lf 1130538762373087342) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 417827) (lf 1135019267223158860) (lf 129749620490288) (lf 417827)) (node (lf 97926681079912863791333380) (lf 9371909854331165917228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404873) (lf 1062934733740933134) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391773) (lf 828744804203675660) (lf 3391773) (lf 3391773))) (node (node (lf 90673421238059478307651620) (lf 105564793733166) (lf 1071975471858434118) (lf 90673421238059478307651620)) (node (lf 44535523139655) (lf 9150593965840568942644) (lf 44535523139655) (lf 44535523139655)) (node (lf 110621361578709332567834702) (lf 91269867536422) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3391829) (lf 675621312529612820) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1543577607) (lf 13087801408) (lf 12349259798) (lf 1543577607)) (node (lf 6936804533563976614036) (lf 136354475212896) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056403) (lf 1080987063388209230) (lf 2056403) (lf 2056403)) (node (lf 69827109511223) (lf 1130531063107223622) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1204243) (lf 1008913530458210348) (lf 91264028901414) (lf 1204243)) (node (lf 532541) (lf 138546787237928) (lf 532541) (lf 532541)) (node (lf 1876069) (lf 698139315498287116) (lf 1876069) (lf 1876069)) (node (lf 1139548161054703836) (lf 666607517010395144) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1026919682161262724) (lf 136352529055828) (lf 129754720993348) (lf 1026919682161262724)) (node (lf 963880284776317062) (lf 8855301942174068244526) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726091) (lf 891797948303196180) (lf 15906726091) (lf 15906726091)) (node (lf 3506473) (lf 1062950676525318156) (lf 3506473) (lf 3506473))) (node (node (lf 61026184060943) (lf 12080283700) (lf 1071986461069115472) (lf 61026184060943)) (node (lf 101553901350691461298487368) (lf 9371909859828724056118) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1144045712696983726) (lf 1107976778201088038) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3490145) (lf 101165002260500) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 130851950936086) (lf 11208417415)) (node (lf 135802505339063) (lf 1080958476085461032) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305037) (lf 1144046255204073556) (lf 15101305037) (lf 15101305037)) (node (lf 136905775308983) (lf 130852286480464) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 98966046916740) (lf 98966985932852) (lf 8560181054193896308774) (lf 98966046916740)) (node (lf 4362592303) (lf 7895990184446622285868) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 138003205947404) (lf 16443547813) (lf 16443547813)) (node (lf 9408965512754617893054) (lf 74771354484744) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035927981061849222) (lf 1144052856904466556) (lf 1062977067757174888) (lf 1035927981061849222)) (node (lf 119310502125705) (lf 1144009971320078382) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091627) (lf 85222218039318) (lf 139104396091627) (lf 139104396091627)) (node (lf 3359035) (lf 738668407435853838) (lf 3359035) (lf 3359035))) (node (node (lf 1071961176664260750) (lf 138550679928886) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308434414017740820) (lf 1080969471202066496) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507124990184) (lf 138004547862576) (lf 132507124990184) (lf 132507124990184)) (node (lf 3244397) (lf 12349243412) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 6125057705276382412822) (lf 1335431)) (node (lf 92487031301390908245950482) (lf 139651399532616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571222) (lf 9372081006510169096264) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727597867061) (lf 138004682702958) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3020005387) (lf 109955994943523) (lf 118759605174308) (lf 3020005387)) (node (lf 136352328261814) (lf 100060793061416) (lf 136352328261814) (lf 136352328261814)) (node (lf 193520556802128) (lf 1130485978969063432) (lf 193520556802128) (lf 193520556802128)) (node (lf 136905775554745) (lf 1099005862830047336) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269899) (lf 1080973874818842696) (lf 1507376) (lf 1269899)) (node (lf 106115624304824) (lf 918828887621337132) (lf 106115624304824) (lf 106115624304824)) (node (lf 15503777959) (lf 137998239137806) (lf 15503777959) (lf 15503777959)) (node (lf 3195149) (lf 14496628744) (lf 3195149) (lf 3195149))) (node (node (lf 11745452171) (lf 109962706092076) (lf 1108013059601662020) (lf 11745452171)) (node (lf 44535388872717) (lf 963869282075787316) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 118758262923300) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3293511) (lf 1071934784022282254) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483200005) (lf 1335336) (lf 101165136478230) (lf 2483200005)) (node (lf 134702591025331) (lf 14362001492) (lf 134702591025331) (lf 134702591025331)) (node (lf 778323) (lf 9298167931624653324364) (lf 778323) (lf 778323)) (node (lf 1135043461982863588) (lf 134150821412932) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1215997189164187654) (lf 139651063988264) (lf 108862657576996) (lf 1215997189164187654)) (node (lf 1564827) (lf 112155421147176) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 138003205914632) (lf 1876131) (lf 1876131)) (node (lf 1007731) (lf 16375832692) (lf 1007731) (lf 1007731))) (node (node (lf 1466531) (lf 117658683621454) (lf 129756868476976) (lf 1466531)) (node (lf 47834058006599) (lf 9372062976718496792620) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 1130537656418992142) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522845) (lf 828752500785184780) (lf 3522845) (lf 3522845))) (node (node (lf 130303739125925) (lf 11677630510) (lf 9076843028238220197958) (lf 130303739125925)) (node (lf 52232104501263) (lf 8855301946572114755638) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203907735787) (lf 91269867634726) (lf 140203907735787) (lf 140203907735787)) (node (lf 3490135) (lf 6125057704176870785044) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2617368583) (lf 13690830915) (lf 10066886678) (lf 2617368583)) (node (lf 9002857884217955877012) (lf 138554572243056) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956932425629850) (lf 1135039055815114830) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975162455) (lf 1130534361642156102) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14161207443) (lf 1116999921515298860) (lf 1107976775717486630) (lf 14161207443)) (node (lf 8389107765) (lf 136347495596072) (lf 8389107765) (lf 8389107765)) (node (lf 7047258149) (lf 747682759690207244) (lf 7047258149) (lf 7047258149)) (node (lf 9335178535360133824700) (lf 7305586267904576503816) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 56628003282983) (lf 1008923977362178134) (lf 108863999836230) (lf 56628003282983)) (node (lf 1646665) (lf 900815588220796974) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 1130531059751780372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359023) (lf 9395896332) (lf 3359023) (lf 3359023))) (node (node (lf 61026049777679) (lf 136351522422836) (lf 16509747280) (lf 61026049777679)) (node (lf 12396716473473078771784) (lf 8855337980866691924032) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129856913489) (lf 12349300784) (lf 62129856913489) (lf 62129856913489)) (node (lf 3195235) (lf 118757188304916) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1122313) (lf 16107724912) (lf 747687702660694052) (lf 1122313)) (node (lf 135801968418983) (lf 819750793317302312) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 9298239994716249522262) (lf 1826911) (lf 1826911)) (node (lf 140204310323383) (lf 135250333057104) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5838659603) (lf 1080971125033140276) (lf 11140726822) (lf 5838659603)) (node (lf 8523341871) (lf 810742496564248620) (lf 8523341871) (lf 8523341871)) (node (lf 7047274567) (lf 1130533258238197772) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 891813890416492552) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241189) (lf 12214255656) (lf 15973417070) (lf 57727112241189)) (node (lf 118760746303624) (lf 9150593962542034059310) (lf 118760746303624) (lf 118760746303624)) (node (lf 139104127639725) (lf 85222218137622) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375425) (lf 972867688995258382) (lf 3375425) (lf 3375425))) (node (node (lf 35737416622125) (lf 12885540928) (lf 35737416622125) (lf 35737416622125)) (node (lf 47834326425623) (lf 9371909865326282195008) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175186152) (lf 135250333057072) (lf 16175186152) (lf 16175186152)) (node (lf 3285391) (lf 1044916484390289428) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3195253) (lf 8560181044298291658772) (lf 286725)) (node (lf 35737416605737) (lf 136352327729216) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804250415315) (lf 9298276011418640646208) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662547) (lf 16845832260) (lf 16443662547) (lf 16443662547))) (node (node (lf 13490004103) (lf 16912449603) (lf 91270471270436) (lf 13490004103)) (node (lf 9076653869361651925142) (lf 95663149137960) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523604055) (lf 9372026976508780085344) (lf 8523604055) (lf 8523604055)) (node (lf 9150697582724241866934) (lf 138004280311912) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100065692762246) (lf 1116992774085738550) (lf 127554489745446) (lf 100065692762246)) (node (lf 17114325175) (lf 7527136367765052981292) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 1107970729880502284) (lf 7986798631) (lf 7986798631)) (node (lf 3416479) (lf 1071957875511640072) (lf 3416479) (lf 3416479))) (node (node (lf 57727649128485) (lf 688168) (lf 1107994367903711300) (lf 57727649128485)) (node (lf 1663051) (lf 864790090139303988) (lf 1663051) (lf 1663051)) (node (lf 139104396091597) (lf 1107970730551590934) (lf 139104396091597) (lf 139104396091597)) (node (lf 3522881) (lf 9076536752677232869390) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3473789) (lf 8560027923010472411158) (lf 1335443)) (node (lf 16308953267) (lf 131955086458956) (lf 16308953267) (lf 16308953267)) (node (lf 136904298930391) (lf 1144026463994495052) (lf 136904298930391) (lf 136904298930391)) (node (lf 112434676557187077582258228) (lf 138001997414468) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9887797121270128132100) (lf 112163272884264) (lf 12349374500) (lf 9887797121270128132100)) (node (lf 516147) (lf 105558351282216) (lf 516147) (lf 516147)) (node (lf 876645) (lf 85221278351368) (lf 876645) (lf 876645)) (node (lf 136905641238713) (lf 1071986464089030764) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1279072875734794252) (lf 112161125466188) (lf 557104) (lf 1279072875734794252)) (node (lf 680003) (lf 94563637772332) (lf 680003) (lf 680003)) (node (lf 62129453998121) (lf 891797947900542990) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326223) (lf 6051171644292049518604) (lf 3326223) (lf 3326223))) (node (node (lf 24741897609229) (lf 123156845821996) (lf 1044943972181082182) (lf 24741897609229)) (node (lf 130305886871693) (lf 1080962874132299828) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826572574767) (lf 1107975678689460260) (lf 69826572574767) (lf 69826572574767)) (node (lf 3359055) (lf 1071975468100337678) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074084997) (lf 13087653934) (lf 10066722838) (lf 11074084997)) (node (lf 103916265447573) (lf 17046683732) (lf 103916265447573) (lf 103916265447573)) (node (lf 2056413) (lf 123151745450062) (lf 2056413) (lf 2056413)) (node (lf 1135043461982748852) (lf 1007684) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11745222791) (lf 918828892922937388) (lf 1108004266595762212) (lf 11745222791)) (node (lf 1400987) (lf 1117004865827602472) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 1130534357481406472) (lf 1990891) (lf 1990891)) (node (lf 2056427) (lf 78074452492296) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414894044026257412) (lf 138549404860494) (lf 15838576688) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 7527091332868290822190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425608) (lf 738675560972320788) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3326245) (lf 90169349013516) (lf 3326245) (lf 3326245))) (node (node (lf 1062952877763674276) (lf 138550143057966) (lf 135254426697808) (lf 1062952877763674276)) (node (lf 53331750412365) (lf 918834384776822838) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485231) (lf 1130531060959739942) (lf 140203773485231) (lf 140203773485231)) (node (lf 3490139) (lf 972867689397911572) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9597689991) (lf 688163) (lf 1044917583902015510) (lf 9597689991)) (node (lf 11437512784544503578662) (lf 783720896249823272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 794717) (lf 1117010363385823316) (lf 794717) (lf 794717)) (node (lf 136905775538391) (lf 13288824902) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 434197) (lf 819750800632234030) (lf 1044936279760633894) (lf 434197)) (node (lf 12953559213) (lf 1144037459110920232) (lf 12953559213) (lf 12953559213)) (node (lf 7852564517) (lf 138001058463756) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544365527102) (lf 828753600028393480) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120685952352403462) (lf 1080987068958376032) (lf 127555697705040) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 8855355985369596788782) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478765) (lf 10403086356) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277107) (lf 666610813397794830) (lf 3277107) (lf 3277107))) (node (node (lf 131403384971431) (lf 112162400469046) (lf 15973679214) (lf 131403384971431)) (node (lf 14430134419) (lf 9150503900445091135552) (lf 14430134419) (lf 14430134419)) (node (lf 62129722499121) (lf 138001997414448) (lf 62129722499121) (lf 62129722499121)) (node (lf 3178857) (lf 101165002424340) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1071938082557263892) (lf 1106053)) (node (lf 11215908654132681343016) (lf 13422411848) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 135804250415303) (lf 109956800561224) (lf 135804250415303) (lf 135804250415303)) (node (lf 16309182643) (lf 16845832272) (lf 16309182643) (lf 16309182643))) (node (node (lf 9597722763) (lf 17047249022) (lf 118758262046756) (lf 9597722763)) (node (lf 106115288719541) (lf 918833285130780712) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587351) (lf 90170356359204) (lf 17114587351) (lf 17114587351)) (node (lf 66528440393833) (lf 135254427000950) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117659959222406) (lf 1080971125838446656) (lf 108863999754288) (lf 117659959222406)) (node (lf 1441187619047702576) (lf 9150449846254446313516) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638257863) (lf 698139315632504846) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 9127362568) (lf 3547567) (lf 3547567))) (node (node (lf 10920940888539839889416) (lf 16643981352) (lf 129749620490308) (lf 10920940888539839889416)) (node (lf 13758980235) (lf 9371810779537410097204) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 90170355744804) (lf 139104127590573) (lf 139104127590573)) (node (lf 3227973) (lf 101164599607310) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 3383707) (lf 828753600967917590) (lf 872488965)) (node (lf 64324987412517) (lf 688206) (lf 64324987412517) (lf 64324987412517)) (node (lf 136354476007638) (lf 1144026463994544204) (lf 136354476007638) (lf 136354476007638)) (node (lf 139104933028083) (lf 16846094404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13758472325) (lf 123158389325864) (lf 1062939679261229092) (lf 13758472325)) (node (lf 1564861) (lf 109956397858856) (lf 1564861) (lf 1564861)) (node (lf 843811) (lf 85221278515208) (lf 843811) (lf 843811)) (node (lf 1121531563521933496) (lf 16846258284) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 303139) (lf 1080976071694614604) (lf 13288128560) (lf 303139)) (node (lf 46734412161093) (lf 1008900880974118956) (lf 46734412161093) (lf 46734412161093)) (node (lf 108807751488355205487591464) (lf 118757658837006) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490073) (lf 666609715228344332) (lf 3490073) (lf 3490073))) (node (node (lf 59926672416781) (lf 139649520484396) (lf 1107994367903793222) (lf 59926672416781)) (node (lf 1062970472097464460) (lf 8855401024664405458996) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 61030076637231) (lf 137999849750566) (lf 61030076637231) (lf 61030076637231)) (node (lf 3293521) (lf 6124994653782087483412) (lf 3293521) (lf 3293521)))) (node (node (node (lf 738671712145571973) (lf 13087719478) (lf 118759605059606) (lf 738671712145571973)) (node (lf 134702591025301) (lf 138552827412566) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056415) (lf 139646433132622) (lf 2056415) (lf 2056415)) (node (lf 66528440377399) (lf 118760544624710) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1171593) (lf 94568939421740) (lf 127554355527716) (lf 1171593)) (node (lf 1548349) (lf 117653516173352) (lf 1548349) (lf 1548349)) (node (lf 1990819) (lf 16845438984) (lf 1990819) (lf 1990819)) (node (lf 14020088513050138345532) (lf 828743704423596040) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 810742502000967812) (lf 123158389325908) (lf 12348686404) (lf 810742502000967812)) (node (lf 127007083520135) (lf 9371765740242601426990) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449976939) (lf 101165472841748) (lf 7449976939) (lf 7449976939)) (node (lf 3309863) (lf 101164465553420) (lf 3309863) (lf 3309863))) (node (node (lf 1433647) (lf 109963242962996) (lf 1099005860212703312) (lf 1433647)) (node (lf 53331750395977) (lf 963870381587464246) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796782) (lf 1130534359494672422) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3408225) (lf 747678907372978196) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10134610055) (lf 14362632278) (lf 8781695096670051434518) (lf 10134610055)) (node (lf 135802102669491) (lf 94563234840616) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369933) (lf 1135030259721961556) (lf 8389369933) (lf 8389369933)) (node (lf 140204444672183) (lf 127553751547984) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 98966046916740) (lf 963877534318641198) (lf 1044926379994939430) (lf 98966046916740)) (node (lf 16980091053) (lf 1135043453861691432) (lf 16980091053) (lf 16980091053)) (node (lf 15638241445) (lf 1130512367516958732) (lf 15638241445) (lf 15638241445)) (node (lf 1148555360443678910) (lf 8560036922513145774088) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 819750800901554310) (lf 1144046259834699888) (lf 127557845844072) (lf 819750800901554310)) (node (lf 57729259970569) (lf 1080959575597367342) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792233005) (lf 1130494776001740822) (lf 68726792233005) (lf 68726792233005)) (node (lf 3506485) (lf 828744804337893390) (lf 3506485) (lf 3506485))) (node (node (lf 855780147877691534) (lf 123157516910646) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262509879364) (lf 1135012667535769664) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13577312605488510795824) (lf 127553751547952) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3342697) (lf 1044936278552674324) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 14496727060) (lf 1597573)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 1080973869248577608) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528306159669) (lf 138004280049768) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 13624270987) (lf 98966985670696) (lf 11006246948) (lf 13624270987)) (node (lf 105565532897460) (lf 1116991671687872552) (lf 105565532897460) (lf 105565532897460)) (node (lf 193520556818524) (lf 1130480481410842632) (lf 193520556818524) (lf 193520556818524)) (node (lf 206716307144808) (lf 1130533264412213352) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 18790662152) (lf 109964249645128) (lf 129754720993328) (lf 18790662152)) (node (lf 175926223011888) (lf 900814488709169196) (lf 175926223011888) (lf 175926223011888)) (node (lf 16040911015) (lf 747682759824424974) (lf 16040911015) (lf 16040911015)) (node (lf 3227913) (lf 1044909887320621064) (lf 3227913) (lf 3227913))) (node (node (lf 11745468587) (lf 98967589650476) (lf 655428) (lf 11745468587)) (node (lf 59928551710789) (lf 918833285667848244) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167084) (lf 137999715696676) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162439) (lf 891813890819145742) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 8707610882799672016918) (lf 1409392645)) (node (lf 11363716799950764785684) (lf 16643981390) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 778333) (lf 9371909871923351961676) (lf 778333) (lf 778333)) (node (lf 139104933028021) (lf 138004547862596) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171471) (lf 138549404860456) (lf 972886382169604132) (lf 1171471)) (node (lf 2056381) (lf 1117002666804314152) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 85221278613512) (lf 1925349) (lf 1925349)) (node (lf 2056315) (lf 15973179502) (lf 2056315) (lf 2056315))) (node (node (lf 1351843) (lf 1135019269370642508) (lf 134148203872304) (lf 1351843)) (node (lf 97926681115941660810297348) (lf 8855446056262632734764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915977) (lf 1130533258372415502) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440925) (lf 82472767504396) (lf 3440925) (lf 3440925))) (node (node (lf 90673421238059478307651596) (lf 109962840309806) (lf 1108004268877463622) (lf 90673421238059478307651596)) (node (lf 61028331806791) (lf 9298167918430513791028) (lf 61028331806791) (lf 61028331806791)) (node (lf 110620845065368920025317422) (lf 137999849914406) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3424597) (lf 675621313334919188) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617319431) (lf 13423108168) (lf 891795194289618966) (lf 2617319431)) (node (lf 9002857885867424759972) (lf 138553498501216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728667) (lf 1135030259721961550) (lf 1728667) (lf 1728667)) (node (lf 66528440148023) (lf 1062958374113345606) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1543675923) (lf 1080958479508570156) (lf 91264834207782) (lf 1543675923)) (node (lf 8389140541) (lf 139646433083432) (lf 8389140541) (lf 8389140541)) (node (lf 7315726437) (lf 1130484879725854732) (lf 7315726437) (lf 7315726437)) (node (lf 1139548161054703804) (lf 8559955857719852957704) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8412526040113556504708) (lf 138549404860500) (lf 134152767569988) (lf 8412526040113556504708)) (node (lf 1035937878814244998) (lf 9150449847353957941294) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 85222083919892) (lf 15906726059) (lf 15906726059)) (node (lf 3375405) (lf 12349177868) (lf 3375405) (lf 3375405))) (node (node (lf 25841409253391) (lf 117659824472116) (lf 15838576720) (lf 25841409253391)) (node (lf 12396644407632502292552) (lf 9298167919530025418806) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1974385) (lf 1130538757541249062) (lf 1974385) (lf 1974385)) (node (lf 3514795) (lf 81368424251412) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 135249997512726) (lf 13355901063)) (node (lf 101717107859607) (lf 1116987273641295912) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980386013) (lf 1144050653250650196) (lf 16980386013) (lf 16980386013)) (node (lf 140204310421719) (lf 138004682096720) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12080816260) (lf 107214463991860) (lf 108862791794726) (lf 12080816260)) (node (lf 8523358271) (lf 9297942734051098345516) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 1044920335097200652) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 74772159791112) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707295297670) (lf 11543085096) (lf 1071984267011932264) (lf 8486322024707295297670)) (node (lf 128106595147913) (lf 1080959575597416494) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873101) (lf 137998776172566) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391803) (lf 828752500919402510) (lf 3391803) (lf 3391803))) (node (node (lf 1071961176664227982) (lf 139650191573046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509764628) (lf 1116998268757901376) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 132507124990184) (lf 130852286480432) (lf 132507124990184) (lf 132507124990184)) (node (lf 3309933) (lf 891794094777991188) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 738672805482364950) (lf 1597575)) (node (lf 12282405043) (lf 13690847308) (lf 12282405043) (lf 12282405043)) (node (lf 9076770979996205891734) (lf 112155823816780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528306044981) (lf 138005085356148) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5167489035) (lf 109962102112296) (lf 1044936279626416164) (lf 5167489035)) (node (lf 136352328261812) (lf 100061195714600) (lf 136352328261812) (lf 136352328261812)) (node (lf 15101321433) (lf 738675560167014408) (lf 15101321433) (lf 15101321433)) (node (lf 136905775456473) (lf 1130537662458789992) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 156134677839884) (lf 1117002671837872200) (lf 108856349327408) (lf 156134677839884)) (node (lf 1597507) (lf 7896125292435443646508) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266164902) (lf 101165472792590) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 127552476479496) (lf 3244301) (lf 3244301))) (node (node (lf 15772016811) (lf 112161729380396) (lf 15570108484) (lf 15772016811)) (node (lf 59928820162573) (lf 1008905279020580916) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007367613317292) (lf 1044925283906158628) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3342663) (lf 9530015758) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630683653) (lf 1597480) (lf 82468741185558) (lf 4630683653)) (node (lf 99517816152213) (lf 15033172052) (lf 99517816152213) (lf 99517816152213)) (node (lf 12765696389844770111562) (lf 9150666036628746534988) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9298276040563618513076) (lf 138005084799044) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1216014781350232070) (lf 783720904101576748) (lf 11006509092) (lf 1216014781350232070)) (node (lf 2056383) (lf 112155823800360) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 1044920334828765192) (lf 1925351) (lf 1925351)) (node (lf 1007723) (lf 16846323828) (lf 1007723) (lf 1007723))) (node (node (lf 1351717) (lf 117660831105102) (lf 130856380121136) (lf 1351717)) (node (lf 56630687948871) (lf 9372080991117006307372) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803273) (lf 1107970730014720014) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178789) (lf 738667309266403340) (lf 3178789) (lf 3178789))) (node (node (lf 103915460010125) (lf 117659421818926) (lf 127556637229126) (lf 103915460010125)) (node (lf 61028197523471) (lf 900819986267308086) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090799) (lf 137999850012710) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539287) (lf 738671705970737172) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4764852231) (lf 13691805772) (lf 891795194960723990) (lf 4764852231)) (node (lf 9002857885867424645268) (lf 139654083887216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810525) (lf 1144046255204073550) (lf 1810525) (lf 1810525)) (node (lf 69826975162423) (lf 1098987171132375110) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 7748434236364146507923) (lf 1135001675037114412) (lf 11140464678) (lf 7748434236364146507923)) (node (lf 499757) (lf 138546787287080) (lf 499757) (lf 499757)) (node (lf 7852630117) (lf 1130494775330652172) (lf 7852630117) (lf 7852630117)) (node (lf 2089087) (lf 82472499068936) (lf 2089087) (lf 2089087))) (node (node (lf 30239724199943) (lf 1117010366271782998) (lf 1044943977549987910) (lf 30239724199943)) (node (lf 44535120453701) (lf 8855337970971087274030) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 1130533258775068692) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 14496661516) (lf 3457327) (lf 3457327))) (node (node (lf 91276186993368266130636814) (lf 138550545711156) (lf 1071984269159415912) (lf 91276186993368266130636814)) (node (lf 12396716473473078755400) (lf 9371846814931498893376) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856913457) (lf 16845832240) (lf 62129856913457) (lf 62129856913457)) (node (lf 3228003) (lf 1044916484390125588) (lf 3228003) (lf 3228003)))) (node (node (node (lf 2751537159) (lf 16644333688) (lf 7305658340891777351716) (lf 2751537159)) (node (lf 135802505322663) (lf 864786790262095912) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338135) (lf 9298276023513268551766) (lf 6510338135) (lf 6510338135)) (node (lf 140204310192311) (lf 1269840) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3691175943) (lf 1116991674574110772) (lf 1044953871946678310) (lf 3691175943)) (node (lf 12953575607) (lf 7896017206044386557996) (lf 12953575607) (lf 12953575607)) (node (lf 7047274535) (lf 1071941932861472780) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 101164197216264) (lf 3293443) (lf 3293443))) (node (node (lf 26940786663433) (lf 12885426216) (lf 16376070260) (lf 26940786663433)) (node (lf 127556839325832) (lf 9298167915131978907694) (lf 127556839325832) (lf 127556839325832)) (node (lf 130307900154029) (lf 1044920335768289302) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408193) (lf 8560027918612425900046) (lf 3408193) (lf 3408193))) (node (node (lf 62125695688749) (lf 12885590080) (lf 62125695688749) (lf 62125695688749)) (node (lf 65426780905495) (lf 8855446067257749012544) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175169768) (lf 138005219033136) (lf 16175169768) (lf 16175169768)) (node (lf 3309935) (lf 1062930883168206868) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 90119) (lf 3277173) (lf 108861583835156) (lf 90119)) (node (lf 62125695672361) (lf 138551351017536) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748119) (lf 918844280381472840) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662515) (lf 108864000450630) (lf 16443662515) (lf 16443662515))) (node (node (lf 13490004101) (lf 16913031292) (lf 101166076002340) (lf 13490004101)) (node (lf 9076626847213796245654) (lf 1008901980485435432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523604047) (lf 9298276029010826690656) (lf 8523604047) (lf 8523604047)) (node (lf 9372063017957162926262) (lf 138004548747372) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 117657878806662) (lf 1135007172595253302) (lf 129753513033766) (lf 117657878806662)) (node (lf 17114325167) (lf 864785691690139692) (lf 17114325167) (lf 17114325167)) (node (lf 6912794663) (lf 1130538755796418572) (lf 6912794663) (lf 6912794663)) (node (lf 3449251) (lf 12349145096) (lf 3449251) (lf 3449251))) (node (node (lf 57727112224777) (lf 14362001448) (lf 13288128580) (lf 57727112224777)) (node (lf 5302231115) (lf 7896071253637961613364) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091565) (lf 16845553686) (lf 139104396091565) (lf 139104396091565)) (node (lf 3547567) (lf 90169483231246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3506557) (lf 8707601875600417259542) (lf 1597587)) (node (lf 16308920467) (lf 136353133035596) (lf 16308920467) (lf 16308920467)) (node (lf 136903762043081) (lf 963882476215369804) (lf 136903762043081) (lf 136903762043081)) (node (lf 112434528969722038816768052) (lf 10402529348) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 11610988683) (lf 13086867496) (lf 891802890871013412) (lf 11610988683)) (node (lf 516139) (lf 105558753935400) (lf 516139) (lf 516139)) (node (lf 942181) (lf 137997836484616) (lf 942181) (lf 942181)) (node (lf 136905641107641) (lf 1130534364192292972) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1843393) (lf 112163272949836) (lf 108857020432432) (lf 1843393)) (node (lf 1630403) (lf 963864884029276204) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820872) (lf 1130512367651176462) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375385) (lf 78074720927756) (lf 3375385) (lf 3375385))) (node (node (lf 59926403964941) (lf 131952938975276) (lf 1062958370958999622) (lf 59926403964941)) (node (lf 129757137707210) (lf 1116991671688134708) (lf 129757137707210) (lf 129757137707210)) (node (lf 62129856700463) (lf 11007123492) (lf 62129856700463) (lf 62129856700463)) (node (lf 3178833) (lf 14496677902) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 12080930868) (lf 101165136642070) (lf 10000375941)) (node (lf 134702859493557) (lf 123159664394326) (lf 134702859493557) (lf 134702859493557)) (node (lf 1810587) (lf 131948912214094) (lf 1810587) (lf 1810587)) (node (lf 2023543) (lf 2056260) (lf 2023543) (lf 2023543))) (node (node (lf 95667109314694) (lf 918841537910636588) (lf 14496858148) (lf 95667109314694)) (node (lf 2056363) (lf 1135019264605519912) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 1130537656016338952) (lf 1925315) (lf 1925315)) (node (lf 2072701) (lf 6051198663690790535176) (lf 2072701) (lf 2072701))) (node (node (lf 99517413499013) (lf 138551552344142) (lf 15972810800) (lf 99517413499013)) (node (lf 98531217821735768159698950) (lf 819750794927980590) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621465800) (lf 747682760227078164) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3162407) (lf 101164465389580) (lf 3162407) (lf 3162407))) (node (node (lf 1062944631225090188) (lf 139649654702126) (lf 1769552) (lf 1062944631225090188)) (node (lf 62127843434573) (lf 8855355989767643299894) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773452463) (lf 1062940781927301158) (lf 140203773452463) (lf 140203773452463)) (node (lf 3539291) (lf 8560027921910960783380) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10134560903) (lf 1335380) (lf 10066984982) (lf 10134560903)) (node (lf 11437512780695877238806) (lf 819749693805658152) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820749) (lf 1144031961552699476) (lf 6241820749) (lf 6241820749)) (node (lf 136905775538359) (lf 16845946950) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 696341) (lf 918829992434565166) (lf 1062950678270148646) (lf 696341)) (node (lf 16980123837) (lf 1117024657037197352) (lf 16980123837) (lf 16980123837)) (node (lf 6778560549) (lf 85221546950668) (lf 6778560549) (lf 6778560549)) (node (lf 115457101795695841518534718) (lf 7305658325498614562824) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100617059360903) (lf 1117015865977405536) (lf 129754720993360) (lf 100617059360903)) (node (lf 57729259986953) (lf 95663149400110) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930637) (lf 16845537300) (lf 68727060930637) (lf 68727060930637)) (node (lf 3309875) (lf 828743704826249230) (lf 3309875) (lf 3309875))) (node (node (lf 131404458746023) (lf 12214452278) (lf 130857453863016) (lf 131404458746023)) (node (lf 16309182611) (lf 105558754050112) (lf 16309182611) (lf 16309182611)) (node (lf 62129454063665) (lf 10402529328) (lf 62129454063665) (lf 62129454063665)) (node (lf 3211625) (lf 891813891221798932) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 9932767252) (lf 1138821)) (node (lf 11216124826914795126824) (lf 13422461000) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 119311441649815) (lf 1080973869248528456) (lf 119311441649815) (lf 119311441649815)) (node (lf 9224480056519836713138) (lf 14497022107) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 94568939094056) (lf 1044925280483147812) (lf 11476770955)) (node (lf 136901614297269) (lf 98961684070440) (lf 136901614297269) (lf 136901614297269)) (node (lf 1843297) (lf 10402881584) (lf 1843297) (lf 1843297)) (node (lf 206716307161204) (lf 138005219836022) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1543675913) (lf 1135014321366990912) (lf 12348686384) (lf 1543675913)) (node (lf 175926223028284) (lf 9298023798844391161900) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257831) (lf 698140415144149006) (lf 15638257831) (lf 15638257831)) (node (lf 3383707) (lf 891787498379329544) (lf 3383707) (lf 3383707))) (node (node (lf 1400875) (lf 16912449576) (lf 130849266335812) (lf 1400875)) (node (lf 15772246155) (lf 7527172400960118521908) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 137999715532836) (lf 130307497500845) (lf 130307497500845)) (node (lf 3260741) (lf 78070694674446) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 3408255) (lf 7305658333195195957270) (lf 1409359877)) (node (lf 64324987297813) (lf 14362001486) (lf 64324987297813) (lf 64324987297813)) (node (lf 136354006221000) (lf 8855401037858544992332) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905641320629) (lf 127553751547972) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13758734477) (lf 131948911853603) (lf 1071946878650187812) (lf 13758734477)) (node (lf 1548467) (lf 109956800512040) (lf 1548467) (lf 1548467)) (node (lf 942187) (lf 137997836648456) (lf 942187) (lf 942187)) (node (lf 1121531563521802424) (lf 1099009161364930670) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 319523) (lf 1080976073842098252) (lf 14496170032) (lf 319523)) (node (lf 97926681115943860034904130) (lf 1144008871808499756) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 108807751488355205353373736) (lf 1044920335231418382) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522841) (lf 81373255860236) (lf 3522841) (lf 3522841))) (node (node (lf 59926403915789) (lf 98967723868206) (lf 13288210502) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 9298122882434240004148) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826438291535) (lf 101166211096614) (lf 69826438291535) (lf 69826438291535)) (node (lf 3342673) (lf 675621311187435540) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 12886237248) (lf 1062950677196406806) (lf 1105927)) (node (lf 103915996881045) (lf 139652339056726) (lf 103915996881045) (lf 103915996881045)) (node (lf 1826971) (lf 1080981565829988430) (lf 1826971) (lf 1826971)) (node (lf 69827109511271) (lf 138003206422598) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1155209) (lf 107213927120940) (lf 129753378816036) (lf 1155209)) (node (lf 4362575925) (lf 131948912164904) (lf 4362575925) (lf 4362575925)) (node (lf 1597603) (lf 698136016963354636) (lf 1597603) (lf 1597603)) (node (lf 114852565098911132447113276) (lf 666607516205088776) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1026919682631049378) (lf 131954482479188) (lf 14497022020) (lf 1026919682631049378)) (node (lf 127008023044231) (lf 864786791201767470) (lf 127008023044231) (lf 127008023044231)) (node (lf 109412288176133265261412394) (lf 85222083821588) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3326247) (lf 101164465651724) (lf 3326247) (lf 3326247))) (node (node (lf 26941189316623) (lf 112162266251316) (lf 1108013059601662032) (lf 26941189316623)) (node (lf 62127843418185) (lf 1008906378532257846) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374702) (lf 1098969578946330662) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3440993) (lf 972868788909555732) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 127553416003606) (lf 11208351879)) (node (lf 105015777091751) (lf 94563637493800) (lf 105015777091751) (lf 105015777091751)) (node (lf 761933) (lf 1144037459110920276) (lf 761933) (lf 761933)) (node (lf 136905775440087) (lf 138004279394384) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10000416900) (lf 1135002774548742190) (lf 11140628518) (lf 10000416900)) (node (lf 1564735) (lf 7527055302971760164908) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 85221547048972) (lf 16443613413) (lf 16443613413)) (node (lf 1148555360443547838) (lf 91268592222216) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1035927981531652258) (lf 1135043456478969976) (lf 129756869099628) (lf 1035927981531652258)) (node (lf 57729796874249) (lf 1116988373153202222) (lf 57729796874249) (lf 57729796874249)) (node (lf 110016824881924623630630988) (lf 85222217875478) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359031) (lf 82472901722126) (lf 3359031) (lf 3359031))) (node (node (lf 1071961176664260774) (lf 131953610063926) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544200348022960848916) (lf 1144019866924728384) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13577312605488242360368) (lf 138004279394352) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 3359083) (lf 1071957876316946452) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 129752305074196) (lf 1138823)) (node (lf 3691421747) (lf 136352864600136) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 1135017065582329928) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329415253) (lf 138004548485228) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7453250302387237781643) (lf 100066497314856) (lf 101166076166180) (lf 7453250302387237781643)) (node (lf 1116998273120780468) (lf 1135006070465789992) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1585320401457348688) (lf 698136016694919176) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775554793) (lf 1071984265065775208) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 18790645768) (lf 109964249694280) (lf 130854232637488) (lf 18790645768)) (node (lf 12953575609) (lf 900814489111822380) (lf 12953575609) (lf 12953575609)) (node (lf 16577781959) (lf 1130494775464869902) (lf 16577781959) (lf 16577781959)) (node (lf 3293449) (lf 9127460872) (lf 3293449) (lf 3293449))) (node (node (lf 11611234443) (lf 100067101294636) (lf 127557845188676) (lf 11611234443)) (node (lf 42336231399437) (lf 8855355988668131672116) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855504637150434525356) (lf 891802896575283236) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3211591) (lf 101164599869454) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 1335363) (lf 8781397859094644441110) (lf 2483134469)) (node (lf 11363716799950764670996) (lf 16912449614) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 761939) (lf 8855446073854818779212) (lf 761939) (lf 761939)) (node (lf 136905641205941) (lf 130852286480452) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 43433863536651) (lf 138551552344104) (lf 8560181053094384680996) (lf 43433863536651)) (node (lf 1564851) (lf 1135017065582231592) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 137997836746760) (lf 1990885) (lf 1990885)) (node (lf 1024123) (lf 16846274670) (lf 1024123) (lf 1024123))) (node (node (lf 1368227) (lf 1144026466477916236) (lf 655408) (lf 1368227)) (node (lf 97926681115943859833552900) (lf 9150593961442522431532) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803301) (lf 1071941932995690510) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473693) (lf 6125057699778824273932) (lf 3473693) (lf 3473693))) (node (node (lf 90673421238057828838834188) (lf 112161863598126) (lf 14497136710) (lf 90673421238057828838834188)) (node (lf 44535523106831) (lf 7527136373262611120182) (lf 44535523106831) (lf 44535523106831)) (node (lf 110621361578709332567638062) (lf 891803996086911014) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3539285) (lf 972859992816402452) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4764803079) (lf 13423370312) (lf 82468741349398) (lf 4764803079)) (node (lf 9002857885867424759956) (lf 139653010145376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2056395) (lf 1144037459110920270) (lf 2056395) (lf 2056395)) (node (lf 69826975260759) (lf 1130533262130511942) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10134659219) (lf 1080971124496269356) (lf 118758396264486) (lf 10134659219)) (node (lf 4094074925) (lf 117653516222504) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 698140415009931276) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054572732) (lf 6124994647185017716744) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1368103) (lf 138551552344148) (lf 135252279214148) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9371810776238875213870) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 118757658886164) (lf 16040943819) (lf 16040943819)) (node (lf 3391789) (lf 9395798028) (lf 3391789) (lf 3391789))) (node (node (lf 61026049810471) (lf 123157382692916) (lf 15972810832) (lf 61026049810471)) (node (lf 12396716465226540220488) (lf 9371954895824997842998) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856946257) (lf 11141341222) (lf 62129856946257) (lf 62129856946257)) (node (lf 3539297) (lf 891794094777827348) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 747687701318516772) (lf 13356032135)) (node (lf 135802102669479) (lf 1135001672419213352) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353229) (lf 1144052852273938516) (lf 16980353229) (lf 16980353229)) (node (lf 140204310421687) (lf 134150821412944) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1237015) (lf 963869287243235380) (lf 1044926379995037734) (lf 1237015)) (node (lf 4228309039) (lf 9371729710346070769708) (lf 4228309039) (lf 4228309039)) (node (lf 7449944167) (lf 1130531059214909452) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 9127198728) (lf 3187075) (lf 3187075))) (node (node (lf 26940786663461) (lf 11677319208) (lf 15570763880) (lf 26940786663461)) (node (lf 128107668906121) (lf 1144009971320127534) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873069) (lf 891797948437413910) (lf 132507057873069) (lf 132507057873069)) (node (lf 3473723) (lf 738668408778031118) (lf 3473723) (lf 3473723))) (node (node (lf 8781505959233624260750) (lf 109964048269376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 1135012667535818816) (lf 1761367) (lf 1761367)) (node (lf 132507124990184) (lf 138004682096688) (lf 132507124990184) (lf 132507124990184)) (node (lf 3342701) (lf 81369229721620) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 828752501456273430) (lf 1204363)) (node (lf 12148170899) (lf 13690896460) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061472918) (lf 963882476215320652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305913909) (lf 135252279517302) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3020005381) (lf 109964249595944) (lf 1062950678135930916) (lf 3020005381)) (node (lf 516157) (lf 963870381587218472) (lf 516157) (lf 516157)) (node (lf 15101305049) (lf 1130493675550572552) (lf 15101305049) (lf 15101305049)) (node (lf 136905775456441) (lf 1108013062084804712) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 156136825323532) (lf 112161125417036) (lf 5369266224) (lf 156136825323532)) (node (lf 565315) (lf 8265060173910305767468) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 138001058480142) (lf 1908841) (lf 1908841)) (node (lf 3162383) (lf 129751499767816) (lf 3162383) (lf 3162383))) (node (node (lf 8633859947400709554314) (lf 11543363628) (lf 15838576708) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 1116991671688085556) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 1062939682415673380) (lf 1957999) (lf 1957999)) (node (lf 3391821) (lf 972886380693209102) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630814725) (lf 11544059948) (lf 118757322522646) (lf 4630814725)) (node (lf 134702322573477) (lf 16107044948) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827037) (lf 9298239989218691383372) (lf 1827037) (lf 1827037)) (node (lf 1135043461982863540) (lf 135250333057092) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9961593105863866925062) (lf 810742501865848876) (lf 1044953871812460580) (lf 9961593105863866925062)) (node (lf 1466539) (lf 963882476215304232) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 1130531058946473992) (lf 1990887) (lf 1990887)) (node (lf 2072827) (lf 16510050422) (lf 2072827) (lf 2072827))) (node (node (lf 29140078370853) (lf 123158389325902) (lf 1769520) (lf 29140078370853)) (node (lf 98531217821735768226848834) (lf 7379508373079091216430) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9150666052579048063176) (lf 1130538755930636302) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3195173) (lf 7305649320498383061004) (lf 3195173) (lf 3195173))) (node (node (lf 130304812884133) (lf 123156980039726) (lf 129755660517446) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 8855337975369133785142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735783) (lf 118758397141030) (lf 140203907735783) (lf 140203907735783)) (node (lf 3359067) (lf 828752501322055700) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2617434119) (lf 1335374) (lf 8560181045397803286550) (lf 2617434119)) (node (lf 1499191) (lf 138555109113976) (lf 1499191) (lf 1499191)) (node (lf 6510321749) (lf 1135043453861691470) (lf 6510321749) (lf 6510321749)) (node (lf 69826975031351) (lf 1130537660177088582) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1220629) (lf 1135014320024813612) (lf 101166210383910) (lf 1220629)) (node (lf 8389107757) (lf 139646433132584) (lf 8389107757) (lf 8389107757)) (node (lf 7315693637) (lf 85221546786828) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544902529118) (lf 828752500516749320) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 56628540203047) (lf 1117010368419266646) (lf 1071965575314260038) (lf 56628540203047)) (node (lf 57729259987013) (lf 9298059828740921819182) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930667) (lf 1071941933398343700) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178801) (lf 127552744914956) (lf 3178801) (lf 3178801))) (node (node (lf 91277957943850287122169894) (lf 139650057355316) (lf 1108013066178445416) (lf 91277957943850287122169894)) (node (lf 1728595) (lf 918839882334961728) (lf 1728595) (lf 1728595)) (node (lf 62129856716849) (lf 10402431024) (lf 62129856716849) (lf 62129856716849)) (node (lf 3260771) (lf 1062930883168043028) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2751537157) (lf 16644595832) (lf 972868789983297572) (lf 2751537157)) (node (lf 135801968320663) (lf 900815587817930792) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338127) (lf 9372081014206750490710) (lf 6510338127) (lf 6510338127)) (node (lf 9372063017957968363734) (lf 1007696) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5838921751) (lf 1135006073083625524) (lf 1071975469710950438) (lf 5838921751)) (node (lf 12953575599) (lf 9371756731943835041836) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 1130534357749841932) (lf 7449927751) (lf 7449927751)) (node (lf 3318163) (lf 118759604944904) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128487) (lf 13422362664) (lf 108857020432452) (lf 57727649128487)) (node (lf 1044953874296258696) (lf 9371954891426951331886) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091621) (lf 1130531059885998102) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440961) (lf 8707601871202370748430) (lf 3440961) (lf 3440961))) (node (node (lf 35737416622121) (lf 117660629778496) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248672326) (lf 9150666030031676768320) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986913395) (lf 1269808) (lf 7986913395) (lf 7986913395)) (node (lf 3408241) (lf 9932668948) (lf 3408241) (lf 3408241)))))))
set_option maxRecDepth 524288 in
private def p33968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb940e146f980c604bc190808b039e4c2c37c881b269f1c8405d534d86864d2e05f87230f314d2625a85cca59b142c2a04747a59a1d1a9a3c4eb0a8909e6208827902114d162a68570a6071434193837126054d0e26084c300514d061908261262a4cb498ed31d0f35181e33184d084fb181c165427b84f609f4165533f8be24ce23edc81b0fb612c23c8c13702e51bfe37f879090172064405533d84ee05ca99dc31f00660cd299cc5510b994cde2f885090b994cd62f8926aa66717c42e652d9833a0b2a3c5d2d90f154cc6097850504c2058a997c50d064e0dc41aa532d825e141c0b1532b8a1e4a2a994c8210f9a124a993c1cf02c14c960e680c6a6471e6c98e8160a643003400c80eea63f491c3cb531d8f921d3298cc79b2632149a98dc44b074d102e26285d2880f102c203845aa6331f243f55317a56e1f9220fc1d102c1107620e8449083d49a603b9268a5fb098497e53158a060ff41a253138f921c5a988c06701110a2628b806b06ad0a1e14382b705114c3e27586a30a894c3627586a50a894c2e02c808b00154bf609792fca61304bc0e78161260f02ec982c74b0e4720343915303881e0d5a980c011001a041297fc00d020d4bf627e805f02c54bee301869b0d090d46193835084bb01c41aa425984ba0abc12c524580ee4912942c40d06a10436222843f060a1bba084c10d00320422322c66d250918fe09a80490299167632284b70c7d16662ce84b50b311d66401875897ef186c30f8bf684e713ec295426d84e609b416547ed8ef21fb20a0c12d006e06bc0a052f981ae03ca97bc5510b351a1e30186408d071a0c25f8686a5eb04dc0bac51902e94bce17f9260a5e320c43b8c8130ee14bbe13c8418900b206c40252ed8272065c014479580ae1e52975c01b09a14ba6283834386420d0a973c32100c60d12403c7fb100d4b9610e82caa5c70acc16281c2a5c304dc28a84d0a5bf174438852c786ca4b1a96ec51500d205c296dc0830e7f1cfc96cc81b0e254b5e3f48763901a1d8a96ac52925a70584968c5d10fc91eb63e487aca59b20643af52c7a58e4b3404152cfa56e1e9a3cac3210686020c3ca92cd90321c42415c82b105a1ec2965c19503d91ed640987b4a4031adc90052c989a21b0c304845aa58f0c8409787470f2a058c32a8344a58b04b401b84db02894b0e2848540a583002c39e88190de9207e179830c8e0b207c38292bf8f9a125295ec2d3061d2046411868f0e0f1c1c4084333863e0cca95dc037007e3cb219fc321067d4ae639e92b790321e5295ac44708b20ea2959c12d02814ac6210842ea5531b0c95452af863e13641b48332a55b1c743a052ab8b9a065416552a98c0a116a953c0d701dd4a96360848d0cfa1bba951c53d0bf949ee179927aa5430b7c2b686cc8f071f4c3ea8782a53f11b42b39200a53b1b0418086f08db311dc36c529b8d7e1b5c36c860309de1342078c0f1002203d294cc135008a13cc12581528df7002c37d86f8a52f155c1c852958d82198c37784490c1d4a4e24b86e5252347f43e5472b90261caa947c3070de54a362768542a51704dc13a8172a513177427b852ca50f136c0a05285860a1bb2941c50f02e54a062758540a4ff0894165527d843a0a0a93dc2d506211bce36086f2901306540e146ff8dfe202293ccd391a6e116a93bc7c90f2149d640d873ea4e708ac14b52718a1a49ba3a2c04b04a203ca381c7030e89025e08d809686a70c9c1a9526f864e0d52936c5130a3607ba1bfc13706fd49a6193926886ff05cc287851b06fd1b2635b86c8a4d715442e452698a360d52933c51902e5499606b81048f4b1e9441687caa4c7131431e5261832a07ca1acc32706b1497e9208496a4bb0c9c28d8358a4b704dc28d8174a4b316241d55257832a161c0e452558f1a1c76406871ca4a720b43d247f3901a1fca928c6030c75493e23983a8a49b11d4925c2eb24931afc36c524790361e2a922c51b02e50026004800109be15c419987f3101a1e323dcc82d0f71490e39987cc8eaf20843ab5241a3fe1f323ddc7d50f7548fe3c887c90e8548f623b83aea4770b9491252398ed6204c39a46ed8d821bb291bc78b10361f9a91ac61b05b61b2a919c5510b2948c63b58813104515260ca81ee8a8f151c2598548a45f12fc26285c8a45b12cc25a85c8a4571c2c41348018132157491247098e122002906c2dd241948a635c84870b461b7a910c2d92441489e09c813b059548960ca81c8a3eb1ae42d191f4a4471afc17685910db517be29185ee8fb31adc3ec52218d6e11c430d86caa43f4814187521d8efa1cce4108732a4374814186521985d2070a90bc77d0ed320843b4521586520cac22d521387c21002908c2392411483e193851300ea0d52906c4710ad21b32905c21d2413065417482caa40f11c40905205a3fe1df2387c70f0f7210025a1c2f305e22d0a3ecc4710d951e1639e85d190321d1a2e7c5cf097a1742386c70d0f091bde37b87d909611d76401875c8eb720b43ad520381ae00a2900c5ed0d9a1ffc8ffc821103d47f6416882aa3f702640e451f9855e0a0a8fbc2e9038947d617a84870dca47ce18891f1905620b43bd473988fe28d2385c70b0e710c561e5847f092d0c4e18a829f062547be23291ed85a6048224dc38b074d126624d8435093147ae2ad82c508b5) (ReplayFast.packedGroup 6 0x20b4991850f011205c402081cd277e01649e486a90862151c2a2848f0baa13a485d835d076e3cf4856808b073a1c92991d1eb00d220b496ad2d5217947ae90693a7217a4ed499180cf2052016485d835d076e4e443548431024e0a6c12f8f3d2112022c83d8507039e47aa9c8d0bd276a4f22392c725017d4dde1cd90a6a6474ed490693a7217a4c8c02c93cf27a24e449e980cf279a4ddc9d1808b039e05fc1db80bf0e461e641a383fd21961a8421753d3a7a242f49d3932300b2033c9e6937701164eac94f53d189fa141c85b53cfa0fa0d8c84053cd9e860d8c79f529f839e4a7a9e5c0690111483690690bca58f142c34f85448e4b0f6439287aea04b406c02d9023204a40740bf92c6a79342641ae9096a6bb142c34b935ca78f088c06e53c5a13a41e40bf9086a7870fac60453c189460cca9dfd02306ba40829dec03909f64c2498f834483cf00e498484fb03cd4eee79890252046408427d83b700ba00e40f39308a7731eac3c6520da41a01ac41090a906d242fa297c20923e914b629784a30a594ede2f38ab2a76b01ac1a953b380d620826cccd971b32116a991d02506c6408a7b8d3891ee24c8c95d85070f321e743d5874f07ae08040b253b187360cca9d7c7210e46491c3cc93ad8666128c1a153ab876e42ea9d4cf7906ba3dda9d3d3110022019c08353a580ba4e3c3cc8723017a030404581cf1e714e8e85b907d02fe422a9d0cf37073641ea9cfd23727254b469689392a73b425c1cd8f3aa5ab4b5485b8369214d206627e808b10314e6e9c984d9007a1f9c9238334a7334d0495d539789f60d0a9cac05b039e13f40b0539389b214a29c8d09d06c642629bbd08b06c6423a9b2cf7d06d23dda9a8c4fb0bce0d0c9a0d2cf07b54c9e0938430a6474aec98ad31d25d147e68fc831aa6130e6c95753058d66180c35852d586c60d7485552c78a0e073c943d28725754a869c78507039e4a1a7c0c3b7076a3e0294fc0bf260a0582944c5db03b60ee45b652878f3a1d3c0b052358a2a05c2906d0b506ba42a28f5d35102c920b628d8356904314341ab45058a0a4b1a40dc4650929206602d930890271adc94f480d89fa4b52401c4fd25111fee27f93228fdf1b148f547e380a24dda3f0c5d926c91f7e02a93268fbb018c9a047d586424c523e9c12d250d1f2635b92a08d9f1adc3674145825a05120a1c12d02850cbe18f832e86630c7c1984337863e0cda0b2c12f02c90d16190834482c304bc0b046e18d721b82373c6b90dcd1b8e35c86e28dbf1ae436f47c78d6e48323c3c6b724691b2e35b86ca86830c841a0434786420d1a366c6b70d991b9635c86e48e771e1c39d472f8f0e1cba3bac7d50ee91de63ea87d28e5b1f5439647018ef21c02392c7790e491c663bc87188dfb1f2437e479b8f921e6a3d1c8030f451d4640187508ed7204c3b5476790421d9a3b2c8210ec91e7e410879e8a9f20b42a74777905a1dda3b7c82d0edd1bd63fd86f48f5720343d5471b90361c6a005c8190015153e3f7854e89631f8c25847c58fc212c23e1c7df09611f063ee84b0887b1f1c21e47bf8f8610f23bbc7bf08791dd63e2843c8ecf1f0421e42ab8eee0aaa3b2c7750555086e3b3821a8deb1d9410d400b8dea002a37ec6fd00151c06380800aa71f141c03183b706854d5e2898350a65b01749ab52e980c64cb212ec32704b94b7609b92dc828313840a052bb80c64ba201dc03b25754a5e19492968db31afc36c538d8a1e4a3206ec11901b9183e361860e833f04e40cf46eb8d821baa377c6c10ddd1bc636086f082e304dc0b8416f826e05ba1c8c3290721055609a815482a704d40a9414f826a053a0a8c13502a105b609b816c8ab71b142ad46d78d7e1b5a36ac6bf0da91b4e35f86d286af0c9c1ab4229827608a21f4c32b07d1053609a814c8db71afc36d47d985c21f62933c07324cd4cae039932aa7170c14952525b80ee496a911c47724454e2602e80631ee14e1e15f82b90505072e38f8788838f071c15881caa70b01ac93752d582fe4b529c1c06b2703144c937428986e60c9c2068288a41715442c941e7a63e0d0a0f2c303241505ce034813725ba14540f281e702e54b4e034933c8e9f1de43a7417382e609ae13582caa51305fc097928903a24b4a96ac12f03a2177496a537fa5a214a2933c13704fe499a98bd3170a514df613b86a10535091609b82770a3205ba07ac24501e94cf609b933ca50b145c94247b390421eca9bdd21d06154de628c827725f50cd618f833482c704bc0b15323825e4d5c0ed932282eb01cc09b827f02e9491609b9244883f04bc20f524584ea49129bbc4fd264d4dd60388358a6e7136427b85dd0a514ca699487b2a67b146499e53718fd61c5e3e4871701054dbe03b925ca6db48dc13947ed8e321fb4294536b8fda1c629b4c74f09621de43f1530380ea4c0a1aac50d064e0d6c1aa529389024a4a3f8c81b0fe14d9e27183eb0c4d1c7e40c871e8ff320343fc5365835a137c1cf93448e8f1d1c1075363808602223b9c82d0ee60aaa37cc0d5006a1be29b0c2e904b54c9e097817d264d4d7e041850706421c6438b87790f921e743a6834501fe4cb29aec6030cfd4d6e1de934b26ad4d6627485510be2165a9abc4ff077a0d0a9aac3270a1a0dd41aa5353826e49129a8d305017d4a0e09b9282a617)) (q (ReplayFast.packedGroup 6 0x3c23aac0e515191c5e1f5932283b31c5c3a6417380de05ca0eac4db006213f402887130e2249d42e887d302861f8c1d88163042e0b5c0ea81d90ee61d540da40c1a4ea03029d0c4ed25854c7e98f92baa73f1d341ad87168e7f1cfc0a152a180964a82060c0c102854e7602480d0a72300340a9528b80e64a2a9bbc04b09e609440a94415882a0d629b6c4db211d4d96201929781224a5a9aac763041d4d2e27d836700624c6626d8408a62f131425a86409e83136c27b85dd1e82423a984c02d25bb014404147ed805a13dc2ed84098fda020a201c4090806116a96bc39306654b4612480eca12313dc2ed83b521211efe19a833308ce0f841d187a30f7d107e280841ea54313b42dcc24902a516de2db84ab0b714a7e03a9270a50f0e4c92ac4e70665483627393b0a16313fc01690b0a1970e2c2ad50c9843a0a12862c33521871e4c38c8082a183020c85cd2df02c142d627f90b1876a1e52857c50d0d5242b61b88544a1531aa42a050a38a3605c284ec5e706c614a2849c5450a1217e2848d3170685423e01b81a92565422e1bb8045262142262798152a107083c96b852ca10310fc20d507d896649ba83dc04501113f0617492249f0702bc1d54f7d82fe073c53f4f4389da05427a0d2750fce14a279cc3b726a13cde28784ed1e4b1e440b8815303ca05426cac2b90391206603593548e4701140a641e789fa079a1d8c4fd030205821d5c3ab08860ec2254c50700c607441da9286831b13649b6872c82e707a491a40f5a73e1cb2060c22b01e102f631684d081773e1c05e80c100d2033c2878171039a02ec1bb835b217a03d41db805d21523d04045839b0072063207ac0c101760dd485d40c1817a02ec1ad90bd01820edc02e8fc125a6033c07a90cb1e86140c04583430f321c8c05f81cd25ba43240e9908e81eb42f406083b700ba02ec1ad84fb06864adc3f287990ff21eac39187971f8202f406783391efa3e0c9dd8f3907b6123c40c80f50a4e1a2c21640f589f6033c1db84a50952136479b8d951b263c948578173008603d279cc0cf1e713e0e85e83b700ba0d6c27d83430f321c8c067908d1e82022c7c280bf2182073496e4f398bce3e0c79c92dd0116073405f502385fa0c6a810c03907363f0a80dc4950ece1f327e1c3d70f521e9c92392b727593f0685e80bb06b60304866805d076e13ec1a187990f563f041eb80cf27393f062f390869f0b017499681d326953e0e2f385db21213e0628c8170818302ec06083732175030606090b49eff06742684f7d84ea04227bdd31906853cde0e985b4886312f42c940c1817a01a492e408f811e067a05ecf87210a02ec1ad80bd217a4e3c3cc872300ba0edc84a81cf018102f605d835b217a10c483b907d06ea01ac05e9081019e41ec2f393a11e6e0f5c7bcd3b90e593dde26f808b007206b40529255066510c685e80bb2176016c1b98375019e3d0485f908d0862022c27e817f253d3dd624781289ee348b49614f6b8a1213a42f885409e7b13a42a04f25a48e01741908fc11e7a03540458f250df510c685a806b08613d8e1cc92ae9e7f13ac28586970a813cc618282ca9e4b1cb401a8fc0982711d43694bd989aa178498c4b158e6647ba44dc4d50bc2149a390c51306b110c61dc83590a26430219bc05b2541079e9ca85e725a1072e23983a6817b0ee41ac8513210502ee85e93a7215a02f4034882d01763dac7bc8061011200ac02080431eee3c947b1839b03963df42878c13261e3dd47c192d309c60fac7c28337263e1f520e5c061277a0ff47c2933d1ee902ee05e8069105a42f49d590bd274e42b405e8069105a02ec044802b0082143c0b881cd03ce010c556889b0e42304c98781cb0d52151421884e9024e071c58a820517b1072e02c81cd217a425c79d939d1f7e428c04583eb017e072c1984c138a1e42a484d92d3261a3f1486290c307fa0fac609472180b2422479c8fbd211a022c1cd930f017e1c84849489b80b2429c79f8fc32132022c9bb930d017e42e4390c72107d6138c923833683cf408c8108f31076e0174045839b031b4ebc05f40bb817a01a441690ad274e42f40c68059011200ac020804301760edc40c81e711363dc48664f73a59e0f5a7b8c4fb0bce0d0c3cc92b70f561f941ed848f08621a2c353852709ae1364858489ba15242fc27d83430f2e491c3968f4083cf427479d81e7212d2066847908903ce3ce205dc059216e429c79f8fc3063e1cb41cd808b01aa1e243c6871f00161c7444d80a5017607e4845472d80724c220c6c069105a022402093ba817b42b485e8819276602f47bc8f730e5a3e040678f25031a3dd47bd86a90a8e10c42f8849f1efe071c1d881ad16251d4e18d82af05011cb605e8f7310324ecc7bc93a71ed642b485e80cf1e4a06347b8825f204906361cd8f76817b206428f90ad274e01ec85e920d06420edc02e936520362ab40678f37011606343a9872d017a1c84391879906860d0425680fb0df600d408b5365a41a42f41db90ad019e4e92991c4e30669483640c93b32175409650880ff13c520667c390ad274e42f49da80cf204a0edc85b907d21163cfc9d18818a04b409402c8aad27464e948408f3709f6022c1a187990e4602f2812d023076e40928f5c1cf02c142b685690bd26ca4ecc9d450ada41a4e9c85e91eb00d2) (ReplayFast.packedGroup 6 0x1fb4a62854d2952176427081410e821fcc2b8839d0ec6532408d80c71a512c8e3fb82b3058a07243f694c5295233646498183164552fe669810f19ad2c8e15982c50392046ca5f8a648fef0acc16281c9264a1fb4a6294a90fee3364591818502ee33d4a538cda964713842ec854d0056532c95947f7888e116499283af05660b140e487ed298a17642a694a90fee2c8c270814129971d043f994af0ae153260e9820e9647531c6c947f78fee364c1cf8aef03a22c8c6c447f7830a05dc3fb839f1c5e529c6d947f782ee138402185d90a9a00ac2b887f70e062c8c0a280e51a8d5316a5494c4a98f0e7c53554c599fa116422383ad1ce60e744ce54c3818e49e2a60c39f13391fb699282b3058a072422c8447008a0ebc3f68e3719fa330c1cf81ad29812be60728af8a98329ac0be81891b963a5ca53c50f02e11fb62238459075e4c9402282b3058a07242a685d90fda324ca608cdb02e213d42878cf50312529aa60c17d29811fb608d81ad0fda0e7c5778b23018e52f2591caef089e0aec0b885190de62c8c2d88b188fdb06b465694c31b6605c428d850f1c4638bc02b836709aa06243f68e26a98707440be8a64a983046c0e8850100aa05843a587f90b6a031c66783b919dd52fe0e980c7199d52a66cf94a919f1367e0d481ad1b3d52f6a5e81d3039e372aa5ec459089e111c22a8d1503a249e2a5dc11b018d4c9615982c50392116422393251be2337ca5d83af1b1a06bc462839d1bcd52ee15982c5039252d2a5ccdb3039e3482a5ac119023652d2a5bccdb02ee05fc66c8f4319e952ae0bb90bca64b4c9415982c50392046408d94ab035606b4a5a8cd8a183046c06381cd218152d60a88135097200a2a55c2b3058a0724a5548c58232046c46288c7005152ae08c811b108252aaa59d4b302ee060c65054b39b1205f464e54b1a96206140bf8d88a96336740bb8dc2a95720fc014532585660b140e494ab0232046c67c8dc7264a00a409a8d9f035205dc447532585660b140e494ab1b8e33e408d83271c66395401c850700c652c46cf81a909ce05dc95993250e7952c625c8150a64b17448f58161264a34caa55c4590232111c08d8137005212e41d794ab19f252c40a88d9ea96338cc0d488c7073639c2a55c44708b20ebca55844708b20ebc0d588c7295f52b4673839919dd52ae25c94ab035a231ca56c39f073a389aa55c15119b152a60d58cd8a94f339c022804b1926334c1b6939b07d634042798ce3294b092c0a754a38146048aa50c5c124dd15d62ba858109a1527e1958327083152761e284610146048c3d19496a93711949f4548384a2520aa4cc329074d525e23083a2a92b15fc2b984d0a92718c431c84d0a92312049eb929109292fee23e848117f5523e25f84b30c8152361c1837b0a1a0d629ebc2f927ad522e9218494a317490c24b4f15a3163c541b091a4a9130d741b58efaa90f154c1c8548587c20fc2a3ec2d103f651f2a41c4f302a95206183947f8cd607d624686ee83e307d415c81f08f93118492f87c8a8fb06440da547b8b0a0e9aa3cc3e10eed51de2e19470a8eb4e1c0f75473891651c618386f0a8df11d4924546d8b3e055c17f81eea8d714640b7546988c61e1aa33c3e501b951961739248a8c7110420d546180de05b2a2fc52323cd5106a208822a8bb148c34a545b85ae04fc11b545989e20542a00c0df2801515e23686cca8ab20443ec54538d1e4f7c371545180e605b2a27c4f1029d513633686ee8467085c119544b88be12429ebc48127ad51260c881fd0369511e8fe940aa88b11b43e4541d8c4250721d1c3870745510e31a86d6a8831ed41f847c58dfa1f12a1fc6770cf650f62c1943b8aee1342a04c485281150e617a86e2a817121ca05543790524f82a1ac2db0c421b2aa19c7bb080120ae1f0865107e220ac371541588ea0bb4245830524921bbc378857b28294fde17693f6a85b02aca1654318a4645b2a17c5a50dc950b60538028a857112c1d6521ba4361b2aa14c30d284f4814366542585da508e23a86d6a8430e1c1d0541f8a461a4aa0ec2db24621b2a9fbc47527ed506e28a816ea833170c18381ef282f01bc0f954158a224a6aa09d1fd0dc950460b3940f818a07b23dbc73b0f6d50363868816a817168c37254098ca21b8aa03c1c3280b13c40a9540385c211c42ae86cca803184412b53ff82b209929fec38707814fee06f8258a7f301bc01453f78b0e49229fac77909214fce2c480af03914fc6126859ca4cb01d493253ef85f626d29f6d2a90c814fae2d886e4a7d303940905231a46208d29f3c2bf03894f9623486190d954f8e24393d8a7c318643ec53df8e0e20c23bac77510654f7617f81f2a7b7197c37153d985f24f5e32986e2a7ab0b5c23380a301d604929e9c50f02dd04469e481108f471e8c39b47bb8f7620ca9e8c4f3029d4f3e41187070d294f361c8845a904b20943d183a2a7931ccc39453bf80960532817c0a3134d3b9e276814e9db701d41a94ed7a05e3b6c03180611dad3b6e8178ee700be3b6a817c05300aa015c81753bd89ce423a9ddc4ed276701140a8520380da480a9d8c50702c14ebe96d908ea75b03fc974475d80624b6c9b642ab80a6020a0f0c4fd00aa0ec40b1821705ee07843ae82aaa75313f426d85e70a514e9624586eea74701c49c053238492))) (q (q (ReplayFast.packedGroup 6 0x53a4a72475d9bfe332c3ae94ad19251d7622c84470eba0ea400484f1199637fc64e81891e8215442cb81a126da4c2438a8763211e52b62f38e7ca11f423c6ff53b7839a52ea9b6c51f1cd20e0c9db4f4188b2111c3ae83a91bfe332c64e851f1e82179c9b68e2b07060e6c605536d9bfe332c3ae8f410bce540a7a0ce691ce6389c2ee94f88ebb37fc66581890eba52b4a7a936d1e8254143a194f72626179c9848e72a9eb37fc6658189217a179ca7a8da109ee03d46c954f59bfe42f46cd8ccb0eba52b40c493090e26491c3968d92a9db4e8c068475d805a062408d84fb00ae1e543ae90bd216253b264ecdff199600242ea94f5193a324aa76c3b71b42344c86080c703d23622a56c18908b2113c22384551b321d747a0805500a239646db81731a49355e711934b1b25324e01681890a3e1164223811b07520df46ab8e231c4e13ec3ca90b1076e38dc6908c932959355e0168d571c9213ec02b94ec9aaf0e6c5554c9d999600246ff94f50a3e116408c844702360c9ca7d8e692a0a366c09a80291c560ea41c1804b073632746ab550583121d747a0805500a23a246df8f771a5953ee0048dff199653d428f94fb0bf5540e1938119023604d4014804b29f2353ca80d4db29ff043c6b954fd898a166aa7cc327031253f43f3924729f21cb408794db1af553f69b9939309ea13e4a748eb0a9f71754a7b8327005a06242a8851326121c4c98992470fd6369c09a84f129f21344721872d27261c5c27c8e770c0639eaa7cc119023604d4014804b1aaa1cb46a75309805a4c24041805500a6536c6b58f771a1d53de0c481a926da1d743a0805100a61d8c10781cd29b652ec68754f58baa06246788cef29de0c9ca798cd909b600c4a7887132626491c93a87eb02864ea466d813719ce17540c4852d0d1608ac66c803109b60acc223833526e64e4c30f8cfd09ea13e4680855129ca4a6c2ce54f18106014ca7854f3831253bc1938119023604d4014804b19a6043ca78d4db19ad53be67584fb00ae339c01994eda6e24e4aa75ccd919d64d2e02b934a9f0b022c1de8f84a9d310341ac54e7830a4db29bcc40d26f153960c48d051b4a1d747a0805500a23ac46e98f771a79538e02b8344a9c3046402580eea9bf154497054dd82f63632a6dc119081e041aa6cc4d91bbd52860a381c2a687061c6ed85b91b194c9608c80ee9a13046408d9342993b039c6044b1b897a166a3f7c50f0a8900266ff8eab264a0acc16281c900121fbc223804308b20ebc68481ad1c560e7c58d80e71aad2be604580a48fdf1fbc665400985660b140e4932500121fbc6658d0908b2111c1d794a1193a010c6a781ad295e29ac0c2808715f238baa50c44708b20ebc0218045035a0e7ca6b8d451aaa1794590808714d62c4c0bb835d1a8e354c28a94a102e1535e0738b1a95f301140218af90a124c3a57cc2b30582096c57c47ef8fde3422a6ac0570236031c0f48cdb29a705f428390c08813015c2f184d503120d9c27d8408a9a30d8459154ad9c5e36cc0c494d08fdf52bc3f7508f841e0734a5d80d08fdf423c22c8447075a1fbc03d8009264a00ac15982c50392046c06894ad1cda39240c493a306b6031c0f48dbb29a3015427e90c0a95b06b4a5654c986b60dbc9d18e50a11f116422383ad0fde06b415982c5039252bc84794ad8bca17f4590508f867201ec736836706fa2c4a3f7c009264a1fbc0c184e1211e1d0438e81ad005652b40528007275e0d6c03d80d12746531e73e94c586ca3992a60ce4d06ca39a23f7c7ef1b4e06b499282b3058a072422c8447009613b41d794c1294a53140be8db31a8e373c1cf83eb16355316a578a6aa98306b46d78e0302fa531a7bbc11b192707a406347ef8fde0022591c39f1eed1fbe0b987ed80f60342004d3250026005415982c50392116422782bb088e11543f787ed03de0024591818303125304160845519b233d467184ed0a1e4cf464954c1888e116416283af05660724a5781ad13391fd63fa92770665324e26894a50c1d2c8e5918c93035a0acc16281c908b2111c1d794c119592c8e16282bb0fda050606681f280130b143f681cd264a0acc0e4800900562c8c2ec81411926011467394a919b2137c10792b31d6b49d43b041418bb206b410787610fe249d43f08141193b32b40228d92964711642238cfd035a0ebca638e3680131fb40e6932500560024a548b2309c24acc3a08763041e176475a4009858a0aec3f681ef03e64c9415981c908b2111c1d7804b039a00ac0048c9d0bb25314a6481ad041e1d843f887e1299f353c0878d731c06532e13a9300a993339c1b094c8a98b176404187130e2a491c3b1820f035a339c26f94af0665327667e8e37035a531a004cc9d00a6015c08c94c500120414a6594cd84ea381aa65c05300124914a6540098bb2153466b80091ae5532e2ec854d19c6380c004c1ad073e0022a62c05300ae39646c092451c31327602b835b2992531464e8e58a9930d6c64e8ceaa98b17640d6820f0ec21fc43f08e23193b146c12e4b23a95233646d085d9041e1d843f887e11b251fde08c810f1b2235a413a81048fdb1fb43fb8b23193a0acc16281c9298a52a408d8a6503a6031c6894c9d993a52cc0c481710a1e3672591c7f70fda2c8ca598183030a05c42878cbc96472c8c15982c50392) (ReplayFast.packedGroup 6 0x36cc1b183b700ba4082a5fc507039e34841ae8d2f02fe03d2474c8e911d60e6c72ec3b71a4132e666d8ccf076e073c4754891819a038a3aec32701c637fc6758e23073603341938db7058a0aec0f68d25039e23a23aac0cd1a510d5608c811b111e224401440e381c639f2198cd55021e35ea13cc17d0a0e1e52071cccb29e609e46ff875d06aa038c004875507862c741cd8ceb0662244258ece2300ae0ed41db8e371a4215442f885090b9a07a4a698db292232444675475599960d543aa8ceb06ca37fc3ae80e3163a13fc67e94d501a12c763ca817d0306336c66c8ce325424caca5f475584f21c6e1cd8e42800f0d7401c83d720421ea4003871b014909e66658355298a37fc004875d06aa038c274827919d6015c3aa817d0306336c66c8ce3271a53cc67385d50be23f0c488c3b519f91d5602b8dff29e6339c04187130e2a491c3d583332a32128c67e879506630edca6a8cce84f324446ff827903060acc162813d03864ad45354279922237fc3ae835501c6002422c82c50566113c223845504f2070c6cc8331296653c4995933d1ad210846d283fd256a2c72198d0b11b424ad49ac4279922237fc3ae835501c6116422383a904f2046c08c8135066229ac45280290096051c3aa8d52866305f465c8db684f3116422383a9122200b46ff875d06aa038c02b82790f2e1e74923871b0e322be4041817d143a0ed4546833101ce538472e4a8d9c6e2a346904e5d9246351c0b98d0c84f3116422383a9122237fc3ae835501c609e40044a8d82e636ca13cc057005a2a3413c8e5d29864aec1a193c11b65530e22782bb076a0edca6185510a123dac34f86ef0be21722a61c459058a113c15d844708aa046c0f794c29cbb4a8402b84e926564e342ea85f11cba40841da95109cbb53fc6a74279a542015c3c98719010605f472e81191a8e043c6b58dbf04f2041c6e983f70a06538a72ec05709d24cac99e8e5d076a4e342f89511aa22248a9c6c50f271a1504354837a9cbb0d0c2818ebe951b015c0168e03151a05f46d78e5d0f52545c3c6871d15f234740b98e192a33177c1da83d6aa2f046470183330946538ca7083f71a9a041c0878d709cbb491c38d833315f2128c68e834302e60ed470c4a8d823604647018135010629ac45287130052491c0258147066235340758a8c922300b46ff80090eba0d5407184e908b2111c0d081a912221c4c3888715248e4adc3d5951707524d64a5a804b2a32177c1eb83b51c0e388c6a994a50e2e3972a8cce371246386438b94a51d5d545e22c844f088e11546cc8d9100ae545c995933d1ad21f546d2551780ae52cc6c4938f0a0e430468949119bfe1d741aa80e31222015c02a80531b6e35dc9958e06922337fc0d4802d0eba0d54071808302fa24446db8d971973381c99592a11aee043c6a949119bfe081c1908cb907ae1e9c95b834309fe244265cc321076a24466ff81a903421d741aa80e30012116422383a926b238dc48889239b4238649508d5e922300b404d80e701c20cc43c489230015038e22c8119088e046c67a8cbd1cda394401683650642015c65c95170352367409a83a906fa38bc4888913013600a40258d5901c61c4c041817d021e370ca7d8e1281c7491c37d80e30661545e67a8cbd1cda394465c836508b20464223811b2a2e367409a83a906fa2c4c48980290096051c6ac80e5171d545e65c805706ca00b408d81832162020c9d78e970e26128c38d8af91a5e430406381e91b8532e61cd8e2e86ab37fc3ae8cb91cda32f467a811b02320c9c1aa8137005200ac717920d1b3a012c6ac94ad248a384aa56c10f1af948361b5920d29595456316860eaa2704dca824cb9801213a41aa844f08aa32e492290af267a106ca468820aa1738ac1b58e68997349c41b88ca985660aec18d8447089e1f7e250812886ab0d543ef800909d232a48578cb8aa0b13a416084550aa23dac26886a50d3e183a1aac0090fbe13a46ff835502fa36bc8578dbe86ab37fc3ef850d06aa336c02a950529e6020c38885d1083e33f4a85837119e14b7e04192df083d54161aa8cef06d6339a1aac7df06aa5412a88c10f1b01543e6dd836b1b655436739836b1c6d542e00484e90be2150aa82cdff0fbe143400484e9064e116416282b3088e0ea4a8285510be2165c2c981c3026a13447b595098c5a1b5aa82c02d2a0a015404187110ba2107c9978e88aa0b541408d8119064e04d4014804b2a0f351c0878d6b260636faa82c02d2a0a36ec6d98d89277a483691f920caa0b00b402a80830e261c4493a85d1083e36849de8e36a76f36ec6d98d89073606a458947df8eba37fc67a8cbd1cda370c717805502fa00b41cd836b01061c4c38892470ba20ccc25187df02c24edc69755038232012c96854fba99635f2a7cccdb1b9636dc7c28d14a9ef07bca5d54f589d20acc22385430a8e12f435186d70b2553ce016803319cd498e9318594a9e3060c6c854ef8d4a1502956d2ad014953a615982c10a1e150477394b50f2218d4025828f04ad5396018802d19b15336a2685c8a95b060c9de536d8ba21f7c69753098cc617223aec75d211f332c1b6836f1c4d3d0674493731c553276696805329b6343a649cd77299a04123aecdff199606243ae8cf119de179ca7794f319b2136c01894f126261fac29484f509f2)) (q (ReplayFast.packedGroup 6 0xa6a38dc5d5058a0aec2f880e3009e1c6c068812900d201ac042848f03da336473b8f391a5e39b448f8e5115070edc5414f399e7234a4692836312fd3ce679c8891912225fa79ccdbb1c92389c1af8f7c9cef52c4a818d911a0334046db817f1ca13646697817f1a2934066c88e6d076e34026c8c17f19ce36ea680c91f1ab2039c5b34ce786c63ce266ccded1a32379c6d58de3076e0d8c9cc471b81c617c4037806519962f74032807106fa1c6a5eecbdd1b5606246e14bdd82fa06046f6474196c22f740ff8dab02b22f0a38dc459088e0ea44c0871b0e8225fa38dc71b1cf932e639d88290d993196a758cf4951b038c0be81891b8633d4749806f00ee00b45468d2f29a23942532c0e3001a25d45328b1380de0342546ce23081238ba536c0e3009e336c3a38cfc94cb3d0ca5948c58036007428495048e8f07443a3841e914f3d0ca598a64872f0e5c3bb4893823200bca7292d119a51fa62ee891a8eab00fc273889327791d066738cf506be33aa1aace2b1d060d7c72640e380121d743a085150eaa038c73687e90f21038e071875d026e1d5471387410a2a002408c844f08aa046c3c8835509e201140a98029064e3924705933d25164a64124828f1cf635ec2108e771aaa0ff434683eb18c90d563aa8dff01c6389c22c844707520b1415981c3118a42f40c2835514d6021c534832d14dd224e91f83328eab224c453875511230d8c1b48e228eab229c449875d0e8214540b881cd0eaa167c0ab88911c462a3427d805d01160edc9a64891823604643ae8137112200a425c88a71bfe224c2f387410a2a05c40e6879102e61d5422c844701c60ea4159844f057611541cd872d114a1e340c287630f560f74247812906120c6c108933d25160a340d0842102aa02ea448c8a71bfe224c2f380090eba038c3a085150f221fa40b98755058a0acc02281c311220e6c396878d0f261eac38183d729ce344c1db8d96914f1d7407181370e82145408c811b064e2c4c0144891808a2244a5a808714d1224e004875d08b2111c071813707521d0428a87910fd205cc6ff8755058a0464159811b1c5e0e6c44983270052011402181c31b3a35640d494d6912734bc7178119023639441ae83b712424cdc60347e98a2a154422782bb0fd11d563ae87410a2a00242a8844f05761e443aa8cf50fd317c4a668f6a8eab37fc3ae874102e6333c28a8171039a1e44071813719ce002408c811b06d21d54278804502a600a41938ceb076e01749a8848f02520a346714755826e339c1b485e7199e046408d8cd9030a1d54014832719d60edc453475599b20614673803f09b2010c6698ce3267a341427c939327361f9c3f483eb24ea1d8c6808cf10286084c353822b06120a723a0d27701c61d7409b8dff0232046c4498a6d19de39cc73685dd0eaa0c9c8518029039a011485e818529ce4d543a04755a4ee29b47368e7301c6389c6778dff1c920d7c7c2875494db038c3ae82c5057629b40228d09197129b66ff80e30eba49dc4498459088e04dc1d48009058a0acc0e18d9114da146c589c08724dd29b622c844707522c4c58c8a6d296a0e6c66c818519e952d671781851b252c4e4888f790736021c589835d06d239427bcce23076a38da6c8c119023600a425c84c70bf6165a449c1a11b22224c4624d91808a52d2449c89111260da467a81a91b39224e09b88910232113c22a811b1ef2224c193851b005200ac02194b903523644922933d06b249bc1b9841aa973336467a8cfd19a6139c0c285e709ee4e6c9b987e724ea4ede07581429ef3224408c811b06723de466c8cf5122206144538aad266f021c0144f7983520e6c6ce8da11ef2546293bc0e30eba0b1415d850f197305040b848c599de06a485e48919972339a003c39b000d1d76448875c91271164227844708aa33ac0d48d988ebb0b14a618e7d1bfe002415d81ed11261d74a5e88bd118a247ca73874324ee1cb4a5c491f9a5e073c6e148c59b12073c68948bd8aa24cda3aec89305760b140f682b32986070c3ae88bd01464ad4473475d9cfa37fc44982bb058a07b446282b32986070c07184590232111c08d83a9276e1d741ad8029123e52c453281a91b260da46ce491f88b2113c2238455123e49c4a6a53b79cfa37fc44982bb058a07b446282b32986070c07184590232113c223845502360ea43ae802929a652c49db837529ab53546db53b7a9621164227844708aa49c49db94d582ee3662a69c08714fd224e15d82c503da2314a618e7d01c637fc6758cdb199e33640bb81cf064e046408d891f112600a248fc459088e0ea40438a8314fe0f0c54048c5a98639f46ff82c5057622440f688c519b6333c66c817711d30edc0e78a82918b0aec162889103da116447482b32986070c73e80e31bfe111ca6a83a929a60e6c462891f0352021c589491f9b124e246898507076e022c0e7934c918b046408d8029118a247c0d483b71a2553561ae94d39b2634846d981a9076e073c57854bf858a0aeca7b48e9912223a265cc1a91b2523a626382b3058a530c0e180090972116422383a90b2e175473e8dff057607b465c88e9297a4d64a5894bf1b8636cc27d836301e9530e73e80e31bfe002422c82c502320aec223811b026a01141d48d0900521d7444881ed197223a4a5e93390baa17c4a5f8dc31a2a) (q (ReplayFast.packedGroup 6 0x2c4e6e18dcb26e636ca462c07101a11c6e92f86cc86973aac004c34b00122c4c2788aef01c6003438d815304922f7403988c5031252b46ac48c5869600245ee8b1315de038c03988c496272c4c6f681871b192c4e0c481831b3900260048cca918b0d2c6b78ded030e36342788aef01c600349a1810f1a951c6e70981891bb50d2e67c8aef01c60024665834b162634721a5cca909d233e457780e3001a054c02780091996113c15d88c5160a1a7c9638245269a175438d835b0de20a34341834b26a235a40be8cdf1bc6379c8108dde9ad3336c6dd8db7204236ca654cca9001233e45778ccb01c601cc03a806d1a3a2314040934d01c6013c699817d19be34640ed808b26b6378a699d4f91b5534061478108995300246658ca90a1e375a654ccf915de038c0068f4309d2054c00e8009199604d416084551a0232a4462824b0c1e13442bb8541051e375c16282bb00de07cc0b74d1d9b5e05f46ed4d0199f22bbc071800d1e8613a40a9801d0012332c15d82c11a020a146eb801d09d20b1415d82c108aa01bc0b781f30aa23dac97086a30c1d340609a84e90582115412586a90c1e50ec2a04aef80922bba67cc0091996369c0c18dfe848b0b1415d8245282e4cf2677d4b31b5636340bc8ca48dff1bfc9b34aef89e207040a840098012019c53240098012010c99246f9810a2992004ccef00122bbc67c837701120194034806b019e0d546a68d1d1b5e381c67186f91ae133e60048e0e99df33bc0048e1299df00246778ddb02fe36ba677c06914c9333e06480e296d3076c58cc3bd1371002616282bb00122994032806900d6019c0f68d6b1ade343c6bb817f02ee073c6be8d69118a4a8494c8d811a86360c1de8d7307d62d9a582c69f259900260048aef801a01040714a8d81de096a2ccc2b3088e16642cb84ef0dad1c9608c811b098e13240144009801203dc22782bb05821154532806500d201ac39284e9151a2bbc1bb86a9258e0a2c210932705352bbe07b844f08aa10646df817701752a3646284e900d601a403287df010a4b1a532c0cf01c51f7e22780f708aa108415d82c503da379c68c8de31b5637d46fd926f03b60ff45b44725a96237b4a6e8daa801313c40a9800902a1084628885cc801307040718249253213c409a8211010a0022108c0e3010a0d54071806b00d20194108435588b2111c1d480e300ca01ac6f38d1919be377c6f183b70e49084615d82c503da038c0278d910422123c680421181ee113c22a8129051a0a4c219841906aa4092004c459088e0ea422a80e300d601a4032804f003a068407b844f0582231496384210c1e1f7c2ea80090aee0c2409384d1085613d46df8a65297a08443af85d102ca09847464a6588b2111c1d480e300ca01ac6f38d1919be377c6f1926f0e491f7e227844729ea151c14987de91d3010c07740c181821c4a3aec119023604dc03b80288e83139c01f92db25651c961cd835d010a301a1d6c17906de13f498c400980121164223871b075a175416282b30576038c0e4800d009e0344094808500d201ac24781ed0e4a337c68c8de71be2378c1ce83b7180e0d746ef472588b2111c1d687251ce233bc6948dbb035a073ca578aee8e4b1c946678cdb19d652dc47447258e8234cc6e38e550116073c1db872501462bc23a0c39d035a29ac58281ff15dd00260048409818a038a004c71b058a0acc00481c908110026032800888131d7453681730e3617542048e7119de32d4724802d0e82379c0d68a648e8336ec28380551cda1d041b39371298110263ae81730e361022536c0712975229e1b294c88813038c665800d00e253145368cdf19f233ac45394a91e86224c2048cf494db116422383ad1996038c00694c50baa29b458c8d9f035a3d0c6e38e551d262a34719850701e92c66a628df1073a06bc6c68f4317ba0df45554a6d88b2111c1d68ccb01c60034a6288a71be236ac1ce94c314d636347a18bdc914f332c5328a8d06fa29a23aec71b0baa0b141598e770eba07242fb800d00ca01c47a18ccb29a229b458c8df11b8e229c7524a6d99be336c0be94a914d92c661ce8b19295206bc6c64b1988b217dc15982c50392111c1d68a6516324cdc6fa54d185660b140e4875d001a3d0c6f38cef1ce636ec453cd9f03a2229aa66d3b90665530e0d7817914d5530626a81810a5139de08d806f018d336629392370e5924460bd90bc8e8339b40c08dba8e371c6c73b80e300ca332c036806f00e20aec160874106b63364a6047419cee1c6c071806f00e20194665806d0baa1d046eb94b50bf614f448854b99bce39cc9aec41f1b752446071804f001a0464159844f0576111c160812905360a7424784a10516108c077935d29e6096c0418f430e2a06843d594b912220f6aa5ccde71ce61d1c6dd491192223de41cd83dca96b113c9ccc2bb0de14d5623882e10d994d4699b817d1b760ed46db53379bce0ed46f14dd79bfe05f46eb4741889e0b1415d81ef05824cdc27492c70de20a2c4bf8741269a26d42d88a0ca69b37d40be8dcaa66f2f744bf52d19a5e0d8c69252779e7249be1dc83b71cb1428e03b90a29f0b11c43664f7da67a106a79cc459089e111c22a8d2924f20ed46924e7781c639dc03480d09cef034422784470fbe038c033871b05760b040428cd98bf613a435492c70516) (ReplayFast.packedGroup 6 0x1d7402484d907610786193875d008e012426c868700ee020c0f08f771ce64dcc6f341e180a234a20eac50508120d2c3df86bb001a011c02481d503c2179c1d68f77299e13643439373272614b46d08d5f09f21a2c7588e1904ee4bd40e687430f1a1e4c3b187030426050c18492728e874dcc38b8eaf26f23d02343c00d0fce1fac923927526260cd404180530762350ca658d4c87634edc3fb43ad8bce0124023832706963aac1d88d931a9e348426d805101061c4c98992750fd6050c294822f09f213dc71d8e3f075a38da1d8c5e7001a0124023834b07621e4c92387190fce020c9c9805100a613e46878d3d04fe4c021d8c5e706960ec4389808300a232721d8c4d9066a0d2c93a83b10fd64c4c04180511a264edc68643b1a4ea136419a834b1d564e4c29684f90d160ec46a28d63028608ac30f8d6109de1a1a1d8c34b272613e49b9927509b20cd41938eab0e2e4edc6d08da51b460eb62a8860309de4b820f0c4090f7e1aec0248047069636346ef94d91a96032c68c805101061c4c9239275276e0cd20eac6bb001a1efc282834b03aa020c02a80531ad6536c6df41d588121aec024804700261efc282809906964c4c3f5874303c201540ea41e1a6261fac3899247064e0d2c7558dab1b662c4c6a385e70aa2144c38b93931b9e13e42778dd30c0613420eac4db06961c4c93a81430fa60b5c98987eb0e2217449d483ad0762323c2ed819103aa07823a1cd931b1a362426c85e709fa14a235dc7bf0a0a0c9c1a5811902361d7435d83930e861f7404187130e22491c2e888a7255e364c6d981350fc600a40388d208fbb046408d804f00aa00a409a8d888e8710243df86bb0a0a0c9c3ae834b0fba0e4c1a587132626491c3f588a7255e4ea46d946bb8a0a0c9c3ae87bf08120d2c08d80b303421aec3e9874326261f76041805500a2032c68a46bb9d56046c05981c1064e1d741a58d8d1b12179c02a84fd01061c4498985d10fd61f8c1d893930d751efe20485999d5600cc01885988d7734840e68a6c8b332bbc6c9450588120d2c75585050aa2166435d802b006600bc71385e71aae353c27881c102aa092470146bb8fba1efc1a58e4900ae020c38992470d760e4c6b48e268d770d2c02b80830e2649d49238eab0132046c05981a103821f4c35d8d928fbb1efc1a587dd0e26020c02b889380a2032c69247dd81320d2c7558459089e111c22a811b248e49d43ee92af072602cc0d081c10fa61aec6cc47dd8696388c27d8795019639723dfceab0aa202ac0568049008e02641a587bf0e26020c02b805500a636dc6bb94cb1c0d1efe1a58eab24ea1efc6a78d571b26175426d81430b2e08bc2778e3a8f7f49d4923834b09b20cd435d8d53276e365a35dc4d9063e0d2c02b84fb01061e543889313256e1fac1a287bf0d761af4646812d0ded16661a58eab1bc6015c27d889301061c4c989924724ea1fac3ee88a729b214a42ea8598914f0e4c6f392af1bbd1f761a58eab034207043e98d8c8a0b10241a581190a0a1f744538bdd1cb2388c9b987eb2626020c027805319252f7604c834b00ae13ec3ca80830e261c449899247256e1fac1a28bdd19221efc71b4c65834202ca3dfc48309f6136484e8333070e1efa5eec34b076a4dcc71348a786963aac000802b006600bc71b85dd1c46355c6a781c1290638ec26b90911c4d1f761a58de31bea13ec4538de28a0b0d2c28284fd0fba378c6fa88a7a66e1e54449c0331bbd1fb602a800d005643023eec50508121f7472c834b08b2113c22384551ce60cdc06592788fbb13f402a834b03a2177420f880d0e96129426c87f90b6a3de4713450588120d2c7558dab1b6e372c2ee934b15de3622204c34b01c62f743f6806f081233e42828cdb1b6e372c8588dba8a0b0d2c07187ed00de10245ee8cf90a0a53cc27e80e3009e0d2c04187110ba20ec43ee81d11bc64cdc3ca47dd81c6013c1a584fd01061c442e8816304be4adc15d806d089e39646c08e890fba0d1475883f71c321a8437886828a0b038c0278ded19ea370c74b802d25bd10266328eab0aa2038c3f6806d00de2f741a588a7081214147288dc31afa1f741088e9e8a0b2f743f688a701c6013c006834b0a0a1d349898893010514161a58bdd0fda319445384091d561544071806d00de4ce410885051b6e35dc97e8e608a0b038c3f6806d00de013c1a58cd70a0a00b40418711256e34142f38dbb1af61f7473d4d059ade1f546fd48a7914e39b41b38e4898cb3aac2a880e30fda01b40378bdd009e341463280c51b0531962ea80e317ba006c00e807b06963aac2ba84d109e2160c1be8cf918ca29a40518aaa9a0b17541a585110a0a39446758db71aee3924730802d06de076497e45058696335c01685051a3a370c6be87dd1d3d141627a83672696020c3889313256e1fac29685290d16135c6828d6b1af614146c24d058faa369475c8e1f0496523a66bccf519ae336c68283670fb9360e071800d1b06224e016889319c5360e1a580e3009e2f743f6806f00da39946c18d1d1b864d7c6be4d83897e3aac2ea855101c6013c1a5844f05760d9c27d808326261fac2e985290dde135c3018eba9ae34a6c22782bb0ddd35a626c833299f333e41b38d1d86ca39b267cce5106de392266fcd13265a3682654c3bd0f292f76071807b1189))))) (q (q (q (ReplayFast.packedGroup 6 0xd5403294bd12ed0d560158cca84f300fc27392b283ab00ac1a581d483b30b1415d81ef194a36ac0ec80e3008234242a141d99bc637d40328b691a3100b6015834b1d560b1415d85f1005a143c28581ef03b2038c665806500ce25dca5e87df1add0766016850f1d5617c4015834b03b100b675585f100560d2c016827903ab52fc0ea8de31bce37d46d58ddf1a32018c1ae87fa83ab075407142799996038c16282bb048b0324282402d9d5617c4015834b058a0aec01681d900d201bc6528cb1196a330c6568c9703e649dc1ae81d316b507660ea80cf194907560678cb1196a330c6568ca106ba12a2016ceab0be200ac1a58ccb00ca01a41aa94bd00d2019415d82c503da25da015c02d0056531a058c3bd1c9100ae03d802b118a038a015c0cb1d560c9c015875d03aa0b1415d81ed04f200b41ad81d5253e0c9c015875d1bfe52f415d82c503da00b41ad82c12a1e542ca869285051639f41b58d211ae638fc1dc8261168d00b60ec82451d5600b45778d9700560d2c71188930062020c389924702361d04058925483b300b4065832700561d740ec805500a234520ecc2bb064e00ac3ae82c503da37fc08d8119076200a409a8725005a0754755850d06964ccc0ec43b1805a0754755832700561d746ff834b058a0aec027807103da09e457781d884f3143499f41d9876209e471394b9006607621d8c11b1b4238dc01887410106068438980b3248e4a1a13cc11b0bbe09e40d080b307260ec420f874b0e9a1eac98983d701060ee40198d20876336246d980312186495213cc7471b121d046d9402d80f6038c462834b1bfe091407192b5009e006c00e8eab03aa13a403d8ceb005a020c38885d101a201bc6db841f1cb215442f8850904f109160ea8245005a00bc1d894e519a64a8467143b18b32091213cc5c904f2164a122c3b1048a015c19c802b06963aac57780cb01061c4495b8cdf08123ce493b932d1ce5102602b834b01061c4c923811b0f2a102427f81a101660e4c92a8e368763091475581d509d215442f883b10b2602bc2ca43b183aa142475585f10aa2091402b802b09d20d2c16282bb02360ec422c80830e26491c2e680cb03da1aec05994e90726390c92a83331a2642f4251852c8d773aac12281a1038237fc0ea8da700ae0d2c041871324ea0ce475592b30e82128c7138b1d0f29116600e92ea876314242f88551099613341d842798aa20acc2238d70848b3aac0ea802b048a038c00d84e90a1200742a884d10be20b0422a8f6b04f2183c317862d02a64b8c2ca4279803613a4284801d0aa213442f89308848b015c1a580830e22174438980e3064237fc0ea8459089e111c22a824504f201cc35d84a3095a13fc67e92791b024ebc04586fb01aa248a35dc459089e111c22a87950d7649e41db8e728d770ed41de8d28848b015c04187110ba2038c03782450d760ed49ae46bb80ae020c38892b701c601bc35d834500da17446e593ad1b011aee27f85071b9509e619c8d33297a4ec2122c2790f2a13fc6e540b187263192015cdff001a075416282bb0056143c05882450a0b07cc0b844098e261c4493a92b70686128c27f92b31b41091600681e18196038a058c1d50056143c00680e31d5613a42a885f1016100ae12281e1001a038c75581d509d20d2c204800d1b6636dc1b0802b1b9652fc27f8ca91a2909160f0800d01c63aac0ea84e90696531c12284098aa217c428480b181621544009801507630acc2238d710b9109160ab802b001a52fc1228d251a5212a469b424580aa055c04187110ba24adc20f94b9271e39620f0c00d01c60754122932f0a1a011c00681e12a160154024802b06963aac04187130e22491c2e8841f07620ccc6cd8e8907261d040d09358876301241a58eab0946139c0b08da1039a004c00a84e90566111c2a885f10b9635c4058c593016216520f0c1e11a9d09160ea83b10812383c22a800d0a1a0054755844f2656544c122841b24b91026006932e8763075400680e3008e541a0f0d5011c55075603d81d5211e0754717836b1cd907561a581d51bda38bc01983b11b86141472881e10a0e015404187ed26da1c420f0c1d50762370c02a84091d5607845778d9c8a0b07541d88dc300aa10246f68e2f00660d2c755811b0a0a003403881e11a5e020c6ce87130e22070492385d1016647ac1c993c08a0b0c9c0ea84090232046c2828d9d0d0f04d402480288a0b10241d881d51b860d2c02a8e2f0066020c3899275248e139c0f083350286011c0748d58876307542048505064e1d741d88e1300a653ea1d8c1d5081238bc28283270eba01246ce84e7008e356403b80330696020c389924724ea0ec419a45059c5e00cc1a58eab0236394402b85051b3a070402480b30726020c7368713248e0ccc06584a31a5e14b61db87948a0b015c71781e1008e3564273805700660d2c75580830e261c44709924724ea4adc38b81431d363a0c11584ef0d4e19043018e9f0faa53ea0f0ce2f09ce00cc1a5811b01061d0438981a1248e4b5c05941d583aa07840198e2683c3075471381d50a0a0d2c0f08687009e01c46f3852d1b751a1e0f081d51b7601546f3834b09fa4304296cd2903b21f8a1d6c055101907862048505064e1d7402381d51aaa0d2c282840909b207540f08713248e49d419a8077064e) (ReplayFast.packedGroup 6 0x4222253c62b094e1892937c2f5281533c62e28cf0a4bf0bac3e286daa4bb4a9c848525584ae012c12a47bd8e761ef2646c35b191948462b68c36a41b18449fd51eb89da13ac12c50f9876e44b2861c0ff148d430628c8684a163364437250a9827204dc0f746f3891a1bca84ed115210e06bc7a3509184a636340a8508fa45a0542810c4f10b293e0632f86e69eff1b1496c4f7989d215047bbc4bd0b293d0675d807303d934763618d1c9e1f011c02482589d7707cc0f685150f213ae617594429d63184c37b4eaf85a20c42752c72b022524a6494892b00513a7e40e86cc9d370c14a264d8d84a613cc12b47c584aa13c44b2415f9ac606d20aec15f02ba1f12036c06d020906c66c681b083af0bdc8fe876f03ae1dca6c6c0df1b193a5e29e86b29d2748143ec4e8988d63a22746c39919193a2607383f49d07039c6ef4e7b85ee0bec5eb4e7786020c6a738cd63036139b617d8a569cd348741874e61a792045a72cc46b1cb1397623582d31cb3039c0904e5580ca01a40f64e51857e08fc0e24e4d83760952724c6bf05d233f40e2844704961b6a71fcef721ba05e484a4df585d208e46fa4e3b81ce521271bc4c1098e17226e5c2e9028e372a719c015004e03ba717c2e90c72163436a4e2b8a1e1502713c5870be9388e0c4817d21c9387e17092068c5f0f8c332862f1a85386678e81851dc5384e2a88cfc9c1f0be4a234e0786be3c3a701ceef1dee05fc78e4d8185c236026fdcef71fc6043c8224d8385c211c46c14df583760b2a6f8d1fd0fed37b631d82549bd30afc0e14da59b4a3bba133d2f104cd379e28c806f02e1378e2a092c30a161bb26efc2e1240e1ceca1b4d998b3e36626edc3e908b5375e17d940898a716c46294c578b4e315a088c2e10222481a11ec23d0595374e413870b0ff5373e0ac8ee49b9701040e14dc782921d0a6e1d41b28d61bb26dfc0691f0136ee0f981ed0a2a36de03487909b67148c8bb4d37860e34da6d7d2c5006e4b026d5c46d073a1b326d3d46b24b605b4039841c9b4b3b8c0bd8f1c9b470bc41874d3381be34ca133c0ff0cbe099a6d0d40b1461367e2c387469b3b4dec08e41d783ae1b8269bc5c70b8a34da6cdc589038d366632386f29b2f161436c4d93890e4faa6c8cce31069363609e82589b1304ec69e4d85873e45326c1c6cd24561be26c0d1ff0e6611c437c86cd1afb02642ae8fc09af70adc1294d778d8a06641654d7385d2052431b825483af0aa40eb82649ae347fc3664d6f8232087c9044d6b88e20b84090922b0fb135a6a3e8d638eb21cda37fc5ff0d1a1bfa6b0c07302e1357e31d82569ab318443474d5789664d226a6c0ff0225352e0ac90d09a8f03fc8294d2d857e0ac41628d2c9a8b0afc15882549a87088430746ff8dfe1c5a4b2c25504ae012c0a848d391a2234c268496392c625942684b1f8ad22c7a69ec21f005134de1749209244e08842684d338c22096a675c67b19d534be0f78d2503e534b69138f7f059534a60248f429a4b01bc3c84d21a43a0c4a68ec2210595346625b84b30d0933f61748cfc9a2b05240e34911a1f224448e646098c121342689c15921b9343e1c1837900d60d62684c06902d934160ca82e9005648440e140938126067a67ec1c519f308e41654cf58c4e201c3e14cf18b8e1342675c67709a1338e386830e99bf17148654cdb8332156a66bc451074d333e2b394568c2f185c3ed4cc38cce19c426845bd8b7a17042684cbd83064eba65ac35d204132c635c929286ab0d8c1aa4cad89fa5302654c2dd2939329602e935a831b0d8c0c640f586d203d20f3c36903cd135e17d942e8813135c2044ca18062483264ec50f29dd325e1e2949699270b649f44c91830e4d2a35ec05b23d5153e35e854e843704cc10d46f582661bd2647c2dd11891fde17c87f68e8f0bac3a346f985c21be2646c03f24a9319603193b097bb13cca524b1d88d250d238bc03d0e2d10562898414962713b40a94a8382fe4e52536c32725091f5603087d48ebb0c9c3ae492385ce51ba416c0771059247e23083d1092d231623794a2914f11bc9bd94a2912711bc187921d2945224623282d9092a490ca4d481b85c211c439991ff024250043ec47fb88d2039c17081208fef12149ed47ed8cce19c42ba47e389160c1437747df88e612823eec48109291efe23e881a8f2b33cc678845a8e9b125494886e2887b0e1c233843c8e8f18d436a408d83de07cc04693f88e870ba49f382548e4b0b549f246f988e2048a35dc5910db11a1e18385c30dd90fe61fc87668c0f19a4303426989de537a133c269054a099a2ccc50b0d3a1512296c0ff13e1141608c811b0d0d128e28985c8881313e4346852a8763109c358435580c6424219bc3eb045e2a3a0b0d37f02c100b603680c6805700ac665802d00ca333a016c2bb058a00b4532806903da01ac1a58e4d1bd234b46df81cf150639a2016c355005a01ac53241d9815e164a016c02d066e0d2c0ec88911c9107661a58337005a25fc1af83631c4d00b60168e51005632f46f6834b058a0aec7368a6500d201940ec92d103da247c54143378df20d520ecc06900ca370c19b8d2e805b00b401583771995075628790a8805b3aac274802d03aa143c2a141d5805a3aac27481d50a12150a0eac02d1d5613a4015834b058a0aec0f781d903aa)) (q (ReplayFast.packedGroup 6 0x4a1a38dc3d10ace1c6aa96c4d906be09ca295c4fd0a5554ae1ae839909be0d0c000833282c313f40b0552981ce3a9472c46c985ea118c36455278b4a32c2a92c5890bf1548e16f85690e3534de3608d36a8870bac23a9442aa43039c70f951fa4861efaa8ec3010ddd18961258624aa373c6c8db8365238d54668db919906ba471a973c05502fa020a3fac50725cd1f861cf80390fea1f820a2c03f0289545e3998e1eaa273644a1c551188921282873cf03213e05e4873550f9e0644540c1909eaa1b033c1d5550b80d205c2a84c0af038d541e34e869f22e154162b58a76a317462c08f550385c6532418d550188e64c6c250548585ce1b52994c45f08fa4ca4a424ce384123aba364c2d50fba11b667187d6872b186423686b707c211f4a2587cb0f9a1ecc8ff83ed0d920e543bb542785aa08242b494271d5d17b62f694ff8e121f42a7ec2e71b2d53ee18386eca9f314341a850cb8af2432aa7bc2cf061d53d623e8494a8832c743109440a9e701bca5354ef85f61d329c8c16f02da12cc9c8549b829a053c00684b30f21339e02e8ce683cf05fc0f34b0f85a62c3a9e8c2ed27a1337e0ce8cde9b270bec6c94c9d89d632721f3c2d92935089e11383e6882b01d420a54db858a00ac2ae82b3039142a601890bc811b42a4046482b890a20aa7e1c35d1f851c6e231871aa97b0b4ca6d50f7830a05dc87b54b794c251367418a449b8f13ac6e354478ce6105aa09c4812826125287fd4ef01653e461938137296d3c66a5e94471e173c2c1b48f189f1343fc7c48fa503a23e4287fd0ff289a435aa78c2df0d9553be00f80eea9d70b7409154e985de0b2aa72c2ad05092c3e16e8b0e9ae30b546b854dd802e003405954db9cd2048aa6ccef502f24352a6bd0df02fa3be2a6ac48108fa293aa69c7330ff553469159444a3f7206c37c82bf23f5533e28d84d0a997118422f8abca7eb0bac36d4833a7ea20caa09d4130f95532615b82ad04a9036606c80eea98f05dc0c18ee8a97f04d4a5f54c585ea32c2a61d4c31bb92c3e1708b0ea3130db48c4489385ba224aa61ccab03123852a37c81b0f99388e711946ea9830b4c09154bda97a465c1b091b0a97f04e40e254bd86ce0db48c054bb89e2166aa5cc55d005552de28d8574a96713ac27682549ca30ba472848a785ba081445354b185d6524c36d474d89021d32711ce23296205fc77254b19c463c02a57c477074d376e10f8dda9dd712dca7e4ddb858608846ed4ee1a95e3bac0bb8ee0a95f060c0be907ea95b323c4cc54a9815a00a2a52c4bb0992166aa51c4f127652c6e2598b1a95132a240fd8a76a93b096412b82e902a136166c29166a92f1ccc6475447a34647041b38f129b1b3634a234cf9848633e2798c6c1043a3cc2a41c4f70a5151f615f82b104b551be8688ef10302444a69ed2271a7a0b2aa2bd205062543fe0e981cf21fd51360ed913ca89312fc259863a9bdb04d409d8deca4370b5490d4ded899a12ec6f6544792fa26cc0fc8998a8771c9416a921ea7ff0bdc9ff4d8d9b1a25dc0fd89749b1b07fc10289929abf095c3018d8d1abd50de3bc8498a86b132c2608684a85f323c90e8eaea83b0ab437748c5814615ac46254178102284aa00d44f0c7e0eaa993c447264e0d2a9afc0f11f7d4a4e075929325ad3e16170873323fe1be47c2809926bd314e30f8c52a7f711bc64953f988e249cc3e353eba18627b29d7c4e924654d9e279863c976b4ebc9b38bb4a75f186c9d753e989e6190a9f3c4ed1bc54f7e24686f08c134854304845aa7b704ec012801b020e0a2a9e8c58d0c661b529e4d3d1289e1b4a9e0d3df0d254ede0c090dca7630a7488d4f8185f23e029d7c61917454eb61738c5785fa315a964c1db21b948c61678234988b2c746225211a462102a59cc665167130ee332866f28792ce63378574966b145c964440b85b61b3a116c4bf081506ce3ab8765045a06ca58fcb1f18762ce42b58c82963f2cd42b38b1e966b484459a46bb85da1aea9d4c2ed2a114e5617682caa71f0e2c108537f838615449bcc4f10b25314e16c8c5325ad4db604a8390a6cf187c636535f8aba071a9aec2d901ca4d6e9498c928c1b18341f28228a6a3161c9a6c62b0da94d2e17a9284a1630bd485843e787ce183a9a4c3e701b94d0e78b900f021e419a7c0c4851f01075e10b81d6a67f4b5c9158b1ca50b39a46494c5785220c6a5b5cb6b18ae2dfa629c0eb25092dae6298b790b462daa629c5a518a54cde41793338e66324a0ebc6b90ca6075a997c2f5061d4cb62c286d28c3b11dc30e53278aba519230ec58b0c661b4a05ec4770db21b5c2bc858b0179185630a861d0961321628684d098af315c6424d63855e0a12462d4491ac623128fcc2fd0cda47e2752cea50e69488691092daa4c713bc931532583864c6627892eaa613088c16552fd832a489497ac1c525e3012458952eb808a054a088c0e502214b8e2e7917aa5bf13b40e352218e7620a491052db88e2324a96cc50f1a49481e90390a5045e1f6296bc2d908d603ac09052d188e203aca0e52cd8efa368a400c2e108e21ccc8ff8800a58f15740e248018df2200436652c5861e184474952c18cd2150a95ac2f928154a4e39a876b04614a460c78772a50f0bfc18d5285a47208d293cc47124e7209c3858c928c5707240e286258092) (q (ReplayFast.packedGroup 6 0xb1c15e8dc903de074447548a18d8a1afc2c989410bbe37ca32cc4ed076a1b1435f850f0cb2164c41586f7858e0af40f786f690570e642eb8c228def37246f985df03a22db232cc50f09da019436282c70d860af409a85d50a6619641cc839b193637246f981ef03a22d6a32ccc23180e248429984d08abf01741db9396831b063472344a98a7a14cc45984d0831b0e9c19080650d8a1b0c35f86c1026a20ac01e818d09be12a42768e8107322aac56388a511422b2419984d10f1213d429a85090a1614cc5628ac30bae157c75986490ded12a60c6882b007a0e9c03286bf095213cc32c84fb157e39e41f58add157a159c9cd4abf9ec648dc63a46599cde3a741cc83eb157912a60c684df105600f41d3832100ca1b1436186bf0d8204d42548abf1cde0e6456388a511422b241998ac30abe13443c485d709ea174474c86f725c214446e28ea10cb24ba255fc4a9031a0e9c74083990bc22b0a254c18d0aba17f20c6ce81074e019409a8abf095213cc402868b031a1b1436186bf1d0e3a142c985310a7a227c268418d88ae11342228453031a1e567438aef0f2912a64158abf06720194254851f06f22abc1f58e8a895320ac55f83a7067201946ba8b1907d62abc454837b06f235e42544abf90560e9c0328cb71aba35d458c84e307d62abc4548d791d2a12a455f4d798d8a1b0c35f813515de13c467b84d10a66164a6bac39b01ce2af26aec3a7196e20ac27d8d5d073603d455e85e707d637e26aec82b074e32dc6ae868b09f6037c03282b50d7e0b0c58c871707d61a343c48add157a4e6c95b861b0baa179c1e38a8f20424aec12b8b691b593576032818d2a5a35d458c4cb78d861afc279863b0d161a8c751818d1d5a326e5778d0a98eb13ec2f0939296333aa45778d02957f019458c8aef1982015c01990c4905720ac6b393231c1920ae6b38abf105512a627680650d8a1b0c09a8df318ea134428785091b9212a47534c75913e0ddc7434b1989da019436286bf192a33ec01985930be242d467f4abf87360e649918ce515de385a415cd67074e2af49918d6710560e9c35f8ac700ca2aac58c8619158a109c2148abf2a422b0258ccd6726ee3872415c3a70d7e2b1c23486c1159222940328aab06721b14361844d057a0b0c229813506f213b495084d10a1e14d42858283158a105c54c8619157e0be441548af87320e6c6ae8aef19a920162798b188c2f33040c48df28b5316a42d188af0c2e2b622d6ce3109c62da46e280630a0e04bc19086bf0d820fac38b87890ba24adc40287f5257614441fb8e990d06097c0b285b10b5a31d47588c7696d31b0c360851904ee1a02402c6c30d8219fc34083f704ee1fd46e2462382fa37ba2b1c4d90bfe1a3429387e7248e2014aa08335065e188c2b18cc08b7334d471a805d09b23dea025c04b0b712d36751868d1d792c6636186bf0c7516666ec817d1c01076e0e88a7e80cb01940ed9532874f115c22283a915de0e9a032cc9b00ca076c0338069003a0d6c36282c70d860af4161813503da2d347148b191c96349c6dc8d791bca394c0e784ed0b3213441458e630a1209849b98e5a9633326c0ed8e29169a019c0348065003a0d6c36286c3089a114c09a8cb709da134458c84b30b3214c49584b19857a0b1c0f686c10b9e2c6468d8dad16d237da58cc6c10b9e2c646de8d171b9a0edc2ef81d316d92c6636085cf163234ac69c85df03a20ed45b64b198d82173c0e78b191cea0edc4dc4b19839e2c6265bce3106ba39ba64dc35b20f52d367168e4f06ba39aa1a7cdd51b5907de345868d1c0a54fc71e41db9c8e0c9c36282c708ae1b0c164844d057a111436082c3026a0c7caa184d906da41f46ea8b3509a213d42898cb7009e01d4038806b069e326c14581f71932328c6648cc504c2076c0978b49168e2d340b285a90cae4da265bd54306da0d6c1b4907b196d41f6aa1836d06b613cc27884b309b20c7c15e82c304ba41f4027807500ee01ac64d8ca3197633046638c9909fa4e8c662854d03b6551c66482ab0502533aaa3c12f0bfe0984258874f02c9550e6429543197e0d6caa2c06b20f5321609a84ed1909550e1b58e6eaa6b49a414554cf8d861b0428b95349aeb48dc38b4d518bc214a43f3924726ce35440878d74a6cf00cc7b14dd58d8a1b0c19394ce8adf1fc430b856e8ac7158c00287da9adb1b0c36085190cfd035e1b68dc126ce37441558dd508121f9c3f592472626035a155c6c30d821a84aa140d780661c5c6a4804b049203cc06b82ab1ad954fe36186bf2a7d550e28b840d0cfd408636286bf23d2341c0e09020aa8313641b6933a9cbf397c3468e62a6cf1b0c35f824b0d4e4d9a9f4c6c30d7e092c9f4536b8a524dac973553f84964d9aa9ec79d0e324b9a9d1c6c5058e0af43608513274607b42e9553b8d861b0433f868107ee097c98a55398ca23b0298ad3150fe9321636286c3064e3212a9bc6c508ae0b2422684451c8238941938b34aa6b103434455339cce391c1b08ccc9db7103c76d4e299c520d8c1b48e249c53392c1af8e289c371b143608e1aa6e70ee45a34e1b8a26174a6d8c1cd0ba5128e36286c11b62381427e93732726386c2ea84a2a99b13ec27e8db88f0b0e6426f94cd07b909e628381770d7a1e1413c553185ce1b5a02dc05b02fe073c0b0552f8526) (ReplayFast.packedGroup 6 0x16000807b1d020e9c00180651c4a03d4729837d000a395c5778ced1bca0e6c0c48aaa800b000c71280f51ca63a04000807b06fa0e9c0328399155606246f240018006001400040f5800600166428e668003000c00080051965016e1dc8d26800b000c0328e811c4a394c02d8e571bca00140678cec800b178426c87e11646001472d81731a4d016e0018e2509b23a041d3806515de12940038ced1bca17540d0803907361cb43c692470e3a1f9c57c8d27000a05cc72d84f70a4e38249f492d31cbd00166dc94cd01e9000674083a7026a0004002805b198232bc57784f1094a0b2464a8dd5194e175427b80f51945016e0b0824500b63a1c164c3271d020e9c36286c3026a2bbc27884a51baa13442ea84f50a2633fc6fb8dcd01eb05fc07a4245864e1b1436181351c6a38e4278851309a1058674083a70006019409a85db02c238d427880071baa54dc6f081a11b6a07dc0bf81d12105058627b8e810bb6019426c805b02c2149c3f392470e5a115c226844508a61e520b0c68b100a0c9c36284570592113422281351d0e3a2c278868d166a3a3a02dc06b008a0912002c001064e3a041d380650d8a0b1c36182bd026a3a547188cbf15de13c467b8dd509a237bc1cd8dc50a263a640f781d10b5a2d62000c06500b600140008e31019a34c40678def164633da000c06b008a00041228e2c80030114197800100d6146c1ac8e11089a114c9228f7c80033a041cc85e1008a157419383a700ca1b14361813508b2144c26884f3000237046e8806b06e64d8c9e18d48800301ac000817f048a37aa000c4fd0a26178426a86c50d8214a43f392471ec600046d8816088b337346fb85f702fe2b0a197c06b048b0dcc044400580b615741938e81074e019436286c3026a32fc6628caf09aa1784289831f073213442798cc7048a116444d87e70fca491c4058f63065e00140008cbb0ade12bc2b18ca3194e05fc0b081cd1c35158e289935300ee097c1ac83f7081a19846644459997e13f427c8ca3199201dc99e94c30bfa2b0a122c68d199232ec1558caa80b7016c6538e8100b632bc1cc831f197e13dc26a85d70b3e157419383a700ca0b1c15e86bf0586114c12287e10bee2d9464a8ac3187e11640f78049298601c4922933d011a4fa406e8cc9198e09242b18621172d016e74085d70b3e15741d380650b72135430b85f700b60e643f08c0b06e611640648cf288b32b0c2cf82c7057a07cc8518b6503a6116202dc4d50bae167c16382bd0c4603240f98d232146016c6da46238aba0b1c15a81c919d20e740d68b208c2f019474083a70bae167c2ae8de10bee0e6460583731bd516e674085d70aba38c41cc859f074e01942fb8c0b0b5b0dcc7424599830201540b043d784924efa122c1cd03a2428c651418d8f164b9a05fc17d00aa42e497340078d8a1afca5d40039d02391c0c683a700ca1b1436186c1026a001c05f84ed0a12134400a8f43048a172416382b50baa072475683991c02000c6a081730b32032466642458d8a1afc2f88592817f391c05f83990736091474a8aef19ed091672380bf0736326c0038e47017e0e6c31184fb073209142ea818d00ca37cc30b862502fe0edc70b8dc90b724b4c94c91e90d1a3aa2122c3a7094a3a543118244817f3a8c1d380bf094a001c0c6833900ca0b1c15a86c1048a188c04c81c907ae011484743d78c2e0df42f08c0a848b1b1416382bd0d8217242e7851503d902fe00380650baa091405f8aef19ee16b43118cd0817f09142ea80071c8e063403286591d2a37bc67b80031a6205cc6e2817d019232fa001c4df00ba0edc1eb8fc30f521e9c00187f1248e4adc38f952b017e12ac0fc85708cb3001c12285d5031a019431185ad0c4b13ec0328d3508b2346c28a81891932347c9699299251634fc69d8d110d1a2f643ea4623831a05cc31186251b5a06240648ca28c4b06340c0817f0192329a311cce102fe33722d6c3b71ee6157a122c5fd1c8e175403282451d4613ec26c8cd8848b0e9c2788007031a09146ec85ad0302188a2d6cdd9031a38040bf8cbf0d160634032817f1c2a4a640258e9d169a356c2d68ea08b6b01741db8cb488b334c468d817f1a2d0916361817329be24841db8d40800f3adc72383a7076a1164003882b094a3a542ed8c23074e391c19c8459076a001c032882b094a3a542ed8c0f06fa0e6c67d85b509660b1c15e86f700d209122dace4707360e9c2528cfb1c2e012c31288af1d520fac62344a58d8a1afc9bc4007874e391c19c8459076a019436286c30d7e04d42ea84a515de13c42cd8007287a2454490837d073633940259299115e340c1f58938800f391c1da8aef074e1b1435f84f10b360684003818d00ca16d41cd8ce1031205fc6728c9519ba012c94c80450a3222bc68181531a0e08ac37f45b59c8e0ed457783a70d8a1afc278859b0342001c26c80650cb20ccc92385b4800f001c67b465989e22bbc01e803919aa012c67245b5876a01943d483d6894b0e9c72385f708b30ed427f80650d8a0b1c36182bd0d8204d4276865909a2116448a894912420e641cd88a10baa14f464d8943116605c40e681f3094a0cfc1fb86511ada47a2252c94307321b0c35f87970f32491c3fc85b5094a23ac31d8ea891d70e641cd8cfb0d7e251c03286192676032466048b39be6)))) (q (q (ReplayFast.packedGroup 6 0xd7c8904755a86e209a38fc0ff10dd1c561718e768def0ca437b81208dff039c1948e590def047c16e809924b2237a364c473293114ae1d6852b0d1b1a34193832906561af42cc849d093e0d747328e6708b51af619395188d1b0c9ca8c8661893a127c7238e43242919661b08f168c4b0db4703456f8aba15ba295c3ad06b6007400a8089075a14ac78b83270c2f3c341ae8f108a570eb419386170a561f3424c862386d60d948c3452b875a1ccc8ff852b0df24d5404c855d075602044524617875a0204456452b89fa14ac8ca44a38946387a2fbd4d1191d04ce3e68498826304c409987648b73135424c45ad85c654ba2d4c20324f511660739008875b11642b8894d01ce0eb4013801501de403a2b8c3ad0ae2166624e849f1cfa3a0490a4571875a471a2b7cdd326a9158e17184ab843a0a3440d4459875a126425584590f9a14a639991ff0df24d5404c855d075512ae25585290f9a14ae39991ff0df20e7c9aa4529875a126222cc3ad093212ac3e68459124d1356a6987cc89570eb48ca44a5840217ba1d6c85705c211c426a83ad094a12ac213842912b614a44a644ab90d6135425284ab05c211c4741895f0a530f8472c80e70a4f1cd43da83ee8957108c2b144a589aa11c42528393078a13f43e68527084e12ac7418938894b135423884a50f9a15c429384270add129639986f9013247fc2959354875b129429483ad129a11c42b887cd23fe4d5439986f9013215741d589268ae3125423f8938875b0eb44934529894a215c26a82e108e2131c26084b9064e132c22c87cd0a5215bc21385271256396439d882926aa15741d58f8311a615a44b1853d019e0df22b7c52908e23a0c4b3849508fe250a293c527092914a626a8429075a3a0c49844d5864e0de4294853d09aa0eb48cc84a512623a0c49344d5864e0de4294853d09aa158e4b38e83129914a626a832706f614a42b183ad88e60eb22b1c027002a03bc36384c70972164c2b1892f129e12940738ffd019e0e747964563804e005407782e10ac61cec4149355199e179449380e71fb5158e3fd8927078e24e2294c6c7098e130425c8027003a0054265802312c614a42c98929094a159c8cf4529898e130425c84cb129a1fec39d882926aa1f1c2ae8f8311a5135629484d50f9a1ccc8ff84fd0df24d5404c852b8aba0eac3fd89268a530c9c1bc851f06f60cac23d8527293e105c07b86470a5214f403d82e1022a54a439788170d26254a294c47b06560c9c293841706f2130425c95070a81149e23f847d127913f617084f38e6647fc6d586f889ab11c424a44af895e24841e88940895f0f141e5892e895724c41e28942894b0e6c1cc8d82894748ac9aa44598e6647fc70f83eb0fb1115e30880df1ad5102624f83d78d82122c90a43ad865252641d4855d0132360a1d3d4d7221509ae137826a86ff12cc25e8596869f1af42558570865f039c54742c980d24d8a122c4db0a51084e0458ca483ef0dfc18194a6831b0b7c2b484630d99058e1cd875482c30f441e58c0681eb061488740d786ba4c7c7464065807e0cd2003c4752a610016170921f26a9000e1db83b51a710006002800726a601dc28d8c85000201ec15e82c3000649a41ac8383081e10346bf8285021e4c8c6ad4003826a00140038dd509e6134c85181cd26a6000c642800100f63a041d380650d7e1b042f080d707324d9c92387e701ea37e40b094c304ee37f427c868d0a4d05865558409070637f41558ddc81eb4d9c3c68763073200cc2f0818904262b2456386c90f09035e7028e81000237840c480030bc204d400280071baa134c85181cd26a6019492282771c8207dc27c90831aa206841eb40078006001464280011d02019400385e109aa035c6f08db500aa166440681cd1c3638e206bce81000601940008005190a001c2f09367248e1f9c6568dad0312035c25140079c6237bc6e2803309be0e640c683328007001464280011d0201940018e351d2a00cc26c80071b9237cc05fc18109fa179c9b54007800604d436186c5000a0c9c0038ea70a2613442798ea9000238d40198c851d2a3a0403290a302e6073407a8df31a6a179c02880830e2a4c4c3b187eb04261024743830923d24df470b4007800638d40028c851d2a136418f8e8100ca1afc36081350b3e176c27b80071b9237542798ea901ea17dc9c98aeb15d21f9c2d48ace800f000c71a8005190a3a5426c800100ca01544068df2800702fc0028c85064e000474083a700ca1b0c09a8aef09e21294003943d1baa144c001839b19ee33fc6708cdd09b20eb2001c135000a13c46ea8c850002000c0328e31048a54dc6f08db503ee015440140bf800a0e9c16382bd026a02fc71a824509e2167c6ea8de101ea07bc6da81d1150102fe0028c85064e00041d380650d8604d401981611d2a13c42528007287a37546f784f50a26371474c81d1017d0586000803300f600146428e8102c20e0c1d380650d8213649578789248e17443f380f51592058c25282c90baa520a0b1c4d901ea00140008065065e372427e80550a56058c12f8653299e47a2197c0f5000a019409a8dd509e63aa420491e90556385a0b0c3a700ca2aac07ac0f5000a321400081351bde37cc0c084f1069d03d60028c85064e00041d386c3026a06240be8e951b8a1294003851b2879) (ReplayFast.packedGroup 6 0x65418388770e3e1b0426084b90a7e227c31280cd123b033c5ec81ec913f1c7c48e91d10a46227a497c4c709821732195c32b23b1243623a83d691f738dc5cb88770b3e131c26085cd128211fc0ca830708ca1b04295849312d61f2c3e688b705da494c399879f125e0e1c1e080b503da2f6404c8123192e0b4c16c855d121a23ec7248b2097b3130425c801d002a038c79281c2972f16645644b5b89161b0400e80e316b517b62f6849896cb00040e24b5b893e48525acd195235e0d7c8e84b3585ba06b409148c585ba2312591c0e7202925ce2958972963312044464ac98ae221dc26084b9064e38dc38f8ac916312c86173831a963315c443b86bd123624541e591c6959315041bc4ac5853e3962561c56b19512afe23b859495030b54667496785a6368a4a3c46512b5212639983e6907b0b4ca94471f9eea0c0449f8301004e0074a3f8107129a005407684c10f2220f4426871f08ca2124072821726ba3ebc0bb8fac927f0b8c48748878522221a312c3270c4a3c541af83671e111896193917f0c4a469248cc3090251244672c80e71cc1242e18389188c87525c3e64459878a125a04ec09d063b0c247ba419fa48639620aac52b128d042e4af895b10910276485885308b2027417393ad1cee0a4c49f86a70d42259c36b409d90a60c0422c947f12161b0424784c7098212e41938027003a005419484cb004605541488293021608a4321879102a642f449f86a10d5210aca8e868706fa10fc227883d018e244418c80cf05960ea40cf81a121ee04b47198327063a3e3c81e91271fb23d24898805d01aa23ac117809d1b5d24fe00a84b902a6130400e87910d7a24fc044889f1dc244ba0aac85306021164a3f890b091e12e400a8e7705ca0b8c0aa90bd107a03d429e842b22c511664858a811c6611644354a819c66242c24784c1003a10b4246938b0f2251dc422884d10d620f40ac80e71f9925a617182931ced259e21f951c81eb03d48b2496386024a74376848d2869257e23f886292b7124c4abd24307cd253618282910cda221e6b18c56875b218c1e4889b075a221a487c2930635242e4a4894d12160f2444d83ad121d254e07f9528929b53f44064949929221724a5c13f042e4d7238ac28d0e2925261e28862928735ec18d493f864e0de429e8298904b0f1c1c38824927b0004792492b85da161c36a489b88ee226a494d2d70f6e0fc21d1c3c70745249e2c394649233170c0f94917a81a1a5247ac3070a9123c614690228f1f0b8c3c748ed8c6a234e1758256919f186490d48b786521644057923c91534874090487fa32a0e7c7ad478f843a0a3412b46f785aa368a271d107228a05f478f44a78a5624d426384b9002a008c059859b11be028c6478f571ec21ccc1cc813286570cac37b847508ee129c271878f07d6253448b8927079a0c9c00e8015235e0d840448f168f1f23ac47680e7122e0f348ca4717a4861262271c32b08ee009c00a80ef064e008c8038fff09c602cc797887f0c53244c05188c289c73ffc1939007065611dc23a82ed0daa161c807835d1232244c1e8891a894f0cac37b847708ea009c00a80ef08ba129c27182ed0daa161c8078fff064e401c23b84750c520e6c79780cb116e3da41db893e8c5312bc49544e3a01e3ffc00a802301663cbc1cd892b118e0b7409087330f9a125423f8920894f0cac23a88ed08ee23ac1ad86c711a612648ca87cd0f9e138c1f587170e661c1c3c783e7191e201c47a88cf0c52129c17585ff0daa161c454941f129d23b6073894c91a70f1446948eb81ce249a469c0e7127122de00a80230166161c257900e8def009c00a80ef06561bdc7ff88b38a56039c4ab46f7804e0054077845d0a56255c1f5849f08f225a480786f7115f25ac1e589468def14ac37b87330f9a125423f8946915b0beca09487f86ba403a195c027002a0cac90a82b31c861b5c0778d6507d6200e29589568657391c013801506560fac0778d6686573a4472384e300020ad4161887f100623d412a88af115a0fdc72380011b520c9c73384c1065601943c492b70fea37645b4928b084122be4a986c112b21304265894b0cfe54e2456c327114b399c723835d1d0121fe0008da9056a0b0c260801d100623d412a828f0d523a8c454879102f63762401c0011b52009c00a822b045e03cc6b347f981ce462a2b8c571024e214a2b8c8030ff2122c40586bd0ae20b4ca3b88b712ae21fc4788e5903fe4dea43fc2ef05e61bc42e188f0902f1cec21e47f986121f9c40187f90a7a205c44682f510fe1114223847508e614ac49a917111260a6c46f81e5053921fe16988030fce0bd43fc853d09421224187877b23fa21fca04886e9143492436982eb0c81226e194947a902f1f9c40187f90a7a203423a84a108f61224169888d10fe0bd46c894090dca23b42d8893c901b14ac44348038d7a0074194832b10061afc23a880d2886205c1eb845b0912049c42b948d019e493c446885d10d62124429846710570b649a54817889e1282406c7f9098212e42a0480b88ea201624584a09007221c35e85708ff30c9c1bc87e78d7a215a3f2c489082d1f863f0892f0ada235a3f0c5670ad2231a3ecc18502ee43f2106c1a9041a4ef23eac2ff25951ea623a8799891212823cac1ab04f1083675a820c8f17007400a80888ecb)) (q (ReplayFast.packedGroup 6 0x3a047008337000236a472384e7007e3a441558ec109f202fc2f393931bb21fac4169313081e020c0298d8689af0cdc7238e811c02058e0008da902c6135a19bce47066e3a8c1b48e80866f391c19b8ccd06d63a0219bc50d1c8e3a440008da9056a0b0c0359363261e359c12d83371d790aae71082ab1d2115c69348dd889af033c68544c79c0200046d4818302ee33341648dd8823f039c08f44b986021bca257c2bf0562094a236c003015252a2197c0e5065d0f5e00184f129bd0cae00892fe82c30e4c1e683c502c2303a194c65128710c9e3da87a083c311940aac7dd01631e0c254403b962a1f32013c46d0929008e1de91d68007000c01d401d85f600562d8941280070f5c19584c709720ca42b8849f093a005490a86bf02aa000c06585f90cc20ea42cd40038656000a00ac027002a03bc1eb85d5064e007401181e10162055449c80e711364fdc6868d531a9e355405985b519a50f5e19584af007615c424f849d27320f5a01dc03b025112be0138015095e15c424f849d01de135c073886a89af359c6b29214895f12bc01d8852895f21dc23284af12da253c16984d6895f21dc232871f09020bd424a87cb0f9a47f4399940b095d1c7e232890d23de1ccc58c92be8be7122c37544d7833e1f72257ce5d127112a6169932e82170c14378403b901a12bc3f4812710ee042c58c84970f96494c8fe85f300760cac45b888d10ba135c42292f3016a1f9c431410b8fd212bc09388770e3e12a446b810a8be717cc43d47e9824e119443b44af8be600ec0938877095e22dc45747e78b464ff23f0c28d24f91e2e24084d68dff0beca9346bd86022c82346cf932592451a314c2ff0a91189641993d68be7203401d832b0b2f161c2fc453f9b4a05e40c39104899f4f14490818502ee4392260c53d0d6112a61958962813b0c04376403b908200ec0938877065213041d483ab0952117423b855d013a2c6440184950f9a1ccc8ff93550dfd132e29e85fa8983049c43b809912be119416e948b024512a619483a911be0eaa1d6c2dd1cb100ee093887700762454093887700760eb425c84a90d7a119400a84c102a2151498786a92a06042a254c015004602cc3148f5a875b131c25c83ad10de165a1d6c3ad00760cac19391a723a646348e4835f10de1fa489943ad895200ec195855d0be60eb43c586248953157419585f90aba00ec26084b90fc214fca4286a30fcd0eb646189130ad6246a01dc4b9002a215c01d8151217900ee26384b90076165c42b801500464754059887f0d1a3d6a01dc86f10ae0054093887708ca008c05991c7002a12e40a890bd024e21dc1ad802706ee0eb446b80ed00760c9c8d78f5b232a44dc78b84e700ae32f21d6c09d099e131c26084b9003a132c3c883ad095222eca488898918f078c135486f865617ea42bc127129221da426c0cb03e51c1638286cc8d1b06bc463405b858e2d92001c05b000639d41de8d2a80b70cac1938e5b00b6392a058c32b064e49dc79c80b11ce5166685e83ada98e5362195c32b075a226c4064409830605dc0c28eec875b10241d688fa881310242cc84710d1a24d22ccc46f0813214c1d688770ae210242cc46618ae2127c065884c88131024330484d803a038c90a82b5058e00040e1468d875a21dc2b8849d093e0cac00e801500461afc9fb92150166038a330c3ad10ee15c42cf868d0cc2215c211888d05ea2134417873311b60e6c47591ec909b1b94242886e8a571a742fe440991e20cac1d6887727ee213429589590ae20e6401584088a5714ac49a49598ae2390c2044941a0f2421c0be8ede924343440bd911291e30eb443b8015004602cc5ad857091b70bd4a5e484d875a21dc2cc8570875b20341d688f10b3e119446d82e708ca0eb4478859f19620bbc17c831b109a0a340854915928224841e6891492830f141e48912875b0eb44a449319e520e6c7d94659a32a19648d7492fa2ca45341af915a923b44c488f835f224d2436073895891e30cac04e888c87f30fe41df48dba98a214a46bc2e311e1232e0d58f449167425444fd0cd02fe4212364c2f91961129e38b83e6875b0cac44d83ad065602742cf8973090211946588497053e1f3439988b302410ebe78684a71e210eb61d6832b86520cac3648877075e232c23b94af0752164404c895f113d232e3648877065622be29588ae913f119424a87cd0e66048c16e88d70796232a364ce37075e11cc36494b907ad0ebe195887b10c60f1c42e432b8656227c71b8ac9002a0ca401188db121a0ebc0e580b2921b11d448682b32491236e195889f10ee21044068329295e12643e68733191e2172195c89f098e12e42ca855d1c6e0cac43b802b12190cae1958f74894f0d7c78e432b9c6e1b04564812710ee1c7c19584a70aba10b4246802b2429129e1958127113e21dca4c84a6865738dc09388770e3e2b2425c84cb087e236c31d832a91b738dc09388770e3e227c46f8301087e1bbc323846508ee5214308895f09261f343e787330e0e1a3c46d8c8f1261237e26384b9157e165a1d7c6c10916127c26384b90b2a0ca490a83af1d561f863f0896b11be15ac49a48fb824e21da253c4c70972165ca3284a6913f2e5c094892f1c6e0c1c5cb88770e3e23ec36084c109720c9c44f891d0a820df248ec0cd05ca065448e489f85ca) (q (ReplayFast.packedGroup 6 0x22fc09a891b11b20d5c468896d0f9a0c54464491b85c612ec266868b123618f48be48c391860b8c25d84cd128218f4490917c928314f44a048c3826e04d446149418026006c04448ff8272006c09d88cb94ca0b2a076c8f901da033c09a88ff11963d2c47fc135035e06b484a48f991fe0b8c41d88f9108d23fe09b8139027604d41658cef107523f6479896f11fe187c4aa48f392a223cc30c88fc81db00ac0769226922b41fc0bf90be916704dc09a88b291c7427c88a81a91ea503b617181370026006c09a883b0632133c4718941019a02241bb8375004a004c0768137157e04fc48a8fe51ece3f4c7e582791fcd2afe09a909a92830b8c41d831911c623e618c82e3026e04d447c89411de205e486848f9826e04d44a08025002603b409b813f02ee060c48a8ec891c704d409b88bf11c638fc09a8137099e004c00d808906ee4442471c135026e133c09c81f9040e238c47c81ed03de03342f890e692a3186c3108950956f11c493986ce956b49cc9aa49838b220bb4a5f497380360094083496da3fe1ccc16d920692d705dc7e5496385ea22224afc2f1127124d649a8b1c929f03944794357929e1094214886710aa006c261835700260094079895f00f6039c4ac495f908e0b64488495992b2257c800836b1fe9257e1b083651fed25667688ecf06ba3b4a4a7c025002603b442382d901ca219c09b81351f8a3f3c48881791075252623a87df0b0a50aa4a1c929108e03940128013125203b47f9493985b24a1249ac8290e1a53da494c013004a04ec09a80ef04a5248646c891b917e186c46e491581ca22fa2adc48b28ed110e2b984430de210fc22592490562156a221c2ad05724924221855a922719e4437490d878e4ff247dc981078a260a478d04b1fd2043c77e48eb83e616f40f648df86aa1fd428483789187133c44748bb85fe0b8c18d48b7967a2cbc7418b3a915f07eca1748a9833a432a452c6690b8e53ea40fc1fb103d227627592509137200c37748998cf219d41aa476785ea1b7ea0491f109510ece35c83b3076a1d9c41786de911b0b54a1443d7832a49840f6922507ae070a43dc2d3115212a243bc0df2a2d21be24686ea90d70bd4431c2cf08e24a1242ec2eb0dad215e24584750dde200c378485385a639a472c484588d603ac49441bf837606fc16548418a16182c1aa48358a0e54f4a7148338916173a20fc17d083d02960d680a4905b528c1d5480d85da4ea49e892490af60d52401c51124921544226466d8cda1f8a1a9c07106a51fd62a8851306a91fb6214853d0d551fae22f84948fd3125423f8a388def0b549f292050ded1f9e3428f310cfd02462a980910721000e00192028fb7000ca5847d3800636223cbc0031a791e0e0018b388e83000c61d40bd800602f238fc00319e11c160018d368de7000c6964661800633aa326c003287d0236001808c8c0f000c303464b80061fb2282c0030a0916f600194de8aeb000ca1e4571800616f22afc003198513e6001949489b7000c2ba44d78006524a268c0032859131e00194148963000c976445380064b82226c00325350d5600184d08053000c014433785c6250a190c48d0cd61baa161c3632682157a15ec46309021c12155c469288109ce41a870d1b4509a62878db6848b00046c741db88e252f20b1c83b108607e441f415782ee060c6514065800236b46c78179194d014e74881631d463884354806500a600046d48e0102ee3764122842e80cb019402988a480cb058c7518e210d8209a41fb815700ca37646b68ab92a722ad20abc6a91d21019600181631d46055c75b850904d20fdc0298e671c4200046d486c50d861afc360889d156e2ae498684d11d7a134c72380650e924ba412f865f0d123b020abc59f02ae0b1c15e8e0103de076a134c1631d46014c7338e21156209a475b84ff04e61e743a782451bb2018c20f8e00848b1134229824484e71fd41a28dd900c24cac6c3426980062ac40b18ea300a6399c71080011b521b14361844d0d7e114c284889d156e4c342688ebd09a6391c03287970fea3764122d32b0842541c5b44065807e491c93a80650c42050a0b1ce9100a6399c1618e2102c61a845b48dd9055600046d484db00a6399ca9d85111d6e0d54740416380a6399c0b18ccd06ce00046d480311d820aac27d84db0a3e0c8409686bf0d8209a46ec833704e61a2c5a6824504be131c97493151d5a1d243a786510c9649d42588c1b0aca1f4a122c0531cce0d9c0008da9006213ec26d86c109ae13e432a824529c64ae495944f9a62a19445e142458342147c5a6868b06ce00046d4803109f6136c190812d0d7e195432694e30f2e1e6c93a87db0fd6050c2b2824504563ab42ea926289af1afc3608c1b0ca62f02263c6c30d7e13bc31d426980a6399c700800306ce13ec0008da909b6147c361833704e609145a685dd0bc63adc1348eac866f0d9c0008da900ae00c49b841638556380419b8e4702c63a0219bc0531c510b0e1af8e46855700046d481851c01014e0008da900a60aac751817b0ae10aae02984c71ace0aac7608e21000236a415a82bd0d820b0c286930d1d7a096c1178e4707d62eac74893030d522e9c32995351705014e26b8ccd066e00046d48e471d22380427c8ea32606361c029874103563ab47488e2109d242ba27cc4d7199a) (ReplayFast.packedGroup 6 0x4e409d863d0c76076231ec6bf2729076631e81d88c77157409c81350b0e18ec4778d830132070c31ec2e9003518ee2c381ff116a0bcc2ae8004804b239c0ff88a28027004c41f8137027204d442782e509921f52009c83f027204ec09a80130d7e0bb44c194bf038621642ae809908de00aca7494bc80270b4c09a8013110621cc7c284710efa1f34187896310be009418a8878899b0c1c16544c98196070a22bc2f50009076626484bb027204d40e181d9297d00de01b92ad25650d5e101892d063311bca5e42c3826e22cc12390dd02f6450a123c177030a4412012c1370272009210dd37b0245058e09b8135019e38fa095c2d308de0482012c3070d1d00867c287cc8037220c423933f10cd004e44180210026109442a40138042004c4418025003604dc09d81350cfe115c09582ad050619f4444412b826a19fc09588c1121217dc461890082570b4c1788da30cae22aa00dc883003621b2012c883003621b444180130255006e36f80138026058c323802106ae0a3c00d4013802621b4441401382c6191c10d8021091212ec0098025099a04ec09a80ef0c76507412d421b92c61a020b1c1630042220c10d82c28037122400d8025020a0a0210dc35705a6004c01280ef0436184412388ab1d7e3b04177922684370d5c09d813504b60ab4a3f821b06ad0b0e42a88828503518c25041638042058c1ab828f0cd61a6c10d890705e200842448013004a1f7c46480ef1095086e238848905a6004c01287df01de212c10d82f510f622ac14083eb23310a0649285f71199086e49b85f711c1058e10d81630502091c41c897109521dec8fe9439090e2512140c16300260094077884b05021df439988551cba25520b1c86d02c625544b8846b10f50a062548313116e081445c421b80420c2400980250cfa0a5c18c80ef109618f2095c2e908ad00d61db82c280430a04441865b0916223c2ad887d08e21adc16984c3026e04ac00d84cd027604d40109221119620dc42182f311560c3ca5e80050c22184c3bd877d0e66387c06f803501c2096c42582ad107e1bbc0d381af01360d6406386850ee642ec9c486fd04be086a447c88f119711c416988cb105223cc36548cb8e76058c70f488f827204d446586f90132486444748cb8e7620a49aa855d027204d48fb888f90f220fc43bc20928ae1f1a436c8f302c635aa42ac8671d0621f2425c13b026a4d8232dc8830502122c2618013004a04ec09a83571d36196c42586ef10aa4bec077825b05d2223c2388879284e20fa42ac28109163a6c4418357111e0b4c0098025026a03bc962825890970ab41ab848b1d36223c1698013004a04ec09a80ef258a096a32dc28109160d5c0098025026a212c15682e90dde2154077865a90ab006c26183590026009409a88c3294a03bc43682590d3e343c42a486d8d2e17f2425c3570986004c00d8025027604d4494884b01de096c3528d0f06b221560448f1910a9212e4948013004a04ec09a86a715191a2612d86a704a5196e350869904b1195e308877d10ee096222bc13b026a115a140c65706ae130c09b801b004a133409d865b0d120a3c49482ad020e0a0233fc2f505a611c433f483992c620e4444465b8cae0d5c32d82d310da258c444830f0ef647f43fb884a9193237445a88a7126520e6169813b026a11c44558d3310f51b7e1ab892905d218f233fc8ab241a21ea32dc137051e1b7a32bc2d30256232444482f50cfe20e44b7895d090a214c43584a9000a22ac3bd84dd23fa1b94a1c854d0cb6195c67a46df92e60a1a33fc88905ea19fc36f89608cff222417a84cd098619fc1698137027604d42388767115621ec308861b01be23dc12d82ad27b5232644482f509521dec8fe88c92812240c9f1893a919325743fb89049187122c3ef48bfa48253d2458c935054a4b42455ce93061d1a061698681061d225e78d906b021e405244ac4772659223e178884a8d1f170c0f7463d81da18f441f81290d1e1a06340877c8d1f0b44187831305e6258c10488430ab621e2340c7331cba219a31ec0ed109d1076347940d0625058e073894e81db03b431e8163055a0a4c4a1416381da0c0444484cd01da0c0417e84c30d02107417f81631076223c329887c911f04dc86d815910851ad688c903b04c2434220ec63d01da0bf4460841d112d0c6625d8318883b0bf417f88e503f21074149911a883b0bf417f88e503f20ab409d81350d6a107418b82548d6b04d484a441d85fa2414266830109861a0417f88e503f2242409b801b004a04d435a817b1c7e446c8a491430ca24c34082890306ea0ddc20e46b5826e437231ec0ed05fe210c41f884705fa212c41d8137026a07e40ac813f20ed068e2cf868d03a607447c540ed81da22c40d184bb099a1afc31e88fd1d79068e07681a3117e223a0d1c0ed11620d5c4618291117e1ad435f86c1026a225445a88b91156225c16d8463042e0be46d48e01034606ac3b98e9e918703b415a831a916303b415a890f01da0ad435f8ded01da22c407688bf826e04d47008dd902ee36a2458c28d1161115e12a845704a522c64588897099a1b0426186811172194c7604319899a18ea076c0130272006c09d802101da0b9c165802b01c6157436c80b281db03b447c8139003604ec18c88ca81db23e447f80ed1186235446e847105c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e125adc44121012d3610e828a8b1f163c2be827c95a3532c568949115352cf603c93d306f90fc630c83f0847b000411e48b78a6a14ec13e42ab81d20aaa1d7c8b7075d2ce61f1860e966b007c1f293cc964316343204b19844618f258ac45f08c2287a131c15904c517bea0d946b09711246231847f0b4e1244a7f85ee959b11fc1e2944a95930e449f64137826e421255fc09108b52a3613587f309ae07ba079c019001a03ca532c10f1fe5260e26b85f892e703946ce49719a4239724b7c46b11bd25b68f98d9291670bb42c388b31255258e9e8855e92c30b4c10d495d8abe53ea3d2c7a5121919a69e887412752181c33494fa92ab198c30349518b1a15ec13e494f885a44fa4a2c61f01d248c2305d22f045109ee13d860b21810c7e26e831f2689250e39991fa928311fc517493b890e42c2403c2f505e22f4a313c4dd0c4e201c3e147f38d8649fa3e0c2f5149d0c7e3f987c080170c7c0054615863e18520aec31f02b91c0618f87008f830c7c3e047c3863e1f0a37dc31f0df524de2148e96926b0b9462b493381ca039c5d0440b88d21884205492d88e610a4402492986f2145c687488985be2222492cb310bee30c23c7c78f1c3d1f9e68e87e692430f9c5d6491b843a206a48ac619279e4f82473d0eb2722429246ac7c7240a338a464c6690be5222e176871e910b07fc86848838ada220a43ad3e524821faa434c3cb0b465312410c53d104121861e5952290b718d4a814851898214f42fe93050bf6144426d427385aa09cc9ec464388e21cc440e8b3526a90c96321891e86470264a5e431f863e2354428431f90ea11941928323063e221435b886120350c7e445885b10ea119418f485b90ea216c24c87cd0f662324434485b88f60764473885a9117222c43a848108ca0c9419186b92035244e35786b10bf218b429884c6921f14e42fe49098792124a483c2252a292416337866504f9240e14688ba92030f8c6a148d3842e314a221c5bb088521d6469887491ff06640cb93cc91fb14f4358864d2545218623f886091f316fc48948f78b7e0c8245fc463117e1e1a18fc31f064a0c8c722901a91e7184491148ef8d4e1b5a45ac28f1169239e4698875078a2182472c5b10dcd1e3e06f878e87db18b426b432787420c9c1f648e18412348464748df85a64dec64948dd860e1c7a409c20305aa0f1c2d3881291a7234c46ac8d510d1236630f884491ab0c7c192846b01ce149c72e48d3824e21423dbc7b71cb1234638684a8919b159c9aa48c988d62322465c3050e3d232618f832501ce0fba1fac2e325c90fce1f9843707e91f663ec8914918306e434048b98a1e09f2189c20b062522de45b919d06c246f245bc36d06ce461a45ac21d11a522ce0ca862a914706544858687019619a433184db0391226e16780e51cd2047244cc57904f90aae58e82ab104e10ec3bc87ea911f11d436d4857976a2ecc6358621190d076618082e708ee0762427c19b012d212e77d910d02fa438241dc0e501ce2e4a0b3c4ef0aa609f2009c01302cd2036009884a83b3004c0ec463b802618ea32bc0130cad196e009865a8cfb004c33e47f580261fd2401c01311311f6e00988de8f07004c40147418026203238fc01310ad11b6009846c8007004c001466180261f6a304c0130c11193600987828c97004c3a040bd802602f2303c0130e3d15d600986608ae3004c326455f8026181a27cc0130c95136e009857489af004c2b844d18026157a263c01309f1130e00984da8977004c26b444d802613421aac013098d0b0e009844c84fb004c1aa4029802600a20b1c1bf02a1017e02f9330827309f436b413783063bba09ac17d1dc503b60c28fd0802704d407681a1027220ec0098162826b04d441d8013040a213a09ac83b0586446c09a86a9227d04d641d8137026a38fc16184c3097615141bb913e827304e409a930b01d922262b483cb08c64802441c0a31ad2323a01bc08b006d05e687590a502f23c1a29fc53f1b4a42140c090cc90fb122421287de90f3186c90d487385d23cc2436c02b05951baea0d946b0dd5219e2fd85510bf9217e32893c1281103560a387d28017035402c800a9023118c30d88110f0d2166125908890ab01149e5484b82321344a6d4847aa3e0f9a421c47f08fa2b321ebc5671b0503d607a90bc82cf0c0c0ca81ed02ce1afc17683d709a2046498443d785da1afc181819529b649fc1eb48419fd6043c77f41bf800206fa08fc46b023d0ca62408328907f000479b441f80aa107a09dc13b108120e62f893ae8fc30bf43f042c986ee0b220a2c4e702890b1e15c82c681230e9404842b589da4baa02dc2b500b520de0008d8a8dfb000464f41b385ae06ca0aec12f02b91bce276938c85830b046ed46df800237d2347c4e91b8d1a060008cf88cff0a448fc42c7858e1bca33ec48d251e22a444c465b891a22643774657891a18ee173830103b10d5e112860e83b3226c94e4025860251fa00dc0af1b35004e41f81390276004c17294bf0aba00ac00d863d062e00920d1c1a31f56073c884402585ca250a00dc2e5297e157409c8135038602646c18882802720fc0098135297e0bb409c91f70035004e009883f027204d4427863b055a0bbc0e18099004a07644c183570632239a012c139026a070c04c85890632009231dc55d0056) (ReplayFast.packedGroup 6 0x126423083a10b0e1f343998b6f0b3e17d21d0c4990f9a1e7c399846115e22dbc1c3859f0bea157456183a08beb1d1ca4285f501e22bdc351901495ef039c4dd4a0d811e2bdc1e683c514192cf6647899e95ef023c19b4161811e058412084610b9e475c57b8a5d1722271a57bc461106a2b465de89c0958726d419689ba829711344a881c9038e0664258814b04f9231625389de82eb05d420b47db8a6617ea2eccc8f135905c60b889c30c4a129c4d881d391ae26ba0b8c6ff29de296432984a713de235c4ec40fd991e269a049c113022e03dc07e80f908421bec323871327fe020a047c24102e2023c21387db07a20f1462e8b6d188e12043f585d90f95023e7ba8461048205c41e281d51472231424082e7092a1f343998af105f653bca0986470b3e17ec2fc85330aba15cc263802b07c607441bb81d315860bf43f98093011e0342561c48f15a22cf414c8cba83a712ec6a141d1a27e074c0e88fa729e6440a462c2e7124e24ac2c384470bf217f42cf822d0a6614e4a0985d30c820bbc7288d7683ab0f441e28a3282e309040b884270fb607542308481092e1f2c8fe85cf106a30345de91e4906b120424b87cb23fa364c37f8a3283ab2b0c0ea47dba546132c2bf822d0fb507560ea8835118a3172561cac30b0e4a8a561ca39138e20d62e78a5d0b4e4792127d1d715ee44da0eacac3170105c61208f7503aa44dc1ad824108c20fdc24c91c70f9a1ccc1278b6f0b3e17e42fd858706ee0dc42998f17235e4654019883521f653cc0b894dd01a12dbea09829f05f639644dd424f89321f3439987cb24a6471c89b8a39138e093c2cf8af783a2074c2fd90fb29e63e8a127d1d7049e02d45228cd3023e145404c8c0f06ee03420eac2e709321f2c8fe81d5181917668fe8c1083ab471c2e791d708c22dbc5bb82fd063644dc46b85d90bba03c48ea91d1201e13a419781d517b12bc66478af095872dcc5618af6918b23145954c078402301a67bc47f08b12ef65de89b89823364c5194b7789321f3c395846100f633dc5bb85a313712dde6088b7699ef1bfc2d38c4d1823039c08b4b6f96de2e4637f8b90981b28cc4e08d9314b92dbe5b78bbd8b46271a5c8c5a7147109061208f75091a0c04377929d0a224e2c0128cf7079a0f140b08c11181a2ef436a88d3172133de7ba802504820cde2478433238d09067ba81f5891a0c043778675253a144467b848d06021bbc33a8657088e4a74288802505ce1afc0fa9339096a1564a428641059608fc120823b066d33de64f84c7121d32ae4a88d5929091836176860c82c713c40b1445988c21162127c3c5195508f6127823c90b70a4c42d486188fe21821fac2fd07e914be168852e99eb0bb492b48b39b3e22ca483c667120d227634b889c8767121c1d948ab85a622aa3edc5510fb502fe1b780be99e70d9485a4b4585e60bc45a24cf183c228aa677c2f305ea271a676c1e110a6291258ac9b7162a005451546d588860bac67084bb08821b542bf84c71006350a675c853189533a64d994ef141113ce17084f30f9907760ef83b903b933962d884652825338617584bb0dad1c6e38d847f1371337625389ae99b3065c0cc839099af0ba414d894299ab38bc4014c419926272a59dcb3b0bee3102669cfa321f6073c89b4cd185d2250a62fcb290bee317a666c2f3004f0b4c0134cc997da3a0c5f34cc78332196a5c2c0e71709207e168881e8c4b12043124cc58b4a2faa5a5c2f105e62d2a661d4c9198318bc31b827c997f46a48e5835f231d250e8ff8942895f011402184af1b9532f6170871a9977446c875817d1e0d2cf68518da728c234240b6843300e62cf20c3c187212932de36f824b0da9326664c90bc9287500c4a14cb58b4a22b2659c18902fa4412658c1890306433264fc5bb193d32be2dd827c94cb05bca0d850f0be91a3653290528347068c3464cad85ca161c49581c9038e0ae442c831a97b32f6489b4cab88fe4ff2654c4b10385329e2a885090be2172a64cd0f719313296283834680b7016c1728cfd0635328e17285cf0d820c0418d81f5053206647094c9f8602196a64dc513181d326686a817b22612a86a488aa083eb173c10881f4992f523c36a4c958d02070a3fcc4650ff131d656f949115392dbe63a8b6e990f13a496f4c85887e4c6a63acb7329222d1a635c197012d1f664e289af28d2270a0bac1750831164e0e48bf70b2519963ec908d21ae05ec89c460d8cca183261fcc2d083530ee97a81c8986343748a1817b21291836337869b1861115622a860c9863254436a4c2da53e105a60dc19505ca501c91d4431896610c2607c5fb10ce174a305c2ff05ca4bcc3ea860b245e48b47bf84528c170bfc0ca8ebb25e600643054c0ba0123c4c0879062980f26444bb86ff131530162208b5b24ca105a5fbc1c909e2070a5ecd0fb02fa3c5a306c3e30c1a35dc13e44d589aa1faa476c63517b223b25fac48d28ed2f6692a92a697a712342bd858d0e0a200c9474bc38882335a5e0c9510e8d2ed617a82f113e92ece6268c4927ae2f225d6c2f105e62d1a5d5c0e718592e5e23b86609727181c33e486f90de483c20b44cd8d8206542664b8b9dfa438c0be910e845312cc25b84b504524aaa5c4c70501192e0e2ab936c96d308443784b6596ca2e24602862117e92d965fb8b8b0c32)) (q (ReplayFast.packedGroup 6 0x323c07e8881051a08744ba85230d261a5432386112192095c92a810101dd18a652c83251351052e52d8325135502d617f846105ca06544818a0d002602d4062880d0c7a1fcc111814b02d218a42cf8891092a27643d289d0941b22444ee4947917624366b78e490aba16340158d051a3a113406288ea91db0bfc246929d0dde171c3238675195517a63238611251e24042cf86070bd205249634889802a2fd433784611112298c04985d90fd31ccc3e687e89113118424088450e361f343998c8f110226a4a4888d7132d22066498c8f1329211624082ff08c2065438d87cb0f9a47f43998c93108a220445d888713e64f5c52f48878b0e3922440c9c927ae276a422c8451206277241ac8d71069211600980cb19e920d66498c8f15fd19be33780150b5a00942fb87f9135a265424083e70e661f3422c899e8ff30b9440087c98f9a05c438dc461092919be00a866f0e3617dc4d383d10eaa233238dc2e50ff22112337c01517ea00543e4871b0bee48844ca82e3135a19bc4cf8481043a0a34a3784588e370b943fc871a8f931b1c00a883516761f2462f484588c2125424c847f07a228ca38dc71b09311f2624083c50f9226a241ac73905ca1fe422c8a348ff320043e647878b4e07f4444477787a21892337c461133e26a44cb83c50c49183652c8a3f13b2234c4f744f3891a0c0437786790cea195c2238cd512a2066402d4491891a195c223929d27160094651443b9d7210fc22082930c5e18d41738bc1127e19bc15b86ad11da143421040939256161c5228611087628e423f83c50ff20264049443b948a039c4ef80f119260b644228735122210ec3b587b5128e08dc744899103060e647ef415f991e028c0af4021884e008219bc981139e252c4f2424f8e660eb210cc2fd0ce6221a0e8c1d103eb03c480a416185ce24ac2c38d9f2546058415c862a82c324ac3168927087e11049e88d9f05ce0c6c9a8860d0d4e066420b81610a2609f2049c1c7028e32b2047d243075900863398092802b023c4db8015011e3dd4279808f0042086400a8021011e3dd4514809b145607d419b4219943a289c512809b130205761008490813728941e58a1c802b008404789b708ca0bec00a82fb18461694a094021811e26dc7ba808f0042026c50e847f1456123494e85bf14521b5404fc891139d026e04782fb19ca2872010c08f136e3dd4047824f09e6093c010819105be118c35b8f75011e287423f8a2b091a0c0494e8c9f27161bbc2cf84d30c8e289c4f282f7092a51543e587cd0c261d6c3b9873323fe0864a7586cd0136027c2b281ad02ba077a010c08f136e3dd4047877709e63dd404780210eee28ac2468301253a16ec9c586ef1452267466a8b3c8eef0bec36e8b151439008604789b71eea023c127802109e700945154021849e3dd40478463145628744ce848d253a327c23f849527162cf40a48020849f023c17d8463002a2872049c2910981023e049808f1eea13cc12783c5004a28e2127c08f01260f1451b824f012513ce1e28a3709e61c6e1e284fd9d0628b2279c46109fa1f3439c8494849f120423084f3092904ce53194451359024e049824f011e27044e282e10e35024e7ba8093004a093c04784610266125c0b8c47f090228e2099c4610f9a47fc41a8a0c814316c451940938f0e093c099808f1eea12643e691ff014211fc04940a19466233451b409382e212341ad84990f9e1cac3e691ff0e661f2c3b7925308c22b0c1c38af714b627cc4408a430b4e243407387f91cb20efc05b80a105460a8419c877707be024a57bc8cd0b7228fa561ca370b7228b240dc3cd05c2333c23cc4a713b1093e0478f75049e11e440d8025138d206e23c84990f9a47fc4e289c70fb25114246929d193e2e444c9447988c2120424b87cd18ba2dbc5b982e3051a087440d89c4849f04cc5618f75011e2bdc5b684990f9a47fc24791c71d0239f41278479181a123418086ef080a116c3758b8319a530365308a6327c229125b6c4990f9a2db438a82e3051a08746064b6d85fa4a944624af789321f2c8fe8f75011e11846c98b6d09321f2c8fe8d930f9a1ccc57b8af09587109c8e341339eea023c19b8ac30266317639989c5191e33744c98c2d85c63046149894295e30f9c4e84ac389321f347ba8337004a023c57882e3127e0a4c15b8ac3181b206c5314ac389321f2c8fe8ac30f992bc60128af111892e460a48f849703160c68a4b778196334a59ec2e5053239da3c3cf75011e235c5b788d7271612643e691ff0f9647f423087871b262cf25b9c9b10c4a270a5b7c4990f9a47fc3ec478794c2298c3c389de96db279c3128a34967b274451b878714692bde14682e315852bc624c87cb23fa364c25389d095871ccc6c98b3d128628da0b8c4990f9a47fc2308171141b298c4668a5c8f8b14546b0479f931e23344c543cd894e27721d0c5670ad626aa120c2e70c6a1d1c6cf893f05260adc3e241d18c6a0a4c3574161924e389c220843f185a2d6a047cf75141a0584047824108c207441e68a1b05ce4fbc3a694130c8e167c2fd85f90a62131c317862d01e220ec59c9015056e1aa418d41d1941a3dd40b0808f048212643e687330742074425385f58bb2367c4ef41d189321f3439987cb23fa118417d8d932826167c59e892b1c4e1a8c0e843a1938e) (q (ReplayFast.packedGroup 6 0x1f348fe873323fe1fdc07e89ef191e0f4437f88cd132e26c44f9860d0eed03f62308481092a1f348ff87330f96494c8fe8c93191e03f41e883f9119a1e9405a899e8f4b118424084950f9a47fc3e591fd0e66324c07e88cd07a21bfc4e293ad1386502456289ba81fb1ccc07e89d905ca240c14689c11286375c52d93ad14b117a624085e9090211843d28a49123e1f3439989030bb11e962308a4907a21bfc4de43f98d720e1c2d183f9245117a623085e90d8e29244f583d10dfe52444de860d149517a623084950f9a47fc52488cd1499176664989d483a71fdc4d88dd713e104ce1e28be88127005404981330bd2074c2ec86438f7e1f3439994ac8bb32fec5858c8f0e661f342ec41d388c222cc4ff87bf0f9a074c3eb45e98c8617a2341c62b0f7d17a62d684610bd118ae31587cc8c8716b445987f9149a1efc3e683cd0e6607461e28af08267024c247812903a21efc3e68733191e190c099814b135904ce3e691ff02660b944008a628c871efc3e68733191e1f2c8fe84610fee1a0c32189968d070b94400884483a30054527801529aa11840e882e702964a1ca4584611926323c5988afd29220a3458141d1a9aa11840e884950beb1f3439988ec83a311840e88a4b292227aa0e8c2e529aa240c38d87cd10022832049c093002a07422ecc7eb17e1074623085d903a2293c3df87cd0e66324c2fa41d188c21a0c0e887bf0f961f348fe87330fee324c64789c91b3e265a0e8c48f0252118424789bd14760bec07394130e9a167c32384cb08560742341c48f275a04a22ecd4d508c2176452787bf0f9a1ccc8ff8c9314c604cc5048c2d13bd176623085d90f7e1f2c3e691fd0e661fdc6498c8f03a627cc4e48997185a27820e9c733191e1a0c503899903a63102341c9350c87235c44045d993fe118424a87cd0e66324c64789a305ca293460889d483a70a3c66840938c86005423094d503a61a0c24a87cb0f9a1ccc3ec87a5012617623ecd1fd29222492341c7d914c1074ea6a8461092a1f3439981d314121184049883483a7535434184950f9647f44488b110ca2375c0e98ce89623123c09488d7085a2e840788b228d07292c3df87cd0e66324c50288d713b5190e00a86430d060424a6a8b1114c2293c4fa80ff0caa41d2588c4610fb2524424a87cb23fa24964f58dd713611f6652587bf0f9647f43fb89f08c870054321846129aa1f6424a87cd0e6617623ecc4610fb212543e587cd23fa1ccc64788ed1bae264a476cc8f13451f663ec87bf0f9a1ccc64789a88fb3249463e46c988fe3142321c01529aa11843218a631412224424a82e513be1b243e6464388c212543e587cd23fa1ccc8ff8c9311da2c446eb89b3138a190c3ec4b1193fe293432189d491db281452f864313b51b2614689428c870a3466846258ef6190c757456385ea28aa24bc2f113c9026e9218314804333c44fc40159eea040400a80251456005423280210202289404d8a1d062a168c3e686c90e66279456693ad0ac5005600a80210202026a00acb11002a00840808a251456289c50e849908fe1f343e7809f0e661c1c1718497145223b419b4497a3fe1f1c400899c866f26741d68a1e804300545fa81011456005458a802108ca16b408084970c4a0cda24bc48109aa287a010cb15092e040450e83c90042282a58ac101162200545fa8a2a96232c44080846515fd2c4646b81010902027a57fca272922279219bc337133918960a58a28892f189400a810108ca16b45fa8a2b0902125c57bc7cd0e662b3664989ce8c4b040400a8bf5145611945668a270c4a27922b1c7cd0ac628a2566c4811206027a561c7070d25251e3e68cf69113269c2b68a5a8fb70c0c97245c18b821f6a443c2f514c1212606180c5005104060808f748faf22cc3e687d710921c345da92bc90931ccc5038d8118811f26183848d28e21bbc33a85c70d7e065417687c912a24d323f9c4a712f11f261768307032a35bc3e484470056536c2ae80ab23ee1b6c04681490c62181a3e4c307032a2f4c7e091f7015605245c447a593ea28241788cec8f3f323c4cb4717991e2c4472e8b2e8cdf4ad44bd462993d252445204325931a04fc4d4410182020094337801505fe0c943068a5d07a224fc462460d89020bfc30693ad127e18a438d462b8e662202314c4610f961f348fe8733192627644e492b515e1183652d891f0b5a1f3442489dc864b0404012866f002a05c42d6802508c20c9445985e991021ccc3e4432593ba0f9c39987cd08b228da0a5c2e7250e0bfc0ca892b0b0e221c31541018cde005444482ff0202052c19285e907a212643e687cf0e661c1c2ec8c8f091a1bbc323941f12e917a607e87330f9a28fc5668a32864b1ce4314414b8202052c17f82e5032a0c9435f85e90c1a0f4424c87cf0e0e23b44a388c48c1b2974279860c8bd3296453083d109e6129c4ed4325832a0b94080846114c6296c52f8a37091a0f4418a83cd0f9a1f443e791ff0e121c1c3cf852328ba17a4349414b82964e2c52e85d907a21c5a0a5c0b508fe4e2c51c410188c21204080814b0eee18a4a4889ef064a265a3bbc6bf09020bfc23082e5032a1ddca488891128e27223bbc46114b227c41e886c90b4628d20a5c46114b627cc3bb8a5e8203120417f8461016a052c1738629092a1f343e787330e0e) (ReplayFast.packedGroup 6 0x15861838669087e51c437785c512c5153e4d283a314610e261058203150d064e1c485a10ac2064c2a7467787c2236232fc6b90ca20f843ba86e687e30f841f84643890651e231ac2eb0e3d18ae08490448c1b4f541f08816861b0bcc0ff830c8ae3122c18287e30de215c433b867b0b7617f4643827c8beb186436745e98aea1f8a2ecc631098d0d4e1a983508b9b16fc464456b814639c464744bba42e08da1d1c46f0ad6028c64787a30745129e176858d09d61b6a252c80d001a065415d880d0eba503a23cc29d0fb60a6a1a9c353086d11862ef917a88b306541818b18886f144c93481f087f30e0c286837a87df003406343d18bce479a1e6d1251e960f161cd9136872f442c887839b1e8d0e568ac8f55073645aa19bc4ed04b50ca630d88aa863b19ac2f9426b8c8a16fc2e1894d1ac219fa07ec26b1925027e21b870e804f3dd4010c09f004203f40138015091e042451082a320d625a421642a381fe27920f0c0e501ce2e5207ec48f013e02c646b8128813f1194013801514422bdca7a40218042009c5154021813e03f40108027002a078401d8bc7176e009c2328869178900ee24082f90cbe02c421b874c80430a8c18e80fd0042009c194839701be1194a7a803b13f10ca623289f91056273a18ec0fd013e009c18e846529ea1f2c3e691fd0e660cdc328832924522f7a19bcbe51cba30aa18ecbe30ece30f2151c0fd013e009c00a81e1985e2f842328869183d03f6013801503c22884013848101fa10dc05889e481fb53d407e89e483c3027c01382a3144a1194a7a87cb0f9a47f4399878b159a240c4db402188ca027c01381e129ea28943e587cd23fa1ccc3fb878b159a27944db8903004107862408027002a0c7461940b18fee03fc1fc409f88ca0054013809f016253d43e6873323de07845d540b1986a120461380b10fd50c7626a8c26813f0a8c013809f08ca0c74a7a87cd0e662b346cf8336863b1194a7a87cb0f9a47f43998acd13f228ac51482e3063a1fdc4f2431d851e246a04fc02708ca008404f8aff1455027e013801529aa235c04f42a3802a009c510427b808e43fa135c0e51d49057e2b682df02bd098e1728e76826703fc4f0410d8886249c2c3892b021a04cc2ba421181fe197c9094155938208244c9413389d617f2013c31d004d02d610885cd0a2a1f82013c0b5002a009c3218b0b02aa323a013c027026602d400a826308c211f424a87cd0e660c04247826b04f641ac07f88d70f3d09ee49f842c84d70b8c084832b043a0a3492e4263816a00544a085f50e3507561ad92dc826702d400a813308c21a0a099c94107de1184315411585ee098a05ac0b5026604547ba411f8d820c1c6b7819505d2242ca0c80c3101a1134a508796822b009c00a848f022a09ec0ea86fe822b1184135847d092a1f3c39580270602370c08a80ff023d045600a8109208a40e408a817d11f6419a08fc46108fa12543e687b30e661f2c08f89e884d7009c00a848f04d609ec37f83d1149109ae01380150602370c135426d9256249c22184bb087e16fc94e426b93d626f45178987078a056487d4133802a04cc05a826d04d6118423e84950f9a1ccc013801504f60a8a135c027002a09ec4a0846104d6116213dc19505ca0c0436085c311ea52d437688a304f61332136c0b508c2005401385e908fa12543e6873304da0a8e084847907a20a8c07f90668547324c4e4426d88c211f424a87cd0e660b941808e7715e20f1413683cd124e24ac21f929d0dde16fc97d426d88c211f424a83c519ba1f348ff830105c21b346e18b7710fd09ae3e687330bb107464818128816b3dd446b8015016a04ce099846107290556399894717d102d60e88027002a0554013847d032a0b94136826b0d8e02d2135c46108fa12543e691ff032a0b9413681d5103505564a0819505ca09b436084610e361f34399815512420f1465e84a715222ebc00986bd264e03341358bd884db1b042e18e7729f652d413641d1804e00540e8411f87c2396408f80e7054504ce5c38133094d074623085e9072a24d40e8439588fa12543e6873318810746230847d092a1f3439981d1072911e664989d8872b118423e84950f9a1ccc3068cdd072a11e43f98201226d0e56172846108fa12543e78707072a0f3449385871256043464b860309490e5645f839513a5183664989da8bd317a44a0871a8bd31f3439983e713a912963238caa82ab324c5cd41238f9e1c1c3e887090a4612946cc8692812714443f3402782aa024c00a80270246118423e84950f9a1ccc184871682472ccc3648c8f0e661f343f58c66804f118409185e908fa12543e6873305a6396401382f117a117a6403860c824711842f48a4f08fa12543e68733199a18d435f82d3024602644e394db03c918d6230847d092a1f3466682e914c620044e3460d90a6319a2f4c4610bd211f430684948bd311845d88c930e661f3467b8c5088b3247c22c8c4e82ab055404943ef88b21fac621415588c205521cbc63511690a8e1f782a3072d0fe632f943281fb37c43e540938126123c07e8129002a1184a6a8495091e0fe42f48a5d07a2183437fc5ad085a471a306c7cd0e66324c4ef45e98212118452789c714ba0f444fa80ff180e41121fcca5d07a2235c46240fd812600542478129090211842f484950f96)))) (q (q (ReplayFast.packedGroup 6 0x119452f8a3707960c54091898e8b0f296452d8e83147d13f62b08cb5296d067e0cf8a3709fa28d20cfc861062a023e0478a428143005423b86570142067c00a84770cae119465a86bb1359067e00a84770cae067c050ca5d05f611940509412833f05c423282dd196a12540cf8a448ac3296c65a8a6289ef16945194175a4b605d2279c48114c1043617493f3015e2e04086449185720ab49f943218c5e19ac47b83210b76330413e85370d55113e519847f09aa28fa223c46308be290a21dc43b040607ec4d3443b940607f44cc4439a9fa009a150c9af05423dd44b489c70902008410a89c509aa26ea200c7eb13750a867ba82a113860084a7e840085433dd44e180210542100621c89c4854311944e084770542271c24084950f9a1ccc4dd89c708ca396414f8bbd28250a86a988657080218444de82a1137510e674189ba880327041e589b887ff133c3918e228553109c47e4115855204521f7c3cb0b4e07f42f643c181fe195420043bf81fe195438787ca8767123c219913e816b02d42ac83f4871316c4662433d87660ffa18fc5a717dd0af65949491160104c62408465092a1f348ff94130d720b8415e86cb02620c7a150c0e7265109b60738c46849f0ba42c493f303325494118c5d30a1217f210ac4771d71077e05785890755062e2e185fa82b7056c0ef84f7031506de7858f12832710e44d24161934a10e44eb414b801e0fba075c087010a00a205cd1b3227a47747d28ce7238501fe07586bb00fd02c60db87bb1f0101fe03f80eb05da1afc09480b1032a22ec17f890c816303ac09480b100fe052c6cf874710b610ec14981c102124fac8238f33207602e41cd904a829701fc0588129029627b44df8a5714a6262451e8a311cf6194c24385b10dce20bc41887330ee2396415093fe829703ac71782ed0d7a0c04279826d013e370c6f18cb7085a19944c4411385a6397490e830c821b0ae466340fd8a2209f2058c0b100fd02e661b8b6304022b0205bc0b707122de40ff8ae0816f2d445fe82011551027e223844f0d0652d203fc9d700fe04a4075814b013e4eb42b0819505da27b410b82d9147a26249499327027a1324305409f93ae027c05b812900fe03ac0a580b913da0be45288a23146211bc127409f816e01fc07587c913da294c518809f148d02de03f80eb032a073417686bf0026031440686c901d604a403f82ff032a004c062880d0c7a08541768459089a070c09e8a2308de4d7203fc0eb025201fc9d680f1016e058408493eb1f7203944eb40b781e2275c07280b70b9e295c4df8a510b4a3f841008988816f03949d68025060204249f58dc31f5a27b44df8159131101fe094807f016e275c0758b3d137e39ec07580b90d72249c22e858705da27b410b867c817308c464440b793ae01fc05b89bf14a627b416c81d70e624fec51140b794ae01fc075812909224fac4eb86d5144501fe07582ed00fe02dc2c3892b192e4c5c2e98596816f275c511807f08de324c39891fd14a226fc52b8e6d1b4101fe0758129271604344eb80e5144611bc6498a51137e21c4518898914a6291c3988735070e0f1c2d385230906494c0c9872b0e0e0f041df80fd022e02e405b833d022603ec03f87010c2919f607282d926ba048409e87312522071225dc0cb0391044e1fe811285af0b3c25d830e849f4cdca0541b5a9fa04a2075c24f036a03ac120c2eb1b2d06d60da89a484230bd442941b581d6093c0da8241025106de2428210836b294c51e824f01d604a416e88d70cfa1b4c398873723fa1d6434882f90ca6244451180a305ae0bfc4c48a31282e121c2e086e70b3e17e4697855d031e06d40c181b685af19f417c91fd137e0b5c518469181d604a446b89ec8cfb03ac127867d0cc2295a33ec0eb0252235c9f582dd2a5228f216bc48711c908c65eb88d318dd03ae4d289d7049e04a407594fd01ca085c16b86d30e6a1dac21c823081d703ac4f6409f81fe027a075c24f025226944eb8989027e0b5ca7e93ad01ca1b4c39b87350eb21dac118823705521844a42855d036e028c61c80eb1851093e1278a508c730a3410e94b30a8238ac28587e08a9f2dfc5eb815915c9027e0728d4d0caa120c07e809f0e4d03ae30f80eb25ae48e4a2d424f934a04a437682ff0cfa24fc3488a570a9e27b4518824f2569153e094867d14a6153c23b821d051a262492f82070a4618e48898e2b1e7e1f82127ca3d049e20ba376c69114ae26fc2d281fd0b9e451a36ac46f01f91b4e1d68c8f18511a464d286910da628f41d680e70e6a1cac36a848d03b2153a369c91914011a4605889a50cfb275c2a7847705ae04a4a9886111312039409f82370eda1c2c1d68a3c8a9f153c51141a585e20b4418581a50ef9185630a8690834b039410b81a4887304fc4c441b3836615e42c58b93100618c448041b388ee4fd466f8b970c72171c33e41a58ed21ccc090811d046208d421c81af034a06ca30ec5750da502f6183861d0dda02f415786ff0c0e22a413e46ff8c5a4a52376c4bd0b8e257236dc7330efa338a2bac5790b1615d236ad3eb02251b362c58b968d9326fc3ed89d68d071e0c377467b856e19a615f822111d5198647c86d48b8b1bac68945a18ace082c446414988de2582046c2ed032a071491283070d8235bc0a4808d0b8e171438284470cc1) (ReplayFast.packedGroup 6 0x4782026c2ff05c60c6c23b86d70c7617b4318823b049a092c224860701ba16ac236804c811f00ec247842d011e471a01dc22b002a00ec25c81b3091e05ac21983b30a8e171c0cd91e082d708ac00a82ff0076123437786470366119425c816b26a634946db80d106fa026428f86550cad061e89b90bd03063c5a0b5c03b0456005417f93df091a1bbc32381b308ca05ac28f93e7113a20e432b83ab0e66032c0f6819f28f905ae01d822b002a0bfc24686ef03661034067882d048e171a01dc48f007610cc1d9854723c2061c259846502d6066e0bf8189220636dc78d418788ca01e40b5c2130bce193a03cc1850312431c9d98f1a807708ac00a82ff05c60c6c01d84b3245a34bc03c93530f2236dc990837d193a1bcca3e4079833607c201dc22b002a00ec232816b26a638ac2cc8079019e061c0f1821280f308ac00a803b02d638ac9a982ff05c60c6c03c819d019a0df20ced353015203440758dbb25a60f940ce84210b2a32120b5c465033607c40b58f71019e158422381e38c9e0f2c1df419b819a066a0b5c1f124660eaa03cd301011e054489b90bd042605dc0c290fb2656474201dc22b002a0bfc171831b061202a435f86d908ee1b5c2ae85790c6208ec126824b0056338416583490076519c075804d019611b40b58078809b02a407580d1018a0134014403b8aba00ac1ad81cd041a16f40f1808f238e00ec1d28406811f11940b88649092a0f2c047420d841a032c06784fd06f908360e6819b019a13f4123898508be193c1df83cb0419066e0b88465092a19243e5808f23fa174c1e58bd88153066c061838d0152025a334c0c50cd116ae06285aa8cdf11f44a042159086085426a83ad14ed067e06f84651c3e067a32ac73308ca195232bc7cd101e12543498738881b0df420683828cab1be40cf464f95d62a84573464994ba27bca488a58833f296c0cf89aa8c5315a46c145c788ca262c0cf89748973171c33c84b88c2b11b4071460b88ca18a452245ed896612d436645c9893617222e9c9910cde262a123cc31048e227a2d5d3dd03e205ac1634247848e30c22ccc37d0b2f033c41645758d4609620c3c187196238620c3d143030e3bda2b0ce0319664edc8a144fd83e207b428482c689ef1a3478344aba966259210ac2151595124e06783a8892344dc87c8f9288ff1704261890f1305113e022939c888f2f6410943bf811e1f7456a42bda95643ea109c4990f9a1ccc2328212842b2b7456c886114dd083685e91951eb644dc8e881850419023e3e687330f9647f45d9808f08be0eb415e42138426039c63a8ada8427048416e8a7514ce524453c41d3a60e05920aec19505d25282080cfa7236e0edc8e3409d853645c201dd1af1f463d6c10991d6802b3dd41508015013a00ec1718c568077009c7ba82a1002a027410a829303a600ec0ae844f08c653d43e691ff07ee04242478d47132e27d4a7894ef0c22191c080403b93e600ec531415d82ba111c2b08cb52a4229120e9c969013905764f7803b14b90276013809d29fa111ca7a87cb0f720fdc247842d08fa057446b80b482bb297c52183e1078245c414689f2813b0b8c04e815d043a0a340e9846328de53d20e9c09d004e1194a7a856103a61f2c3e691fd0e661ecc6eb8a45075a38ec47989ac83a7296465a8a6082bb0574522803b13d1057623e87bf07c21f2c8fe87b903a629841e089f4813b0b8c04e846329ea1f3425580b587ee123c21681092a4227a407f906a813b0fdc247842d004e0b8c0ae828d013a296c52f86392862263a04fc7cd0e66290c1d689aa813b0c0436082e308ee027ca3280b50aea02720aec3f7091e10b4013847d021205742238a5f148627cca7a83e1077d057623b86bb28ca41ac2ae80ff13de265c1f789e682031ab4357853d0855005600a8f7502ba0402227c491127d057621c8941021b293426a8a3a82030a847ba8015004e29240808a4d021a268c1718a4908ca05741498943105e1e2c4b48a4e82bb29244c38201196a293c180815d051a27ac0ac82a99b8643720aec9871492292c291820105c6444c34786391c56352c4f5410d820229343c38a2e82030b8c08086bb1345040636c8a2f0aba0fba00ac01507260402047cc4d075a2caa00ec01d0b62169c52e401d89ee28e200acf75054200740868015042a009414982e3127e0adc24882a902ba0054154808e879317e42fd82df8a62130a047c481088e023c127d46f0929023e24084471356286451b83c9011e124a0aec44714c6286c0ae87330f9a05c44848a3882bb1fec522410d804a005410a810d088e057465a844e82bb005452e8a450ff61cec414818d26aa26b4098c55d1f0504362238560803b3dd400e82a08143130c24d401d802a0284a7e810d003a298452f812389021354520401d81420434050801529fa119400e85d50246057417d94ef115a193c32485ab0261057612789ac824705c424a87cd23fe1ccc3e591fd29e2184409194911b261e3c4f3412382e20b7c43a8a44803b298c00e8a36821b00542328301271612346e1810d253a1bbc64f86470b02243c2fe851f09da0eac04c80cf024628d44c68a1707921662091c693101e20543998779092a11fca75899e814302842c380a108ca13f4050812302ba290439c84d482bb3a0c51683cb02ba2612091c48d0602)) (q (ReplayFast.packedGroup 6 0x48920d8c00f001a05740634125836204920f9c2c703e50c36274920a85f711d425042ab8d861b1413e4113864a19b429d82ab125a14f42148127100a11740898977136227144e089b713660bc42d04113925a14ec29e866d05560c94093851f05f60e241df830d13f2044c50f43bf93f62eb44298a2c8713296c5038a4304022d2c1abc2d326f63972186c357140628fc16a830d243a1fea1abc2010ace0f1c2d388130bd627f4a6987fe85f724b429e8325024e0bec4c7897d1316204c4c042fb8a7a2a9456982fb159d0c96214880a85f714ec155866d125a0bec5a2885315790bee29d82ab0cda159c46688290e1a16a453d82f100090aae15582fa862b11d43a042fb860e4e92155c95528e50a86276854083b30ab46ca41b791c606ac0d68f3a817f00cc26c80be836b1c043d741b3802a368452b40b5816a29120b8c01518aa31145ce4161836e05848e0836b232d05861b79188813700540b0403b80762b7430d8a8e8077186430f8a96804f199c1ab40218712026a00ac03b0042120400a84d502e2274a00ac027002a3dd4a7e817113b900560b88021090200541e489dc802b05c44ec801508ca009c1f8899505ba274418a87cd0e6639644e9402182e200844ef419b8c220aa20b8c171090222420c6c0af247505c623280210fd20f9a05aca3f24de28b204dcb530b462d3a00ac021002a0a844e3848107ce1ccc3e68400802b026c2408015016a0f2415592db0e6247f46c98a2c816b026c00a8027091e119405a89dd196a06d44ec40b585f612041f389390e621ccc8fe87cd0f161fac51f89fd29fa290a04dc02102e2291400a802113be117c3f593330f9900867ba80b50336009c01082e5009a1aec04d846513b2277440087cd062a27420c5c0af032a0b940e4857d17ee0c042af86ef087e112c1d4409b8042066c01380af032a0b940e4855d0d76119416c83e71972026a010c027031607642468021007627540c6819b004e062c05e802108ee54c4308803b0f7e1f343e787b30e0e0aa45d386110d2a148c547418d816a008401d89d8804300840c5c03b031600940d98325077e063401d8afd10c22e6a0c6c18b004a19bc0d9803b064a135423283bf29ea1f348ff818d15f50efe012866f016a13545d24325880e06ce0c580250366026c231884707ce1ccc39d87cd10520c540c68b268367062c01280b50366118c155895729ea318a0d9c84718f5062e01d818b016a111c0c581b3064a16e401d84990f9a47fc3e38afa864b00ec05a85b9174906ce0c58406833b039c5d4418b816a062c04d82ab033a0f2c9108c488317026c231818b0e72256a0cdc0b503360b9c0d982a1004e005435d86d90aba27644e883ef132906ce0cd8021804206cc0ec419b802a066c192802513ba2754a9089d2864b27744ed8e8313a5066e0cd802501360f9c39d882926aa157439987cd08c6211c01080b514921f1c18a80251f062c9a0cdc09b016a066a0ced221267e31c20cdc3e70e7620a439987cd24424cfc231801518e20c540cd409b816a039452d82d90135062e3aa9468816b02d4012803b0602009c1df826b0316077c23294011b8606744c3832515e6252c5a440b5807610e405a8bf508f60efc4ea447ba8ee06ce23d8890816b02d40cec02703be0efc180899513aa4e2c0d940b5877e11f401381df06024e2c24685ef0dde0a64127819d0c8e204405a89aa88fb29349108a4a88b3033405d4325930e268c09f81f920ee05644f542a7840a229c09f82a706490e8e4fd83a31331111e4ec83cb13a110ee15794e4886713e4295440d81ca2e121f8c0af0b220bb491243bf908e11f41f883bf108e101e01d89dc87e300ec1e4c4d513a50efe01394fd1ee9007600e8ad08767082c55d431f87120c7a00dc5890036093c0578fc0811b1b04183815d1ade0234424855d0b1a19ec0159208874b0c0ca3a435385c618e2192c2dd0ad50b3e23483f084670b3c11942a988d638ea146c581121d093e0ef940082bb02ac0ae423b8232116210ac2a116810056115801484270c0c546420d887e30120f1c469119d074608c8b3482731b0c09c41b392f22724150815903f20aa204dc465146e026c090419d864a26344e181b313e102d64f9819d131e02d44e241b382b242120cfc2f3138906764ee813f131d066e5cf8b1d1891062e2e186870cc60f220b5c209135905562978a2c82470bd451c410d8876055205ac15911cd027e28b9374811f383c40e407985e227ca026c6c1060e35bc17480af009a536c266404d85d2065405780a902ba07245fb8669005100ee013848f0456005401d812905d2065417f88bb015e536c64a403b804e3dd4026803b29fa08ac00a85ad00f2087438a828d011e048c530408f88c60b8ca268481049d01e601d822b002a16b403c8bf50cde02d408640798c163a0c27984d4809b00eca7e803b045600542d68a5f08ca013453185c317ea19bca7d84950c8e062c3e7851f158501362328481013e125201dc48f025208ac00a85ad004e08ac00a848f03a2123c094822b002a123c17f803b085a253c047804d0a8e0d4c8f091b700f2171c0b584b3033501e623b863b0bda112c03c849312fe0d9c78d404d84560054337848f129e042421682ff009a119424a87cd0e6608540b584b31a321bbca7d8d0f107232120b5cde300f2) (q (ReplayFast.packedGroup 6 0x10a431686330d4e1a6430893f72886219c2fe827d08a615742c285cd07fe11e45588aaf15722aac5458a69155a1ae4243860c88f311e414386b5153a2a6c54c8599153d149635e84290c5a18cc9ab86a707ae4fdca2184750b3e1afc43385fd04fa114c2ae85850b9a0ffc0158407075e149404480170032125a292c4750d7e003c008849787220fa41df447986561a1a203cab114fe2abc55c8a69016207ec4f193ad15450fb6609807e87af18cc1f64339890a195a178c2f10efa0c4c4bf42f185aa1ccc72c8a0e84cb0ce42e983fd20d20d8c831421b829a04a20ebd11b22d6179c8bb418f87ce168c6c983c8823f194c17c86b9042e47f43b781d70ee61b8413285a3031e51b206ac5ff0a9a1974313408d80e21c8203cc6bf1bfe446c23c94430529013602682f1143a0bc4203812702ba1b041838d6f10920654046804d05d2047c04b80d50e0a4984192809908de0f5c5038ad300f2316c169820b04350f5e178815d0d820c1c6b78849011a0134174811f24c20c9404c83d714650bc6203812702ba1b041838d6f10920654046804d05d2047c04b80d50e0a4984192809905e2281c514807906310bc6203812702ba1b041838d6f10920654046804d05d2047c04b80d50e0a4984192809908e20bc44fc849729790bc608f8407024e0134174808d060e05743608d6f109249841928099032a025c06a87050a4a280c4f782f10631101e0ae86c1060e35bc424808d009a0ba408f9261064a026424a86210b220f5c2034621879613cc292c4710a49035640680d4886f10dc9c245d3a38a477c1b191b4807700ec3108aec88fb19e41b4836320a9053609388d7099a11f4148893511ae123c231809b01ca05349af447d88fa235c266447d8ba606b21f7c1ad11ae01fc1f7847d099906b603f83ca829b0684a278ee7277e18fc0a687011e5606b47e94245906e09140be86fc826f11d403f4135826e38fc0bb813488fb0394910864908f91886363803b15b6188454a41b7836e4272384c18522a11c1e889910d006a3e32113cb39044e041a2b6c56d0e0e541456347078ad2159c535456d944a29cc2b68ae88e0b0c0ca084701a22a45cc0c28189213e011478146ff88be11942fb84468873117c232847b27f210e2379c39b0e5a4ee41ee46d589ce050a32cc0e513b1188e80186d52021185e31186170cb11bb65df8bdb182a0bc41ab46d9a2721d9489446d586be3fe2369c6d30daa473c1ae919a8dab0d8c1af91928da746b48c2836923751b368dc91ab06d2460a1b0d14d22b60d8477e41398dae492409c8b208d93039c2494137826e4372362c58b11311b0e8a7916306d245b235ec489084a0bea357c5cf0042517a34ac69105a60c2c3bf870706ae11bc46f89d32886290429186950c22193a349c69110a62612348c2ef111633ba347c2f312ed0bde08586ea83bb3c5c1db8ec4822b056417b875b0ede04540ee42cb86ca0b2a346c113258217ca18fc3732769008618f802118051a2614d887305391a1e76d9311075d1a0e878910107fa40ca33ec9ff140a217c5044679a0ca417c1ae90588cdf3b3c76983691da919a67418a068ccf454c8b3839b1ea50a8e1518a208b27094c344829a8a4b159c41288cc8a43318c1678c70871f1484292898c863f008418f8b56858b0b1447f4097832e029c04b838f0b2516661f0832687e30b4c4b9430589160ae40ca819916d24e92167c3f1147e20f43b38e5d01ce18e452e86770e6a0c144ec87b50c6a0b3c52d43f180fe0fc416985990cc74f9430c88230f6a0aa232bc6510cab0bd4a89464f88ea2172324c569094507f610081fd08c9023e04787c68c8712cc7bb405180a2015c7d0462380f6188c32c45c9a4d617221d0c3a1133a15a4514463b9112289231cc0ff13dd187e10b86212421063603f818d07961574238861f0b5a2ad4266461f832a0b9405781c329b6063403f82ff06361b7c305c4cd0796174e9108498878302641d542cb876e0f5206ac2e905961e5c06a80ab0781120e2b384a287df16644ec922107dd119e1e58495119a13ca1e0c2af1bd10e1e1b585d281730bac36b86110172049c5f58bff17e62f8c5fc8467070e0f84241860b0f720f045dd88cb18061ae4321460b8f620aa2193c38708ce0cb41e1832681730bac36b86112492108c093855d17d62fcc5f18bdb08ce0f0c19694210f421ed47444015802a02e22f7c01516d502de00a80b68a9f00542a74193802a064a03fc01500fd17ae00a8856806b005401a45d3802a1e122e3c0152185170e00a93ea8b73005458f45ab802a39b22d3c01519cd168e00a89be8b4300545be43d5802a0f522ccc0151905164600a8c2087bb00541ee43db802a0f6a2c0c01517a915f600a8c288af3005451e456b802a2f3a2afc01518d914be00a8a468a57005463c44f9802a284a279c0151445135600a89ec899b00544eb44b9802a280224cc01514a5125600a8a50892700545d1448f802a2692240c015165911f600a8b3688f700545494477802a2a1a232c01514e1118e00a898888bf00545714447802a2b0221cc01515c10f6600a83d887a700541e94407802a3152200c01516f50fc600a8c6887df005464043e7802a28c21e5c01514a90f2600a8a56878f005464543bf893a116a1c4cff720160d7c80041db85ea076a192c19526fe) (ReplayFast.packedGroup 6 0x4c35d93f70cb2103419783af0d2a0782113c379017a188c1d786d882df01fca2180f10d7604dc17692490d7a509418a93f7024e05bc2868f3f0d4614d428780bd065a4c64067845903864e1c0848227222208bc1d7896a865b25641d7911082df03c41c4936f0a2e1ac421480bd276a0cb40b7438981e20e2405e842906f10ebe32c840d04160cba114c3af0452443a1d7c5e70bba45a201ac0351fd10e5e1ca8a26871309940f08659079e2d621c0c13510b232ea1aac91706a90df65f98c6318e61d9c63843618a422fca1aac691257904ae512812b14050cee1ce8d84865b388c1974329881e08ca114c5db222d07b622883e518d600a20c9d36f26ea07b20c5c33b017900261968499099a175401283010d8201fc1aa814d114a170c084832926a61e446db8d250032064c172818b24c2002497e823280130024114920a8327526c0c9848f040e4072194c5d5004a0d540a681090b8601fc1948193091e081c072901d277e3eba194c7d50316032c1944355804a0c041aa85c30212370c2d182012056056426a43558c8a19fc3e2894c865b0c0449f84988653065417f82e52476053419284311a5d0c8e91085a0861703940738afa806b3f9c7b380351fd90c1e52185f713410be62ce832f00763fc2173cefb2092043c7f342a786c2522477c83652295020604080bc850b0e0478c80bc8503546c05e42738cce3d341cc8f4e84670df41d780bc84070cb405e41258eae1ccc09241a585f2514a08ed24b01e102f608e80bd13ed04c661f86b0823b049c27c40bd8406282c09881a509f202f431a8a0f021b0bbc42940bd82621aec08e85d5017a0c244da8a0f021a2734179896e8407047410188e11335080e09882ed09f2069444582b9284618441aa89e308de0474139877d0e661da4a608099038604f4119828104060f148924281826213e41769423023a175405e8b3f2886092c50b85471b6629fa139c131034a13e41aa896713c504c608e80bd04e604c454088290e1a16a44da41318262282a139c11d017a2d7c101819f064504c6169811d060e0bcc10183110efa47fc50c88d526aa04c44cd41a584e6286a08ec285023a069405e84f90cda2d0c1ab8a0e834b0a1405e82730349047614280bd04e604740d2cb6118320bcc1ab411d85ce0a1427c82a7101610bc9c582d306161df439983290cc2069441d8c8f023a0a0404c858507550ca618486ec85cf285c14282a705ce0c8e1ab8c1685cf0a140f18a0e854f0bcc1834285817a0a1415382e716ba07fc55942e785ce0c1e05e89b485cf0b9c17981fb03fe286450b830728762c5a183ca1709f20ca423882d306122a2c17889e31b46335c3be42f1864615c2173c0bd04e62d840ff8ab8854f09cc50d84f90cda278c16982a7084a0b9a153c4f90cda278c2458225054e0b9e507895314210a9e335886f08350a1650a80bd034a07ec4da41a589f24fdc4cd40bd84e6286c14284f90916156c1838a1504120bc450c84750c6a1bbc4e6864711c2282c05e8a17083a0694308861d13c50a161398a1b060e13e4142888b13350a1650c84f90ab60bc450a427385ea214c50740d585ea0b544318853000a22ac139865501aa42c2140cb8f25ae3022112c4412a21079e244828082df19bc0b78ff706de3fea0b7c36d06d6402a003c1e70d8e06b4a21816f024e0a5423a93f7000e17e42fd89130ae614c416182ad056244446978d8c82df001c0b786a90bf505be36381ad08ea001c0b786d70d4617ea0b7c0070bf61b1c0f381ad288603c417382b1055a1af408493f7000e14c477386a3112a34bc0b7822529ba0a12117c32f045e25ec07f8986850b089c6c68396844f0a8c81d901f1f62089c81642258d8e079c0d6869d0a620ab400382b11a5e05bc21493f705ce1af44108224845f24c47da422582123634112422782ee0cba112c6b5221e4434885835d13c5079e0f3857f0ae6134403f8475045e0a9c29886a30d52131c36b8225055a0a0c1428073044d0a9e00385fa84cb11e41c4422f83ce01fc23a80070942112448384c70a6217ea0f3c5f9000f001c03f418181ca1b22003c22f08a611f42bf81810c5a001c3fa8378800f08bc229847508fa060436887830afe18b42de8007019a161409386bd27ee510c9ab80f1274e0a9c41d89330db2099434191b123463e7c0f39180854f188c1534181845e001c0668453101611d436b86ab0d660ab4158851125a607b4607400788fa08bc2b9857f08a61af4a21800726ae03c478c883b03021aac2688109204a3eda0c0d443045e001c22986bd26ae3c6441d80f108fa15fc40593f70b3e175431683d70b7a513c292840708123eec7e381811d8d14967ee8fd71f7a3244765400788fa15fc2298475045e1284224944307021fd43169305120e001c14a447d8bfa114e2f88c1307ae1a94117892327ee3634888422f845e17c43518c12845f10a435e8453112a001c9ab822f08524fdca2182a7941625fc4e689f7054e266a117c4290d7a0ebc9d38453112a304ca2193f7289e4b542b9857f01e21af42a68479126611f429284d10da60ff4366822f139e0f0c4e8454d88fa247449786a10da60e241978933030a0ff48d2447988f240141ae8ffa88f30d8c23c447d88fa419482b835f20b9149623e80ff05460f0c4f3447986d23fd2229c5250d7a))))) (q (q (q (ReplayFast.packedGroup 6 0xbd44358149111a35f44e94311947e290c188820b13090d8e43189d286230b548fa8a2c824b2234188921b0aba1df430883c102490d7e414870d24f612e207ec60301f90d7615c932503b1024e04986f086b731842ad8b7086ab0ba40e4434f9092213a1a2d12b21e605dc85b4343a1da448c0bb90aa83c707fc0f1408386b6020a1a0c35b07a90cfe1ad83dc867b0d6c1ed433586b60cd2199c35b06650cde1ad834486530d6c1a1432786b60cfa190c35b06810c761ad83d2817b0db405e430d878602f2182c36b01790bde1b480bc85db0d9c05e42c586ca02f2153c36301790a861af80bc85030d7405e426d86de02f2114c2d926b500561148014832749b40c9426586d21bca12dc033070d0946a3882f6849717c4186423f8a1e0a8211dc64f00fd083631a807e83db04dc9fa41eba88601fa0f2c48506790746242865e834b0aac304416f8006268c1048971147501d619592f8804b0694212848d0942069418e8425091a19ac2208b5b082e01d49c081a50cd6044c1d8866d02de009414a41c182960cb407741aba21e44542f0911282df05bc0d2c025025105be246866b0cda10940b7820d094105be212848d0fbe19ac012842529020c84a3f82b7055a0ae418e9443034a06ac35586b10c6e05bc90591f71b1906ae08985090a8618dc19b41a5a8fe0ae415682b7084a0c84a40831d288619b424681a504b6094c31b86a524161bac8fb913b048e15b20d2c42506420c74335911102df092c35581130a124a32095c46300fe0f2c0048523122a15e208fc1a5086a1b2c08f881c817306ac27081cf041e1d843af87f10ba20d3a05ac3a10c7501e685e8efd0306443a021c1ff04162dd201ac84903e100460088019011100568ba91650bbe444a009c44d1951000e03f80150d764fdc35f82ed026e05bc00180cf093a1b5c924857b00f2004c51280cd0086070c0229299006a10bc0e88745017a02240358265125e0f0c1364035a53204dc03f837308464c649bb80b9006a296407382cf18c5010e35f82ed026e01fc9fb816f0006033c00a849d0d761b5c924857b00f2004c308855d29b6049c03d8cd9060a4aa44a88043084604aa021c2c507be06542e78cd9144a02f421781d10806101428e80690962010c132826d064e0f0c5ba8c730b6232fa03cc3770a8d004e00182ed026e01fc36b86bb019e05bc9fb8013060a070c94c83971b660e544c04013816a0bb403f8003019a049c0b793f70b9e0654009829b22ee01e42f3916a816b0bb409b807f002a1b5c3088003019e049c03d816f27ee07040e18195060a07ac21180b501ce07945208523130e25f43b38ade83d705bc176813700fe005436b9249093a000c06794db0d7e1aec0e081c319b24aa44a882c527ee0c140ca80cd024e02f42178403080a147403481ed00860e3c13281e581ce290417681370dae184403f93f706aa1abc55341c185da04dc36b80032532079200ac07f27ee05bc001880b05da04dc25084892492163406680151ee238ac0f881c0816b07ac08b87270e5247f43d982a9016a27f20f5c1170e521cac399877f13fe39741898ad682570df4730812a83cb45ac230911a802b000c067807f27ee05bc001880b0d7e049c00a41c1803a479200ad4db002a01ac9b7872103e23e2400e89771386270429191dc802b0de405e86c3053a0a6c0f285cf003a0052063c8412099000e09b800302c2129c0b7807f27ee031c2868540827304dc3cc807e818f000c038c37b0501000e03f8003024e04dc176924901a2070405586d70aba00ac24e86bf0122116c06c816f0b1a4aa4320857b04fa01c404a83810d2625f204ac51b0a1e08ca038c58d05da004c33d85928007000c0638071018a203406181950d7605bc09b82ed015605745fb92250af62b2436b4003800601c4062880d018601fc093819502de00a411d8139052e02540848423081e0a9c05e4095826e0bb40658bf70dae02549a48640827301c406280c3005208ec00180c7101a01fc1768127032a1aec0b781370d7e1e5c3e981eb02720744084829b0b26095c12584f683633c14828810f1fdd04e6038823b0186065435d816f00fe4fdc17684b5097a15ec44781c519b6094408485410651000e0638071018a203406181950d7605bc03f813705da1afc07881b10fa600a400180d908b60e442a9888f04a20712063c49d00fd025617682b7043e04e2038c13705da1b5c04a823f018e01c41968137047e01fc35d82ed0d7e032c24e94db249215ec1c8845b25520fa421183838c2e02f211fc16f026e0bb408d80a7032e070c31e86d7047e04e204ac32d02de01fc9fb813705da1afc15d8383012a127436b845b25520fa421184030a8e08ca1c1c32d018e01c4117823305760e0c318807f27ee04dc25382bb0d7605bc35f85470a82108c25e849686fb039c1be438380fe04dc11984a70d7605bc35f8641262e18141c883be865b007c00c80c684a311441c880dd04a24c5a117c13705da1b5a113c12700fd05be03f82ed026e05bc47794250d4a089c0b0c161070602f2113c07f0d7a4fdca21942501e20bb409b816f11de1a94093822726de0a5440584a124924c640668459002620cc117832d01da0e2400e900c81db05dc0764389931600741e8432d9fb23f747e48f6525123f82117c07f288605bc0938295019a) (ReplayFast.packedGroup 6 0x93c0ef821b8302118c24784cd027e168a0c0c181023e4a8c0d6835108c5060608f821b025216b40c081ad0aba387c39d8829099a0fc408f81290b5a06040d6855d099a11c417081f98c3e03520d3c1a70359064630886cf104e1c2c96d84cc82bf123c2d1819109e6057c0fc8462846307e4868411f82ae0f2410d8129035a126426a83e727c620bc399811f099a1be404c83df29b609ac10d81ad025213541f3849927c620bc8ff811f099a0f7c9aa855d05c61ccc37c8099046207221efc7330df214a41ef4231833208c42fc40ab895e02ac068430f85aa0bd418790b10efa10d46b84405899a22c406a44038b8618aa200d405162617f21f8c40b0ad50b46168832887a7173c1e943e588e60ddc25080cf0896493a161c44305850f7e24780a309e50f760fc847a84d70b940ca88bb05fe1a04404415ba4d215820abc12902ae06b40ad87150b860b84a9480d482af04a40ad81ad0d8e055c13583dc82af17ac216815687bb056c07881810b8604247dc415b835a056c094435186a203520adc2e1091a4a7464f815b0aba17f429c80d5024a118a0adc02502b6035430c849882b70b84238815a87b70cfc9dc833280ab05f402a939f083d00c6018818301050f5e1cf81af835e26721eac06319490f4e2f7914687a313a427583ec879f00141cf8318878f0c1478f43c586860a041a243c3841225c2046c5fb011a08ca1e0d1951e2e02f48e843bf873a46521d8c3bf07620c1417b8f00877f453477e80bd22c90ec677c826d22a10e867839159060a45aa1cbd1fd245227ea1cac42906f50e463548574871f184411d4387870e0e2614082c51e190e1e7888305230d0e06a47930e86fb10340788b651fe10dbe6008bff17e6198c5fc433b944a09ce333833b04e50b665848b0b0cc62c32049c0930ddd091607380d4833b03940ce4229a38e466418282f705023c6c8f08819236d085e21f8441042d04c621f84410261085e9778416836745948a682a122b5047e329861b05b6047a0c7d1fd036505c603f83cb05c2170c2ea813d01aa039c72c8ddf09461cc424c855d0ace15a48fe802509e6123c0578fc1031d04f603f8181027a17ac078859d203104f6266818100fe04f424a933f0b020b644a98e590a561cc439d802523fa20a41e392b502e104f624a855f0ad6124c23884a3042e08a42ae85670ad204f42be95090901055e2ce818101e2404a032c24502ae019209fc1f9027d0db61da83b71f3104fe09f909486d7136401c833486d3179412d436789fe0ed42ef82d686cb0c0c0ca8e5486c71224212944685f303c417c435185c20492191c17700750c862ec823a862317a42dd810a860f0c1c5f3430988020c8c10a430784062f7a178c00308610b5e16b832885d701741db82d106410b5e967833c85a34b3c1a042639d06035212bc6a3095507660e58aef249d036606c825682ab32ec23140df852616b449a893f056e35cc09381ad01be118c0aa82e10aee07640edc12501a9076629e86b30d6203f42fd40df85ca24fc09381ad05260adc1778263126a16b406f815594ca076495180cf09aa168c23180811b9d037e2ae847102aa037c265842b0c96062c35640df82aa15742cf81a704ae1ab406f86470c96387c39891fd07921b9c242852e834f11c40c5c61105c2056e36788270e161fec06a41558d461a74298825724aa136c06cc0d91a8505262658429126e4a8c2a880fd098104960408910822b108c3d440d581aa268407089d3003628fc2bc812701e227f407282091fc5035607089d30af2000c521847101aa049c4fe81150cda257c4f441158006290c07089d32442290206aca4501aa15e2070c01b147e15e44c280e11342081c08a848b024a0bac46e88cb137617144f44125803628fc07089a11486049443b89fc822b15e40aa8a4500360522070c01b0af2000c07089bb009a049c522831113f903860018a4308e2261400d8a3f040204944fe82f3111a15742b38f83143d006e2bc80e1148a006c4d080d581aa055200dc0e1148a15e409389fd022a006c1028984824b049c2bc40e18af204944d080e102ab049c4fe41258af2156c4dd812713fa26140ff8155024a446a0aac579024e27f42ad89bb130a07fc17993f7148611c446f89d2824b15e409389fd0ab626ec4c281ff0916049433680251a0227a43758a3b02b203fc81541258af24fdc521812713fa156c4dd82f308e20bc414d411581c2291417a81151126287a08ac0e1148a0bd41208585112a274c078861101ca226c80b81af05ad03862bc855b13760bcc0fd80e1285e287c120858513a60f041f840e1822a15e42ad89bb0342290c1838a1f1482207c3be87331c3e038417981fb08e22234a5e81af0f021d4416881910d6e18943b9875b0aca486c30984dd10f2274c1848865130a04940ad829b0f86097c37a41158af2156c4dd81fb0cda1734012800713d228ec0848a4301fe220c40f8a1f0ef624b44c28a2d06a204540c5905c829303544d08155147d03560018a4305ea0d8c00d8a4311a220a49aa855d03b602647e0898503fe26ea00dca430036268423882d505ea1ae4432886b1d5e486c44686250efa13742b291fd0e66387c37c8a2d01c2069c243877301aa1b8c37286010dea16bc3e1401b94860b5417a801b137625b4516401b8622290c00d8a1f08e2)) (q (ReplayFast.packedGroup 6 0x220dfc68d0011044e0898008835b0bec00441a7862a00220cbc5cd0011063e49b8008831b24b4004418b8be600220c0c805001105fe9d2800882e3156c004416d918600220afc7ed00110576336800882b325240044157901600220aad5010011053e3ef8008827f1f8c004413d92460022098d3f7001104ae9278008825312240044127884a002208fc423001104462148008820b122c004410389420022072c49f0011037e239800881af0bc41bf40c58012042c2a885e881870a7400a40b78536075a059c49d0011029e093800881370ed427f82d0812f018c283816480ff002423985090b9101d63f2800880b709cc0f0402d8012122428c851b0841004e4fc85671405003e035872080130024094800f016601d403f83cb099a063493c84668013168c0d680090b56003c266800900ea125496d818f0e6100260d680b30012004c49a800f080a12e2004c0090027003c06f4009801201d424a80250b86042404d906f0bce419a007c12911ae003c02d8013005a01d424a9451025601d42e780e5034611da009c8d700ea12540b8801320ce005e2f3904480270024837400f80b602cc174800900ea12540078017003e046c0cb80130002025c1fa816d020a029c2e785ef02e2118c821903702fe41b2053c097002e007c05982e9001e004c08d819706021a0418d40978166065c17480a70392157402d807500fe0f2c05b85a306be4d5202dc0b305d201d403f805b0152030c04b405b816601d40948495029a05c417f81950012016c0628e551e823b74822906f0312118a02dc0b302520bfc0a6815d032a0ba440687d31d76016c0df84c8816702cc03f8263079502ce081849881370094201408f8bb6451a004c129029a026c094800927a60bfc49f80090a1e1e44059807304d201d424a807f01e610e40478dfa816700242878791001a4b649e9809b025201fc17285ad25e6306c97e80af0495026e004850f00ea3cf411f812900fe026c17281c5032a4f4c1a9860a813701d4004850f0a82134c79e8547047e125403f809b212a451489285b9007e0e4c19991370f1a175c3d59147068205cc248922d26a64e2c9b7409b8012143c0948075047e3cf404d928b092a01fc06b835304d202cc2dc817120e102ce03f83ab013202cc6c183ca816701d424a80b30bca061a06bc14d0531026e03a8495223645e42f2916a801304a4088809b0012033c06687d5023e0a4c15a81c7117a035a08fc09b00120b94067811f03860ae418d411f8012044415a811f057224fa08fc009013603343ea82e5019e072418d8301194e035a088c075013600240678c87019a4b0c0f880d78346168a04dc00902064eec03a854701360dd408880d72129044608880090206047c08483f700ea151c1ba809b277612540fe8075092a04c42f282bd016504c688391bf219e05dc283806318ca4c7419b411f8012040c04d81112776047ca86807500fe16e40989035204e05dc37f413180ea05c424a411f8012040c03a854706ee0dd404d8111092a01fc08f85b902e2410208fcc85178610642e1903e81af01d403f912521ba451489b912d0b72035c1d580c909210446081812900ea0fba081c10300ea04a488d8291052604f2081c075092a118c047c207091d002609481030222047c047868b00ea12541e4800908c5023e0a6807500fe1354047848f05ca15243ea818d01960c92047c07f079601d424a808f07cd047e081811f0cfe0a4403a85ef25c5047e0818131004a100c2e181092072047c76e413180ea17bc2e783d322123c8408fc17d08c5044618b81548207118c65d8075092a01fc18b8463026a13b49618de30206039446b830904020f4a081c07509da150425f92c300fe13f42a480cb01360eac2dc84e281cb168c03a8495040243748a385a50a9d037e03f860a816701fc22f8075092a159c2b484472a12119204dc07500fe3de203ac12902ae047c03a85f90bf6157404d80df05260b8c49f82b7035a11c40c584aa8137047c03a84cb08c6020404d81ad0222133204dc11f00ea17ec0c0809b01ee08649e981ad08c617e42ae84d50b46056405984cd05b611c407281f8816706042d1811f01be0a4c118848e8137118c059809b00ea047c2fd8537023e135449a88d7029e123c09f84cc816706042d1409b8302168c08f80750bf6060412f93d30212171c2318159205a1aa481940758302167c081807508c6168c1e4852f09aa05641338f8080eb047c081818105fa24d462b829111ae04c40598753065601d4200848f02be1a7404d415f87fe118a04dd11102be039404d8fbe82bf06041ee821481670bf462b8291026219c446b8935246a542c6f3827f002e003407980d1018e10cc0594131855e10ec3e282828207060408f813105fa315c1488673055e10ec1418103246904c608f81310aba17c40af864d04d60a4c0d386ac82bf04c42a8811f00fe057c06f8293127e166c58d84f11985057e098815f289e086a0c8c4cf2632388a0afc11f035a118c17081310c9617c40af86ab084e076a0afc1ad05c211c4098855d032104c608f85fd0a6e14c4098815f04ae0b9461d82bf0572156422a831b120a09f4352860e84af3b9c10d415f823e06b40c080df02bd04c608f85fd0a6214dc951826b0c5e037c14982e3127e09f415b84ab04ae1a5c098849a84d7) (q (ReplayFast.packedGroup 6 0x17e407e865b00da041410a8007053605c49e986c101a202bc076904f2076412c82383691db103b614d82a301da05e41d38b8b02a206e40de839910d903b614d82f9016252743a194e1037208f2057c0af02a205e4058c0b10d1e25f2007c06d020a17f429c8215000e0a6c2fc8533037e05c49e986c1056e0ab415d82ef0dd2003c01d837701b2034430280e508b64a5c057815102f202c64be80d51b1a0d5a007c06d020a17f429c8215000e0a6c2fc85330baa05b40e1800f06f6027e067802504e60a8a007c359001e4c84063406d820a17f429c8215000e0a6c2998171013e05fc15b82ad057207040a5832d00da03b405881c326e903b601d84bb2121027e0b8814b0bfa14cc0df8675013e17e429c84c5027603f40b880b100760704a4e40b1819a0dea012d0471e66412c82485b51ed9001e0038197004a14f400e8d0e800f0524951855d0056132c058818f003a071429e8007051e057c30884ef0d3607fc0f381fd05da070c97b844508ba03c41308275032a084c16682870522067409087350ed6277411a8237054a237c076898e8523115c55b89de850f0a4450341ff82be1844058828f254615740c7800703fe0a1c5038b8d05c22ada143c1ff02be1844058828f13be0b4c951855d000e2adc53141ff81620a3c951815f000e063c2ae8611052a115c17a898f050e27140ff835701a90a56503847105c20a4636788270e164b6c4e5415f816214f400e815f0ce624a20c7c29102934a8c0c784ef029102c616f8007014e132c2cf8311052a0c3c50380b118fe0b4c4a98c76816302c4526430f852a0c44265859f254615740538317061e27fc058c0b101a90c5e0538a0905aa0a541888a4f12a6035214ac01d10a214f443384cb2546029c0e2864b02be01d42898cc105290c46265859f25461574053800713e627d418789e085bf0b7c03d8007014e2c3c48880d485bf007429e8160850f14f400e85c11a1d098629e8c9b099509160e38fc1162506660cc8354844b143c6438544839300741c08241044906fe2fe85f90a7232ba093c2ad02fd0496190821a822346bc8de82f7230d009e42980d4803b00743548111004e0724055c3c1006a0c1417b8f1c806b3c34136919c804f007408886a905e10076093811104c253e400e93a70705007608882610622049ca7c869d0d46049418b812b075611441c584e9019a009c134824503d6350c16f827d0b2a14240558011037e00d400e917a848b03c41224027850e009c45c4245848a0c5218bc0cf0623049c088826129f20e0a130c1110762049c18f8316824b0494088826107610b2631c8a48824b04440938124845f08bc9ac83ec824b53e40924261824a0726093831e8267419c17b906e824b04441888299062e1a741888111024e04cc09281c9070601ec164828705a6455c86f891104c22f32164c111024e0e0c42a82c9072224cc18a41c98d3a0722092c1330222035410182d3024a26020e4d15707fa452a099c3170d3a1a8c18880a702220c8c09980d50876039c0e4831b140d0c8e053812713fd0c6e06a89f907c211a43fd82030a4d0c5e08882f0862b3fa47f282811fcd0c460888383024e04449d343098a124cd214cc29920c1036692a80d885ff323491f814485db04a408f8102858b0c24162915b04da4572162c2ed058a4592153c2a719310bc617f82f085fb3b6c17e82ff85fe0a0417b91bc85fb3b6c178d19505e24742153c2fd078a0bdc15390a686133bf477d82a71e010bfe8ca8283a30e0a9c8ce41b385360bfc0d9427f850609fa171c29d05c50c06139899c85ff0a6c171428385060a0417b912a85fb06141e241af873a06ba17dca8903fe081457a42f1854246ba171c2e305020bdc8ae42e5a12e442c8aa832321bd0b8e8a882a72295078601d8387035703c40539303053a13da01ec42f00770444171803d06ee078401d813d053a06ac2f185e522c900ee2ce803b05ca17842f1913485cb45042f291cc8077029c01d829d16ca082c0d541e1807a0ddc08880cf014e0eac14e85fd067500f6171811f022200f405381e11406093e52482cf14b1078607880a703c217941d7900e83c3029c08893b0807b00f417282e30222029c07885fd053a0dc41788fe9229a456c01784df00ae0bec19987930e32020c03c824f03c10bee0788fe904e64bc403c832e85e317f407885d504b63f948a5840d00ae0bc413992f1065e060c84b42f1805e175419f87af0e32020c10281e103be0c2a01ec5d505c6044405380f1053a3b3477e803d1df10b9607885d505c60b947658fd904b63f52172c5d505c6044417282f104b6029c14e910e85e3442c053829c85cb3bd4779803d8732137c01e83da85c745e4053811105390b6e206865904120c2a15fc5e704c90af669483aa855f17e42a3427f84fe44c2135c29d169a0a6a0e9c4e7035209aa07cc2af01f2074a157c12f0df64d3a05cc39901710a6682d828120cd047609b811c8527133c17c4283a23e448c153911c84ff449c150911e84d70e6c01b426781be0ea4225810282cb1bec3a4816484af0cfc118d3b919190896a24934680130f94004421ba49a002210cc395001107660ec8008842b0c440044115822a00220a4c149001107f61b1800883f30d6c00441e790fa00220e5c1cb00110726a118008838b089400441c383ce) (ReplayFast.packedGroup 6 0x27e142811f0589024e00e814e812300740c0408f89de03f200dd137011e450a002c0a7000a28e404880930482006c007809f0d1610bc9c5817113f62eb405780d50dee28da057cbc928762f2a049c01b001e027c345842f271602440ef817101e20a5c0578bb917922c045a380e7012502be4e888d301a9024e0fd8fd28123027c0488e83012617dc60e4093812602bc048800f013e3a0c91082d300361a2c592842f17324e2c66b92cd1791024e04f80911d0600146264091815e00140488c2518c204c40498b2a812302bc002809103f20bcc67540af800a2fbc057809117d902be0028bef001e027c36380af17cd02464fd800f0036027c345842f0262027c0b8800f0d164e2c3308bad01e20a5c50e8091164a22bc5b340918406039c7f240058122001400d809f0d16047c05380b10482161444a948f261e17f2058ccc901470bd40134005800a028c0538be681470014051809f1d06029c5f640af81ce1a2c30c93e1122a208c3da83f305ee45ac8ec93f1201d001617a885305ea028c6258c1d000a0f3c1df8318814704dc098809105da089c05182f5015e30744498b24815f04c409b809105da089c10880a3860e2f9c5838bdf01ce028c7ff827b1ead024604f86dd014e27ec16983390122310a049c1231125006e114800f013e029c00d80df02aa0bb42c280928037029c114800f013e02bc09c8cc90246214c00d40af815e029c114800f013e2fa460f81230126224c0988b26815f08a40078a39013e1d9c05389fa813f28d404ec01d000e08a2049ca2f13f628e419c82d5146d02463e0885280db10bc114405b835e3d5c1408f58808f47548df8281233d004e02d809300064d6409b809124920ac415683ed0a1204941e880131142180c023803d045208b49e4819300da0dea02dc09300064d6409b80910a12049400982ed0272047402d93830355016e1c180cf00b60c52049c00326b202442848125027a004c14e40918026000c9ac80910a1204f494081ed0539024600193590436000c773800326b2004c2a3803b012204f4078916f22220b6c7f48ecd06d2453a048c00326b201b606781b70601004e009801d0452029c29e81eb045e03c43528ff3075e446a009c013003a08a429e80b500264d6400e91e280270074114853d0226173c00e82290a12069c29e824b014e044c2cf806d25fa0b340098a3314ba24ec501401381aa478c009885305ea158c2b38a6280db007404981c50d3e1a9428481a7045214f40488219094a0654125853b0556029c8fb83550d02350c950809905de09f42ab8897082a01b422e91e3297a004e0098a06812700748b840918a12069c125801d045214f40898087019e14240e38245056a06642e5406d80da116c06d83e9082608640678087069e03aa036c11b023212940758218808f04dc0939248805703d43838709030a095c1cd8f50801f00ac053800f020a001c03685330be20a740c586f104a20ab404880470b125004004817905f1011e00381050056029c0368539053a14cc00785f103161bc415680910b3a0df412880f10dba175417c809301ca011c1fb86751006136c2a5944f02f20b941ba80cd013e0274056915b07723e52056c3b5077a3e5a04fd1171f32457c87490a1040a09e204ec09d0ffa1e6c3d6833d22b613fc193409d8b6616dc2808884808f0ab408282150212011c06380cf06b9024e082806d001e17c4128802b000e029c14e8539042a03c42ea82ed020604241bb8371036223c41738ed7076a13fc16b4091826e0b0a036c1050056029c0078171000e01b409f82970dd60242036c06d0056029c003829c80db01b40038171001e029c015811f01224dbc6df82328123064417c8131016101b62fd85bf020a00ac053800f02e2001c0ab81c51a1e05849c5817526320a5c1494047820a08547758b1b25ee1a140c5402b814e003c0158047023e14e4146858300da01ec2bf80e1011b2c3c488406d8bf608cc04f94dd0e4100ae007855d00560414023811f014e1b040038215053602742dd85bf0be20c8413e8221012205fc15680d90c0a01b404680d101ca2afa036c17f05de047c1b980cd019e05c400380a7053604242ea806c812302742dd85bf04fa088400783210be204140b882150dd6001c053829b008e047c2ae802b0dd203f404982e90b3603940d28091013e20b426780b0813f02340684093820a024c7268964813b001c0538105042a0a6c023800f02e2062c37885fb056e0ab42998377064249446af825503822bbc068406d804a01b404e80d5136227844bd81e313e5027607f89ff01aa50ec526406d8a5a292a023c0a7020a003c0238583042a001c04e404782da055c0538007008e03840368a0502e2297c51389c3110626a2036c171020a003c081815708ba029c2ae8b0f02421cec41485f5140e067c17d8356808f039c070400f808e029c0074047820a06b410d803a801f01b408285fd0a720854003829b0bf214cc0df817127a6003c043844f260203440bc80ad008e4a5c06382f9023e03941608f0f04a60acc954400f820a17f429c8215000e0a6c29981bf098a17540078109023e200c1f1807506ea453c8b78eff04b6458a007c06d020a17f429c8215000e0a6c29981bf098a1754007865b015e00241ba809e815f17f429c8533037e1314007817f0276)))) (q (q (ReplayFast.packedGroup 6 0x3f32015d2e9263a0f52014c281076a0edc7cd401b8036009400780968037027400d80a3149e0b4c0148a630cc60352014ca4f05a6035472c86770e6a277c3da819b0475009e04e806c804b08a40538025005200ac16980d50422009a015c005027204c40078a09133227fc16e8651238e27f41f08e5908d61ef40f24029814e00ac0148a068057028c114800f14c600a61318024804f003c09c8a4f122219dc03d89df07f20492012c09d0452003c0538a050037221c0134015802a006c0148070802b006c0148015046500661b0883d1405005601e8019003604d400e8547014e005414e829b023e006400d8277012a38ac79e85ed004a04fc03f4025803a061c034824f0416451c2eb9144803300f4012801d007a151c08f823f005a0d2c28f801b007e06ec053801500320a7401586890dbe0bbc021867c807f2bbc276801d007a151c11f802d0696054400d80d1014e00640a5403d803600a40468382805b157401284ed003a02348494025803a08fc012402b89e2012c14d829d00561b7a012c029003608cc7c18024805709c46fd40198036005414e829b0606019410e9209005208cc00c8025875634a409a4019802a0a7414d83030036019410e9209005201c408f823309d22c14145832b1e8604d200ac03d002a006c0148393003200940158169046608fc79e950f007e01f40494025803600a41c98233004a05cc7b5823f2a1e00b401fc183217a0da484b402da12a3e34887910d221608c4165402b8606388c0bc83a503de13b428582c68033006c00c803f007a00a41c9802b1096015c049402b9096013c0164019803600a40158e2b047e13a4a538019001a018c03c81e100e1024e886910f0136445a031c0ef23d500fe00d80291aae4b0c119403d803600a41c98efd1df600f478284ff076a3bc42ef831d17d631643d392b7059e0c9a01ecefb1dfa3bc401281731d860edc02e85a71e023dac11f8f031df23b7c2f2803f1f85009671193a102f1005600d8029007a005488b8ef1221a00948874015802a3bec42581890306457411f9098807b006c014837b00563dac961803b09d613b46ab94c923d635140bc932103d23aea015c01b005208ca00ac02b005a013c01e809f002a313c5f582cf18b1013e5c5836700fa018c772403d847e4a0c03c804f06cd00b67828189030605f48ba90a1047e43a2015c02b1e0a45a40c4817d06da45d496c90e880570ed40568efd1716062496c9164804b015c010c3930135006e015802d0142006c003800f019e009405380d5004219a45024025848205642c2803c804333bc429401b805a028400d802901260de200dc021005600b4049807b0052033c095838508964e3c0538025021602a400d820b040226ca010c02b005a0074049807b0052033c0958385014e009409f85cf0152006c10582010042517c5aa40a9803a0d842358911053e0b4c0108bff180607445fc40a18452025e00e842e812700241148077803a151a016c0770059023600385330a72028203bc07706ee00742a381c9014e225402281da80ef00a4016811f05e100b6094814e8057029c0154025803a0a6c0848024805700ac0148077005a0de400e829b023e042423f8025819e033405b82c9004900ae0168085016a02a407580870606088c01581632a1901a650380d51d062812022c2e105a6281a015c14d04be00b4014807706f2047c00e81cd072600ac2678c99053a08ac22c80b1008a01a464687890ba202341a2809721b102360bd90dc80d303641a14045830a05dc10382ff21d900ae0678169029a0c0c054802d005201dc1bc811f003a01ec1c983ab0256163c26186c508a2059c015804508b201a4046836080d3030c00d822b040e061417f919c808b05fc935402b81d6088c1bc811f25a6499c06e80f11a8a01140f480bb03ae00aa022c303028100b60148077002208a417e801d085e04a4022885500d211b49b183ab02561144210802d25a6059c6db80f504b205341714045805201dc13f82a7008a02242cb8229003a029c1b281b280ef024c03b80cd03e209a4287830303e5024e274950c80ef135c303807e8053024c03b8029018e03b4133851b06e61582076c09300ee099c1b9811f26ea0342070c0df05d903660bd90d2818f143409583ab071622dc79e402980ee024c014837104cd00a6049807700520eac7c8853f06e61992058c257068605ec0c290d280ef024c03b80cf01da01dc05840a181be09f4050854080ef024c1b8850d103200a406f80c704fa126c2aa855101b201dc85181f71099036640c8134818f0dc427481548053024c07080c701b212cc1a4834d0096040c2ae8aef069604ac228838d005205849d980eb2632087c06e80fd0dbd00a62598349069a040c0258513003a00a45ee94010bf608ec321402995de04ac1c684510aba0d2c053829d0536051c36f8271278e00a2081c04b0756072c5e180490a0a0e340a98151005208e446080dd01fb09c408440d981260364070827d09e20eac058837301db047c9b7856081b3037c06c40e181be1434276827d01b30e2c24d8aef0255031e06381d90896053a021c8530085031e0498373023e4dbc7114093818e5514049815a818f024c9348246812749a4a7c88190a1a04a404984ed0269024e0498544816b046430a40b1819e0582057c01d2159) (ReplayFast.packedGroup 6 0x5402b800b1c163fa48a6802f01061c4c38892470ba24ba48718073107e42f400884e701d20cd200ac07b171601cc705883f00f10006000916a802300cc887807b001642f403c803109ce1cfa000c001226d00369cf92e8800301ec00a8183217a000400f801d00220034227804901c608cc053829b053a090c5ec88c729e5004600f801d002a060c85e817d031203dc08780a705364c8c03d83310022402c41f8b131e8601bc00b826f1181007e00a8183217a03dc03d8020802b0054854802f003d008614292a11815007e991900e802b043c8d7900f0016015c041871324ea03c4115824d049242f40a184e709ca4642005c009001602aca7c8014801708a400a840f0015005e00480d0802b00241c14011805a3ba2004c0110452021406780cd002a005c1ba801f00123d6c8d7919522d6022c02e80392656008487d8cd3020e0424097850701a6097c0b24009802208a400b8375019e3d7400491988043071411480a705da085c03a869f0535007e00880230022471a00bc011004100261cd8008802b00440668fa68023005c008801506ee005c8e891951d0239f401e811f010e021406780e50166041c7ad801f01b6010c1cf845b0726521c8ea4017819e00f40138015023e0ddc04280cd020e00a4069805d076e00ac8ce8f5f00720e6c0458017006e0d0201ec0cd004e004c030801506ee021c042807b019e038c0208e7f23a246547d18f5b09f6010c1c9839f23aa011c3ce879306520cdc1b583bb077a0ff41fd843d23ae476c397803d23b20fac08b4047a3a244dc3a787031506539c87d90bd09e224f428a85fb01ad010e045803909b244dc199878d0f261c743818af9014a539c0d091d528b242f2020c06100520edc015919d1ebe00e41cd808b05d6005c1a080fb006f12b40da402b89f6169c1e6801680533ea47c98f27057e3e72013c01506e60ddc8d7912d230e46f415f8028802b009c0058edb002a00dc140811100823d640218008804f4c440054015806e002c76d828300163b6c01b8015019a00748c38f9d00ba0edc01583d90f4e4adc2a3802707ee10441a38503234100ae2ea8546802b002c01b8edb002a00740058edb230e10bc1fb908b2166449401b830d00ce022499590ef02ee00ac12f9300806f46540058edb235e44dc00e80370542474484590bd019e3d6c00891af054247440d4839f04f2011c87d84e90fdd00de8d791370016019c15091d1211642f4273916b01124cac02090fb1eb605dc0d48037002303347d14009813200241bb800b002a0a04845932b225a43d485d8177019a0042004c229014e002406691b7227e04047d3804f0b69010e8d78f590736461a01ac0cf019607747884023801600d48cc8023019e03340048f5d02020e6c50e4035819a47847d38023227e169c8db4029819e3d62011c00b06ea008606791c72332478489f82bf1eb900568b0828122b1002e00a80cd002a002c9c18021103217ea010c015001601ac83d8229003a151c010916b22ee0bdc8ac402184520054005801d0a8e4e0c0538289086e428c12381a304d62a140868a7c8023461c8d7912d1f42074c7ac400b802a004c0108111230e033c06680a71eb23e848b08059011600e48968229003a0a74008822b11d2401c00590bb09da21542a290f509ea073c07c400b811600e409681a900161cf40a240218452007400a82f1019e033401080230be20eac023804310aa089401a8f5b232a0f5c85e4023800a00a40118fa2808708a400e85f90a12010c27685448087011c1d581c7006a3e8c87d90bd226e1e548ca40358502016c8594021845201dc1784015802a008405e826d2329008678b82f71e1900560108f171e3a00542868386802b008478e8f1707123c44a7c80211e2e0e24788825d00423c74114801d0a8e00542f88f211e2e00d4762401580423c7400a8f1704520e247888ccb00a6010c02580e526c9012e11480211e3a007415740439e2e00742a383891e2253b42fc401580423c5c1c38229003a008478e80150a8e175478b80131e1a49a49388a6d000a0974777800d1e463b1402f83b90e963c843b185f1078e3bdc0e780b9041e3b8c0d08f428043008402191d0802b005425b8544808708a41c18a6d23b649a487d9271232a00cc00980812686017c1d080f30e924a8411592750daa42f2010c01300420e0c1829271021e4c847ff403587720012010c3050069004e833801320b5005e02e80628027008482280130096002476e836920e2037c00b90731ed6024418440178026012c01080091dba00cc82280e1002e015402190608043004c182829910323b7200bc0570042012a009c065002e004a032d06f1e6a0afc8224017802e41ba031c3b705a1004e067813320de3b74009803307264abc9dc833e8097004c822804b0452033c79a806306ea0afc83740638026033c79a839b019a3dbc053904520c216d41db804f87662f7a025c013009604cc40c8298809741141b9837720c241bc2d385e71ede09940648f3480273b741828033208a0da4838804b003a047c02783710026418403e83671ed641ca027cedd20de08cc05f804280270dc48308cf320e6004c125404ba08a3b74019830502c2225c8b892a12052328427381831e6a032c7b780c103a9010e9b79038807f1edc154403d8aa2023a016d031021e)) (q (ReplayFast.packedGroup 4 0x140538a0313fa266450483ad0ca20e5c39840118012001405389fd140a039c007c1eb03e9002600280a7003a0024502400d800a029c4ff4009800a029c4ff8003000a029c4fe89990cee0b744e5838f007d0016002800f001200042c2800c801300042c2858b014e002c082818d02ae047c0628008801f00140058011001e06342c340058002157400580d5000a004c0c68e5d0e6a1dac073885312e2128c152819f0412297c4d58945009a2772009c00500230354000855d01ce11ac251887b14c5001606f800b000a0bb40b740058002162c06a8003000a00740f583c301e20c2c80a40058006001400889a9110e1b6c1d6401185a60ce40b58970800b0fdc0018105018a042400980ff0786265a000c0d50002055400e800b023e00ec10d8005049e3e0c1e18010800b0554005803b0436047c00e80011f060eac04c8004802326a474189aa801b03541088a5c800b029c0228a0705b218a41b7400180160eac0028f830baa0e4c01285f90bfa0a3428482bd015e000419f87af0e320004065800b006a1244028803127563e1a004c2c90031000600080091e2d000603d8071002a004400091af0016047c02b807b002646549958109006643ec5ec825f0019005603d82328023000403d91af046601c4009800b023e0cac08492a704be) (q (ReplayFast.packedGroup 3 0x266411d82dd0c2200fa002c0d50002039c053800913f2120c0028a068013003400e80d50002397439d882905a60054006801d0002003c52f8a2700060022007c0d510a625c417782a50412314c0088003001e08344ca400d81aa3974399877d00260c4c4c7800d01aa000472e873b10520b4c00acccf0e4a289a009c00302ae003e06a8e5d0e661df44b884a902d5003606a80e7001a003c008400d81aa397439d88290e661df4189800c8023035472e87330efa0c4c4c7400d800223344c0400991c226a2002c00307450006053800513fa00140538009140e15bc0004009801603840068009002200042c281570006) (ReplayFast.packedGroup 2 0x3000203540038e5d0e661df4002846b01ce259c43d89ef02ba2972001c0070016009408f801a8003000400285868003001c00280d508d6000400580030012093c512902f023e236c0ab8a5c8013001c00581150035001e00280d5014e002c5018007004a281408f8e8313fe281c33b80031396)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33968 : (runProg 6 (evenMask 217) (s33968,get4 s33968 0) p33968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h79 h80 h84 h88 h98 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s33968 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3829,(R Z7257 u104 104),(R u1 Z3 1)⟩,⟨Z1208,(R (R Z5263 u15 15) u79 79),Z1208,Z1208⟩,⟨(R Z2212 u44 44),Z5748,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u49 Z2908 49),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z4245 u15 15) u79 79),Z7495,(R u12 Z161 12)⟩,⟨Z1407,(R Z5331 u84 84),Z1407,Z1407⟩,⟨(R u45 Z2385 45),Z5863,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3047,(R (R (R Z6628 u64 64) u104 104) u128 128),Z3047,Z3047⟩⟩,⟨⟨Z554,Z4478,(R Z7616 u44 44),Z554⟩,⟨(R u93 Z1583 93),(R Z5446 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2588 49),Z6090,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3327,(R Z6833 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z999,(R (R (R Z5199 u15 15) u79 79) u84 84),(R (R Z7734 u44 44) u98 98),Z999⟩,⟨(R Z1869 u104 104),Z5583,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2772,Z6278,Z2772,Z2772⟩,⟨Z3617,Z7091,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R Z7310 u98 98),(R u65 Z29 65)⟩,⟨(R u93 Z1287 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2241,(R Z5791 u103 103),Z2241,Z2241⟩,⟨Z2965,(R (R (R Z6532 u28 28) u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u14 Z265 14),(R Z4277 u84 84),(R Z7518 u28 28),(R u14 Z265 14)⟩,⟨(R u29 Z1469 29),(R Z5359 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5978,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3088,Z6668,Z3088,Z3088⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4592 u103 103),(R (R (R Z7645 u44 44) u88 88) u98 98),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5477,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R Z6130 u98 98),Z2645,Z2645⟩,⟨Z3384,(R (R Z6880 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z1095,(R (R (R Z5215 u15 15) u79 79) u106 106),(R (R (R Z7768 u64 64) u98 98) u128 128),Z1095⟩,⟨Z1945,(R Z5632 u106 106),Z1945,Z1945⟩,⟨Z2791,Z6386,Z2791,Z2791⟩,⟨Z3674,(R (R Z7144 u64 64) u128 128),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4196 u15 15) u79 79),(R Z7338 u88 88),(R u65 Z62 65)⟩,⟨Z1343,(R (R (R Z5295 u15 15) u79 79) u106 106),Z1343,Z1343⟩,⟨(R u109 Z2314 109),Z5815,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z2996 u106 106),(R Z6564 u98 98),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z325 u8 8) u15 15),Z4322,(R Z7548 u44 44),(R (R Z325 u8 8) u15 15)⟩,⟨(R u93 Z1494 93),(R Z5385 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),Z6012,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6712 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z906,(R Z4636 u103 103),(R Z7675 u88 88),Z906⟩,⟨Z1787,Z5516,Z1787,Z1787⟩,⟨(R Z2676 u84 84),(R (R Z6168 u64 64) u128 128),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3491,(R Z6952 u44 44),Z3491,Z3491⟩⟩,⟨⟨Z1140,(R (R Z5231 u15 15) u79 79),(R (R Z7797 u44 44) u104 104),Z1140⟩,⟨Z2001,Z5670,Z2001,Z2001⟩,⟨Z2820,(R Z6424 u44 44),Z2820,Z2820⟩,⟨Z3735,(R Z7205 u98 98),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4223 u15 15) u79 79) u103 103),(R (R Z7369 u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1380,(R (R Z5311 u15 15) u79 79),Z1380,Z1380⟩,⟨(R u45 Z2331 45),(R Z5837 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3023,Z6594,Z3023,Z3023⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4366,(R Z7579 u28 28),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5408 u84 84),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2529 49),(R Z6056 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3233 u64 64),(R Z6799 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z959,Z4686,(R (R (R Z7704 u28 28) u64 64) u128 128),Z959⟩,⟨Z1822,Z5550,Z1822,Z1822⟩,⟨Z2737,Z6222,Z2737,Z2737⟩,⟨Z3546,(R (R Z7030 u64 64) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z1172,(R (R Z5247 u15 15) u79 79),(R (R (R Z7822 u44 44) u64 64) u128 128),Z1172⟩,⟨(R u45 Z2084 45),Z5719,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2852,(R (R Z6456 u88 88) u98 98),Z2852,Z2852⟩,⟨Z3773,(R Z7234 u88 88),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3848,(R (R Z7265 u44 44) u104 104),(R u1 Z11 1)⟩,⟨Z1216,(R (R Z5267 u15 15) u79 79),Z1216,Z1216⟩,⟨Z2220,(R Z5754 u106 106),Z2220,Z2220⟩,⟨(R u113 Z2933 113),(R Z6500 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4250 u15 15) u79 79),(R (R Z7502 u88 88) u98 98),(R (R Z191 u76 76) u84 84)⟩,⟨Z1411,(R Z5338 u84 84),Z1411,Z1411⟩,⟨(R u109 Z2409 109),Z5867,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3051,(R Z6638 u44 44),Z3051,Z3051⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4510,(R (R Z7629 u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨Z1606,(R Z5457 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2602 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3335,(R (R Z6840 u98 98) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z1008,(R (R (R Z5203 u15 15) u79 79) u84 84),(R (R (R Z7741 u44 44) u98 98) u104 104),Z1008⟩,⟨(R u45 Z1879 45),Z5605,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2776,Z6350,Z2776,Z2776⟩,⟨Z3632,(R Z7100 u44 44),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R (R Z7319 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1304,(R (R Z5283 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2285,(R Z5797 u106 106),Z2285,Z2285⟩,⟨Z2971,(R (R Z6540 u98 98) u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4288 u84 84) u106 106),(R (R Z7524 u44 44) u98 98),(R u72 Z277 72)⟩,⟨(R u29 Z1477 29),(R Z5368 u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2494 49),(R Z5986 u28 28),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3098,Z6680,Z3098,Z3098⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4602,(R (R Z7653 u44 44) u88 88),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5485 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2651,(R Z6138 u104 104),Z2651,Z2651⟩,⟨Z3433,Z6901,Z3433,Z3433⟩⟩,⟨⟨Z1107,(R (R Z5219 u15 15) u79 79),(R Z7772 u104 104),Z1107⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5636 u106 106),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2801,(R (R Z6400 u64 64) u128 128),Z2801,Z2801⟩,⟨Z3690,(R (R Z7162 u64 64) u128 128),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4204 u15 15) u79 79),(R Z7344 u28 28),(R u65 Z67 65)⟩,⟨Z1347,(R (R Z5299 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u109 Z2318 109),(R (R Z5820 u103 103) u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3000,(R Z6570 u104 104),Z3000,Z3000⟩⟩,⟨⟨(R u72 Z380 72),(R Z4338 u103 103),Z7553,(R u72 Z380 72)⟩,⟨(R u93 Z1498 93),(R Z5389 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),Z6024,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3179 u64 64),Z6751,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z927,(R Z4648 u103 103),(R (R (R Z7687 u64 64) u88 88) u128 128),Z927⟩,⟨Z1799,Z5526,Z1799,Z1799⟩,⟨(R Z2680 u84 84),Z6184,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3500,(R (R Z6974 u88 88) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z1145 u88 88),(R (R Z5235 u15 15) u79 79),(R Z7803 u104 104),(R Z1145 u88 88)⟩,⟨Z2035,(R (R Z5680 u103 103) u106 106),Z2035,Z2035⟩,⟨(R Z2834 u103 103),Z6432,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3756,(R Z7215 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4227 u15 15) u79 79) u106 106),(R Z7377 u44 44),(R u65 Z117 65)⟩,⟨(R Z1385 u28 28),(R Z5317 u84 84),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2335 45),(R Z5843 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3030,(R (R Z6602 u44 44) u104 104),Z3030,Z3030⟩⟩,⟨⟨(R u12 Z475 12),Z4388,(R Z7584 u28 28),(R u12 Z475 12)⟩,⟨(R u93 Z1531 93),(R Z5413 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2549 113),(R Z6064 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3255,(R Z6810 u104 104),Z3255,Z3255⟩⟩,⟨⟨Z980,Z4704,(R (R Z7708 u28 28) u104 104),Z980⟩,⟨Z1830,(R Z5560 u103 103),Z1830,Z1830⟩,⟨Z2749,Z6238,Z2749,Z2749⟩,⟨Z3564,(R (R Z7052 u64 64) u128 128),Z3564,Z3564⟩⟩,⟨⟨Z1193,(R (R (R Z5251 u15 15) u79 79) u106 106),(R (R Z7848 u64 64) u128 128),Z1193⟩,⟨(R Z2133 u106 106),(R Z5726 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2861 u64 64),(R (R Z6466 u44 44) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3795,(R (R Z7240 u28 28) u104 104),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R Z7272 u44 44),(R u65 Z21 65)⟩,⟨(R Z1225 u8 8),(R (R Z5271 u15 15) u79 79),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2225,(R Z5765 u103 103),Z2225,Z2225⟩,⟨Z2946,(R (R Z6508 u28 28) u44 44),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z227 65),(R Z4256 u84 84),(R Z7508 u88 88),(R u65 Z227 65)⟩,⟨Z1446,(R Z5346 u84 84),Z1446,Z1446⟩,⟨(R (R Z2456 u44 44) u64 64),Z5939,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R (R Z3076 u28 28) u44 44),(R (R (R Z6652 u44 44) u64 64) u128 128),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4553,(R (R (R Z7636 u28 28) u44 44) u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5463,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2612 113),Z6108,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3351,(R (R Z6855 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5207 u15 15) u79 79) u84 84),(R (R Z7745 u98 98) u104 104),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),(R Z5609 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,(R Z6358 u28 28),Z2780,Z2780⟩,⟨Z3639,(R (R Z7111 u44 44) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R Z7324 u104 104),(R u1 Z38 1)⟩,⟨(R Z1328 u28 28),(R (R (R Z5287 u15 15) u79 79) u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2293 u76 76),Z5804,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2979,(R Z6548 u98 98),Z2979,Z2979⟩⟩,⟨⟨Z292,(R Z4302 u84 84),(R Z7528 u98 98),Z292⟩,⟨(R u93 Z1486 93),(R Z5376 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),Z5994,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3103 u128 128),Z6694,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4612,(R (R Z7661 u88 88) u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1734,Z5496,Z1734,Z1734⟩,⟨Z2659,Z6148,Z2659,Z2659⟩,⟨Z3451,Z6918,Z3451,Z3451⟩⟩,⟨⟨Z1116,(R (R Z5223 u15 15) u79 79),(R Z7776 u44 44),Z1116⟩,⟨(R (R Z1976 u98 98) u104 104),Z5642,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2807,(R Z6408 u28 28),Z2807,Z2807⟩,⟨Z3707,(R Z7177 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4211 u15 15) u79 79),(R Z7349 u28 28),(R u1 Z89 1)⟩,⟨Z1353,(R (R Z5303 u15 15) u79 79),Z1353,Z1353⟩,⟨(R u109 Z2322 109),(R Z5827 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3005,Z6578,Z3005,Z3005⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4350,(R (R Z7567 u28 28) u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1502 29),(R (R Z5394 u84 84) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),Z6032,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3202,Z6755,Z3202,Z3202⟩⟩,⟨⟨(R Z932 u84 84),(R Z4662 u106 106),(R (R Z7691 u28 28) u98 98),(R Z932 u84 84)⟩,⟨(R Z1812 u103 103),Z5537,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2708 113),(R Z6196 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3512,(R Z6986 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z1155,(R (R (R Z5239 u15 15) u79 79) u103 103),(R (R (R Z7807 u64 64) u104 104) u128 128),Z1155⟩,⟨Z2044,(R Z5692 u106 106),Z2044,Z2044⟩,⟨(R Z2838 u103 103),Z6440,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3761,Z7221,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4233 u15 15) u79 79),(R (R Z7391 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1392,(R Z5322 u84 84),Z1392,Z1392⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5847 u106 106),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3034,(R Z6610 u104 104),Z3034,Z3034⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4416,(R Z7598 u44 44),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1554 29),(R Z5423 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),(R Z6074 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3261 u128 128),(R (R Z6818 u28 28) u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z985 u84 84),Z4730,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),(R Z985 u84 84)⟩,⟨Z1852,(R Z5564 u103 103),Z1852,Z1852⟩,⟨Z2757,(R Z6250 u28 28),Z2757,Z2757⟩,⟨Z3575,Z7082,Z3575,Z3575⟩⟩,⟨⟨(R Z1197 u88 88),(R (R Z5255 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2159 u44 44),(R Z5732 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2867,(R Z6474 u88 88),Z2867,Z2867⟩,⟨Z3811,(R Z7245 u28 28),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R (R Z7291 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u29 Z1266 29),(R (R Z5275 u15 15) u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2237,(R Z5773 u106 106),Z2237,Z2237⟩,⟨Z2958,(R Z6518 u28 28),Z2958,Z2958⟩⟩,⟨⟨Z247,(R Z4268 u84 84),(R Z7513 u28 28),Z247⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5354 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z5960,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3081,Z6660,Z3081,Z3081⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4572,(R (R Z7641 u28 28) u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1644 80),(R Z5473 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2616 113),(R Z6122 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3359,(R Z6863 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5211 u15 15) u79 79),(R (R (R (R Z7753 u44 44) u64 64) u98 98) u128 128),(R u93 Z1077 93)⟩,⟨Z1936,(R (R Z5625 u103 103) u106 106),Z1936,Z1936⟩,⟨Z2784,Z6368,Z2784,Z2784⟩,⟨Z3645,(R Z7124 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3963,(R (R Z7331 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1335,(R (R (R Z5291 u15 15) u79 79) u103 103),Z1335,Z1335⟩,⟨(R u45 Z2300 45),Z5808,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2990,(R Z6556 u98 98),Z2990,Z2990⟩⟩,⟨⟨Z319,(R Z4310 u84 84),Z7536,Z319⟩,⟨(R u93 Z1490 93),(R Z5381 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),(R Z6002 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6702,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4624 u103 103) u106 106),(R (R Z7667 u44 44) u88 88),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨Z2666,Z6156,Z2666,Z2666⟩,⟨Z3456,(R Z6947 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z1127,(R (R (R Z5227 u15 15) u79 79) u103 103),Z7784,Z1127⟩,⟨Z1987,(R Z5655 u103 103),Z1987,Z1987⟩,⟨Z2812,Z6416,Z2812,Z2812⟩,⟨Z3716,(R (R Z7187 u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4218 u15 15) u79 79),(R Z7356 u98 98),(R u1 Z99 1)⟩,⟨Z1357,(R (R Z5307 u15 15) u79 79),Z1357,Z1357⟩,⟨(R u109 Z2326 109),(R Z5832 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3012,Z6586,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z441 65),Z4358,(R Z7572 u88 88),(R u65 Z441 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5399 u84 84) u106 106),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2525 49),Z6046,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3208 u128 128),(R Z6768 u28 28),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z941,(R Z4672 u106 106),(R (R (R (R Z7696 u28 28) u64 64) u98 98) u128 128),Z941⟩,⟨(R Z1817 u103 103),Z5542,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),Z6210,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3531,(R (R Z7008 u64 64) u128 128),Z3531,Z3531⟩⟩,⟨⟨Z1165,(R (R Z5243 u15 15) u79 79),(R (R (R Z7816 u64 64) u104 104) u128 128),Z1165⟩,⟨(R Z2054 u8 8),(R Z5709 u103 103),(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2844,(R (R Z6448 u64 64) u128 128),Z2844,Z2844⟩,⟨Z3765,(R (R Z7230 u88 88) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4238 u15 15) u79 79),(R Z7490 u28 28),Z139⟩,⟨Z1396,(R Z5326 u84 84),Z1396,Z1396⟩,⟨(R (R Z2381 u78 78) u106 106),Z5855,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3042,(R Z6620 u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u12 Z515 12),Z4454,(R Z7609 u104 104),(R u12 Z515 12)⟩,⟨(R u29 Z1566 29),Z5434,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2577 49),Z6082,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3319,(R (R Z6829 u28 28) u98 98),Z3319,Z3319⟩⟩,⟨⟨Z992,(R (R (R Z5195 u15 15) u79 79) u84 84),(R (R (R Z7726 u28 28) u64 64) u128 128),Z992⟩,⟨(R (R Z1865 u98 98) u104 104),Z5577,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2768,Z6260,Z2768,Z2768⟩,⟨Z3613,Z7086,Z3613,Z3613⟩⟩,⟨⟨Z1202,(R (R Z5259 u15 15) u79 79),Z1202,Z1202⟩,⟨Z2203,Z5739,Z2203,Z2203⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6484 u88 88),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨Z3821,(R (R Z7250 u44 44) u98 98),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R Z7258 u44 44),(R u1 Z4 1)⟩,⟨Z1210,(R (R Z5264 u15 15) u79 79),Z1210,Z1210⟩,⟨Z2217,Z5749,Z2217,Z2217⟩,⟨(R u113 Z2921 113),(R (R Z6494 u28 28) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z4246 u15 15) u79 79),Z7497,(R Z164 u8 8)⟩,⟨Z1408,(R (R Z5332 u84 84) u103 103),Z1408,Z1408⟩,⟨(R u45 Z2393 45),Z5864,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3048,(R Z6630 u44 44),Z3048,Z3048⟩⟩,⟨⟨Z558,Z4490,(R (R (R Z7617 u44 44) u64 64) u128 128),Z558⟩,⟨(R u93 Z1590 93),Z5448,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),Z6092,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3328,(R Z6834 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z1001,(R (R (R (R Z5200 u15 15) u79 79) u84 84) u103 103),(R Z7738 u98 98),Z1001⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z5591 u106 106),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2773,Z6282,Z2773,Z2773⟩,⟨Z3618,Z7092,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,Z7311,(R u65 Z30 65)⟩,⟨(R u93 Z1292 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2273,(R Z5792 u103 103),Z2273,Z2273⟩,⟨Z2967,(R Z6534 u98 98),Z2967,Z2967⟩⟩,⟨⟨(R u14 Z267 14),(R Z4278 u84 84),(R Z7519 u28 28),(R u14 Z267 14)⟩,⟨(R u29 Z1472 29),(R Z5363 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2490 49),Z5980,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3092,(R (R Z6672 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4593 u106 106),(R (R Z7646 u88 88) u98 98),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5480,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2646,(R Z6132 u98 98),Z2646,Z2646⟩,⟨Z3385,(R (R Z6883 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z1096,(R (R Z5216 u15 15) u79 79),(R (R Z7769 u44 44) u104 104),Z1096⟩,⟨Z1948,(R Z5633 u106 106),Z1948,Z1948⟩,⟨Z2795,Z6390,Z2795,Z2795⟩,⟨Z3675,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4198 u15 15) u79 79),(R Z7339 u88 88),(R u65 Z63 65)⟩,⟨Z1344,(R (R (R Z5296 u15 15) u79 79) u106 106),Z1344,Z1344⟩,⟨(R u109 Z2315 109),(R (R Z5817 u103 103) u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2997 u106 106),(R (R (R Z6566 u64 64) u98 98) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z329 72),Z4332,(R Z7549 u44 44),(R u72 Z329 72)⟩,⟨(R u93 Z1495 93),(R Z5386 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),Z6014,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6737 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z907,(R Z4640 u103 103),(R (R (R Z7677 u64 64) u88 88) u128 128),Z907⟩,⟨Z1788,Z5522,Z1788,Z1788⟩,⟨(R Z2677 u84 84),Z6170,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3495,Z6953,Z3495,Z3495⟩⟩,⟨⟨(R Z1142 u88 88),(R (R Z5232 u15 15) u79 79),(R (R Z7799 u44 44) u104 104),(R Z1142 u88 88)⟩,⟨Z2031,Z5671,Z2031,Z2031⟩,⟨Z2822,Z6426,Z2822,Z2822⟩,⟨Z3738,Z7206,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4224 u15 15) u79 79) u103 103),(R (R Z7370 u44 44) u104 104),(R u1 Z104 1)⟩,⟨(R Z1381 u28 28),(R (R Z5312 u15 15) u79 79),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2332 45),(R Z5839 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3026,Z6596,Z3026,Z3026⟩⟩,⟨⟨(R u14 Z466 14),Z4370,(R (R Z7580 u28 28) u104 104),(R u14 Z466 14)⟩,⟨(R u93 Z1527 93),(R Z5410 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2530 49),(R Z6058 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3234 u64 64),(R (R Z6805 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z960,Z4694,(R (R (R Z7705 u28 28) u44 44) u104 104),Z960⟩,⟨Z1824,Z5554,Z1824,Z1824⟩,⟨Z2742,Z6226,Z2742,Z2742⟩,⟨Z3547,Z7039,Z3547,Z3547⟩⟩,⟨⟨Z1186,(R (R Z5248 u15 15) u79 79),(R (R (R Z7826 u44 44) u64 64) u128 128),Z1186⟩,⟨(R u109 Z2121 109),Z5721,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2853,(R Z6458 u88 88),Z2853,Z2853⟩,⟨Z3774,(R (R (R Z7237 u64 64) u88 88) u128 128),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3850,(R Z7266 u104 104),(R u1 Z18 1)⟩,⟨Z1219,(R (R Z5268 u15 15) u79 79),Z1219,Z1219⟩,⟨Z2222,Z5757,Z2222,Z2222⟩,⟨(R u113 Z2934 113),(R (R Z6502 u28 28) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4251 u15 15) u79 79),(R Z7503 u88 88),(R u1 Z195 1)⟩,⟨Z1412,(R Z5342 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2411 109),Z5868,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3052,(R Z6644 u44 44),Z3052,Z3052⟩⟩,⟨⟨(R Z562 u76 76),(R Z4524 u103 103),(R (R (R Z7633 u28 28) u88 88) u98 98),(R Z562 u76 76)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5458,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2603 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3337,(R (R Z6841 u44 44) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R Z1011 u28 28),(R (R (R Z5204 u15 15) u79 79) u84 84),(R (R Z7742 u98 98) u104 104),(R Z1011 u28 28)⟩,⟨(R u109 Z1905 109),Z5606,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,Z6352,Z2777,Z2777⟩,⟨Z3633,(R (R Z7106 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3880,(R Z7320 u88 88),Z35⟩,⟨Z1307,(R (R Z5284 u15 15) u79 79),Z1307,Z1307⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5799 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2972,(R (R Z6542 u44 44) u98 98),Z2972,Z2972⟩⟩,⟨⟨(R u72 Z285 72),(R Z4294 u84 84),(R Z7525 u98 98),(R u72 Z285 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5373 u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u49 Z2495 49),(R Z5988 u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3099 u128 128),(R (R Z6686 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z830,Z4604,(R Z7654 u88 88),Z830⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5487 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R Z6140 u104 104),Z2652,Z2652⟩,⟨Z3434,(R Z6906 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z1108,(R (R Z5220 u15 15) u79 79),(R Z7773 u104 104),Z1108⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5637 u106 106),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2802,(R Z6402 u88 88),Z2802,Z2802⟩,⟨Z3691,(R (R Z7169 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4206 u15 15) u79 79),(R (R Z7345 u28 28) u104 104),(R u65 Z69 65)⟩,⟨Z1348,(R (R Z5300 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u109 Z2319 109),(R (R Z5821 u103 103) u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3002,(R Z6572 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4340 u103 103),Z7555,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1499 93),(R (R (R Z5390 u84 84) u103 103) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3181 u64 64),(R Z6752 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z928,(R Z4652 u106 106),(R (R Z7688 u28 28) u98 98),Z928⟩,⟨Z1800,Z5530,Z1800,Z1800⟩,⟨Z2681,(R Z6186 u88 88),Z2681,Z2681⟩,⟨Z3501,(R (R (R Z6981 u64 64) u88 88) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R Z1147 u88 88),(R (R Z5236 u15 15) u79 79),(R Z7804 u104 104),(R Z1147 u88 88)⟩,⟨Z2038,(R Z5685 u103 103),Z2038,Z2038⟩,⟨Z2835,Z6434,Z2835,Z2835⟩,⟨Z3758,(R Z7216 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4228 u15 15) u79 79) u106 106),(R (R (R Z7382 u44 44) u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1388,(R Z5318 u84 84),Z1388,Z1388⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5844 u106 106),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3031,(R (R Z6604 u44 44) u104 104),Z3031,Z3031⟩⟩,⟨⟨(R u14 Z478 14),(R Z4392 u103 103),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u14 Z478 14)⟩,⟨(R u93 Z1533 93),(R Z5414 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2550 113),Z6066,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3258 u128 128),(R Z6811 u44 44),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z981,Z4716,(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),Z981⟩,⟨Z1831,(R Z5561 u103 103),Z1831,Z1831⟩,⟨Z2750,Z6242,Z2750,Z2750⟩,⟨Z3566,Z7054,Z3566,Z3566⟩⟩,⟨⟨Z1194,(R (R Z5252 u15 15) u79 79),Z1194,Z1194⟩,⟨Z2156,(R Z5728 u103 103),Z2156,Z2156⟩,⟨Z2863,(R (R Z6468 u44 44) u88 88),Z2863,Z2863⟩,⟨Z3799,(R (R Z7241 u28 28) u44 44),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R Z7275 u44 44),(R u65 Z22 65)⟩,⟨(R Z1226 u8 8),(R (R Z5272 u15 15) u79 79),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2230,(R Z5768 u106 106),Z2230,Z2230⟩,⟨Z2947,(R Z6510 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R u65 Z232 65),(R Z4258 u84 84),(R Z7509 u88 88),(R u65 Z232 65)⟩,⟨Z1452,(R Z5347 u84 84),Z1452,Z1452⟩,⟨(R (R Z2457 u16 16) u44 44),Z5954,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6654,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4556,(R (R Z7637 u28 28) u88 88),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5464,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2613 113),Z6114,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3352,(R (R Z6856 u44 44) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5208 u15 15) u79 79),(R (R Z7746 u98 98) u104 104),(R u29 Z1057 29)⟩,⟨Z1924,(R Z5610 u106 106),Z1924,Z1924⟩,⟨Z2781,(R Z6362 u98 98),Z2781,Z2781⟩,⟨Z3641,(R (R (R Z7117 u64 64) u88 88) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R Z7325 u44 44),(R u1 Z39 1)⟩,⟨(R Z1329 u28 28),(R (R (R Z5288 u15 15) u79 79) u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5805,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2983,(R Z6550 u98 98),Z2983,Z2983⟩⟩,⟨⟨(R Z298 u78 78),(R Z4304 u84 84),(R (R (R Z7530 u64 64) u98 98) u128 128),(R Z298 u78 78)⟩,⟨(R u93 Z1487 93),(R Z5378 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),Z5996,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3104 u128 128),Z6696,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4614,(R (R Z7662 u88 88) u104 104),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1735,Z5498,Z1735,Z1735⟩,⟨Z2660,Z6150,Z2660,Z2660⟩,⟨Z3452,(R Z6921 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z1117,(R (R Z5224 u15 15) u79 79),(R Z7778 u44 44),Z1117⟩,⟨Z1978,Z5644,Z1978,Z1978⟩,⟨Z2808,(R Z6410 u98 98),Z2808,Z2808⟩,⟨Z3708,(R Z7178 u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4212 u15 15) u79 79),(R (R (R Z7352 u28 28) u64 64) u128 128),(R u1 Z90 1)⟩,⟨Z1354,(R (R Z5304 u15 15) u79 79),Z1354,Z1354⟩,⟨(R u109 Z2323 109),(R Z5828 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3006,Z6580,Z3006,Z3006⟩⟩,⟨⟨Z406,Z4352,(R (R Z7568 u88 88) u98 98),Z406⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5395 u84 84) u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2522,Z6034,Z2522,Z2522⟩,⟨(R Z3205 u128 128),(R Z6756 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4664 u106 106),(R (R Z7692 u28 28) u98 98),(R Z933 u84 84)⟩,⟨(R Z1813 u103 103),Z5538,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2713 113),Z6198,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3514,(R Z6987 u28 28),Z3514,Z3514⟩⟩,⟨⟨Z1158,(R (R (R Z5240 u15 15) u79 79) u106 106),(R Z7808 u104 104),Z1158⟩,⟨Z2051,Z5697,Z2051,Z2051⟩,⟨(R Z2839 u103 103),Z6442,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3762,(R (R Z7227 u28 28) u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4234 u15 15) u79 79),(R (R Z7394 u64 64) u128 128),(R u65 Z128 65)⟩,⟨Z1393,(R Z5323 u84 84),Z1393,Z1393⟩,⟨(R u109 Z2357 109),(R Z5849 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3035,(R Z6614 u104 104),Z3035,Z3035⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4442 u106 106),Z7599,(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1555 29),Z5425,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),(R Z6076 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3263,(R (R Z6819 u88 88) u98 98),Z3263,Z3263⟩⟩,⟨⟨(R Z986 u84 84),Z4732,(R Z7718 u28 28),(R Z986 u84 84)⟩,⟨Z1853,(R Z5565 u103 103),Z1853,Z1853⟩,⟨Z2762,(R Z6254 u98 98),Z2762,Z2762⟩,⟨Z3589,(R Z7083 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R Z1198 u88 88),(R (R Z5256 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2160 u44 44),(R Z5734 u106 106),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6476 u88 88),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,⟨Z3813,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,Z7307,(R u65 Z26 65)⟩,⟨Z1278,(R (R Z5276 u15 15) u79 79),Z1278,Z1278⟩,⟨Z2238,Z5788,Z2238,Z2238⟩,⟨Z2959,(R Z6520 u28 28),Z2959,Z2959⟩⟩,⟨⟨(R u14 Z255 14),(R Z4273 u84 84),(R (R Z7515 u28 28) u44 44),(R u14 Z255 14)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5355 u84 84) u103 103),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z5968,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3082,Z6662,Z3082,Z3082⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4576,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5474 u106 106),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2617 113),(R Z6124 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3373,(R (R (R Z6868 u44 44) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5212 u15 15) u79 79),(R Z7757 u98 98),(R u93 Z1082 93)⟩,⟨Z1937,(R Z5626 u103 103),Z1937,Z1937⟩,⟨Z2785,(R Z6374 u44 44),Z2785,Z2785⟩,⟨Z3649,(R Z7133 u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4190 u15 15) u79 79) u84 84),(R (R Z7332 u28 28) u88 88),(R u1 Z43 1)⟩,⟨Z1337,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1337,Z1337⟩,⟨(R u45 Z2302 45),Z5809,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z2993 u106 106),(R Z6558 u98 98),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4312 u84 84),(R (R Z7538 u64 64) u128 128),(R (R Z321 u8 8) u15 15)⟩,⟨(R u93 Z1491 93),(R (R Z5382 u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),(R Z6004 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6706 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4626 u103 103),(R (R Z7668 u44 44) u88 88),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,Z5507,Z1770,Z1770⟩,⟨Z2668,Z6160,Z2668,Z2668⟩,⟨Z3458,(R Z6948 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z1128,(R (R (R Z5228 u15 15) u79 79) u106 106),Z7785,Z1128⟩,⟨Z1995,Z5659,Z1995,Z1995⟩,⟨Z2815,(R Z6418 u104 104),Z2815,Z2815⟩,⟨Z3722,Z7202,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4219 u15 15) u79 79),(R (R (R Z7361 u64 64) u98 98) u128 128),(R u1 Z100 1)⟩,⟨Z1358,(R (R Z5308 u15 15) u79 79),Z1358,Z1358⟩,⟨(R u109 Z2328 109),(R Z5833 u103 103),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3016,Z6588,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z447 65),Z4360,(R Z7576 u88 88),(R u65 Z447 65)⟩,⟨(R u29 Z1507 29),(R (R Z5400 u84 84) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2526 49),Z6050,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3209,Z6770,Z3209,Z3209⟩⟩,⟨⟨Z943,Z4676,(R (R Z7697 u28 28) u104 104),Z943⟩,⟨Z1818,(R Z5543 u103 103),Z1818,Z1818⟩,⟨Z2731,Z6212,Z2731,Z2731⟩,⟨Z3536,(R (R (R Z7015 u64 64) u104 104) u128 128),Z3536,Z3536⟩⟩,⟨⟨Z1167,(R (R Z5244 u15 15) u79 79),(R (R (R Z7817 u64 64) u104 104) u128 128),Z1167⟩,⟨(R Z2055 u8 8),Z5713,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2846,(R (R Z6450 u28 28) u88 88),Z2846,Z2846⟩,⟨Z3767,(R (R Z7231 u44 44) u88 88),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4240 u15 15) u79 79),(R Z7491 u98 98),Z141⟩,⟨Z1401,(R Z5328 u84 84),Z1401,Z1401⟩,⟨Z2382,Z5858,Z2382,Z2382⟩,⟨Z3043,(R Z6622 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z516 12),Z4456,(R (R (R Z7611 u64 64) u104 104) u128 128),(R u12 Z516 12)⟩,⟨(R u29 Z1568 29),(R Z5436 u106 106),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2578 49),Z6084,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3320,(R Z6830 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z993,(R (R (R Z5196 u15 15) u79 79) u84 84),(R (R (R Z7729 u28 28) u64 64) u128 128),Z993⟩,⟨(R (R Z1866 u98 98) u104 104),Z5578,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2769,(R Z6262 u104 104),Z2769,Z2769⟩,⟨Z3614,(R Z7088 u44 44),Z3614,Z3614⟩⟩,⟨⟨Z1203,(R (R (R Z5260 u15 15) u79 79) u103 103),Z1203,Z1203⟩,⟨Z2204,Z5742,Z2204,Z2204⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6486 u88 88),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨Z3823,(R Z7251 u98 98),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3843,Z7259,(R u1 Z6 1)⟩,⟨Z1212,(R (R Z5265 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2218,Z5750,Z2218,Z2218⟩,⟨(R u113 Z2927 113),(R (R Z6496 u28 28) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4247 u15 15) u79 79),(R (R Z7500 u64 64) u128 128),(R u72 Z174 72)⟩,⟨Z1409,(R (R Z5333 u84 84) u106 106),Z1409,Z1409⟩,⟨(R u45 Z2394 45),Z5865,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3049,(R Z6632 u44 44),Z3049,Z3049⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4502,(R (R Z7622 u64 64) u128 128),(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1592 93),Z5455,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),Z6094,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3331,(R Z6835 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z1002,(R (R (R (R Z5201 u15 15) u79 79) u84 84) u106 106),(R Z7739 u98 98),Z1002⟩,⟨Z1871,(R Z5601 u106 106),Z1871,Z1871⟩,⟨Z2774,Z6286,Z2774,Z2774⟩,⟨Z3619,Z7093,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,Z7314,(R u65 Z31 65)⟩,⟨(R u93 Z1293 93),(R (R Z5281 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2274,(R Z5795 u103 103),Z2274,Z2274⟩,⟨Z2969,(R Z6536 u98 98),Z2969,Z2969⟩⟩,⟨⟨(R Z270 u8 8),(R Z4280 u84 84),(R (R (R Z7521 u28 28) u64 64) u128 128),(R Z270 u8 8)⟩,⟨(R u29 Z1473 29),(R (R Z5365 u84 84) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2491 49),(R Z5982 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3093,Z6674,Z3093,Z3093⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4594 u106 106),(R (R (R (R Z7651 u64 64) u88 88) u98 98) u128 128),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5481 u103 103) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z6134,Z2647,Z2647⟩,⟨Z3390,Z6887,Z3390,Z3390⟩⟩,⟨⟨Z1101,(R (R Z5217 u15 15) u79 79),(R Z7770 u104 104),Z1101⟩,⟨Z1960,(R Z5634 u106 106),Z1960,Z1960⟩,⟨Z2796,Z6394,Z2796,Z2796⟩,⟨Z3680,(R Z7154 u44 44),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4200 u15 15) u79 79),(R (R (R Z7342 u64 64) u88 88) u128 128),(R u65 Z64 65)⟩,⟨Z1345,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1345,Z1345⟩,⟨(R u109 Z2316 109),(R (R Z5818 u103 103) u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2998 u106 106),(R (R (R Z6567 u64 64) u98 98) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u72 Z332 72),Z4334,(R Z7550 u44 44),(R u72 Z332 72)⟩,⟨(R u93 Z1496 93),(R Z5387 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),Z6016,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6747 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z908,(R Z4642 u103 103),(R (R (R Z7681 u64 64) u88 88) u128 128),Z908⟩,⟨Z1789,Z5523,Z1789,Z1789⟩,⟨(R Z2678 u84 84),Z6178,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3496,(R (R Z6958 u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨(R Z1143 u88 88),(R (R Z5233 u15 15) u79 79),(R (R Z7801 u44 44) u104 104),(R Z1143 u88 88)⟩,⟨Z2032,(R Z5672 u103 103),Z2032,Z2032⟩,⟨Z2828,Z6428,Z2828,Z2828⟩,⟨Z3739,(R Z7208 u44 44),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4225 u15 15) u79 79) u106 106),(R Z7371 u104 104),(R u65 Z115 65)⟩,⟨(R Z1382 u28 28),(R Z5313 u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5840 u106 106),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3028,(R (R Z6598 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4374,(R Z7582 u28 28),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1528 93),(R Z5411 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2531 49),(R Z6060 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3235 u64 64),(R Z6807 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z962,Z4696,(R (R Z7706 u28 28) u104 104),Z962⟩,⟨Z1825,Z5555,Z1825,Z1825⟩,⟨Z2743,(R (R Z6230 u64 64) u128 128),Z2743,Z2743⟩,⟨Z3559,(R Z7041 u88 88),Z3559,Z3559⟩⟩,⟨⟨Z1187,(R (R Z5249 u15 15) u79 79),(R (R (R Z7829 u44 44) u64 64) u128 128),Z1187⟩,⟨(R u109 Z2122 109),Z5722,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2856,(R Z6460 u88 88),Z2856,Z2856⟩,⟨Z3793,(R (R Z7238 u28 28) u98 98),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R Z7268 u104 104),(R u65 Z19 65)⟩,⟨(R Z1222 u8 8),(R (R (R Z5269 u15 15) u79 79) u103 103),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2223,(R (R Z5761 u103 103) u106 106),Z2223,Z2223⟩,⟨(R u113 Z2939 113),(R (R Z6504 u28 28) u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4252 u15 15) u79 79),(R (R Z7505 u44 44) u88 88),(R u65 Z221 65)⟩,⟨Z1440,(R Z5343 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2420 109),Z5899,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3054,(R Z6646 u44 44),Z3054,Z3054⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4540,(R (R Z7634 u28 28) u88 88),(R (R Z563 u76 76) u79 79)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5461,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2604 113),Z6102,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3339,(R (R (R Z6847 u64 64) u98 98) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R Z1013 u28 28),(R (R (R Z5205 u15 15) u79 79) u84 84),(R (R Z7743 u98 98) u104 104),(R Z1013 u28 28)⟩,⟨(R u109 Z1906 109),Z5607,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,(R Z6354 u88 88),Z2778,Z2778⟩,⟨Z3635,(R (R Z7107 u28 28) u88 88),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R Z7321 u28 28),(R u1 Z36 1)⟩,⟨Z1316,(R (R (R (R Z5285 u15 15) u79 79) u103 103) u106 106),Z1316,Z1316⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z5801 u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z2973,(R (R Z6544 u44 44) u98 98),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z286 72),(R Z4296 u84 84),(R Z7526 u98 98),(R u72 Z286 72)⟩,⟨(R u93 Z1484 93),(R (R Z5374 u84 84) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2498 49),(R Z5990 u98 98),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3100 u128 128),(R (R Z6688 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4606,(R (R (R Z7659 u64 64) u88 88) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R Z5489 u106 106),Z1723,Z1723⟩,⟨Z2653,(R Z6142 u44 44),Z2653,Z2653⟩,⟨Z3437,(R Z6907 u98 98),Z3437,Z3437⟩⟩,⟨⟨Z1111,(R (R Z5221 u15 15) u79 79),(R Z7774 u104 104),Z1111⟩,⟨(R Z1974 u104 104),Z5639,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2803,(R Z6404 u88 88),Z2803,Z2803⟩,⟨Z3694,Z7175,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4208 u15 15) u79 79),(R (R Z7346 u28 28) u44 44),(R Z87 u98 98)⟩,⟨Z1349,(R (R Z5301 u15 15) u79 79),Z1349,Z1349⟩,⟨(R u109 Z2320 109),(R (R Z5822 u103 103) u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3003,(R Z6574 u44 44),Z3003,Z3003⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4342 u106 106),(R (R Z7556 u64 64) u128 128),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1500,(R (R Z5391 u84 84) u103 103),Z1500,Z1500⟩,⟨(R u113 Z2519 113),(R (R Z6028 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3182 u64 64),(R Z6753 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4656 u106 106),(R (R (R Z7689 u28 28) u98 98) u104 104),(R Z930 u84 84)⟩,⟨Z1801,Z5531,Z1801,Z1801⟩,⟨(R u49 Z2682 49),(R Z6190 u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3505,(R (R Z6982 u28 28) u98 98),Z3505,Z3505⟩⟩,⟨⟨Z1148,(R (R Z5237 u15 15) u79 79),(R Z7805 u104 104),Z1148⟩,⟨Z2041,(R Z5687 u106 106),Z2041,Z2041⟩,⟨(R Z2836 u103 103),Z6436,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3759,(R Z7219 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4230 u15 15) u79 79),Z7384,(R u65 Z125 65)⟩,⟨Z1390,(R (R Z5319 u84 84) u103 103),Z1390,Z1390⟩,⟨(R u45 Z2337 45),(R Z5845 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3032,(R Z6606 u104 104),Z3032,Z3032⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4400,(R Z7591 u98 98),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1535 93),(R Z5415 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2552 113),Z6068,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3259 u128 128),Z6812,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4720,(R (R Z7712 u28 28) u44 44),(R Z983 u84 84)⟩,⟨Z1834,(R Z5562 u103 103),Z1834,Z1834⟩,⟨Z2754,Z6244,Z2754,Z2754⟩,⟨Z3569,(R Z7057 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R Z1195 u88 88),(R (R Z5253 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2157 u44 44),(R Z5730 u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2864 u64 64),(R Z6470 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩,⟨Z3800,(R Z7242 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R (R (R Z7277 u44 44) u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1254,(R (R Z5273 u15 15) u79 79),Z1254,Z1254⟩,⟨Z2233,(R Z5770 u106 106),Z2233,Z2233⟩,⟨Z2950,(R Z6512 u28 28),Z2950,Z2950⟩⟩,⟨⟨(R u65 Z233 65),(R Z4262 u84 84),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u65 Z233 65)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5349 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z5956,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6656,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z4560 u103 103),(R (R Z7638 u28 28) u88 88),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5465 u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2614 113),Z6118,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3353,(R Z6857 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5209 u15 15) u79 79),(R (R (R (R Z7747 u64 64) u98 98) u104 104) u128 128),(R u93 Z1070 93)⟩,⟨Z1930,(R Z5618 u106 106),Z1930,Z1930⟩,⟨Z2782,(R Z6364 u98 98),Z2782,Z2782⟩,⟨Z3642,(R Z7119 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,Z7327,(R u1 Z40 1)⟩,⟨(R Z1330 u28 28),(R (R (R Z5289 u15 15) u79 79) u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2297 45),Z5806,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2985,(R Z6552 u98 98),Z2985,Z2985⟩⟩,⟨⟨Z300,(R Z4306 u84 84),(R Z7532 u44 44),Z300⟩,⟨(R u93 Z1488 93),(R Z5379 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),(R Z5998 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3105,(R (R Z6698 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4616,(R (R Z7664 u88 88) u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1736,Z5499,Z1736,Z1736⟩,⟨Z2662,Z6152,Z2662,Z2662⟩,⟨Z3454,(R (R Z6931 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z1119,(R (R Z5225 u15 15) u79 79),(R Z7780 u44 44),Z1119⟩,⟨Z1983,Z5645,Z1983,Z1983⟩,⟨Z2810,(R Z6412 u98 98),Z2810,Z2810⟩,⟨Z3710,(R Z7180 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4214 u15 15) u79 79),(R Z7353 u98 98),(R u1 Z91 1)⟩,⟨Z1355,(R (R Z5305 u15 15) u79 79),Z1355,Z1355⟩,⟨(R u109 Z2324 109),(R Z5830 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3009,Z6582,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z408 1),Z4354,(R (R Z7570 u88 88) u104 104),(R u1 Z408 1)⟩,⟨(R u29 Z1504 29),(R (R Z5396 u84 84) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2523 49),Z6036,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3206 u128 128),Z6758,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z934,(R Z4666 u106 106),(R (R Z7694 u28 28) u98 98),Z934⟩,⟨(R Z1814 u103 103),Z5539,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),(R Z6202 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3527,(R (R (R Z6991 u28 28) u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨Z1160,(R (R Z5241 u15 15) u79 79),(R (R (R Z7811 u64 64) u104 104) u128 128),Z1160⟩,⟨(R Z2052 u8 8),Z5700,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2840,Z6444,Z2840,Z2840⟩,⟨Z3763,(R (R Z7228 u88 88) u98 98),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4235 u15 15) u79 79),(R (R Z7397 u64 64) u128 128),(R u65 Z129 65)⟩,⟨Z1394,(R Z5324 u84 84),Z1394,Z1394⟩,⟨(R u109 Z2358 109),(R Z5851 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3037,(R Z6616 u104 104),Z3037,Z3037⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4444 u106 106),(R (R Z7604 u64 64) u128 128),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1557 29),Z5429,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2575,Z6078,Z2575,Z2575⟩,⟨Z3317,(R (R Z6821 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z988,(R (R (R Z5193 u15 15) u79 79) u84 84),(R Z7719 u28 28),Z988⟩,⟨Z1854,(R Z5568 u106 106),Z1854,Z1854⟩,⟨Z2763,(R Z6256 u98 98),Z2763,Z2763⟩,⟨Z3591,(R Z7084 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R Z1199 u88 88),(R (R Z5257 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2162 u44 44),(R Z5735 u106 106),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6478 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,⟨Z3816,(R Z7248 u98 98),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R Z7308 u88 88),(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2239,(R (R Z5789 u103 103) u106 106),Z2239,Z2239⟩,⟨Z2961,(R Z6524 u28 28),Z2961,Z2961⟩⟩,⟨⟨(R u14 Z256 14),(R Z4274 u84 84),(R Z7516 u28 28),(R u14 Z256 14)⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z5356 u84 84) u106 106),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u80 Z2468 80),Z5974,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3086,Z6664,Z3086,Z3086⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4580,(R (R Z7643 u88 88) u98 98),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1659,Z5475,Z1659,Z1659⟩,⟨Z2626,(R Z6126 u28 28),Z2626,Z2626⟩,⟨Z3375,(R (R Z6873 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5213 u15 15) u79 79),(R (R (R Z7758 u64 64) u98 98) u128 128),(R u93 Z1083 93)⟩,⟨Z1940,(R Z5627 u103 103),Z1940,Z1940⟩,⟨Z2786,Z6378,Z2786,Z2786⟩,⟨Z3651,(R (R (R Z7136 u64 64) u98 98) u128 128),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4192 u15 15) u79 79) u84 84),(R (R Z7335 u88 88) u104 104),(R u1 Z44 1)⟩,⟨Z1341,(R (R (R Z5293 u15 15) u79 79) u106 106),Z1341,Z1341⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5811,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2994,(R Z6560 u98 98),Z2994,Z2994⟩⟩,⟨⟨(R (R Z322 u8 8) u15 15),Z4314,(R (R (R Z7545 u64 64) u104 104) u128 128),(R (R Z322 u8 8) u15 15)⟩,⟨(R u93 Z1492 93),(R (R Z5383 u84 84) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),Z6006,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6708 u64 64) u128 128),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z883,(R Z4628 u103 103),(R (R Z7669 u44 44) u88 88),Z883⟩,⟨Z1782,Z5508,Z1782,Z1782⟩,⟨Z2671,Z6162,Z2671,Z2671⟩,⟨Z3488,(R Z6949 u98 98),Z3488,Z3488⟩⟩,⟨⟨Z1138,(R (R Z5229 u15 15) u79 79),(R (R Z7786 u64 64) u128 128),Z1138⟩,⟨Z1996,(R Z5664 u103 103),Z1996,Z1996⟩,⟨Z2817,(R Z6420 u104 104),Z2817,Z2817⟩,⟨Z3724,(R Z7203 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4220 u15 15) u79 79),(R Z7362 u104 104),(R u1 Z101 1)⟩,⟨Z1359,(R (R Z5309 u15 15) u79 79),Z1359,Z1359⟩,⟨Z2329,(R Z5834 u103 103),Z2329,Z2329⟩,⟨Z3017,Z6590,Z3017,Z3017⟩⟩,⟨⟨Z455,Z4362,(R (R (R Z7577 u64 64) u88 88) u128 128),Z455⟩,⟨(R u29 (R u14 Z1508 14) 29),(R (R Z5401 u84 84) u106 106),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2527 49),Z6052,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3211,(R (R Z6778 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z953,Z4682,(R Z7699 u28 28),Z953⟩,⟨Z1819,Z5547,Z1819,Z1819⟩,⟨Z2734,Z6216,Z2734,Z2734⟩,⟨Z3540,(R (R (R Z7021 u44 44) u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨Z1169,(R (R Z5245 u15 15) u79 79),(R Z7819 u44 44),Z1169⟩,⟨(R Z2056 u8 8),Z5716,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2847,(R (R Z6452 u28 28) u88 88),Z2847,Z2847⟩,⟨Z3769,(R Z7232 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4242 u15 15) u79 79),Z7492,(R u12 Z149 12)⟩,⟨Z1404,(R Z5329 u84 84),Z1404,Z1404⟩,⟨(R u45 Z2383 45),Z5860,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3044,(R (R (R Z6626 u64 64) u104 104) u128 128),Z3044,Z3044⟩⟩,⟨⟨(R u12 Z520 12),Z4458,(R Z7612 u44 44),(R u12 Z520 12)⟩,⟨(R u93 Z1580 93),Z5437,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2579 49),Z6086,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3325,(R (R Z6831 u28 28) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z995,(R (R (R Z5197 u15 15) u79 79) u84 84),(R (R (R Z7731 u28 28) u64 64) u128 128),Z995⟩,⟨(R (R Z1867 u98 98) u104 104),Z5579,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2770,Z6270,Z2770,Z2770⟩,⟨Z3615,Z7089,Z3615,Z3615⟩⟩,⟨⟨Z1205,(R (R (R Z5261 u15 15) u79 79) u106 106),Z1205,Z1205⟩,⟨Z2209,Z5743,Z2209,Z2209⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z6488 u88 88),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨Z3824,(R Z7252 u98 98),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R (R Z7264 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z1214,(R (R Z5266 u15 15) u79 79),Z1214,Z1214⟩,⟨Z2219,(R Z5753 u103 103),Z2219,Z2219⟩,⟨(R u113 Z2928 113),(R Z6498 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4248 u15 15) u79 79),(R (R Z7501 u28 28) u88 88),(R u72 Z180 72)⟩,⟨Z1410,(R Z5335 u84 84),Z1410,Z1410⟩,⟨(R u45 Z2396 45),Z5866,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3050,(R Z6636 u44 44),Z3050,Z3050⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4506,(R (R Z7626 u64 64) u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1594 93),(R Z5456 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2591 49),Z6096,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3333,(R (R (R Z6838 u28 28) u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z1005,(R (R (R Z5202 u15 15) u79 79) u84 84),(R (R (R Z7740 u64 64) u98 98) u128 128),Z1005⟩,⟨(R u45 Z1873 45),Z5602,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2775,(R (R Z6292 u64 64) u128 128),Z2775,Z2775⟩,⟨Z3620,(R (R Z7094 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,Z7315,(R u65 Z32 65)⟩,⟨(R u93 Z1299 93),(R (R Z5282 u15 15) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2276,(R Z5796 u106 106),Z2276,Z2276⟩,⟨Z2970,(R (R Z6538 u98 98) u104 104),Z2970,Z2970⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4284 u84 84) u103 103),(R Z7522 u98 98),(R u72 Z276 72)⟩,⟨(R u29 Z1474 29),(R (R Z5366 u84 84) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2492 49),(R Z5984 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3094,Z6676,Z3094,Z3094⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4596 u106 106),(R (R Z7652 u88 88) u104 104),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2649,Z6136,Z2649,Z2649⟩,⟨Z3432,(R (R Z6900 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z1105,(R (R Z5218 u15 15) u79 79),(R Z7771 u104 104),Z1105⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5635 u106 106),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2797,(R (R Z6398 u64 64) u128 128),Z2797,Z2797⟩,⟨Z3689,(R (R (R Z7157 u44 44) u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4202 u15 15) u79 79),(R (R Z7343 u28 28) u98 98),(R u65 Z66 65)⟩,⟨Z1346,(R (R Z5298 u15 15) u79 79),Z1346,Z1346⟩,⟨(R u109 Z2317 109),(R (R Z5819 u103 103) u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2999,(R (R (R Z6568 u64 64) u98 98) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4336,(R (R (R Z7551 u44 44) u64 64) u128 128),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1497 93),(R Z5388 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),Z6020,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3158,Z6750,Z3158,Z3158⟩⟩,⟨⟨Z926,(R Z4644 u103 103),(R (R (R Z7684 u64 64) u88 88) u128 128),Z926⟩,⟨Z1791,(R Z5524 u103 103),Z1791,Z1791⟩,⟨(R Z2679 u84 84),Z6182,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3498,(R (R Z6971 u28 28) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z1144 u88 88),(R (R Z5234 u15 15) u79 79),(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),(R Z1144 u88 88)⟩,⟨Z2033,Z5676,Z2033,Z2033⟩,⟨Z2831,Z6430,Z2831,Z2831⟩,⟨Z3741,Z7209,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4226 u15 15) u79 79) u106 106),(R (R (R Z7376 u64 64) u104 104) u128 128),(R u65 Z116 65)⟩,⟨(R Z1384 u28 28),(R Z5315 u84 84),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2334 45),(R Z5842 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3029,(R (R Z6600 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4386,(R Z7583 u28 28),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1530 93),(R Z5412 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2532 49),(R Z6062 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3237,Z6809,Z3237,Z3237⟩⟩,⟨⟨Z979,Z4700,(R (R Z7707 u28 28) u104 104),Z979⟩,⟨Z1828,(R (R Z5559 u103 103) u106 106),Z1828,Z1828⟩,⟨Z2748,(R (R Z6232 u64 64) u128 128),Z2748,Z2748⟩,⟨Z3560,(R Z7042 u28 28),Z3560,Z3560⟩⟩,⟨⟨Z1192,(R (R (R Z5250 u15 15) u79 79) u103 103),(R (R Z7839 u64 64) u128 128),Z1192⟩,⟨(R u109 Z2128 109),(R (R Z5725 u103 103) u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2859,(R (R Z6462 u88 88) u104 104),Z2859,Z2859⟩,⟨Z3794,(R Z7239 u28 28),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R (R (R Z7271 u64 64) u104 104) u128 128),(R u65 Z20 65)⟩,⟨(R Z1224 u8 8),(R (R (R Z5270 u15 15) u79 79) u106 106),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2224,(R Z5764 u103 103),Z2224,Z2224⟩,⟨Z2942,(R (R Z6506 u28 28) u44 44),Z2942,Z2942⟩⟩,⟨⟨(R u65 Z226 65),(R Z4254 u84 84),(R Z7506 u88 88),(R u65 Z226 65)⟩,⟨Z1443,(R (R Z5345 u84 84) u106 106),Z1443,Z1443⟩,⟨Z2435,(R Z5907 u88 88),Z2435,Z2435⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6648 u44 44),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4548,(R (R (R Z7635 u28 28) u88 88) u104 104),(R u12 Z567 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5462,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2605 113),Z6106,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3341,(R Z6848 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z1042,(R (R (R Z5206 u15 15) u79 79) u84 84),(R (R Z7744 u98 98) u104 104),Z1042⟩,⟨(R u109 Z1917 109),Z5608,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,(R Z6356 u88 88),Z2779,Z2779⟩,⟨Z3637,(R (R Z7110 u88 88) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,Z7323,(R u1 Z37 1)⟩,⟨Z1327,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1327,Z1327⟩,⟨(R (R Z2292 u76 76) u106 106),Z5803,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2976,(R Z6546 u98 98),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z289 72),(R Z4297 u84 84),(R Z7527 u98 98),(R u72 Z289 72)⟩,⟨(R u93 Z1485 93),(R (R Z5375 u84 84) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2499 49),(R Z5992 u98 98),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3101 u128 128),Z6690,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4608,(R (R (R Z7660 u44 44) u88 88) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,(R Z5493 u106 106),Z1733,Z1733⟩,⟨Z2654,Z6146,Z2654,Z2654⟩,⟨Z3439,(R (R Z6916 u64 64) u128 128),Z3439,Z3439⟩⟩,⟨⟨Z1114,(R (R Z5222 u15 15) u79 79),(R (R (R Z7775 u64 64) u104 104) u128 128),Z1114⟩,⟨(R Z1975 u98 98),Z5641,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2804,(R Z6406 u28 28),Z2804,Z2804⟩,⟨Z3696,(R Z7176 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4210 u15 15) u79 79),(R Z7348 u28 28),Z88⟩,⟨Z1350,(R (R Z5302 u15 15) u79 79),Z1350,Z1350⟩,⟨(R u109 Z2321 109),(R Z5824 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3004,(R Z6576 u44 44),Z3004,Z3004⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4344 u106 106),(R (R Z7560 u64 64) u128 128),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1501 29),(R (R Z5393 u84 84) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2520 113),Z6030,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3183,(R Z6754 u98 98),Z3183,Z3183⟩⟩,⟨⟨(R Z931 u84 84),(R Z4660 u106 106),(R (R (R Z7690 u28 28) u44 44) u98 98),(R Z931 u84 84)⟩,⟨Z1811,(R Z5534 u103 103),Z1811,Z1811⟩,⟨Z2705,(R Z6194 u98 98),Z2705,Z2705⟩,⟨Z3506,(R (R Z6984 u28 28) u104 104),Z3506,Z3506⟩⟩,⟨⟨Z1154,(R (R Z5238 u15 15) u79 79),(R Z7806 u104 104),Z1154⟩,⟨Z2042,(R Z5688 u106 106),Z2042,Z2042⟩,⟨(R Z2837 u103 103),Z6438,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3760,(R Z7220 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4232 u15 15) u79 79),(R (R Z7387 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1391,(R (R Z5320 u84 84) u106 106),Z1391,Z1391⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5846 u106 106),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3033,(R Z6608 u104 104),Z3033,Z3033⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4414,(R (R (R Z7596 u64 64) u98 98) u128 128),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1553,Z5422,Z1553,Z1553⟩,⟨(R u113 Z2553 113),(R Z6070 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3260 u128 128),(R (R Z6817 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z984 u84 84),Z4722,(R (R Z7713 u28 28) u44 44),(R Z984 u84 84)⟩,⟨Z1837,(R Z5563 u103 103),Z1837,Z1837⟩,⟨Z2755,(R Z6246 u88 88),Z2755,Z2755⟩,⟨Z3572,(R (R Z7067 u64 64) u128 128),Z3572,Z3572⟩⟩,⟨⟨(R Z1196 u88 88),(R (R Z5254 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2158 u44 44),(R Z5731 u103 103),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2865 u64 64),(R Z6472 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩,⟨Z3801,(R Z7244 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R (R Z7286 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u29 Z1255 29),(R (R Z5274 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2236,(R Z5772 u106 106),Z2236,Z2236⟩,⟨Z2952,(R Z6516 u28 28),Z2952,Z2952⟩⟩,⟨⟨Z244,(R Z4266 u84 84),(R (R Z7512 u28 28) u98 98),Z244⟩,⟨(R Z1462 u76 76),(R Z5350 u84 84),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5958,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3080,Z6658,Z3080,Z3080⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R Z4564 u106 106),(R (R Z7639 u28 28) u88 88),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u80 Z1638 80),(R Z5466 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2615 113),Z6120,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3357,(R (R (R Z6862 u64 64) u104 104) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5210 u15 15) u79 79),(R (R Z7748 u44 44) u98 98),(R u93 Z1076 93)⟩,⟨Z1931,Z5621,Z1931,Z1931⟩,⟨Z2783,Z6366,Z2783,Z2783⟩,⟨Z3644,(R (R Z7120 u28 28) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3907 u15 15) u79 79),Z7328,(R u1 Z41 1)⟩,⟨(R Z1333 u28 28),(R (R (R Z5290 u15 15) u79 79) u103 103),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 Z2298 45),Z5807,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2987,(R Z6554 u98 98),Z2987,Z2987⟩⟩,⟨⟨Z316,(R Z4308 u84 84),Z7533,Z316⟩,⟨(R u93 Z1489 93),(R Z5380 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),(R Z6000 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6700 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4618,(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1737,Z5500,Z1737,Z1737⟩,⟨Z2665,Z6154,Z2665,Z2665⟩,⟨Z3455,Z6946,Z3455,Z3455⟩⟩,⟨⟨Z1120,(R (R Z5226 u15 15) u79 79),(R (R (R Z7781 u44 44) u64 64) u128 128),Z1120⟩,⟨Z1984,Z5654,Z1984,Z1984⟩,⟨Z2811,Z6414,Z2811,Z2811⟩,⟨Z3715,(R Z7181 u44 44),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4216 u15 15) u79 79),(R (R Z7354 u98 98) u104 104),(R u1 Z92 1)⟩,⟨Z1356,(R (R Z5306 u15 15) u79 79),Z1356,Z1356⟩,⟨(R u109 Z2325 109),(R Z5831 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3011,Z6584,Z3011,Z3011⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R (R Z7571 u44 44) u88 88),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),(R (R Z5397 u84 84) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),Z6038,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3207 u128 128),Z6766,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z936,(R Z4668 u106 106),(R (R Z7695 u28 28) u98 98),Z936⟩,⟨Z1815,Z5541,Z1815,Z1815⟩,⟨(R u113 Z2719 113),(R Z6206 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3528,(R (R (R Z7000 u64 64) u98 98) u128 128),Z3528,Z3528⟩⟩,⟨⟨Z1161,(R (R Z5242 u15 15) u79 79),(R (R (R Z7814 u64 64) u104 104) u128 128),Z1161⟩,⟨(R Z2053 u8 8),Z5701,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2843,(R (R Z6446 u64 64) u128 128),Z2843,Z2843⟩,⟨Z3764,(R Z7229 u88 88),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4236 u15 15) u79 79),(R Z7489 u88 88),(R u65 Z130 65)⟩,⟨Z1395,(R Z5325 u84 84),Z1395,Z1395⟩,⟨(R u109 Z2363 109),(R Z5852 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3038,(R Z6618 u104 104),Z3038,Z3038⟩⟩,⟨⟨Z512,Z4446,(R Z7606 u104 104),Z512⟩,⟨(R u29 Z1564 29),Z5430,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2576 49),Z6080,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3318,(R (R (R Z6828 u64 64) u88 88) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z990,(R (R (R Z5194 u15 15) u79 79) u84 84),(R (R (R Z7722 u28 28) u64 64) u128 128),Z990⟩,⟨Z1864,(R Z5571 u106 106),Z1864,Z1864⟩,⟨Z2764,Z6258,Z2764,Z2764⟩,⟨Z3594,(R Z7085 u98 98),Z3594,Z3594⟩⟩,⟨⟨Z1200,(R (R Z5258 u15 15) u79 79),Z1200,Z1200⟩,⟨Z2189,(R Z5736 u106 106),Z2189,Z2189⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6480 u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,⟨Z3817,(R (R Z7249 u98 98) u104 104),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R Z7309 u28 28),(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5278 u15 15) u79 79) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2240,(R Z5790 u103 103),Z2240,Z2240⟩,⟨Z2962,(R Z6526 u28 28),Z2962,Z2962⟩⟩,⟨⟨(R u14 Z264 14),(R Z4276 u84 84),(R Z7517 u28 28),(R u14 Z264 14)⟩,⟨(R u29 Z1468 29),(R Z5357 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2474 80),Z5976,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3087,Z6666,Z3087,Z3087⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4590 u103 103),(R (R (R Z7644 u88 88) u98 98) u104 104),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5476,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2628,(R Z6128 u28 28),Z2628,Z2628⟩,⟨Z3382,(R (R Z6877 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z1091,(R (R (R Z5214 u15 15) u79 79) u103 103),(R (R (R Z7762 u64 64) u98 98) u128 128),Z1091⟩,⟨Z1943,(R Z5629 u103 103),Z1943,Z1943⟩,⟨Z2787,Z6382,Z2787,Z2787⟩,⟨Z3672,(R Z7138 u44 44),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4194 u15 15) u79 79),(R (R Z7336 u44 44) u88 88),(R u1 Z45 1)⟩,⟨Z1342,(R (R (R Z5294 u15 15) u79 79) u106 106),Z1342,Z1342⟩,⟨(R u109 Z2313 109),Z5812,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2995 u106 106),(R Z6562 u98 98),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R Z323 u8 8),Z4318,(R Z7546 u44 44),(R Z323 u8 8)⟩,⟨(R u93 Z1493 93),(R Z5384 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),Z6008,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6710 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z894,(R Z4632 u103 103),(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),Z894⟩,⟨Z1786,Z5511,Z1786,Z1786⟩,⟨Z2675,Z6164,Z2675,Z2675⟩,⟨Z3489,Z6950,Z3489,Z3489⟩⟩,⟨⟨Z1139,(R (R Z5230 u15 15) u79 79),(R (R Z7790 u64 64) u128 128),Z1139⟩,⟨Z1998,Z5668,Z1998,Z1998⟩,⟨Z2818,(R Z6422 u44 44),Z2818,Z2818⟩,⟨Z3733,(R Z7204 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4222 u15 15) u79 79) u103 103),Z7364,(R u1 Z102 1)⟩,⟨Z1360,(R (R Z5310 u15 15) u79 79),Z1360,Z1360⟩,⟨(R u45 Z2330 45),(R Z5835 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3018,Z6592,Z3018,Z3018⟩⟩,⟨⟨Z459,Z4364,(R (R Z7578 u28 28) u98 98),Z459⟩,⟨(R u29 Z1509 29),(R (R Z5402 u84 84) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2528 49),(R Z6054 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3232 u64 64),(R Z6795 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z954,Z4684,(R Z7701 u28 28),Z954⟩,⟨Z1821,Z5549,Z1821,Z1821⟩,⟨Z2736,Z6218,Z2736,Z2736⟩,⟨Z3545,(R (R Z7026 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z1170,(R (R Z5246 u15 15) u79 79),(R Z7821 u44 44),Z1170⟩,⟨Z2083,(R Z5717 u103 103),Z2083,Z2083⟩,⟨Z2850,(R (R Z6454 u88 88) u98 98),Z2850,Z2850⟩,⟨Z3771,(R Z7233 u88 88),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4244 u15 15) u79 79),(R Z7494 u44 44),(R u12 Z155 12)⟩,⟨Z1406,(R Z5330 u84 84),Z1406,Z1406⟩,⟨(R u45 Z2384 45),Z5862,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3046,(R (R (R Z6627 u64 64) u104 104) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R u12 Z522 12),Z4462,(R Z7614 u44 44),(R u12 Z522 12)⟩,⟨(R u93 Z1581 93),Z5442,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),Z6088,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3326,(R (R Z6832 u28 28) u44 44),Z3326,Z3326⟩⟩,⟨⟨Z996,(R (R (R Z5198 u15 15) u79 79) u84 84),(R (R Z7733 u98 98) u104 104),Z996⟩,⟨(R Z1868 u98 98),Z5580,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2771,Z6272,Z2771,Z2771⟩,⟨Z3616,Z7090,Z3616,Z3616⟩⟩,⟨⟨Z1206,(R (R Z5262 u15 15) u79 79),Z1206,Z1206⟩,⟨(R Z2210 u44 44),Z5747,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u49 Z2895 49),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3827,(R (R (R Z7256 u64 64) u98 98) u128 128),Z3827,Z3827⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33968 ok33968)
