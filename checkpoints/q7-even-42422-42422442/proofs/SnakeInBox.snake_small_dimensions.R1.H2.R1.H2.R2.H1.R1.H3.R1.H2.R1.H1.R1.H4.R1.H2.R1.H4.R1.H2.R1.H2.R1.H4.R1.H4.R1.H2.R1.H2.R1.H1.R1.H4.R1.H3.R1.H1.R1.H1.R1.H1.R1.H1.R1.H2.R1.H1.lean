import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506477) (lf 135251071254566) (lf 57349)) (node (lf 1302683) (lf 9371648630159615164432) (lf 1302683) (lf 1302683)) (node (lf 12953559197) (lf 9371756731943835041836) (lf 12953559197) (lf 12953559197)) (node (lf 942115) (lf 16510050422) (lf 942115) (lf 942115))) (node (node (lf 9740205138888510980100) (lf 3359063) (lf 1044936275599491120) (lf 9740205138888510980100)) (node (lf 1035920284480454790) (lf 774711505085366296) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 126457193447558) (lf 9371909859828724056118) (lf 126457193447558) (lf 126457193447558)) (node (lf 1908967) (lf 1130531062973005892) (lf 1908967) (lf 1908967))) (node (node (lf 122887) (lf 963877532305375248) (lf 122887) (lf 122887)) (node (lf 3691405331) (lf 8264916049926136627228) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 891797947497889800) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 127552476479496) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957683957892) (lf 11543273516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558553) (lf 8265006123018195828766) (lf 35737953558553) (lf 35737953558553)) (node (lf 679963) (lf 1130534357884059662) (lf 679963) (lf 679963)) (node (lf 211114890608704) (lf 135249460641806) (lf 211114890608704) (lf 211114890608704)))) (node (node (node (lf 1597587) (lf 3506487) (lf 130854232637496) (lf 1597587)) (node (lf 10551960965571011592206) (lf 1144006673993547792) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953575607) (lf 9371864818334892130348) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 1130504672680280102) (lf 1876069) (lf 1876069))) (node (node (lf 756688309946753156) (lf 3473761) (lf 936857586492817464) (lf 756688309946753156)) (node (lf 1044936279962468488) (lf 6715425574329711493144) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772246155) (lf 139650862661696) (lf 15772246155) (lf 15772246155)) (node (lf 59930162339885) (lf 1130531063107223622) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1224988445433233416) (lf 10201096216) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 93091568025198314593337380) (lf 7822284264148849655836) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 1130485979237498892) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783959) (lf 972886380290555912) (lf 17114783959) (lf 17114783959))) (node (node (lf 118208171548823) (lf 112163272884296) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 139648580960286) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 10403102742) (lf 2056395) (lf 2056395)) (node (lf 3326217) (lf 108861583835156) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 134153707094086) (lf 13221568645)) (node (lf 1466531) (lf 8265006115321614434320) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 7896071253637961613364) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676933) (lf 107756703318043) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017446539126980612) (lf 3309933) (lf 1044953874094161990) (lf 81000834017446539126980612)) (node (lf 90671650296583557193433100) (lf 9371810764144247308312) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629957) (lf 117661971955796) (lf 130306960629957) (lf 130306960629957)) (node (lf 909415) (lf 138004548747372) (lf 909415) (lf 909415))) (node (node (lf 10134659219) (lf 878296495940796446) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 139648446742556) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12617996332616565440534) (lf 1130531059214909452) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577667257) (lf 101164465455116) (lf 16577667257) (lf 16577667257))) (node (node (lf 13745439023113) (lf 14362001475) (lf 13745439023113) (lf 13745439023113)) (node (lf 516139) (lf 1144013272673927220) (lf 516139) (lf 516139)) (node (lf 8523604055) (lf 82471963025430) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 101165136543766) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4764917767) (lf 3391821) (lf 135255768875116) (lf 4764917767)) (node (lf 125906229502117) (lf 6715317487938654404632) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 139650057355316) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 1130511270958104632) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 3383707) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449403407) (lf 7526983236581629083676) (lf 7449403407) (lf 7449403407)) (node (lf 1504262754990112782) (lf 138005084799003) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 16577896691) (lf 972858892499451912) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670547) (lf 107214464679988) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104703966975552176150) (lf 94568603549726) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798002144061472918) (lf 1130494775464869902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 8707754992490189996044) (lf 2056435) (lf 2056435))) (node (node (lf 101715094446217) (lf 684626313029550096) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 117659019165768) (lf 1466523) (lf 1466523)) (node (lf 23623368801) (lf 13288824902) (lf 23623368801) (lf 23623368801)) (node (lf 3490079) (lf 972886381230080022) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 13288128560) (lf 1138821)) (node (lf 10478020865789331144716) (lf 7084261372214724771856) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 864795044384964764) (lf 100067101294636) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1990885) (lf 1048699) (lf 1990885) (lf 1990885))) (node (node (lf 84122371432583) (lf 3490135) (lf 118760409694256) (lf 84122371432583)) (node (lf 92919941079177) (lf 918826693161484312) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 7896125303430559924288) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241449) (lf 1130534361507938372) (lf 15638241449) (lf 15638241449))) (node (node (lf 711647915559436422) (lf 702645109250031640) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308936883) (lf 810733699665920028) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 1130531058946473992) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 9127854088) (lf 2023543) (lf 2023543))) (node (node (lf 30238247673875) (lf 12080144436) (lf 30238247673875) (lf 30238247673875)) (node (lf 1405158271937314840) (lf 954849988058873886) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827037) (lf 16845537300) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 1062927584633159694) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3277113) (lf 13960249412) (lf 1409359877)) (node (lf 105014031999119) (lf 8264916043329066860560) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114325175) (lf 117659287601196) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 1130512369261789222) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3162467) (lf 8781541999571487998020) (lf 13624254603)) (node (lf 11611234443) (lf 8264952076524132401176) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 1144026463994478664) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639370194458083372) (lf 1098987171132375110) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 79724190736521) (lf 878288799225069596) (lf 79724190736521) (lf 79724190736521)) (node (lf 99517816152213) (lf 9371810766343270563868) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 738675560435449868) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577650871) (lf 1107999866670202888) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615985488019) (lf 589891) (lf 100615985488019) (lf 100615985488019)) (node (lf 12416622745) (lf 918828893258481708) (lf 12416622745) (lf 12416622745)) (node (lf 15101305037) (lf 1130511268676403222) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 135249863294996) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 15570960488) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 954842291477479440) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953567416) (lf 918833285130944564) (lf 12953567416) (lf 12953567416)) (node (lf 15369543845) (lf 108862053597232) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049483) (lf 3195253) (lf 127557846040680) (lf 95118293049483)) (node (lf 1062952877763674276) (lf 112160387203096) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8117504253868195217548) (lf 123159664394326) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654017663206) (lf 1071984265065775208) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14161207443) (lf 864780749256523806) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 864783498035593246) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748167) (lf 1130534357749841932) (lf 119311441748167) (lf 119311441748167)) (node (lf 15638143161) (lf 14496661516) (lf 15638143161) (lf 15638143161))) (node (node (lf 10330428896601853558792) (lf 15033720928) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 352283) (lf 1008906383364194358) (lf 352283) (lf 352283)) (node (lf 8523603999) (lf 16845684774) (lf 8523603999) (lf 8523603999)) (node (lf 3490073) (lf 14496743446) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3539277) (lf 135256305746036) (lf 11208302727)) (node (lf 8412526040113757855906) (lf 7895909108658213191704) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 8265006136212335362102) (lf 125908377247941) (lf 125908377247941)) (node (lf 16577847527) (lf 138003206307896) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980976582794) (lf 3506559) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11142328850567661961230) (lf 774711505353801756) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 123709085556881) (lf 698139315229851656) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577880243) (lf 9076464691784659927048) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525703317) (lf 117660831776854) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669463) (lf 7527082316872943042590) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441764505) (lf 882790748645785614) (lf 119311441764505) (lf 119311441764505)) (node (lf 70927023726687) (lf 82472901722126) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 828746454143238280) (lf 83572547584016) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056347) (lf 14228455508) (lf 2056347) (lf 2056347)) (node (lf 1013431976714764496) (lf 2056400) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227941) (lf 101166076067876) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 15972810800) (lf 1138823)) (node (lf 103914386137229) (lf 774711504548495376) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 105564659515436) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 828752501791981604) (lf 1990887) (lf 1990887))) (node (node (lf 92918464454789) (lf 3440987) (lf 1044943972181000240) (lf 92918464454789)) (node (lf 128104447402121) (lf 6641602569237720039448) (lf 128104447402121) (lf 128104447402121)) (node (lf 12101532526851584983048) (lf 7896161332227578953792) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 109412288176133265261412394) (lf 114362498113606) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 86871083442310) (lf 810731500307120152) (lf 86871083442310) (lf 86871083442310)) (node (lf 1482805) (lf 98966515908636) (lf 1482805) (lf 1482805)) (node (lf 1531287650685190164) (lf 1130537656016338952) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 69826975162455) (lf 891787497708060680) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 47832446984211) (lf 12215148598) (lf 47832446984211) (lf 47832446984211)) (node (lf 12416639157) (lf 7896125284738862252062) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 891797948303196180) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 1108004265119367182) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 134153572876356) (lf 2483134469)) (node (lf 999903581552459918) (lf 7822230214356251344912) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 70922862567473) (lf 7084369478396991160372) (lf 70922862567473) (lf 70922862567473)) (node (lf 7852564549) (lf 1044926383417786406) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3211625) (lf 1044953873959944260) (lf 1155085)) (node (lf 1417261) (lf 7527091320773662916632) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 15033172040) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 138004280246376) (lf 15906676941) (lf 15906676941))) (node (node (lf 79724123619464) (lf 954848888547205148) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 8265060165114212745244) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 1130504670935449612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310323383) (lf 1108004264716713992) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782210711) (lf 13690830915) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416524441) (lf 819754099502661684) (lf 12416524441) (lf 12416524441)) (node (lf 14832738461) (lf 138002669158422) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 7305793440084505690132) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1105927) (lf 3162439) (lf 15571026024) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 112159850332176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 7822338320538517733428) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 16846028848) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743109) (lf 3252619) (lf 127557308514408) (lf 95117487743109)) (node (lf 1062952877763625100) (lf 9371909843336049639448) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898083468) (lf 85221681618958) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906709713) (lf 1071986464089030764) (lf 15906709713) (lf 15906709713))) (node (node (lf 29139004497941) (lf 963877533244899358) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 11275583518) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 698139315632504846) (lf 135804250415303) (lf 135804250415303)) (node (lf 1108019664322756792) (lf 9396289548) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1261038683667218440) (lf 17046683715) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1548459) (lf 918839888374759488) (lf 1548459) (lf 1548459)) (node (lf 17114587351) (lf 2056240) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 10067378198) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 972886382169604132) (lf 13355835527)) (node (lf 1368103) (lf 6346391613663047041048) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 12214403126) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 1130537659237564472) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973579) (lf 702640711203520528) (lf 1140973579) (lf 1140973579)) (node (lf 3288702993) (lf 954855490448949276) (lf 3288702993) (lf 3288702993)) (node (lf 1728595) (lf 738675560167014408) (lf 1728595) (lf 1728595)) (node (lf 64329148440629) (lf 972859992011096072) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 99516339626117) (lf 810742501865848876) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925158) (lf 9371756724247253647390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 114359612325902) (lf 15101272277) (lf 15101272277)) (node (lf 115457101795695841518534718) (lf 9529851918) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 972878684850667656) (lf 6346382602065745772560) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575917) (lf 1144037461929738336) (lf 4362575917) (lf 4362575917)) (node (lf 123709823844560) (lf 15570526312) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162407) (lf 129753378816036) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 108863999754296) (lf 1204363)) (node (lf 990895282651873420) (lf 92368640999440) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8523341879) (lf 1144008871808401452) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 1044925283906158628) (lf 1925315) (lf 1925315))) (node (node (lf 684626317392527492) (lf 3318163) (lf 7305793459875714990136) (lf 684626317392527492)) (node (lf 828755251310133384) (lf 7822194189957278826520) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5167996939) (lf 117660629778496) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 118760544362566) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854093) (lf 107212584845336) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 7896026204447548293148) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 1130481581190922252) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783987) (lf 936849886690082824) (lf 17114783987) (lf 17114783987))) (node (node (lf 100615582834835) (lf 12885426211) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107875993) (lf 117658348077086) (lf 101717107875993) (lf 101717107875993)) (node (lf 1826971) (lf 118757658886164) (lf 1826971) (lf 1826971)) (node (lf 3178761) (lf 91269397528596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 14497136710) (lf 4630814725)) (node (lf 417827) (lf 7822239221555506102288) (lf 417827) (lf 417827)) (node (lf 11806492703664705601592) (lf 9371765743541136310324) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443580645) (lf 1071947981182058534) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217707533) (lf 3342697) (lf 1044949476047650886) (lf 42334217707533)) (node (lf 26941055082509) (lf 864774696171208728) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 9371909871923351961676) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 134154378502260) (lf 1957999) (lf 1957999))) (node (node (lf 114358941237384) (lf 13087506460) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702322458773) (lf 9371900838335818137628) (lf 134702322458773) (lf 134702322458773)) (node (lf 47834326425623) (lf 114359612309516) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577896665) (lf 81373255860236) (lf 16577896665) (lf 16577896665))) (node (node (lf 7896026202252887867526) (lf 14228414548) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499755) (lf 954862088324022324) (lf 499755) (lf 499755)) (node (lf 794719) (lf 1130533258909286422) (lf 794719) (lf 794719)) (node (lf 3358995) (lf 972886381095862292) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4764803079) (lf 3375433) (lf 130857453863016) (lf 4764803079)) (node (lf 99517145063557) (lf 123154966773776) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 116560312827956) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 129752774836272) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485327) (lf 6346391615862070296604) (lf 7449485327) (lf 7449485327)) (node (lf 6375923727) (lf 137999849668635) (lf 6375923727) (lf 6375923727)) (node (lf 15973843152) (lf 76974940848136) (lf 15973843152) (lf 15973843152))) (node (node (lf 86321931657363) (lf 13087522846) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633159703) (lf 7084324430306089467934) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 10403037198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 972885281047347212) (lf 1040507) (lf 1040507))) (node (node (lf 119307280507029) (lf 6346364587667236257808) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564843) (lf 12886278208) (lf 1564843) (lf 1564843)) (node (lf 193522637217886) (lf 13154607172) (lf 193522637217886) (lf 193522637217886)) (node (lf 3359007) (lf 828744803398647830) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3391829) (lf 972886382303821862) (lf 1122313)) (node (lf 127005875314855) (lf 7526983234382605828120) (lf 127005875314855) (lf 127005875314855)) (node (lf 5839069255) (lf 7896161326730020814902) (lf 5839069255) (lf 5839069255)) (node (lf 1621353597059760200) (lf 114362363895876) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 139279) (lf 774698305241579536) (lf 139279) (lf 139279)) (node (lf 1466419) (lf 774704902646890524) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 137997836484616) (lf 14430150867) (lf 14430150867)) (node (lf 16443662549) (lf 107761266884616) (lf 16443662549) (lf 16443662549))) (node (node (lf 6641530511650192507012) (lf 107213927022636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076653868811560468630) (lf 100066161770526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008925627905638552) (lf 1044920335231418382) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1148555359906676926) (lf 13959806990) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 253979) (lf 702640711539064848) (lf 253979) (lf 253979)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 876647) (lf 15973179502) (lf 876647) (lf 876647)) (node (lf 3326247) (lf 11140464678) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286739) (lf 3359023) (lf 11141120038) (lf 286739)) (node (lf 1269907) (lf 756691608480759824) (lf 1269907) (lf 1269907)) (node (lf 12685058221) (lf 7084369473998944649260) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 16509788278) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205143286557491204) (lf 3408215) (lf 1062950674377408560) (lf 9740205143286557491204)) (node (lf 8486322021408760414342) (lf 810740302104395800) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 123157516910646) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257833) (lf 1062957274601717828) (lf 15638257833) (lf 15638257833))) (node (node (lf 253967) (lf 10939924496) (lf 253967) (lf 253967)) (node (lf 7717969971) (lf 94568469331996) (lf 7717969971) (lf 7717969971)) (node (lf 8929188018558074372242) (lf 114359612276744) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443416757) (lf 130851011411976) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309060) (lf 98960878886964) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953542169) (lf 105563719991326) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007691) (lf 1130538755930636302) (lf 1007691) (lf 1007691)) (node (lf 1729453183866765376) (lf 9530507278) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 135252279214136) (lf 7158066364012550996100)) (node (lf 10551960982613777399830) (lf 774698305577123856) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575583) (lf 7896161321232462676012) (lf 12953575583) (lf 12953575583)) (node (lf 7315726437) (lf 882796796832153638) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3490145) (lf 1044949475108126776) (lf 1006739467)) (node (lf 1044936279962452104) (lf 7084360455804573614104) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1053954476615417994) (lf 954875276826345544) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1639370194860933164) (lf 1062958374113345606) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1225005488064806924) (lf 13087473688) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 93091568025198314593337364) (lf 7896071240443822080028) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206597) (lf 10403020812) (lf 134705007206597) (lf 134705007206597)) (node (lf 17114783927) (lf 118761215557640) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615582834823) (lf 116553870278723) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526453) (lf 810742502201393196) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 738675561106538518) (lf 1663131) (lf 1663131)) (node (lf 3358987) (lf 13959856148) (lf 3358987) (lf 3358987)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 135253218738246) (lf 10000375941)) (node (lf 1351717) (lf 105562780467216) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 8265006135112823734324) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 107762541953072) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720907) (lf 3285391) (lf 1098997069622706246) (lf 86321394720907)) (node (lf 90673421238059478307651596) (lf 954846689523990552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793800333) (lf 9371909876321398472788) (lf 121509793800333) (lf 121509793800333)) (node (lf 1040495) (lf 138004682965102) (lf 1040495) (lf 1040495))) (node (node (lf 12013707411) (lf 810734798842003486) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 774711505488019486) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104422856248672278) (lf 1062926485121359884) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443580633) (lf 107761535320076) (lf 16443580633) (lf 16443580633))) (node (node (lf 31337759301653) (lf 14362894422) (lf 31337759301653) (lf 31337759301653)) (node (lf 516123) (lf 864791195288076342) (lf 516123) (lf 516123)) (node (lf 6376054815) (lf 11007123492) (lf 6376054815) (lf 6376054815)) (node (lf 3375385) (lf 107762206408726) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3440973) (lf 15838740588) (lf 4765048839)) (node (lf 125905692565637) (lf 7084252369413516525592) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 7527136373262611120182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 891813891691561016) (lf 16577798375) (lf 16577798375))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11142112670088564097038) (lf 7895918118056491204636) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 1504262754990080014) (lf 698134917183275016) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 16443662547) (lf 8559955857719852957704) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 107214598897718) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407757334) (lf 9371720695450234617886) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 85221681004558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 1044953870201847820) (lf 2056427) (lf 2056427))) (node (node (lf 119307280490633) (lf 7526956208386795044880) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056371) (lf 123156577386568) (lf 2056371) (lf 2056371)) (node (lf 123710025179345) (lf 13288562758) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522847) (lf 1044949472826425366) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3506479) (lf 1703984) (lf 1204357)) (node (lf 1279038238836817932) (lf 711647910793822224) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1564735) (lf 9371765739143089799212) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 2056320) (lf 1876163) (lf 1876163))) (node (node (lf 92918464454791) (lf 3539287) (lf 1044942872669356080) (lf 92918464454791)) (node (lf 128104447402149) (lf 1008898685709058072) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 8265060184905422045248) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241449) (lf 1130537660042870852) (lf 15638241449) (lf 15638241449))) (node (node (lf 711647915559436422) (lf 711652308504789016) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282388627) (lf 7527082315773431414812) (lf 12282388627) (lf 12282388627)) (node (lf 1531287650685304900) (lf 1062934733338279944) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 69826975260759) (lf 972867688592605192) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 30238650343447) (lf 864791194952532022) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719541) (lf 963857187447832606) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810643) (lf 1130494775867523092) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 972885281181564942) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 14497120324) (lf 2483101701)) (node (lf 855771350710796430) (lf 94567664025616) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325151) (lf 9371909854331165917228) (lf 17114325151) (lf 17114325151)) (node (lf 7852630117) (lf 114360350629926) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3195235) (lf 1044949475913433156) (lf 11476787339)) (node (lf 15772000427) (lf 98966247473176) (lf 15772000427) (lf 15772000427)) (node (lf 1495254455082893380) (lf 963886874261880904) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 15906726093) (lf 14497218715) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697059469) (lf 107213659275292) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573477) (lf 954848888547246108) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 747682759690207244) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140204310421719) (lf 114358337142792) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118208171532435) (lf 1597512) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288604825) (lf 1008900885806055468) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101304989) (lf 891797948437413910) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 9933160468) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 15973613678) (lf 13221666949)) (node (lf 10773348927599370608674) (lf 9664266256) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953551032) (lf 954862082686779444) (lf 12953551032) (lf 12953551032)) (node (lf 9003074085041038983332) (lf 108859906113584) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479093899) (lf 3277173) (lf 14497218688) (lf 112710479093899)) (node (lf 1062944631225090188) (lf 9371864807339775852568) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707800064226900869260) (lf 9371954913417183887446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040960233) (lf 1130534363923857512) (lf 16040960233) (lf 16040960233))) (node (node (lf 7748434236364146507923) (lf 86866250981406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 92369580523550) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748119) (lf 1098963530625744908) (lf 119311441748119) (lf 119311441748119)) (node (lf 135256306680024) (lf 127552744914956) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1261021641035644936) (lf 15033172035) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 94905178124558540946620442) (lf 12215189558) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321431) (lf 393243) (lf 15101321431) (lf 15101321431)) (node (lf 3522841) (lf 127553416003606) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355786375) (lf 3359055) (lf 16375611508) (lf 13355786375)) (node (lf 8412490009117514285188) (lf 85772107743256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747289221) (lf 105565330604086) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 1130531062167699512) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 3539327) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11142328850567661928462) (lf 810740302372831260) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 14027432081) (lf 698140414741495816) (lf 14027432081) (lf 14027432081)) (node (lf 16309182643) (lf 82472499068936) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190661) (lf 1376419) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418967) (lf 7896017198347805163550) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272279) (lf 1130511268139532302) (lf 15101272279) (lf 15101272279)) (node (lf 115457138711704186634747998) (lf 6789077437138304417806) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 972861642219094152) (lf 9371630615761105649680) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150015983770) (lf 14362673238) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095064) (lf 1769627) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260709) (lf 108862657576996) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 16509747248) (lf 1204359)) (node (lf 846763051944411276) (lf 810740301567524880) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523358271) (lf 9371810775139363586092) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 882795697320525860) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325701) (lf 3473755) (lf 108860241657904) (lf 92919001325701)) (node (lf 101716168319113) (lf 6715389545532692463640) (lf 101716168319113) (lf 101716168319113)) (node (lf 1477237857281671176) (lf 8265096213702441074752) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040960235) (lf 114362497851462) (lf 16040960235) (lf 16040960235))) (node (node (lf 86871016292486) (lf 819738699561877528) (lf 86871016292486) (lf 86871016292486)) (node (lf 31339638579237) (lf 9371756723147742019612) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311307530437) (lf 1107970729612066824) (lf 119311307530437) (lf 119311307530437)) (node (lf 69826975162423) (lf 114358336487432) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 47832447049751) (lf 12214362166) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719529) (lf 112160789856286) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827027) (lf 1130512368053829652) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 82473304375316) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 135253084520516) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 98965710602256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862534705) (lf 7527091336166825705524) (lf 70922862534705) (lf 70922862534705)) (node (lf 7852564517) (lf 1130531060959739942) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143932939) (lf 3228009) (lf 118760410185796) (lf 42333143932939)) (node (lf 26941055131685) (lf 8264961083723387158552) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724082829) (lf 17046683720) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676909) (lf 129756331991148) (lf 15906676909) (lf 15906676909))) (node (node (lf 936828446616682632) (lf 963856087936163868) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025317) (lf 112160655638556) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834291348) (lf 882790748511567884) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310192311) (lf 78074720927756) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6715326495144419672198) (lf 13691805772) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7084382990303170461848) (lf 864790095776448564) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1008927826794610844) (lf 138003206029334) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3457297) (lf 972885281584218132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 15973679214) (lf 1006706695)) (node (lf 99517413531813) (lf 116557896908816) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 8265060178308352278580) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 16846094384) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787525) (lf 3277175) (lf 1108013066178445416) (lf 112709673787525)) (node (lf 3288686631) (lf 123155503644696) (lf 3288686631) (lf 3288686631)) (node (lf 7449698375) (lf 137998641618964) (lf 7449698375) (lf 7449698375)) (node (lf 130857723298000) (lf 1130537662727225452) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 46731190542357) (lf 10603487262) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 1144006674933071902) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 1130484879860072462) (lf 119311441649815) (lf 119311441649815)) (node (lf 135255501242552) (lf 7305649320498383061004) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1261038683667202056) (lf 17047249022) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1548443) (lf 954868685393788992) (lf 1548443) (lf 1548443)) (node (lf 14967038111) (lf 12349300792) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 972867689532129302) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 8560181053094384680996) (lf 11208417415)) (node (lf 3691307015) (lf 6641539518842936737816) (lf 3691307015) (lf 3691307015)) (node (lf 1026937276495052932) (lf 1144014369366540342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 1130538758749208632) (lf 15503777959) (lf 15503777959))) (node (node (lf 1140973575) (lf 734173610343907344) (lf 1140973575) (lf 1140973575)) (node (lf 4362477585) (lf 11275567132) (lf 4362477585) (lf 4362477585)) (node (lf 5839167571) (lf 747682759421771784) (lf 5839167571) (lf 5839167571)) (node (lf 1675403390463279188) (lf 90169080578056) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 117108525670533) (lf 864785697394393132) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 7084369466302363254814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493337) (lf 138002669092878) (lf 123709622493337) (lf 123709622493337)) (node (lf 1148555360443678942) (lf 101164599672846) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 972878684850651272) (lf 6641530507245635469328) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362575901) (lf 17047027838) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 16846225512) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 130852890460196) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335435) (lf 3408183) (lf 13960151096) (lf 1335435)) (node (lf 8117414155484147122316) (lf 918826692624613392) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516127) (lf 7822338316140471222316) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 1062939682415673380) (lf 1925283) (lf 1925283))) (node (node (lf 756683911430455428) (lf 3375457) (lf 936856486981173304) (lf 756683911430455428)) (node (lf 1044936279962468516) (lf 7895981166252251250712) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 614411) (lf 9371909865326282195008) (lf 614411) (lf 614411)) (node (lf 9224444023324234301610) (lf 138003206422598) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175854089) (lf 954846689523949592) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864341) (lf 100066027552796) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510599237781) (lf 698139315498287116) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880279) (lf 936856483759947784) (lf 16577880279) (lf 16577880279))) (node (node (lf 118207768879251) (lf 12886237248) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639145) (lf 9371909846634584522782) (lf 12416639145) (lf 12416639145)) (node (lf 1728715) (lf 1044920335634071572) (lf 1728715) (lf 1728715)) (node (lf 3211529) (lf 9932505108) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 127556637229126) (lf 9463472261)) (node (lf 1351843) (lf 100065222246416) (lf 1351843) (lf 1351843)) (node (lf 11806492703664705601584) (lf 864790089333997620) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15638241477) (lf 1130534359494672422) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143932933) (lf 3391851) (lf 1071971073811923014) (lf 42333143932933)) (node (lf 59926672416805) (lf 7527136356769936703512) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 123158993305676) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735147) (lf 138005085552756) (lf 8523735147) (lf 8523735147))) (node (node (lf 114358941221000) (lf 1144000075715338268) (lf 114358941221000) (lf 114358941221000)) (node (lf 6936804533563976614036) (lf 117658213859356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426781003799) (lf 118757658820620) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577896633) (lf 90169349013516) (lf 16577896633) (lf 16577896633))) (node (node (lf 7896026205551489900678) (lf 14227767363) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499739) (lf 963869287578779700) (lf 499739) (lf 499739)) (node (lf 8523620447) (lf 1071941933532561430) (lf 8523620447) (lf 8523620447)) (node (lf 3391763) (lf 8560181044298291658772) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1543626759) (lf 3424585) (lf 134155988795496) (lf 1543626759)) (node (lf 125906229469349) (lf 139647641436176) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 117659824472116) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 130852286480432) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (node (lf 2886000655) (lf 6641539521041959993372) (lf 2886000655) (lf 2886000655)) (node (lf 7449665551) (lf 10402881584) (lf 7449665551) (lf 7449665551)) (node (lf 15973810384) (lf 78074452492296) (lf 15973810384) (lf 15973810384))) (node (node (lf 99516071190675) (lf 1144001175226966046) (lf 99516071190675) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 7527046288075924013086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 16845488142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007731) (lf 8707745985290935238668) (lf 1007731) (lf 1007731))) (node (node (lf 101715094462601) (lf 6641512492847125954576) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564827) (lf 1144019869743693888) (lf 1564827) (lf 1564827)) (node (lf 23623114846) (lf 13154345028) (lf 23623114846) (lf 23623114846)) (node (lf 3408159) (lf 936856484699471894) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 1071975469710950438) (lf 40133852274697)) (node (lf 127004935774343) (lf 7895918115857467949080) (lf 127004935774343) (lf 127004935774343)) (node (lf 98531217821732469624815622) (lf 116560447045686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 138002669535300) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 2080497675) (lf 864780748316999696) (lf 2080497675) (lf 2080497675)) (node (lf 3691421747) (lf 7527046286976412385308) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 1130504670667014152) (lf 16309199059) (lf 16309199059)) (node (lf 16443662517) (lf 108860778528776) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822122132367603810436) (lf 918828892922937388) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515577) (lf 9371765731446508404766) (lf 1515577) (lf 1515577)) (node (lf 1007711) (lf 1130531059349127182) (lf 1007711) (lf 1007711)) (node (lf 9408965512754617893054) (lf 14496677902) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 221203) (lf 7822122127965194256400) (lf 221203) (lf 221203)) (node (lf 11658630518499183001628) (lf 7822230229749414133804) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 942183) (lf 16846274670) (lf 942183) (lf 942183)) (node (lf 3375405) (lf 101166210285606) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408175) (lf 12348489776) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 6346391609265000529936) (lf 1269899) (lf 1269899)) (node (lf 12685058205) (lf 7822239236948668891180) (lf 12685058205) (lf 12685058205)) (node (lf 1892581) (lf 16846340214) (lf 1892581) (lf 1892581))) (node (node (lf 9740205143287027277830) (lf 3424599) (lf 891820483057057840) (lf 9740205143287027277830)) (node (lf 1035927981061849222) (lf 819747501359153176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 139650191573046) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257833) (lf 1130533261996294212) (lf 15638257833) (lf 15638257833))) (node (node (lf 87420906365067) (lf 9664225296) (lf 87420906365067) (lf 87420906365067)) (node (lf 12282405043) (lf 9371720694350722990108) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 118757658787848) (lf 1744981) (lf 1744981)) (node (lf 134705544077493) (lf 134149546344456) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 954862087988478004) (lf 1237015) (lf 1237015)) (node (lf 1405154423445291032) (lf 9371810767442782191646) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 614427) (lf 698140415546802196) (lf 614427) (lf 614427)) (node (lf 3162371) (lf 828740400520232974) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3178809) (lf 12349079608) (lf 1089541)) (node (lf 10551960982613777399822) (lf 7527046280379342618640) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114341567) (lf 116559775957036) (lf 17114341567) (lf 17114341567)) (node (lf 7852597349) (lf 1130511269750145062) (lf 7852597349) (lf 7852597349))) (node (node (lf 80396297311661228071944203) (lf 3514795) (lf 936857587298123844) (lf 80396297311661228071944203)) (node (lf 1400875) (lf 810731500642664472) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 963882476215304264) (lf 1679437) (lf 1679437)) (node (lf 13429720636300764741676) (lf 1071965573368102982) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1225005488064806920) (lf 1143997876692082712) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 93091568007182266614972436) (lf 8265006121918684200988) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510330671253) (lf 9396248588) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 1044949471886901256) (lf 16577781975) (lf 16577781975))) (node (node (lf 118207768879239) (lf 116561319460936) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716973658265) (lf 819749701456150572) (lf 101716973658265) (lf 101716973658265)) (node (lf 9224371956932425629850) (lf 1130504671606538262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3457291) (lf 14496727060) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 13288603718) (lf 11074117765)) (node (lf 29140078338053) (lf 9371810759746200797200) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115624304824) (lf 105565196386356) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 107760394469424) (lf 16443547845) (lf 16443547845))) (node (node (lf 95117487743115) (lf 3482023) (lf 8781695123058330501190) (lf 95117487743115)) (node (lf 130303739076749) (lf 10201137176) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 123159530176596) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718443) (lf 138005219836022) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161191059) (lf 878300893987373086) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 810740302507048990) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248573974) (lf 1062934733606715404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443580601) (lf 108861046964236) (lf 16443580601) (lf 16443580601))) (node (node (lf 31337759301641) (lf 1144031961552699459) (lf 31337759301641) (lf 31337759301641)) (node (lf 1007679) (lf 918834390816620598) (lf 1007679) (lf 1007679)) (node (lf 1040479) (lf 11006861348) (lf 1040479) (lf 1040479)) (node (lf 3408153) (lf 108861718052886) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597689991) (lf 3457357) (lf 135255903092846) (lf 9597689991)) (node (lf 125906229436549) (lf 702645109585575960) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 7822284278442500816950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 1130512370469748792) (lf 15638257863) (lf 15638257863))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142328850567661961254) (lf 86871887822876) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 12322920488879004368910) (lf 698136016694919176) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 16443662515) (lf 8707529810309797806088) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321931657349) (lf 11275624520) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 6715425577628246376478) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509781) (lf 137998239137806) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089087) (lf 1062968268711362572) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007061) (lf 7822104113566684741648) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400987) (lf 1376328) (lf 1400987) (lf 1400987)) (node (lf 123709890961617) (lf 16845946950) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178789) (lf 1044953870872936470) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3522863) (lf 1769520) (lf 1335429)) (node (lf 1279055281468424212) (lf 86871082516496) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592311) (lf 7822284272944942678060) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 747687708499165220) (lf 1876131) (lf 1876131))) (node (node (lf 92919001325703) (lf 3359067) (lf 114362497417264) (lf 92919001325703)) (node (lf 101716168335497) (lf 11275534360) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259970569) (lf 112163071557696) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908905) (lf 1130538759554515012) (lf 1908905) (lf 1908905))) (node (node (lf 79174434898054) (lf 878288798956634136) (lf 79174434898054) (lf 79174434898054)) (node (lf 16308953267) (lf 7896017197248293535772) (lf 16308953267) (lf 16308953267)) (node (lf 1531270608053633044) (lf 1071941932593037320) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826975260727) (lf 828737101985349640) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 47830836387863) (lf 100060390514742) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107974313) (lf 10603790366) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810635) (lf 882790749048438804) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 936857583674245134) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 127556503011396) (lf 4630585349)) (node (lf 999886538786652302) (lf 9371720687753653223440) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1144019871287656606) (lf 123156845821996) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693637) (lf 138002669289510) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3309923) (lf 1107999870696734788) (lf 13624270987)) (node (lf 15771984011) (lf 9371756720948718764056) (lf 15771984011) (lf 15771984011)) (node (lf 1495237412451287052) (lf 14227767368) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726061) (lf 16846094544) (lf 15906726061) (lf 15906726061))) (node (node (lf 114908697059465) (lf 85766739353628) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322573461) (lf 10469572636) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 85221546786828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310421687) (lf 1044953869933412360) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 100615985488007) (lf 139646433034307) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953526441) (lf 11544100908) (lf 12953526441) (lf 12953526441)) (node (lf 14832804045) (lf 1130512368188047382) (lf 14832804045) (lf 14832804045)) (node (lf 3375377) (lf 882786895388868628) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 16510484598) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 1143993478645612560) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1597507) (lf 12080185396) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 138001997414448) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3162487) (lf 1071984268622545000) (lf 112711552835723)) (node (lf 1062952877763674252) (lf 116558433779736) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132620) (lf 139652339056726) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960209) (lf 1099005862830047336) (lf 16040960209) (lf 16040960209))) (node (node (lf 1220629) (lf 954849988058832926) (lf 1220629) (lf 1220629)) (node (lf 65424767508531) (lf 918826693564137502) (lf 65424767508531) (lf 65424767508531)) (node (lf 122610110881991) (lf 1107970729880502284) (lf 122610110881991) (lf 122610110881991)) (node (lf 135256306679992) (lf 129751768203276) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1261038683667218452) (lf 15033983072) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1564861) (lf 1144014372185554998) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 1269808) (lf 17114603743) (lf 17114603743)) (node (lf 3375389) (lf 130851950936086) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3408207) (lf 16509829238) (lf 10134610055)) (node (lf 8412526037914533249156) (lf 9371648634557661675544) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276964839618) (lf 9371810780636921724982) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911015) (lf 1130533261190987832) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980976582788) (lf 3211649) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11142328850567259275278) (lf 864783497901375516) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 15101206673) (lf 10402988040) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056519836713138) (lf 6789077433839769534472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117108257235077) (lf 1376323) (lf 117108257235077) (lf 117108257235077)) (node (lf 135801968320663) (lf 8264952079822667284510) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 891797947900542990) (lf 123709622509721) (lf 123709622509721)) (node (lf 115457138711704186634616894) (lf 972859992413749262) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 972878684850667668) (lf 5829873768000938803216) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548349) (lf 1144031964371599446) (lf 1548349) (lf 1548349)) (node (lf 123709958095056) (lf 1769595) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309861) (lf 13959987236) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 1048624) (lf 1335431)) (node (lf 990878240020267148) (lf 819747500822282256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516151) (lf 918828887084433452) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 891802896575283236) (lf 1892515) (lf 1892515))) (node (node (lf 92919001391241) (lf 3490139) (lf 127557845188656) (lf 92919001391241)) (node (lf 128105521160357) (lf 7084324427007554584600) (lf 128105521160357) (lf 128105521160357)) (node (lf 630859) (lf 116561118134336) (lf 630859) (lf 630859)) (node (lf 15906726091) (lf 138002669551686) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 864780748853870616) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 7084369465202851627036) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530389) (lf 1130538755527983112) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975031351) (lf 118756382998536) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84023517546404981246148614) (lf 1144014369366499382) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719513) (lf 9371864810638310735902) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827019) (lf 114359612375060) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 936831195797438484) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 13154385988) (lf 2483200005)) (node (lf 303139) (lf 9371756716550672252944) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 8264961099116549947444) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 1062940781927301158) (lf 6778560549) (lf 6778560549))) (node (node (lf 24740957921293) (lf 3260777) (lf 8781695121958818873412) (lf 24740957921293)) (node (lf 26941055131661) (lf 100065759117336) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 116561923440716) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 130855843618926) (lf 15906480301) (lf 15906480301))) (node (node (lf 936828446616682632) (lf 10940022812) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134702591025301) (lf 7896161312436369653788) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 1130511268005314572) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 7305550241306580729868) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7895918115861830975622) (lf 1144026463994478659) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516157) (lf 98967321378868) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 1044920335768289302) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 9076680871163843870740) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 16510550134) (lf 1543577607)) (node (lf 95119098552453) (lf 9371900831738748370960) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 112162266251316) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 127553751547952) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293082253) (lf 3342711) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288653839) (lf 139648178307096) (lf 3288653839) (lf 3288653839)) (node (lf 5033746447) (lf 2056219) (lf 5033746447) (lf 5033746447)) (node (lf 15973843176) (lf 1130537662861443182) (lf 15973843176) (lf 15973843176))) (node (node (lf 46732801155093) (lf 10940039198) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 6641602572536254922782) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 698140415144149006) (lf 135804116164759) (lf 135804116164759)) (node (lf 134155989614776) (lf 936838891842076684) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 84122774184073) (lf 5756068777307456864272) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056381) (lf 963875884648546368) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 16845832248) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 118757322522646) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3539279) (lf 1108004266595762212) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 7084261376612771282968) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 7896125297933001785398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 891820488761327684) (lf 1908841) (lf 1908841))) (node (node (lf 2080514063) (lf 711647910458277904) (lf 2080514063) (lf 2080514063)) (node (lf 35737416605713) (lf 1144006674798854172) (lf 35737416605713) (lf 35737416605713)) (node (lf 5704933395) (lf 1130494775062216712) (lf 5704933395) (lf 5704933395)) (node (lf 1675403390463279156) (lf 9127198728) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 117110136348821) (lf 878307491996762156) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 819741998432305182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368537) (lf 118757658837006) (lf 14564368537) (lf 14564368537)) (node (lf 1148555360443678910) (lf 107761669537806) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1269787) (lf 6715317483540607893520) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 6715425585324827770924) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 15838961772) (lf 876645) (lf 876645)) (node (lf 3260711) (lf 135250937036836) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 14497022008) (lf 1597579)) (node (lf 1302559) (lf 954855489643642896) (lf 1302559) (lf 1302559)) (node (lf 1040447) (lf 8265060173910305767468) (lf 1040447) (lf 1040447)) (node (lf 1990819) (lf 1071946881670430756) (lf 1990819) (lf 1990819))) (node (node (lf 756688309476966532) (lf 3408225) (lf 9076680890955053170744) (lf 756688309476966532)) (node (lf 1044928033423917192) (lf 94568200896536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772262603) (lf 123158187999296) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1044943975603830854) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 10200834072) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987297813) (lf 9371765730346996776988) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704738771141) (lf 1130484879725854732) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880247) (lf 972885280778911752) (lf 16577880247) (lf 16577880247))) (node (node (lf 87421443301511) (lf 12885450816) (lf 87421443301511) (lf 87421443301511)) (node (lf 12416639129) (lf 123155906297886) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 1130531059751780372) (lf 2056403) (lf 2056403)) (node (lf 3260681) (lf 101165002326036) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 129755660517446) (lf 10000343173)) (node (lf 1368227) (lf 7527136352371890192400) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705568816) (lf 7527136372163099492404) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 15638241445) (lf 1130537658029604902) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 3195245) (lf 1107999870830952518) (lf 42334217805837)) (node (lf 59926672416781) (lf 7822284261949826400280) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510062301325) (lf 9371954907919625748556) (lf 121510062301325) (lf 121510062301325)) (node (lf 909419) (lf 138005219770486) (lf 909419) (lf 909419))) (node (node (lf 1543675923) (lf 107213659291678) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 9371909845535072895004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426780905495) (lf 138003205947404) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577798361) (lf 91268860657676) (lf 16577798361) (lf 16577798361))) (node (node (lf 7896026205551422750854) (lf 14228676692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007677) (lf 1008905283852566580) (lf 1007677) (lf 1007677)) (node (lf 6510338079) (lf 1130534358420930582) (lf 6510338079) (lf 6510338079)) (node (lf 3162391) (lf 1044953870738718740) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764852231) (lf 3457353) (lf 135255500439656) (lf 4764852231)) (node (lf 125905424130181) (lf 5829873772398985314328) (lf 125905424130181) (lf 125905424130181)) (node (lf 1728707) (lf 9371909858729212428340) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 138004682096688) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 3416479) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449436175) (lf 6715326497336932417564) (lf 7449436175) (lf 7449436175)) (node (lf 1504262754990112838) (lf 107762542403652) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 15839592656) (lf 81372987424776) (lf 15839592656) (lf 15839592656))) (node (node (lf 117108257235091) (lf 94569275613228) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 7822194193255813709854) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 738675560569667598) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007723) (lf 972886380558991372) (lf 1007723) (lf 1007723))) (node (node (lf 119307280507017) (lf 6715299469142098378768) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056383) (lf 112161460944968) (lf 2056383) (lf 2056383)) (node (lf 193522637217886) (lf 16845930564) (lf 193522637217886) (lf 193522637217886)) (node (lf 3440927) (lf 8560172038198548529174) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9739988966106397196292) (lf 3473749) (lf 891813885987192880) (lf 9739988966106397196292)) (node (lf 127005875298439) (lf 86871619387416) (lf 127005875298439) (lf 127005875298439)) (node (lf 126458200121538) (lf 9371900852629469298742) (lf 126458200121538) (lf 126458200121538)) (node (lf 197919140266056) (lf 138003206406212) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 122891) (lf 954842291477438480) (lf 122891) (lf 122891)) (node (lf 3557187603) (lf 7822194192156302082076) (lf 3557187603) (lf 3557187603)) (node (lf 14295916691) (lf 882790748243132424) (lf 14295916691) (lf 14295916691)) (node (lf 134706483601589) (lf 13959757832) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7822230220957885309074) (lf 918841537910636588) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558581) (lf 7527136360068471586846) (lf 35737953558581) (lf 35737953558581)) (node (lf 778267) (lf 1062934733740933134) (lf 778267) (lf 778267)) (node (lf 70927023611969) (lf 127552879132686) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 221195) (lf 8264843985735028801552) (lf 221195) (lf 221195)) (node (lf 12953559221) (lf 7896017206044386557996) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 16846323828) (lf 843843) (lf 843843)) (node (lf 3391789) (lf 14496874534) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1106053) (lf 3440943) (lf 13153894448) (lf 1106053)) (node (lf 1286173) (lf 6715326490739862650896) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 7896026213243641315372) (lf 12684992669) (lf 12684992669)) (node (lf 1925349) (lf 1269888) (lf 1925349) (lf 1925349))) (node (node (lf 9740205143287027277828) (lf 3473751) (lf 114362363183152) (lf 9740205143287027277828)) (node (lf 101716168335525) (lf 864783497632940056) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259987013) (lf 12885491776) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908965) (lf 1071964473856475204) (lf 1908965) (lf 1908965))) (node (node (lf 87420906365063) (lf 1143993478645571600) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170899) (lf 7084360458003596869660) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158341) (lf 138003205914632) (lf 64327135158341) (lf 64327135158341)) (node (lf 1103514964915290292) (lf 135249057988616) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 17044108140563) (lf 12080930868) (lf 17044108140563) (lf 17044108140563)) (node (lf 1405158271937331224) (lf 918821190503039006) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 12765696389844098957338) (lf 10403086356) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 3187075) (lf 118756785651726) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3211577) (lf 108864805060676) (lf 872488965)) (node (lf 86441664369572064459407374) (lf 7822194185559232315408) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 9371900847131911159852) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 891803996086911014) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3539297) (lf 972886384317087812) (lf 9597722763)) (node (lf 368683) (lf 7896017195049270280216) (lf 368683) (lf 368683)) (node (lf 42336231399437) (lf 13690830920) (lf 42336231399437) (lf 42336231399437)) (node (lf 1639370194860736556) (lf 1130534361642156102) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 1225005488064790536) (lf 711654507528044572) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 101716973740181) (lf 105563585773596) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470204565) (lf 16845471756) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 1071971069651173384) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782161559) (lf 1335368) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622761) (lf 864785697729937452) (lf 12416622761) (lf 12416622761)) (node (lf 15101305045) (lf 882790749182656534) (lf 15101305045) (lf 15101305045)) (node (lf 3490059) (lf 127553281785876) (lf 3490059) (lf 3490059)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 1769680) (lf 13221601413)) (node (lf 55528894341157) (lf 918813493921644560) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953567420) (lf 9371810779537410097204) (lf 12953567420) (lf 12953567420)) (node (lf 16443547813) (lf 138001863180336) (lf 16443547813) (lf 16443547813))) (node (node (lf 112709673787531) (lf 3178869) (lf 9003056051943247773766) (lf 112709673787531)) (node (lf 846771849111306380) (lf 7896125281440327368728) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854109071898132676) (lf 139652204838996) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718439) (lf 1062977065811017832) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 819741998096760862) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 819747501761806366) (lf 1499191) (lf 1499191)) (node (lf 103367511432038389123694614) (lf 1071941932861472780) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443449529) (lf 13959790604) (lf 16443449529) (lf 16443449529))) (node (node (lf 31337759285257) (lf 15033172003) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 963870387090407478) (lf 417835) (lf 417835)) (node (lf 778271) (lf 11141341222) (lf 778271) (lf 778271)) (node (lf 3424537) (lf 13959872534) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10134560903) (lf 3490125) (lf 15972958318) (lf 10134560903)) (node (lf 6641602578041397330052) (lf 7526974227183351070744) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 7896071254737473241142) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 138002669436984) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328842870677880846) (lf 9371657643955939688476) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 15101206733) (lf 1130481580922486792) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 9002677715489687502856) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339658901) (lf 13087604808) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 7084360459103108497438) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 1130504671069667342) (lf 14564384981) (lf 14564384981)) (node (lf 70927023792239) (lf 81373390077966) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 119309428007049) (lf 7895891089861657165840) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056363) (lf 13691584588) (lf 2056363) (lf 2056363)) (node (lf 1013431976714764496) (lf 1704091) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3195173) (lf 11006246948) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 15838576688) (lf 1597573)) (node (lf 1279055281468424204) (lf 9371657637358869921808) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 532543) (lf 8265006130714777223212) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 90170355744804) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432581) (lf 3391835) (lf 118760543928368) (lf 84122371432581)) (node (lf 128105521160359) (lf 1144006674530418712) (lf 128105521160359) (lf 128105521160359)) (node (lf 1477220814650114056) (lf 9371864829330008408128) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7449976939) (lf 138001863671876) (lf 7449976939) (lf 7449976939))) (node (node (lf 86871083442314) (lf 107213659242520) (lf 86871083442314) (lf 86871083442314)) (node (lf 8929043885775664726162) (lf 8264952078723155656732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1531287650685304852) (lf 1130534357481406472) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 65428660084791) (lf 882780298319101960) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 47832447000599) (lf 954863182198366262) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107974297) (lf 1144001175227007006) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 1130511268542185492) (lf 2056413) (lf 2056413)) (node (lf 3350935) (lf 972886380693209102) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 130855037943876) (lf 1409392645)) (node (lf 999903581552459926) (lf 7084360451406527102992) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 139649520484396) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 138003206160422) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 114362363674692) (lf 7453250302387237781643)) (node (lf 1053936882281627786) (lf 7084369463003828371480) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1495254455082893324) (lf 14362001480) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 130307900154029) (lf 127557308735592) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697043081) (lf 107212853280796) (lf 114908697043081) (lf 114908697043081)) (node (lf 103916265447589) (lf 7822338307344378200092) (lf 103916265447589) (lf 103916265447589)) (node (lf 9002984002601856041108) (lf 828747552983023628) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204310323415) (lf 1098997065461956616) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118208171532423) (lf 13691543628) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526425) (lf 1144008874627416108) (lf 12953526425) (lf 12953526425)) (node (lf 14832803997) (lf 114359612391446) (lf 14832803997) (lf 14832803997)) (node (lf 3408145) (lf 936849887495389204) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 1704064) (lf 7231862348606289805445)) (node (lf 10773348927598900822020) (lf 8265060158517142978576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 1144013269854912564) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 13959913520) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321394720901) (lf 3211639) (lf 1108013065641574504) (lf 86321394720901)) (node (lf 8707709974640019669132) (lf 117657945423896) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 139653010145376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040927441) (lf 1108013062084804712) (lf 16040927441) (lf 16040927441))) (node (node (lf 15944596496403) (lf 963857187447791646) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772698647) (lf 1008898686111711262) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 1130538755796418572) (lf 122610110881943) (lf 122610110881943)) (node (lf 135256306548920) (lf 135249326424076) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 10330428896601853558792) (lf 17046986878) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548467) (lf 105564391145536) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 1007664) (lf 15101321375) (lf 15101321375)) (node (lf 3391773) (lf 135249997512726) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 828752495148138532) (lf 11208351879)) (node (lf 8412526040113556504708) (lf 756691609017630744) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954875284410613892) (lf 963870381587365942) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577781959) (lf 1130534360702631992) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3244417) (lf 1171471) (lf 1171471)) (node (lf 4362477613) (lf 918826693429919772) (lf 4362477613) (lf 4362477613)) (node (lf 123159329734800) (lf 16845438984) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007157) (lf 936831194992132104) (lf 2007157) (lf 2007157))) (node (node (lf 117110136316053) (lf 1597608) (lf 117110136316053) (lf 117110136316053)) (node (lf 7010591510958326464662) (lf 98966650126366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384921) (lf 1130512367651176462) (lf 14564384921) (lf 14564384921)) (node (lf 115457138711704186097745982) (lf 91268994875406) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 7969822186296669536392) (lf 756690508969115664) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575925) (lf 15033761888) (lf 4362575925) (lf 4362575925)) (node (lf 123709958062288) (lf 2056408) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326245) (lf 14496858148) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597575) (lf 3522869) (lf 107764488110136) (lf 1597575)) (node (lf 990895282651873428) (lf 864783497096069136) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4228309023) (lf 11543314476) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 1130512369127571492) (lf 1990891) (lf 1990891))) (node (node (lf 6198790635083801870468) (lf 3539291) (lf 135254426697776) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 7527046284777389129752) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181279307) (lf 9371900858127027437632) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 118760544624710) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 83567716098072) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 7527091322972686172188) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 698136016963354636) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798700558169410289718) (lf 1044909887320358920) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 87421443301523) (lf 1008911876090257472) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526455) (lf 116558836432926) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 138002669142036) (lf 2056415) (lf 2056415)) (node (lf 3547567) (lf 90169885884436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 13960265798) (lf 4630683653)) (node (lf 319523) (lf 7084369458605781860368) (lf 319523) (lf 319523)) (node (lf 96718788228421268288241712) (lf 100067638165556) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15906709733) (lf 1130533259983028262) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143965709) (lf 3309929) (lf 118761216065606) (lf 42333143965709)) (node (lf 33538393350181) (lf 9371765728147973521432) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301381) (lf 117661435084876) (lf 121510062301381) (lf 121510062301381)) (node (lf 1067481769849749676) (lf 138004682899566) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114358941237388) (lf 10469531676) (lf 114358941237388) (lf 114358941237388)) (node (lf 103915996881045) (lf 116558702215196) (lf 103915996881045) (lf 103915996881045)) (node (lf 65426781003847) (lf 891797947766325260) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896681) (lf 8707502790911056789516) (lf 16577896681) (lf 16577896681))) (node (node (lf 7896026205551489900690) (lf 963886874261880899) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499763) (lf 918833291304992820) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 1130531059885998102) (lf 6510338135) (lf 6510338135)) (node (lf 3522833) (lf 882786899415564308) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 1769600) (lf 2617319431)) (node (lf 125905692598437) (lf 117657408552976) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 7896161325630509187124) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 138004279394352) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479126669) (lf 3449251) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485351) (lf 756691609286066204) (lf 7449485351) (lf 7449485351)) (node (lf 7449862215) (lf 90170356359204) (lf 7449862215) (lf 7449862215)) (node (lf 130857723298000) (lf 1130538762373087342) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 46732801187861) (lf 10603749406) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307581975) (lf 6715389548831227346974) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 1130485979371716622) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 828739301008605196) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462613) (lf 5829855753602429288464) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564851) (lf 1008911880922333248) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 13153894427) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 936849887629606934) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 7231952430489609371686) (lf 13356032135)) (node (lf 100616656707719) (lf 711652308840333336) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 112162400469046) (lf 1630279) (lf 1630279)) (node (lf 197919140266084) (lf 1130512371275055172) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 2080514063) (lf 774708755769425936) (lf 2080514063) (lf 2080514063)) (node (lf 1369129474381414416) (lf 6641602571436743295004) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 7718232147) (lf 85221278351368) (lf 7718232147) (lf 7718232147)) (node (lf 13724904574675183108148) (lf 101164197019656) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136283269) (lf 94562832187427) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 7527091324072197799966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272217) (lf 138003205963790) (lf 15101272217) (lf 15101272217)) (node (lf 1148555360443547838) (lf 108861181181966) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 237595) (lf 7084252365015470014480) (lf 237595) (lf 237595)) (node (lf 4094074909) (lf 7084360466799689891884) (lf 4094074909) (lf 4094074909)) (node (lf 827459) (lf 15838699628) (lf 827459) (lf 827459)) (node (lf 3309863) (lf 11006902308) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335443) (lf 3473719) (lf 127555697705016) (lf 1335443)) (node (lf 10551816850382935736334) (lf 11275468816) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8523341855) (lf 112161729380396) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 91269867372582) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 756688309946753158) (lf 3440993) (lf 882806690624864312) (lf 756688309946753158)) (node (lf 8560118005452542083208) (lf 9371720692151699734552) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13758980235) (lf 9371954901322555981888) (lf 13758980235) (lf 13758980235)) (node (lf 59930564993069) (lf 1044943973456347206) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10035244958226898321416) (lf 10939990040) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 93089501971846011145191444) (lf 7527136358968959959068) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307415701) (lf 698140415009931276) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 936857583271591944) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615985504407) (lf 13087801408) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288703145) (lf 9371954882630858309662) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728667) (lf 1071941933398343700) (lf 1728667) (lf 1728667)) (node (lf 3293449) (lf 107762072190996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 130855172161606) (lf 11074084997)) (node (lf 1400995) (lf 7822284257551779889168) (lf 1400995) (lf 1400995)) (node (lf 11806492703664571351088) (lf 7822284277342989189172) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16443613413) (lf 138001057775664) (lf 16443613413) (lf 16443613413))) (node (node (lf 80999653353768227677749252) (lf 3244397) (lf 114362497892422) (lf 80999653353768227677749252)) (node (lf 59926403915789) (lf 105563317338136) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 139651667968076) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735143) (lf 138004280311912) (lf 8523735143) (lf 8523735143))) (node (node (lf 82814444134824463330082835) (lf 774708756708950046) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9002857885867424759956) (lf 123155772080156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248672326) (lf 1044920335097200652) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577798329) (lf 9395634188) (lf 16577798329) (lf 16577798329))) (node (node (lf 1253401) (lf 14362632278) (lf 1253401) (lf 1253401)) (node (lf 516147) (lf 12080971828) (lf 516147) (lf 516147)) (node (lf 778327) (lf 1130538756467507222) (lf 778327) (lf 778327)) (node (lf 3277079) (lf 10066722838) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617434119) (lf 3375437) (lf 15570305128) (lf 2617434119)) (node (lf 99517413499013) (lf 6346382606463792283672) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 123157382692916) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 882806692436803640) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 3359103) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228177935) (lf 7084261378811794538524) (lf 4228177935) (lf 4228177935)) (node (lf 1504253957554880526) (lf 130852286586990) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 7986913395) (lf 936830095480487944) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 107213927809068) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 7895981169550786134046) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 747682759824424974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089211) (lf 8560181039900245147660) (lf 2089211) (lf 2089211))) (node (node (lf 119309428007063) (lf 7084234350616960499728) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 116559507521608) (lf 1466539) (lf 1466539)) (node (lf 193522637217886) (lf 13288128539) (lf 193522637217886) (lf 193522637217886)) (node (lf 3473695) (lf 936857584211116054) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760533807327459983364) (lf 3539285) (lf 118759604289584) (lf 79791760533807327459983364)) (node (lf 819747502366670982) (lf 9371657641756916432920) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 117661100425350) (lf 117659958689846) (lf 117661100425350) (lf 117661100425350)) (node (lf 197919140249672) (lf 1044942876092203076) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 2080497671) (lf 963849490866397200) (lf 2080497671) (lf 2080497671)) (node (lf 7717953587) (lf 7895981168451274506268) (lf 7717953587) (lf 7717953587)) (node (lf 16309215443) (lf 1130511267736879112) (lf 16309215443) (lf 16309215443)) (node (lf 16443547861) (lf 14496628744) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230218758660702340) (lf 11544059948) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772813337) (lf 7896071241543333707806) (lf 31339772813337) (lf 31339772813337)) (node (lf 680011) (lf 1071941932995690510) (lf 680011) (lf 680011)) (node (lf 211114890608736) (lf 130851414065166) (lf 211114890608736) (lf 211114890608736))) (node (node (lf 1286299) (lf 85771570872336) (lf 1286299) (lf 1286299)) (node (lf 12953559213) (lf 98967589650476) (lf 12953559213) (lf 12953559213)) (node (lf 942187) (lf 16509747227) (lf 942187) (lf 942187)) (node (lf 3457325) (lf 130853024677926) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p35271 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x185e311867a8ac319a439a854f8c2e1b222a5c54f0a9616922afc55f0b2615828aec07722b9489e2b4922589f21572911c6e10c8a187a910c6450a3a46f2886c4572219487e1ac87f4917320dc45c86769eab00ac0138f548cb7196c29e847aa43b47d402c88b72437020c3cfc8990f3d120e0ee806701390dde337806b09050dd61ba83d706ed486601d812923c9209611a88248feb08dc3fa52178016001c0d95215800e06d23fac65500be09d223ec45908f91efe11b813d03860d3c13a81950fea230c3df434580e212021a0c345079e0d02909c5a70b9617a28a2c077228948460d085d30ab9483e0b485af0a5948362a8847ca4173114904c3ef07e22ffa903cbef0efa2fca902c58f0b1210a43bb41bba03a071c7d241b78376004c0db52038e46148a900d06b1fee0c747d551ff9dba3c1418e8ef2a3fb08ec0228266a3f710442de91a2a3f305040bc51f78032032c88c47ff918a1ffa8fac6530cf547ce15382e8a3e3192413745198a3216928f7c0a701c508c61e983cd0b9e08c2142c427050947b60a081b4a2070ba43ac9102a3d720dc45c424d846a00c415f824ca3d305040bf51e7814e04328f2c0a701cd478e89883eb0dd20c3a895c201225616928f0c23d23bf19c414251dd875a02822f8c3d9088d17be2f885890bdd20ce47583cb108a20ca8edc35f11ca207646b881ca3b30b2416882a901c908660ff8218a3af0eb422051d5814e03928e9c20503fe039227dc4fb0dd9232646d88c8a3a3029c08551cf847e0aa401151cd86a209d28e5c45100c611ea8e4c7eb1197230c46551c787a60f9416351c5809605ea8e1c23d0cda187a8e0c1490a96140a468c0810fcf1f9c46d879a9023234440851bf80260064085487b91ae21ea8dec457008211ca8ddc61f0ec21b9c2d24437881e10da231c44f08c546e63f2885191b221428dbc235049946d6033809893cf279c4ee819313ad1b8e3b086e2a3671ea43f446e38dc61692412c3170c5200d412747f1870a1fc446c8824a36305040bd51af892a12b28d6c1a10ba608ca076c5d508561de2074c0e9001203b2887c427221d46ae3af85d10e661dda8d4c1f9082e062c11151a783f2106c0818224a34b10943af87190eed468e2ef843b2343228c4528840845f0804117519f8b9a46763af84250ef1112e2a181838f221f720bec17d0016060a224c23b007e191c199829304d9028622583cd0891027e0508007013d466e025846ea333140401080130aba156c33784808f1700143c58788a32f1a5c251448580ea12128cac75f0e321ddc2c986eca327177c3b7919191be226a3e3c8d70f8d121622c85570cde12128c7c63b08d9463611e8365051e0a0a8c4c059023a4624804518b8c5209328b4c45922d1462608e805700a245747fc5187873a1d4a291c4290ee9145e28b85230b494616327867ca30716b42665181860a0dc28bfc04b02fd209e8b78826a2fb05040dc477b8ebe1dea414c8c3105111fe22c847ea2f7115c11d804d004545e627c85a489831904260846ca2ef45cc33d51759b0235fc2d25173a2de22c28b8c649009a11c2426c899109945be46d87e6a2db0df4541447f8aa611fa8b5c66522c545a62a98482a2cf05043f7c049067205fa3c7c78f0fdd02be10280aea2cb116423f516388b212028aec45922b9455e19586470dca1c1a3cbc7e30bbe1e5c45347d9a2ae1f628b0c4df220f1e4c3ef4871a20e21c28afc75f050a19b4338877aa2bb19cc240515b847a0a12872c5ab21c94566203821690d721ac8abc8e1113545560b98161004505b60ae816d0045085e2d78216a2a716b4295515188b212128a7c4590ce6121289fc1ff227d453611e86730509452e20084469097212c3d4c8d10f5144f60ff913ca293238443548bf91a222fa8a3c5a90991205e3cb881691df2344477484991b621228a2c673050522064708880a2871ed444e47938f2621c23fec8dd0ff9222645288888f231e44442514191122294410513f8b6244f62008218a1cf16c48734815902a235c3e847758ebe1dd289dc84911b622c289cc201040a042a89bc3ab08810e861d090eea26b0edc1af513381ba0862898c23f04820faa897c065013600240855115881a44523e7c83b0f6b23743e747958f2a1ed2896c25308060b1a895c149045d44a6191883b10272374409512788b611742d2512589e6150a891c0df04be0b3a890c4590cd601d4240511f87e62cb288ec4052237059c21e511984320854202817ea22f0ba41e3835ea22b0bec1af5113873207c2888c16f03e5443e100819f045d44363228472a2171f94884c8d90fe1044607a8f70821f043c0088110915323ac21b88438f2e210a406c79710191e1e3c388a90c05440e881876ea20f2314473510585d2440e4738809918a2022880c0790541200e4708802a1ff050401150fd840208c287dc4f90a5943e641c90f791c21f6287ac8e90fc322943f048df91c2237a879c3cf06e143c61cf90ef87fa1102876c403059143ae21d90e991be238441c50e783fe0384872c4070431438e20783f303ee0bbc21d80b51082083c870c7950fa9437e0fb80b5041e437609187cf11ba1eba21fc5b90bbd085e0ff8169042d10f60ff8216876b10fc1da843ca1b707dc1f9820ca1b307e42de84110445435e1c0840d0879435634d83e50b49) (ReplayFast.packedGroup 6 0x2094963c62922ed4b168b792c3916219da960c04101354afe1bd81eca57b0dec1ba834f178d4aee290817ea573059c20285b108794ade314867aa4f300e4232824f0a0a49e2268c81b06bd132e265858d09a14a66884810d235a006494c50758cda456a168c14105a247b27e9d0751fa5146e21383728a2b146c28a52b5872a1102959c7ff0f714ac62ee92af8f7622728bfc14122fd4ab6182833aa55719c414052a9861a13ea953c423088d212e31680a300660af4060884b08c54a96294817ea5471ed486d52a187a2086294fc42b253b175487e48938d26224a94dc8b70be54a661a381b8a52f18c42324c6f96ea2e2c0c58c6e96eb063c0c68b74a52b063c23d529385220272948c041251f18ec238528d8b2a17b2945c40108794a26211822aa0eb14f483a5287860e052a942c57508e54a0e2d882148cff14ac2cd84c88cfb0e741ba45f38cfe17cc33e52818b9e08b2293c527221949fe0359164a4db01ac46252658baa08ca924c49f015d385e70a8e170b49490e91a8627006e22c44248464a46b189c33c52238cd6454290ed0f308850ad615a83150f4d462e3aa86e10ea5457e3208470a2671a2c39e87430dda187a88cc0c30045445621390df8b9e43f286ac5ab042923862c9852c91bb19b414048d98c4e47d246bc6230ced231633291509187449c93248bb89164872456c1ff223122961fc90de9147195433e4899840249b244bc23d22bd22563b190d48f13115c3c4489388ae488a32dc4510cb522460319248911f08d48c5420d83ee083210fc1f9043d08960fc8224911b16c4899424b846a092a128c23504a1092611a8248849f08d4127420f83ee083a104c1f70411082e0fb820a88cf113c233484586fa4452113c1f9044d088e0fc8222844307e4110447b88a211ea3b8c7590ee11db63ac876c8ed71d643b5476f8eb21dba411c84510451f8e42287e28faf21143eb47cb908a1f2a3dbc8450f6d20b6452882c8f4b22943d24873914a228a433c8a510e520de45288668f9322943e447a1906e1e823c6c8990f19215644c88548f5722643d54785918a1e12432c8c510c92176462885c8f6723143d9485b91ae216a348c8dd0d211eee46e87ba8f4f23743d347a391ba1e8a430c8dd10c120be470882e827f238409f40a591c2029240cc8e110310fee46183fa800b2364002469191761a42301c8ad0c05161e44b8586906b22442c348319126161a417c88d0b0d20b644a85868f77223c2c343fb906a0fea1e5c83107951ee641783ca8f4f20b41e5413f8f7204fa3d1c7bb027d02963d180a48f4b1e9c05247858f4a0292002c78500091e363c68004a42707fc92151f18cd611f28e0c565242546b60319234868b11641a24285847a0a128d5c23b23e113ee3b084fa849b18bc12651a788ba47028cdc2012359465e22d9196a31f171c8d3518d88ae466a23fc07508fd130622b84c0a2d3115c8c750e580ea45a23bcc1ff21c9052e101814a8ddb1d8437642af847e0aba3b9c75f0ee51dde3af87768d371d7c3bc4281847a0a02251c45b0945084e0ff8212842b07fc10a421b83fe086a137c23b04dd09b611d826c84d308ec134426b847609aa13fc23d04fd11be22b846e88eb115c23a430f8ec61a6a120c241061d140e22e850284cf08ec133422d840208b2119c201046508ae100822a88e3115c238446d88ae11b28b8c0732319453621491aa81db1d7c07648db80ee4532466c45722e11e2625d84708e2f065c01142d1820a008a165c2cb07a20b42300c8b1115e236c46c8789119a00143008716a4fb01ac93dc66b22c50dde22c855106ed130e32084c28fab1f541e588a5106149e6188817ea4ef162c2ac5275893e1332939c041090549c60dc80190219464e2dd9192910b161c4428542a4df0024086526d847a0a1411551f78b6247da1b3c23d06cd234e36f871711a6230c45a8676a41b19bc906526b8a1649a644e887991ba21e2933c7cf0869499637185a50292140a931c077229d14960a285a48a33149428c4465889e119213ac23704e9498608b8080a3bf01cc11e836d23bd497e2c38885910a235c448525d8152169292dc07122a14966313864f0cf1495e08e8080a49f18948fa43678ce20d9a91fd13b23e947ae3d091eb0cf123568f587a0919f078492748ab80ea48fa28ac5150b491efe02f87be8f8316b429646578cca120622c806b09010e1e21983868007195c3478717119e235446d883711561f043018003032922f646d88bca37b010431d91bd0aea027292ac2bd0c5a12a492052538032044a928c1e3249f00f404e52378c7648da926c5cd0bd948de28f92369057238441583caa49710942235249869e48d2923c1e3007a02628a2c23d228914ce39483748a5f14bc2c58532a48b1ca42af447388ae11ca921c5af04291ef646c87bc8987115c2614085846e0212920c68f0d4948fe33291688987011c2628470896b130c25a85a4a39b1c6430f465d91b622ac3014283847a0a0a043c23700ae021632e91cc80030214000808686cf0d9c141523d889e00b4232523b83ae45f291bc457246d48e63da87daa46f012c2395235846e197c13a518d8cce4632919c043236148c64578678a45f10ac45cc5d5045d1fe645c87f88feb0d3c18d87f10fe948b600380170c8a1474239522b8a3e05ea914c595098d)) (q (ReplayFast.packedGroup 6 0xb424680590ca619e445888b710921e7c23280830a0a06fc0e3817b1a3551de16b8d2aa8eb0aec6945473840a08040008785022a042c68b5471831a0882a37c67300ee0a02a36c0bd041d51ae35586b10c3d51a62e9872903621572a33c81d107951963b186970b49518e2d780ad014e16941ea8218a8c306ac0d78022a8bf16ec3ac81f70f75517619c9430898f115c22d84c6a89f0a9c07c944ea8b7109c2e981b1045d326e2db85bb19355166213819f0455515e2e981a10459515626f94538f26221aa28c5d3034208baa27c2f1220710743619102a89b109c0d6822aa89716e4a24d0b92286177aa23c7d90bc151162f0812328871edc45354418b3616542ae543f8f2e089285cc3f9016a083a855c5bb0b7a2e12792d0ab1e4a122485c543d8b2a1334264804b27951a5634a84a2a87715ac9d6543989e6143aa1bd3230b4950d62b885eea8530fc41779428a867025409d54318c8e09baa17c39904ee0a62a16c7210ba21ddaa15c169242550562029414a8530a9c16154178e66505aa13c5ab22395096472876ca847040ca10c6c305d1507e06b8214a83b10941d051058d8644143b8541b875e5002a09c5c9083e1c54a09541980de09faa0bc1a706e550560b38212a6e30ba49b884e0a827064c3b890f5044d5046a0482e8a81f0e8c22242698c8609a2a06c7230eed502e3ac8cb2a8131f84405540788024e62a02c3fd2569500e27385a924994dce2d39372a803100422253ff90060ba29fec0d7227d4fee3618770a7f317342f542b3878e0acc19053f78c8e1d429fac09507624fce34682a2a7e3125425753ef8aee17aa9f6c5770bdd4fae2e585eca7d316ac9f3c5cd27cb13b42f653e38f1a180a9f0c6b30d5a187a9efc57127594f7643985d8a777101c06a821302b205940448095239e4eea9edc4770ab14f5606893d4a7b315dc9d653d784a60cea9eac0c500454f4e1298298a7a30c1419f53cf8b2a13329e6c4ed02754f2e3208472a79309dc1b753c781b204ea9e2c49509554f0e0b7852ca78320743ee53bf8c8a11c29dec407277913f627e814a90ff1f5c43f53bd8b564da29ddc0d504260b341638165276d4ee62e38222a76f190c13653b587fe492a9d9c25306794ec627c855aa75f035410953ad89da17ba9d5c5cb0ada17aa9d4c49509c14e9e0b7833ea74b023415153a3875e02829d0c6b501b20b329cfc2d506b54e7688384e0a737173c88748338eb21c5417d8832a73310841cb8444a72f19bc23e453b8206171c3ac86c309c221b443a87930f761f8c47382270a761dc29cad1410a894e362e2849527194e4e361876ea723171c0c9847922c2089a9c7c15104194e363b7887109c14e2e1a1938987be0b229c3c5cd26f14e160ba843ca7070e8c0504837906e23a2416c82d11d14e062e5856b0bd520ce4198770a6ff1c543b6537d85f620aa9b9c5cb26e54dbe9b784aca6f70fd405e815704114de62b893778b4e17aa9bad36f04114dce2b285eaa6e3203443a536f90ca1f4a9b6c66f09014dae25185a4a6d3035410c47c58f6a1f129b3c04b22bd43be210838b21dd4d961cb80a0a6c71e4c26f53618b5644f29afc5ab04314d7603a9164a56b108495a535b817203d49acc2f126af08949aac12326a71ecc3ef53518c6a4bb28f6c1d523d94aee08189d6904f18f401f826a8f734bdc18c88268f0b014c08d807c8937071c97587e700010d5e0a081d900864aea15bc23508a21e6c3cc916f221221448db91ad08f60adc159835706aa06443dc878b09361e1287fc06d21fd4d3e976811d11a14d360a18240a6971a641f5534980de41d23f7c5210fdd494e036925303794d1e015811d11a24c9a9a2c5d3045d4626041918900014d0e17488090f714d06040879f116e47d299fc43301422f3a99ec07124f54a1631e804d25094a5e2849296a67700b445d533980ae08dc016878b093613843c98830a66f19243c448dd80de237299ac6550cf50b7e314802b0caa014c3cd879922de4424447824f05aa09d417d83f505b60b7c41587fb05854cce022826a84930c5c12453138c924c4a998c633063a01f43f3824ea607012498152798c6a49e2997c5d321f94cb609c80e8871310cc1c4532b910614fa994c04708dd4c9e31492eca64b19240268474a64702a48cb5321a536020298fc653091600ac98ec6290a994c6e15783ea8d331a641575319805a020a94dc79f253545de314864f22ee4bb28f5d1eb24c3009c0299260a62f0504198817ea62b154c8a75313809a11ca2a6d1eb010115262a685490b4946163cf88b723094c46313930aa61f147c8c6530d8c761e22293c04b0a4d1e260238788a6171194231930989e64c1e257930590ca20c2969c28b25a54c0e14a863d26030cc413652ff80ee45aa97bc31925ed4bf603a916aa5f718d423152f98cca0d1297bc633049d4bd624e830ea5e70c141b94827904e0e12978c07325a54bbe034809ca4df49bc04c51b583ba46d28f3c0650252479a976c031057246da975c037062e093a974c03f052e120a973c035049d017e02f834f04e94b962a9927ea5c721ec41a52e18c8e09b296fc5890ab94b763029162a5b7066c0a552d9852e01a496952d7909e1e3c12752d5a2ee223a969c66705014b46324826c830f061c00252cf87fe1104966c3d905994b2e324826aa593) (q (ReplayFast.packedGroup 6 0x357c6998d471a6e00b492c805911a9357e102820322f635f47438ea50ca6357a6bec205040645ec3278dd91abf009c91a88b70f3e020402c8de09283001436689411b99351608d811d1a2d2506100820522c619cc4a04c1b80b211ea5fdc69323852fe610182010aa606d25d4c6270c52390c0268e0e95ef19044aec4b908e124fe6b184db1cb5212e30786b68f531b44002424d8fce01f2002cdcd000a37d20a7c055038201f2002c0051bd502ce0518119018100161e983e5059a24fc4ae800519da02cc0208dd90b22168c02084cf007a0af4254814f095216442d184cf24f630546c884871b46366a0a7d27b182a053c6f084871be1053e020803f007a1d0c0ff8afb07a616441f0859f068614c45fc8157183502ce0128ce3008200fc01e8d331abe34a40598d3f029e1d0c69d414f9a3634a469983d30b220f842cf8d4b068614c45fd40b38c5a223c8b788b124f634dc24391f4800b348c4ae893f004a0f4c1f282cd023a02cc57b8005017e257c6bc40bf80b2188c2459340800b0164228811d057a00940518ba9109639fc026804b1c32366c11a824d0fca1fa43f680050f521e7c05f814f00f9212e08e848910952ea6311848b0ca647aa57bc02524f60af474e8af70f362ea40258d9112be35b416a87851c4e07040e3866d22b636ac1b28e629753168c2c884cf1cea12a42468c1495ef188c2d182030b3216442cf8205109245bc1268e1722f639d4254848d08c5289694d92608167047415e895d127e00941e983e5059a168c0ff859107c22ea412182350c5e4bb43f287ed0f3e384470d84cd144a114402c934f00fa122473c8eb900960d0c6ca831d15ee2fe4059814f000928962d18591099a18bc97687ed0f3e1f9411a811d057a01e401283d307ca0b346be807d144a351409a4a25804a07fc51289f111f2522c059804b000a053c6ca4d7d80a635f270dc6cf12b9384636787431d5535f66b88d45a67a3a425d4c95d057a24fc1e983e5059a080c1028d7d175235148bd8da38b22168c2678da3183d351615e807907a60f9416685910b3e0a643a28d45094a12a47098749009614b48b44d458d9e168c2c884cd183d2ea64ae8d45057a25741e983e5059a168c1018591040a45ec2678ba91b471b3ca454d7d823a0af403c895d07a60f941668d7d11ba284436781349afb0a2c4ae8d458d9e3fb2425c4a910952fee284831d17f534be1b292169a1719cc1a249a1840608040df81c7038238446d18365036525e62de943e91ab2354040495d9bf20b641028201022635624a0c11319ed24fe1e983e5059a168c1018591040a24fc4a0823b048645ec4ae89a10046133c4bc8d0b057a34bca3b8d469a1711646a28ed11d063a8c68582d71c69342e32c803305120a2c6858ec7023a122402c854c92f337d41e983e5059a16442d18205040625048bd84cf134224fc7594941927e0f4c1f282cd128235f46af8203040a39647598ed11c360b5c71a823d004625e4a3d8ec69d67081410081130406081467b823d0046115ca434e59840a08046a382d90226345a6afcd5f28ea35126bec941127e168c1018591040a133c22b8023047a257c67b4d5f85720af470d4cf792f60b6416a8e3892f7168c2cc85910b3e357c16b9174928324fc1e983e5059a168c1018591040a080472c8d2d1cb625ec2678457004608f470f82e10226358a49fc3d307ca0b342d182030b22081410089411cb234b44d08e0f057e25ec2678457004624fc08981031ac525ee70782bf040608144bd84a91c86115c011860d08e126866968e5907a60f9416685a304061644102823b22f6257401184cf1c8611642548e491342121c2448e55052e33da4bac2d51ad12576101820512b925066be83d307ca0b347598941057a257ca428d2a92bf0814100811292bb09ac11d860b004525061e983e5059a3acc6be94810b22168c267948312f6522c07786b904060f6c10282012912257411d80230c1625044af826f0b8e125487884e112ea21d420887e304492576101820512ba008ca46895e92bb2574a46c6cf053925f6208843892f7080c102897b12fa008aa45cd39095239e2a44d4791bcd520e10182050402521c011893f290625eaa43c20112fa2504a41c1031ad212a468b548187a60f9416682050406115c011860d22f635f475985a30b2211c4266948312ba520469586cf053a51e4a42c2d51a2d520e102820322f6370aa40c2050406115c011895d0c1a11c42528201127e45ec317824d0fd245bc45f88b10d9e0a74a3c81030d4a35e4a3fc5f90ced51e609691389afb0f4c1f282cd1d6638d4102820105aa044c6be4eb38406081411e802308ae116430594791a8a3a0c75180331d66386c13582890516342c763811d091a51f602c86530a9b189c2a64eb385723acc4bc86cf1d8d51ee22b8e830c6a0ae401984591d46257c1488d0b091251ea4bcc4591d46115c741848712f151e62c885a308ae133c22c8d2f057618bc4be94791a6634dc01c947d1a7e194c24392d4a8fb16442d18457099e0aec4be94790d9e34e2a3cc457006212a473c94790d9e39faa3dc059269d51e615d845908ae39d43178653258a223a697c60b08b2115c69782bd12fa12a47098e7504d60a241458cfd1cfe122c4bc4d2f840607fc6998d371a5218b4135828705120a2c6978ce31a7e) (ReplayFast.packedGroup 6 0x61c6fa81ff040a389c6af8e0d058a011407584bf1c55061e6fa8005030e001c028897b112601bc46a8a25032234ac01380811c561e7c45b8af71c710646002889300de23546fa897b144a33a40c880271a5a0b5c6a341918caa00140288007030e37d4040879f116e064416b8e4f15ee48d47214191800a014432a818701021e64884827510a21e6c03680ef000e01e46fa81f504023a946dd8cdf08a211ec2df85390322043c09d8af726723a1a674ce551c620b5c7644a25800a001c6748a251a1a3a72512c48b19d523564498df50d9a01e41008d74912725ec44988d51d3a35b469b8df5144a33ae748848d22f639d246ac8d51bea33ac0138d1709b6351c3668d3899d700142458051030e4c8249fc62708c523566bc90f11be9224e4bd800500a2061c6fa88d519d202043cd916f11263a747248ceb111e3852449c93f030e224c6898d5f1a01344e6fa86cd1c35224e0028079053a09ec039818700a223546fa897b19d202043cc88510f3645bc00a8e551c3234fc6bc8db526a24d3c26d865b1cfe18cc7648ecf11263b32674c005000e352c674848b1a1b3b447574ce99d3a34dc74886cd19d124fe8e3897b000a001c03c8df50402346c8bb893f1a263b446758d0d1ad93b46245848915ee39fa689c97b22ee168c2cc85910b3e3b4449f91c7000a01440c382011a264d1c15c8d0d1af124fe49f8e48a2ef01e48bb4d238d9a37d24bdc00500f201dc038897b053a346c002807712f601c402880071bea1b3457b8d231c62383470f8d2b23d6388a691c00500a2348c72d8ec91c3a351c74391eb891a4d1a8d9ce55091a390a691c2d719c525ee002807100ee37d48d986cd22f625ec72d8e1f19c70b846b1497b99c625ec691879f116e0b5471cce311c7249647114ce39bea45ec8f58ce3091a0b5471151eb9af212346b451b3800a01dc03891859c9e35c416a8e2a9b8f0b546e34d23a4c2348a8bdc4b9119945de6fa86cd1a3704d468d50f189b63b243668eaea1cb1b347274eb9808a3ae268fc04b1a3d3d560d381ec9da3340470b4ec783aa025a75cc643058a09aa759c4bf23a53aae003803b00093a8e3a4833e9d07011c25d91d29cb304bc01d809a9c6b080c102823d00ee008a468c635007223448db4dd9866214b26d7c5c904491536672854d1cf1368e7278eb505ae38aa6bed0f9087135d609d810e9a9739542458e489a8b20ec21a4d298ffe20fa68fc20303fe48aa68dc187143d344e6be8d3e9a1b040c5a14d05894e20ba681c89b0bb533f63908558830f00146e68d23023204746ac806519d900166f38005030e1b346e68df928f233f2680ce1d09b635724aec6410082257267ec2d91ab1236624388d899e74b1c9934cf182a6361a675c5a30b3216442cf8d370572385a671cd7905aa38c23d4ce0d05aa3572126c203040a115c0208022830f081410087a919c63a440c38eb50226136c6b84249849a09220c3c005030e1ea43658eae99c7061c8b58df08f53061c3d48df0928337642448de0818346cc06048f987220cfa46ac02b004e34a2300c04928b9061e00286010d9a061a370d27b0dc2123424588d48dc334042438cfc830f340c1e983e5040a080c3708ce522f60b1c3008dcd0402122c4a08eab1a723d547f68e91046a0ae4993933d24461f943f681351ae2154c3cf88f9140a028c0298daf030e1e12300c6e1040608143008ce322f63396681848d1cf1338e30086e11b9a08141008ce31a1a0b64672813b0211338e1018205091a122c4a08e791d5634e47aa8eb51fda3a4422b93270fda1e7c16b8e2b047a4c540118daf0096053c6ca46018dc23734002860119c612342458ceb1a7634a46998d370056190425c936708da257c68d851d1a8a345c6a58053266206fc0e08d1e99d733a46fc895f1b4633ac16c8d7499d7257c57b804b19d60b646a84ceb92be33ac8b7932705b23572675c11d004e1e6c0a782d91aaa4c5467b4ce98b4616642c8859f1c2e33a47524ce38c0237346718d0d19e233a63278629258a4c9a300c6e1040608148bd8e3519c6343467e864f090e3404682895f19ca0814101823b08b2008c0248ce9014645ec67e80330c4e113c906847f22ca458c6898ceb0a6a19cc02d813d19e619dc1ac86009c6b0814101917b1b9a1234708ce8712be368e16c8d689aff1e6c03e41959afe367c6dd82d5027a070471c8195068e456a6a6c05300aa35d48728d5491ab49ec73a46e19b9a33b400288d512821b846a68da31c22386e6af8fec9c2319d42d185990b22167c70b934722ee015c02980551d4a389c6b68dab11ba41d41b282a29bd739d46af8e129b472504101820522f639e4013947d1d21353646a8eab11aa00146e68ced0dc2250494d80272312498404081bf00aa2fe44af8d548dc3250469d8da30dc234a4015929b28e602040df80551a3d1b866d184590406081411d864322f6008c69980250092346c3709473029e06fc68fcbf91a3d1b863cd879f109222dc94b9259246a352c6a386510caa1a4c6a68d2b0dc2470a6d1c203040a34dc6be865300b245ec6998d9b805a15324a0c11d1a7123566768dcd1282235408e8d2291ab00143668dcd0b4616642c8859f11aa35f46cd8e1722ee3a926cdc02700b2357c04091851c3935f66948d371abf016498f48d5800a1b34101820522f6)))) (q (q (ReplayFast.packedGroup 6 0xa9c21a83cb0f7b0d2417147a9808a0b1413743638c7e2fea1b0c363077e0d82142c285045d1d6e3ad875d0f0d1e662df84f328aa15023c7c84922de49e2370c069052246f22d1c0390c6a11922a6c067028207540dc44d7863a093a24dc06d03790b7e31a80390935034604c809b03ce0a6a002c0d119da379c7558df505be00142a684d71b9915360328d5889af01a46e3449ba52e0c7496b42df825e3aca0fac0390c6a46da0cac191038e486c3f640d19bea03443688de6832318d49754187830e276c0a989f2830f055c0aa89d481a301e46fa818701a2130c8d98df1091612346728e750322001c3708e10832311646fa8e351d66388c095897481a337c40c380791bea07fc10280d108b20654012802d005600a471a8ceb032203ac2a68d00832b03440c38df5032a07d416f85a31bea116471a80470d9a39e216fc18701a206540fa845905be38d40238043008a390c26b8115023644e46b442df830e03440ca81f51bea0b7c2a68da285bf126c16f454d8c821e2216fccf71c8507d66fa8ceb016207d40ff8205000e014403b807101d6474c8c282c5022a2bdc709808119ba388c16f8d68832b03440c38df503fe08140ca854d000e01440389185097e3acc075811505620b1446887a91c1d15360ca8df50a9a168e3668e2b0b46348c4af82d51ae1168e8728df48a9b065422f81870a9a387c72d895f19c5153624d8cf68a73046c040449b80f203bc89c8539022a04ac3278e2b00ae15320cac0d108b2061c03b8e350086065408a8dcd0236126c89c8d5089371e3c08a84591c6a011433980770c4e046c29c85a30c9e22c445b924322de1e7c24d8083227235323c7c07724f506560c380d108b238d402280430c4e37d43c781951b2a49643668d9e832b034422c8e35030e010c02286270f1e01dc03c8df503fe1f9c3cd8799109245bc3de885308ca06544af8d231fda223c158932c832b01dc22c8e35008a189c24d804300f207fc449946f11b60a8c1cc8365032a383c127815714c906563398d4d00ee49640ca8535229d224e07785a28fcf19cc03b808112be35322d1d2590a73168c2cc85910b3e45d429c8eb48f1f001c45888b7109245bc3cf84650102000402a81bf093636145fc8d988937126c4d044d78402384c6c686291d0e193c33c88b1116e45bc3cf88250002053c72f81bf1a5e369a24dc155049d06467098d8d0c863ae4162826f06620a82068c1871bea064426b80d1004a00b40158ceb03fe081407582c50986384a068cdf503fe0814068849b022a039475980e310a60ac4162884f0f1e3fb224dc0d11bea126c02c80810f3621243f38853894a224a3f3c05901021e6c8b78df503fe081407582b1058a223c3668fec893737d40ff82051d2212fc759812b01d635b415882c500a6385404087e7111d03466fa80070086034424d84a501a6214c4248893927e33aa068c0450086001c15880d110a645bc4478dc290a7224c10182010f36214c0408083023606fc6f0865308f614d489c81b51aa207046aa4893840a080402c8053021235b224dc0450086011c05881ff040203a408a88930f360204000805900ae01540df8e751b2238547138dab0c4e126c6978e62912737ac42486271126364470a849b252e398c75487471d2d224e313844f03ea016432980810f32214423d8d0d0eb61d7466b82350f0d135e6fa81ff040a392402c889311aa02043cd879f22de22dc4bd84d701d62ea48fa497b9bea0ac4162888f1c1d23560ff820511a9224e02c8df503fe081408a8893004a00b407284c51c85224e08a8df5112625ea3c7c78f111d224e08a865319b602c40fa81ff008e01145d48e431c1e224c07482b1111e1f943f68851109a11ec23184950b7e4c42449cdf509af12fc7274191830e37d40c881151126392472d805912f6009426b497b9d66393a26bc65319b602c46fa81f503fe011c0228e431c1e393c25f80e90562223c3f287ed10a2213423d84d709a64c42449c1151bea168c2cc85910b3e046c449897b22ea3ad47598007227125ee3298df503fe25ec67591d301d2009402380450562384c31492d492f7194c02c80b103ea080401692590c4e22c4457884910a2118c23d84a509ae134c8e99311000e474466848939bea07fc7528e91097e3acc74180e9004a011473a82b11c2a49648b9888e8323061c10181ff0402064411e8ce912f63a94327889324b2189c45888b710921e7c2328081000214140288055037e36ac0d983651cc6071c9198d90912737d410182051cea115c02380231126014498e497b816237d40fa81ff040a016432980810f361e643cf884922de214445b847b12f6337c6898d0d1d0e2894262888f056203aa686c5bf0c4e34342314d1399be16fc05881f5008e01147438e1d0c4e4bec686c495261525ee6fa84db24b2357c4bd8047008a37aa4bdcceb03fe08144bd80e501d604ac680c2c51fd933ae25f84c51cf133a611e8df5040607fc1028025005a00ac512889309b625ec037802308ae37ac16280eb097e39e2449c5a303fe16642c8859f040a385c4498e74944b07fc1028e87112638724bdc1ff040a35a44498d5c91ab009446a4539825644e20c8c1870322392472d84db0a72358a46ac02d0056390c7078893898a0b1407545398402393c095810e8323064416b8df88323) (ReplayFast.packedGroup 6 0x438485c51ed816a07dc41c883b10561ed43fe82f926b647b416052598cd21cd291ac40307522cfc1f989cd13921eb42099235060a4b1c96b8b9d1d0e1f6c3da935b0676094c5f75235967e0fcc3d68413246a4b9c5ce8e870fb61ed44bd8cbb0d6a49649c853c38162366291ac3a917de094c91a868d0546078c3a952e788060ea44e689c917de094c91a868d06760a8c9d2875307ae0f7c18380930046077489680a7045549660588bef1b33094c16547ad87521eb41828ccf0852366439182f3081e33241b98371033e09c45ce80f523d61f7c40482eb1c2f1ae490147ada5ce103c6678c8324b210140b38c2d27760a9c1f882f3199e0c4408a8e1722ee1eb43fd8839173a10ec07a877f11da45bc08f82c3058200ac317824ea77702c405c821b271316c465d5259822a0ea45f782530d1a48cc9d292590d8e456a973c40f199e320c59f938925ce4e4a9bfd37f237b46f43ef52e7985a0a9c59f80b505e60fcc66783110efe23b48b78e170f9a1fec10482c3058218bc9734e17985a0a9c401937f173a03b435c8e16a7671c0412d8340a727438c616539187e61f6c3da820ea7132fbc1d49389246a1a347595389939a272446a9388a71f1ad4165538985e648aa46ac0ed0d8a23529c2c0f726a934a66949428a6ff43dc07a8ea99d5215ec1125369a47225ea9b3c0b51e7d4d6e0a6820ca6a7499c4bd53518162083a9a0c40f19062cfc6168b9d07e60a9c9a042cf87b20b3a9a3c16b06754d0607a8ea8960310d468983f3160137d66168e171bea344a99cc3f312f5385e70b8c2ca6631ae43848e38a65b17149c95177885617548bb532180ca01b40f54e2b9c5623aa98fc68d0db54c7641c9315a1ee390a988c4111c854c2e34686d4a5f7090c1a052ed8b124f3a975c3d706754b5e1008427033e0dcc70692cb8ec60aac1f552c788060984380833c9d5307e487b88031d5220aa743c5c91d0d1c5e0ce8716a53b019404d473181c21cc294bc479206d3aae1538eaaa4f310ac077929ca4e31c041a05265832e13f2930c47909bd496634686d50db61ad4277522b81f248aa91ac68d04a648cc9d291e0a4671a34129829aa45704548e9521b88360892906c25f02d60d028fbc29b00d20a8a8f6c243067547ae07a841b1c4d474e0878f70a39b50a48e3c7ff0fa546f63f0880910721f9a8bbd1b328293a46076842b0baa45dc74851b3a1fa029c72f486790ce2102748c6c70d8a100c21585d5040243f472f8e91014e46ae20186b304c20b3a8c9c073050146462ea910ea31316cc2d2518587d645de87e91758156397a8b9c15f02e2008a8a7c589043544e62e391a8a1e343e421d50e5a8c208ba44bc89700de4a727f6d0f7231d385e1538e169cab337c3918e549da30f7c1e8833c9d9f056c0114ecd845e44ac0dc4ec986121bb275cc3090df6465275ac30700453ace380874c9d5f463c20d94109d574ffc3e64ea985c60d5410f47318b62086a396c7310e591e563ca88409d3b10f474e82189d4b01bc1414e9d8086039a74bc219087a010c8f24e918ebe175421590fd1cbe44c400e80ab0c3e0c241f54e8781ea0892707ce0f06853a0e45f87e89cff0fac89882ab0c3d39e608780f91ee139d613082ca9cc735f48d44e5f845e43f4036810c9cb743e421a4e558baa10ac66f822f21fa1c8403692709c9f00640dc47cb8f96222a724c06904fd390e07b85c7044938e62ea842b0ef507260c281c88e5b1cb430f4e3581f20492696c5af1a5938c615592f49c57210c21c4e278b860892711c40701c20b3270fc0f50316087a70ec42707d5386e155830e9c331f8c66e4e1781f20ba26acc4051ab138560c985c30445384e0b7852e9c230e048024e0f87be0b3a706c71d0e4e187a6fcc2e91beb200c41c451b860a146a6f8c7b710e937ae202843c9bcf105c9c84de188364d6a6e6cd0d2775371e01a93309b771d648c94db58caa185a6d5c1ff28c50ace1fa82b29b4f0a2c9784da3801247da47cc70311f1367e2db912489af18cc26b4d998852505a6cac08d285d36462e2944e9b1b170ca38414f8052053a6c2c3f7271d35e601391888ebb100c9d9413f83f604fa348c75d0d211e8e0fd87a28f4b07f43d240a583fa02923fac1c30fe935d61fc946c9a5710646954d7180d639626b6c03925f52fe603a8bf89ad300dc94b4d6380ce47b26aec40726d135662d793848cb7018432d4d558846437a446c1ff1119354620082168f53190c3d44d4d809a4b2a413c297104d352e02691aa9a8f108ca284d39a4ce51b269bc5cf0ae617aa697c4390f9e51b2696c43d0432029c8aa48f9860a05d447c4d2b8b824dfa691c71d0e4e51aa68dc5cd08521dda68bc5a909ce179a689c3f105ea10d2686c0d52829340606b942a91a31a344684cf78e460dca675c5b70bb9112e225822299d308949a9812499cb170c0c6822299c717748c8876c99bf1754215877699bb12542c34cdb8e064f0a66bc19f084e0dba668c403074e094c9c493b297530f641e686b505992896390874e93b716c410c49a1884a321a4bdc0b7041d14de29b87ba92eb171c3bb877308161ae49ce822492bf1c7c8e648d58856175407687770d8e4732468c0d5080e094c1d3912d05460f7c04580910676057c8e7489384a60a8a429c42b24c91ef61e3840d0f7a10d23f3c40d05de)) (q (ReplayFast.packedGroup 6 0x187a022c2cd0592011497054a58a9640329e4d4712792039aa4bc00702f54d568d89354a92b0cfc024833ca8e3004400380e6a68f09649a3540d8b92107c1114daf883e36ba9d2c47920714e2698e8434a6ff4d5401f833aa10701ec77f506f887243e48de4e1f9c3e2f5a715c40d08691dbe715876e9eaf420c83782bf1ead4d5619d910504d54cce38a8770835b06b40d48022a5f7105c72152d78b5a1f928bcc5ad22f148ae21591b29d23001c086469981561a62078ce9101e1474628085a4a3930fc421d51858fba38463e381cc9beb1bbc0a694389b23109c96b47ad8e0616bc8e4432da20a4ccc19d411f88525032078c0a1274a03c41968e110f0e047c08a8d9101da1ae48c2840f15a61eb46fa518583fe10143af842b060a4612882c33b0c8e0cfa743c6550ced36460508e110f0e48aa196cccf065a38440508787083a30b415380f90b8a4414384874d0d1a2fba196cccf083a047c6ac8e1101421e1c7438c2d294a10140ff89c9139a327456992fb0b62368c446843d065a057c0118d910d8637d41c0920723a2320a97dc2a71c221e1c65d91ef883a03e436185c5092a4dc28e8c42726fd38761828e1c9d0f2e7470880a1292e047c61680f5080a3a1c8e880b101724e2410c4e879d0e333a8e8c78726a9471e8e38e868897170c22551c982ea1f928e3c7e1079543862e291049e8302c489f4c0f91d21dc24e3c29b054601a48ad4997807a05ea3c3c2f305e2303a161d1c70585047e59f811f1c2230b4a4a93a505e60a9c3c3880321ee03c42078f41199e03e417482e30d7209c40768b9d138e087c21489969e83384461682a70f0e200ca104997830a51c23fdc06d03651e1e1fc87cd0ff608243c382c08fcf0a9c16047e58ace43ea3c3c14d25f515fe2df9149110208e6270857f0a85047e59f811f047227244e6870111a908e605094a5022a047c70880f9047202d43c389cd15a632741c08c830e021bec18292030e4610a48e447879e823dcc8e8800723dd08e67088c2c823f02847088c2d01f2333c05a83f903ee0c4485c841d0eb20a9c17887cd0fa61ed4870880310561ecc3ff883b05d20b8c11c811f05860b0435f86bb00ae18bc015824f0fca442413a83030fce265c3c354a581e23272a51c2a72843107407c94208363174c0d88232a823106c87b8803044a0ba42da9410a9434384474549f8d1a1b72a4ed1c70581526e2b78752a933108c1d0544fa89e0dcaa4bc41b083a2e7a222c4250889525661680b5167d524e363877486931b141a451f7819247dc01154918f9e10e2a47c0f902451f163e281d2a91b22fc459548b87e652260a9820ca90f43e4743432b87be0cac164548585e62f5aa41c15328714f3e201825f279d5206007802102f551f605b820aa8f71a043a9547989fe1c6c37d8ec8889713cc2255477a0060d4481254758ade157aa39c4871e3d51c6182836ea8db08bc03690fca023100c0b880db0425025e04b9463007a084a7fccff91ee20b8480854638076025aa2ec6830c3d200640081b2a8ab00ec04c544f8ce201bc140542f8a061692a14c32907d5505e182872306e1504635c869aa777019c0dc4e119c2232741d193baa79f00ec16353c9801606e2220c423088146162ea9184a77738449d2c0a119394e4e151829b00d2478283ac06920e94e461db8434a6ff06b49e4535b90321f0a9a0c72319bd4bd61d382712465466e361919aa5af1ca40d88372a46b062c1af51ed830a08ba8e4c3710d8a470a8dec5c92351466e07c82eaa23710341c084389c230bcc7085117831e1c541b05015835e08b2708ce111d230e9c5f74e119d22100c708830513922734963901504a61d7491982790df64f8430f82ab0591405680a8765240d38460788ad31c22320a748cccf022a3a4473c4e1f95160e045e44b01a3921bda44bc5d50856225a4e3cad3173a387c6414801860e050419d47ad8702320a354c3df06851a9e2ea80ed19be08bc87e86b90e12061407791168beb043c07c8f828a8f499c10443018d5217d435340f18f5a104c078840502ce151c61683f105ea4eec1d48801060a0cec12182a706021fec16048018f5a03c42a38c83185a0bd41f884130eb20a9c4008b9d03f23a1c07a937e900330b41538c83075210140b393bb05ea0fc408a9415223616241a68cc910021fec160824306760f5c8d9480191be104c2e0871527f5151e2a380f0869b15bc1a64547939a27242a38bee8ed30ee421a45478752059c20282530d1a0cec15193a507be0c1c0498023019244b21a6c1a103d90d2635592f481e32cfc91a8c2d05ea0ea43d68413054e03c418292d7060343dc4018e87173a335c13886c305c903c63d68413167e48d461682f507e607dc3ac8c8301e20c045ce93411d0e03d48de4301967e4e4c61682a705ea0ea41f983cd06020d24662816f8e0605bc1a04349985a0a9c59f82f507e607dc209875921721f343da90e110062204415883b0fce2c04077834906960d348cd82e519921da427984db0a8d0c0605a824310020b02078c413167e30b415380b505ea0ea41f981f71396271c3ac91ed16024e449ad87cd0fa64384401882b0f661ffc3f3830106060d24a1482c101e203cc172862f0d7e1aec301878d0056049a9c8c0b503ee2004160824306760be4973c82b25af1f3485c48019002) (q (ReplayFast.packedGroup 6 0x27d2acfc103273956761fb820ca123107c1135085a12212342459084a82f0e44a0b5233874e48ca6d1c1ff1b4556661f99598aa87105caa1444188021102932c15d24c94cb620e932c91f3101447c4d378b4e34da26bc03509ad0f961f280050d3a0f4c16642b780c60ada94cc06d253120ce20c88328a77107c29d52bd830a4af2168c06d05a144ce34291329a730fe469c559b867a149c19d559987f23042acbc56f22a105be1d4816e860f056c18355958b7616f42db8b9aab271044672521b81ea486a071c011000e038aac8c6730c3d55de0238470861f55dc7bc42ad855a0c3a848d08b09124242325c7010c9542c6707846e8c9709843254f17a1623c5aac7c5bb234556161f991a29e2f3c74ac28f2c9e2301d41164f0f9e2e3c3c2438f1091d34f74474558d87ae43f2ac5d1a1076956260a2817aab0f104c6dd40ab81560faa906c07b03a138761008e1c9a5f0fe46974e839d061a8a195c40304be4834195833aab070fcc10750b1ab0642c424490c0ab0b121c7905583891612348535419a626132a183c501060d4aaea0c92ab25e55606466846d231a19141a0557baaf611baabfc63b08e555f687c91c8948b28b41778a449c1f0134707432b88060caa671c5bb19c555ee2028171008e084aaa9d55320150a1633891df05090a6611d8298aaf302dc56c497388e2003430f48f791ee23ec178897291ef0bcc17788f696fb2df45ac8d7515bd4b6e0698022860f0c1c96d484b8c0a212aab0c3312ac155de805811b1df955d650c82f3179d39fe2018e7eaae70f343bd4ecf80863b3a14cc23d053143263da8d749e4742dc864848b1e454e2e201938aaae31904236556f807a3b3c04e556d87e60fc4581556b9ef23d1c08b8efcaad301ac01f809aaacf1f6411155658b7a1e5c1115563807e4a72707c403008e012c70755539e8e047477e4a119422554aab0c8cd066614ba75ac40503fe44c475a83eaaabf0b6416a8ffeaaa7554c5d3507b85b20b5483d4a1185e628425a4ca0305e62d224edc0d713b5557617782f31409556e013811d017d0d76206835caab335f41125557883625e2aaac40f23922d82aa9c2f1142d55462c5814a96870bbc5a1543f8b7a1044a1f554f87022852aa6c3f11455552e2db853e9c9f00447274a1185de2842aa4c5af1ab9551ea5992391c295516009800703010b6e20d81f905b5550e2e18193044d4b8637c92e08f9f35d43e791c8aa83025409c4b9f882610445cf53b7859a01249db553f8aea05b40f9553d872a028216dd0f7103220ac10f82db06b554ee17d950eaa7309e41504195805a0652a9bc64304dd3e3623c8f8ca37f051c1f5449ba37e126a3fdd1bf0ff5478e34c91e2a6970064185934a97932f245de837d17ad53a6a748c5ea7670e9c9d955358b5e14aaa99c0db2a630594109436b88564d04a1681b8828f0dac0a35467881a519a748c0091d211ba600480070215051e0a382418dd20902a97c2fb2783105c9e0550b8b8a03e4a85552d876207c2a95c27f1c9201cc0f4463f8c7e1c1aa90c5b102ca5482454c8a91a5554a638193a6a1cb069403281f0862b174c872431383ee0c4c18a82088e63101c398533388324cca674c0f519d1549e88393a8aa4b174c91254a785f6529a191c3ef0645548e02482c6aa43037410a551f833e07b244ad4651129521ea438434aa3b1c6c27f8558aa371c6c39293e0aa3351c4a2a55178ace1c1a8ddc66f237554563b8870905c9544ea8787daaa230a9c17891eeaa1f0a9c1fa87a6aa1b10049534e238d6a388a91ac2fb06fe48d2a85c6c3275154263028643138d153e308854eaa0f002400c817ea6d34da4721550586fa396aa81c2570595519e1be9466aa03095c14d545d8d125172a7fcdcf105553f61d894fb8d1a0a82a53c3f7294e52ca084c01b002a0422a7cc01900260432027c46b009d534e39094d2a9ef0dfc1af457d85d24dc4402857d0f4d53d620a937ca9e71f4c3d9948e902b20546c246eb8dd61404120506f883e41baa78c30d06e11dbe209876ea3b710649998715031e476aa77c52b0a5a1bfc23854ed8a5e16ca999c5c126654d4e1799352a9d71ed4a5954e986fa320aa73c7cf296553961c194911b09538e12a809305455386a4686a4a9bf08ec11e829aa9bb15bc394875285cb0f1c17c82e4a94f055ca5354db84aa037c16554d982fa054c7ce5137884644daa6bc3ff23ad53561858372a9a7159c91254d18846533e1ff8446a99b1c2442254cb831a0732a64c57503dd531e0ab8f38a97b0a6ca5e82a09b1b03dc6c6439388420e4c22154c58cca187a959c3cf06e506c621381b0862b0c5c18a92b305810c4e1fa8312a43b1084391921ca9871ae436a4e119c221f4266bc2a7081e0b8c3d3827105f2335aa60c40d1a2552fe1c980a086271f343e9882b0ffe0c4aa5ec03f28610b961b8827105c90c4e1e38313058152ee20c871523b634aaa27d459033e513c66b5411854e504227dc41f1c850f0631e826c85d70c3437c84fa85cf0bac1e082e6a9731ca40d3853328de51d2a33d467108952de12182ca8c7318e43835467a8ce10d2a5ac6ff0ea952ce1fb8157041952c620684389c2b105c70a54af89f24842a56c197048152ae3318734a5a3013496853c18326170c1af93c1044552a6032810ca94f205419152e18dfe) (ReplayFast.packedGroup 6 0x15c13a82d51a922be43348e6b25363af490f9257068e22bc42891cb0a6a0e9c6cd82951cf636947398d189cf739cc6904da5852a017c2cb83dd00da494c91d8da5022a46ccaa94da581023694739c7a90db939ae57c866b1d29352602b82d71cd622dc3cf92571a92366c1f383d50d9a4cdc16683a71a95352632487891a9139ae2f98e369a7b1d8c3af8d3c9c7b4cdc57b82cc9c6f366c14a8df29c432be43358ecb05ae395a6dfc7630ec21164a624cd983f607f466c82370f1936de0a081d9037136d63b185a107d2165c2c78e8d1cee11648dd4da5804e00a468e40878ff2021a6cdc05f29f5362e25484629ab738b4712917b1c6d350624693189a67154439a49f98c4e4cea3adc9770ced017e02f8de886ef189433b405f80be0a242cb83dd06ee08bc08789f886ef0a2409689f880bf017c23f805f090a11641498289052e1d8c3b0823b0ea2191c30f866b010b38bc72982d71d85017e144829300be0ddc0428d3315f2165c2ce875b1a7f1c942ac475b807e34cc98991b50a3e1d6a699cddd1447121c6f24085807e0f741f18d3306e2153404281dd236a06dc3ad8a23148f3a542438e7a9447165c1ee812d21f91d6e01f83e707aa0f8c324847124420cfc9d0826e810b291c69d8de51c5e39a47628a2300c61d6c0424d339a6637ba69dce9b090e39f2699c03f236a34cc7268e291d2a04b416a8d6e9a67291c3b0875f090e34ec57c87351c4a0d1c39c91ad1a661fe269dc7270cd2181401f91b5022a0f9c1ea83e30a9a1ce419f826f056234cc69d8e471ca225743c482cc9a77291c33b88b310220bdc69d84331c1534ee71082d71cdd34ce311862512ee3aec4ae8ed286ef0a5c6f9405f852e0ddc699805f1d4134ce1bb82971a6644241448e331cae21443af8063235a472c16b83471b1614d42b08eca80bf0a5c144829306ee395c69991091cd638cc02f8db71a760b5c7654d3b890a350202fc7630ebe017c16b864d0d923b2a1bbcd3310a2442414982890ec60f743af83e31ba234ec1b78d5b0caa0ddc69f8db29a8719bc1a2437785aa350c6d28d5706ee36fc1a891ad1b5a0b5c99e8dbc86ef1d7c1bb8dad23960b5c29a85611b79350e32a87630ebe34fe02f921f05ae39bc60a8e729a770a242f988b1109234ec32686551a7e291a69dcd331ba244243b0875f1a76356c13a83471b16350c33785570e69350e428910905ae09d41a387610ebe350c39a86691bf5350e3b1875f0a6a11ec6a14d8b852637546999109010a38126adc2891b9134fe1f183dd05120a4c242837108b200fc3b187610b1e167411d8af90c3e3894323825b1c7a35a46c5854d03aa05042a992a49a7734ec2428d3e9a8730547534d3f851237940318dc89a770a241498d3b1a7e37226a0c29325ca116414b87630ec208ec33593f70c3d34fe6ea83511c0934f633586c89a770a2414983e307ba0dc46384d33852e22bc2f98df2982b19a43644af98ec61d8411d84570c92187a523c6530caa38a2511cec112ba3ab24fccdc91ba20b546ad49778c4e1894745405d8d9e017427684e71a7901764bb84ed09ce03a476c84ed09ce01744fc80e91e9127e6032810d001215dc04c475b8c461fe226cc2bb236d017602e84ed09ce03a479f84ed09ce03a479982d51e79017693e84ed09ce03a479f86cf0d9a27e46998d3b14463cec329845101d208d43148679116222bc424916f10a21d6c57c82bb1a863cdc02e847b09aa1364523803908ca4c246b64a47948e3d9257ccc1515f2092c8db81f5092a0fdc01a93750959288e6998f611e6a3d4c15d80f9144534ee0348f45090e291c7ac804108e24b04322828d0ea934ce034803f0512026a523ca4700823d0a523c069013215cc2378f4293f301a49a4810f273649ba4bbc4ed09ce03a479f924309da139c07486cf0d9a1ae469984511a7634fc32989f902363d344bb8f3c93f3194c02c807901d2288c52389f9143212541fc829d119a366c2568f5b10d202fc3eb8029041125de3118db5115e0bc44288977239534fe27384ed0d9e34f60748f4a9a77122c7a54d3389da139c07486cf2bb63d14335927b08fa004400391971a66350469f8f630bca1522699c48d1a7617942b2846f1a6a34cc2a44d3b8b963d6469e8d3b08de11c428c95dd8c8a43eaaedc4ed09ce03a4525811b1e8a4cf4799524389da139c074915d1e8a139c27680e91e7e139c27686cd0d9e03a47a5848b0ca6114435c95db02363d343118679115e214460d82f112ef16fc33c88af12ee305457c875b092a4ea40fb886d0f6a21843dd947d095a13cc92155db8916292aaecc4010425575e330866d0539303e2e4841d231e1b0c3f08c0eabab054c7089488aba713ac35a86d8aba303dca1f55cf88560e82ae6c4250eed572e2e78423045d57260c591a906fe4612ae3c02d0c5a1192128c0350c660942ae2c3e107b60dba3f8c7f12359570e03792d2ab831cf482b55bf80ca026292bc02724ad56f602b8080a397197c8e555bb8e5231aaadcc42b045d56de2d493f8ab6b498c1b754e7a9ce10d2ad9c5cb276156c62c985e6ab5f16b429454978026525aad4c5a72b5156b610595aba286176aad4c5290b2617aaad3d2690bb50c562118314ab4b062c20b9564a1f7169c2b290faab47361491c8ce4a74f0c141c793a6ab43199423e49f5a8b6))))) (q (q (q (ReplayFast.packedGroup 6 0x26c04e83e70b420f541f18085027e021c75680a525a1021e2d083e7000200fc04d8085027e006404e83d507c608ec756925103ce021c9ea832d04cd021e000803f013a009c2d083e70136021409f8ead03ce49442418a470ec61d841ea83dd07c608ec05780872556441430f8eb11ca238b433082d71d6d04fe72c812d015d0216000803f013a026c013876307ce1d841ea83e30b3a08ec01180851d5a396409680872ade052c0ed819926fe4414166861f2a56257469d8ebf1ca635dc330907a810f00041f383d504ce09b432182cc810b120c928814a804f02146ee8027050e0004ab483e707aa021a052d2210605021e6a693a11199009e042827b010e3a0413d823b0c92009c7108e32810f021409f845900021d8c2d083e90b2e163c11d80871a9a19249688af9119a4c4c158802723760c44326866b094a141405282371d863b5c28e8ed50dbe1bdc4639109243e11fc6de423795f2193433b88cd094a00046a682b1116222bc45e9109248211dc11b859708b208ec2c787630b420fa432491bb22f64184760921f08fe36e2052cd5b1c761a3ca7088d6810f000473e80871d160294712914500ee498c1a3927b0a6a15447448e8d0c9e234a052c65500ae19dc457910904ea0d1c23f80a51b520d64746408788b211dc3b187610476191c3a380270c3e36d47308e250c9a021a09fc08508b211dc00087630b420fa41ea859707ba163c1f1823b0c42188c01391bb1ab604fc73e89771b6a1d1c1b88e611d1e110c723835108662f0a09fc00125a24c4c381813e850f021413d80011a1233fc9689313050e18943818d10850f08ec0428cff0c92165c22c858f0ec616841f491bb1a2a09ec68493130a0a2be4326800125a20c44683851d1a221b7c37b88c92585021622c87630ec208ec143848d05c2009c30f866b010a01c40358ce705a633d2042c287091a08ec1708027010a1d843b184590c3e19ac6878cf505ae33e2042c23b0ec21d8c22c861f0cd61934013800107ce16841f1859d007e55a404e826b010a120c92881e70296008c9ea80af025a49fc7168db11b2e399c29a87be860749440f3833e85c30a1c2468605068a4b7403b806b19ea339c69e82d385c2343a143cdf304f708ec31e8dbe814b1d843af866f1a65017e02a81c51a810006052915d00023792013c7630ec21164ac8400180be33bc00080a5051637ca000c48b0be60a1c05282d315f219c413d82791ba2122c32988af10a2306c29a88b70f3e01641ab802700520ce40c28333000206fc0dc830302824cdc6cb4333822a046c1998d271bde4cdc0ec8d9686730ce46a7865b1a410ce619c865b266e3af21abc083010206fc0e381c5022a047408d830306660ce699b8db08667393c0dc810d0282354a181cd1d22fa3482143c0a505a601341438e3f1cce4cdc57b8d312ab639b2169c48b00b2029414382d3060638fc7308e710666096412988d9005a22c445b88490f3e24fc04084a5022a047408d8d3123ca359a181c2d30916194c3ab8303005a0ce467089f9038e0d5a19cc627005a0ccc19c88bb005a122c3298757038e334c1abc8d9116222bc424885107f624fc60d84f30a1e12542df92e28667191c3b087070a0a236489d83fa86070b4c7458303037e071c0e28e7d1b1e36a4290916686070b4c745848b0ca60164181885710aa1e8445b80831af2185c0148d351d0a363c19c87a886070b4c745848b00b20c0c6d48e7d066634d42f988b70f3e020c0148d8f06720d5a199c48b253635e2181c65b1cfa1ce474642d39bba029414382d30916194c02c802d07f624fc283924f115e22dc428879f183635046ea80a5050e0a2c0e28cd5092a16fc3778757106a1e4489287090e990b4e312848b247d06260249316814b372402f8cef014a442445787f3109238dc6cd82d31d5a0c0c0c487610666191c38385051cfa0fee313848d24790c0e743862322f63b02169c0a5221222bc71b86551b361d1c169813f0ced0b4e6cd8747014a44244578e37031319543ad40a59c6e366c052848d09160e9c0c442379ca20b5416b823683130b4c72381891ca10b4e16a82d7046e062473b8d3d1d1106260c48d4a846f3adc74a933d1ae5062602683e707aa38f209fc6230c4a3b4c8bd8eba814b38dc6cd80a5031204fc4514189805a1192052ce371a32352409f80a51bf904fe02b8d9b1c6e34646e888b70f3e495c457885105ae0b5432a8275068e3a246b58d35014e04fc90f8da900da34f473b91cb021a14d408a923b010200a46c7413f9d121d8c3af8c151d19029602b8d9b1c6e34646e88d49116e1e7c92b88b1109222f445a897705a60b5432a8275082a08dc1bd8757089e00b449f923d1ad2141c6a095bd19b20bcc17880a50cba0c0c36f86f10d4604fc24c878b03121e8c268413f8f4a12bc1e5886907f61f5c10540a59b3638dc68c8dd11a9222dc3cf802d1162212402b8d4112ee48f42838d69127e113c92b88c905a60b5432a8275046e0dec2ff84970f4a208437a82fb0f92487c0e687c3014a04fc3c547c99c6e366c6e8837b0caa015c13a8415116e1e7c6a0802d2b7a0bec17983dd246a0d7c0c2818f075a2e0c9a28c988f4b1f243d281cd03121e2a6a4c9772669119631387610666191c383850508ca44ec99a4d199ba20b5c6a48eb71c6e17cc71b8d9b0caa) (ReplayFast.packedGroup 6 0x117439c870319be34744a2892919fe243222ec45b135624e42638bb9121e16e42ed889b113a45243da90db029a117468e89c31366256423c8495127a03b2263c4c70aea1e8a263c60b138626f44d585b708f213cc2ed889b21ee220429f870919be131a22dcd1508b6182e2b7860a88b7233c22d864290cb176c43288a08c87116422b89c3135611e432190269a2b2ee468a4d318baa0dacadc4d158042005c68a811f03723474adc89589a3b16f468e4d158baa34544874d2188f2137268ec923121e270c68cccfd2b2534564ac85b50bb6226c87b89232b26270a4b4d1a10871259e864889c9283250467649638bb6450ca4449618f6a522249ec6b909b924ae215942c921f267c212942d2746452c495839707460eb449e874119be243a49ec64f12cd24ae050899e921f24f44958963121e25a420b95a312c1344667e918e9a1f007443f4d0981f24ea2683c1552b9133fe2ed91431b0933f63ec85da99f31004925453188520e5c39192b32731117622b845d0b5a14c21b4c4290baa08bc66f8369014133de20d95a299eb1cfc36e4ce9831e5752673c3fd084a503a670c151039933668c784952b3d335620d8ce888874bac2214cd3884e067c97949f98e0615d470948cf82d215d44fc487f8baa233a287d4b310fe143a60ac4611f3d2ee6a16842b08b2008400b845d229a174439081b30ac52be61778af1854e040c757445b88b6115c2d884eb01ae1322541d239296522d61fe88b4948f171c0fc84f31c32564a511c5b101ae086a4fcc45708ba54d2463c3fd118d25de215945092bb16c4a0f492f860a10a467b48d78f6a4d42469c4891e01233e2158e5e918f0c141c5833e916b108ca07400388b24114001848720bd228e1d38253068122168a185e08fe34ea48a487cc8f9310a4a0b47bf82a656b23d2c49528bd14ee24a853a8f47193c4d5475b8e0e1d52257c4af211d1d5e2e5855a87570eac05046f588464cba378c43320111a8e80b8433200d19862e7865d8b5617aa327c96f0d1a193a0fac2bb03e9196e2c4843c8c9f115c815864f090e4142327c4592071134626890888c9b49a428644d98c5a00e415d8e8309b1190e4de84611365182e2e8860a8c7b40ac81c84891dfd18be2b792108c47270c4918021002e25640da818d1f25131e8c78958889b16a4263405b83fe24ba001c459208a188c2268017001e122482790571e1257043a1874920da41ac81286310dbe18bc36786d101360274241906720c604b40df8fd11f06016c1a9853d000518be812829705223fdc8019477007246b488592f68c47115c81a4621891a51ca30bc30508064f5a305c45908ba33f22ffc0b726dd17ce3e8887b0a191546215852d87fa111a290c7d719b9134e3af85cd224d1346244908e88cf1424233426b891a189c13544afa12e14f47ea44998da20b2a24bc15502a22bc2232cbb915d6054c541445f80d2233a224c055089109d68848851252a09d2224c02b038a020a1f4c5cf0bd50e868068eff02363dea1b7d0851e1d00ce316803286af18bc26c434f8aea14ba19cc5a70bd10ccea468300865b5284996430380ce3b1a019c0331b150b861b28e4885a7481c5ec426b916222bc45b884910a21e7c13542878bb6226c13dd1492a1509ae329802d247a017c60d846309e616fc11bc4951109009e02c8029038e020a000c02700022f92119c4d3105d02960969562810f01249804085892a4aba013c087004e00049689313014a48dc6f74027810a009c09fcde519de12246ee40a587aa163c1f1859d0e063a8c29640879be6009c0428de5091633ba042c02700020f9c1ea803f010a021c1e0826725a209b432180a51d42291c69d813f013e04bc166413f80d2019c6d68e2900ca35bc2cb83dd07c602240f3813f1cc90296000808725a200fc1e0808500ca01a46ee84871cae35ec16a8e32810f02140138087014a291c00b87630ec208ec758863d0d02187a052c08500d2021c22f80011a9a2334119809f046e01940528d72846f38bc0f3826a814b08dc0008085010e353457c88cd0466027c22f83dd00ca01a42cb806707c636c426d8eb70cc237cc09f80a4846f009c0438e9484670f9c1ea93a0810f009c00083e707aa021c04f812f1bca08cc2438ddd1a9a25741664233804e02140328069002e37943b18761047608cc7198d610c7a187c33084db1c7508ce3b18761047608cc6bd8d650c7a187c33082d71b0108ce6f287630ec208ec6f9863d0c3e198426d8dfa810f02140328069004e021c6b78e2905aa393209fc23306f60d3c1b78a1501ee2d1a043c085037e0c440338069010e121c052837b04d608dc1ea83e31b6604fc6d4426b87aa0f8c7178e25027f078c09f4237869e1fc2052c3d507c602940f381e31cc204fe910833e814b009c2c7859d1a7639a498984491bb1021e04280650b2e019c0348027000216740438df30cc619842b183a9014a397426d8d64814b02946de84db1aad029609f8d611ace02946c1413f827e0b6471d413f89b639bc76b80a58a7a4af2043c3dd010a022400b80010ec61d8411d861f0c7a098472b83a11421021601f802700020f9c1ea809d010a115c305826b04da021c72c82cd014a34ec3688ebe814b02741ea83e306061d0c6f98a2308ae3772043c3d507c63ab452383030e863ac2042c001007e)) (q (ReplayFast.packedGroup 6 0x340bc8615120626e430e8e67137d18f6750800d003e4eb42b8817f12ba18764d789871d42247c306800d08ea26e40aa8f9f08c2269a30ac60d001a3a8430a857108e6007c0bf861d0e0e045400a8099134e18f403d891e8c7b08ec77c8edd23fe3c1428489848c2b045400680150132186c30a860d0c3a17bc2738e8f12e618f44b2823d04761a3414e4ea389b63dd2750c96b1d370ec47444dfb876237ea14cc3b1012a0a6274ac71527813a3e30a801522c53a3638a8e729d03026414e45e78b4e15c42f349bf923e24d44c3860d0c3a141438394b30f9a43dc4cd89552b2626fc2b58e8d0e523a043a74e8d92aa44e44c84e0d8b8606347064e8ba072415429e8fc88a673f4c83841a7834e14ca744c68d29bd35163d38d449d0f0fdca724e858ba2534a741c2f329cd3a061cd896a9cff458c2af4e7d802a006c086411185e2044273dc2bd1fe20ae480742bd857e0af47f34e77923e261c1c1899a9ce70beca7b4e7186fa529a737c0b9016e2c12736ce6d1dde3f5c0e38f949cdb39b476f81c51f5d39b60e181c11e310396008800701c935f66be82229cd727e4466816e9cd316f467f4e3f8022001c71f4e678b9e13a23e7c40f05de1f3a72ec41105e643c490d47f18fe225ea72bc5bf08f2138a729cfed0f99390e9c28e429ca30634ab24e4d85e6523a724c2ef086d391e2bb8dd89c7f173c38b8107045938f6a2384fa9c7701ec0e9453b83f214ea001c105000538de87e946d1a591cbe28081ab0ab91cae397872b0c3d38ce9dd800b236938be05a82c3217138b63be8d3c9bcb1df46f24e29875207b2712c4790a8138862e695cc8c9f193c41c4e198ba21dca709c5cf21be000c1174a478eb2291a706c411230a088a6fec4791fc137ee04a81f29bdf567c8c74de58826338a6ecc5ab27f1143e0ab850e8897063422542e7a8120b9a4bec31712f9375639481a728e9373605380430005372687e8dbf879a086268dc7231a3514e602985389b7b01c48b24db98e46461a6dac75f085644aa6d9c4f30b6e1502274c5a909d217b2470d3790ae223826d8c1990346125a6d6c5bd2ace176a6d4c12b23c9000e00190fe862b000c18a4973800625ca6d2c0031cfd366e001953e9b2f000c75a4d8b80063b3a6c1c00322e5360600192e0835b000c0d6471780061c5a6bdc0032a3535e600191f691ab000c46a472d80061cb2696c0031a59257e001895e9a47000c6914bfb80062fea1b1c00306c5234600188d09aef000c9f04d73800638326b7c00328c105b6001816c9ad7000ca354d67800645526b2c00327a935860018dcc85a3000c1684d5b800644ca6abc003239d354e00191c28c3f000c30f40238006008a221c3fd0885353e8b1860f094534562e887210ee51946096929c86ef19441bb4cf1a60e118a5aec51f03b245fa553c04108dd1e3e0a081d5007a1e3a550c84314e70df4a5849cd80060a64a2e49c3870241ba4d5c03d00ce05040dc91c102fd2696034829124a125f60e18aa114e6064c5534959aa1e20ea494c6552589246632992b690c718b401c82bb25a91e8e09794548c8700f403381d50131184e1c189288a5313e42b285288417054c105460b87be0f4419d44978006031c96d44658006033c88c445b9f823bdc0e08f9c8467125c232413f80164852085d4b316b9016e0a690da80434cb487a918e803b08d431a803927c5005e17a91c88007000c22d400f90f6218a002c5c10eb213cc2ec889b11be22043b6876b0a7e0f0c119400393862564001800512fa2732002c643002e003c002858f0b2e026409f89aa800b1e8c3218017001e001401085e51356026430540058f46190c00b801d0bc6173c08580048043190c89381ff0c26345409f8021134a016c67889189a93104c69d4d41a546227269ec3ef070610e269dc6c31b7534d62dd89458bb2248e44d864f91be4cb2321c64308b7273422d8959128a000e00189aa8c8726ac327856b0ae2190c9f285e31246005c007868d013a182a321c5a90c8505ee2e68772800b00140bd4d338b1e165c2f64d3181de34c249ec421127934c6aaf8ff89a3b03541634bb987f2522249ec38b25e51dd620f8ce48c330eb49f94613802e003c04c445983f21d6420f91c688af10943ba417b82f6412c26d8f7882f7116481b413f88b2115c09f893d224d00863d18021001e15dc2b8817a89a71d24050444d884e08ba002cbb90c322734273844d0b521a7400284d30c2534562b887a29a1f497c8924bb98c3227343d1856b0ae2190a4e9c5c72a4e463a4e1c5770f4526f604a94fc93671df4ac3499f9cb6564a4bec45b128925be4428d8492b347744b7461988b6184e30c86130d9125461ff9136928b274c3be899e9283103c21d493d88b2115c4a0493980020f9c1ea82c89253564c87c897c9247116422b9029206e121c824490f831603d47b4490dab5652ca001c457000640d2480c4252835233e2458f1a8c17116422b90372052122477e44c781ee3e3222dc90f08b6345430589010b72233c263490188b6343a467c45b002e007408589591356116423c81031eed021627980848c4703e41798f70898f24044a8845d81ee104467e822488b7131c01080171a62116c49c84c71246116c2638bb908ba520431147c5a912054c3e24623937a054c311445d898e2ee422d85b90f46) (q (ReplayFast.packedGroup 6 0x53e3a2906880fb41340a78f8100fa0a0a0a7c0bf1e0e00a4819806f11ba4b4c80990651fea413497c86d12086418424480590cb207d48dc847a817f269482a402b852e02fa014c0290056417491b9054821b012c94740c19f9e37347c0402ba0aa00a4293906900561894025851f231a4c4c9e59013094a3fd483082bb0632092c3f4916f117e22c4a3f86a4817f400c7fa402b805200ac7fa93130a3e4152015d0230052149c8348625009602fc060900320020a348098f070056415428f918d27961294830835705761fa48b788bf11621a942fc8678818302fc028828d01823c1a05fc0bf1e0e400c8008be50183122c14140bf8052075c028d003200100a60149012809b457480040298052053c7fa804d01823e04028905d1f5241549109069209a19440968293051246d481190010fea3f3a055c10d045202aa014c0c11f023c1c12480292086197c80040299e0e4134028905d1f5200a40a78ff522f6418405f811d07110926028905d1f5200a40a78ff5049241841b29043017e04748268389a66e3d3a1b2c0c11a163e0214acff920c909260a78ff522f641320a7c0c11f02014482e8fa9006a053c14a9061049222c48b79327111e3d3c1588047098a36a482642499e0e41741b2824920850d960688d0b20010a5678380d12002417401a835722de22c41248d0b208509262458918829f0344800905d049245bc4588d0b029e410a124d327111e0d5c7a782b120c2131490c40c184923fd406890011f5200d4060906106ae45bc458805120ba0a0c0a7c6290ca619da060c2491fea0344800805120ba3ea416c90650cda18a432084c31e9e04640519327057203043f684a50f3e11c400380410502456c78382a3029e0d947e74283a2ba410a124cfa9049200a4141424984920a0e7838283051201a4a37829505010926028824920b90a56821866d00c5092616a9001023623348ae9043017e418425c904c80a301447c090130492410c97f828385aa4002124c0511f02413403ec6cf00c7136c83240519f52018c0328f072026014482a922d20d201f47eb40639f5209247fa92d3200245ac821806320aa4c4c28e906920260a0c14b82951e0e408c03ec02906364134803930d1e9e047403e879d10520e24836428384923fd482a9013009a4a143a4906d013a408c0508f07200e10cc54342499f52400c8009013209a4c3497c8f4f2086415415c80350dc23c1c08e805905060a3c811900704910a0e3708f070cce0a0c3a18749068e41a481190070f71403e6799022a00f071c82a92371f51400e06890128cbf4cf432f4ff98d9a4132068c0d120860b5c16a9065267a3e027f8d2f920853fb697c8f809faf1d248114cf38e92415232fc2d720c909d68b792f70e8641a2068d04d04ea034215bc3570da2418213ac2d70d9e4192068d05d01a2197c8268cf304e9034682e824304e2122c2438f07209a40cc82a8fd7008203440328fd484eb417412182711e9e09d424584871e0e40cc82a8fd7007612ec06880e528e24ca42d784070a3e10f213acf4f0c52197c0318dff1c063f9c783802b1fda0b547c0812b014e04340368fcf04ea0adc0414fed8c5248c27f3d1e71fa93f5e0968fd585aa3e023c7cfa90f1e22c27e9c71d061a0dca7cac68729693e3605484b3232d3dfe27385ee9b7f08b411585891b7d12de2388473096e12c428985a49edf002c00381b89ecb00fc9774bf18efa2afa5e0cbc115ea2fc45f68a8f1d833b046c24f6385963d8696884ca9d9b1b1c9014de18aea480c1ce87230d8a1b1c6c0874e9b6b17546da461387de184a233c03708cd24be2de8de0834f0e740d34303807a0c0a397c5d30e5d14a62d3852888bf0e4449741d7851a117a0c4c1d70311094618e82509c63172484846af8d5e38c266bc2ef19ad1a9e20a86a686270fe41894d7981b635e21dfd46d1d990b961df82e48f7b0edc3de4f5b84064d2a7acce4f279120ce2e08832865705ac1954f53aae242c27a6c3ef28cd18de31b95089e9716fc9304f45883a466a7a1c41d21c100c6018934e99b715d466d4f3d9ab255ea79dc3a92a513cde1ce94dc9e670e949a34ea7872e48724c5c89b21ee36324b4c30d0dd922e6212942c800722e4001929e929346cca15491592d21772487cfed113523ee06c938e836723ec48a8015003e10a4753898b0366042448789489a3b101c68e4615874e1852060c031018246da698cd311ff23dfc16b8f6e9e370b5c832921f20b13c3e20895051c293b663778e709daf0df417d83229d8b0bcc7624ed585e203e44524ecf88263b3a769c3f712f53b3e3be958e9d97140c9b54ec78a26469a762d385134d3b0e1ce94b89d831ed444e8cea9cf70d0c3a3833a9cef47b40e649718b9e08ba30ece9b0c390af673d82bd1e99187630e83a71d11187630e89711cee25fc4c390250736264420782fb296220e417782a71b9653fa15ec2bd1e760aec79f4ebf8b7a46a275ec2ef08693a9e1008ea69d770fcca48948a9d6f1f346ba4eb5830a1502758c2ef1a7125c61f783f112e13abe3a08cde9d5b1df44e74ea78ebe10ac8984e8f908221cc21f49bf875a3a224dcc6c3135f040ca0949a78b7a486a4c2c8e326591f563ea937a92e7054448f496589d604ea31ec4f30a1d185630a861da3ba25aa30ac615120618f49ef801f1d42) (ReplayFast.packedGroup 6 0x9460068d8a849b00346c14249801a36020d6c00d035908fe0068716847b00346bd423b801a35e211bc00d11a907d6006872c83af003469641b3801a257a0cac00d1a4506460068d7682f300346b9416d801a09320a7c00d1add046e006816c822700346b54109801a359a068c00d1ac9030600682d0817f00346ad40b3801a187a011c00d004501861098215079a01362c4822e803f1b0c578401b89da04e200ac3ef1d9d003611f801f0476003468e80b3003625ac4df8299002a018491740158bae013430e899a801b25ac11e800d002a08ec74d868d1d0102ce4b580b31391018e36882c880373a844b5801f017e018c00d868d047e08ec68e861b0c1a08f400a829d0f4613ac35b897f04760af200dcea112d6007c05f80c1047e08ec0318d1d0c36183400a801b0dba044c09b80d70d6d0306346896a80c726fc03188f702123dc4060810311e5030607a895480c726fc3af840700c625540d980c105e6240a060c10902063dc205fc96b137e3a2430a83b1074e0e6c026899b139e26444aa8987123e0fbc4e1401f926a25ac750800d003e3a241d38179130e25cc11d896b047a1a3414e8f9b1f2e3e647d386290caa19dc458916f264e0b5479c8f67025239f2059c6151d1102ae20289da8107076486a408187de3c3a03fc0bd239a35d203ec5cb0ad6345a031c1ff080e44c2026c04d1391018600a801f06d5017e2e78e5e80b3469c2d240578b9e014e27385ec80a313e42b2855c809b3ab44cd40379b0200da01cccbf12f62d0201bc5af1ace1f92019c77d14b500b636d86930db900a6150803f0535009e013905d005240cc0168487208600cc31387f9004e41740149033005a12347838487208600dc7fa901324fa415401c85531f9e3c6c800828928dd00e6013905d005240cc016848d1e0e121c93f9042806f404c013905d005240cc016848d1e0e121c821927d20ca0344800867305b20d147c040318cb608ba016c037202622dc3cf8039208600a481980311e0e00b429c8f81267a0d14832867305ae400201cc039005240cc0188f07005a009c82e86271bfe380c32988bb11b222c4457884910a20fec49f8c1b092a16fc27988350f2244940c78be5073631c201cd02300623c1c0149033004e417401b88b70f3e017c7e78e031bfe09ac821847f20a900de0149033004e417431391f50cf6410c019c02720ba19540264031a0aa00c48008069006e49447d490130066410c013905d005240cc46c88b1109235a4834874720464cfc8364037a026009c82e80332086194c0189001005240cc144828d1fea408c01b88d925921e3a01bc2891fea3f3c030802720ba194c014903310c600e43138dff1c06236445888af109245bc4288d6d0b464c9c23d849509e616fc6784033809a00c6018906120260b5c14a4031805240cc013905d0caa189c33c88b1109200cc7a78fe7202500ae0ee8e32804f009c01b9054804f009c78380310056400201bc0271e0e00dc7fa803f00a2410c03586652b2e0272028c0271e0e00dc7fa803f209a1b3c3288062804f403c018900100ae00a4819802d1bfe380c01b8ff500a2009c3f987f710921e7c42a808320aa06fc0e381c51f523f3c0a088ab0fde410c83491cb0c6216fc231923d092a141c6874051805240cc01890010912014482140278062400402b8029206600b40138847109e21443d08083010241540df81c5022a01647e788ab2086472c29a9298804f009c82180312002014697c8fd52025009e01b8ff50062400402b8029206600b47008e05112246b47e7834700a2215c3d080270106020482a8fa9037e045402481410fde41a4318923d0a0a05fc194833700a601667c0811b2025014e03680ab0ff5014601890011122472c02890610d96419416b901280a316fc0149033005a37fc701862d2b8e118c2798236806f0144018c029206600dc148828b051e3c1c7fa9013204600b401884892086415445592f91f9e3e040e2878504ea1e6a018c0531f5200a4819803705163fd431a82911e0e0a3c8119013047a01f4821805900623d3c059879b22de01fc82640b3805240cc01685390892030203fc029206600dc1458ff520260a44783802d056d01f601b828b1fea01f43cd916f03ae413203ec029206600dc1488f07005a404c29c8fec80a700a4819803705223c1c016828f2046404c1458ff5038e06443f6879f0f0a3e047f880278912009a01bd01300a63fd401b80b31e0e00a4819807d1f52046c7c092f92086122402c819505be053c8114053806e02cc78390130236570c7c04037817e02cc7838029206601f47d48037202601fc7c08053109e1e843c24053a02602cc783807f1f02014c05f807d1f5200a481990550e8641a46b48dc709123fd4821807725a501fe05f80b31e0e00a4819807d1f5200dc3338ea525f20d1c821848900b201fc3ce8829017e33cc811838720d902fe0598f0700fa3ea40e381c1204645c47e740b380fa3ea496c8ff5017e3d3c0fa8f81209a1b448309013057e00a481984a9006e02cc3d590550fda1d0c128906883eb02fc7a7802920664b647fa863500fa3ea446e901320ca41343689061095249544609055109a1d0c2339068817f01a472c904c80c7018c7c0407d817e3c1c014903300fa14d4931904309122f920ebc02920661b4480981f520c1)))) (q (q (ReplayFast.packedGroup 6 0x572c4a388c7128519ee3d085c10eb2159432d81f708ce1f6c32f87cd00ae107c672867b122e3854a59898d280a260a33dc65b083e1e842e087590aca07dc23387db19ca197c43b8859040e015c227845508a2123c3cd860d0a1a01e40c281930e1205343ce83af03d1196e3d085c10eb21ec433d879f043a196c3dcc4e727d91e7e496805708a6249c3dc8d55110e03bc3c98f4a8cf71ec42d487a10b82015c2b2844f08aa543494593fd029a1fa44a588f50f3e1434485867b10f91fa602b87b10b524a2c0a687a10aca113c22a81f90cbe1e3a3d8c7b10f411ee602b845508a2249c75a95ca8f63015c2278453136224dc9b0950d0162255c25681f90cbe217a3d5c2a726e11e8e49b940713251e8632889c08f3f015c2b2844f08aa11449458401029a4ad428688771102197c29f81f90e2a251a32dc927121207e432d479d80ae1594484891302ae24f448846598d721c2432c46e1830a1ade07787988cbf115422987590b8220ba2b2c56513764e1c4e8465b831a189a32cc45508a2114c2df84dd28a614fa306c45508a21b822b2c0570aca18342e7950d26f224c2306c79d0aca1adc22a84510c1a25344938d59080235444a193991216251c0c784191d1a45042a0460d8c1a4fb432c85ab080235449cc865b134519662b286b70eb21144229865909be03dc32f465983f2119c436460d8aca183432c9435126119663ce85650cb2107c35b84010bde4e642b88507131e1e4438a88e527f51966a1a891a8c1b107c30686588f3b15943288933136e54342b8894f083e18349d688fe8d6f19442e085c9126654344a745658aca4e8c02b456580ae07dc3ac86510d6e26dc48d85c10aca2534ae581850c4d15962e0841f0aca339235bc57126f2173c4ab86b7083e1caa3cdc7590b82189a328c56b0ca1003e256800f0a191946328805780ae26723c7c8770a1919462e5865d0ca21ade32c85ee8cbf13b4478465989da2412328c8b90d6e113c22981150ca235546a380ef26e6197c05b84ad10d21edc3eb812128fa1964490465f822a113c228892d121201ec32f465193a21d642e2878f0ca2249a3c7c44f08aa114c0fb80b70bf11e1624e80b28cb3196403d88f102a623f232cc92d02a6268a328c41f0c19189e22a84510c4d13a6082810912b901462e580508307064c70a81830a81017e2d584ed01ae2574a1e84e880af017c4d885a900ae19442b586510aee1962328c7851efe19423c2c05f0d6f172c68b89b08cf7217433d4651889e114481c902b0bff11f48b28605000e11c202fc6b70ca224ac328805f1bb217fa396c4710a5117fe02f85fe8e2f01d48b146b780be1c5c35b85ffa75a17fa35bc65100be3762329c47d272e1ada2ffc40f0ca617fc30689268ca7103c32988f48e2f194402f8cdf0cc21c249cb93ad0e2e115422884530e5a23c42df81f70a7e3a6492f472d88a20bcc847471791fe17fc49946518ca2017c39685ef09da1c5c483472d80be104c2f784ed120a1cae30689568e2f256c208860c8ca3173c32885a700be17aa328c65100be4eb433089050bfe24da32fceff2056197c81c4665a422156c39283448ca32744209805f0ca225349d688fd0c1b03dc306465193a21d6402f845508a6199432881f90b921eec3ed93ad09f62412328c9270ca217fc9ec88f48ccb255c4e88759089e115422981f90b9220bc43b850d029a017c252844f21aa4ca4815405f80be19944e8462d85de103c32a405f8aee017c2b8862c8dc3119c9954651924e1944485405f8ad615dc2e6811f00be196235bc6c702f51a9691783bf1c9e465a02fd3e9085648bc727805e8cf7113c228807b091d196649089c10cb2255a33cd2e30a19199633285770ae219e44ab862d120a13b430a46798ae215ac2bb8759094a113c22a845108a619e44d489210c5a27044c0807b0b821de4247932910b2375c417467981720bd449089a900f6113c2288127091e216c3d846658aee15ac49086591381197e020806b0131196e229898f0206379c9c089b68cb3170c28381832b2519561f9838324ce3612329c1030c1918b649b89bb0c5a2482328c62d129918d60c78f4c8c6316ac203877905be10f2316c44f08aa17ce0a985f3291518a61828d908c4f119c44185408c3f21e4286461d92b6543449d461b8b52015a30ac5cf0b5617b22ffc44f08a617fc99c460d88a2114c2e39161044917e698284ac8b4707e422a84530b0e1f8c11145658fba1e442834539a6c620c2291c1530a1914762e1850711161f8c0fc8467078a3392283c45508a206342a044c58ba64ec212bc2570d120a8a261c0f9081e16e48d1843f07724ffc44d44b981e22962254c4130eb20a9c1f88d44892f450c769447b84a64e4a233c45308aa1eea104d4910411119614592a1015d118e0ac828a8893173c1fdc1ad045d0fa625c95708713067ca2c81e9020a041c08d438785e6468a1b2c3f11d9d0ca6291832886af101c10c43478aee0fa2194ce391c3206da18cc319065229940ab8ac2865305440aa8b2a86332c2455281531895093e18e8b01049d04a60949462814b0a5c052403785123d92006c00d006d0c560068de08007003400142df801a3732168c00d1c7d0ade0068db0853300343954295801a384a147c00d1c6d0a2e00684648507003424b4275801a0c52135c00d1b35) (q (ReplayFast.packedGroup 6 0x1b143578d4c801f003c4e848518e4a1c6c05947b18fee43f2065d5210196037411f87b0909b101c06a821a89cb441c2724211842205cc32682df03ae01c42624835835a08aa3f6c7092b99037606580dd00451e8e10b83cd28a1000e2158002857f085ca1583cf079a033c06182be8dc3257406b85b12a420564370467b82ce0c1ca0a828b034a02240f545a38b46515c33cc16502b21fda326c5d309f216bc0ff822d21fa37240a783dd24b9183620393ae8b470684a28945700c20f5c1e68107087a5544145404d809a270449b860d106a197c2dd87590cf2255c41a841f0c9a248432f85bb0eb2168c0c587a28cf3113c2e98423109a19ec37a822f029a26ec16f8679227e46346eb460d8c9a20d432f85bb0eb22674490877d0c1a1fb4313895713120dec1c086291325213e22784550a19193632693a31339193641a865f0efa16ec3ac8937009a2704326860d0c4e255c1bd834c8c9b1df42dd814d02d226ec22784550c9a1772426c5d3089e114437a84232bb2029c1178275008e40ac2a99026906b01344e88835108d212622a845303f216f49584847938220de45c899c906b2704007c721001e272c22884531a2a337c20786b912ae16e408184e5220e0892418c2f309851cae0d0856f02ce38a232dc5010356057c94343c38d8e345202bc5b909bd013649b805707860134007844f08aa24144d889cb0b6e196c0a681691376569c286465b801e272c2db844f08a6196c2ed889d10c212b405c8981080e084a32dc00f139616dc22784530cb5013602b804d02d2085ca1583cf079a033c06182bf001e272c4ab85b70306264c1ce81a30d6e07a20d1c19903460a2a35bc09512d90afe93287f7047e08aa026c05707860afc007844f08aa1144026814d02ca05644ab89cb13761fdc3fc850d253e264c43b89d111021c54aa546518fee36fa026c9bb001e272c227804d12ae26c44ce86b70162033c061823f245e27443f786508d6f11442298215042601842c483cd030a1adc87e4651a35e20dc996404dabb2033c0618957047e013215fc3c300ae170c0fc844f057e260420380d5042626ec0a681650ca219e215fc3c30cbe170c68185c303f21154229882f0e56113c6ed8d25264a3714ab882bf1bed1cae22780cf0ca311bc6ed43c380ae003c2d886511a024ff406b911d04322574a9083cf079a272c39583c28dc308641e687f7045637240ce86e1047d1fde08387f68ff351643cf87f7820a008a1e1c5b7029a113c22a845112ae26ec4ce80030a1a27443f788770eb20f0c44087090e2a15044c98185073a0dca395c5b7029a14d4227845103f226ec33c8ddb1bc637b40c18b5d03ca56d44c9465180ae1fdc10e86511aa224144ce84110e551fde3288d510cbe255c4ce95212856032c11f922f13a21fbc69a47f382d2085ca9087f28ca3197c2db87f712ae26ec48292b921ce26244c083f50ca2264c3fc899d05ea10341be91a329821fbc411c8390856200c40c86a68ff354842d8844f08aa1144229928b227a0534065850d047e21dc944914901de137a328c45108a6516407786508fef197c3fb89048307115422881828fef07e42db87f7078a176c98a889a8fef16dc22a84530f7622742ed47f585ea104498e91c88fe750ac1e780cb24ca08fc01183cd0aea1ec6990822a8cf3113c22a84530cf1015e02b89208f43114422984dd10d6176a232c79f084e16bc11590fd0352165414584650f391e7e083944c8c1b115422981f925610f0e2db845508a2552c30687910786509202bc057126d189e22a84530bba1ec444d83bd077620ba02bc65f0c4e015c3d0899d137606340c2879f12ae48bc3f7479f8b6e1fb43cf47ef8efa27423f6c3ef07061ec622a8453122a0f0c1e292b08f4306343d846278cbe189c49b87a10f6354344ab47a18f42015c32f89370c4e1ec23f4c7bd06bd1ec622884550b6e15044458823133a1df44dd895713a235642ea811f19be2624a6689928f43197c22884550b6e15043c8889f0bb91e7e6ac89888c4f114422a85b70a82222c3f181f904460f14313479d8212484a3cdc41f11161f8c67246e18b2a1192274c10709d119ee2008423051d015e02b865f801e272a283c0412795015e02b8506809b108c026928a8cb702c443284ac80af015c2e0844f08aa11442ed889b113a229c440865f10f2210c2a083c3077614340e1899d0cb31df421c405780ae543449b405780ae255a283c0570a0d19462ed886b09bd187693c84e48acb1214822450793a2141c4ab451d830a48ba283c00f1396113c22a845119be1c24aa5888310f214340a68155131208dc9d9896c80af115422981f90b860634283888b0f221f8c11183c51069003e02b86510cb6147400789c5126619ec71084250dc1003e28e865b00ae159422884530cb226b449d861d0b564d8494584010162053400789b513b6241c07b8de70f3226540c692b51249003e227845508a6003a32cc65900ad1b863a094008cf7147432d8651138a3764499451d8ca2270432d867b13a2170c2b28057089e11542288e210e1214fc44188790a3a2484286941d02ae262233dc65b00ae19ec02b856508a2114c6aa86e12b9519ee4ad8659a33e1964710465b80ae159422784550eb21e842e0865b03ee197c43b867b0f361834286850b030a1c540a681570dde) (ReplayFast.packedGroup 6 0x44452b8c990c4e333413d8b9909f61f6c3ef87b50f661e3459d9339196e139c35a85771a2e4bb40588e4c8f1b1de4058948e84f733342e785771a2e198465b8b3b267209ec3e6408381063762313c7830c4e2cec3c688f3280632da479cb9919320fcc207936914ad1e363c18c990c4e04449cd8cdf245e31fc38481851e9a1e3462d48bd87ee083a3c1c783274604423c1ca57199232643c18b99108f269c87b889b0fd316f42ed478399921e0c2fe8ccc8f071e0c65b90e71992295c07693410d7231fc2dc80f90f1a316c3d7c37d111d1e3639982368f07295c4238cc90bfa33342b9c111085617548bb922f26821ddc62d818518fe1c247a643398ae60ce2041c5cd085648bc8d98082895b118425646279c8e0442301c4072a65032e2ba821702d250ac1e79265019511061d7844088a71e3430144438b0a4d0a180d2392171044652b811108860c0427382f118522fac35a949e86032b3c52b8301173203d43c181112806110a180c30108862b3c0888a570b9e139c30a8b3b01f2114c3d787b52916189c6604301959e295c3f48b9901ea0c043c1cccd09f61f7c3d98453803a32ba180cc9908a6295c3f48b9901ea110c25281110bae1d948cf86b90f06043c4768af1117a30a418086b51f11114e3f48a57173203d422947e98222186c221ca5710aa3264179844317322b3c52b8855193232dc08888f301ea104447a842918fe0e040c587698fd2087c38487df21ee05ec40488390d721da247ac5cd01ea1a6c35c89d28fd310441c0818b043e1f7c3ee90f71012207441c87e88887295c42a8c99196e110c423cb3b267202dca794443959e295c65b81110886333465780f92a1637c400e44438cc2173c100875f08564a7c91786311cbe46cc4238009003202b486a851502fd0e7e1cf82530885215642a80a091e73334478c4fb0fbe1e4ca8541b983723d640a090d491df104c2068c80803b01ec092400f801e0072301c00f0c051e36007878c8f17003c3c548d9855206b246ac4071091231e9968c2a91830ffc9cc48bf82a2054c62b48bb8e82028214bc2970db922de994918d21a922be202884882230444664489187062eea434c4151ce50386070938e8223044452b8869193217f44488ccc89870bcc26188ab8d7203b2448cc99159e03b466f86b90e4631fc17985b901f20e04447c5db1117103c44d88a71006210c3b4c76905d1221e179840f054e37e4689486990d20442090c12705b20482434ca570846533c42f840123ae2faa432c3811cc5218e17a83648223044464c8b9914ae216e07a82f323a504460888cc890af0bc400f411194ae215c9da811114f62a6c20d82f1125e3b547218ac71e8229a2088c85719f2043c9da8a5710b64ed452b924b07fa044457f8bfd134e48e46c2485f96763b54614485b95c63b545af4857959e295c42d840101424e641bd81b710ad216e5678b991676333427d87db0f6a36149c18c5a90b3062c6d6485797d62e64200939918fe062c52b80f5075a043c7b54855875a2faa427c3cf289d21262d5935f087a010c41b4847880a4d7c2d58deb02e220dc74b8f59250120de2138449014e437a3ebc6c327191e06346847b0ea51cce20186870e02098435982cb2716192c36e80430976476235bc1130db919fe177801e8cdf16ec32fc495231e040c361939c868f16ac1a346278ae2345a30ec41307e24cb417790ea8bfb1b0c4d9458782063e0a2b2c41105de55f48c744558206114e0878f8288a30a2ca98444f8b5a0a0c235867e84cb19bc42b418389fe02ca007c453001e2742026c26524e1003e026922f001e337a08cc25327e901360268956801f003c2288564809b003c026865f0b7a161c42485dd078a226c44e956521ee1ed40c28119133a060c490818d1b0a46a44e0898913261ccc49e41838cbe003c42481830aea37b208cc04d0cbe003c42483bd0b7a177444e87b5041a083c1e2956512f2189c8d181c30232248448286b7009a197c007884903060ef42de85dd113a1ed4106814d078a55940c28627038624841bd94c88307013432f800f10920ef42de85dd113a1ed410780b1078a25e407789bb291224840c191a30232241422789811aea26c44b684eb026b025409a444f809a197c0078849077a16f42ee889d0f6a08340a689bb109e262443c8455089e142c37781830c4e0dec1a0825312d9060e026865f001e21242de85dd113a1ed41de89bb10f21154227850b0dde213c4c4820d029a161c4ce88c71326060c42345f7830a3a122c3c45313a1119e322846c88a7197c2dd800f009a1154229875903ee4ac2007c467001e2742272c703118d003e00793a309ca1f5c02689211b0a4e0c4c444e5809a197c0fb845508a61d642dd8586801f003c4ce44678cbe16e4233800f106d119e00784e508ce21544e044678eca01340fb845108a624ac66f80ed046e1c7c35c868710ae17dc233886d0c3917de2fe85f708a21e0447788b30cee3a7a42bd151090a01c442947ef8e9a1a1c4b480b28f4309243a6868705d602ca272c99308a2114c08f9341240616d435c8957231e040c272400f8cbe1df4007865f0fde27042db88571326060c4ab87a101d9215e32f92030f431ae43d0484f809a52cc0ab87d110f6213a42ac18312ad19262ba83a913f205bc38186490e9e1d540d98e6b0d1a))) (q (ReplayFast.packedGroup 6 0x26da317d0e708bb00543be85f50c5e11745d048678822268a317c0150bea1df465f886712062d043179338920716e43be890315aa0bcc07c85db11421ecc4f9c01d196524fe1d3878090cf00543be85f5197e31841f78867168200e4317c0b70fa61ecc726432398c213e4a348c8505f6174c4e5862f0ab22b544a6893f02a21bbc1914867802a1df42fa8c6110ce109c4f94867802a1df42fa8c6110ce1ca44f9481782aa176c18f8817114d27ce642837d081a0fbc2dc82f313cb10d44bac84110e6176a433c5b9042200543be85f518c21cbc56a83830ba6331c0aa85db113e1f1c73b45f58ebe17448a6892b285a0f5c1e683d907b6102c2fa86b521ce152443394790412262434388cf04c21c0496384b58c960d0c1d495890969219e433845d8b7a1172433cb9716de2de457283ef06fa3a0a2facd150d8a1ae4a16840b0e4224ac1e1914d0ba217d4a3c80b303221a1c3258549139d17d62fa8867092a03dc4ba49a385e6268a433cb6f16f20fbc1be85b9092a03e4179843510ce13822facc771726315498882f30be9274624a810312e9268e72d89a68beb0fbca824015802a17d452149898786274405945f5802a17d448b497b820625e22fac92b0be925ce2eb856712f525b608780f91ef1255636d86d90d020642104c403224500564c489a3002a08244b9896d0d6a262400a89a30412174c4aa8d9912be0f648d9496da0ae268c00a85d70ace273c4b649d38e021a1c3aa497392e6296a104c92b0412043c2c389ec93a30aac1a449cf88da19147a949cb89f2156403a92249393104c2068b7a938b3a3c0d34209a8f20fcc2018721285a38641e183d707b2102c36280b304c21c048d592c7068602c41bd814d0411268e4d1843f114e210c1f981a68d531aa48d549a3931257445728989125634d45a049418b72125426f41a785e6250200ac015034e290a48fc4f90ace51a23b9c6af137d069e4c88989002a28cc3b985b90bbe227445387b51086436c6c28933029a247c0d389d7140e0e747aa491f8ace15bc0c341a792661ed4a5981a709f251a451d41a7830e28e40d081a724891dce4f989ed0b72177c4538843126627d200ac0150ace415a2a4c56709f217443908e85063338648908558802b262448f90570ade0c644d180152ba22e8218cc9890ade05f42eb8e0b0ba21c84a168e07209e1dcc7d583cd07b213bc36686cf06320b24166905f262612cc25e90350a92270e24390449347268c71e8b82938315742ac81a524f526fe2b39525127b159c392893c937711ac06f84ca936f318466394b31681247e495898920ae245c2f088a71086516c2b7892b123e00561798ecf002a0fcc58849b5a6260b2a332c1a10ba619924d8c6110c0a1c944d6c7070e9526a634486d693472b04623896f1651267606f94db1ec5266e4fb94b3145d234e4cd899d090e234a4ced03b091a3bea4cdd027205a122c77c49958406474249dd0512072122c77f40cd927603340114187830e27ec4f281511461264e20387831aae059410d48f591ea284a4c8c103287d261e2eb8986931f0b3416580491aad263687384ee9313175c873898789de413a4c1c697015a128a4afc25321d9237646e895e930337540d3d15d034d25fe3c182cc92f713bc8234973804228324b6c4ef14a629445258461215d18a61c8862892d7162c96f496984c23b448d5495f860a0de249dc93b0045256e36486d492af104c71644c58ace13124aaca210bfa285a4a7c0012851233e1ec91aa8c433c9431088cf214925364a18ab706fa2ab248fc40f15aa34f448f426384c60b2a4a5c7070d021d2a4a3c4ff0ab9250e1c08383187124fe8b5874a8d5f5194357493d89f2092442884692b5d24ee6ab9248926f163405746ed89fe1bb249ac0db04aa0b2a499c3ef14e524260d289088f0703243c14931880e162c2808357087a036c0bf492d9a6a2e82493cc85087e0e04492c2f32b1524862dc83811229247e179891ba1ae30da48cc3831229245e69a8ca0922702648da8065045924461ec946d1aad242e27c85ad19b524260cd8022920f066c0ac81ec9207404448149059aae0faa481c167060e50540648023034a15bc71448ff883a1f5a47ec7650065084620385af0ace0d5c108843c91ef0324057858d06ad00ce0198a4291eb0df450a472f8ade180ca2b81a128ea1cbc90880710b16008c053835691e701c4011434d8ade180ca2b81a10ba60ec41a681f121ca056401180a706ae162c2ad936d0ab922961fb93688f2f16f43cb89a688af004c003817e828706cc3638456803300640a1931a8a8f0e0c0a8854690bf1ae457847f183f60bf4254478d81f21fc23c1c0db0045091e122824708a51b9e0c28f4c829305540e641118dce0524281408382224e8c0418a5705e63262313c8a70ae70fbc550427b8d1a0ec4a714031832e0564018408382224e8c3138c9901062e6413d8ccd003e30a2174d4bd0ea909ee52b8c9901062e643138c2901ea15cc4528b3a81070ba40888a5704f60ba408886271852295c94f80ef114a020c59d45738222391c174c111274633243138c2919320ba41b28ccc85d3189c52b885f0c4e30a4153840f14ae04442b98b99125e03d44d38cb70fbe43dc2d8880910720ba468986b9240631fc1be8c5b02ce101410d80b11d89189e08893a30f06) (q (ReplayFast.packedGroup 6 0xee405d8c8d0b72174c49581b109f2159c24a8b27194230446ba87cd11be452408041b18b72176c44e87b50d222c9a05dc3b9191a12542dc85d30bb6226c46f9149125602ec27c85671942040620e86c30ee2137438493da817724ac2dc85db113e1f1c44e889b2292237c24a8015022a0ac42e98ca1083a1b0c3b8833309ba1c2407780fd020211dc4cc8b27192a06c467f945f02a61efc62284f109ea02ec2b1878b030a06bc4078c87139e1c340e584610916456c33382f721151c3664a8153039a072c1bd807927a62f62348d5991aea522460644ab82a630fa1dcc92b158210743618bf11b750aeea2d85d30cb60aea192c14f045d0aee55a8aab15aa0df41f782fb0fae4cb407788e511d608b440e8843030a4e7c21b42b987e23922139c5d309f206246d5810702561e720fdc03d0265073e0688136831316bc2e9864d019e37220b9d21302e60aea007d45b18d600cc32d8c4505f60dfc361841d0b76174c64a8155001e033c06180d5029e304411680ef0571003e019865b188a32540aa945b18d60bec1bf86c3092a10742dd87590bae0aec0778333057221b443788750f26304440987c7101a239c203877104261c4c386800f07724dc4176827106b20b4c17b81cf0d1a204403c82a111660a7412193250312321c192846106ee3f72007c86110260bec18f82431a3a0b2c152869d0f4e0bb434884ab03f607f4139800e8577174c87e822d0f820f340a78213007a04c215cc3f5054e12549b8833310da204c430831f05720aec9f8417382e605843fb465b8ba6196c40a80cf01861fdc0a7822c902b174c32d87fb0ca2053c3fb87c08fab0fe40fb82fb0fa91fee202817104251f8654f90d718151f0687e83d9126e3722250d4790e0202ca156c4a105591e069968cbe8ee755b4107920a8eb7482448a47319fd2352c80b46eb8206283a022c015008a1b8e8ee8a1e8be300fc2f8430d861a02ca2f8c03d0c164f3a2afd18f141d134e120890487833a448ea43338b724ea2104c5892451037e1ef814b1aad03369a482a0815f0aa40574087a3be156a031c29d2bae456a022c045002a134c022856f0ace021c00a88b907fe175c05083a3075a1d1c3a080df013e0ac42eb8a8d00c613bc25286b502fa2f94119807b1dc63ba47738ee506660dda031c09f0db61b7433586b52ae218845f24045802a028400a83af075a0e8c1ff93990bae027c02286870d021cfc1048447019a043c1ec83c100c60c3a104c3ff0402174c211820904db1b8c2ae4045875e0eb404f83a307fe4e6445c80df0e4a26c43a584f904da13bc35a85f1008909b639286db0cd634fc2af85d30ff60c3a06fc62f09de1ad436a86c90c0e0aac16682c901be09b227fc75309fe1d52371d2fd0ab11abe0e28edc837706ec77f44b38b3e12ca323c2531da244b231cc0e528a918be36d802d0d91021e00a80a1002a4e8c1d6950d117218bc35a87311c46038404382ab260618144ad462f821e027c2eb84ef061d17d68c5875a89ff191c42844bd8dc618e225ac4f9126112ce2ce86eb07d511760118783015d0d3615488f6841313fc37592cb0165033600392171cfd00560668015069a100ca3c803306421d7c2e88721285a262435a90e707ae0f641ed85490d0e09843808eb3119e082425a434d819a00541a68033125615248738a3314a628344ff83cb9ca652ca1a6c0cd002a0c8601985d112561c8452889d1141908463449500841f0fdc59340cd8642005410886b508ba083c06685670e06242c6688c87013e420c5f840cd864211742dd80cd170633f427d40cd802a117419082110d6a083c64a834d164e0f2c55f856f075203342eb86290f020b4a1e5c5bb0f7e02c46cc8bd8841f0c8400a845d0eb2084406685d7188a12f48738b2703ee0fdc2888abf0bea2e0c20f84fb0fb61f844c087b518d6567410782fb029a02c41e582a5096517d62d684f90402174c0d087728a2316ec67f44bd8642311422e85bb192a0d344868b268967043c2b384f922a611ac924890903da0ec4169434da1ce08461908211191a11743378b82842300541908c8d04220d34314845d0b762c9c05b84bd17e21efc64a856709660e9c5ec44bd864218a41d4856f09671e045ec445d86420334650434d84220c840668c8d188a32842dd8b272b563b4a191c68d07625402108c0cd06420844a3c83230b760a1c64643238bae323c07c85b90bb6226c8a493a90d7213bc4aa42118422005419080cd188a1174346834d194216ec5f88c95191a176c44e889f10f21f1c1918c8688bb0c845ec432382aa118471d851106f60dfc37795bb0e990336190892b285a345407c810f064625b435a83d9079a17443af86cf13420b347be80df097a12ec2598f75132a121c24680cd1eee01ac76d43239256043c07c85d709de3de2190c0150efa17d422e86b50c5e2d041f9832106462e8498887db0f6a083c0588d9917e50c8e00a877d0bea117431783210d6a0c8c2b3870312163344659809f21062b52191c0150efa17d422e862f064218a45a083f30b72331c4b18ad5075215bc3c08bf286432d041f985b90d6a318448184f90ace0c8c5d093110fb61ed4409820f1b0a08340588ad5029a1f044c086ef190a0df417d94b706410c8e2b385ad09f2318410085d30d5e26fc49e81a10646205456a4903ab56) (ReplayFast.packedGroup 6 0x852463cd59198d08563cf846503520a2c4568131007a0852288c8c7001e144464d85dd1136237c9968ca0938715e482b4511801e10048a5950d23ba4e6420581b71fa21444728818f168d14469c1840122960f64288950d2b2a102c9cc80a11736177482b8dbb113a1d2435c886120be1b5434e884b08fa31bc4e193c4955b1ed46ba8c10953722745568a9a918f003c4638cf31a6a2ca2679d365167616dc2ee8b411136237c6958b1a99af107c72848c7801e335c4638ccd19d622743da8ca119e322d4a688a74918f33642dd800f19ae3264a6885d91136227446f87b51aea231a66cc92319d5335eaca8945199a33445d04c818ea60dcc1b8868d25e12e6e64095a51735334620d8e50987f0e0c61f48658822219262bc83921ee4c42623c77d197d23de1f985bd0822177448a88f72ac930f66c28c3c987f0e046194c399866361458b4b6995c236145b445538aae154c3a54b6796ce30ba615d49f17c905261bf814892f716e44bd85d898370eb457946278c4e17625fecbf115812eee8ee8a8c970b43245354b7b8bae0b4a5b3c77d18212d7e0c3817d1e712cae20091d7143d2c2620091d716a128164c48f5113da02f45024b0187e230ba561cb830efa2e820e5c1cb164d2aee1f88ad8956f16f46834aad9136227487b87b5235236146ba8bf4954336146ba8bfe95371ed453dcd851aea2d5253acd851aea3002539cd8518712996439880a947303bc47f476b8b7623a43b54a31ab5635d2507d39918ed27d66ba8c2e8587452c1ec93830a2109fe6ba80bd0585003e00788b904fe2b543c0800f04fe4e0c45c8a01168227d46304a01aa1a47745a949f58b7233fa288d1dd0a2126c6048829c935716f466c497383ee4b9a49dc7db231d09fe007827f13611bd64d586dc84ff09fc00791dd2296108c3378b508a23100406a8d1d276e576215dc65f14e109fe13f85110ba6003c211841d0eb2516ca68852d045e47740508447030a0dec1f686f514d62ad454e8aab05762b3237ac5bb15e633fcaea8c5884ff003c288897309f2159ca3485d3084651b437a91dd04fe2f9482382d7025a49ec367893a8a23003c28889f493f72b945b08ed5141927d62dd865f14f914463378ae50a224e0c5b749c9883a1d64a9d49b1a3ba2f9a4d5c84b0c5d26a607c944493473b545a0498993123d424d0d1e9042526562f0889d0f6a26524ccd32d14b526566ba89fe931302e4abc497b913625b68a483328daf1ea436b495ba65a2e82487c90f14fd25566ba8ae4929f1acc73a494d88c240aa49bcad52b4a3212498c66d23250b5e8068ffd05ae414a487cae712de2dc2043c0870ab1242e7378a01017a28b2482d2790665240e1f88c1e91ef070c6a046eb81f21baa22ecd5708b91966209865888a3002c22848e18d6626a219bc337129d233e2d593ee8287183c0a14449884e112240bc419102d083e1f7820e916710444e442e1808a020a094c06502510a3614682e090df0fc466b46a788561a9a42cc4111af90b160ea89aa84770b1411d4817831e3a3240ac5a711c120461fc8e2e846706fc119480f8b8634623f0c3f316651efe1f9891482e70e040b9401597065694635400f802a003c3df877d0fc21e045d047e1881e17448a6876f0fc21c8442c89d118ed1f868a6840f17262de43908d15285a0f0c1c086b90d8a0f642a485b9172e176c44d889d114e45243da88430666522c07c8ae5141a2d4434687d716de0fbc17d8435102e0bbc1218d1d16c11f5e25083a70e991dbe2e88a7d0ede2b223eac5b90bb51f063378ca08f7f003c3cacb830f0316f4688476f8e422742389c38307de1dba386c021197d005638685fd0e1a0054007899117410a2614482ca8e1b0054386800f2156243c2ef470d801e00541dcd0ab0bbe226c46f932d1709005600a8991077100561dc800f081e29f48a68549087e229c42180150d2306c45b04015802a2d445bc8b970b720e0475d891515ca0fbc333c8d116dd191e55d91a918c50ee68a6800f0b72177c44d90f7077213c627891a9170513d656f8d8516cd13c68c78b72877329d4190c41b12f50aee15387d4839735d46c28bf6801f003c0e5877d081e24ac65f8ad50b720aec61783f105de0c84630838313c90c863be840f05de0c845a083110cb60bdc019838102021e5468943219a72195419042bb8efa2b542e980150bb6227c3e382bb1682101c06a95490cb6084c663945b18c205344a68c8507de0bec0e68817030a090c11783d91a390aee2ed877d0bae33fc630889d0f6a560ca4580b1198e1c0c90383a70c8d09ce15382ef24f24dc20e5c1cb125616e42ef889b11be1e020e5c00f04e613c449582bb081e072c32d83b88577072c20782ba89e3003c13980151256103c32d82bb077316e42fe85d9114e210c69e8c6084e724ac139840f0b7217f42ec88a710862d0469e83f308720c861c082f798c218a464242738bfa2b520e5c40f0b7217f42ec88a1114e1ecc42181cb1a7a06c45168c0105e618a43f041b1881e06c20e5c9eb02022a7a0d8c2ef239105ce1f994b0801f323449581b1001e245c19080bb99425444608400f9256072c05d81150772174c1008ca10d86003c27c85af04e605cc8258de9286d072e4958916836302ec1dc80152a9224ac6468917022a003e0078ca0820302e4178948e8177)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10fc44e88a70f6a210c6ba811f1781082e00783b7002a15142db85dd04164d04434864b846e1c0435986870c96383c130873300064e2a434c8a7108621a458d8933162121a64538843113a1ed41f98d85223630da105c5b70bba226c87b9593113a21e43da8ae50416436c6c28b51172e05345b78703114515161c59341112e10fc20788a7108634f462d923317d50e2e5cc88f7167505d62ea842b22ea4a7a00ac3b7002a05d408a8e5483eb063c4344175802a05d408a8cf30b6e176c44d90f71b1a2e0a0bac115001e020c2db85db113643dc0fa83b7084a05d420091d716a2072e2db898b0bb505d608a80e91b1a26220b1c253060a1d7419d8175172d00561db800f071615141c581cb02c60edc3af800f1156101400a842908be1f2403981b51eb6480a455cc990b6e177444e8aad164d182e0c7818d140d0e2e1c581cb876e003c0e5860b1156151664c85b70bba226c8a4929f01de1512455c8ab0396182c49b48ab8396182c0078c988c1733e41db41cb82c6003c30581cb076e4a7c07785d5233a1ae44bd460b82c6003c30581cb993216dc0e5460b82c60edc007860a90a722fc58681551669182e30585b70bba1dec54d8b1b2b4a2b923bdc4250bae0e5c9cc8ea70e46480c1e7866d0d8a1c163d086fd8af23202305c5b926ca10fc44d8a9b21ee2b8c75f8b1882ef226c44e90f70f6a05da2a2c8ab06650a3e917929f1ede0304109416382c60a3c1c583b70a8a1754100875f046e03b434387010d6609844a7864b0dba4e2c7c68519139d151600781b718de182c0c78fd08717339c1db428f82c60edc00781f50716101c2a285b70bba227c3e386fd146e28bc0c795a50292282451f842b0baa0a3a37ec4e50029182e6688b728a8b0e2c52b8c6f09cb0354203922f2a923dbc4d0438b89ca16dc2ee889d0f6a0e2c44d88811032249c0c785b719be1c242a2886908f230ea1c5cc311b0a2c5213ecadd1b0a2d920fad3b5076d05de8c78b6a82c7182c1db800f0716058c0bb892504ee0edc214875f08060c140ff83eb055207d41c8845f0f920cec8c9827d049907d613b80d508521d7c201830503fe0fac15492cb04c207d41c892f32302464c13e866d049a453c3bd417794ae0d5c1908b7e82c70e2c305800f1932290c1db85b70bba227443c889b060a100c49b83910dfa0cf419d81630dde05340bb943916411bf612988dc82ef21e43da820b1929058e3af84031c3a0aa4214830504024b2c0b183430dfa1c146d281f50d8e38e20b1c17702c606b43fb885291bb1d7c2018e1d055210a418282012596098412f81f5035a38e446e8852926f33445c1438b8c16100c1db838b0889139644284e48c170edc007860b11824d0449b896f19a228224b7c723240a357249bc8c106424d045bf460b876e182c4609341124f16dc2ee889d0f6a334427a460b801e182a492ccd126822822105c1f709e6522410581531329182e21f889d0f6a2304272cb231b0a31021dbc3b709ca17844538843161225ba1dbc4e50c162c2449383b7080e182c00781150106178444e8879161224946ac8bf30eba331a492c4e5161224941c18c60924b139430589250bc1182e1db8b0909ca003c3058937199a16dc2ee88a71086103c5398381146929ce0d88c0a946b16dc580891492870fc41f78c00926f250c52d840701aa24dc4fad0111aba084c2c4815f0fee2e6a4a1c40f128633342db891507de3182305c3b716121394007860b199a16dc2ee88a7108625be0d88c2e91df06c45b1460b880e182c2db85dd1136227487b88792b2623bc4b78d5914aa28843aec305071a094c19d8df50eb925be13b8b5306af0354203901106ae084c3cf858f02be355c70e48ef8c1616dc2ee88a7108623bc51a840f1a7923be2eb95491385182e52b85b9081e23bc62e8bed04ef03541c68253225a182c154824d011609dc9e948ef8a2234f21dbcb0916822c24272800f076e33342db85dd113a1ed458489f4876f25bc4778ccd0b6e177444d8819081e29cc1db83f3163a2bd41c0818f25ea0d6a539c5dd114e210c207843907023212477c94311de16dc2ee889d0f6a2c4c2068a7316392c4e2ee88a7108634f448a83f3162523be4778c0692df25bc66685b7060a103c5a085dd113a1ed420183f321b624540a6837b0676094c5f9496f92de2d042db85dd113a1ed46c28c6092df31744b78b3c980f31747438b3c9783301c0b98afe91b3236428d4b098bfa1392487c38118fd242e4688bea8a234f7442044e589ca245a0e5c5dd113a1ed40e544e58a2213944858401121e108c8eb8bf2921f242c2008ba12b4a4e64642490b921e03a44858f50921f0ffc00785d7121e108c29691d71781243e170938319a2243a4cac50d077a3412272c511132a1392502c89b11be34ac51d4995aa1a003c0418cd70b76177444d88df1a562de42108b08894f21e43da84f302a6082ca2f84a70a1913962888cf30b76177444d88df1a5628144ca84e51a034d9458d44e58b76177444d88df1a5622743da80b7154251f4a24820b029a30242728c24932b26545154a0587fe4a9c5024cf3801e020a502c00f0106335c67980e9140933ce007808307fe16ec2ee889b11be34ac66b939916f131be5bf95a518cd24de49b8ba096d72b8c6c28b6a973708b42a68130842b109c87e822b0b12) (ReplayFast.packedGroup 6 0x15c5b383f10b6e176c453884311421ecc2eb840f05de040421a803307060e049038c61049a321202bc5d70efa33342db85db113a21e402b840707060e049038c61190a1d744634057881e1df424a8ccd0b6e176c4538843113e1f1c44d88192292200c44e842f050e32140c781cd029a183401982f301f210d402b87bd077a0eec29b835e850f103c3be8ccd0b6e176c453884311421ecc2eb842f050e00cc1798e35086a481c03c83ef0d1a0e6c4498c60850f3334aa4879f0af232cc8b293a484c3005405d800f050e0da40768cdf0d721c2422285b7268208dc130956d06c22c0c58d82ef081e0e044f243618b6e176c44e87b521b635d4550814d27662eb2130c5b70bb6098444d88a71636452440c8843081e0ccc1c0818f06c20d7c16a939084c30fcc2db85db19fe226c44e88a7229220643da884321b6560c0a680b109ea1c0413084030d5113d661b8381081a063c1b0833309e30b5421a444596764d042078c7f070211147588c28888b16e459d864b19fe316a1b4c28706d2111427885b7101e176c4b38b60888b1114278c80f15c911162db880f0bb633fc44e8b6f0f6a436ca45814d172e1c0c4518b5086d32e6459d84110b7a175c67f8dad18b6062c1db8c7e850f1df42178ccd168216dc1438a3116cd0cf61c18ce0850f1df45a085b7050e331cad5948a850f16dc2eb877d0bb633fc44e8c610f6a1c0c86d814d1146481a105c57f113505de90187c91262117a060c1511c2102ee05d81770182003c07686b9253e03bc64c85b712da340a060c0c11ca906ce1ff8444818354340078cdf01da1b142ea842b0ebe175ca688551253e48bc1b480a1020a260c7b780c1077e1cec07585b323ba06cc3a082670a5e190415e85b915d233fc5d14177801e02ec0bb8cf904160a1c67c84f0850f33e490186b913562e0a105cb7f04160a1a0bbc0bb067a05dc673800f09ea13c62db85db113643dc27844f596fe0a1e633818b03a3105c6d64177801e0cf405d817703a109f60c7818d16e5074664c85b7050d05de00781770b6e176c44d90f7231e16dc2ed889d0f6a09f40c7889f0f8e226c40c841509ea2b6c1bf82fb03a20d6c03c827115ae0eb4a7d44f58b6e176c44e87b5084a29ec67f94d716890cf605d800f0bae0cf41dbc30508521c8c90183910d8a1b1c382420ba4061ae4105433d8ef616e490186b904160a1e2ed889b113a43dc3da84f508363392105c9ab16fd05de2dc81770bb502ee00a820b067a19bca8680bb001e0cf4337950d050e16046508c991ab23254635818f0e2a367c3c888e5076d160600a820b067a19bca868287001e175c169824d8f3e0e446ac868d042a1bd4082812d0af209340dd4465831e1c548924287850e082c19e866f2a1a00540078c9b16ce32646228ca118d6063c40b87151036208444485430b022722143c01504160cf4337950d188a0a1c05dc0bb00650a1e19e866f2a1a328419e866f2a1a075c64a8155001e0a1c64c41d78f3e119408281d70f3a04241e780cf051606b427e466f801e005419e866f0e663262337d383001e21543c7914b081619bc500478f90aa10049cc80a1036e20c41bd87c30cce053494585af0f1e1c540c780270e823f223c7cc3702aa31ea333d4cb0cce073219ec20b002a003c19e88ab19361e3a455c00f116a4d948ee8beb0b6e22ac57a95ab19e122ae2db85db1136227440c87b515422c4440b8b1a867b082c00a800f067a22aa45fc1790e9922aeaca878f96ce28c459344a7a6b6052219ec00f067a565466684a70a5a102c5d0866f831a36b2253c5db113a1ed453a8b40867b565419e85db1136227487b87b50eea25545b0433d98522e6459d8d750f9a43dc75f8c7f21de39a462d428789e6321c25384610f1d082e143820b29a23282143c00f002a082ca688c9919360cf41438c450bb6226c44e888110f219bc6358715031e44945ec8c950d1a0e9c23d87030e9919be20388f9192a1d745ec4357880e03541ab89f4850f19bc14388fc8cdf340c253d1491032205c635821501de1b0c199433d964e176c67f8c451136227446f84a7192a1c0c19b83b718d50cde2018201084e0e4418293d1292a0cf496592c7066e05e446c420b801e0054105866f0e672b0c650841f831a107c6d6466f801e5654460866f0e6520c687b88190eea2de440b8b6e8e672e840b1c18d02c519be68190f711be1dd45bc83b78d864cca105cccd0cde2e620b1c41b1b59005600783b7002a058c105436187020d821c5c1b11811082e747838b01da1ae41058ceb071b226c8a4890487173a3c1058ceb113643dcac98690841706c46144163801e0edc00a820b02c603b435c8cdf26821c2414780830b6e177444d88a71032210c207838d07020e2a1c6c8311475058e1058015001e0e3404185b70bba226c87b9593114e210c2078163036e3f44333c18f16f10e36747840f1a7a0e3466885458cce2d420b1c5b70bba227443c8d3d16a2058c5b7438d881e34f44858c5a851f101c06a828e82c7101c1c681628717063c89a911a8417082c00a83b7001e55b41c58b3b0b6e177444d88a721ee210cac98ae522364d0458d438b841600541db800f07161514675889d0f6a436cab688a7108636146ba814d223608dc9a08bf527662e922a2c38b19d622743da8d7511ee2d821c5c38b0baa)) (q (ReplayFast.packedGroup 6 0x452c54f89eb0b8e102c9ac466795aa10943338a6a8d4b543467c8a7e8ccf2a7475b89e915aa2a7417880f5282115468b68a8480ff01fc56443bb8d0e1acc36e407f957e2b4c03f85510cce27a4a8588750f6e0eec72646678d4a087442d821d13d6173468d92bb13ba278424a86668d4b2b5472a8a7c8aa32b4c03f8a8d277a13b4354870509da527c35686b3263e4ef45358a7d0df6173c37e937915562b143528acd02fa1542382d49f0d5a1acc98f868d14d61bec55a86fd15560df43378acf0ad608f48e0874b1db22b3237dc68d073605e43a9874d0ad615c43778acf159a13cc2878aab24661bec6a946a989da527c35986a915aa08dc53e46fd8d1a0e9c919907511251aa656a85cd09da12548c785c702061f7c3c98ac51bde274426f86b908f2238436c8acf0d5a0a62290c52129651a96ab891690db919be17d8e948b030a2c10c407f80fe2b242c0866f152a2b04a8889de8cdf160454e89e905de0a9c8f78ad48b031604564466793a2379c39080828b032afc72a85808cab125407c85bf26e1160654e840f05de27a453e80b901ea4d5c3b785c3010501fe56984ed00fe173c55f8a9d1592103c15382ef0caa2b543ac85e70c2a2b145668a6b08c234e42c0837b155656048144655a7d203b494f8a6b0d7203bc7558d7480ff2b4c55f8a9d159229f4177807f003e2b5203fc4ed27d229ac03f869d293e2a32325c0bd293a35d21abc65b06ad191e207837d05f625641af4581817a0c4c69c44a985de0df417d84a88aa3055c60a45459ca635d22a1ca91298e2a6229bc2ef010114765318abd02ae2a8a27ac4f5017202dc52f44f593aa02f44ec43bb816202dc3bc8a6a867b03b449585ab0a3909ce390817a82930cf40e88287002a003c65b83bb18ee13d40768cdf0d721c240a48c5506d2063c2db82730702294417980f9111d05261438cdf0e1203b40078015196e31dc0e88149196a16bc28e42738b6e09cc51e451d8baa10ac3af86a48293063c6cf87cb029113d61dd800f002a0cf427a44e58d0e02ca1ddc00f002a0cf465b82870bae4d041db92030e462e4c62a86c70d8a0eec3ee87c709ca532c0aa8cb50f420e6c5f344e58706323219ec28719f2074600a8b3309ca0a1c66f81d1002a4d0411b851d067a31545f384f78d0e0e9c12dc25b27250cf66c287d10f8e0ef419e8c6289cb0744272800f002a13d665b8b930b6e33f4ac9864689cb07441438015001e175c65b83b717260eec3ed87b51b0a3152139c0f90417082c2ed41d183a222d40e88287245e10942ea946d002a0dac0a091dd19be02843a08fa515de05445db41d1850e1094296800f002a32dc139818f09ca074457044e598aa0ef61bf80c084e7003c00a8cb726ca30cc58b8cf716ed03060608d8484c31c8c1cb9203084a1b1c36293990f420f3c37e40eb81d60ef4143801504c231dc1398c8d0bc2229c421911b17ce240c44b923286d31d7c21585d5051e48bca36929f1c9e3dbc6cb869901d909860758ce7050d03ae00780eb077a00541308c55010616dc63b837f191a0fbc206891484c30984a86800f01d6020c1de8015036e14bc62a8c7706fe3f641d695a51699098627a80eb1caa0a1a075c3bd050e003c13980eb09ca0ef400a800f2a1a32dc2db8c8d187e103c3ad40eb850e09cc1de8015001e09842db8ceb1136227444087b501d621a41b440eb8baa10acae6929f245e51b438494d123ba415c08281851ede36dc892854304ce1ce40758fab09ee3fdc8358f51005e093e319824e8a5f063c0c68b7689eb0ef400a800f196e33ac44e87b516d2569461c441fa45e1e7c94f81a905161fec3fb43bd883e00540079365196e33ac44d90f7077911162228b0b02aa2cba222c15102a6314220fd341050d0ef65c983bbab2632321c6c4190e2a338a143c015197e0e343be8287002a32349c1950d002a31540078cb708022e4c3ba87dd103a205c507438d802a32fc1c68287002a003c1dd8405196e33ac6f2889d114e1c5443c884318ee23e465a8be70eba0ef21ddc01504c233ac453884312ae31521c6c015071a323c143950d001e005465c8cd117290e361438015001e32dc675889b11be34ac66b838d18c654345bb438da80e3232143c287002a311c1438015001e2ccc65b87e119d6229c421911b113a1ed46c2948b071a31dc62a83bb077b06c460f43bb866e1c0c65a438d91ee2e4a143c287002a0e341308015191a00545998cbf18aa36143e68819102e4d9463b438d916a32321b4cc3d163d0a1e00a8b9304c2005420f8cbe84e7098400a8cd1172509860078015196d04061c183ef086902ee1778654802b02ec0078261002a040407686b926820a1c13985b7071a176a1b0c38106bd09ce614840f0b7212541394287851e020c2db85db1136452424a8d0909ba11e45254101802a098405d800f0201093687c835e8203175c080824d0b6e203c2ed8b61114e210c143835f87e2103c75e428787060e045b783b716f109366148b9905de0fc4208918f15e243dc35c88392406243c21a410180ae16dc2ed889f0f8e203c08081b716f2063c1268a0d021e03e47b4424d96f20e04333814d031e101c06a821b0b5e2e5c0a48544820312542db85db1136452440792030d72137423c8b8c80af1e045cc401581760054217800f04c21df4666880f1742) (q (ReplayFast.packedGroup 6 0x5ae183816b060e068404781ea900b00e435d840513b6052440281490c3a2b5235dd56d0d7520162fe8a9e8d771aec6a48c2e8d770bbc35d472b8986331a35dc40f0b72468a34cd3c32b051786513861d14a916169178197253e25dc2ea875f040216c43f9887f015a169428183618c1208da1a5c2a71021032e5a08c2f2172296a01cc361019600e41a542eb8e3a0baa1a5c34b046e4d0444b8323177d0d2e2f0825b8efa318201cc03906c2032c1d4857f085e00cc170840f14b6338c384871519a628ea01cc3610196096c3be83a906960b842db857f16820fcc2c295ab0071161621785d70d6a1f5444e87b52b0602c46cc82d28b070ea42ba87031e764e9c3a78755061252aa12dc36101960ea41a582e104b615fe2ea83a9046e1c0491589688697059ca0a8deb01b603242c4823f045a52a40f4425b85e616dc2078d352b0a2d02065c0cb1466032c207842f04b600cc51580ed05de1ae42dc929f01de47cc53285da84b70d8412d8167282a1cac6f580830b12443c915954d081e10bc35d8a45140a33aa12dc3610752103c217834b046e24ac9a08cdf0d0e020c2db869904b628421a5c34b05de28aa1a5c40f2a9a10ec41c88df1331032e2bf842f24160bcc207836110621df45ff8c61054e10ac076892b2682337c35c8083186e1c242dc80f91daa4dc432a91f3110e2c442c1858518aa201440387a701961e441a58d9f18b120c6217920b138915fe2bf82f3081e03b449586b901064a7c0778831182e20d63ea883390d6395a418d1f31017202c35fc8730fa91a66ab691a28aff0d841d482f3085e17f4580857f16ce0a9c34c8cbf01721afc0b3872b080a020c88e85b70b12176c44e88a10ffa1ecc1608123048603bcac6833a8d7f10bc4d18b668d334ae44d1457f8bfa2c04179840f0afe1a6439580830d7716dc8d14699aada069c41d87b5007115fe95c956d1389130e38192d686c30d84261877d1caa2b52261c9e909860e2e69a8ad486c30d841c5842f268200cc9a0840f1a76296a1c5c36126820e2c3be82f30faa22843d980f913e50e2e9a085e102924d0421f88a71086069c0d883f31a6a30bc5f980e116810d861b0842f14760e2c72a803287170e2c72a8a5a87170e34170861d1455038612980e086c30e2c17987d51136228444f88a70f661f1c42183610d3203b466f86b90e1203e44458125038a15fa34cc77d190a0e040c7920d19650d863be842f01060b844958b6706c232121c5c2f302920e2c21f88a71086246a2f0cd3518c10e2e179838b19d6229c42190d7034e06c45e583f31812094c0708b1a87170bcc17085e1114e210c86b838a8c9f193c15c42ff89d6036435a8f6111f50bf6208899e85f308043af842b01da337c94f8699245d03ee2e4875908360a9c1fa8d750f9a43dc46f882b281a36bc17c82ff05fa06141b987090ee21afc35d82d901f520b604a819f03d205640b287f880330e6c2138201012a443c0cf93f50b2e07a402487f904de181c00c48238226132a3fdc41b27711f86275839b0d1a527c0ca874c8f971c8c901874d0d8a1b1c124475189d6035ca1946018c021d4215bc2b701fe0a0a134d1fd04d106660cc94d4831313a40c443fb884e0fea265c4cb230611a43c247798016001c0de42af855e10241f546998d3246fa3aec04b08e10aa60a091c484bf3dbc8fc41cd8a7a073206fc2cb059a097c1ec82a9047e08bc1158593020e056c06f46a181662734a9c4307a8ae0c1c3fb4251847e162c2c4822f045a0f5c08387f704a2052a232c5c108c913f63618778848b07a404a937e82bb0fd4153875c81ff0c2c0ae84fc81f70a9c1fa827f0c9636bc350824501fe03ec22947c390760d7a253c817031e129a32fc5c90cbd1ef620e94228f57025488944cf884e20d2134cd4b04d2133a3c7d40923e51e2e1c1912902011dee6ca82a902b51de699988710649199633294568edf125436187388ebb1b0c419475b820a02540ad81e88ca3109ca274389812a0e641c4424d849a463a0cec0d50fee19440ce845c8e731d64279882d26651cce20988a88e0b15d4a158169034607b237ec08900451bee3c58d7e82b7056c0b580228deb43dc75446a982b6008a352ca5d03262982333c5ab2701150e3a0907c89eb0a9c1779102895b1b0c08187aa886f208c21b433d9a360cf21cfc49509590c962df84951a41073e2e9832480ff06ac0e7405d95a601fc02e94d1073e29e42a18acb11822ac460787090e2a2b1c2b584f50ea61a345444543873e13d40d9439fa9a2199c2a1839f14f9150e333854329a223042d580a127020eb435288f114dd199e9d693b5118202848ee856b0e82009c5478ab50e2a2b3a2a1d3b515a90e7e2e389e914d6486c3ed87b51da651f4555814d073e2a3202ec07f00ba2b4a27ac3ad15110aee2e7937880bb1bd402e8a970dfa278a02ec6f5057603a427a805d0cce1aa452f8a710b9e22d49bc817d0a851aa635482f11e7d1aa64eb85cf116a4de45af46678b922a7437d89e880bb13d456a919f00ba3d1a15dc6f50b5654349c080830cce170435482ba8d4b06dc08792bb13ce3da2333c6670d491bd627693ad01421d043a48e210de91bf617886fd01d20bc437e936714cd1bf6a868cf914f2007c56546fba4362e143ed46a9aa2227a2333c21d0cce4d8467c86eb0162) (ReplayFast.packedGroup 6 0x2ad239cc69913221a44386c00514f91a6655f8691800a128434887950d32203c25046998bae14d456183b7036e2de40c783811f820e9c5a8469199a224dc0a4870d1ab233ac44e88a70f6a210c34886b516a21a64572470d926e0524675889d114e1ed4421869121ce2e5ca458ae48d231a4449b4701a1ee1fea37ad3fd01051ade42b8b0289434e0c250464b8d1a1d522bfc6d90db615163408112898734d45b144a1800a130c2508083193215145cc857f0d6e192c08c8bea8c9755b461482a705de2cec325824327ea2faa35bc57f1a1a30a42bf83a91a1a068c20782a707e20bbc63f85bd02061bd4681457f802a2b3a2a2c4c3196e128626180050bae003c2b784a10e021c3435b877d15861ce42bf8b410a8a201c5b346b78e1a2644007856f09421adc02281190edf17f45a946b7801e15bc25086b70d211c36380800f0ade128438687c115851ce60228033125e2d9a386c32117051c06007856f094232346238b93001e15bc250870c810f236c04344c38f02130a33dc68d019b033436d44c3800a130c5cc8ac328f21c841e18d150d8a02cc34387d716a1130e0028b99000a19ec261814d0f5a2e0c2dc85dd113a1ed486d8ae48cf7001433d46b79072237c4ad467b97061c0435b84eb081e19ec2dc85dd1136229c46f884310aa1ce233dc4eb28f20f0c089949f10aa2d0c2dc867a894351e439083c31a2a1b1425080b30d0e1d2a380c0ab0e011dae27588548e734cb4477470197060114aae8e8f2aa91ade20780452aba2b942dc95848cf7468cac28aba82b706940ad4245832636b20d1c305080a059ca0a81a30489160e1d483c30b06345436284a08b0715bc512457f8ade19ea1dbd14d076d13de3ec87d489d3450c85c44d5a45e065c2ea842b28da4a7c3af82012a1a46941d7919d04d6260c2d9942e86df175466f80a109d6467436391a50e7e1ada001c4eb00050da642792b486c328e4a2b435589d60bfc47d8293278d05860eb84e902c208ac9dd8132835f080430184070062443c915891104260fac1b0934c82d73a44adf403988f242da014c29b005254da002c039000a31140b583ad177d05ae002803901423112037c06f28990016002816b009a06ba176c265244638e20d7c00502d615fc002816b2b9e00e4002816b12ee0ea411b86870e02274c7598265245e07640ee93b3068228446a681ae82d7001401c816b19ce0bb411b934119be13dc54342ed92560da440881d0835f0dbc5e7416b9caa001601c81af1016526400240df89aa36ca002cca1111e07dc0b58c9b0eb6227c002858305da037c6468c950ede31aa176c6c3083a1d640fb8c9516ce31acacc84f30e720a9c38a933311c6239447387a70f2220246cf853f06aa13541764005913e223c3ad800501be39ac3b5400582de0014635476b8d864cb4471876b0e2a319463184f30f49001638a80051929227e0b58c98911f0944593487f8bb2226c46f8d2b18d506be01c81af101622d443f8ac117e221fc69a8ac090ff0a1c0558b26901722d401c888f194200cc40580830d8603e42dd889f0bb5202e019804516ce0d5e15382f1101650820d7c039114622a445a8bfd0b7222d4143835716ce566443f841d0d8622ac0d78c989157176c44d889d11be1ed43b89333177208343848c6b192a0534213839123021c0c3a6851b1b4e0d020d7c1af12c632520d7c5d3040206bc3b1849d22f122a601c888e914700e444788a3116a00ca451c87f0d8603e476a88b518220b843ea889f9136452472b8c86911f34d443fc8b519410d2e178834a824f01ec093486b8e060cda434c47728e9000e06b895d00060bde01e813a80730bdc01c886b10d2464444b887e9117102417c4283a45e4a7c082823f011e065c21585d528da0a0c4b2487f937a2efa0cec60d1aba180c0ac858d033921c627580d928660bfa227c107020a499408d844f0fed21ae17b886b18aa0054555486b90d2204401c486985ee096c17b8d4918c1215606c86b5283223ea026c42b0baa01322c1c16f0806160a418c2ef23e51d6e213830528b20e3c0cf944f0f3e1d6a20fc61d16050bde01c883105ed0da620f836890631754215804d19be20440079341046e0da427b81d11519013694f922f28da04140ad823f046e0ea4026481189d608dc34386b10db91f9e1f882ef0fcd0c1e23086a285ef00e421785d7060e0bdc3be8357100a201e08c82d286af100c35a84eb2742574c36e82ab0d021b2217bc30700720bdc2fe811917e5037e06c84030d6a037a17bc307007217f417b880702920d5c5364807a1ce2d02402c14915a90bde2fe8307081e0bda0d7c5d30e06159c4df84f9127a1d2c0d7916b0ab10bde1f98ad505ee331c38183371242321217bd48b1d761ed41c0889d05ee33ac66646bb89d65502183c039085e0c1c3be8b6716020bbc35d816b199a20142db8cbf0bb622743da8d7504a22d02402c4eb201505be1d489f902de15d488880951a9905ae2b7816a8d771df401c8ad502921aec0558b408d771df456a814905de175c20780390d7633344038cc72916054c3e887b510f620eca1c84350dde2012403c5b90efa175c56a81490e0620144ba835e900b10bc1c0872b990a1f8416946bb95aa052417b838106be20ec3da90db2916053439543078072201435d8251a23a505406780c304a1)))) (q (q (ReplayFast.packedGroup 6 0x2d02091c20d002e013c04180a7834208042d684f90ba626fc355849d1129005e0538123002e001410681691aa215d41b4858112623022053c0170246029c1068d5102d215d41b485b710c621fa053c2b7014e005a135c2fb06fa52ea053c20d009e14d42eb8575285651c410b83cd02d213bc8b283610b2643f4053921923ca09ac02383b1069e1d147918a1886c315d40b485af241e14ac37f95768247083400b81691aa216dc46e81231802304c2ba85df06d2229c2b98c0a8247005c10682b92856085c05883ed1aa216dc65082f50bbe468c450840d0f66048c077945919090ae60278a5a856f08343f98016834f23745168c211802125c2ef4017a74609a400b88dd0ee616dc2ef88a71086069c6084017a74609a415b85b728922c9c2098e8f002d0ade2db9449168109a6134804f14550ad61fa875908260d9415a865884d34e8c0278a43009e187452d404f809e48bc94f8105047e023c106811b057e23742eb826909aa222a134c283009d046e2b48436809f08342ba80ff009e30240278269041a15d407f861d274631aa027c04f056e046c15c85d906c200141be87bf18510d8610682bf06c10ae615b811b0b76001420c820d0aea0ae40fb86271392238c3b68709295e144215cc2b7041a0afc228811b000a0df4327411b985e0e54106811b000a013c206837d1a5e32fa15bccd904d330bc106804f02364e8c65087cf197d046e15f8b4081ff0e743d5404f91ba083415c85ad221e51643cf819f0712165408282b701fe09a4011811b011e013a15cc6e1041a15d400293a309d6113c20f8ca119320ae4635441f881e107c6668b3b18fe30a4313c1f70951113ea28945707ae113a20fc41f12621874604441f8b6e2d0420f8c2e8bb330a46a38c1088a3242c59342b998220ae4593443789f2199215cc1f702b908362ec820d057211448c88c2507ea543421b45d988a2237462c4437984a325421b8c7a88a3083415c8585245e061494f80ef232225dca868451010600142db85d888a3083415c897723220014a86862708561754a36922f032e4a7c3fb845107da326463f8c29086f0df417784368c4f16dc10682b9245e4a7ca8680050b0a061407791910bb313842ec88a7183e323463b884311ed161637085848b0316ec43f4369873a547a15ccd35057208341b4844119410da62dc840f14b623744a1838685730ae410685a306d214469d18c9886d30ae4106830b0b720da42dc839511d234aa1cad3a319410ae615c85b9128a30ba15cc20d061600142dc836906fa144415c4369928a3212185d10f0f3e109c1ce8589105a513c1e7830b0b0108361b48c25041a0da41ca87f928960da44938395872a24ac00283ef06d2083404185b70bc2289c20783868bc33a3c0d8436986d224ac1ca4369872a10ac2ea820d06d21fb404185b719d6226c44e88810f6a52cc2f086268fdb0e5421585d5041a1fb41178083030a240c67547ed964e0da6106808319d6229c4218369000a0fbc0d34369872a10ac2ea820d11ba295c675889b113a22043da83691336178611781850fd90da61068a5719d6229c421889d0f6a0014a598368872b24bc1ca85e1289630922f0c5e1072a08343fc45e1925e0e542f08d3521c6309a2f0c395041a1782313c8dd145e51245fb4395924224ba1b4c1b113e10836106836912ee33041ca8369041a4a7c082922f047e023c4bb86270506246a313c005232216dc44286271809221620785b7083f0bbcac24395966e0da60028885041a25dc59d820d0506243a106c005125e0fdc447910f033e109c2da841f072a177444e87b5041a05340f4809506d11eae21387aa883f34d4447910f0b6a24bc20f8c27192e0bbc2079584911f107c49793a303ee001444788fd11e2325a47ec00511fa1efc1be893c8f7f16eca28840b0f7d23f60fb8c2718fa0bbc6e78646911f00140fb888f192e23f4606488f83ee223c6618c790952308a447c88f126224f630e8c04926334ac8748932911f309c0d8883911be223a497c41f16722bf430e8927a7462c8220fc921083d249604787f692430014442c8852965107e9d18b27083e2d0248dc5d709aa3252487c5b9245e061494f80ef1666138624a85d91136452444084e12662367a399c2ef06fa1cca485cd4716750d8657d836115fd1fe69d18a3e8f57067c3d581f1289e023c18587f8920b0c2c3fb4903913622043f6c7ed1b3d23c6478898491fb32440ae8c6491f3272463548f786fa0ae2478cc0d13923192477c4a32311239e44d88df1a562ad2470c89d114e1ed442181b116f92376188800506420edc46e84a10b6e1774453884303622e0a46ec321062200145b043b786224e8c1db4301860247aa1c7cc99032631aa0d1c38f0345236671e8c12918f574471e8b289157512c58a48a9a62228ea451c19310b1227e0ee922e911f31ec6958cc690ab33ac279926a909f003c567480f956229846ba8a928f4b1e9464a480b94f229746ba8a70900f2cec70a8b1a8ff736bc5e647d9990e1df465944e989d2176a3ebcb410efa2c9a3d6c311076d1e963be8cc68e732fc456a47359e623bc429e8f208d5f1d0c1a044bf83861aba176c139097e04c203ac07505d91a6630486050e6909fe1fc827e8d2303e495d43b7a706128400285d70d221a6420787390efa29f456a83b7048a) (q (ReplayFast.packedGroup 6 0xbfc14b813a87733854407438b82065562190c32104d203ac53e838b0846452c1c5826901d61c343d6800f07724ed49a0922f0142337c7b7825f0e7648048ee8266877309a4075838b0b72213c40285df26ca239a1c5c44f04d203ac55f826901d60e2c007843f077217f4568443f84d2003c1b2843e877316dc13480eb0716177c40288e703ae0ee21c5c38b089d11461348a7c889f09a4227438b84d2003c075870d041e2b3c2db8abf071611442ef438b84d20e2a228c8a710861144499934114c1125e1dd823688a322743da94b3114e210c207893308720dec5668a8d156a1a343e5438b81d60e2a227c0eb14f910fe134800f01d62b3c13480eb159248bc0c2929f01de09a407585b909c22b32161c2c315a90ee6134800f04d20de62eb89c284d72ad456a8abf04d62b3a1b2c5af0ebe48bc0eb929f0baa10ac7278107077e1e7499180ec85872a7455a8abf07e21cca134d3a3011f0c8404741e58d6a527c2d680d90d6a0bfc8c1859b19b5013e2b7866528ae013c2808924811f005c047819703ca04645a841e5811e079400b81971706005c0cb843f16de229c421836483cb005c0cb81e5062a047c2da8b6f121a2e5a047c08f002e0c4400281190ede2e0a047c01710e2023c13489168237107420a8c6c809f15bc332945128ae174c08d83790b16166c28083cd07b2041c02780d12a4509a6134892c83d307a421f4269800a0794134843f113a229c3da8843296624cc63d4269800a07942ba85b90bbe22740f487b500b637ea0f4c8a7108624cc5e5408f811e0ee4a2c80ef0585023e2dc826903ca0e74a2c819f0bba22743da90db029a07a404a808f120a19421bcc1a103d5028e05186fa83cb005c1bc8d6101aa04c4077955703c910de390856f13823452161cca111fe32320f2c1e5002e0de40ce82c31705079600b8379033a343406a8407042645644ed8d61026203bc6ae943f086e162408f918d171a2dbc5c98b9716f211841be90b303ca427a21bcb9311fe2e82131d15d11a5065e11b929f245e041c08286b3032e08fc068826286f3005c5798095023226f413d83b104ae1a34438915d08e2234c596431b882210d2147c19d051d0ade2e38dee834734340d14149837e05220a1c60502850ad60df87ac850f0c44250424f837e0a1a075c1bf01d50056252801483a306fc0e841b185de1fc201ac035049d042e51584fb185d0226a1982df2a8102166d38600802f4e8c0448085002e2e0c3cb8a42811302242b790568113042c0428089192a05a42ba8dfb17b102260448085002e23745c18c45193233ac44d90f71c2a31ac1ce81b108c2321a0d8cceb113a21e427988dd10aa143418d831d0e6102260428089191902162f082b5010a1e5c5154085810a15bc15a85e10b7a177c44d90f721b206141b48bac810b1784614810b0bc20ad422781b111ba482420885bd010a05a42ba8436810b237490485bd056e305c2ef889b2292302404292030d720c92042c8dd241202141bc8c26810b16f40428c2e889f17840448c1e871316ec1c44395862a0e545194437aaca24540c292be810b1d640fc808519d5107e1ce870484d325145d04089887e09a40448017113643dc5c189a7148509a620f85e111ba482413485bd1cb9107e2f0808914550e5615b8a3a8713104c48a4089821602243a88bd88113042c4ed83d112ba0564a9080d70712104404480ef12f102269248023011204c21c4c01702161d445a842b9a4921bf4099410b8642042c15c4369812a54b2085c10b056a03bca1f436592662de215ac5e104d3005c5b041a7834e50ca085c01704d2042c15a83650712290a15ac9f707122b7a085c58706d20ad400b8269083e042c00b843728960e52085c10b086f2374a258b54883f005c506436984d20da44ff838981ee3e0a1b4d56d002e09a44f685b915b20bd420791a2856b005c13482b506d20d94521944b11b10da64fb88c715bd0ad600b8269056a130cae88a2a856b0da41c4826911ba16f420c82b52ba2296a20cd5d114650ad60fb85df113a229c3da884321b60ad4ac1438986d2512c00b826914190da600b826906d227c456c8e3d16090da613483690fea09a44ff4369802e27b44318ae686cb2d64a258a0884d30c84134434f85f6544a134c2b906420d3c1b28269002e0e241b4801711ba1f3c5aa8395887e229c4218933062a2d5a1b4c01706ca0da45ad438995b20da6470843e869f0d9400b88dd0ee60e2400b8321069e0da42fe8b6287132b945a08379a87e47ec16c89b286d316e42ef889d114e210c3da958321b607dc6ba82b517290d9613484eb0aea432a1a7c8dd16aa18745b8426984d20c8415cc017170509a61908268856f0df44514269802e09a4572810b821610fa134c01704d106c646e8bfe821722740d887b5021509a646e8b6e841b10a41bc41b1914e210c0d841a7a7ea1a3436b404f8302080c2924017802e08340278575075e069a027c01708561754027820d1292013c00b88dd0812083415b94f904d2337a15bd29f002d09a6215875f04020c548f180ec834f3e5411b4123833e52b200bc04f002e069c1068017009e020c2e981a1244e1e8c09182690e121ca46f28ce3083222ac60141a79a8e020a091c04f0246005c041820d0f460adc2dc81a716090ade0278017010608343d182b92896) (ReplayFast.packedGroup 6 0x69a017c02f00ea1eb4098816984b63112098c5b7005e00e43eb807519fe1ce203ac02f04a208e401780390fae08941f98131044a1df40178c6100721f5c3d289b709e6055c3e8887b0a1a01d414b8cbf08c21f6203ac02f0f4a00e43eb82250efa3184279850f0dde175c2048169197e099403a8ac284cb551c3954225805e0894128c781158505a6017803902d21f5a112c02f0072089411c82498bae21c4204807585a60066438801900e90896112823986220012112c039188a083c098822482d32d9c6ba87b5113a05a2098c02f0aea00e43eb85b70a6a1f6423c85db2072227446b8130844b00bc01c87d70f4a32340fb82af0fb1085e0a88155164100be3c0802e82c31ed43e1402f82c200bc01c87ad03be085c11c82970812089453e862d16c108e60b08039005e1eb40ef820f0b6e07445648a7d19be03b49a087090d722ad41be82fb0bb6103c44d88a722922064421833309e20d7210bca6b15ca09ac0e84161807200bc0b087ad03be16dc10b82970812089467f8a7c844b0a5c17c4217807200bc0e88abe8417063c1de41df800a2dba0b0ca6315be0b0c0e840cd903e20843c98889047101861328cde805f00bc01c816100c216dc2088cfd03bd01860f2956d00c22b940f28b6105de07dc153840f09d616dc29a8b8d08f2176c44d889d114e200c3da88432b060d7c058837b019a10a490187231d9a1ae4172847d1c9620aa066c0cd16a105863c08160819b025434680cd0269079627581e50ed501d627580950d760ec433d402f80ea00ba0efc103044905a62db85da82c70e241ba8fd306e60d8c1e783df22ae0b2203ac5b71a2100be01c853500c200bc2ba83150c922dbc107816115ca2e4c5bc8b8d03ee103c17d847900ea3a64931847d0cd60b5a0b0c03900c22e0a03ac5b700ea340a098d27f22ca01c4098407588f24524415832505ba2502017c03900c216dc2ed889b113a22848a4888110c221e442e802e80c300140cb8311111500e603a806102d24ff439c84eb0a6a00e40b081631585068e47c8ca0807301d403087ad02d24ff427585350bae15e43ec853506c200e20b4c075049e01845dd873880c301d42eb93a3041a05a43be8075081e4e8c030825103462b0c1228c8480c301d40b493a30b6e1df40ef8b6705de318403082bf083e2b0c0408c8483bf1df40ce8d111741018603a81690efa32fc9d187d90f4a11842798c610b6e14d42eb8b6705de125423c81df00c234445614061861632141be806083bf02c49948e411c8a17e2030c20b03be36fc33c806083bf4d7485381df2131082e9d188cd041505a69d180750bae05a4106c75105a5082e9fa82d282d34e8c03a85d7041615d40b48dfb05a5082e9d180750fb21e941058ac303f20ad2105cc8d0616328427e8c6a83f72be454e4075842e01d400184eb0b62035c29a85d703f6083403a82170f5a0a5c00184eb01ae082c3d685350bae15e41b08249007231c460b85371899092601c8b8c841b085c03a800309d616c406b85350bae09240fdd203023e1c8c76681fb0b2a4bb42bc84c90d96044c9e587530e961b94003813f07360a04106424980ea13ac06b82b90417276c1e783cd07a2082c1a48249232a208a1b0c47d272e1844302894a857314d42eb82170af233e403a8003036e1eb427589db12ba0f3422b820b22a20d8401c8b751f91085e03a84eb01ae14d4a90875113b625741e683d102b20ae4105925b252e2f92105c71f292501d6105807502921e0453e4075841614d41b2922f00ea14d42eb8579029240e423c8ac48417082c1c682170aea05a41a783cd1bf6164c34d86b916a226ac5f3438d841616dc07ec5db1136227445090f722922204430887910ba03f21c4c6c50b261fba07ed18f005f2e5c5c98953171a13cc230839f092a0c9423c85410a7e4f14285850d091e00bc26f86bd0d8204f402a862b0dbe03f4229420b8b6e03b49178cdf253e1ae40c2870901de082a1b0c5350bae15e453e8aaf1572064c6fe434f86c250aa15acc8d055f328427984950b6e1d643dd886d110613cc19284790ece552a09bc13702ba0abc15a8cd116dd0abe0ae800482c3276c1e6895d01ae05820aec137064205741a78cf9000624dc2db838307de0aba1a7c53502ba0c4409b832104d2175c1c48ec115ca07e40c68613164e098414b81b71636201c581841b1b820d3a1c4c15d06420dbc09b8ec10b6e2c9c107838882bb0c840ae93fd026e16dc4ed83ed1a6a32841c4c383055f103c48a415d826e3b040ae8b2716820e34680415d826e3b041c183ef07122d0209bc2690f5a2aac09b815d06424ff413487ad0a6a175c53581f7052e2a741b78a7d04c2463c20d81b7156a1f6c0c982fb1b82543a0aec269064204dc9fe87ad15aa29ac0fb8297153a4d940ae8ab4826f09a43d68aab04d204dc55f41fba406047c3918ecd0d8a4bb412492a9022504de190813704d21eb414b8a7d0aca2a720a3ce4f028e0aba09bc32109d604dc00181fa826f0c8409b826905871eb4135c4eb092e222a09bc26915aa04dc1348abe826f04dc30e8269153904de13487ad064213ac29a80d90d6a267409b92ed17521fdc11781a9030a09aa0fdc3210b6e09a4873895d01ae2b5454e8abf058613d40eb80ef1b4607ec267435581b21ad41aa92ce852f13ac06c86b511f6))) (q (ReplayFast.packedGroup 6 0x27a45068149070609348c78a2b0fb6439c3da8d8513fd062600a810f0c45046e1c188668227046c1d8868d0272044c9a0889707621a340c4889f0541062611b82110d1a0c4417441398e42526a089c795002a020c08d868d0762062418a920308521c8c08986b90e9a04e40d182710b6e0bcc0cd80f505ce486a0d1c37506e207748ab829e83372e3407c88348313005404181390b6e0bcc4238b7906fa25d4069411b802a046c022892b1a2a1c842b786b903061d4c1bd801514222d440c48af1174d062600a83ef10ce287a0c1cd150d8a0f0c2e88687030610da08dc11b2682005409c8169908e2d4209cc7811419046e00a80830b6e046c09c80ed0d72285c5e780f91066176a08dc015010616dc08d80ed0d72287c5e580f905e61eba09cc015010631ac11c8b50823700540418b51002a287c5e582f30101044e90186c51d9a0e7439184291b723204343830c81a70fbc71540c7802a28ea043c4ef201500be4c185a4802b00548ee802e80af30dc75f8b6e805f00549d187ad177e00549b2801501420dec01793a3001e4ff402b8af3151a36143e887c70f9a43dc0a884eb0182074c03c8139027603bc06380d304ea2d440c587fa805f015c017801527462b3c12787ad052e13ac9b2808680af005402b8425117200bc275852d26ca02ee14b8087844a2faa02bc057002a33e40e88015117200bc5674057a7460052027c8cd1e2d005600a802f050e05a40898087005e0a1c02b804f001e0a5c00a840f0e722d9c05d87d68227021c2078015005e0a1c02b804f001e0a5c12d873916ce0e0c1778101107220f487b87c70226463c56141138ba625744ed814d079a39da043c087005e0a1c02b804f001e0a5c275801503be1a341cd949f0db600a4336862e810f00bc143801502d2013c0438015023600bc1438057001e0a5c39c8c6b16ce1f5c10782fb054e07dc6c287cd10561d646504087802a00bc1438057009e003c14b873902d231ac5b38087158607e475f81a30fb5021e02b804f001e035c27581892506368c4ed83cd05ee073a027c01502261df4043802f050e015c0cd804f052e26042b781df137a0ec49fa868d012a236c3a9823d119a1b5478b86b9195226ac5c741df802a2dea043c0870337005402b8981005e0a1c2b78b7b137a0ec49fa868d0ea61d548f080072861044e02b802f050e00540898087009e2b0c0178287052e00543e08c8c809f51441ee804e810f015c4c0856f002a175c6ae858b0b12021c4de82d28227005402b8981005e0a1c0b48b670226066c3eb824903ee2b0c0d1893a8337175c1064113805e0a1c00a816916ce0fd415380571302046c64681130fae07dc6ba8ca118d61f343ac937c822700546468b67002a015c2d18ac3215615bc4c08103083607e4017828702d2068c3ed886d044e0ccc0c286c306d22f6a02bc02f002a32643be8ccc802b015c0178287002a077c62d800f1a2a0a5c35c8c4515f22ffa00ac057005e0a1c00a800f12561c841e1914d1a2a50b414b86b907ae102c2a48161022607ec57c8c25156e3022089c3ef005e0a1c007829709d629f45b08b79172e0bbc17d81550f161bbc3768113293e2d420b0cb8301f731ac64a8ab7157d005602b802f050e2b3c00a8c99070632dc14b8c2906be20e441d90f70f6a463c6c28b9900062cea02bc02f050e015c0ef8c5b0836345435c8c450206463c4d587df18aa20240f2883117fd015e0cd80fb04a2015c8a68d150d72152412f81e502c2099c8c787db0f6a52cc57c8c2484cf2be4581416196f22e5c5b08ae506fa0584a59425f84be2e5c57285b91219097e8c789ab0fb62ccca758cb480af03ec017805684a3066c07d802f193215245c18b27079632520cdc0fb005e066c4ed83cd285a015a0cdc0570ade1744390819b06d22d444e88be6848b217c901419ba85a0f342e8819b034a0a2c10c858b086d03ee017892b05064d0466f80ed253e48bc44b87090d7203bc0c289bd18fe2f544228cb7103e1e4c19940cd89e60c94230861f10d900e60668e72805f00bc9d187ad005e4e8c01c80fb1182534414b81d1156a29f411cc417048903ee01793a3007216dc07d84eb03a22b245358a31153903ee01793a3007214d42eb825f072e03ec0e882390d1a1f84a4f86db297a0d8c8c586f90af108e607d825100722d445798cf7177d03ee017825f072e10841288239274600e45358a7d155603ec133868d0fc2527c01686db0dde52f40ca866d0f4218f45664267805e09969d18a8c81f707dc5648805123a03ec54e425f84a200bc9d18039044a2a3412f826b15e5097e5bc8ad704162dba112c3ad0d1a527c36d80290cda0892128c02f274600e49b2800523ba2a34579820b179508e611c93b5005d08e601791dd0a6a00bc9b293a3007216dc11c84eb03a2094412f85da84a303b494f922f0d9a04ac7b78267057a2a0211cc2390bae14d40179365274600e41288a8d04ca09ae1358cf7176109ae1058bbe84cb2d1c1058b44834f044c0d3425f9136227487b87b50772202a128d365028610943af93a30baa337c076823706de4a7c91791a50142260c12f873b034e3abc1df864129d908e601791dd00722bca115cc1b014108964e380290c6e09bc003915a834f1b6436e86c509c904c628e8217095501c68b2935d00e208aa03ad5412692) (q (ReplayFast.packedGroup 6 0xdec01c82f3141900e6454822308521c8c901811f1d9a06140b1400d802a00e419080c7001a24ac085400d8e4217440ff875f09f245e42b38559093a127c4e5800d021219acab98a228217031c00a803904d200a48a6816081fb0054014815d1931031e0148039002a04dc64c40bb8176395201cc057125600a402b80bb0baa290c076811f19be1ae43848038817710ac2ea83110ebe00540d78016810f043c7c181031705015e0148794801f00540078045002d00ce00a93fd064100a667c8015006600a41b78320805300cc0148e54806700a445c811b002a175c0198321026e098427580ba806700a445c81430236005404191dd02d2043c0db8f831fa21a440c6818f16ca3b0456e4029802a4ed400b40158052021c00a8033000a2b0a00ac10b0066021c5b780150f5a160c32480830b6e03f400a81130066042c506808705e62dbc3d6805715ca10140b385b1018d015e0898087002a00cc0858b6f0f5a160c04185b7141a015c2ed86b5113a1ed4ac180b11b322d42089c10b006600a45c140c78346086a019c847018e00a400a8032818f211c06340df8852480c0bb87c91d721b143468eb31aa5031e00a81130f5a160c041864903a613cc06385bd03f2176c6d6889b078a43dc440882f01be0882063c1850326117c06340578b6e0842014c3b7010e00a400281268053021c9d18aab043a16f40148bff118233f402b40298562021c08982f1054e269c20d80f503961f7c35c880905c609c45df83ad0d1a00a49854127810e2dba08dd41d0f59044e04380151465042e043800481f709e4393837481c70e6c45f40cb81ba0862043c1cf02360bcc00a80e30bae032c87380868197073c08d80cb022603ec3eb82f30efa042c65f41138bae032c07d801501c60b840e786b501f2044a08dc11b01c6032c07d801505c2073c07c86c3106a1f62089c7d9106a1ae498582d281c7032c07d8b6701c606cc0a4840f039e0bc406580fb0e720e0c0808113107e20f456187b30f8e1ce43ec807b241a049c0928185016203bc6df41a38162068a0d9c1490efa073c07d85b9036632141be8975298106ce07d80cb03662b0c0e780f9029200541ce8981010651646de87d50fb2226c44e84791006377c6f1886e8367211c0e7414982360d5c0e7411b819603ec650410b816e03e40d940e3839e03ec0658b671daa1f5a065d1dd01f6032c12782648197038c87380ca81c7032c20081cf01f6005407183932a1a4e8c08d8a9d18120dfc5b0810b182e062c3ee87c72419046e065840101c6073c1c991d708160eb4a8683f505e2046c0e8875910ae2de417d86c30291074607d85b9002a043c3758f8506fe2de4639807b19a9046e06593a32a1a03ec08d8ad481c7032ca8680e28347523ca2187d481c72eb40e782f101c6007c5a8411b839e0bc400f8a7c81c703ec5f940cb81f6005408d80cb05c2073c5a083571605032e06580150236020c17081cf1a8e07443e987ff03ba1d642dd841d0346038c67f8a9c83bb351c0e887d10f8e108c07d81dd075a475c1e78d9103be054476a8c0b18320dfc71d41df81f62b520eec0fb1daa2eba08dc22b2746073c0ee88c123ba077c08d8ab483bf082c54641dd841a0742071c3ad07ee005417882a7016a0d2c16083130d3a090c7ab861901c651520d1ced51759032e0e78015019647740d182e115e607443e690f7134e2d420e8d0b91b0a2a720d1d1dd15e6068c67b8bba834729f4105936516f1032e00a81dd01060b844c081cf01f6032c5728b1b03f2269c3ed8b4113922c0a065c981039e07dc1fb80cb03461d640ef87cd21ee269c5bc81d116c1077e85c94b31849068e07d81a30f9a43dc4d38ba0834742e4a598c2681970fdc4c081cf01961d6420e81df16f22d8417d81a283bf16ec27c85ad07ee15bc4c081cf002a269c07a87db0fbe1ed43c990b9117a567460480b1029a0bec295845908d60a940879249181e1b0c484870910d2138a065c0fb1742073c07d8015134e1f6c3da80ca83bb073c0ee81df03ca2b920efc20f0b6e077c108c4e916c1077e18091eb150630920eec535075e03ec2ba81df0422230435a8af30d1a07749854211839e03ec0ef8ae50d6e2d020efc1df041f0ffca6786b507b20b3405888bd041b1ed444e87d483bf073c0ef8b6103cb13dc8f541df8b6e13a20eec5610ea5074615394f4832b1aac0ca947b0f41073e07d80150066073c2118b2b03ba074400a85b919fe27fa0e7c0fb09ee073a0eec0fb002a4e8c01941d3802a294a0e8c01513d1073e00a8a0d0abe040c6d740318402101ca3686030062134a0e5c9a701ea106c3c741b3a1ba22f20d1c2a712e5066e03381b4823716dc67f40fb823603ec00a8189a746395208dc01501f61b8c07d811b297e046c07d814302d31c8c1cb84250a624e648c990f28237005407d88b90106046c0c481b702d2477407d8015276a043c07a8f69031a1a941808a8082d303ec0b483ad16a1062607d83af108e05a608d80fb036600544fd411b81f6109420091d702d1044e1f7811a81f7044c00a8e5501f500e601c8082829303e415382f1088615f201cc5b7157e31ac07c8415031e00e207dc0150292290c0a48015022603ec8a680831706072c55f40fb802a043c0a480f902262e0c55f8c6b01f6062c7b48549036d052600a81130312) (ReplayFast.packedGroup 6 0xda49fa868d26ba013a044cdfb01120da2065c00d010615bc069800501963272010c00d0106515c010945081970034041856f01a6003404180dd0ba225dc065811f0306044c09c837b0762021c09340dd801a020c2b7814928ae5144a7c83cd02c216c410c80dd021643920b0c0cb028e001465d9511199d0526065800d010600145ce8005173e48240a3814905ea1a3476180f1271105760028b9c829300145cf8f3701e2051c689883921ee4c445ce4147800a30b20a1c4bb2651044e0898137800a1e1a093c005169d046e694835e8227001452082ef1451032e9d180bb81960d1c05d810b876203ae0028bee8177003404180bb019608f4a2883d928ae53e4203856f21ca25fa065c00d010615bc06580d38b961972065c00d010602ec3948721085a08f4392860321ce101c2b7810f069a242407583b10e7e042c06980cb087a084c0f585890ab635c467a410b880e07fc009824125961b2427786d281d7001400680831212241c0f88023011a2f2407540bb801a020c397810f001a020c301856f069a24244b59381000a0034041872f0c060d3448494750ade25aca208407087a02ec03581f107620dec4c080eb80665214014800501d504260028cb081fb00145eb40f1800a53a2075c0871739037e0028b81181e327a069c40703fe05940ac80bb0b42134a065c4070b1614044c984b2817705940ac845c8163386c059408f8d862882043c00518be320c62b80d280df0ec4325400da74601bc1a3808700de509c0068b6f10b63112043c06f284e00345194081800a03c2037c00d0072015e00284b88073001462f4031a50208bc010c3cd1d2d00360108347000a00e4010805705e600c46678081185a0a9c04785b101f23d0c38487151906109c0cf839d001a0dcc0cc806f010d023e00280390042015c01882f3199e020461695111975020600285c10eb2439c8ac8cbb198a13cca8591ef092a21b41e487ba8063001401c802100ae0bcc20783110ebe16148c885d5085632ec07686b90eee195401882a71859015e0028441193900e601083470067001452c40218066015c0108577119e17bc5c68593021e03e4273834f172600e45cb40218042216c02bc033141a15dc46785ef1496164c087810309ce0d3c5288a53007322dc2308f8a806700140108a59173a0bcc07a91eb01021f7c64188090f2600cc6678039003e30b201cc0052a161ef465d82a51c4500ce00292030d72395c6584021a74600843dc8029800a3272010c021170614ec6464021800a008401489010f72333a010c005005210046a892b5004224046678ba1197e331c642936103f2170c07a84f32a8602c43ed87e310c233741cf940a8053001464e8e471941008667c8a5a802f125426e4015879a08ba007c6ef2905001600287d5002a248a006c19f0cf900160068017001e001400a8029022a008401c8b411d820b840194039801a093c00a90e7227e02c461782f1135100cea258c2e8053003400b824f001e00141888015004200a401981f71d8236141fb87cd06aa3334617945b054e321470494f4806702ec010800d002e093c9fe8a5a8043005c00780050b720034650840f0071005e0068ad5001e001400a8269002e0fbc4e28028802f005400b800f001a00844a88bf280430034650400f8042005400782690f5a2dbc019808f00ae008400a8ae5065a3612019c00f002a09a43d6802116de023c02b85bb0042005400780cb00662e0a065c6c30e25023e010800f002a114202bc05700430054010808f002a003c13487ad001a2b546308e531b09023e00a8021011e02ee0068b40811f0054010808e80730fbc01c408f801e00cc20d85bd002a09a43d6800d19422b5463083ef07060e2a02bc00d174100e600a89188053296c006c00d000a032c02b80df05e600e405d801511ba00a43d6808f21ce103c17085b72b0a2b9206fc039002a00a43d6808f141a032e00a803900521eb40478454818f1c8c06f40bb802a00a401c87ad011e261a01cc00d000a00345b780bb002a00e409b832104d2003401485bd052e482c5558c5b10ca453461b4039801a00e405dc00d0052311201cc03916dd021e1e780ca8073005420c400d802a00e407581bf001a0c44014875f010e080421580ed12564d0472a8cdf245e1b1414b8146810f021c00680150072103c69e883b10821ed44398d850fd22b92043c039037e00a404380fd125645342a48160810f005401c81bf0052395404340398072005405d892b1caa057456740bb8072005400b82372682225c19180bb002a07a205dc237002a005c9a08897064600a45ec403980ae005400782690642057418882970071003e00a810f1f06003c022c0f91419003e00a8454801b003c0068015081e34f435f8840801f0054007832106220a5c0ae800304d2003401cca7d03f62b3c35c8d14801f02ec007800d002a011400b803916c229f450682f507063a3c1da4039802a005c2de8039153a1fd44f44045801e00341f7801521ce0b8420785b7008a0e1c50640458b6e005407583ef062257441ca89e880730fbc1c1861310b217dc041400f8622005401c85d10e42011400780170b623454a1683cd111a10f422b91e902fe051493d85628073005401c8017002a0de201cc00d010616dc1f78015081e177c8d1889b114e43dc42189330872))))) (q (q (q (ReplayFast.packedGroup 6 0xa42e9820d070205543fb929f045a04d436180eb0d1a01fc69886d520420a3446d82ed0212457c1338f0280ff4a7c09a86c3005208341c085d321fa05cc1af814701a201fc366813882e71714014822107e6083420688391076237c3da877129121c240fd84f90ace49ec2ac4155810e05740698029044207dc0aa8135056a1b0c0758063822a0834346809102e626c40318ff311b641647818d5f207d05ce12c8255057200e20aac0ed19be1b1414c80eb01221a2412e8062810f021c069d1dd01d5021e0df8087019a08341c0818b01a60554075824d074e1a34919889308f641d41948fc082ab08340668381081a04d48de90f7107205cc21a83f302a905ce066817303f30bbc0a34173819a083409a817303160e0410e81bf08060b4c129868d074e224c04588011f8105ce8de90f710720e04206843902e605561f88221028e234407540d3810e033401c83ef041a0bec0c58381081a034c3b2815503f2084c69e8859107215ec16d4155829a05440aa822103f616bc2a4884d03d214dc0a341f991da232401c83ef05f6062c1c0840d03f21f6c40d883b043e0d6c16a831a83f300e41f782fb03160e043da88131dae0c7c1218633056607a40fc870110710ace1c0824f2a5e1c3c37941f9a85a15241ec81fb06be522c0a38d1d0441034e066803907de083417d8381081a07e409a82b5237a034c3ed90f703d2204c3d3883906360b740a6815102aa08840fd85af0fca213437782b3028d021e10680290066015c1c0808685bb1724ae4408780520bcc043424d849a051a0c1c18300090a2e7e281c11f41086e145852f18e906ee0be851526ed060e0be81ba82ef04fc04e40bd8306086c05e8176830702e405a818285af1a4c42586c8842f0b5c39641318262085c58342d78a52012c87d42d18b5618c474e42cfa4ee17aa164d09b2142122478c421187020e0c10842c3881e10740b342c18d1a027a0b1c6810d0e058a15fc2f303950af605b80b916050ae63238146856b1d6409a407f8ba601fc11642a98a3e0aa2158c3cd059d0abe5fc8148854b3f2c0e08fa684734c941a1864104710a2e297818b17210a1e5e8838117890a0e7d28eff03823f220c0d16b25fa004c00381f103d60ea40c042818fee4a0213ac58d251909be1f9854684d704b494f4269874e1d4a133c2670916122485a4267a18a1234854426589a23c5212fcf15211e122c84a425b8b1235720b2c2d10b9e16ac23181650fee3722128d5711369093e1c181551c19092622d8eeb038e3e4a120c4e70db905266c38ced03823682093c7150d863d0c1e391da818b052412981270c2e03146ca86a8847b18ec32086dc8473012c23a422b837e081ca6c405daa1a035a002c00500b9089e0028e1e844b0014a424223800a32ea110c005167d086e0028a4e842700143bf4211800a30d2107c00518d108360028c828417001464941fb800a33120f4c005199107960028cca83bf00145b641dd800a2e020e9c005191507460028c52839f001455441cb800a310a0d9c005156506be0028ad28347001460e419f800a2a2a0ccc0051779065e0028baa832700145924183800a2cc20bfc005161d05de00289fc82d300145f14167800a327a099c005197903d61c0818b08220bcc07a876881cb1acca8140dd81ca396206bc5ab223a032a066c005193a04cc0bb800502fe323464e8169170604cc64384ed02ce2afc2b88c9501ae21dc44080dd019a06149178ca082ff001464e81690c362e0a0b4c167157e00140c98c6b02d2328438a841702663274225817e82d3064c63584170a6a0e3c2e18133190e05a455f8ce50fba1e4423c818281af321c64a80d709e611842918b268327321c23c8005193a170c09985771a362afc650818d0f36060e0028c9d0a8213cc0bfc571192904ce00293ad1939035e0bf8005193a035c09985ab03064f2c97685ec8307001464e85ab01ae4a34264417f800a32742d58c8d192a4f9c65080cd27d63262099cc8702fe060c0998a431932001c5c186e922ca131a099c00503062e0c0bf8c99000e002c0048c9d0b560a2c3ce90d5192a00f40b28133157e03bc0c6924d194238c43ee879101b905fe0028c9d0b56172c0bf85e88307001430a8c9c82ff00142b58c9c82ef15ac64c40cd800a129464e84ed02ee2e0c0b3805d0d86001464e8615190e2c9c0a980cc82ef00142798495094a17043ac8c9d03f21eec44193d900ba063406e8c8682d3001464e84ed0b9a500c19c8c8d192a13cc0028c87193a170c0fc85350ca6125408184791d2614e20b3c00527b232720b1c7610ec602ca0b0c3f324ce522a0a4c253080644b43bd92ac82730f349664135800a333a093c403074a538c1958f330d060c240c840dd8b7e13cc71240898b5637aa027c029003300149ec801918be332459f804f173a0224002841118be03c464182fb032638543ee881d06b609c44de8bee8113001418a83cb198901d603a89bc809f065c4454019800a4f64027808918be332459f8ccf1976331420984eb00322e74a5987cd01d643dc9fa8e2701de04d43d4949e80330014438840900322fba044c005009e4f6462f8b3f199e00146648cc509e61d640fb85c10a41013e002804f0aea4f6465d84eb01122fba069c00518be03c43378c82809f12949ec80050aea2fbc0028cb1012a) (ReplayFast.packedGroup 6 0x61402880aa81eb47745f040e19c2a1dd46388d1b1965035ea418b8881a309b43a940ab8b960e5c2b587290aba51044b5859f0419021604294bf17c902163e6881921ee04249d18c71158a021415d80ab171a46f46594085a7462b141bf8099165a05441fb8311021232b40be8ce9195e01f465393a3158a042404c8b2d0ad622e49d68cb3149646f405b8085171902ae2b893ad1c4222e438481f50105026600f809923ba05a204cc01f013216c467c940718e24e0437a8cb30e2a009c05588bb0bdd02ae2738098803f007c6434099803e321ca86809923ba2d2a04cc4010212111c2108c7119f216ac659865f13724e0465240879ee20b447df401f803e042404c8d1b18e2103c0558b2d07e6035c07080050702021c2b8856b0106069c52493531945021e08480991a3631c406b801f015603840028381165a0fcc207842f01a208dc04389d3074e55d421a883b0f6a286499c8bdc810f042404c80d7003e02ac068892b010603b435c8b2d07e6292c07a8087189103d604c810919be1c2400f892b0106035c05580e1000a346c63882f30c6903860848d1b0b9a1d7c217857701c20344100842b19be08dc11788970e3205d409183eb08120c8caba810919be1c240d58c4c81c304242bb83a913a608dc06840d78132500c08440ab81320424a0180990212391c68d8c71003e0cf40028a4b01ea2e3200fc01f196604249c380ab0132042468d840f18e213b49ec93e9165a447c06b8ac50702058421a8cab10720bf440188190d4e2e2206bc5cd0ad6066406b40ab803e32cc05582ef182e04249f48b2d1a3631c488f85cd0bce4f6424b876b000a04042b580e1195904060848d1b18e217342f3819901ae03846558b8917be33dc49f8c4a81c3069ca4587cd21ee463c5c540d78e420c642ae40ab89da042204cccb3003f035c5c680ab1496026460b82f5003d035e0558a4b0132305c07080d7165a42e43e6880305ea528a06bc0ab1496026460b84131a260bd4084842f01ae2b14080838104863132070c1090156292c41c91490c36096204cc0ab0212049c62680e1171a2f9412983a70d1a48cc15180690be202649cd8577127d03860d1810909f61f6c3da80e104922cb2070c1a309f61f7c3c98127189a2f940708259aa16329a12ac849049f0ecc77b42418d6a0902126ce912539049e0d1842f021202ac09380d7165a15dc1268b8d273634dc6388cad1ce21bbc0378be4849b068c27d842f03460424055812701ae2cb43ed87b504934ce41268ca6824f0fbc0d18413024e2e34562838305e6521a093c1a308262b141c18127165a0924084824d89ce1ad46154249994e02dc179826e824f068c05581090b5623549c08c7101060bcc07c81268347292c055c0ab01c750ec08440ab82124eb41248109082615c45f280e3195e32b4562824f19ca02ac3ed8b2d223e2582071ccaf171a0424276868d005a068ca4f87650c3618bc16b854f0c0a19b43349233004e1c1c38a80e318e109269ec8108848722bc638421f912e18dc150826b0db9084e2b589ac841b1d3c25e875283574e6c63886e7245d02ae6268d590156329c6578a471959069e0c783812ba9068e276931e8333162cad8417f88fa18443078173a2ca00440098eca82df0a0c002415588b612fc124414f831a062c5e340fd8b2a17aa078c0fd07060662040c21d085e0454040810f01ee03c415f8f7081e3104407880f7043a10bc08a810f07063dcc112810787360072078d31d02010346adb8b2d07e6103c6538b8d26d2292a05dd3bd284e02ea060c495056d02f623895dd08dd021e2df878c810b53440748f3880ff15b40f54077a45e01b494f406380c6072c1f9817e80c70fbc1fb8192803b018c00e81af01d602041d891dd005203c403ac2f32009018e019801d035e03ac03193f502321a344de83b1012a05bc03a80770ce6565c6fd81f1090a021203ac1092626234a031c033003a06bc07593f50d1a26f404a807509d62334131810880c303a479f82bd017a068a00ec0d300c200a4019805700720fbc1068381081a0bcc07c8435107e1ecc00e810880c3083406980290702021c0ae806303d2063c030822100fe04d406880c100710346361820d07024ccc47288eb103a210c88b827101d60d7c083407f841a07a421580ed19be225c363870901d601fc0fa803901a2041e919814681a30834206838105de34e411184eb1d72069a03fc0eb0702206c40e87b5107a0d7c0a392330072054486d4061841a07a40c78029070201fc01c80d1028e041c08485bf08f2018409a8715272a205a030ccdf00c2150c847410785de00a2068c1e9041a0a3caa48135094e07ea03fc1bf1ab202ac0fd8223021215e479e894c80c7021c0ae807f0cb600e410680d3005224ac09a8063028e12a41778dca80c7021c0ae807f037e196c0698029041a0e0406880eb020e24ac09a86c3056a174c14b80d52a9212d4306822304a207eca83810908c240ac6eb902f0e82018c93d814f0ac5041e812900505de051c14b80d52a92088c12881fb060e042203fc0d3005208841f9808702ba08341c080d100fe14040d5810701d648bc09a86c30ba608b43468155068a1c9433580271f9a0d647ff41558ba613142b1855b03f61d0488087c4820f174c14288db0ac503462e98107202901fe043815d01a6)) (q (ReplayFast.packedGroup 6 0x8bc03283cd012d0b9ea86802885cb109ca2d83fb001600f4025898f02761b442bc807101310b8e9de8a1e85c3199c52b42dd8b5249d216bc2d720510b6e16d9086844f089c85741e783ce423a16dcf13048e423216bcefd048e40da02fc4ed27be017c45b8cb705763302168c68d04810b3e1c08bc6849b1d7428c8605049a00448b142c9a1363c6412890a28577021481442b98e921aba143c2471fbd09f6084853e84f74e1c3a588150d321d72127cf09206a091c822424d8c0e11a42514117822e3bf2125d329154e04ea068c5890b160342078d019202e090c80f40c7805206ac0638ecd2682092c00c847d0066020c08780f904bd031e126837b018e09340d780f10e4606ac1bd868d0f9615e43a9424da68200a41258039044205bc0a8815d229a38340f4424b8722031a120d0372052090c82442279e56091c85f40b5816a4d5a107cad502df083c0d740e1a25a03840b7420fa80600120f3cf15048e42220e5d1dd013d067e040815c80c3018401940b1832202c2071c0e3041e0dfc0e5416585e62f62046cf911eda14f47c7405380ba082c029819f000a01ec77e4053841601740cf8005044e079c02983b317b215c4ab087030a0a0c4403d82f51e5e3c2c319824b0fd645bc46588b10dee17ec36f86771e621cfc796405380ba089c1d981e7033e001403d805304162fa40b282f51e1210c43e2824117ce02344e78bac84830c443a487410e8e17940138f051e0218941bb88b122de092c779832f119a0cc4126843d15dd05965f4805d03ce067c002807b041604545088165049e15ac120424f833e04545f4805d000a020c5e88bc3092a04240c780f90f3109060468bd0844f014c02e819f000a01ec1058ef683cf067c08a84ee833f014c105805d022a079c0cf8057049d079e08a8a11048201740f382f3022a01f4041807b0416139c1878053044e09ec0c78bc284f73bb43a48ef083cf0bcc543405380ba0bcc543820b03ce09ec02e8115050e15ac041807b05e6014c2e781b704fa3baa029c5a900a50a1e13d8f7f03cd09ee02e820b04f6001403d8efe84f70174002828700f60bcc0f581e706f6082c2b8958117a609360428ef8844f01f430d849a83d707ac0fac1f5044b07ac5e1837f1765082e08a805d013d079e15b8226811b021478e405d80ba03e40468f7a80bb017408a810e83c70424041408da74602320c9c00d010502362bb808c826f42b485e82471e51045e8248251205102ae15082a324c602aa046c137032602341d894fd0ade15d412b868d04f6498c23981171df23c041218efa832715dc075408d8aee02320abd0312082090c82d408d844a04542b78083011a45940848577022a015c06581e703c63e8480c8575208a10cc0c9820b02ae072a02ec2b70aee0ae415b811500ba35541d5824c80bb0ae402e809305760adc2e78d170d1a49fc1338d3708dd0afe237826680bb0bcc15b805d15da173c68b8bd1016e045415d8083057203e415f80dd24fe04241268f34857f17bc15b42bb856e0ae40d0826485730adc2e7805d022a15dc68b811d07820e8208eceff023a3d22028c5a709f24ec402885a4856f4e8c159c2f300510aa6775813d8a7a3bea08bc0790d1a0a8c9898117205a091c81d41178492094481340a382123c8202ac13d00aa045c05142998c0a1202147c00708e50a368108f03038a3f32142cf27219a092485d42838ae24f2a0cfc07b033d09be2d5800d2756020a0f0c8df10065454415402fa45e03b466f929f022200ba085c10b03b6079c0f093ad1efe09ba139c96b2755099e133905084df099493f80831d161cec39f881504db4144553826684d7010405e4267a072090c8154265a756162c4b5936d0ead098e07b825f82123dda12ec5cb0ab6162c2f542598b4e53ba07ec58d01f9007e248801e84a7124c00f4251891a007a124c48b003d091e244801e8487121c00f420d8b8e08320ccc199218103d618280f4818b0e640624101820214720b2d32904a105660ac8164803310bc00c4215a8b208520ecc1d90551017608a805c81970454065423d819a290a088c5550221084611a8246841b107425641f587060e045d841eb8aa22a1a0e7c5ab21aa00f445641b3803e09948b4825e808b040c02241ab835609cc2b5872127020614890896a81c7084407141ab8ba2069e08f801c832f0bbc0cb40aba62602aa0d1c71b128d06667f2853d21a506162e582ce80f701ec00f41779cae007a0bac407059905be048808b004505a603381768297019c9dd9115036904c60f5816e813b002c009809c824f0b2400f41238b3614040578022821311e400f4101837e04c207ac3912b35038e0d9837d039d03860be814a81af08f423940ad91a6007a055c621003d026678b801e810b118400f4051815a23ca00fc01f270631340428051013236145964085a7462b12028c0850f9a43dc9d18051154a4e8c45a918f14ed01460428c4d02121f3487b805101c222041fe88b5015615c45c480d719ce0e4c659846518e1035e45a8b4a81571f4443d88b501560e8c3aa88b50d1a2d2a055c099165a1bbc38180d680a3014407a80ab010a47745da40ab917204242b587cd229222d45c7807d275a2e1ca858a0a80a31f3487b80f51172038c0288c71237a4bec5264051a1de1ca445c8109010a1f3487b8c4f281a) (q (ReplayFast.packedGroup 6 0x5e276801700065524010401780621b3c366801700364574275807100621b3c27681070545006e0978288802f00c436689390d9e13b42759233002e006c096812f0116024493e812307ca039416584710a9e0a4c03182ab0d2e0b3405783cf080e099c2b385b30a960382031c85100c9006e01886cf00c5005e91980310d9e1b3427691f1003613b4110803109d6001436786cd0d720b0c05d8087002e074406081de817713b4044c00f0039006e06a9549126a0394165857900360a4c2fa403180621a34044812f01ca13ac0488471025a02ec804903f05b23dda05dc0bb04863a8c81740bba0b2136c7be40b99f8a02a67e582431f85022601880890d1a02b2044c4ed09d6041c12b88cd0f1212641514071919a02b2018d15d00e200c4a7d408782ce074c32f81dc80e313b409780e50902183c308927f26da195c8ae9233020e019614d84ff2a2e1d32031c2a1006313b4083400fa6824d94031802903f204d4007891f03d217040318147054e00a41f8806504460b0c0188005056a109c04381d7002a3564019839b00e200e468980b9036220e441d883f0236237c3fe87b30d3e1f9c04481e10ee2221c0fe87110e1603cc108408980f60482043c147054e0fc41118135056a08840fb8d751a7209fc07587cd06f61a7434694c303c10196031814700ca00cc16180290062015c0388d13107e1ecc41c88030226528c56a807b1c6901c601c8383035d0196031800f05d613ac03282d30afe527c1cd868d0fc21ac45fd8703297901960148063028e187409a40638062003c175886b00c600cc0eb8065000a01c435681910d6600a403ac179044200e41c1815101d6436c1cd86a104f21f4403c83750f8e0722038c031001e018c0198065000a075c11082c310d6247c075868d005200e400bc15121b61f348a486d50d7201c40f281330b7e042400b407182a2436c3e887c70f9a452446f83830b8a1dc40f48223039a005a032c86b05d613ac2d686b501b20bfc4dd927509960e6c0d680fa80c70454014800f123e020c213807102120bcc8044031801e15d407f8057123e064c0318033056e020c161813500521b0c07c817710ea210c3db880d087604947a2920700f209c4a7e401b8af211cc04c400f80ea00cc00d9365001e516c3ad819d009d003e03a803326ca00a40fd801b00ca06bc110948b0fa221ec0188629066e003c0f4403180ea00cc00d8065044206bc9b2802903f6054c01c817d070600c40754075822a4d94017401b8066051c9b2801b04420fe40fd82a7000604d415a802905de00a411081f7083a109ca2d85c50d8601d40d7948b02c21f341bd81e080eb1d6c027401b884e0054a86945b005207a4177839b00e2006a032c215020a1e7c06a84071aba18342c482e480630e6c7ce402f80ae00e40148031035e07ec00e8057070600bc110822b009b0e6c075402f870600bc00e8033002a0e6c03a4031803a015c0fd803900060e7402b803301960884a5987cd110203ac3468981010613cc09a85c10c7a1bbc3a6870904f900be02b8033005e05740fd80390442000c09a94b30f9a43dc27d402f805200cc065815d006602040d7401b821241f43789092800706ac00d8003005e007421780c704b6069a001c00300364ed40144003806600740d58003085e031c041800d033e06ba00dc1ab003600be00e80292a7a098200dc00302ba051c00e82ef0489000e0018e550036000c019805701960086063801c8007006c2158cdf245e477c001816f28a201344de8015009d000e94f810519be48bc08880ed0d8a1754100875f004206fc0d580150006337c91784850baa08dc08f868d043e3dbc75782be80432044477401b83122044a8685d504021d7c2d9802e802b03ac30d950d003603ac05d85cf0b5600840ac90d5087a033c061823f0029006e07580db0112057c0b8801b01b602240af88af080a4d7c002950d00ca04a40188783019202a494080ef0256401477a81c5010d04ae029812b1f8228540c782e08153543416f80730152014c0958f7305aa3fea095d54f142d02a60328ef500f604aa018c0db011205c4457840526be16aca8681ff142200c40738f591ba202a4a52412981b622bc30a8065080a4d7c09480310cce3d62094c08906620c9c19a817102be3564202935f0b9e032448890ed05d208e42d581ff0cce1b4435680ad02e6184423e401b8cb61fdc140814b0035036e00280db01d601ec08a80652a1a059477a40db858a001409480db01d6033ca868837076607d480240db82520b1400280330b9e16ac032819701b6011c0218031037217ac23f8749015906e68028ef5038e3e6a0cbc0330b560b1441b812b28e200c48f281b9046219348f4843c82570b8c0194129943e0b1406a8197025204ac1184129858a03540948079019e065c061822502564a02112c5ab087a0a54114801a82530b14002822501aa04a40cbc19705cd04a6067950d0b5620dc09483b303ea3bda112c0052a1a00cc03282ed080e235412a954f04490bb6a868a10858b0b1450f80eb058a0194002950d02ca01ec77a42c581d6173c2d5935f21aa37241e68105052a00f49e64129825204bc1189281058a10f2095c12b0c290ba62d583dd07aa0a5421e40318b56173c0184097a0fa3c34124908080cb0194033830328c64352032c5cf2502) (ReplayFast.packedGroup 6 0x13409d804701ad069e23f824080c701ec50e8a1700c6022c4f7419f9dde3f8c1288fda833b09247f14197a1a242fc1248f2a832b04fc0c8c0af0111062e00b82da831314f478f417b80d605ea0c2c33f0682100c41340ab802e02aa0bdc01724da05e691186da828b3e8c0e3901a820f000403a80c1261e012c28f84bb096212dc0a88609020e051405f850282ef18ec02680a708d9058e03a80c10b4a058c763860908d905d605d81e282e701d4060846f08da002430486071d8e128c0a84107809605144569588817b17fc0618173017a002400391631a9e18142368517020d05ce126918c82e3459423e8605051d00ce01990bc8243048457b416f873629f40b78ace829729a40a58b1882df26bc55a416780d24a4a0b1c0b50182144c0a84161a34e05420aec15d1f4d057e14e82a307364d220aecfa104863e7a0acc39b1edd054e77f905104a240aa092c109024905462d2808100030f54000414b831e062c5714147810a2dda095c2af00090486004869481cb358c2a6803d084e06a43d8405780ae425204dceff049240e2049c52703e5013e06180bf01ca048404d8093017e11c42378299009d048604d8121076202fc09587530aae099a092d027207e40247f5903d0d1e1362090c68d0137026c05f80c300ce01ac090858b0101026e08580bf203a02fc085809b007a07b44c0803f037e051c8a285570cae3fbc7d29051062e20943f588291ffa04940134147817e40e204dc0bf0086026a09ac0090022026a092c3510709047e05f8094809f049427c81d5023d000e027800282670b7400140218042000a02fc05f000501fe03f8002825f0a0c001412d84d6000a095c265000504a612e8002824b56cc001412384e6000a090c7570005047e12c800280a30144001411b839e000a08cc213000501f603e8002822b451c00140fd81fa000a089c185000502f605e8002820f085c00141058376000a081c275000503fe4b8800281f7233c00140f9906e000a07bc17b000503ce30a800281df194c00140ed8892000a075c61b0005039668b800281c7346c00140e19cce000a06fc6610005036eae5800281b3355400140d59a6e000a069d0df0005033e9c0800281974de400140c9a502000a063d0d50005031611880028187172c00140c18bc6000a05fc56d000502ee2b58002816b169c00140af8b9e000a053c4e7000502562f78002811317b400140818bd6000a03ac5e5000501c62d5800280c316a4001405b8aee000a02bd08904a23c52026c5710005010e9d68002807342b47948251219d00ce1248f288037000c2cb858f0bd6000600d80330086000400185770ae205f42b584e702c613b4553927f030e36746c782431b25000600180430066006c2bb857102fa00041f3811509ce001431c82c71b1200e422240438006010c2bb84e7000a01ec6774043800600cc00d85770ae205f427681871b1100e615e8d268067000c00d800107c639ec27680030aee15c4a4b8003248e15ac2738163261e010a00dc00307ce163c10c843d0036509c6ac815f0ad6050c273816309da00e401994712a32010e8b280ac8073000ca13809f1bba33bc1288df280670e9c11d895e805b00b4001401b800615c4001858f087a005c13784570ad64594001858f0432050c1ee843d0086005c13791e908ae491c223801b015900b6273800480371d8c1ee83e30b3a1cf43a480bf06e607ac00d401d9a66000a00dce6519f6091c73040199dfe40e4123902a8007000c075400f8e3a53c2001c00f085e006400e839b0d1a1f2c001400f801e477411e401980360064110800f026a02240ae8033019a0074075827700b5006e00781350112057401980cd0d862be40a38297003500660078033019a007402b8039003206bc1c1804d002e081c0a88f9d02fa0bac80280eb03f21a341dd802d00ea18ba026c04d003900660078033040e015c06680191302007202bc00f0066033409a808902ba015c02dc67f028d015e00e8057035e003c0198403019a0fcc044815d0722463c3ed87b5291207ec381805b27a1015e0078033003a0314075402f808201c2007c0d301d6022408a800f00ae06bc346802f003a0e6c3e580610ea61c2408a810f01f2037c7b980810129018608a802f001e06bc2b3807b0106043c07c8edb24fe097a007c01d022a00bc2ba806f0e06032c007868d07621d4c7ca82b302f206543568060801f0454017857507623e5408a802f056639e411b800f0aea1a341d8918b0ea60454a4f86d509de029c92c4095837e038c1c1800f03bd024680e81c51f91022e27985f2810f55148b14071808e04ea032d497248d018e50d80851439013e2b682648053286c32f8a20804309ecad4400d843a005c006810f004206ac329826301050086006801709ce294400b85c7020612548c787df0f26137c08481ab14ad00360068029276a0082014c00d002e2632006c017006603dc00e914d028e07a42e382f1083600a40d7800d016a0882014c07b19a9005e276801701a600a200bc01709da051c00e82a7001e057420d81030b8e13ac111849503f208349b88e17026900c677b87491dfd006e09a865f0445005e00b84ed01d5005e8ee80310d9e1b3427584ed002e02549fa89bd023223348ae866d013215d42b7800300361b2402782ab02e9006e08c80d5009d)))) (q (q (ReplayFast.packedGroup 6 0x1d2400780ad0286031c02d8391073604240a48fa0801f002405d805b013e0e6c01540098012029c007801100b61a34546400f81760044ad0800900b2028402d8013001e038400f81690029003e008868d0026016405d80112b42003c11381270142020c018843305b500c60978a16803f1a34008400f8022002402c80bb00b6019c8da802b013e515409f842705221a2c3428115001e1e1200ec457248d004e00480590026040c08a401380120044009873d0e86018402c80a100b600ec0b3808906ea164c104868d0a8a3b240f5901a802702ec00895a100b20284009801580ca0332009c05901760044ad08127028a071439e8137027a020a008c059022e016405d927f0481002602c80bb00b60014004801f0022004c03a801524fe0b240e28efc8027002405d927f0026030400e801f0022002402d8005017601340bf8dd3038a33b2009c1910026007c00880bb0012016c0028059009a4e5c9318375043600c40bd80ab007100c6041818d05762e5a00ec0010039007e23f8008802b02ec00488c524da016c002804d00e201d4a4b8e6c802302ec00895a10011004e0a780088023002402c80bb009a00440cf80c100ea00046d0817e8023002405d927e801300440048fc700261cf4008800900b6001402c80bb009a005400f80310092017c041806500f200dc1ba814b007a525c3469250807b0fcc01e806903863edc2198fac80d341dc3e2835918f100de02c80bb0106019402d804d006e0a444d282b910a622447d74065824e089c219818a80bf01340c68b9701162b92024c031003e0054009873d0012016c0028059009a0194024805f0a3605f2032c059017603fc35184270d1a0b3c84f4031817600c40268cc1010a32da018c05b000a01340c6818f0062017c0a38b9680bf004c02c805b000a004439e805f024e04dc0e2818880bf004c02d801f0e7a1d0c00480a1009a1a3404e80ff132e009c1eb853d030a07ac80c403180b600140c68009006202bc2264031809a017c5cb401f8022016c00280bb009a03cc018818d172e007c02fc0851725007e009801100b6001402c873d017600c4024814d01e601340c68b9709e619d4286887d10ba007c03c8252809300f429e909903863ec201ed09d03863ed200fc127026e071429e801e8063017c04140158022016405080bb009a005464482bb1921005602d8009002a0284002818f015e1134635401580b600140508015031a2e0a00ac0a101763262009c01100b20902008c00900b6001402c8015015a03c4008815d038602e2008c01700b6027c026924700ca00f4008801300d2115c071811a802b005c05080bb0106002402d800500b21cf4367868d01ee027c146824f004e1d9c08490190de23282004c0590176016c02680c5002e020c0048031028202b436786d10d1a01b40da801523620124092406d80e601b469840e3a466039a018c03100b6016400280c50012005c09d81c702ea3bea018c059018a002405690172032091c0184009802e02ec02d91b5013e002409f820101c603948cb8695261503960008075018202ec026811102a1038e02d80170581031602d805901c60314168809e818b038c05d80c51ac602bc07240c5a036038c80580590142016c02682411f464ba4076904f0572031c06240ed80761a3424140e380b20b5a062c4330201025e0ce8fde80ef04bc305405981c602ec02d804d01da041c03b8059014e0014553815480b3000403a80c1027e11cc23786090962016203bc0ed000201d406080e30176013403b8427045e05dc0b984b1035d01de07680c1002e02ec02d804d00ee04ccabf407780b603b400b80c101f2038c083804d0286031c1f481712626028405d80f5012e3a4407680750176016c0268473221a11bc3a684b10d3236d4917807706d5025e87e80c9018a0f5c1588f6f26aa28440f5809681f3010448940f5809a4c4c15140ed80b602ec07a80ed015e065407c81339ede3a4411640f9809a06a407a40ed81ea065402680ed084e3a4406940eda79611bc07680f90265065607a804d01d6092a0b6c0470096031a07ac16d01ea016c0ca80470082012c73686e92ad627a20cac04d01ad03d605d805b027e0134abf93130176016c03180f5236a0a7a0b6c04d005e035a071c04d262602ec02d8d1f01c608040db83d307c20cec6d08d871b8625f46e94149846600b2071c2030402013498980bb00b6038c09f819b036a55fc2378073053e029c03140e381c6016c68f859907b616441f0804d2b8a0dcc39e8671032a05b40448149005906560038473279611bc30386c9014e1b4a0b8c0bb009a05c20a7c0bb2b4105167ed82871ddd00e6164819f06ea00e40a78353168d00d6284803482773e7c7d082471db904be084807b1df5026e04d8f0081eb04fc0db836d221a1d32031c0bb00b6069c0ca8063025e0012031c04d034e06ac07a8195018e04ec02d8145072e020c9398391046604bc0318ede832b069c0ca804d035a011c23986050c0e1b220a2c04d00b6069c0d580f524e60514546412f8206018407584cd027e04ba0cac05b032905160a28efc832b01340d386d3025e13040ca40f5a62607645ae840501e906c61c88340835f1694088c8c302221d320d6c0e3035500ce01990ce835702ec0d3804d00b63dbc0db81a981d611ba09dc1a724e6) (q (ReplayFast.packedGroup 5 0x5c0418193014e0dec1d783a907620e740098099272e03bc23e874b0c22181438380d5001e280c50a8a130cde2882009c39d0022000c00480170106064c05385ff00260074010846e803b1d2c46683b10752001c023804b06ce042400e90c320e23ee483c86251252135a00ecfbb20e63d7c863831d176e284c05b8aea802717fc4668017037e1cec293864508ce1e2423880d5004a1ba43bc808d033214cc00982490e69004e11a8f211f723d7402a8fe08023042c00480a70eaa004402093be8023000c93f82668007030c065801300fa02fc021800308ce01bc50f4003803a02fc0678011017e000c00e8099034a008a00ec003017e013c23b82668007047c0098981017e010c061868d0d021a1c36793a3003e195c085813501fa000c089951d1212190c39b80b1007e28441a0801d20fd007e06180fb017e007c39f81810225007e05f901d023e4e8c36786d10d0e1a043468013130202fc021801d28f202cc15681f102b607ca00ec8f5142d00563468753090a026446682a28027017406780c30196005400981a5017e007400f8023a2c61214308860501a20ea408c401f802a030c05f80cb00fa06ca00ec0bf0186032c07d807d030206ca00ac013034201f44c080bf0086013c0ed8643014204b400a8053225e01147c3401588ee1a341334013800602fc008c01103e1003e5ec88b3001d00461d480c301f602fc0658129024601fc3928086801f2f9c5798b51114a2efa004c095000302ec008800100121d24007811700d605e2007c0090e92003c008c0090e92000436e800100121d240b8804d0026016c008820f0e8200cc0cb8767050a02ec98993cb000e0074546829d02be05bcaeb88988023013400487490002004c008804b01ad004e28386dc802300047d1800100121d2436e804d27960074003800100121d043a480bb0026005442991650021007600080090e9202ec02d815900c50056026816d27950046013801103820622009c04d2626000400487470e920e9c0d88063009a4f2c0039571000202ec0178fc701d6020c8b280768023025c777400f8482000605d805b009a030403a8001001e49fc0539165000e05fc10281ff040604aca4b8022801f005c004874900b6003c00880ad1a3e041a008c00900b6013404f83a70039003e0048741004e005c3a387490176016c026800f0022027c1498083014e2a9c0ab815d0dbe004c29e80a880273fac01a90268023003c0048741004e005c3a480bb00b6020c154802d05160924152400f802e00243a480bb00b6013400780ad002201d40608f6f036e11cc23782010c1212c40b04011802e02ec041804d0012) (ReplayFast.packedGroup 4 0x4c10080a70016006400d80bd0aa61b54242863f04d2027c0038165011e414a00dc013001a02bc10080a70006005c06491991a8605ac74880510aba56240984019801a02bc99e8f1124f5004e1ea801a8023000400680af001e029c04080fd016a45a400880190226198c00b86cf001a02bc343868d0025006600692fd25f20322009c003013e54740f380b1142100460008003002e020cad0868d013e028a007c00d002e003c0008423088e0f5429680af0402000c04080fd016a04140c381cb1dc1003e00680a7002e036406d8003001e4bf40b58e91251e000400c400f801a029c00b94d101b2036c001800f08fe00440b580ac80230034211844707aa036406d8201014e058c09089830da9003e074816b023a3c52006c017008a005c08780011ef5002e30887170345001e36880568007000400480170006020c004800f014e0034947916901aa001c36888cd261a0b2c0059291021a000cad08011002606f41ce81f2802707bc39f84ae80231a3400b93a314210036007868d003a0034105900c801b004c00e900d0022002400786d1002e029c50882cb027202940698b49001a00a200ec003001e568400c40138006002400795a1002e064c05380dd0031004608580a0801f000c008800f0ea61d549cb80930131003e00880030012))) (q (ReplayFast.packedGroup 2 0x1d142338fbd04a23eca007ca1f0d1a3ef43a58249090a3ee2003c0070017000406f800c800f00040538011000e002c93f85ff02a5002e0538017000e020c0088001001a02bc00580b50101002e13680a2800f0044000800f001a02bc05380cb000e09b400780010022026c003c00d015e032c00180171caa) (q (ReplayFast.packedGroup 1 0xc002807b00f200340488015143d003603d83a7143d002e00680af0026002c00180a7000a001c03d80790402005c06580fd020a060c0c38131001e) (ReplayFast.packedGroup 0 0x90002005c05380070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35271 : (runProg 6 (evenMask 217) (s35271,get4 s35271 0) p35271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [12] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  intro h16 h20 h23 h39 h40 h44 h46 h62 h80 h87 h88 h100 h103 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3533,(R (R Z7421 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4767,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1529 93),Z5442,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2503 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3716,(R Z7637 u88 88),(R Z164 u20 20)⟩,⟨(R Z985 u87 87),(R Z4937 u20 20),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5697,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z6548,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R u39 (R u23 Z319 23) 39),Z4028,(R u39 (R u23 Z319 23) 39),(R u39 (R u23 Z319 23) 39)⟩,⟨(R u29 Z1266 29),Z5097,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2122 109),Z5994,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2987 124),(R (R Z6787 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z510,(R (R Z4363 u62 62) u126 126),Z510,Z510⟩,⟨Z1419,Z5263,Z1419,Z1419⟩,⟨(R u45 Z2308 45),Z6156,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R Z7080 u16 16) u80 80),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R (R Z7440 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z746 u16 16),(R Z4798 u20 20),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1580 93),Z5480,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z6408,Z2522,Z2522⟩⟩,⟨⟨(R Z193 u100 100),Z3761,(R Z7697 u40 40),(R Z193 u100 100)⟩,⟨(R Z1040 u88 88),Z4979,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z5752 u62 62) u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2753,Z6580,Z2753,Z2753⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4115 u62 62) u126 126),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1329,Z5141,Z1329,Z1329⟩,⟨Z2178,Z6040,Z2178,Z2178⟩,⟨(R u124 Z3031 124),(R Z6849 u44 44),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z545,(R Z4556 u100 100),Z545,Z545⟩,⟨Z1451,(R (R Z5312 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u109 Z2325 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3359,(R (R Z7193 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R (R Z7458 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4854,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5602,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R Z6453 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z270,Z3816,(R Z7776 u44 44),Z270⟩,⟨Z1116,Z5011,Z1116,Z1116⟩,⟨Z1967,(R (R Z5841 u62 62) u126 126),Z1967,Z1967⟩,⟨(R u39 (R u23 Z2806 23) 39),(R Z6636 u44 44),(R u39 (R u23 Z2806 23) 39),(R u39 (R u23 Z2806 23) 39)⟩⟩,⟨⟨(R u65 Z434 65),Z4196,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,(R (R Z5192 u62 62) u126 126),Z1357,Z1357⟩,⟨(R Z2211 u44 44),Z6080,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3088 124),(R (R Z6935 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z567,(R (R Z4687 u62 62) u126 126),Z567,Z567⟩,⟨(R u29 Z1474 29),(R Z5351 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2394 45),(R Z6291 u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3430,(R (R Z7296 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3672,(R (R Z7481 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z927,Z4909,Z927,Z927⟩,⟨Z1723,(R (R Z5652 u62 62) u126 126),Z1723,Z1723⟩,⟨(R u113 Z2602 113),Z6496,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,Z3881,Z293,Z293⟩,⟨(R u23 Z1167 23),Z5064,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R (R u39 Z2001 39) u40 40),Z5942,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨(R u113 Z2921 113),(R Z6757 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z492,(R Z4264 u20 20),Z492,Z492⟩,⟨Z1384,(R (R Z5220 u62 62) u126 126),Z1384,Z1384⟩,⟨Z2240,Z6120,Z2240,Z2240⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7004,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z605,(R Z4741 u100 100),Z605,Z605⟩,⟨(R u93 Z1494 93),(R (R Z5376 u20 20) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46),(R (R Z6314 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46)⟩,⟨Z3465,(R Z7363 u44 44),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z20 65)⟩,⟨(R Z692 u16 16),Z4773,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1552 u126 126),(R (R Z5452 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2508 113),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z172,Z3722,(R (R Z7645 u44 44) u88 88),Z172⟩,⟨Z1018,(R Z4943 u20 20),Z1018,Z1018⟩,⟨Z1822,Z5719,Z1822,Z1822⟩,⟨(R u120 Z2667 120),Z6556,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R Z347 u87 87),Z4051,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1287 93),(R Z5117 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z6008,Z2156,Z2156⟩,⟨Z2999,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z515,(R (R Z4463 u62 62) u126 126),Z515,Z515⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5270 u100 100),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,(R Z7113 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3585,(R (R (R Z7445 u16 16) u40 40) u80 80),(R u1 Z37 1)⟩,⟨Z767,Z4808,Z767,Z767⟩,⟨(R u93 Z1592 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2526 49),Z6416,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,Z7737,(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z4986,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,(R Z5760 u100 100),Z1943,Z1943⟩,⟨(R (R Z2760 u56 56) u62 62),Z6590,(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z380,Z4124,Z380,Z380⟩,⟨Z1341,Z5147,Z1341,Z1341⟩,⟨Z2183,Z6046,Z2183,Z2183⟩,⟨(R u124 Z3035 124),(R Z6861 u40 40),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z550,(R (R (R Z4583 u62 62) u100 100) u126 126),Z550,Z550⟩,⟨(R u124 Z1455 124),(R Z5318 u20 20),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2357 109),Z6256,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3375,(R (R Z7200 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R (R (R Z7462 u16 16) u40 40) u80 80),(R u65 Z69 65)⟩,⟨(R Z904 u20 20),(R Z4861 u100 100),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5608 u100 100),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2558 113),(R Z6458 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z281,Z3843,(R (R Z7797 u40 40) u44 44),Z281⟩,⟨(R Z1143 u88 88),(R (R Z5027 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1972,(R (R Z5855 u62 62) u126 126),Z1972,Z1972⟩,⟨(R (R Z2839 u87 87) u103 103),Z6658,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4210,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,(R Z5197 u20 20),Z1362,Z1362⟩,⟨Z2217,Z6088,Z2217,Z2217⟩,⟨(R u124 Z3098 124),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4702 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1480 29),(R Z5358 u20 20),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2398 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3437,(R (R (R Z7300 u16 16) u44 44) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3679,(R (R Z7486 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z931,Z4915,Z931,Z931⟩,⟨Z1755,Z5658,Z1755,Z1755⟩,⟨(R u113 Z2612 113),(R Z6508 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z297,Z3885,Z297,Z297⟩,⟨(R u23 Z1172 23),(R Z5073 u20 20),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2071,Z5962,Z2071,Z2071⟩,⟨(R u113 Z2934 113),Z6762,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z498,(R Z4292 u20 20),Z498,Z498⟩,⟨Z1396,Z5238,Z1396,Z1396⟩,⟨Z2272,Z6130,Z2272,Z2272⟩,⟨Z3219,(R (R Z7053 u16 16) u80 80),Z3219,Z3219⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4749 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1498 93),(R (R (R Z5401 u20 20) u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2483 u80 80),(R (R (R Z6320 u16 16) u40 40) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3491,(R (R Z7400 u16 16) u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,(R (R (R Z7430 u16 16) u80 80) u88 88),(R u65 Z24 65)⟩,⟨Z714,(R Z4784 u20 20),Z714,Z714⟩,⟨(R u29 Z1556 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z6358,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z179,Z3737,(R Z7654 u88 88),Z179⟩,⟨Z1025,Z4953,Z1025,Z1025⟩,⟨(R Z1842 u44 44),Z5732,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2705,(R Z6570 u40 40),Z2705,Z2705⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4071,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨Z1307,(R (R Z5125 u62 62) u126 126),Z1307,Z1307⟩,⟨(R (R Z2162 u44 44) u46 46),Z6020,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3016,(R Z6820 u88 88),Z3016,Z3016⟩⟩,⟨⟨Z528,(R (R Z4506 u62 62) u126 126),Z528,Z528⟩,⟨(R u124 Z1443 124),Z5279,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2317 109),Z6198,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,(R Z7156 u44 44),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R (R Z7450 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z774 u80 80),Z4831,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1621,Z5587,Z1621,Z1621⟩,⟨(R u49 Z2530 49),Z6426,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3794,(R Z7748 u44 44),Z247⟩,⟨Z1095,Z4993,Z1095,Z1095⟩,⟨Z1951,(R (R (R Z5781 u62 62) u100 100) u126 126),Z1951,Z1951⟩,⟨(R u120 Z2772 120),(R Z6608 u40 40),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4163,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1347,Z5160,Z1347,Z1347⟩,⟨Z2187,Z6060,Z2187,Z2187⟩,⟨Z3043,(R Z6867 u44 44),Z3043,Z3043⟩⟩,⟨⟨Z557,(R (R Z4615 u62 62) u126 126),Z557,Z557⟩,⟨(R u124 Z1459 124),(R Z5340 u20 20),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2364 109),(R Z6264 u40 40),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3394,Z7248,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R (R (R Z7468 u16 16) u44 44) u80 80),Z88⟩,⟨Z908,(R (R Z4874 u62 62) u126 126),Z908,Z908⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5618,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z6464 u40 40) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z285,Z3854,(R (R Z7807 u40 40) u128 128),Z285⟩,⟨(R Z1147 u88 88),Z5046,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1976,Z5883,Z1976,Z1976⟩,⟨(R u120 Z2878 120),Z6674,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z471,Z4232,Z471,Z471⟩,⟨Z1369,(R (R (R Z5206 u20 20) u62 62) u126 126),Z1369,Z1369⟩,⟨Z2223,Z6102,Z2223,Z2223⟩,⟨(R u124 Z3102 124),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z4731 u62 62) u126 126),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1486 93),(R Z5364 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2420 109),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3454,(R (R (R Z7306 u16 16) u80 80) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R Z7532 u44 44),(R u65 Z127 65)⟩,⟨Z936,Z4922,Z936,Z936⟩,⟨(R Z1761 u100 100),(R (R (R Z5670 u62 62) u100 100) u126 126),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2616 113),Z6524,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u23 Z303 23),Z3979,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1204 23),(R Z5081 u20 20),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨Z2956,(R Z6772 u44 44),Z2956,Z2956⟩⟩,⟨⟨Z502,Z4318,Z502,Z502⟩,⟨Z1408,Z5246,Z1408,Z1408⟩,⟨(R u124 Z2280 124),(R Z6138 u40 40),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3237,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z616 u80 80),Z4753,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5411 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2487 u80 80) u128 128),(R (R Z6326 u16 16) u80 80),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3498,(R (R Z7406 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R (R Z7435 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z721 u80 80),(R (R Z4789 u20 20) u100 100),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1566 29),(R Z5472 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),Z6378,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z189 u100 100),Z3756,Z7688,(R Z189 u100 100)⟩,⟨(R Z1036 u88 88),Z4959,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z1880 45),(R (R Z5741 u62 62) u126 126),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2720 113),(R Z6575 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z356,(R Z4084 u100 100),Z356,Z356⟩,⟨Z1322,Z5132,Z1322,Z1322⟩,⟨Z2171,Z6032,Z2171,Z2171⟩,⟨(R u124 Z3026 124),(R Z6831 u40 40),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z541,(R (R Z4545 u62 62) u126 126),Z541,Z541⟩,⟨Z1447,(R (R Z5301 u62 62) u126 126),Z1447,Z1447⟩,⟨(R u109 Z2321 109),(R Z6206 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3351,(R (R Z7189 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R (R (R Z7454 u16 16) u44 44) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4842,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1629 u16 16),Z5597,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2550 113),Z6434,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z263,Z3800,(R Z7770 u40 40),Z263⟩,⟨Z1107,(R Z5002 u100 100),Z1107,Z1107⟩,⟨Z1962,Z5806,Z1962,Z1962⟩,⟨Z2787,(R Z6618 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4184 u62 62) u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1353,Z5177,Z1353,Z1353⟩,⟨Z2204,(R Z6070 u40 40),Z2204,Z2204⟩,⟨(R u124 Z3081 124),(R (R Z6902 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z562,(R (R Z4666 u62 62) u126 126),Z562,Z562⟩,⟨(R u29 Z1470 29),(R Z5345 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6276,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3401,(R Z7258 u44 44),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3652,(R (R Z7475 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z923,(R (R Z4896 u62 62) u126 126),Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5636 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6474 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨(R u23 Z1158 23),Z5058,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u39 Z1995 39),Z5902,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z6716 u16 16) u80 80),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z486,(R (R Z4248 u62 62) u126 126),Z486,Z486⟩,⟨Z1380,Z5211,Z1380,Z1380⟩,⟨Z2236,(R (R Z6110 u16 16) u80 80),Z2236,Z2236⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6994 u44 44),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z595,Z4736,Z595,Z595⟩,⟨(R u93 Z1490 93),(R (R (R Z5371 u20 20) u62 62) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u46 46),(R (R Z6310 u16 16) u80 80),(R (R (R Z2456 u40 40) u44 44) u46 46),(R (R (R Z2456 u40 40) u44 44) u46 46)⟩,⟨Z3460,(R Z7352 u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3708,(R Z7598 u44 44),Z141⟩,⟨Z971,Z4928,Z971,Z971⟩,⟨(R u39 Z1770 39),Z5687,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6538 u40 40),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),Z3991,(R u39 (R u23 Z310 23) 39),(R u39 (R u23 Z310 23) 39)⟩,⟨Z1254,(R Z5092 u100 100),Z1254,Z1254⟩,⟨(R u109 Z2110 109),(R Z5984 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2975 124),(R (R Z6783 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z506,(R Z4332 u100 100),Z506,Z506⟩,⟨Z1412,(R (R Z5256 u62 62) u126 126),Z1412,Z1412⟩,⟨(R Z2290 u100 100),Z6146,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R Z3261 u128 128),(R (R (R Z7074 u16 16) u40 40) u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4758 u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),Z5434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2495 49),(R (R Z6334 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3506,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3536,(R (R (R Z7422 u16 16) u80 80) u128 128),(R u1 Z15 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4768 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),Z5443,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R (R Z6343 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3718,(R Z7638 u88 88),(R Z165 u20 20)⟩,⟨Z986,(R Z4939 u20 20),Z986,Z986⟩,⟨(R Z1815 u100 100),(R (R Z5700 u62 62) u126 126),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2661 120),Z6550,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u39 (R u23 Z320 23) 39),(R (R Z4042 u62 62) u126 126),(R u39 (R u23 Z320 23) 39),(R u39 (R u23 Z320 23) 39)⟩,⟨(R u29 Z1267 29),(R (R Z5100 u62 62) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2133,(R Z5998 u40 40),Z2133,Z2133⟩,⟨(R u124 Z2988 124),(R (R Z6789 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z511,(R Z4431 u100 100),Z511,Z511⟩,⟨Z1425,(R (R Z5266 u62 62) u126 126),Z1425,Z1425⟩,⟨(R u45 Z2309 45),Z6164,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3288 u56 56) u62 62),(R (R (R Z7081 u16 16) u80 80) u128 128),(R (R Z3288 u56 56) u62 62),(R (R Z3288 u56 56) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R (R Z7442 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z747 u16 16),(R Z4803 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1582 93),Z5488,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2523 49),Z6410,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R Z7706 u40 40),(R u1 Z195 1)⟩,⟨(R Z1041 u88 88),Z4980,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5754 u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2756 u56 56) u62 62),Z6582,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4116 u62 62) u126 126),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1330,Z5142,Z1330,Z1330⟩,⟨Z2179,(R (R Z6042 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u124 Z3032 124),(R (R Z6856 u40 40) u44 44),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z546,(R Z4563 u100 100),Z546,Z546⟩,⟨(R u124 Z1452 124),(R Z5314 u20 20),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2326 109),Z6238,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3361,(R (R (R Z7194 u16 16) u40 40) u80 80),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R (R Z7459 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z883,(R (R Z4857 u62 62) u126 126),Z883,Z883⟩,⟨(R (R Z1654 u88 88) u128 128),Z5603,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2555 113),(R Z6454 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z275,Z3823,(R Z7779 u44 44),Z275⟩,⟨Z1119,(R Z5014 u100 100),Z1119,Z1119⟩,⟨Z1968,Z5842,Z1968,Z1968⟩,⟨(R u39 (R u23 Z2807 23) 39),(R Z6640 u44 44),(R u39 (R u23 Z2807 23) 39),(R u39 (R u23 Z2807 23) 39)⟩⟩,⟨⟨(R u65 Z440 65),Z4203,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,(R Z5193 u20 20),Z1358,Z1358⟩,⟨(R Z2212 u44 44),Z6081,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 Z3092 124),(R (R Z6936 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z568,(R (R Z4688 u62 62) u126 126),Z568,Z568⟩,⟨(R u29 Z1475 29),(R Z5352 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2395 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3432,(R (R Z7297 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3674,(R (R (R Z7482 u16 16) u80 80) u128 128),(R u1 Z104 1)⟩,⟨Z928,Z4910,Z928,Z928⟩,⟨Z1735,Z5654,Z1735,Z1735⟩,⟨(R u113 Z2603 113),Z6498,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z294,Z3882,Z294,Z294⟩,⟨(R u23 Z1169 23),Z5067,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨(R (R u39 Z2002 39) u40 40),Z5954,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u113 Z2927 113),Z6758,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,(R Z4268 u20 20),Z495,Z495⟩,⟨Z1385,Z5221,Z1385,Z1385⟩,⟨Z2241,(R Z6122 u88 88),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7016 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z606,Z4742,Z606,Z606⟩,⟨(R u93 Z1495 93),(R (R Z5377 u20 20) u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2466,(R (R Z6315 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3467,(R Z7371 u40 40),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3542,(R (R (R (R Z7426 u16 16) u40 40) u80 80) u88 88),(R u65 Z21 65)⟩,⟨(R (R Z693 u16 16) u46 46),(R Z4774 u100 100),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1553,Z5453,Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z173,Z3724,(R Z7646 u88 88),Z173⟩,⟨Z1019,(R Z4947 u20 20),Z1019,Z1019⟩,⟨Z1828,Z5720,Z1828,Z1828⟩,⟨(R u124 Z2669 124),Z6560,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z348 u103 103),Z4055,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1292 93),Z5118,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6010,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3011,(R Z6799 u44 44),Z3011,Z3011⟩⟩,⟨⟨Z518,Z4470,Z518,Z518⟩,⟨Z1440,(R Z5271 u100 100),Z1440,Z1440⟩,⟨(R u109 Z2314 109),Z6184,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,(R Z7130 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R (R (R Z7446 u16 16) u44 44) u80 80),(R u1 Z38 1)⟩,⟨(R Z771 u80 80),(R (R Z4811 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1595 93),Z5498,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2527 49),(R Z6418 u40 40),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R Z7742 u40 40),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),(R (R Z4989 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5768 u100 100),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u120 Z2763 120),(R (R Z6602 u40 40) u44 44),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z383,(R Z4128 u20 20),Z383,Z383⟩,⟨Z1342,(R Z5150 u100 100),Z1342,Z1342⟩,⟨Z2184,Z6050,Z2184,Z2184⟩,⟨Z3037,(R (R Z6862 u40 40) u128 128),Z3037,Z3037⟩⟩,⟨⟨Z551,(R (R (R Z4584 u62 62) u100 100) u126 126),Z551,Z551⟩,⟨Z1456,(R Z5322 u20 20),Z1456,Z1456⟩,⟨(R u109 Z2359 109),Z6258,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3378,(R (R (R Z7201 u16 16) u80 80) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R (R (R Z7464 u16 16) u40 40) u80 80),(R u65 Z70 65)⟩,⟨(R Z905 u20 20),(R (R (R Z4866 u62 62) u100 100) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5610 u100 100),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2574,(R Z6459 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z282,Z3847,(R (R (R Z7802 u40 40) u44 44) u128 128),Z282⟩,⟨(R Z1144 u88 88),Z5028,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1973,Z5856,Z1973,Z1973⟩,⟨(R u120 Z2867 120),Z6660,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z455,(R Z4215 u100 100),Z455,Z455⟩,⟨Z1363,(R (R Z5198 u20 20) u100 100),Z1363,Z1363⟩,⟨Z2219,Z6090,Z2219,Z2219⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z6940 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z4703 u62 62) u126 126),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1483 29),(R (R (R Z5361 u20 20) u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3439,(R (R Z7301 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3680,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u65 Z118 65)⟩,⟨Z932,(R (R Z4919 u62 62) u126 126),Z932,Z932⟩,⟨Z1756,(R (R Z5661 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z6512,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z298,Z3886,Z298,Z298⟩,⟨(R u23 Z1173 23),(R Z5075 u20 20),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u120 Z2072 120),Z5966,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u113 Z2939 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z499,(R (R (R Z4306 u20 20) u62 62) u126 126),Z499,Z499⟩,⟨Z1402,Z5241,Z1402,Z1402⟩,⟨(R u124 Z2274 124),Z6132,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3232,Z7057,Z3232,Z3232⟩⟩,⟨⟨(R Z613 u80 80),Z4750,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1499 93),(R (R (R Z5406 u20 20) u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R (R Z6322 u16 16) u44 44) u80 80),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3493,(R (R Z7402 u16 16) u80 80),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u65 Z25 65)⟩,⟨(R Z718 u80 80),(R Z4786 u20 20),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1557 29),Z5463,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),Z6362,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z181,Z3738,(R (R Z7659 u88 88) u128 128),Z181⟩,⟨Z1029,Z4954,Z1029,Z1029⟩,⟨(R (R Z1844 u40 40) u44 44),Z5733,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2708 113),(R Z6571 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4075,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1309,Z5126,Z1309,Z1309⟩,⟨Z2164,Z6022,Z2164,Z2164⟩,⟨Z3017,(R (R Z6821 u40 40) u88 88),Z3017,Z3017⟩⟩,⟨⟨Z531,(R (R Z4507 u62 62) u126 126),Z531,Z531⟩,⟨Z1444,(R (R Z5283 u62 62) u126 126),Z1444,Z1444⟩,⟨(R u109 Z2318 109),Z6200,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,(R (R Z7173 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R (R Z7451 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z776,(R (R Z4836 u62 62) u126 126),Z776,Z776⟩,⟨Z1624,Z5589,Z1624,Z1624⟩,⟨(R u49 Z2531 49),Z6428,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z256,Z3795,(R (R Z7753 u44 44) u128 128),Z256⟩,⟨Z1096,Z4997,Z1096,Z1096⟩,⟨Z1954,(R (R (R Z5788 u62 62) u100 100) u126 126),Z1954,Z1954⟩,⟨(R u120 Z2773 120),(R Z6610 u40 40),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z401 u80 80),Z4167,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1348,(R (R Z5163 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2188,Z6062,Z2188,Z2188⟩,⟨Z3044,(R (R Z6886 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z559,(R (R Z4616 u62 62) u126 126),Z559,Z559⟩,⟨Z1460,(R Z5341 u20 20),Z1460,Z1460⟩,⟨(R Z2381 u126 126),(R Z6268 u44 44),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3395,(R Z7250 u44 44),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u1 Z89 1)⟩,⟨Z920,(R (R Z4887 u62 62) u126 126),Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5620,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z6468 u44 44) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z286,Z3855,(R Z7821 u44 44),Z286⟩,⟨(R u23 Z1149 23),(R (R Z5049 u62 62) u126 126),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u39 Z1989 39),Z5886,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6680,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z472,(R (R Z4245 u62 62) u126 126),Z472,Z472⟩,⟨Z1370,(R Z5207 u20 20),Z1370,Z1370⟩,⟨Z2224,Z6104,Z2224,Z2224⟩,⟨(R (R u124 Z3103 124) u128 128),Z6950,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z4732 u62 62) u126 126),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1487 93),(R Z5366 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2421 109),(R (R Z6306 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3455,(R Z7313 u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,Z7533,(R u65 Z128 65)⟩,⟨(R u23 Z953 23),Z4924,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R Z1762 u100 100),(R Z5671 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2617 113),Z6528,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u23 Z306 23),Z3982,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u23 Z1209 23),(R (R (R Z5086 u20 20) u62 62) u126 126),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u45 Z2084 45),Z5978,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z6779 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z503,Z4326,Z503,Z503⟩,⟨Z1409,Z5247,Z1409,Z1409⟩,⟨Z2281,(R Z6140 u40 40),Z2281,Z2281⟩,⟨(R Z3258 u128 128),(R (R Z7071 u16 16) u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z617 u80 80),Z4755,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1503 29),(R (R (R Z5417 u20 20) u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2490 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,(R (R Z7407 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3574,(R (R (R Z7436 u16 16) u40 40) u80 80),(R u65 Z29 65)⟩,⟨Z722,(R Z4790 u20 20),Z722,Z722⟩,⟨(R u29 (R u23 Z1567 23) 29),Z5474,(R u29 (R u23 Z1567 23) 29),(R u29 (R u23 Z1567 23) 29)⟩,⟨(R u113 Z2517 113),Z6382,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3758,(R Z7689 u40 40),(R Z190 u100 100)⟩,⟨(R Z1037 u88 88),Z4960,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5742,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2731,(R Z6576 u44 44),Z2731,Z2731⟩⟩,⟨⟨Z359,Z4095,Z359,Z359⟩,⟨Z1323,(R (R Z5136 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2175,Z6034,Z2175,Z2175⟩,⟨(R u124 Z3028 124),(R Z6840 u40 40),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z542,(R (R Z4546 u62 62) u126 126),Z542,Z542⟩,⟨(R u124 Z1448 124),Z5302,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 Z2322 109),Z6210,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3352,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R (R Z7455 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4847 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1630 u16 16),(R Z5598 u100 100),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2551 113),Z6436,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z265,Z3803,(R Z7772 u40 40),Z265⟩,⟨Z1108,Z5003,Z1108,Z1108⟩,⟨Z1963,(R (R Z5809 u62 62) u126 126),Z1963,Z1963⟩,⟨(R u23 Z2802 23),(R Z6620 u40 40),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4187,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1354,(R (R Z5181 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2205,(R Z6074 u44 44),Z2205,Z2205⟩,⟨(R u124 Z3082 124),(R (R Z6932 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z563,(R (R Z4667 u62 62) u126 126),Z563,Z563⟩,⟨(R u29 Z1471 29),(R Z5346 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2385 45),Z6278,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3403,Z7259,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3654,(R (R Z7476 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z924,(R (R Z4903 u62 62) u126 126),Z924,Z924⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5641 u62 62) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6478 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z290,Z3868,Z290,Z290⟩,⟨(R u23 Z1160 23),Z5060,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u39 Z1996 39),(R Z5907 u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R Z6733 u16 16) u80 80),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z488,Z4251,Z488,Z488⟩,⟨Z1381,Z5213,Z1381,Z1381⟩,⟨Z2237,(R (R Z6112 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6996,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z599,Z4738,Z599,Z599⟩,⟨(R u93 Z1491 93),(R Z5372 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46),(R (R Z6311 u16 16) u80 80),(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46),(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46)⟩,⟨Z3462,(R Z7354 u40 40),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z159,Z3710,(R Z7614 u44 44),Z159⟩,⟨Z972,Z4931,Z972,Z972⟩,⟨Z1789,(R (R Z5691 u62 62) u126 126),Z1789,Z1789⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6540 u40 40),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u23 Z314 23),Z4006,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R u29 Z1255 29),Z5093,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z5988,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2976 124),(R (R Z6784 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z507,Z4334,Z507,Z507⟩,⟨Z1413,Z5257,Z1413,Z1413⟩,⟨(R u45 Z2304 45),Z6148,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3263,(R (R (R Z7075 u16 16) u44 44) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4761,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1526 u62 62),Z5436,(R Z1526 u62 62),(R Z1526 u62 62)⟩,⟨(R u49 Z2496 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3527,(R (R Z7412 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3538,(R (R (R Z7423 u16 16) u80 80) u88 88),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4769,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),Z5447,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2506 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3719,(R Z7643 u88 88),(R Z166 u20 20)⟩,⟨(R Z988 u87 87),(R Z4940 u20 20),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1817 u103 103),(R (R Z5707 u62 62) u126 126),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 Z2663 124),Z6552,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z328,(R (R Z4043 u62 62) u126 126),Z328,Z328⟩,⟨(R u93 Z1281 93),Z5101,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2136,(R Z6002 u44 44),Z2136,Z2136⟩,⟨Z2992,(R (R Z6790 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z512,Z4442,Z512,Z512⟩,⟨(R (R Z1437 u20 20) u60 60),Z5267,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2310 45),Z6170,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3317,(R Z7107 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3581,(R (R (R Z7443 u16 16) u80 80) u128 128),Z35⟩,⟨(R Z748 u16 16),Z4804,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5492 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2524 49),Z6412,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z218,Z3763,(R Z7733 u40 40),Z218⟩,⟨Z1042,(R Z4981 u100 100),Z1042,Z1042⟩,⟨Z1924,(R Z5755 u100 100),Z1924,Z1924⟩,⟨(R Z2757 u56 56),Z6586,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4119,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1331,Z5143,Z1331,Z1331⟩,⟨Z2180,(R (R Z6043 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u124 Z3033 124),(R Z6857 u40 40),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z547,(R Z4564 u100 100),Z547,Z547⟩,⟨Z1453,(R Z5315 u20 20),Z1453,Z1453⟩,⟨(R u109 Z2328 109),Z6252,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3366,(R (R (R Z7195 u16 16) u44 44) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R (R (R Z7460 u16 16) u80 80) u128 128),(R u65 Z67 65)⟩,⟨Z900,Z4858,Z900,Z900⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5606 u62 62) u126 126),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2556 113),(R Z6455 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z276,Z3830,Z7783,Z276⟩,⟨Z1140,(R (R (R Z5019 u62 62) u100 100) u126 126),Z1140,Z1140⟩,⟨Z1969,(R (R Z5845 u62 62) u126 126),Z1969,Z1969⟩,⟨(R u120 Z2815 120),(R Z6648 u44 44),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4204,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1359,(R Z5195 u20 20),Z1359,Z1359⟩,⟨(R Z2214 u44 44),Z6082,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3093 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z573,Z4691,Z573,Z573⟩,⟨(R u29 Z1476 29),(R Z5354 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6295 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3433,(R (R Z7298 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3675,(R (R Z7484 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z929,(R Z4911 u100 100),Z929,Z929⟩,⟨Z1736,Z5656,Z1736,Z1736⟩,⟨(R u113 Z2604 113),Z6500,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z295,Z3883,Z295,Z295⟩,⟨(R u23 Z1170 23),(R (R Z5071 u62 62) u126 126),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u39 Z2003 39),Z5958,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u113 Z2928 113),Z6759,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z496,(R (R Z4274 u20 20) u100 100),Z496,Z496⟩,⟨Z1394,Z5235,Z1394,Z1394⟩,⟨Z2269,(R Z6124 u88 88),Z2269,Z2269⟩,⟨Z3211,(R Z7017 u44 44),Z3211,Z3211⟩⟩,⟨⟨Z607,Z4744,Z607,Z607⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5380 u20 20) u62 62) u100 100) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2472,(R (R Z6316 u16 16) u80 80),Z2472,Z2472⟩,⟨Z3488,(R Z7377 u44 44),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3543,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R u65 Z22 65)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z4782 u62 62) u126 126),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1554 29),Z5457,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z6350,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z175,Z3733,(R (R Z7652 u40 40) u88 88),Z175⟩,⟨Z1023,(R (R (R Z4950 u20 20) u62 62) u126 126),Z1023,Z1023⟩,⟨Z1834,(R (R Z5723 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u124 (R u120 Z2672 120) 124),Z6564,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4056,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨(R u93 Z1293 93),Z5121,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2158 u44 44) u46 46),Z6014,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3012,(R Z6818 u88 88),Z3012,Z3012⟩⟩,⟨⟨Z519,(R Z4475 u100 100),Z519,Z519⟩,⟨Z1441,(R (R (R Z5275 u62 62) u100 100) u126 126),Z1441,Z1441⟩,⟨(R u109 Z2315 109),Z6194,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z7137 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R (R Z7447 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z772 u80 80),Z4812,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1604 u87 87),(R (R Z5501 u62 62) u126 126),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u49 Z2528 49),(R Z6420 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R Z7746 u40 40),(R u65 Z233 65)⟩,⟨(R u93 Z1088 93),Z4990,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R (R Z5772 u62 62) u100 100) u126 126),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u120 Z2764 120),(R (R Z6604 u40 40) u44 44),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z386,(R Z4151 u100 100),Z386,Z386⟩,⟨Z1343,(R (R (R Z5155 u62 62) u100 100) u126 126),Z1343,Z1343⟩,⟨Z2185,(R Z6054 u88 88),Z2185,Z2185⟩,⟨Z3038,(R Z6863 u44 44),Z3038,Z3038⟩⟩,⟨⟨Z555,(R Z4587 u100 100),Z555,Z555⟩,⟨(R u124 Z1457 124),(R (R (R Z5325 u20 20) u62 62) u126 126),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2360 109),Z6260,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3392,(R Z7228 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R (R (R Z7466 u16 16) u40 40) u80 80),(R u65 Z71 65)⟩,⟨(R Z906 u20 20),(R Z4867 u100 100),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1659,(R (R (R Z5615 u62 62) u100 100) u126 126),Z1659,Z1659⟩,⟨Z2575,(R Z6460 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z283,Z3850,(R Z7804 u40 40),Z283⟩,⟨(R Z1145 u88 88),(R (R Z5040 u62 62) u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1974,(R (R Z5862 u62 62) u126 126),Z1974,Z1974⟩,⟨(R u120 Z2869 120),Z6662,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z459,Z4227,Z459,Z459⟩,⟨Z1364,(R Z5199 u20 20),Z1364,Z1364⟩,⟨Z2220,Z6094,Z2220,Z2220⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z6941 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z4704 u62 62) u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1484 93),(R Z5362 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3451,(R (R Z7303 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3682,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u65 Z125 65)⟩,⟨Z933,Z4920,Z933,Z933⟩,⟨(R Z1759 u100 100),Z5662,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2614 113),Z6516,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z299,Z3888,Z299,Z299⟩,⟨(R u23 Z1174 23),(R Z5077 u20 20),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨(R u120 Z2076 120),(R (R Z5970 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2942,Z6768,Z2942,Z2942⟩⟩,⟨⟨Z500,(R (R (R Z4307 u20 20) u62 62) u126 126),Z500,Z500⟩,⟨Z1406,Z5242,Z1406,Z1406⟩,⟨Z2275,Z6134,Z2275,Z2275⟩,⟨Z3234,(R Z7061 u44 44),Z3234,Z3234⟩⟩,⟨⟨(R Z614 u80 80),Z4751,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1500,(R Z5407 u20 20),Z1500,Z1500⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R (R Z6323 u16 16) u44 44) u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3495,(R (R (R Z7403 u16 16) u40 40) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R u65 Z26 65)⟩,⟨(R Z719 u80 80),(R Z4787 u20 20),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 (R u23 Z1564 23) 29),(R Z5464 u100 100),(R u29 (R u23 Z1564 23) 29),(R u29 (R u23 Z1564 23) 29)⟩,⟨(R u113 Z2514 113),Z6366,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z184,Z3739,(R (R Z7667 u44 44) u88 88),Z184⟩,⟨Z1030,Z4955,Z1030,Z1030⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5736 u62 62) u126 126),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2713 113),(R Z6572 u40 40),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,Z4078,Z353,Z353⟩,⟨Z1310,Z5127,Z1310,Z1310⟩,⟨Z2166,Z6024,Z2166,Z2166⟩,⟨Z3018,(R (R Z6822 u44 44) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z536,Z4511,Z536,Z536⟩,⟨Z1445,Z5284,Z1445,Z1445⟩,⟨(R u109 Z2319 109),(R Z6202 u40 40),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,(R Z7180 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4837,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1627 u16 16),Z5593,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2532 49),Z6430,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z261,Z3797,Z7755,Z261⟩,⟨Z1098,(R (R Z5000 u62 62) u126 126),Z1098,Z1098⟩,⟨Z1957,(R (R Z5800 u62 62) u126 126),Z1957,Z1957⟩,⟨(R u120 Z2776 120),(R Z6614 u40 40),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4182 u62 62) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1349,Z5172,Z1349,Z1349⟩,⟨Z2189,Z6064,Z2189,Z2189⟩,⟨Z3051,Z6892,Z3051,Z3051⟩⟩,⟨⟨Z560,Z4619,Z560,Z560⟩,⟨(R u29 Z1468 29),(R (R Z5342 u20 20) u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z6270,Z2382,Z2382⟩,⟨Z3397,Z7255,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R (R (R Z7472 u16 16) u44 44) u80 80),(R u1 Z90 1)⟩,⟨Z921,Z4888,Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5623 u62 62) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6470 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z287,Z3857,Z287,Z287⟩,⟨(R u23 Z1154 23),(R (R Z5056 u62 62) u126 126),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u39 Z1990 39),(R (R Z5894 u16 16) u80 80),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6692,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z475,(R (R Z4246 u62 62) u126 126),Z475,Z475⟩,⟨Z1374,Z5209,Z1374,Z1374⟩,⟨Z2231,Z6106,Z2231,Z2231⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z6951 u40 40),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z593,Z4733,Z593,Z593⟩,⟨(R u93 Z1488 93),(R Z5367 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),(R (R Z6308 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3456,(R (R Z7336 u44 44) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3688,(R Z7550 u44 44),(R u65 Z129 65)⟩,⟨(R Z960 u20 20),Z4926,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1763,Z5674,Z1763,Z1763⟩,⟨Z2628,Z6534,Z2628,Z2628⟩⟩,⟨⟨(R u23 Z308 23),Z3983,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1215,(R Z5087 u20 20),Z1215,Z1215⟩,⟨(R u45 Z2090 45),Z5980,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z504,Z4328,Z504,Z504⟩,⟨Z1410,(R Z5248 u100 100),Z1410,Z1410⟩,⟨(R u124 Z2284 124),(R Z6142 u44 44),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R Z3259 u128 128),(R (R Z7072 u16 16) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z618,Z4756,Z618,Z618⟩,⟨(R u29 Z1505 29),Z5431,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),(R (R Z6330 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3503,(R (R Z7409 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,(R (R (R Z7437 u16 16) u44 44) u80 80),(R u65 Z30 65)⟩,⟨Z724,(R Z4792 u20 20),Z724,Z724⟩,⟨(R u29 (R u23 Z1568 23) 29),Z5476,(R u29 (R u23 Z1568 23) 29),(R u29 (R u23 Z1568 23) 29)⟩,⟨(R u113 Z2519 113),Z6386,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3759,Z7695,(R Z191 u100 100)⟩,⟨(R Z1038 u88 88),(R (R Z4964 u62 62) u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1905 109),(R (R Z5745 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6578,Z2734,Z2734⟩⟩,⟨⟨Z365,(R (R Z4113 u62 62) u126 126),Z365,Z365⟩,⟨Z1327,Z5137,Z1327,Z1327⟩,⟨Z2176,Z6036,Z2176,Z2176⟩,⟨(R u124 Z3029 124),(R Z6841 u44 44),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z543,(R (R Z4547 u62 62) u126 126),Z543,Z543⟩,⟨(R u124 Z1449 124),(R (R Z5305 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2323 109),Z6212,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3355,(R (R Z7191 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R (R Z7456 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4850,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1631 u16 16),Z5599,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2552 113),Z6440,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z3811,(R Z7774 u40 40),Z267⟩,⟨Z1111,Z5005,Z1111,Z1111⟩,⟨Z1965,Z5810,Z1965,Z1965⟩,⟨(R u39 (R u23 Z2803 23) 39),(R Z6624 u40 40),(R u39 (R u23 Z2803 23) 39),(R u39 (R u23 Z2803 23) 39)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4192 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,Z5182,Z1355,Z1355⟩,⟨Z2209,(R Z6076 u44 44),Z2209,Z2209⟩,⟨(R u124 Z3086 124),(R (R Z6933 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z564,(R (R Z4668 u62 62) u126 126),Z564,Z564⟩,⟨(R u29 Z1472 29),(R Z5347 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2386 45),Z6280,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3422,(R Z7272 u44 44),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R (R Z7477 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z925,Z4904,Z925,Z925⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5642,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6480 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z291,Z3875,Z291,Z291⟩,⟨(R u23 Z1164 23),Z5061,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R (R u39 Z1998 39) u40 40),Z5915,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z6749 u16 16) u80 80),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z489,(R Z4254 u20 20),Z489,Z489⟩,⟨Z1382,Z5215,Z1382,Z1382⟩,⟨Z2238,Z6114,Z2238,Z2238⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7002 u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z600,Z4739,Z600,Z600⟩,⟨(R u93 Z1492 93),(R (R Z5373 u20 20) u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R Z6312 u16 16) u80 80),(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,⟨Z3463,Z7356,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3712,(R Z7634 u88 88),(R Z162 u20 20)⟩,⟨Z982,(R (R Z4935 u62 62) u126 126),Z982,Z982⟩,⟨(R (R Z1812 u100 100) u103 103),Z5692,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R Z6544 u44 44),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u39 (R u23 Z316 23) 39),Z4023,(R u39 (R u23 Z316 23) 39),(R u39 (R u23 Z316 23) 39)⟩,⟨(R u29 Z1260 29),Z5095,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2116 109),Z5990,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2982,(R (R (R Z6785 u16 16) u40 40) u80 80),Z2982,Z2982⟩⟩,⟨⟨Z508,Z4336,Z508,Z508⟩,⟨Z1414,Z5259,Z1414,Z1414⟩,⟨(R u45 Z2305 45),Z6150,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3274,(R (R Z7076 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4763,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1527 93),Z5437,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3528,(R (R (R Z7416 u16 16) u44 44) u80 80),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3539,(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z19 65)⟩,⟨Z671,Z4772,Z671,Z671⟩,⟨(R u93 Z1534 93),Z5448,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3721,(R (R Z7644 u40 40) u88 88),(R Z167 u20 20)⟩,⟨Z1017,(R Z4941 u20 20),Z1017,Z1017⟩,⟨Z1821,(R (R (R Z5715 u62 62) u100 100) u126 126),Z1821,Z1821⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6554,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z331,Z4047,Z331,Z331⟩,⟨(R u93 Z1286 93),Z5116,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2144,(R Z6004 u44 44),Z2144,Z2144⟩,⟨(R Z2997 u126 126),(R (R Z6791 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z513,(R (R Z4462 u62 62) u126 126),Z513,Z513⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5268 u100 100),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z6174 u16 16) u80 80),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3318,(R (R Z7111 u44 44) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3582,(R (R Z7444 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z750,Z4806,Z750,Z750⟩,⟨(R u93 Z1591 93),Z5493,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2525 49),Z6414,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R Z7734 u44 44),(R u65 Z221 65)⟩,⟨(R u29 (R u23 Z1044 23) 29),Z4985,(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1931,(R (R (R Z5759 u62 62) u100 100) u126 126),Z1931,Z1931⟩,⟨(R (R Z2758 u56 56) u62 62),Z6588,(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z4123,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1336,(R (R Z5146 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2182,(R (R Z6044 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 Z3034 124),(R Z6859 u40 40),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z548,(R (R (R Z4582 u62 62) u100 100) u126 126),Z548,Z548⟩,⟨(R u124 Z1454 124),(R Z5316 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u109 Z2356 109),Z6254,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3368,(R (R Z7196 u16 16) u80 80),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R (R (R (R Z7461 u16 16) u40 40) u44 44) u80 80),(R u65 Z68 65)⟩,⟨Z901,(R Z4859 u100 100),Z901,Z901⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5607,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2557 113),(R Z6456 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z277,Z3842,Z7784,Z277⟩,⟨(R Z1142 u88 88),Z5023,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1971,(R (R Z5852 u62 62) u126 126),Z1971,Z1971⟩,⟨(R u120 Z2818 120),Z6654,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4207,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1360,(R Z5196 u20 20),Z1360,Z1360⟩,⟨Z2215,Z6086,Z2215,Z2215⟩,⟨(R u124 Z3094 124),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z579,(R (R Z4701 u62 62) u126 126),Z579,Z579⟩,⟨(R u29 Z1477 29),(R Z5357 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6298 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3434,(R (R (R Z7299 u16 16) u40 40) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u65 Z116 65)⟩,⟨Z930,Z4912,Z930,Z930⟩,⟨Z1737,Z5657,Z1737,Z1737⟩,⟨(R u113 Z2605 113),(R Z6504 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨(R u23 Z1171 23),Z5072,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u120 Z2070 120),Z5960,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u113 Z2933 113),Z6761,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z497,(R (R Z4276 u20 20) u100 100),Z497,Z497⟩,⟨Z1395,Z5236,Z1395,Z1395⟩,⟨(R u124 Z2271 124),Z6128,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3216,(R (R Z7038 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨Z611,Z4745,Z611,Z611⟩,⟨(R u93 Z1497 93),(R (R (R Z5388 u20 20) u62 62) u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2482 u128 128),(R (R (R Z6318 u16 16) u40 40) u80 80),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3489,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u65 Z23 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4783,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 (R u23 Z1555 23) 29),Z5459,(R u29 (R u23 Z1555 23) 29),(R u29 (R u23 Z1555 23) 29)⟩,⟨(R u113 Z2511 113),(R Z6354 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z178,Z3735,(R (R Z7653 u44 44) u88 88),Z178⟩,⟨Z1024,(R Z4951 u20 20),Z1024,Z1024⟩,⟨(R (R Z1840 u40 40) u44 44),Z5724,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2682 49),(R Z6568 u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R Z4060 u20 20),(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1304,Z5122,Z1304,Z1304⟩,⟨(R (R Z2159 u44 44) u46 46),Z6016,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3015,(R Z6819 u88 88),Z3015,Z3015⟩⟩,⟨⟨Z522,Z4487,Z522,Z522⟩,⟨Z1442,(R Z5276 u100 100),Z1442,Z1442⟩,⟨(R u109 Z2316 109),Z6196,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3328,(R Z7138 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R (R Z7449 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),Z4827,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R (R Z5508 u62 62) u126 126),Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R Z6424 u44 44),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3793,(R (R Z7747 u40 40) u128 128),Z244⟩,⟨(R Z1091 u87 87),Z4991,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R (R Z5777 u62 62) u100 100) u126 126),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2770,(R Z6606 u40 40),Z2770,Z2770⟩⟩,⟨⟨Z392,(R Z4152 u100 100),Z392,Z392⟩,⟨Z1344,Z5158,Z1344,Z1344⟩,⟨Z2186,Z6058,Z2186,Z2186⟩,⟨Z3042,(R Z6866 u44 44),Z3042,Z3042⟩⟩,⟨⟨Z556,(R (R Z4614 u62 62) u126 126),Z556,Z556⟩,⟨(R u124 Z1458 124),(R Z5326 u20 20),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2362 109),(R Z6262 u40 40),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3393,(R Z7240 u40 40),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z87,Z3641,(R (R (R (R Z7467 u16 16) u40 40) u80 80) u128 128),Z87⟩,⟨(R Z907 u20 20),Z4871,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5616 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z6462 u40 40) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z284,Z3852,(R Z7806 u40 40),Z284⟩,⟨Z1146,(R (R Z5045 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1975,(R (R Z5868 u62 62) u126 126),Z1975,Z1975⟩,⟨(R u120 Z2872 120),Z6666,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z460,Z4231,Z460,Z460⟩,⟨Z1368,(R Z5203 u20 20),Z1368,Z1368⟩,⟨Z2222,Z6096,Z2222,Z2222⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z6944 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4730 u62 62) u126 126),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u93 Z1485 93),(R (R Z5363 u20 20) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3452,(R (R Z7305 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R Z7501 u88 88),(R u65 Z126 65)⟩,⟨Z934,(R Z4921 u20 20),Z934,Z934⟩,⟨(R Z1760 u100 100),(R Z5666 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2615 113),Z6520,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3889,Z300,Z300⟩,⟨(R u23 Z1203 23),(R Z5079 u20 20),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5972 u16 16) u80 80),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z2946,(R Z6771 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z501,(R (R (R Z4308 u20 20) u62 62) u126 126),Z501,Z501⟩,⟨Z1407,(R (R Z5245 u62 62) u126 126),Z1407,Z1407⟩,⟨(R u124 Z2278 124),Z6136,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3235,(R (R Z7069 u16 16) u80 80),Z3235,Z3235⟩⟩,⟨⟨Z615,(R Z4752 u20 20),Z615,Z615⟩,⟨(R u29 Z1501 29),(R (R (R Z5410 u20 20) u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2486 u80 80) u128 128),(R (R (R Z6324 u16 16) u44 44) u80 80),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3496,(R (R (R Z7404 u16 16) u44 44) u80 80),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3570,(R (R Z7434 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z720 u80 80),(R Z4788 u20 20),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1565 29),(R (R (R Z5471 u62 62) u100 100) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),Z6368,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z188,Z3741,(R (R Z7671 u44 44) u88 88),Z188⟩,⟨Z1031,Z4957,Z1031,Z1031⟩,⟨(R u45 Z1879 45),Z5737,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2719 113),(R Z6574 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,(R Z4083 u100 100),Z354,Z354⟩,⟨Z1321,Z5129,Z1321,Z1321⟩,⟨Z2170,Z6030,Z2170,Z2170⟩,⟨(R Z3023 u60 60),(R Z6823 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z539,Z4535,Z539,Z539⟩,⟨(R u124 Z1446 124),(R (R Z5296 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2320 109),(R Z6204 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3339,(R (R Z7188 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R (R (R Z7453 u16 16) u40 40) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4838,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1628,(R (R Z5596 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u113 Z2549 113),Z6432,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z262,Z3799,(R (R Z7769 u40 40) u44 44),Z262⟩,⟨Z1106,Z5001,Z1106,Z1106⟩,⟨Z1961,(R (R Z5805 u62 62) u126 126),Z1961,Z1961⟩,⟨(R Z2785 u126 126),(R Z6616 u40 40),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4183 u62 62) u126 126),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1350,(R (R Z5176 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2203,Z6066,Z2203,Z2203⟩,⟨(R u124 Z3080 124),Z6896,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z561,Z4651,Z561,Z561⟩,⟨(R u29 Z1469 29),(R Z5343 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),Z6272,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3399,(R Z7256 u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R (R (R (R Z7473 u16 16) u44 44) u80 80) u128 128),(R u1 Z91 1)⟩,⟨Z922,(R (R Z4892 u62 62) u126 126),Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5632,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6472 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z288,Z3861,Z288,Z288⟩,⟨(R u23 Z1155 23),(R Z5057 u20 20),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u39 Z1994 39),Z5899,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6696,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z478,(R (R Z4247 u62 62) u126 126),Z478,Z478⟩,⟨Z1377,Z5210,Z1377,Z1377⟩,⟨Z2235,Z6108,Z2235,Z2235⟩,⟨Z3105,(R Z6971 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z594,Z4734,Z594,Z594⟩,⟨(R u93 Z1489 93),(R Z5368 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R (R Z6309 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3458,(R Z7345 u40 40),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,Z7578,(R u65 Z130 65)⟩,⟨Z970,(R Z4927 u100 100),Z970,Z970⟩,⟨Z1765,(R (R Z5678 u62 62) u126 126),Z1765,Z1765⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6536,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u39 Z309 39),Z3990,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R Z1227 u20 20) u56 56),Z5089,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u45 Z2095 45),(R Z5982 u88 88),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2970 u60 60),(R (R Z6782 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z505,(R Z4329 u100 100),Z505,Z505⟩,⟨Z1411,Z5249,Z1411,Z1411⟩,⟨(R u124 Z2287 124),(R Z6144 u44 44),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z3260 u128 128),(R (R Z7073 u16 16) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4757,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1506 29),Z5432,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2493 49),(R (R Z6331 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3505,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3577,(R (R Z7438 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z745 u16 16),(R (R (R Z4797 u20 20) u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z5479 u62 62) u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),(R Z6402 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3760,(R Z7696 u128 128),(R Z192 u100 100)⟩,⟨Z1039,Z4965,Z1039,Z1039⟩,⟨(R u109 Z1906 109),Z5746,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2744,Z6579,Z2744,Z2744⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4114 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1328,Z5139,Z1328,Z1328⟩,⟨Z2177,Z6038,Z2177,Z2177⟩,⟨(R u124 Z3030 124),(R Z6848 u40 40),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z544,(R (R Z4548 u62 62) u126 126),Z544,Z544⟩,⟨Z1450,Z5306,Z1450,Z1450⟩,⟨(R u109 Z2324 109),Z6218,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3357,(R (R Z7192 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R (R Z7457 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4852,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1632 u16 16),Z5601,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2553 113),(R Z6452 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z268,Z3813,(R (R Z7775 u40 40) u128 128),Z268⟩,⟨Z1114,(R (R Z5010 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1966,(R (R Z5816 u62 62) u126 126),Z1966,Z1966⟩,⟨(R u23 Z2805 23),(R Z6632 u44 44),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z429,Z4194,Z429,Z429⟩,⟨Z1356,(R (R Z5185 u62 62) u126 126),Z1356,Z1356⟩,⟨(R Z2210 u44 44),Z6078,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3087 124),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z565,(R (R Z4686 u62 62) u126 126),Z565,Z565⟩,⟨(R u29 Z1473 29),(R (R (R Z5350 u20 20) u62 62) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6288,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3427,(R (R (R Z7295 u16 16) u80 80) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3671,(R (R (R Z7478 u16 16) u80 80) u128 128),(R u1 Z102 1)⟩,⟨Z926,Z4906,Z926,Z926⟩,⟨Z1712,(R (R Z5645 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2591 49),Z6494,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,Z3880,Z292,Z292⟩,⟨(R u23 Z1165 23),Z5062,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R (R u39 Z1999 39) u40 40),Z5939,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R u49 Z2895 49),(R Z6756 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,(R Z4256 u20 20),Z491,Z491⟩,⟨Z1383,Z5216,Z1383,Z1383⟩,⟨Z2239,Z6118,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7003,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z601,Z4740,Z601,Z601⟩,⟨(R u93 Z1493 93),(R (R Z5375 u20 20) u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u46 46),(R (R Z6313 u16 16) u80 80),(R (R (R Z2459 u16 16) u40 40) u46 46),(R (R (R Z2459 u16 16) u40 40) u46 46)⟩,⟨Z3464,(R Z7362 u40 40),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z163,Z3715,(R (R Z7636 u44 44) u88 88),Z163⟩,⟨(R Z983 u87 87),Z4936,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5696 u62 62) u126 126),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6546,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u23 Z317 23),Z4027,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R u29 Z1261 29),Z5096,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2121 109),Z5992,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2986 124),(R (R (R Z6786 u16 16) u44 44) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z509,(R (R Z4362 u62 62) u126 126),Z509,Z509⟩,⟨Z1416,Z5262,Z1416,Z1416⟩,⟨(R u45 Z2306 45),Z6154,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R Z7078 u16 16) u80 80),(R (R (R Z3285 u56 56) u60 60) u62 62),(R (R (R Z3285 u56 56) u60 60) u62 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4766 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5441 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2499 49),(R (R Z6341 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3531,(R (R Z7419 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35271 ok35271)
