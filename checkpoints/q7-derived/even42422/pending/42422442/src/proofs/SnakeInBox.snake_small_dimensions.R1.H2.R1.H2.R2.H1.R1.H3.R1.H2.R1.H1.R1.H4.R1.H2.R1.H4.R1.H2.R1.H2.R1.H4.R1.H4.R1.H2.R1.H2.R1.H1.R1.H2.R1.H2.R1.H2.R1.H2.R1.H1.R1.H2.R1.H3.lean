import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s28439 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 954862082686738484) (lf 90119) (lf 90119)) (node (lf 1450033) (lf 5235081256) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 1153030365385375752) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 1071984269159415896) (lf 16577781943) (lf 16577781943))) (node (node (lf 918828891648401546) (lf 684626310882066448) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9002857884217955877012) (lf 8264952088618760306734) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134471) (lf 9002803822876323872788) (lf 14430134471) (lf 14430134471)) (lf 3244321)) (node (node (lf 117659959230610) (lf 7822284257551779889168) (lf 117659959230610) (lf 117659959230610)) (node (lf 8389140541) (lf 8265105214304626065460) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 7674674288259443916838) (lf 6510338135) (lf 6510338135)) (lf 3391835)) (node (node (lf 22542605918217) (lf 7084369463003828371480) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 8265105227498765598796) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 1153035866164822072) (lf 16040943787) (lf 16040943787)) (lf 1134996725959720976))) (node (node (node (lf 9463472261) (lf 105558351306816) (lf 9463472261) (lf 9463472261)) (node (lf 3288702993) (lf 7084333445201925619756) (lf 3288702993) (lf 3288702993)) (node (lf 14430134419) (lf 6789068428839538032652) (lf 14430134419) (lf 14430134419)) (lf 14020088513050675347548)) (node (node (lf 5435957257) (lf 819734300642836496) (lf 5435957257) (lf 5435957257)) (node (lf 16577388711) (lf 918829986596061230) (lf 16577388711) (lf 16577388711)) (node (lf 5973385289) (lf 1153030366190682132) (lf 5973385289) (lf 5973385289)) (lf 3391797)) (node (node (lf 101715094446217) (lf 1008885487811280912) (lf 101715094446217) (lf 101715094446217)) (node (lf 4228309039) (lf 7822338321638029361206) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 7674674293757002055728) (lf 1892581) (lf 1892581)) (lf 3441009)) (node (node (lf 8633859947400709554314) (lf 954846689523990552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 1107994368239648838) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 8707755023276515573828) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 83568118751256))) (node (node (node (lf 40134926016521) (lf 116561319460936) (lf 40134926016521) (lf 40134926016521)) (node (lf 3691421747) (lf 7084369473998944649260) (lf 3691421747) (lf 3691421747)) (node (lf 119311307530389) (lf 1044936278015410188) (lf 119311307530389) (lf 119311307530389)) (lf 17249001711)) (node (node (lf 1220755) (lf 7822194185559232315408) (lf 1220755) (lf 1220755)) (node (lf 3825639465) (lf 8265096203806836424750) (lf 3825639465) (lf 3825639465)) (node (lf 761939) (lf 8707610890496253411364) (lf 761939) (lf 761939)) (lf 3522881)) (node (node (lf 303139) (lf 963853888912687128) (lf 303139) (lf 303139)) (node (lf 614467) (lf 954868679756546112) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 8707755012281399296048) (lf 7852564517) (lf 7852564517)) (lf 3416479)) (node (node (lf 130303739125925) (lf 8265105198911463276568) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323533) (lf 7969732104954111623176) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657385143260282928) (lf 7969930297422576746566) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 98966985670696))) (node (node (node (lf 3020005387) (lf 117653516173379) (lf 3020005387) (lf 3020005387)) (node (lf 101716973740197) (lf 8265060173910305767468) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002017000365523092) (lf 9002983962463372509196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3383707)) (node (node (lf 117110136316053) (lf 810727102998806544) (lf 117110136316053) (lf 117110136316053)) (node (lf 516157) (lf 98961281581108) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 1044953871812329508) (lf 6510321741) (lf 6510321741)) (lf 3359055)) (node (node (lf 1026919682631049378) (lf 783709902878392344) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1026932878448541828) (lf 8265105220901695832128) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638257831) (lf 1153055656837546032) (lf 15638257831) (lf 15638257831)) (lf 864780748316999696)) (node (node (lf 1433647) (lf 98961281417256) (lf 1433647) (lf 1433647)) (node (lf 12322848423588720623686) (lf 9002803816279254106120) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 134706483601589) (lf 140753059233862) (lf 134706483601589) (lf 134706483601589)) (lf 1008913530458210348)))) (node (node (node (node (lf 1335429) (lf 1008913530995081268) (lf 1335429) (lf 1335429)) (node (lf 3288719405) (lf 138546787188776) (lf 3288719405) (lf 3288719405)) (node (lf 6510223377) (lf 1153035862943596552) (lf 6510223377) (lf 6510223377)) (node (lf 7986913337) (lf 1153051261475323992) (lf 7986913337) (lf 7986913337))) (node (node (lf 11745239179) (lf 6715299469142098378768) (lf 11745239179) (lf 11745239179)) (node (lf 11437260579666835947558) (lf 7527091332868290822190) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 1777753) (lf 1044936278552281108) (lf 1777753) (lf 1777753)) (lf 3424553)) (node (node (lf 5972893717) (lf 79170072281104) (lf 5972893717) (lf 5972893717)) (node (lf 499757) (lf 7527136373262611120182) (lf 499757) (lf 499757)) (node (lf 6510288977) (lf 9002839861568947552294) (lf 6510288977) (lf 6510288977)) (lf 3539291)) (node (node (lf 31339370061861) (lf 7822239225953552613400) (lf 31339370061861) (lf 31339370061861)) (node (lf 48933703852041) (lf 1135023662652096590) (lf 48933703852041) (lf 48933703852041)) (node (lf 8389501005) (lf 1062977067757174840) (lf 8389501005) (lf 8389501005)) (lf 878296495538143256))) (node (node (node (lf 10000375941) (lf 963875879145463872) (lf 10000375941) (lf 10000375941)) (node (lf 4362477585) (lf 7822203208151649861676) (lf 4362477585) (lf 4362477585)) (node (lf 64327403610181) (lf 6789140486433576091660) (lf 64327403610181) (lf 64327403610181)) (lf 114852565098911132447113276)) (node (node (lf 9731940489) (lf 79170072018960) (lf 9731940489) (lf 9731940489)) (node (lf 31339772813353) (lf 1008901980485648430) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288921) (lf 1044953870738587668) (lf 6510288921) (lf 6510288921)) (lf 3408183)) (node (node (lf 172045) (lf 9298113855443775946768) (lf 172045) (lf 172045)) (node (lf 11806208975238779568176) (lf 954863182198456374) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 9002839867066505691184) (lf 1876131) (lf 1876131)) (lf 3539313)) (node (node (lf 59926672416781) (lf 918817892102406168) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 7674476113383164837896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135037413527748780) (lf 1044949475913236548) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 954870333587488792))) (node (node (node (lf 79791760605869319544422404) (lf 123158389325896) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12282388627) (lf 8264961094718503436332) (lf 12282388627) (lf 12282388627)) (node (lf 134705007239381) (lf 8707745985290935238668) (lf 134705007239381) (lf 134705007239381)) (lf 2015470)) (node (node (lf 1728659) (lf 6641611572038928285712) (lf 1728659) (lf 1728659)) (node (lf 4362543129) (lf 9298167915131978907694) (lf 4362543129) (lf 4362543129)) (node (lf 778315) (lf 7969786163542802956324) (lf 778315) (lf 778315)) (lf 3162439)) (node (node (lf 1400995) (lf 6641602569237720039448) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 918839882334961728) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 7969930285327948841008) (lf 15638241477) (lf 15638241477)) (lf 3539325)) (node (node (lf 130304007577765) (lf 864785690750451752) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629901) (lf 1153011673687425032) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 9002947965552190685254) (lf 16443662547) (lf 16443662547)) (lf 123156241842216))) (node (node (node (lf 3020005381) (lf 963886874261880899) (lf 3020005381) (lf 3020005381)) (node (lf 134702322573461) (lf 7896161321232462676012) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151174) (lf 9003074034455920082956) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293449)) (node (node (lf 954862087250813074) (lf 9297969740255699828752) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 516139) (lf 1135006070465953844) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 9003074047650059616292) (lf 8389369941) (lf 8389369941)) (lf 3490127)) (node (node (lf 1368103) (lf 7895990173451506008088) (lf 1368103) (lf 1368103)) (node (lf 47834057990151) (lf 963882476215304264) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 1044942878038065208) (lf 16577781959) (lf 16577781959)) (lf 107212047974416)) (node (node (lf 11142328842871013457958) (lf 1135006070465789992) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12322920488879339946054) (lf 7969822176946659196936) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 134705544077493) (lf 8781623070961850581072) (lf 134705544077493) (lf 134705544077493)) (lf 107214061240366)))) (node (node (node (node (lf 1597579) (lf 954863182198366262) (lf 1597579) (lf 1597579)) (node (lf 35737416622097) (lf 123151745400872) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027423888) (lf 9002983960264349253640) (lf 14027423888) (lf 14027423888)) (node (lf 206716105818168) (lf 1108015266275442796) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1187857) (lf 684626313432203280) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503578662) (lf 9297978763947629002798) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48934106603545) (lf 9076626827968315326484) (lf 48934106603545) (lf 48934106603545)) (lf 3506477)) (node (node (lf 5973155865) (lf 1134986279256653840) (lf 5973155865) (lf 5973155865)) (node (lf 12953559213) (lf 8265006136212335362102) (lf 12953559213) (lf 12953559213)) (node (lf 141302345474257) (lf 1044943976341749798) (lf 141302345474257) (lf 141302345474257)) (lf 3440993)) (node (node (lf 10920724719606218145800) (lf 7527136356769936703512) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5302231115) (lf 8265105231896812109908) (lf 5302231115) (lf 5302231115)) (node (lf 139104127639757) (lf 140753059119160) (lf 139104127639757) (lf 139104127639757)) (lf 864780748853870616))) (node (node (node (lf 13221666949) (lf 1008913531800387648) (lf 13221666949) (lf 13221666949)) (node (lf 106114751766673) (lf 6715425585324827770924) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632900) (lf 7231916387398939181068) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304224653533)) (node (node (lf 14026940553) (lf 1134986279256391696) (lf 14026940553) (lf 14026940553)) (node (lf 35737953558553) (lf 7896125293534955274286) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622509721) (lf 1099005862360285204) (lf 123709622509721) (lf 123709622509721)) (lf 3522871)) (node (node (lf 532505) (lf 774702701744554008) (lf 532505) (lf 532505)) (node (lf 141300197695665) (lf 7896161326730020814902) (lf 141300197695665) (lf 141300197695665)) (node (lf 1892515) (lf 7969876242132420296752) (lf 1892515) (lf 1892515)) (lf 3424633)) (node (node (lf 90673421184014633310388236) (lf 9298077831044803428376) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082829) (lf 6493920521460625080328) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911023) (lf 1044953873959813188) (lf 16040911023) (lf 16040911023)) (lf 1008895936929988632))) (node (node (node (lf 9664798852) (lf 112163272900684) (lf 9664798852) (lf 9664798852)) (node (lf 29140480991253) (lf 864785691690139692) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 1044943974596919308) (lf 134704738771093) (lf 134704738771093)) (lf 141304224555201)) (node (node (lf 5704458261) (lf 7527055287578597376016) (lf 5704458261) (lf 5704458261)) (node (lf 106115288719513) (lf 7822239241346715402292) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007691) (lf 1153018272636338212) (lf 1007691) (lf 1007691)) (lf 3457353)) (node (node (lf 55528894341157) (lf 774702704026288152) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 9298077853035035983936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1044953872617635888) (lf 15906676901) (lf 15906676901)) (lf 878285499884830736)) (node (node (lf 130304812884133) (lf 1008900880973791272) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 8707610875103090622472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16309182643) (lf 8781623065464292442182) (lf 16309182643) (lf 16309182643)) (lf 783720904101576748))) (node (node (node (lf 112709673787531) (lf 1135023662652096579) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702591025301) (lf 9298167914032467279916) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856315822150) (lf 1044925283435839508) (lf 12618104422856315822150) (lf 12618104422856315822150)) (lf 3424531)) (node (node (lf 1253523) (lf 819734302253563920) (lf 1253523) (lf 1253523)) (node (lf 1548467) (lf 8265060178308352278580) (lf 1548467) (lf 1548467)) (node (lf 1024093) (lf 7674638259462424887334) (lf 1024093) (lf 1024093)) (lf 3424597)) (node (node (lf 127005875364007) (lf 7084360455804573614104) (lf 127005875364007) (lf 127005875364007)) (node (lf 15436669122) (lf 1135023662652096584) (lf 15436669122) (lf 15436669122)) (node (lf 15638249700) (lf 1044943977549709368) (lf 15638249700) (lf 15638249700)) (lf 107212048023568)) (node (node (lf 11879702699) (lf 1008906378532012072) (lf 11879702699) (lf 11879702699)) (node (lf 5436465229) (lf 1153022668803866632) (lf 5436465229) (lf 5436465229)) (node (lf 1103514964915290292) (lf 1099005866386817104) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 1008901980485607470)))) (node (node (node (node (lf 1089541) (lf 105564055601216) (lf 1089541) (lf 1089541)) (node (lf 26941055115281) (lf 1008923970718318632) (lf 26941055115281) (lf 26941055115281)) (node (lf 5839167571) (lf 1099005861554978824) (lf 5839167571) (lf 5839167571)) (node (lf 1024123) (lf 1153052362329145452) (lf 1024123) (lf 1024123))) (node (node (lf 3288473613) (lf 9297843639466133225488) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 7822284274044454305838) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106505241) (lf 1153029266679037972) (lf 48934106505241) (lf 48934106505241)) (lf 3440943)) (node (node (lf 14563877013) (lf 8265060158517142978576) (lf 14563877013) (lf 14563877013)) (node (lf 16980091053) (lf 954863182198407222) (lf 16980091053) (lf 16980091053)) (node (lf 140752589652184) (lf 1099005863568244774) (lf 140752589652184) (lf 140752589652184)) (lf 3539297)) (node (node (lf 11611234443) (lf 8265006119719660945432) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 140747421474836) (lf 1679437) (lf 1679437)) (node (lf 139104127590573) (lf 9076897063737167347768) (lf 139104127590573) (lf 139104127590573)) (lf 83567716098072))) (node (node (node (lf 4764803079) (lf 112163272884296) (lf 4764803079) (lf 4764803079)) (node (lf 864788446912544912) (lf 7822230229749414133804) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726246480931749908) (lf 9002803818478277361676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1153060609204256956)) (node (node (lf 114910844559501) (lf 7084324422609508073488) (lf 114910844559501) (lf 114910844559501)) (node (lf 35737953542185) (lf 963865983540903982) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311374647448) (lf 1153055654958497812) (lf 119311374647448) (lf 119311374647448)) (lf 3375425)) (node (node (lf 794689) (lf 864774695634141208) (lf 794689) (lf 794689)) (node (lf 140750441906352) (lf 9298122883533751631926) (lf 140750441906352) (lf 140750441906352)) (node (lf 1990851) (lf 1153029268558086192) (lf 1990851) (lf 1990851)) (lf 3187075)) (node (node (lf 97318390292645) (lf 1134990677303214104) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301381) (lf 7674512142180183867400) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449747505) (lf 1062977068562481220) (lf 7449747505) (lf 7449747505)) (lf 1134990677303123992))) (node (node (node (lf 13624254603) (lf 1008918479804039244) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 9298023798844391161900) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 8707800028486463782924) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3449251)) (node (node (lf 117108257235091) (lf 6715425569931664982032) (lf 117108257235091) (lf 117108257235091)) (node (lf 864792845495992472) (lf 864790089333997620) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1728715) (lf 1153022670682914852) (lf 1728715) (lf 1728715)) (lf 3440973)) (node (node (lf 99517413499013) (lf 9297933715856727310360) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 1135012667535769664) (lf 125907840311429) (lf 125907840311429)) (node (lf 6912794663) (lf 1099005864239333424) (lf 6912794663) (lf 6912794663)) (lf 878296495001272336)) (node (node (lf 8707655931444491223180) (lf 1008901980485435432) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784583) (lf 7305703361494888349704) (lf 52232238784583) (lf 52232238784583)) (node (lf 7852433461) (lf 1062977068696698950) (lf 7852433461) (lf 7852433461)) (lf 918841537910636588))) (node (node (node (lf 112711552835717) (lf 1135024762163740739) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936804533563976614036) (lf 7527082325669036064814) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564384979) (lf 1044926382947483668) (lf 14564384979) (lf 14564384979)) (lf 3440925)) (node (node (lf 14429905049) (lf 9297978747454954586128) (lf 14429905049) (lf 14429905049)) (node (lf 1548349) (lf 1008905279020580916) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 9002803832771928522790) (lf 14832804045) (lf 14832804045)) (lf 3424599)) (node (node (lf 126456052375714) (lf 7822230218754297856024) (lf 126456052375714) (lf 126456052375714)) (node (lf 48933166964805) (lf 1008918473160114252) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 9076689898154307928120) (lf 16040960235) (lf 16040960235)) (lf 963877532305375248)) (node (node (lf 16040468655) (lf 105558351282216) (lf 16040468655) (lf 16040468655)) (node (lf 44535523123217) (lf 1153029265873731592) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986667575) (lf 9003074071839315427408) (lf 7986667575) (lf 7986667575)) (lf 864790095440904244))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 954870335466537012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189365801) (lf 116553870278696) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436448785) (lf 1044949471886704648) (lf 5436448785) (lf 5436448785)) (node (lf 16577650871) (lf 1099005866923688024) (lf 16577650871) (lf 16577650871))) (node (node (lf 918828891447050372) (lf 6346364587667236257808) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424645268) (lf 9297969756748374245422) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650899) (lf 1153018271562596372) (lf 16577650899) (lf 16577650899)) (lf 3195173)) (node (node (lf 1253401) (lf 7896071233846752313360) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 9298122882434240004148) (lf 4094074925) (lf 4094074925)) (node (lf 6510338127) (lf 1044936279760240678) (lf 6510338127) (lf 6510338127)) (lf 3440987)) (node (node (lf 31339370061863) (lf 819738699897421848) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933703852101) (lf 9298122895628379537484) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772246187) (lf 1044953873154506808) (lf 15772246187) (lf 15772246187)) (lf 1134986279256612880))) (node (node (node (lf 10000343173) (lf 107215269249088) (lf 10000343173) (lf 10000343173)) (node (lf 35737416572945) (lf 783720897994670124) (lf 35737416572945) (lf 35737416572945)) (node (lf 8929188018558074372242) (lf 1044916486805815308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 14020088513050675347516)) (node (node (lf 44533509398537) (lf 864770297587630096) (lf 44533509398537) (lf 44533509398537)) (node (lf 1107986675685277862) (lf 95662746697774) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 48933972287513) (lf 1044949472692011028) (lf 48933972287513) (lf 48933972287513)) (lf 3424565)) (node (node (lf 119307280490633) (lf 1134986279256702992) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581121) (lf 7896125297933001785398) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 7969822198936891752496) (lf 1925349) (lf 1925349)) (lf 3457393)) (node (node (lf 1417261) (lf 963853888912949272) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 140751984877656) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 9002902928456405270596) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 107212584894488))) (node (node (node (lf 40134926082057) (lf 117653516124227) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282405043) (lf 819749695013699628) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 8707691942095406694412) (lf 134704470319301) (lf 134704470319301)) (lf 17181884654)) (node (node (lf 12013707411) (lf 7895981161854204739600) (lf 12013707411) (lf 12013707411)) (node (lf 3825639449) (lf 9298113871936450363438) (lf 3825639449) (lf 3825639449)) (node (lf 761931) (lf 9002758795676143108132) (lf 761931) (lf 761931)) (lf 3547567)) (node (node (lf 319523) (lf 1008889885857480728) (lf 319523) (lf 319523)) (node (lf 680003) (lf 963875879145504832) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 8781541988576371720240) (lf 6778560549) (lf 6778560549)) (lf 3441021)) (node (node (lf 130303739125901) (lf 9298122867041077215256) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629957) (lf 1044925282630533128) (lf 130306960629957) (lf 130306960629957)) (node (lf 202317522141232) (lf 1044949476047454278) (lf 202317522141232) (lf 202317522141232)) (lf 105564055535656))) (node (node (node (lf 3020038157) (lf 123151745400899) (lf 3020038157) (lf 3020038157)) (node (lf 134702591025331) (lf 963864884029276204) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834291348) (lf 9076770938758344933388) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178761)) (node (node (lf 117110136283269) (lf 7822230214356251344912) (lf 117110136283269) (lf 117110136283269)) (node (lf 499763) (lf 954862082686779444) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 1062977066414997540) (lf 8389402717) (lf 8389402717)) (lf 3408207)) (node (node (lf 1026915284114751620) (lf 7527055291976643887128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276495052932) (lf 9298122889031309770816) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577847527) (lf 7305793459875714990136) (lf 16577847527) (lf 16577847527)) (lf 864770297789153296)) (node (node (lf 61026049810471) (lf 954862082686615592) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920481182758551622) (lf 9076590792574226530312) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 139104664461525) (lf 1153055658313941062) (lf 139104664461525) (lf 139104664461525)) (lf 1135001675037114412)))) (node (node (node (node (lf 1597573) (lf 1135006073083625524) (lf 1597573) (lf 1597573)) (node (lf 35737416622121) (lf 1008918473160097832) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085556881) (lf 1044953869933281288) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986683961) (lf 1153055659521900632) (lf 7986683961) (lf 7986683961))) (node (node (lf 1433745) (lf 7084234350616960499728) (lf 1433745) (lf 1433745)) (node (lf 11437512784544570728498) (lf 819750794927980590) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 53332287348821) (lf 8707691946493453205524) (lf 53332287348821) (lf 53332287348821)) (lf 3375405)) (node (node (lf 31337759285257) (lf 954842291477479440) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107757) (lf 864791189248278582) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 9076626837863919976486) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3318163)) (node (node (lf 26940786647049) (lf 8264961083723387158552) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101460473106039095364) (lf 1008923970718318670) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8389500973) (lf 1071984267011932216) (lf 8389500973) (lf 8389500973)) (lf 783715955561054232))) (node (node (node (lf 11074117765) (lf 963877535526600768) (lf 11074117765) (lf 11074117765)) (node (lf 106114751783085) (lf 7895990184446622285868) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 1044925282898968588) (lf 48933972254741) (lf 48933972254741)) (lf 141304224719085)) (node (node (lf 11879456909) (lf 954842291477217296) (lf 11879456909) (lf 11879456909)) (node (lf 31339772813337) (lf 1135002771931070510) (lf 31339772813337) (lf 31339772813337)) (node (lf 5973286937) (lf 9076770943156391444500) (lf 5973286937) (lf 5973286937)) (lf 3424567)) (node (node (lf 761877) (lf 8265105194513416765456) (lf 761877) (lf 761877)) (node (lf 106115557171377) (lf 963870381587415094) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925351) (lf 9076626843361478115376) (lf 1925351) (lf 1925351)) (lf 3252619)) (node (node (lf 59926403915789) (lf 7822338305145354944536) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 1044912088490803208) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 8707800059272789360708) (lf 1957999) (lf 1957999)) (lf 963859940656201752))) (node (node (node (lf 84122371432581) (lf 138546787188803) (lf 84122371432581) (lf 84122371432581)) (node (lf 16308953267) (lf 9297978762848117375020) (lf 16308953267) (lf 16308953267)) (node (lf 121510599237781) (lf 1153029266142167052) (lf 121510599237781) (lf 121510599237781)) (lf 17249050849)) (node (node (lf 14161436819) (lf 6715398548333900709904) (lf 14161436819) (lf 14161436819)) (node (lf 3825541145) (lf 7084369478396991160372) (lf 3825541145) (lf 3825541145)) (node (lf 1007711) (lf 1044931881579446308) (lf 1007711) (lf 1007711)) (lf 3375433)) (node (node (lf 1466531) (lf 7084324427007554584600) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 7822338327135587500096) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1044949474571059248) (lf 15638241445) (lf 15638241445)) (lf 3383707)) (node (node (lf 103915728511117) (lf 94562832187432) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 7674593206973476683784) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662515) (lf 1153035867104346182) (lf 16443662515) (lf 16443662515)) (lf 123151745310760))) (node (node (node (lf 5167751181) (lf 1008922871206674499) (lf 5167751181) (lf 5167751181)) (node (lf 103916265447589) (lf 8265096202707324796972) (lf 103916265447589) (lf 103916265447589)) (node (lf 12617996333166656897094) (lf 1153051256375050252) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3244301)) (node (node (lf 7822230218758660702340) (lf 7084369458605781860368) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 417835) (lf 918833285265195060) (lf 417835) (lf 417835)) (node (lf 761941) (lf 1153051257985663012) (lf 761941) (lf 761941)) (lf 3539279)) (node (node (lf 30239724216359) (lf 8264925054926368129048) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217785703672605851654) (lf 1008918473160097864) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781927) (lf 9076680890955053170744) (lf 16577781927) (lf 16577781927)) (lf 918813493921603600)) (node (node (lf 11142328850567662002218) (lf 864791188308672552) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 1712209) (lf 1044936277746974728) (lf 1712209) (lf 1712209)) (node (lf 1135041812513980628) (lf 9002983999846767853648) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 918829986596020270)))) (node (node (node (node (lf 1335443) (lf 1008906378532118582) (lf 1335443) (lf 1335443)) (node (lf 4362477615) (lf 138546787237928) (lf 4362477615) (lf 4362477615)) (node (lf 123159329734800) (lf 9076770936559321677832) (lf 123159329734800) (lf 123159329734800)) (node (lf 1693418338862694456) (lf 140753327947884) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1140957193) (lf 7822104113566684741648) (lf 1140957193) (lf 1140957193)) (node (lf 12416639155) (lf 864786790799114286) (lf 12416639155) (lf 12416639155)) (node (lf 53332287348809) (lf 7305793440084505690132) (lf 53332287348809) (lf 53332287348809)) (lf 3522861)) (node (node (lf 10330573028832560971784) (lf 918813494055895056) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16980123837) (lf 9298023804341949300790) (lf 16980123837) (lf 16980123837)) (node (lf 141302345441489) (lf 1044949473899970598) (lf 141302345441489) (lf 141302345441489)) (lf 3473761)) (node (node (lf 1400875) (lf 864774696573861912) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 9298122900026426048596) (lf 15772262603) (lf 15772262603)) (node (lf 139104127639725) (lf 8781713129760258621496) (lf 139104127639725) (lf 139104127639725)) (lf 864774695835664408))) (node (node (node (lf 13221798021) (lf 1135012670153392192) (lf 13221798021) (lf 13221798021)) (node (lf 864788446912544912) (lf 810742495758942252) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762089264516544363790356) (lf 7305703363693911605260) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141304224653501)) (node (node (lf 14027202705) (lf 6420241635954756255760) (lf 14027202705) (lf 14027202705)) (node (lf 4362543159) (lf 8265060175009817395246) (lf 4362543159) (lf 4362543159)) (node (lf 123709622493337) (lf 1108013061615042580) (lf 123709622493337) (lf 123709622493337)) (lf 3359035)) (node (node (lf 794649) (lf 783709901133512728) (lf 794649) (lf 794649)) (node (lf 106115490054320) (lf 8265096208204882935862) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990891) (lf 1044942877501194288) (lf 1990891) (lf 1990891)) (lf 3449251)) (node (node (lf 90673421238059478307651596) (lf 954846689524039704) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871749) (lf 6789068426640514777096) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 8707836088069808390212) (lf 131407344877742) (lf 131407344877742)) (lf 1008889885857701912))) (node (node (node (lf 10201669764) (lf 954875276826345539) (lf 10201669764) (lf 10201669764)) (node (lf 31339638464533) (lf 7822284272944942678060) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 8707754992490189996044) (lf 134705007206597) (lf 134705007206597)) (lf 141304157438144)) (node (node (lf 46732801155093) (lf 7822203192758487072784) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288703129) (lf 7896026217641687826484) (lf 106115288703129) (lf 106115288703129)) (node (lf 12765696389844770111562) (lf 1044936279626022948) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3490121)) (node (node (lf 88253503491431971867082756) (lf 7822194189957278826520) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 954868679756595264) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 9076770958549554233392) (lf 16443547845) (lf 16443547845)) (lf 89619861667856)) (node (node (lf 130304812884109) (lf 1135001672419213352) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854107422429315212) (lf 9002758780282980319240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 9002983994349209714758) (lf 2007157) (lf 2007157)) (lf 810742501865848876))) (node (node (node (lf 95117487743109) (lf 1135023667417153620) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915996881045) (lf 6715425586424339398702) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248672326) (lf 8781388850795878055956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3490073)) (node (node (lf 14429659283) (lf 7822239221555506102288) (lf 14429659283) (lf 14429659283)) (node (lf 1548459) (lf 9298077846437966217268) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 7969786164642314584102) (lf 15101305045) (lf 15101305045)) (lf 3539285)) (node (node (lf 100067236438178) (lf 810731500642664472) (lf 100067236438178) (lf 100067236438178)) (node (lf 126458200121538) (lf 1008923970718318664) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638249700) (lf 8707755016679445807160) (lf 15638249700) (lf 15638249700)) (lf 954870333050617872)) (node (node (lf 131403519221931) (lf 1135007169977434152) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535523155985) (lf 7305793433487435923464) (lf 44535523155985) (lf 44535523155985)) (node (lf 9298262528114529304756) (lf 1108013065641574480) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 1008913530592428078)))) (node (node (node (node (lf 2483101701) (lf 105557948653632) (lf 2483101701) (lf 2483101701)) (node (lf 3288703017) (lf 1135024762163740712) (lf 3288703017) (lf 3288703017)) (node (lf 14430150867) (lf 140753058725896) (lf 14430150867) (lf 14430150867)) (node (lf 1007731) (lf 1153055660864077932) (lf 1007731) (lf 1007731))) (node (node (lf 5435957261) (lf 774698303698042896) (lf 5435957261) (lf 5435957261)) (node (lf 16577405111) (lf 7896071250339426730030) (lf 16577405111) (lf 16577405111)) (node (lf 5973401625) (lf 7674737328758622568468) (lf 5973401625) (lf 5973401625)) (lf 3457327)) (node (node (lf 12416393353) (lf 9298077826646756917264) (lf 12416393353) (lf 12416393353)) (node (lf 1135012671898681516) (lf 963870381587365942) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 140752589652176) (lf 140753058971686) (lf 140752589652176) (lf 140752589652176)) (lf 3309923)) (node (node (lf 15772000427) (lf 9298023787849274884120) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 1071946879522947108) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 7674737355146901635140) (lf 130307497500845) (lf 130307497500845)) (lf 107212584845336))) (node (node (node (lf 1122313) (lf 5235081283) (lf 1122313) (lf 1122313)) (node (lf 105564995960976) (lf 7896017206044386557996) (lf 105564995960976) (lf 105564995960976)) (node (lf 102762974726248130400518164) (lf 9076590794773249785868) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1153060609204125884)) (node (node (lf 114910844559497) (lf 774698305577123856) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737953542169) (lf 1008901980485697582) (lf 35737953542169) (lf 35737953542169)) (node (lf 123159866687640) (lf 6789149506826970382372) (lf 123159866687640) (lf 123159866687640)) (lf 3408193)) (node (node (lf 6509764625) (lf 83567715876888) (lf 6509764625) (lf 6509764625)) (node (lf 140750441873584) (lf 9298167919530025418806) (lf 140750441873584) (lf 140750441873584)) (node (lf 1990819) (lf 7674737344151785357360) (lf 1990819) (lf 1990819)) (lf 3219847)) (node (node (lf 97318390292621) (lf 7896161310237346398232) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 7969660047360073564168) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315529777) (lf 1071984267817238596) (lf 7315529777) (lf 7315529777)) (lf 1135014318682636312))) (node (node (node (lf 1400971) (lf 1135019264605519939) (lf 1400971) (lf 1400971)) (node (lf 93089501971846011145191444) (lf 963864884029227052) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 1153035863212032012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3482023)) (node (node (lf 117110136283283) (lf 7084360451406527102992) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717040857240) (lf 864790089736650804) (lf 101717040857240) (lf 101717040857240)) (node (lf 14765670602) (lf 1044942876695887908) (lf 14765670602) (lf 14765670602)) (lf 3457357)) (node (node (lf 125905692565637) (lf 6641611576436974796824) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 7896161332227578953792) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040927463) (lf 140753059053616) (lf 16040927463) (lf 16040927463)) (lf 810737552788455440)) (node (node (lf 8707709976289488486540) (lf 819754091852234792) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 61028331806791) (lf 7674638242969750470664) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329169461) (lf 1071984267951456326) (lf 68727329169461) (lf 68727329169461)) (lf 94563235029036))) (node (node (node (lf 774698310208405636) (lf 1135030262339436640) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759972) (lf 810743595673223214) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 6789194534027151147028) (lf 135804250415303) (lf 135804250415303)) (lf 3473693)) (node (node (lf 1499283) (lf 864770298124697616) (lf 1499283) (lf 1499283)) (node (lf 4362575925) (lf 1135006070466002996) (lf 4362575925) (lf 4362575925)) (node (lf 16980353237) (lf 9076590809066900946982) (lf 16980353237) (lf 16980353237)) (lf 3473751)) (node (node (lf 1035927981531652258) (lf 7896017195049270280216) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 40136939708425) (lf 7896161338824648720460) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726091) (lf 7969930289725995352120) (lf 15906726091) (lf 15906726091)) (lf 1008895936393117712)) (node (node (lf 16040452267) (lf 954868679756480552) (lf 16040452267) (lf 16040452267)) (node (lf 6510223439) (lf 7674737322161552801800) (lf 6510223439) (lf 6510223439)) (node (lf 16577880279) (lf 1153051260938453072) (lf 16577880279) (lf 16577880279)) (lf 107214463893556))))) (node (node (node (node (node (lf 1138821) (lf 963869282075697204) (lf 1138821) (lf 1138821)) (node (lf 35737416622125) (lf 117653516124200) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223433) (lf 8707800026287440527368) (lf 6510223433) (lf 6510223433)) (node (lf 1112522164304265398) (lf 1108013066178445400) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 918828891648401540) (lf 6420151563962208682000) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1499191) (lf 7084369475098456277038) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 7231952420594004721684) (lf 16577650887) (lf 16577650887)) (lf 3227941)) (node (node (lf 1677893641) (lf 8265006115321614434320) (lf 1677893641) (lf 1677893641)) (node (lf 499765) (lf 9298167918430513791028) (lf 499765) (lf 499765)) (node (lf 6376054863) (lf 8707691956389057855526) (lf 6376054863) (lf 6376054863)) (lf 3473755)) (node (node (lf 26940786663433) (lf 7527091320773662916632) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535120437257) (lf 9298167931624653324364) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071986469458493610) (lf 9002983986652628320312) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 1135014318145765392))) (node (node (node (lf 11074084997) (lf 954868679756505152) (lf 11074084997) (lf 11074084997)) (node (lf 4362477609) (lf 7527055302971760164908) (lf 4362477609) (lf 4362477609)) (node (lf 1744981) (lf 8707529812508821061644) (lf 1744981) (lf 1744981)) (lf 14020088513050675216444)) (node (node (lf 5436219409) (lf 79169669365776) (lf 5436219409) (lf 5436219409)) (node (lf 1515577) (lf 954858784151896110) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 8707800032884510294036) (lf 5973385241) (lf 5973385241)) (lf 3522869)) (node (node (lf 119309428007049) (lf 7896161305839299887120) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592313) (lf 8265060179407863906358) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 1044936280431329328) (lf 1990885) (lf 1990885)) (lf 3482023)) (node (node (lf 26941055082509) (lf 1008889885857742872) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 6493884492663606050824) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930401964) (lf 1153030369411907652) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 954852741401444376))) (node (node (node (lf 79790579942186610048679940) (lf 117660831105096) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12148170899) (lf 7822239236948668891180) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 7969876222341210996748) (lf 117112149942421) (lf 117112149942421)) (lf 2097398)) (node (node (lf 14161191059) (lf 8264916043329066860560) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 8265105211006091182126) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007709) (lf 1153012775078117412) (lf 1007709) (lf 1007709)) (lf 3195205)) (node (node (lf 1351843) (lf 1134990677302902808) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 1008911876090298432) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 9076689893756261417008) (lf 15906709733) (lf 15906709733)) (lf 3473789)) (node (node (lf 103915728511141) (lf 9298167903037351002136) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793800333) (lf 8707601867903835865096) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317387923504) (lf 8707800060372300988486) (lf 202317387923504) (lf 202317387923504)) (lf 13086818344))) (node (node (node (lf 5167521805) (lf 123158389325902) (lf 5167521805) (lf 5167521805)) (node (lf 99517816152213) (lf 1008900880974069804) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1062977064804384780) (lf 1761367) (lf 1761367)) (lf 3211529)) (node (node (lf 810731505810817156) (lf 7896017190651223769104) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 499755) (lf 963869282075738164) (lf 499755) (lf 499755)) (node (lf 794717) (lf 1099005863434027044) (lf 794717) (lf 794717)) (lf 3440975)) (node (node (lf 1026919682161262724) (lf 783709903281045528) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 9298167925027583557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911047) (lf 7674728341350577111096) (lf 16040911047) (lf 16040911047)) (lf 878307490117713936)) (node (node (lf 11142112670088899674150) (lf 963869282075574312) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 12322920488879407095882) (lf 1153018270757289992) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 139104664461493) (lf 1044953874765119568) (lf 139104664461493) (lf 139104664461493)) (lf 1135014320024813612)))) (node (node (node (node (lf 1204363) (lf 864791194952532022) (lf 1204363) (lf 1204363)) (node (lf 26941189333009) (lf 1135019264605519912) (lf 26941189333009) (lf 26941189333009)) (node (lf 15034097868) (lf 8707836055084459556872) (lf 15034097868) (lf 15034097868)) (node (lf 7852466233) (lf 1071986469256413292) (lf 7852466233) (lf 7852466233))) (node (node (lf 1433739) (lf 684626313029550096) (lf 1433739) (lf 1433739)) (node (lf 11437512781245968695334) (lf 7896026214343152943150) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 48934106603593) (lf 8781478922788425629716) (lf 48934106603593) (lf 48934106603593)) (lf 3391789)) (node (node (lf 3825410057) (lf 963849490866438160) (lf 3825410057) (lf 3825410057)) (node (lf 1024061) (lf 7822284278442500816950) (lf 1024061) (lf 1024061)) (node (lf 123709890961617) (lf 1153022670817132582) (lf 123709890961617) (lf 123709890961617)) (lf 3375457)) (node (node (lf 31338833158153) (lf 9297978751853001097240) (lf 31338833158153) (lf 31338833158153)) (node (lf 12101460473106039095304) (lf 1135024762163740750) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7315497005) (lf 1099005864776204344) (lf 7315497005) (lf 7315497005)) (lf 810737553325326360))) (node (node (node (lf 13221601413) (lf 1008911880586788928) (lf 13221601413) (lf 13221601413)) (node (lf 97318524526737) (lf 8264925065921484406828) (lf 97318524526737) (lf 97318524526737)) (node (lf 64327403610133) (lf 1044926382410612748) (lf 64327403610133) (lf 64327403610133)) (lf 141304224719069)) (node (node (lf 14026940557) (lf 963849490866176016) (lf 14026940557) (lf 14026940557)) (node (lf 3825655861) (lf 918829986730311726) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509781) (lf 1062977065341255700) (lf 123709622509781) (lf 123709622509781)) (lf 3473719)) (node (node (lf 1279072875734794252) (lf 9298122862643030704144) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 141300197728441) (lf 1008906378532208694) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 1153022671488221232) (lf 1990887) (lf 1990887)) (lf 3375481)) (node (node (lf 90671650296583557193433100) (lf 7896125281440327368728) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082885) (lf 8707493781512778776584) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449731119) (lf 9002947964452679057476) (lf 7449731119) (lf 7449731119)) (lf 963853888912908312))) (node (node (node (lf 83572548509828) (lf 138551552344136) (lf 83572548509828) (lf 83572548509828)) (node (lf 8929043885775664726162) (lf 864785691287486508) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704738771141) (lf 7674737324360576057356) (lf 134704738771141) (lf 134704738771141)) (lf 17249050817)) (node (node (lf 1220629) (lf 7084333429808762830864) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 819754093060210740) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 9002803831672416895012) (lf 680011) (lf 680011)) (lf 3408201)) (node (node (lf 1351717) (lf 774702703623634968) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 7896125303430559924288) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 9076734929752535203888) (lf 16443613413) (lf 16443613413)) (lf 734170311808974864)) (node (node (lf 130304812916909) (lf 918828887084204072) (lf 130304812916909) (lf 130304812916909)) (node (lf 8117504253868195217548) (lf 7969741112153366380552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880275) (lf 1044953874094030918) (lf 16577880275) (lf 16577880275)) (lf 123158389325864))) (node (node (node (lf 81000834017446539126980612) (lf 1008922877850550356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973625493) (lf 8265105209906579554348) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856315822162) (lf 9076897039547911536652) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3408145)) (node (node (lf 954862087049461892) (lf 819734301850910736) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1007659) (lf 7822338320538517733428) (lf 1007659) (lf 1007659)) (node (lf 8389369933) (lf 1153055656032239652) (lf 8389369933) (lf 8389369933)) (lf 3375445)) (node (node (lf 30239724199943) (lf 9297942723055982067736) (lf 30239724199943) (lf 30239724199943)) (node (lf 126458200121538) (lf 123151745400904) (lf 126458200121538) (lf 126458200121538)) (node (lf 15503777959) (lf 7674737348549831868472) (lf 15503777959) (lf 15503777959)) (lf 918841536031588368)) (node (node (lf 11142328850567662002214) (lf 100060390408232) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 44535523156041) (lf 8707691939896383438856) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135041812513980596) (lf 1062977069367787600) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 95662746656814)))) (node (node (node (node (lf 1597587) (lf 1008913531129298998) (lf 1597587) (lf 1597587)) (node (lf 3288719377) (lf 1008922871206674472) (lf 3288719377) (lf 3288719377)) (node (lf 15034097808) (lf 1062977064535949320) (lf 15034097808) (lf 15034097808)) (node (lf 206716105588792) (lf 140753462165614) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 26939175837705) (lf 7895891089861657165840) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669491) (lf 7527136368864564609070) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288983) (lf 7674728321559367811092) (lf 6510288983) (lf 6510288983)) (lf 3359023)) (node (node (lf 10268876937) (lf 7822338300747308433424) (lf 10268876937) (lf 10268876937)) (node (lf 12685058221) (lf 918834384642572342) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214430691536) (lf 1044953871946547238) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3490145)) (node (node (lf 3154485291) (lf 7822284261949826400280) (lf 3154485291) (lf 3154485291)) (node (lf 13758980235) (lf 9298167936022699835476) (lf 13758980235) (lf 13758980235)) (node (lf 130307900154029) (lf 9003074058645175894072) (lf 130307900154029) (lf 130307900154029)) (lf 878307490654584856))) (node (node (node (lf 7231862348606289805445) (lf 1135012667535679552) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105564995961004) (lf 7527082324569524437036) (lf 105564995961004) (lf 105564995961004)) (node (lf 102762974726248130400632852) (lf 7674638245168773726220) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664527037)) (node (node (lf 97316510998665) (lf 6641602564839673528336) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655849) (lf 9298077843139431333934) (lf 3825655849) (lf 3825655849)) (node (lf 123159866687700) (lf 140753058824212) (lf 123159866687700) (lf 123159866687700)) (lf 3391803)) (node (node (lf 532497) (lf 810731499300388888) (lf 532497) (lf 532497)) (node (lf 1153027620096901296) (lf 9298113876334496874550) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925315) (lf 8707746005082144538672) (lf 1925315) (lf 1925315)) (lf 3506553)) (node (node (lf 90673421238057828838834188) (lf 963853888912998424) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 112713566560397) (lf 7231790284410349322248) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976913) (lf 9002983993249698086980) (lf 7449976913) (lf 7449976913)) (lf 1008913529116033048))) (node (node (node (lf 10201727113) (lf 954875284275494988) (lf 10201727113) (lf 10201727113)) (node (lf 64325255864357) (lf 7896071249239915102252) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 7969930265536739541004) (lf 121510330671253) (lf 121510330671253)) (lf 3293443)) (node (node (lf 5704687637) (lf 7895990169053459496976) (lf 5704687637) (lf 5704687637)) (node (lf 864792845495992472) (lf 8264961099116549947444) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 8707691955289546227748) (lf 1810643) (lf 1810643)) (lf 3375437)) (node (node (lf 88255274378863047984037892) (lf 7895981166252251250712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 963875879145553984) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547813) (lf 1062977067220303920) (lf 16443547813) (lf 16443547813)) (lf 774708755769425936)) (node (node (lf 6936768500368374268044) (lf 864786790262095912) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898083468) (lf 1153012773199069192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389566549) (lf 9076770970644182138950) (lf 8389566549) (lf 8389566549)) (lf 864785697394393132))) (node (node (node (lf 112709673787525) (lf 1008923970718318659) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702859460757) (lf 7084360467899201519662) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 6789149498030877360148) (lf 119311441748167) (lf 119311441748167)) (lf 3375389)) (node (node (lf 1499289) (lf 7896026197850478526480) (lf 1499289) (lf 1499289)) (node (lf 1466539) (lf 954862082686828596) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1044931881713664038) (lf 15101305037) (lf 15101305037)) (lf 3359063)) (node (node (lf 1035927981531652258) (lf 7527082313574408159256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126458200121538) (lf 1135024762163740744) (lf 126458200121538) (lf 126458200121538)) (node (lf 1908966) (lf 8781541992974418231352) (lf 1908966) (lf 1908966)) (lf 963859940119330832)) (node (node (lf 11879702695) (lf 105557948629032) (lf 11879702695) (lf 11879702695)) (node (lf 53331750412361) (lf 1044942874816839688) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135041811574325428) (lf 140753059315792) (lf 1135041811574325428) (lf 1135041811574325428)) (lf 1135002771931029550)))) (node (node (node (node (lf 4630585349) (lf 107215269199936) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605713) (lf 1135030259721961512) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309199059) (lf 1153051256106614792) (lf 16309199059) (lf 16309199059)) (node (lf 1007723) (lf 1153056760912593012) (lf 1007723) (lf 1007723))) (node (node (lf 44533509398541) (lf 783705503087001616) (lf 44533509398541) (lf 44533509398541)) (node (lf 12282388647) (lf 8265006131814288850990) (lf 12282388647) (lf 12282388647)) (node (lf 53332287332425) (lf 1044943975133790228) (lf 53332287332425) (lf 53332287332425)) (lf 3506479)) (node (node (lf 14563877001) (lf 954842291477528592) (lf 14563877001) (lf 14563877001)) (node (lf 4362592311) (lf 1008906378532159542) (lf 4362592311) (lf 4362592311)) (node (lf 140752589619408) (lf 1153051258119880742) (lf 140752589619408) (lf 140752589619408)) (lf 3375473)) (node (node (lf 11745452171) (lf 918817891968155672) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 792724802137096230) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 7969885260326791331908) (lf 139104127393965) (lf 139104127393965)) (lf 918841536568459288))) (node (node (node (lf 22541666230281) (lf 13086867528) (lf 22541666230281) (lf 22541666230281)) (node (lf 105564995944592) (lf 8264952087519248678956) (lf 105564995944592) (lf 105564995944592)) (node (lf 119311307530437) (lf 1153018271025725452) (lf 119311307530437) (lf 119311307530437)) (lf 1153060608667254972)) (node (node (lf 936845489248239752) (lf 7527046280379342618640) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 4362543157) (lf 1135002771931119662) (lf 4362543157) (lf 4362543157)) (node (lf 123159866671256) (lf 7969741127546529169444) (lf 123159866671256) (lf 123159866671256)) (lf 3440961)) (node (node (lf 6510092305) (lf 83568118530072) (lf 6510092305) (lf 6510092305)) (node (lf 565315) (lf 918839882200711232) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 7969885249331675054128) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375485)) (node (node (lf 130304007577771) (lf 8265096191712208519192) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724033677) (lf 1044916486537379848) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317522370640) (lf 140753059217476) (lf 202317522370640) (lf 202317522370640)) (lf 94568939094056))) (node (node (node (lf 1663115) (lf 1135019269370642508) (lf 1663115) (lf 1663115)) (node (lf 93091568025198314593337380) (lf 1008900880974020652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 1044953870201716748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3514795)) (node (node (lf 99516071190661) (lf 810727102596153360) (lf 99516071190661) (lf 99516071190661)) (node (lf 105565532897432) (lf 7896071253637961613364) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810525) (lf 1044943976207532068) (lf 1810525) (lf 1810525)) (lf 3490125)) (node (node (lf 125906229436549) (lf 6715398552731947221016) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839618) (lf 8265096213702441074752) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577798375) (lf 9003074054247129382960) (lf 16577798375) (lf 16577798375)) (lf 819744752043212816)) (node (node (lf 8707709974640019669132) (lf 864790088797028392) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61028197556295) (lf 7969786148149640167432) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576213) (lf 1099005865715728454) (lf 139104664576213) (lf 139104664576213)) (lf 954870334929666092))) (node (node (node (lf 918813498284261508) (lf 1135030259721961539) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759956) (lf 7822230230848925761582) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384967) (lf 7305703368091958116372) (lf 14564384967) (lf 14564384967)) (lf 3490077)) (node (node (lf 1761427) (lf 7527136352371890192400) (lf 1761427) (lf 1761427)) (node (lf 4362575917) (lf 7896161325630509187124) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 1153018272770555942) (lf 16980353229) (lf 16980353229)) (lf 3490135)) (node (node (lf 26940786663461) (lf 8264952076524132401176) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852103) (lf 8265096220299510841420) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726059) (lf 1044949475107930168) (lf 15906726059) (lf 15906726059)) (lf 1008885487811190800)) (node (node (lf 16040452263) (lf 963875879145439272) (lf 16040452263) (lf 16040452263)) (node (lf 5436465169) (lf 1044943974328483848) (lf 5436465169) (lf 5436465169)) (node (lf 16577880247) (lf 1153055658985029712) (lf 16577880247) (lf 16577880247)) (lf 98961281540148))))) (node (node (node (node (node (lf 1204357) (lf 1008905279020490804) (lf 1204357) (lf 1204357)) (node (lf 26941189365777) (lf 123151745351720) (lf 26941189365777) (lf 26941189365777)) (node (lf 5436416017) (lf 9076734907762302648328) (lf 5436416017) (lf 5436416017)) (node (lf 7986913369) (lf 140753059381336) (lf 7986913369) (lf 7986913369))) (node (node (lf 1187979) (lf 6641512492847125954576) (lf 1187979) (lf 1187979)) (node (lf 65424767508519) (lf 819750794525327406) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108004270019068102) (lf 7969822183543728963604) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3309861)) (node (node (lf 3825410069) (lf 9298023783451228373008) (lf 3825410069) (lf 3825410069)) (node (lf 8389107765) (lf 864791188845625398) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 8781478932684030279718) (lf 1843297) (lf 1843297)) (lf 3490139)) (node (node (lf 31338833174537) (lf 819738700300075032) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166948361) (lf 963886874261880910) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 9076770962947600744504) (lf 1941613) (lf 1941613)) (lf 774708756306296856))) (node (node (node (lf 13221568645) (lf 954870336271843392) (lf 13221568645) (lf 13221568645)) (node (lf 3288670225) (lf 783720898397323308) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158341) (lf 1153002877862707212) (lf 64327135158341) (lf 64327135158341)) (lf 14020088513050138345532)) (node (node (lf 10035389090457605734408) (lf 918813493921382416) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737953558581) (lf 963865983540854830) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288969) (lf 1153035863748902932) (lf 6510288969) (lf 6510288969)) (lf 3359031)) (node (node (lf 972878684850651272) (lf 8265096187314162008080) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543153) (lf 9298077847537477845046) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 8707691961886615994416) (lf 1876163) (lf 1876163)) (lf 3506545)) (node (node (lf 59926672416805) (lf 1134990677303164952) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827885064449117683724) (lf 6789032397843495747592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298226494919463764140) (lf 7969930296323065118788) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 954846689523949592))) (node (node (node (lf 79791760605864921497911300) (lf 123151745351747) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16308936883) (lf 7896026213243641315372) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237829) (lf 1044942875085275148) (lf 121510599237829) (lf 121510599237829)) (lf 2097390)) (node (node (lf 1466515) (lf 9297933711458680799248) (lf 1466515) (lf 1466515)) (node (lf 4362543145) (lf 9298122879135705120814) (lf 4362543145) (lf 4362543145)) (node (lf 778323) (lf 6789194542823244169252) (lf 778323) (lf 778323)) (lf 3293509)) (node (node (lf 1368227) (lf 6420241640352802766872) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 1135012667535720512) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1153030368069730352) (lf 16443580645) (lf 16443580645)) (lf 3506557)) (node (node (lf 97318390243469) (lf 783720896249823272) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 9002749773083725561864) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 8781587036667273412678) (lf 16577896691) (lf 16577896691)) (lf 10939383848))) (node (node (node (lf 42334217707533) (lf 138546787237955) (lf 42334217707533) (lf 42334217707533)) (node (lf 134702322573477) (lf 1135001672419491884) (lf 134702322573477) (lf 134702322573477)) (node (lf 48934106587207) (lf 140753058758668) (lf 48934106587207) (lf 48934106587207)) (lf 3227913)) (node (node (lf 954846693886673028) (lf 8264952072126085890064) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 516147) (lf 1008905279020531764) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 140753058955300) (lf 6241820749) (lf 6241820749)) (lf 3457359)) (node (node (lf 8412526040113556504708) (lf 7822203197156533583896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 112155421147208) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911015) (lf 7969876246530466807864) (lf 16040911015) (lf 16040911015)) (lf 79169669586960)) (node (node (lf 91277957943850287122169894) (lf 1008905279020367912) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920488879407095878) (lf 7674674271766769500168) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 139104664330421) (lf 8707836094666878156880) (lf 139104664330421) (lf 139104664330421)) (lf 864786796906020910)))) (node (node (node (node (lf 1335435) (lf 100060793167926) (lf 1335435) (lf 1335435)) (node (lf 3288719401) (lf 116553870327848) (lf 3288719401) (lf 3288719401)) (node (lf 123159329734800) (lf 8781623031379431981064) (lf 123159329734800) (lf 123159329734800)) (node (lf 206716105818200) (lf 1099008067020685420) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 11678122122) (lf 7526956208386795044880) (lf 11678122122) (lf 11678122122)) (node (lf 11437512784544570728486) (lf 8264961095818015064110) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973401685) (lf 9002839851673342902292) (lf 5973401685) (lf 5973401685)) (lf 3457325)) (node (node (lf 5972893705) (lf 1008885487811231760) (lf 5972893705) (lf 5972893705)) (node (lf 12953559221) (lf 7896071254737473241142) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 1044942876830105638) (lf 141302345474265) (lf 141302345474265)) (lf 3408225)) (node (node (lf 31339370061833) (lf 864774696171208728) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663051) (lf 1135030259721961550) (lf 1663051) (lf 1663051)) (node (lf 68726792233005) (lf 1108013064030961720) (lf 68726792233005) (lf 68726792233005)) (lf 819744752580083736))) (node (node (node (lf 11074183301) (lf 1008911876090257472) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783057) (lf 9297942734051098345516) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327135043605) (lf 6789194529629104635916) (lf 64327135043605) (lf 64327135043605)) (lf 141304224719037)) (node (node (lf 11879456905) (lf 1008885487810969616) (lf 11879456905) (lf 11879456905)) (node (lf 35737953558569) (lf 7822338317239982850094) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441764505) (lf 1071984264596013076) (lf 119311441764505) (lf 119311441764505)) (lf 3506487)) (node (node (lf 204817) (lf 9298167898639304491024) (lf 204817) (lf 204817)) (node (lf 141300197728433) (lf 1135007169977630774) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892547) (lf 7305793455477668479024) (lf 1892547) (lf 1892547)) (lf 3408249)) (node (node (lf 90673421238059478307651620) (lf 8265060162915189489688) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323595) (lf 1152998479547695112) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943791) (lf 1153035866970128452) (lf 16040943791) (lf 16040943791)) (lf 963877532842246168))) (node (node (node (lf 83572548509828) (lf 112155421147203) (lf 83572548509828) (lf 83572548509828)) (node (lf 1482805) (lf 7527136367765052981292) (lf 1482805) (lf 1482805)) (node (lf 119311307415701) (lf 7969885229540465754124) (lf 119311307415701) (lf 119311307415701)) (lf 17248821441)) (node (node (lf 3556974613) (lf 783705504831881232) (lf 3556974613) (lf 3556974613)) (node (lf 101717107974297) (lf 819754093462863924) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007699) (lf 9076590807967389319204) (lf 1007699) (lf 1007699)) (lf 3424585)) (node (node (lf 29140078370853) (lf 7527046284777389129752) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 8265060184905422045248) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 1153035865627951152) (lf 15906676933) (lf 15906676933)) (lf 684626312694005776)) (node (node (lf 130304007577741) (lf 963864884028997672) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707800064226900869260) (lf 1044926382142177288) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880243) (lf 8707836089169320017990) (lf 16577880243) (lf 16577880243)) (lf 138549404860456))) (node (node (node (lf 95117487743115) (lf 1135023665269669972) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 9298122878036193493036) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713788998) (lf 6493992585651732906004) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3457297)) (node (node (lf 954862087250813060) (lf 7527091316375616405520) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104751533025017898) (lf 7896125296833490157620) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 761933) (lf 6789194543922755797030) (lf 761933) (lf 761933)) (lf 3391829)) (node (node (lf 56628540203047) (lf 6715425574329711493144) (lf 56628540203047) (lf 56628540203047)) (node (lf 14362927298) (lf 1008922871206674504) (lf 14362927298) (lf 14362927298)) (node (lf 15638249700) (lf 7969885253729721565240) (lf 15638249700) (lf 15638249700)) (lf 79170072240144)) (node (node (lf 97318524510375) (lf 100060793061416) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412365) (lf 9076626821371245559816) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513849524) (lf 1071984268622544976) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 1008901984982138926)))) (node (node (node (node (lf 873787397950750852) (lf 1135007169977540662) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 35737416605737) (lf 1135023662652096552) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728595) (lf 1071984263790706696) (lf 1728595) (lf 1728595)) (node (lf 206715971371064) (lf 1108019664321953908) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 44531361882121) (lf 8264825971336519286800) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639143) (lf 864786791201767470) (lf 12416639143) (lf 12416639143)) (node (lf 5973401673) (lf 1044942875622146068) (lf 5973401673) (lf 5973401673)) (lf 3408175)) (node (node (lf 12416393365) (lf 7896125277042280857616) (lf 12416393365) (lf 12416393365)) (node (lf 16980091061) (lf 100060793208886) (lf 16980091061) (lf 16980091061)) (node (lf 123709823844560) (lf 1062977066549215270) (lf 123709823844560) (lf 123709823844560)) (lf 3514795)) (node (node (lf 11745468587) (lf 7896071238244798824472) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 9298167937122211463254) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127590605) (lf 1153051259327840312) (lf 139104127590605) (lf 139104127590605)) (lf 89620398800920))) (node (node (node (lf 2617319431) (lf 112155286896707) (lf 2617319431) (lf 2617319431)) (node (lf 97318457409680) (lf 810742496161595436) (lf 97318457409680) (lf 97318457409680)) (node (lf 102762974708232082422267924) (lf 1044931879968833548) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1153060609204256988)) (node (node (lf 114908697043081) (lf 6715389541134645952528) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655833) (lf 954858784151945262) (lf 3825655833) (lf 3825655833)) (node (lf 1008925627905638552) (lf 1153051256911921172) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3473723)) (node (node (lf 794641) (lf 819738698689347608) (lf 794641) (lf 794641)) (node (lf 140750441906360) (lf 8265105215404137693238) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 9076680886557006659632) (lf 1925283) (lf 1925283)) (lf 3539321)) (node (node (lf 90673421238059478307602444) (lf 1008889885857792024) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871693) (lf 7305577260705321746440) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976881) (lf 1153040265016705092) (lf 7449976881) (lf 7449976881)) (lf 1134996726496591896))) (node (node (node (lf 1155211) (lf 963882476215304259) (lf 1155211) (lf 1155211)) (node (lf 64325255864341) (lf 8265006130714777223212) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 1044949472155140108) (lf 134704470204565) (lf 134704470204565)) (lf 3416479)) (node (node (lf 99516071190675) (lf 8264925050528321617936) (lf 99516071190675) (lf 99516071190675)) (node (lf 105565532897460) (lf 9297978767246163886132) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810635) (lf 9002839860469435924516) (lf 1810635) (lf 1810635)) (lf 3391821)) (node (node (lf 88255274414894044026257412) (lf 8264916047727113371672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 117111747289221) (lf 1008911876090347584) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369543845) (lf 1071984266475061296) (lf 15369543845) (lf 15369543845)) (lf 774698305241579536)) (node (node (lf 8707709976289488486564) (lf 963865983540641832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523139655) (lf 7231916385199915925512) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389566517) (lf 1153040265150922822) (lf 8389566517) (lf 8389566517)) (lf 107213927022636))) (node (node (node (lf 112711552868493) (lf 1008923977362178134) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 810743595270570030) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 7969741118750436147220) (lf 135804250415315) (lf 135804250415315)) (lf 3391773)) (node (node (lf 1761433) (lf 8264961079325340647440) (lf 1761433) (lf 1761433)) (node (lf 12617924778) (lf 963869282075787316) (lf 12617924778) (lf 12617924778)) (node (lf 16980386013) (lf 8707655927592038826022) (lf 16980386013) (lf 16980386013)) (lf 3408215)) (node (node (lf 126455515504802) (lf 810731501045317656) (lf 126455515504802) (lf 126455515504802)) (node (lf 44535120453701) (lf 1135030259721961544) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908964) (lf 9002902921859335503928) (lf 1908964) (lf 1908964)) (lf 963849490866397200)) (node (node (lf 131403519221927) (lf 918839882200645672) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465225) (lf 8707745983091911983112) (lf 5436465225) (lf 5436465225)) (node (lf 2023543) (lf 8781713142954398154832) (lf 2023543) (lf 2023543)) (lf 819754099167117364)))) (node (node (node (node (lf 4630814725) (lf 918839882200670272) (lf 4630814725) (lf 4630814725)) (node (lf 4362477613) (lf 6715398563727063498796) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 1153055654153191432) (lf 14295916691) (lf 14295916691)) (lf 2072701)) (node (node (lf 3288473609) (lf 810727101253877776) (lf 3288473609) (lf 3288473609)) (node (lf 16577388723) (lf 9298023799943902789678) (lf 16577388723) (lf 16577388723)) (node (lf 6510288981) (lf 8707754996888236507156) (lf 6510288981) (lf 6510288981)) (lf 3522863)) (node (node (lf 14564139161) (lf 963849490866487312) (lf 14564139161) (lf 14564139161)) (node (lf 4362592303) (lf 1135007169977581622) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 1153055656166457382) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408241)) (node (node (lf 15772016811) (lf 83568118792216) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 127554489901094) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 1044943978355015748) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 89620398850072))) (node (node (node (lf 40133852274697) (lf 116553870278723) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466419) (lf 9297969755648862617644) (lf 1466419) (lf 1466419)) (node (lf 134704738771155) (lf 7674674273965792755724) (lf 134704738771155) (lf 134704738771155)) (lf 1139544861982818492)) (node (node (lf 1234031381231861779) (lf 774698305979777040) (lf 1234031381231861779) (lf 1234031381231861779)) (node (lf 31339638497305) (lf 7896161322331974303790) (lf 31339638497305) (lf 31339638497305)) (node (lf 778333) (lf 1044926384021225508) (lf 778333) (lf 778333)) (lf 3473729)) (node (node (lf 1297089473536000016) (lf 954846689523728408) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 581699) (lf 105558351347776) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1044943977012838448) (lf 7315693605) (lf 7315693605)) (lf 3391869)) (node (node (lf 95119232770189) (lf 9298113859841822457880) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 8707529810309797806088) (lf 130306960662733) (lf 130306960662733)) (node (lf 202317522370608) (lf 1153051260133146692) (lf 202317522370608) (lf 202317522370608)) (lf 95668450738216))) (node (node (node (lf 1155085) (lf 116553870327875) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 7896125292435443646508) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 8707836057283482812428) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3547567)) (node (node (lf 117108257235077) (lf 7527082309176361648144) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565532881048) (lf 8265006135112823734324) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321749) (lf 1044949473765752868) (lf 6510321749) (lf 6510321749)) (lf 3539277)) (node (node (lf 810742502000967812) (lf 7084333434206809341976) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 954875284410613892) (lf 9298113881832055013440) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638257863) (lf 1153051258790969392) (lf 15638257863) (lf 15638257863)) (lf 878301992559493136)) (node (node (lf 8707709976289488437388) (lf 98960878764072) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465414) (lf 1044931879700398088) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104664576181) (lf 1108013064970485830) (lf 139104664576181) (lf 139104664576181)) (lf 1008900880973979692))) (node (node (node (lf 7527046280383705464964) (lf 1135030264486920288) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002839869819446395028) (lf 7896017207143898185774) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577667287) (lf 1044931880505704468) (lf 16577667287) (lf 16577667287)) (lf 3522845)) (node (node (lf 1761463) (lf 864770298527350800) (lf 1761463) (lf 1761463)) (node (lf 532541) (lf 8265096207105371308084) (lf 532541) (lf 532541)) (node (lf 1135030266232471756) (lf 7231952430489609371686) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3359067)) (node (node (lf 31338833174565) (lf 9297969744653746339864) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453641) (lf 9298113888429124780108) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943819) (lf 9076734934150581715000) (lf 16040943819) (lf 16040943819)) (lf 1008913528579162128)) (node (node (lf 1071953480082866342) (lf 1008911876090232872) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5436448841) (lf 8707754990291166740488) (lf 5436448841) (lf 5436448841)) (node (lf 16577781975) (lf 1062977069904658520) (lf 16577781975) (lf 16577781975)) (lf 954862087988478004))))))
set_option maxRecDepth 524288 in
private def p28439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44a000c00100d9044e08982a505463bcc1438129186e30b46158c4718a20c9c0be837713e90a1e64b8c71193a32cc63f8c7906ee062414389ec8227185c39787310e6a195c32c865d0e7e1c8433986230b7a044c0948c4718a20ddc57480cf134d044e64b8c9d02260ddc4d34efd991204a46204ef98a9a074417b85cb04ce17b277bc1d5062a0c442f685f50ca6114425984ad1cfa3bda311c6190c453bde296853906da0b7c02a8ef91df63bdc61a810d031e220277dcc37025231fa77ccd2500aa35c45f58c891afa334c1bf8105031624ea61ac0930142027c61a4ef7977a3bc60948baa9dd705d42a6862b0b3e0edc1e484db1dca10fc2f546218c321882215c55b0add09c625982d30ca5074e13182f682eb153431585a10b3e05d40e783b70792070c0e9851709b60bdc32985c90666098c2f641758a9a18ac2cf85a11dd614b429d85cb1de213d427c86530bea0c4472c82f7037a07041998e6d04e20b342b8817508563bd6654812918b910ae21585091de7315c0948ca288573bcc2158c7918e231fc0be8943094a2852779cc970252311a215c109085626f2778c5170ca60c44777c5b31ddb065c17b4eeb8c5615342f585ed09f20c5428b83cd0ca6136422d827104d20ccc774c1bd05ed3b9e315854d07660f0c26d85c9088617aa772c5c909b5021606080e68103020400280849dc7180c3224ee18bc6177429e44c38616163c31343ab8c9e19142b1831309ee18f42bc80ee874f0e9c26183aa9dbf13b42c48e2c9dbb193c3234edb825e04d44cc4ed989fa18f2077c63b0c7a171c2a6853c81d303a400380ee9daf00c41af4ed58afe0e5a769c48309b53b461158e6e86eb0d1c242856906e93b3e2a4835c9d6f0d1c75b44538886114c26d4ecd828e15840bb4ecb8b8e0a6c3024ec984960bda763c4f907a13b161a3855f06e53b0e12182a29be735f46f2860b1be53b06060810086df0d1c1b74ebf8836136a75ec55700660d8275dc5c70c090dbe23e836e9d73157c1b84eb788fa0dca061c0c305ed3ad61a3836e86e30d1c1b8456d868e15b2759c4f109ca29c2758ce9d0e793abe2b586488adb15b41b84ead8ad605e2755c14702f51b86370874b0e193aa606c80df002d3a9e2e786049d4b14cc2f64ea389f2116a750c34706e93a7e20d84608cd71cac335468b8d163a763a586e09d37171c2f546a589ea0f3232fc65f0d491bd63a586f48dcf196c373468d8e821a3274cce290e1d3a5e37a874b0e791bf638b86fc9d2b196437c4e938dfa1c5c3574e918d561ccc37246c78d8e1c2c3434e8f89fa0f4a746c311119d19e635187330cf13a2e2eb83070c493a260a78cca9d0f15e42d04e858d461ccc3a14e83875e136a740c19703fd39fe2ae856e9cfb151c2f68e7b8a5a15ba2bac5750aef14842bb4e798cfa1d1a73bc73f0b16195c38f85c49ceb39742c587450b8239ce32d87229cbb0c2472e4e6f86220cca734c3051cd139b61698e249ca705240a582f6919f065c0ed48bb872a136a452c3190b3a18fa336c40b0a2613d41f5864b0c9e233c729866d117622947268e6d1cdd390e30c8e429cdf0c7416382ff026a394446e82251cb203dc194823f121a1ae42fc86618cc21a9c1454e6d85fe0af409a891111da186427885d70c4a1cf433086a71ca203dc72285f9121939a630c84f10bae1892722c31d1c89229609a840b114922ee73481351222162c45d46778e8219da734c2ff026a244447688bb0c3213c418e82b3043e189c732ce5706511a863a086a098270d241a584da8cdb394c47d866d167d2066120825e8cdb2c1c40e8819168e0fac046812f131e03dc0788b43002e17e433681170052037c06e8b4115b2175424782ad1b0a304c2e385ee8cdb03dc5a185f9103a20640788017168e13c418686191cca189439e873f0e861d1433086570cb2196c35386f50dfe19b438f86f10d1e39bc526819700f239a45a08e6d1ce3123c20c84349cdf0c341108063014e397c01d82e905d6049c152828a9cdb03444c780f7168617e424785051cd710642364e69968e18641ab846308b6105c26c85c908360f4c5a185870b3617e428284730bda134c18a815907ba075410085c09ccb207440c8e649ccf01e40ac81dc9ccb174c2ea8b4108ba118c20f8357002d398e1308e589cc338ac2e24e5f8b1606ca72ec4f10b16189a72dc2431cb3065c18a82f69caf38a435d48cf919e394e72988fb025e03d44c74e558c320c2c2c585c10e3a1c7c33086570dc21cfc31384bf1c4d394e07a8e50919f023c02b805b119e23ec5a38b3f152608542d68c6309e20c3430c86250c4e175c2c3858b15b2293418a8cab8476076a631c73f0cae1c7c2e14c1398c604a40498cab022a304a467c8cf1ca304c409a888c919f393c07b88ce9c9f0c7c18e8a86919f393415988ce9c9b04d447648cf826a242448888cf121a16b418082131c9717e4724c3290d2b1ae433086950d4e391e0f582eb05153916120828a9c8713c43124e4181c2049a71fc55b1c7b151c2b74e3b8aa60d8a71cc6b906511b0632f86c08d3f197c34f469b8e4a1a6a71bc1eb1c6b1c74719c74b0d2938c606080169c5f106c22e4e2d8b82189c715c71f1c531d0439f4e2789860f92712c30f0665388e18a81d68cfb197433e4e218a6614ac07b80f50c09387e10985ad0b85) (ReplayFast.packedGroup 6 0xaf447f47338e66334a72fc4d90799397622b8e3a9c8b125425489a28e97153c1b047418b76338a399cccb030632fa395c1f70e4b159c0bb44559826115238dc6191dbd1c5e30c8e748e2b0c2c78d403b8af200ea385c30b1cbd1c261a28f5c8c530d1479244c38c32130a1d5c3ab1db9054e30c8628828305040a94353867a0d4a383c2a71c891c1630c8e5c8d87186474546258c321892313c6190c4d1ac636186b08cff1b0c33f46b58e2e1ad2380c7170e291ba638b86e88dbb1c5c36e46d38e2e1b4a001c70b00051b6e39286da8da31c94368466f8e4a19ba05fc733017d1b3e39986ce8d471ccc35146898e661a22338c7410ce119563a086548daf1d0436b46b78e961ada353c74b0d4d1a0639586808a3f1c6c28f44d38e12134a37fc70509a51ade37f84d28d6b1c1c26946718e02134a177c6b705dd195635a82ee817f19c405f40038caa000a795c62b0a9a3caa7b1c5330b413d862b28ea09ebf12b423d4f13828a3c4a39dc34b0e753b561a48ed49daf0d1476b4ecf868a3b3a0d0c149034105de0a38176872f0d241cb4167828a059a0b2c14502c905860a2816082c705140b14173828e05ca1afc34506bd0d961a28364849b052c12644238696108a0afc14502bd390e1868e4286c30d141b0435d868a0d722bec1490af93af61a28ebc914b13f44524f5d877a0d827adc2db061e0b727acc41b090d09a6078801683bf09a417b41d983b20bcc0ef4f578aca0dc27aac5790b3d0f1e2a783c69e6f0e541e84f23804e3c8a772c5630af214f2756c32f05ed0a860a382a11d5905e60a3817886db15a41b646ef8e821bba22acee509b60324211444588aa11122bec57d1e6d3d4e18b82f68e070a5c16e46f98ac63ca20bdc147054205ea2b5c4d30df21ccc38141798ad605e2332c57b09b5012633280488883110426d41238246008c0294f51889a12e20bac549089e05d2359c74b0d660bba7a7c52b0ae13cce2ae8f329e9b16cc29986049e9714cc2d94463822a014a026c0230099117e22f84d508c50d8e1a283629e9315c47a3c5230b653d1626c84869e673ccc3024f4383c208da7a0c55d1c790f1e1a283c69e7f173c17b4f3d883e136a766c1f51d993cee14982f6878f00b41e383609e730f141da84da8d9311fc08041cb83961b2279bc1f1037a016c0d04cdf8aea337a2afc55f1e413cd602b80ab011d3cce29285709e6315142b842998af2168a0bcc29902f10d4619e801d06a13ca62bc85b29d83045c7604175868a05d2362cf290b3d199633286c48ac315842b84739828e05e2331c3450a920d8a092c12500a9072e39c8663009106ee0e581bb05ed3cbe30285631db93cb623c84da9e571684794c5330bd53c9e31982f69e4b171c2a9853c8cb3154c22686589c770d1471d46698e1619a2791c11d00a50a0e2f582470b5109fe14182f104fd11ee279851686db11ec1b64f218a9215ba78fc1450056057a2fac2cb058e25c22f7c0c101c916a62fa85250bdd16962d485230b493c7632586469e37186427680670986163c0d98f198e8a1a3e392868e9e2f100c1fe89a88d271b0c3494f15832a07aa789c55702cd111622284da9e230ff4787c2211ca91cfe0f5873f0e821a5a786c05700f53c2e2e385ec852b0a5417b4f0987fa10242018b7881d703040754f079ca60bdc2e7824c9e0b171c2f84f038192136a0bdc56b02f53c06327851c9dff0c4419c46ab8e661aaa76dc1371db53be602b807c9dd705240cc801686d70cfc1b5415580360552773c24305ed38b6050809318ad32ce08e80548c1318243038d8298e300c4073473b819211e421146838d0623a42ea88e28d07175c2ec892882ab05041bf8181006e055402386830ccb1cec3324c2b887a136a398c3fb081222a2391c4310de31d0c363c7330de1196e30c8e2c8cb30d1401383628caf14f42e684da839b141c329403b8a9a18ac2cf8ee7007505d601883628077153431585a10ba6161c2d581751dd600ec0e681bd1ca60bdc2e585eb0bda112422882630486304c29e855b0d8e193c10084890cb216fc38f87230cae196c39f871318562cec58f8b2f09ca0fd477c46598cb20ad477e46598402122463884af0b7e1c7c39086570cb21cfc3988c2b0c1e17e450d4c71840231c415b8cb302662872638c943128a24ec49e84e507ea18641868e2c8d8f194c2598201091216fc38f87210cae196439f87310c2e30ac36382c9056e2c4a363c99b05662632138c2b705922c1a01dc54d0c5605d424485a10ba6161c2d5803b05e60bd40cb81c10b6614b42ad85670bd617b4228827904e231c477f81311e01055e0a086c702ad3c0615286170e5e1cc432b86590e7e1c8461585bd168e0fdc5ac4eff854a193c1668cb3026628741438b3a9967122477f4c71854a1224659864f0c2e1cbc099865718e22b22659c2a50912185c39781310cae2a7c638c73f185509c613882a5091231c46598eff86e630aa77cc5030a153bde18f8328996709c44a24c718c2e1cbc39886570cb21cfc3908c2b0b7e083c4b64c2b89e21882339c7430c26197632c873086e71cfc32b872f0c2d0a1e107811382d633d2036c4890c2d00ee775864102ea12242a6862b0b42174c2c385ab1df2075477b82f105f20c5418880bd0bda17d4329803b0a5a14e422884b3095a0dcc73e85b303fa)) (q (ReplayFast.packedGroup 6 0x440e13081dca20317f429e50ff858e279a87ec06707e70fcc83350fb8336161287cc3fd0b8143de2d58646a1eb16242018e61211543ce26c83caa117162484550f185ea0772877c26503b943b60ec81dd032e08ea874c0f721d139ae2808e6a86d700e41b54153860e054a860c3ef218141e616090788d5302cc3544f69818e3da2722c4a71c8943ae189909286db0d1c1b6508d86264232789c0331e253b963238ee50c8943a6323864501ea158c30250e7862e03842f3827ca1cb194c32350e384263bda870c231067139ae2458e6aa1bf0c047f943c38b3a3b62147c3b30786136a146c28f05ce0a3286ec505083242f685e846aa1b712ac254849b16e51b162a686c4a1b3035406888869edf15147b790d79cfe192205dc0bb00a943562b185b286d70dec1b550d3816e3df2023c181008d0a5e14b8172a1a313c4186862682a7034c0a94ea59d4a16827a7cf4f0b41433e29585a2a197155486550cd82fa1ef2865c26f02c143262a7854d08b1431e2bf84daa18b03f400b50c3868a0d241e550c189c2419a2efc5df0bca14f285fc52d0a4217c285ec3e1036f1b9c37d41b1836e0b940d850bb826e1d8235acda918060dec6e144918c321ad20a9c4e90bb6054c3788490a17315ec1cb44918832124421a50b785fa081485b44c389c2401c26150b7832a06ca85ac21b0b8942ce20c86b6a16319b420846b58d6a189a857c2bd05662b325b4c2fd043e0ca252dca5b0b1a2da2856c4f70c96146a83cc5d70616162c31187430e8a1a8c3479078a15712c428b50a98bae17645b850a78c9e427a846c4f72119429627186c2a1470c4c32683388e2b06541038714a0630fec484502189ee18ec8189021062619447da50a1862618f284fc30f05a60cda84ec209032a163403581b2a13708240ca81e782d6079a84cc5ab040216fa830d0610e85057e10d8e8902be3c7c0178efaa12f193476c50958d460972849c64d066d42461178332a11f07ac34f83e4a0d70c247f285db0cfe1d24835508d8ca218f2845c4ed0c4d3a2610d8e88a11317342115087861e0cda842c6731c85420e2d58edca103193c28d507f8aa2058283ec16b03c90946128812c9cf341ac73c812c9fb713cc7ed507b8752132428550798436053c0d782eb04b941de0ff8641054541d63a28e730b7d41ce3a2868f20d941c626f849f0a1541be1178e6ca0db065410481b2a0d7163c2768152a0d313b4261506787220ea2832c48f0baa184a831c419091e11b2830c6c70869147e2fc828a8007000c28f505f88163f2a755c28502d60ad46818eab1b1541762ba901ea0b7142c82cc7010e69415e12082ad203941563a387010802142a829c40b20a313d428b504f82d6340a825c0732095413615c9022a09701bc00b5049848609f2823c54f06c51ad635a8746a08b17e438350439cca1892820c25f207f197c379503d8bb6407281dc4e90c263f5c31250398652395c313503789ee40c281acfd1074540ce1c883a2a063192c28c502f84824076183901ca05b0fc470f502b8c961472814c18119e9409e33f86f2a04b1b0439b5023844a0ca2810c4b11dba19142b18ebaa03f05ac68d501d84be1a8c3a18624a037089c2e250199cc2188280bc31104560ce280ac39107c9404e070827ca023104428e500f858217646c6500d88061c6a805c5d50bae2b8a804c3111fe91ab634d86aca00f1d1c380850aa00b01dc0ed500389d21b0a800c5d50c413ffe78c81ae85df09040b582ef0d36079a2b4c5691d413ff618882311fe93a1612083070bae1b0c0678e8504bd3fee71486c29ff30a0417a81d69fef017c0964ff58c9e0ce27f9c4e90baa18927f8c5d51c853d2e79785631e9519ee035867a9fdf08bc19c4dd5892e37527f6c43f09b53fae1b384709fd31ba41f24fe784821aca33dc34f1fca19ec1d34fe58606139c0358fe381aa04b27f0c4b31fbf13cc28c4fdd875219ec0964fdb895a146234fc69f0dd53f663088fd78cba1d0a33dc6db0cf53f5663280b718293f4e01280529fa31b743a34fcf8aaa05827e6ce690bae0dca7e5c39709b53f263a286db07513f1e2a78fc583aa066c2cf4fc380621d2a7e0c54d0bda14cc2cf4fbf859a38927dec02f02bd3eee6218c5f0c1a31a27dcc58f18d53ede2a581609f6b0b4419b4fb38a9600940b14f538be217ac1218f529f6303fc7bd4faf83d61a6c17744d38d3e134a7d6c6e70dfd3eae2968f4a8aaf155c01981629f3f155c7cf4e939d2611b22e5c5cb04993ea62a5842a9f4f1bdc2344fa5805a0d7a7d1c58103413e8629985230be13e3e01782771f1d3e7e01983629f3b0eb426d4f9b889e3b5a7ccc5490e1139760188e5c8e1300b43844f9784da05922c2c3930b093e560dc82f69f2704740274f91804a01427c7c55502c93e3629083709f170c544674f8980ee0f3a7c3c02503b13e162ab81649f0700940af4e118aea38427c0c02700a13dfe0e3807a9efb008402846a983f2023a1eac6a905150f3e1e784d707a93dee0fe8eab8ace3aaa225c1fd0e49110622584409ef30b441994f77848609e20cfc19f0a793dd631985a49ee714ac2cf4f718ab63ca27b7c54508553db60d182369ed713dc31b4f69852604027b3c4f308b53d96254849511293d7627a83ca9e4b009c78dc54906c13b7e02c807c9d1715242154e7591c2) (ReplayFast.packedGroup 6 0xcdc14d86470b56405c19c8201245627c44ec8ecb213e3ba41908a1d13ce064c30c830d04823eba8d4c005011d3ba679f90e89d9719143238563062203dc8748ecb0b9e3ba431c46579826195a895c5d72109331e2a985f2857302448d4923722563b6c91986450c8e07ec2b180f501ee48f491c86050a4a173c17b831705ae058492082b9029e331a921d13921a9490609a8adea47f09541298c80a47b476c11c523b8626190c2a385450c7148de8d48313012248be9178338a45b031c8de51a9a35248dc91691a90c8a191c07a80f72466158c048823d2256162c71086051abe14942d05239826a27fa91bc13516c948ce09a8a56a37b173c12651a9a45a427c8d48a3d24662c128d4d22d213e46f453891a90442191432385f70b5603d459d92351592476c50e90e9029e14943218161199548d61208305032a0c840f58faf0d2e1a6426286770d1a1aac09681ad04a60a2a8ded22d012246f4322864701ee48bc2b1833b1d96175c6b05233a37a48b40488647245e16ac19d811b17ca028438b523188263162917d1db046d48b676d8645245e47948ed922d067548be3228091046e0cec19c922d85363d6a715ce2b20353f8e18284eb1fc548ae0978942a4531cf43825227825e25aa912c12f1315488e7e7907f1e3e3c4c7de91de95ff175457f521d86464872910c2fb04bd19560ca83030ca9487e5308b850b1a29c2530c58914c10f0e18c83c2a43b483c164897ca4370c6417b521980ba481a90bc39321a9481e27c841507a1451e2fc848f0c252ebe7298baf0c793f9e006808e975f164c8a342a389f2136c1da8460849717645ca40a386423f9a04ec09d240e2b7a04ec2bd055a2c4204bc24b0545025604a8be5187a025c6a74095812a02740518bae812b316c04a8c08a03b0034003807c81a7176c27480d320394856155825aa4270c1c845467981aa19e2908c02100f9483e15e82c3133148362c385d30c7d3b667298ed8a41703542ec825ea41316b41f2520785662b52902c1f904713e8e17b81fb83f63e8a901cd291d4a349a900c64723ff19148a6ce2121a93a962a68ea48cc3198439e41eda29a1d120f4c1ed05d207a281ec4f101aa40f28fec02301c947ee29085eca3f303c412651f780663e1215cd1f715aa0ae458851f785520abc56f51f584560cd233cc67904bd47ce278901ca3e300ac0148278a3df0b4c87551058b5e44128f6c2fd036547ae13e802f04f547a6008800b00f5479e18b85e709f618fa8f2d1db0671478e1ab80e31d45478614d8648a3bf13e41e984d908c147761fe840716d9476e0fc8646a3b3009c1e751d7822a47568e1802504f1474e7f984a523a317541b951cf898211b28e4c54b0a8e09fa895d12b2392295a8e6c5330a5618128e5c54d0b411cde3588736a39308644ff51c782ba09fa8e2cd27198e06ac61751c384f246cc0b141b59e3206d27a7c5451e9d470629585a0a37f03ec00b51bd844e08844e851bb89f23afa7d1c05b1f4546e62528b909db313f476c8591228d46de21084daa36b1cf47f951b384f2155413e51b1a24e0bda0b7c02301cd05b62a88e86800705bc0b68002899b141474e86f507ca133423651af89d60344252843a9cab16b472a51ad8c0a19228d5c4f9079546a60318a70a22308a48885029999640a45ef51a3a296468c4ff51a785ea099c0eb51478c8a191c2b180eea22b451c4ff82cb133133f688a89ff041a2a72668cbe519fa06046685199862a09848cc51a58016005407351a3856a0b2c4c551a1862a17942cc8638a33f063c0c28d02a33b0a84324519b8936185a8ccc1c105ed435e21590d6a32f05ac15a8ceea32b0bd40ea51938042013a321c5710856157432151918846136a132c26505ed463e12282f697ab34345ea818d1989463601081d4a31703fc4e0518983ca0bac1445187848a030413c5177a2ee2cea723c6470c8a16ac2fb8e46a30b0c043125183848646068a982f6a1e30c548788278a2ff16c4324512f8b6216bc89740ef982603ba8bec5b11d5e07fa8bdcc13227145e62e9915ea2ef28740b58ac8a2eb16ac8b9c5f70c9145c61b384971a7945be1c8836721b945b626a84d907a545ae0a59130a2d3066c17b51678b1606540d74cab8b0e32aa8b2c051024d458e11f86b2a2c3091472c515f82b2037413f515d8ca619128adc47f096d40ee2ea84a5207543f68348fd121f945663588748a2af015c047515589fe136a8a9c05b011d45462f5827ca29f17ac13f514d80ca1b6c1f9514b85920acc4c55149858e0acc4f85147858e0b244a150fd89da163c87e51458af2075a8a1c2f7033643528a0c395011d3d1e2908f46a27f0bdc0cd85b2a27b0bd4179819ea2770bd4179827aa273023400b51379e06040289ace730d7d29862c58a60a2670ff480d5131848a005a897c3151cb2394c123853ca25b174c14051018c024402895c223043a2742894c73903fd449e1c983950341067e729819f05ed44960158f0ca2470c7c18e8a8ea2430bdc13081d4a23f091c17b511d8a4a1484302511ba1e20a0288cc2f71ca6066c29e5109862a44227cac31504c23e5288bc00d02014456111821113b1444e86a864487830f042095111844e27fa731c197062a398c0ea510f80b60682886c64521aa191a885c15903b144260eb910784c20bda882c5b10a79))) (q (q (ReplayFast.packedGroup 6 0x1fee2c4858b0fb100f62b985350a4e14e401e851d0ca2213428b84f309ea21042f588390b3e17542c48e0e807b00f419887fb012215cc005851909ee13d41df884d1df220e42c4806518d51fee01e857301661da23e2c17d1a2900f62b9852f0a4e002c01e82d305a21f140b2873901ee046c4228117247a123c9638840807b15cc95987fb0ed231bc2b9879b0f8a00f460585730f36149c29c84a510824a0c2f68dbe8ff7102c05685730ff631be1878ff48ff71f143cd85350a4e005400587fb01ca05940678c6f0fae0764941859e877f14d429383bf257d15ce2b992c1001602c402845738ae60d1c9518d3d06f20e0c6e152c7868a0d2c7b34d3d868e0d146cf837d1b5115ce29785270ae64b040058051068a4b1c0588d3ca58f0d1c6e652c58152076269ecde506ee36c2698cd3106f634f2960c345068e4b049519261a4c20e041c38d9e82af0de45fa401f803e055a961c8590b1221fa960c52f0a4e4b042b78c0aa583149c297834725860de496052c38a4e14bc1a2856f17e94b062b78bfca57f13dc2cf52bd8a5e14e407b91aca57710243c250c389ea430a95cc50f09b54ade1a4834b256b144426d52b38016014a5fdc38306f22fea81ac4f1206a4342958ce730b794abe10785c2a5570d24903877125561dca956c5d51d314aae24f85d50a063a62954c50f18254a9e186908aa54b0c3c19c52a38a5e149c2b8485187f610044284dbf868a0d2c6df52a189b246aa867c521219d4a7e4f180d112694a7608d8100a4e349c45ef50138bce404a94dc30b0b16138c31352998a9a18ac7855297804e38ea5b3c40107f62d9a943c4f7250d19b633685189f2f00bc7cb476d8f0a16243b652959db648b444b813112094a4e13889830566263a857d0af160e0ab456c435181820464080404980920d42943c313250d4a462a98e2ea51f039c84f80eca27f16342c5891a9cbf13e42a1ce5f08c1055e2a1815688c70c5472c913e808b008c2314001800201125eacbd5030e05fc5e4425584a6095465c40478036011a2b5c56b08e54a3604585b29bf313e41e94dbf89e611625ecc17f17952f5e5eb837917b1330626c84d708b110a66f38df9085236aa5e8cdbf1c352f166608bc517da05fc5e84cc1a51a06340c38cc0a51b33540c08d0486a713e422c415782ae0d4a6c0ccdf1bfa09546c0528b80ee08c40ec4dbf9c1210a46df49d38b1a274a944c3130c714a1e328863a9c5f13cc2568e2ea2070c5417a91029d3313c42858e991c854a1686486650b3d4a0e189865106714a0615a8616a027090c1679012a30b19cc8c2527f81e244e293ece730e251bf637e8734a4f7165c2f1863ea0c3400c2ed9060a4f305842908738a4c70bfc93142ef86420bba755c20f20e9124618084909a2707847554cc982fa344a5e0cbc1199149de2ea8d08a4c70c24931527582b2441a67dc16b19f549ce0c08d12a4e334cc1bd8d3ea4df35a41bd8d70a4db446c1af526ba4c2302a92cd2591815495e92b846088bb136426b845ca4d30c5c31f52678ba647aa932c0c501cd497e0a2925ea4c70c3452c51b3894e12a444641c79f3e071c1e7519fa33e46ca930cdb106f6373292fc14903ad49762a9828299e33af41ae8ed70aa609fa5edcbdb030e33c292dc5470a9609ea92cc1851a29446e019911aa34f197430a4c35862a469a5d4c3170bbe18fa5d2cba9186a026c0528ba499e7447c2f54cc9999233cc0c08bdca33f467c5e7818317d532f627e83ca978332f45e6817d178132f60c581851979495e75e827ea4ab129c5a15253894e2dd2928c075002d086613682189fdb138c270891a889311247f6524f827204dc47d524d827204dc451524b86ea192288cc3152231492610590289ff30c547fc52478a9e0d72922c0230501441e06e8034937712a424a849f137509ae1359106a48304dc4754cd3926e0acc49c4cbf997e334c0bf818d179d334e681818117d532fe6698cbf030e2f0a91ecce11816060468a522d8a0e04e476d81331115446e18a802d0062446a915c2f505e60a028d9ccf517be061c6925131892a127c5ad42119d4214b421142078422081a10ccebd04de117a10bce5322620bda103c2172456081c4e442179442275410c88cc8423084410b51518a5a14842f548b3895222ca103c203040e228a459c49f1329088e8d99150842f48b445982171139084610e82110446271a91cc2b3111148de17e8301118d48ce15b88eaa45b0814105889aa457083410188b8a44f0ffc2e250e1862243828e7d1cf0d8531be0a7821b18dd48762ab907f1e3e0f3a907c58d00d606c28f9c5d723e52bfe2d8860484972bfc1258b0495ff175c57f5111853e0bda765c29b05b10a7e14f922c987f483c90e8ade85730ae47658edb0c8a191c2b180f501ee3dec0788ee9244a30fc91c91111c42181492185250c86489c08d82d702b240a2913cecb05723b6c7749225187e444407a86450c8e158c07b86050b8e03c4710924322be02746964ba9986a2ea404c8bda987f3b2c76d86450c8e476c8a64ba7987e026c0508ba6987f30fc0498be6a44b04d44164ee9826a20c2765c2b906220cdc80b833904020a9432286470bee16ac14d8ecb244a427c7745225a44a489c8a1c16b0d5b07a4356828c9dd30ae43228311066e0a6c3239017245a450a765c6450622) (ReplayFast.packedGroup 6 0x3d442a48318a163fec38748158c8a0a6c19d4809859a0cda3bfc3f107223f2205cc77f017220c23bfc323184e3ba43bf87f38a6a14bc07a808b0b664af23e6c5ad0cb50bbe27585d91ce109869378bea844709347d141cf87e2419a05cc2ef04c2088c3f981cf1012149c29780b90f9a15c41078c7e9013149c29787f3002a002c07281210f9a05940bb85710fc3083c81447b5834a04b2177c26106620cac10082230fe6073c4048305017214d4297852705dd0986130887f0c9a149c29785350f6a0804130887f0626088c3f981cf10120c1405c82ef802a002c15c88650b661dfc2d682310f9a05943f0814f032a2e6c63982ef01ca3ed440a47b584c221fc1ecc64d067509860e785270a72187c2f688090bae073c404852f0a4e1f342b882c11b19088e0e78809060a02e4111864d10fe13c473487470cfa04b42eb85270a7217b4045877f025e018c04c87b50fc203dc07a8ed104563b046404223839e2024111901706721f84189887f20f21f32111c22f05721dfa0e7c7cd109221b405c852f002a002c13088770f6a039c25281cf059a205439c808b0fe605ac63b85a7178d073e43b87b505960c3c05c852f039e205439c8c7502d642443f941cf81720d14642830f0a4e002c29c824307b23d4c1118279238606fc0e081cf1842322c1d0885890ef0c3c169887704863de4636823123ad21de297906f02ee1fcc169886d061e149c40a82b502d621dc62590eb10fe3a6c93b4c4b868e0d2c636811d090d21de40a852f0a7221dc30285f91a150986424886d0efe04bc3da82d301ee21dc247826101ea205442a82b50bf204646c342618efe04bc3da80f501720982424c0b910921dfc09787b505a6038407b8c4a909331bc424830f017214bc2938c6d0ae20b345de8cb50e720cc463c818518fd31be424830f0a5e31b413682cd102a1ce4636852f0a4e15c46379029041e022c3f94c6f845e0cc480f87f298db14bc293800b21220ccc0bb82310ae2058c65f484980162124029811d0ae5312e07a887704c3205442a85f9056a324205cc0b90016014c3e682610efe02e409787b484c302e43da8105254602e43da82cb17d621242978527068e002c1a280cf1012312c41882cd102a1ce45e7816b0fe608bc938817d1786098472c8162989702e4613c1310f690cd6166833497df474486f4bd1861e0f625e3c5350a5e2e6604586c98b6619222d3c01505361b2205cc5a7023e02e242ac52f0a7203dc30240b9817220c442a85a70a5e0d1c29c8345023a03d407b88150c0a21dc2fc8d7917de35ac1bd884890e713ec2304855858e1f32420c5d50fb920ae15a816b1a15208e6668cc3030a2f1a05cc0b90efe14e4293852f0b4e03340058011104621fc186812901ee21dc60980f5023e4af440a86050b5617e44158e6d0402403442c84f910da17ac2ea827f1efe31b2415c87f0a4e14e440485ed0bae0ab46cc48278c9a0ae205cc0b910fe208e18985270a5e169c8f7880901aa21b425788490ade193429c852f10ee0d1c7da88150c0a21942fc83671bbd20762b79270839f0d241a2859d00ee3a3a05cc0cd0c3e0c3440e80b910da035440482d320de1fcc187886d0c3e149c29c85eb1fe609fc3a2814d06661a3c100823122ce1f8205cc5350a4e0d2429c8345069613e423085ed1cda08c40e780b923960f4a40ec61f0a4e14bc29a8347068a21642cf92c30ade21246ec83ff1bda36e4094837b1fa91f7618090428f5f0c1c73290028b4f15cc424442789f6116a0b3cc130692059c27984fb09f2110404143d984860b3413e40838a6a149c005801107b2109c094881d0106169c63587af02661e242c787ba8f5f21fc2c787e08f530fbc261442787b2002c008881d10aa020c0998823184d0f6642c81330f39059e60984dd002a002c1a280e70fba32643d48827084e20742868ca7068e32845cc84891082059c1eb83d90ce21bdc32285f708fe11b43d7882a9083004480b90e1011d207640e87b5025e04c43bf90e11061207609b813902661d4487087948f531f7400a800b01ce00443d4881d10e61e242ea87bb09fa21043ce48738266215427e85d510fd21563f0800b00222164420c08300d6309a40ec345193214d4293850d09ee13d465385a7196e0e6c2ea885c8f530d1464c85350a4e1ea4099886d0a1a13dc27a8ca70b4e21541cd8cb68fbb14d4293800b00222f44094881d085e1ea43ee813310da13dc27a85a710e621540418fb8903b04a400583450022312c04184f509fa207409988410f512f4600583450022209c2178bd102520344625875100fa04dc27a87b497a3209c06890e10f2a04e43da84f7108317543dd48278f5204c4097882721c21dca411c06b0f11207643680d10f690f2e3cd81331091073e29a852706920d141e583cd039e1682401c70f0a151ebe09887ae885313dc609403da54600f21dfc22b1d190956374872682cf208c09887a2807b15cc0b38769007a04d440e4167a06e15cc42685350a5e149c29c834518264a3427984f5107a191c42085eb1072167c1f892b70b1210a201ec03d0a4e005400585390c9e147419d8c6f01663be428c833709ee13cc1df8311061e4a3c2f9816710ba1e143f280650b1a3eea0b3c5270016059c3fd834517a233ac6cb8255100534f6327851898df193c422c4f50a31)) (q (ReplayFast.packedGroup 6 0x4146434c93826220ca5dcc1310ec12ede09781350f212ed6048800f011d202e04585b30c8d1fe63fc880b19360e14649480b86f60dfc64a47f9976e2ed41bb8bb885630ac415582a70f210ac63c682b10ff11f8e2c5880a8fa71f4c2eb87e29b331e342eb87b69b0f1f042eb87ce9af3162c3db486f901617644374d6b8baa1ffa685c3f1202933ae2029030999b44fc45e8589118d330e20483fb112132861fd840113512fee38086ae97e749849358bfb02ae2fca64cc5270f793246189908d0ca24a0c19b857d0a5d32161b38dd4990314141fc8c7986ce0f9a102c2051ded03be077864498eb021c0054c738bfe17ec29e4c6d8c9e1912625c34f0745311632583170c75309e27b864501de191a610c5d7057a46120e8c1c103a20bda609c55d0b9e14f2014c0570052002a077c5630c7a15e40774bcf896640da5e3c5790aca14f25d4c3cf1e26337a5cdc4f50816146a5b7cee70c092d9e2bd887f80b20e5a005c00b1c6121ce005927e90b3002c88c485580162ea2428c00b22d521360059242842f002c10b4849801646fa134c00b04d120f600591049073002c89c47f3801644ba0cfc00b033d1fa6005913c8fcb002c88047d980163b923ebc00b21891eee0058ea88bbf002c2ef47a38016412a3cec00b1dd51e6e0058ee08757002c1d5453d801614f200bc00b002d1e561b8852b072d1e2618f869b0d7e0ca23c2d04707a20d7a3bcce51131e04bc47d477381fe12e23b8c4e920c11db6013835e808f011c2c585891469011e579858d147d00de01b80468ed3008c08a804e8ecb42a48058ae88ebf106c25684588eb30c340358e788ea30bd417982788e6700cc2ab8f8b1f09169e0a781b080e3002c038925087b30f6449c82bd12690f6616182c913b90e76067929e87372dcc2478b6e812f171c04b4345880a2d9a05cc0b9068a31541cd8c44868b0e7c1d08da68173379c62f839d1b6500f617d904c80170f6400540158d8e1b62008c0530179002e008800b017100461a292a90079002e005813902661e52005c01500160c44008823106660f6432485a70ed10cd6186812c80230cd405c83d9002115ce1668ec28a7308ac74043cb8c9a191a008c133178d002e1ec83350172002c09987890f4600441ec8335017204cc29c88590f35004605c850309ca0fac00887050e8e1c0428584890ae60f2a29cc4fb182514d660d81811a3514be7b482f68a4f1ccc214c429031205f468144299a4a05fc67a43d9802a212432443cd8d860f2624a90068693175c74c43478e7a458c17b4345802a191a05ac21b2051004609987ba8017304c00887d7001602d419a80b9002a0f2427e883d184e21341fd858b1bee022c2d687e880230d149518011068d0d160058c27001602a405ac349068a0f3429c83ce80230cd420280b880170cd405c8851254614d429385a31bda4a8c00a8def0b6e352c00583470fae163441c400b868a36a400580110852337c1ec87d9074202d462b44298a4e002c0b143d9801600440d581a718ae352c05ac0b500fd0d2e6f38d490b6e37a219ac0151db9059e0c5817d179d020e1878334802b00541f587690a6a14bc04190ad02ce430c609928d255213cc42a91a5069604bc201879c86971db43b9875101a232da0b3c5350a4e21cc2cf4083802a1da4041816718260d2c318877082cf02e41f58349068a32f4428408382ce00541f5808307b21d9461343d990a202e2041c0b910a202e41f58349068a3e248d58133257604dc3b9875101063fc20b3c0b9002a14d429385870b3e304c3b284f902664aec09b90d10ee61d44041c73d01ea03dc37a875f0ef217e47354015982600543ac81670ed214d4297800b0022020c94684f30852215427a850d00fa46943f2408398260d243b88441069613e442a8082802b00543b48c130a1e02e409c83d902661fcc3ca475982ce14e460940158eca005229cc5350a4e30842d140158ed2059c3ac8785002a0c4c9174015802a002c94785390172304c29a85270b4247a427a850d0fcb1f9442ecc59025232923c2c76502ce14d4293864d0b421d64327878523d22e6c05c478589fe304a3acc87f0c9e19343b281670a6a149c2d080b90b5647a462587e50f0a04dc3ac47858f0a4a6c3fdd2b10e891e1609b87848fcb1fec3f2858d10b9312e1a483451bf114e629c813321d22f1a43fc5270a5e304c27984f90ade10346fa47718c8a21548ad416782ce1d9629a852f25190f6609b81390ec9059e29a852f0b66002c008877100fa0f6443f8c4b0ee214d42938c6d0b3e14bc2d98011001601f41ec887f0ed214e49548c130a1a13cc8ed8f8b174a17cc08e81671bf931b621485350a5e16cc3b88011001601f41ec887f189704dc05c43d9832e14d4293800b062208ac0ed81d50b3e0f64731816490ff1da43b28139026202e43a892a910a91dc629a852f0b661da4636877110fe1d9409c8c4a90ff1224188822b1fea02e42818c6f0f0a4ab443f877298df19341e14c6d826e312e05c887389ea304a1a5c349068a0d2c220844910e5309e29a852706920d148f483cd079e308627e85a0978f04dc3a84b9b826e4aac3c247698ae600f405c83cb026e1fcc3b4487f89f2304a43bc30121150d1e1a383450d6921b6266870d0a1521961b383de90b312f42b946e18dc2142a42ac6451093) (ReplayFast.packedGroup 6 0x14dc29880ed0eaa2ebc3a940ed80fa03b407287c281db01f40049009024101f63c8801381da00262988529028e05140a5853b0ef6052c29b8531001201f411785b3046214a43de87c70f7e16b45dd85a100261f3a29dc0af0011052e411807d8a6e14c4004808b0b661924057807d0a52051c29d814b028a1f0c11a857110b232fc14d82d696cf162c5b34bafa51a3c7203ec07d001214dc298853b011603dc07a85b323592d9e1fd84e30cb501f6004874d01ca192c03e482d97aa343466c818117e11dee2b885348ec30c2c834858f1ffd14d629a8ce68eb7138c8039002801f0c547734009801e2ed4004400f801e00240fc8bb701ea03dc298853b2359003e007808f1ca60cbc8ed40138b163862004c75b00121d841958e5280130024009475b80121dec3ad8823865e394a3add0870ea61d6c29885290ae20b046c8480d857a1f72343c557005e117a342c4fd0c7d19ae0ac8850853b0a7417b46698c561b120a0c8a5082500060a086850d0e19ac33480008ce7138c2eb86730d85202e2a385450c6d1fde1b0836300930ee41d68c2a803b0074024410b821624d23f7c00702011d66277875885df035417741578702055a3d5c2090f55145627985148fcf052c60947e3895a3d623e8c31123e91d7e279875e8f930c5c80947c189fa49ea1dbc3b716cd1ede2ca90fa82870c8472340038286000a3d8d24724d9071e0e481c68f570c2c8b347a586322eba3cfc31301df193407783ca8f1f107c22d478b8c96309a3c0c3190b3a401209ec78b0f3e04f23bdc76100270394009413d8f021e2c72983110f4a022c3c7813d0ef604e43b0478f81ca1e3a3d2c7e7027203943f747818f16321c0f0820f0f011e7e0a4814b24351e5e156851e8f231f0c09c87c88f1f1d8411387c28f17080409087d5044a1ef23c0c7c304261efa3bacd5b02fa346a3a6c7b1105a1e42076cc87024101f629b8531101500263aa8bbb00fa1d847298319062e0024325801382721dea004c009001e01ec3b080130c8e481461e8129177204e4641874d0ef63f84076475d854e0904910475597761d5409ed225012204f485d407d8012003c100875d0fa22f4c03e475d82920514100875d0fa20c640ea475d8292051418981d502411d568568bbb206e144c322847f0f2e2eda192c11f05b90ac608182de81cb1d54192875d01ca0ac40988135101a1d32158c5290012004c29d814501ce453a072c0e506460c6c72940e58eaa0c9419180e50eea03fc1584775862a394a072c7750eba1d5419280e517660c7409880ff0f1d03962948009002614ec2f680e51c5e208c3d247758eaa0c8c64987b68ebb1d5419283230a6214a429d814b026204d43db874d01fe022c16c878f0f160c7442c87c10f3e1cfc3f1475581ee0c963d58135064a1e0429b85290b4214c429d80f50c0a1fdc3ae87550eea17e42c58e108f570c9409a87810a6214ec72980f5062a18143fb875d0eea2fa43ad85f91c86456438347978a6214ec07a878d8c0a19123c3c3671b990c963c08e5302621e5c15e878d062a1e1c09a8327064a1d34045878b0f3e1cfe0ca85ad0e7e1c123cbc1310f5614dc2988013026a1d34080808b0fee1e2c750879f05364a342d68d7506ce1e5a5e4c20103a91e963d28c8e8f0314c429d8131026a1edc3c080f50c0a1fda5d9c4f105fe05240a58145062a09ec13c85d3019a18943ee8747040219f47fb81d4973302b40ec487b89d2175410987dc901b14dc00784f30836417c7af47ff89d2175424791848fef14dc2988b988fc704c43c3475d826a1d723d8c82d02721ec2069c24101a5145625685148f4b1f8c5d987a48fc7034406787fe8fa7409430a47d18fa208a410f87548fa31d8411087d485630ac43fb880d05761e3a3e0c7c10fa2087c3f347c18412084c3ea47b5887a3ce2090c1490296048418982f6824314a429d87b50f822f243e98e53061e0cb45f085ed024221ec6bc8cb9019e1f8a43dcd991046162c43d84f3025e1e04058851a97c32f2408d87c08fa705240a587d3061e0bda3e9cbc90292052c3e982f682430024009812101c91f4e1968529028e14ec0a285ed0fa6358468f90cd19d92f262988529179215c40a3814519312f265f08bc890f704cc43d4bc98f6a162c3e747c18f6a1f0466a830f179214a40a3853b028a17b40c587bd1ac2069c6764bc9828e05143e98d8719a2069c5e481851989335619c87c18f6a05240a582f7065a1f045f0c145028e21be64a8526904721bc2eb8d6a8f831f3c2c587bc8f6b394c17c830f19d2208c19687c117c21ef43e785370a521ed25f0c5370a52051c0a285a11789208e6ca8cd48317208c0c58cf903022f826cac53b21d1335666a833a99d3394c18782f919d2046c00480529abb051c0a28ce31a2e05f46aa4cd5865a20547ad4c4399aa349c0d28c4299d333a43e0c7c10a6e14a40a381450b423354682817d1a4d1f0629b85290a761f043e785ed0bae16846ca4ce98a6e14a40a38145192a149c3e787bd0f6b43443a3867d0b421f3c27887c10a5214ec0a285d70bda357467482530f69325629885290add321e0a4814b06220bda5f4c7810bae1d6a5e9c59d0632497a5ddc3131ca5062e0c5817d17a52ece06a878c905b04cc098882c82232eec084810f02222eca5ddcc8717d2041c5dd4c87821a)))) (q (q (q (ReplayFast.packedGroup 6 0x14142b5c4f106820d0c30c86b70e7a0c342b583a30c0e18922b5c4f10c320d0c19f83410ad51e9e09087a710c510e619e834301aa10e23d3c12101ee1ecc097877d011603fc3f8881301fa0adc27881210f4e3a1440347a7810e004c090833f068216b43d3873d1d3a0f8c1fb88468f4f0c3427881211fe6390c313870510d6174c2c387df01c608c40ac8ff88f07033c16188188eef194c15c476789521d9a3b5c495093e21a23b3c49f0f4d03e609082b30592204c07c87b28ec7140c3d4474f867e0d0428183e08df7191423f84851bad1b4e1fd850a8da31b5c40146cd810e004a22bc59d114a115c7c4446989f61e7a1d3c16b0519048623483a70da2210c25086d1024211a4275833d06861f943664121824211a41d380d101aa1eb485388048d9b1b441d381211dba16ac36686e310c20cfc1a083e28da311a4247812108d20cfc366834121ba13ac19e834318da17dc23786f70dde10cc06880d50f42429c3fe46cd82420fac36684dd21011b36090864f074e1b3442183eb0a3a1224090807d18da212c2fb861910921d3a366c3eb0242420427a84f707d6147424481210d9a1b4428283ed10b631b430c85f70e9d1b4627a83ff109d1b361d3885707da2182090c1210d9a20d485683eb08d20e9c414881b091a0cfc1a090dd10411b3623484e90c3204841d38829103612341d18505104111a609084691042048423483a71052206c1a1833f06821414366876307ee1b443c9849921791b462348121104a12cc81b847b106a102c41c881e8d9b0484234881b07f20e9c414850506860cfc1a083e10dca3a5424b846a88d31b34279864f0a3614642448edd0b560e9c2348843107a2182234c3eb18da17dc76e85ab0da20d0c19f83410a0a0f7c0db84688da331b42fb8343067e11bc37d86d110760fac369474f86860cfc3c146cd80fa1b34853880110e216a42eb83a710d220fc24b833f10aa03d46e98811023e0ab46bb46cd80fa21c432783a70972146428e84f507d620e442943a7874e1c8436647238baa1d62390c47f18d91b4e19e833f07151b36366812110360fdc41046cd874e215423f86cd0c891b2e1c98016897f1b4c39a43a7874e048425f881b103e0ffc81b8839106912fe1d3807d0c9e3f6c28e83eb097e20e441b885309421f1a25fc8711096128436543a789ea146428b840b0242193c3b1812f01ee1e4a1d1c343067e20c2090c121074e0e8c09a876a874704841d183a70116213c3f5833f06820fdc2d68e1f04aa0f8a090c3a309ea048424484970a2e102c25f813501ee1dda25fc3a3095604d43a741218d9612fc19e833f10aa048407a80f70966047c3b388170566358c3cc8d70824304d409887b902421d3a365c8550e4112fe39183a310aa12fc32387210d9a0fdc365885e8e430cf419f8dcd0f323672366c33d067e144c6cd87991b8512fe1d185ab107a215439184f510be21bc43084bf07d6145c365c4b302621e8225fc33d06860cfc1c586cb0d9a1b3c37a8e290e4211ac23785bd0b8612fc2fc858b04261b0c40787db0fda396c3fe483d867e0d041fb883d07c63a74365486f867a0cfc2568dcd1d16367242acf57249521362058f5e8f3315dc7904767867a0cfc856864b0f7e36947628dbc87470e9c41b866d091204d409887670f32102c25990ad07452126282883a8cdb13d4336851687d306dc1f4483d867a0cfc1fb838a90670524009835708b51fd60168e3a8fb30d843af47c7867a0cfc6db8dd71f1a0d723c1c7c71f4d0e8e4258723107d00561d1801508611dbe32590ad0c8e19142b18411251a15e441e43a7826a0e643fa87d90ede20e41d387828feb022c3fa864b0c8e19142b190d51e5220f23fac13109de0d0c19f8341106620e43fa87b910ce0c7c10985ad01ee0f8c43c86e30a0a19c4176908e907b191c2bf85330c8a13dc81b90c70c6e3c0c23f843f084520ce1ff883290730cf41a087ce90670fc441d475784260c041f885ad0e350e9e19e833f068213dc32587a50c8e1d5c2d5806b0b1a0e9c36a8e9d07c520c63e386f708d5208e37684308fcb1bbc21947d98fb20fc41fe876a8fb3213c201876e8faf1adc8da47d58c9e3f6a3e7c58920691c8e19e83430baa13a439190de89830c3c7734437886e130421d47c58f8a33820dfc1bf04d51f1e1a083430ce11f0e15982b7055a25c23dfc4f70f7a18f431b83170aa63c1432247bd8776491a004c31309fa00223ddc22d1d011e8e08f829b05b503be054919280130024077479f80121e7a3cdc00918e91e460048bc68f170024639477b80121e2a014c009005101c60048070801700240054755801221ca3a9c00910a91d36004884c8caf002432b462980122122134c00904d1177e004883c8a7b002441c453b80121f9229bc00922f514a600487d8875700243eb414980121eea0a3c0090bbd051600487a2827b002431440e580121e6a03ec0090755005e004853c8027005c004cc95028a04f4009814705be01f40a48ee7028a04f400982df0a6e14a418a831701ca16843ea88330b1600220a3c013027a1d3203ec145002604f416e400980fa00246ae413d827a0516004814700fa0514437413d80fa14ec10d813c8a7701f40048147028a046c64a90288a6304a4617414b89c6129c28183f51061048620590ac81db13cc25c407d80fa) (ReplayFast.packedGroup 6 0xff402e865b0b0e481c5c88c631fe11ff63e485ad17151fc6299824c8fdb062c09b8b608fd716b45aa47e5845639b23efc50316a91f6e3a1824121291f1e16086168f4f06e40e282f68d9301940318a5e8a6714b429986c887e70fcc0c5812f13851e8e02a8cbe87e7062c09a83f28e2f0ff42e140f9a206118a001c0f900050fce3d3818b0f8e265c3d183f309ea1f6c4aa82210e2d1f6e0cb83110a5e3b421f9c7c7135a13b40c5858900ca43443a286db07e626d23d1c7c703161e9c4cb89690fb613d410a87179dba193c63690810b5614642b183eb0e2e1e8c4aa47db92d2062c4d690830f911f2e18881971e763b423d1c3111dfe0cdc14d8ebb1ed21e8c7608f9505011f262c48403042a1c6c2e082e505c238da3e3c12f03151ee62d68f108f670c7454647ada2c2396c08047a98a7619223d3c18b0cca04bc4e047a1a03628623b3c50313691a1e1858b668ccb04dc0c5460789761172294d11f16dd0d0e53690791431062e0c58529112a0d0c49586650c0d14a60c58133026214a449546658266225407a818b08d243ac3268925023e191424f8f331c0d0d0618983cb0c9a43a40fd8f3f0c89062e0c589030682181c0c5c66503160804188822b115a23543b38edd18da193c2d585f7066e0a943434793894a17541b98ff08ecf19940c5822b11aa22b40d1892d12561d9c1988133112a03d447a81730efb0ad43b5c16b003f340c2bb85710a8a151c2a4854b1a0a342467f8cbb0b12175c2ea801e8ecf19940c5822b11aa22b41888201066e0a9432386450b5617dc343c29b228623d2332c665120604e41a0c92b06821a1a3a7c2b30df713a442046b18bae2032332c92d0d62193c461866503160c3c8f282368d63230c496858b12564a6c3a28e730316080448f83fb0b8919c62c585be83171ac433889030682062a379c7051cae2da2358c67112061a1e09888948ce3062c7fa807d20120c3c49688c30ccb239483c88ac831724ac0c586078272240a0c5d0a3031624b2284cfd72501062e4958133112a39b447280f511ea0ab418282410316230c73485d70e861a8c12e814f1159062e4958133112a39b4472830501ea23d412080f106220ccc152929d115a39a42eb87430e8a1a8c32e8e7304ba4a04308814d0a1217dc32485ab1ef6170c0c58e3f02cd15ae7e890c08a5301f4481447386321dea21cc3130ca2408464843a38ac64354231824323990d061a088d501ea23d418e8343125a0acc1d1830121c61aec35f8e291ce6422c48b866d123e0fa61fb8e1e874712cc43d8924868703d403e84f70c96240c78e86450682158c8e6911d011e017432b4341868224b409c892b09ee40dc3bd864b09661e9408c831723b6249446188e501aa087c641434186820e8c07a82b311e90d061a085d5124a12cc09c892a868303d447a82b30eaa0d041d185d30bae1754472892501ba09fc8af868686830d0407a88f505660c7448f8ec107d224942ea834287d303d447a82b30eaa0e8c2e9845f069a0d5c48b890d07220fb43e743a381ea23d418e834106871f7411288ac868313c449684e509d624ac5e78924867b1a9c719831d06790cfe2b18f4c867b082c0b59188852342b4205876e851b154c1ae40f981f204cc09c84e506860cfc1a0828d0f261e8428182910f5a0e8c37186710c321ee432684690ece1bea148c0f902660a343d0850302721e4c1f4856b0c9a1ee2146c0f90272139407b828d104220a4281849505221c34369428d81ee03e4272834306820cf4430850307461b8c338861910f211a43b5828c874703e41fd874e867b03e42728343067e125428083a308d615ac74a87110a160a341fd8866851b1934875811f1745048627d80e50c6d03e6090860710fa0a344358473105e0c4c326833701f21ecc16982d1100e10e440940f98a520484146886b09d603e443a833d06860344431843305221bb2294c121051a21ac07c848f10e911ce09081310f6603d44318813056619921f4c50506860cfc1a086450c8e17dc2d583e908e50a36090860710fa13ec146879f105d0a3609088630c0e21f414685291026199609080f910ea17e435886650d711ac617f812121c604d43d387f08ccb048407c88750a0a0d0c19f86f508e514a6090813101ea1eca148c50506860cfc37a846a851b048415e82b30592201c40987c90f6505a62fe8648828f01ac83640f98242181c43e82910c8a0484301881301f2201c303887d087221ac234828c81f311fc24181210c0e21f40a380f910d613ec8f390c90cca1e2a0a3c1210c0e21f418b85fb0bfe0bfc184882f0fbe19348d0852910b218e461a82b904621df207cc1210c0e21f418b84850bfe03e40b4878b028e1f1c31c82918c9a0a320b4c1210c0e21f43d486f30242181c43e833d0c8215e431c85d3235e05a207cc1210c0e21f418b8603102617dc35880f90fb616bc2c087f105ee0c8411f829102d61f2a3edc1210c0e21f43d4c3cb051b1ea4417416981ee1eca07cc6b10d820484303887d062e121430188130bfe17dc3c581470f8e18e4320864d105e03e418e90e3026a0a345b487f10efa05a43dd87de8f8f0cf419f854f0a8a367a21cc4eb060a09042ec82ad01aa410421c47a781161df2303c1210f4e20bc30388750f5303dc09887b28c0f048430347a782421e9c43a860790c6)) (q (ReplayFast.packedGroup 6 0x1c0436e907a98eb04dc4404c73826e221a631c137110530f609b88988ad701ac2b54c39894e142a3cfc4dd0f3e3fb241cc20f107130d6254849f12a530be74e8860984f17a407191c6982716242c68958903312a4253896083b7051440c81db03b2066c3ce815b002d2fc625484a7093e26825f4c64d21c10ce6059833897730fc45dc433d855e0cf248fc5bb123d21c62048cea8f070c143c14273881221c2132c27304c9212618a88489027037c4094be7845638925f0ced1032e08ac18891208e7f082439f439d82060e725edc54b11791b9e09c86e697b304cc4c746e78dce2f561fd840116912f4e0cc819b072d137e27084df13552f2e03588b88c734a9c4b645818c8a17ec2ff8647063201bc3d288190c72444c27d85811f4245a413381dc977316b45dc406f80e601bc1d54bb98b1a2ee2102c2fd04092f1e2eb85d512f11b9e09c86e697770c2c104871a8dcf04cc3734bb9841217025dbc6e107c91b9e373895e976b3a7433246e7932616b43734713832a082484746e79326140c4c8839109c20f9437387130a16129c4c74bb3863a0c7c5484bafa39215c25d1c3fb10712d9e5b38cde972f009c1b24831a37a20c241bc8370b652dbe0c28d1a90c71914431864681f30c4419b915701f12d9e6648d4a906f066c8a241178236045c01a88368f8b08ac0cb83110f89164e31885931f95109e20d842690df3ca44374b378b3a22947c781d895fb03dc07f82db0665273e20d804f004e008c22d486f90de16ca43ac64d0c9213fc769486b877a07623e2c3bf10ea075a0c7c7c51aa1060e4358bdb031e060a4ddccdf13762f9c0c08d00937706345ec496f8b2a240a496c5211ee501460cb8051004a4632495d16d090d24966a58ded123f16dc6f749179f8a0762486c4e309c226c20c1c18317951c6627184e11569197e32f871892070c5473348f589aa43ca472c47f0c89235618e831f11951ec61ae85530f6122563208894918717a41a948ad863a0c7c545475389fa1d4a44ac7b70f1521f61ab8079079d21ee26c8cbc90f3065c90d487580563be2439d0d91126033c471487187f61004489486f8336076a435cbe71a0206146904869a472222a433c2c92465218e2fd885b049a45a43c548618a06342a42fc1db03b200bc3ce485b8a421494291824d1ddd215e2bf885380ba0e5a3e1c8570f86214a42cca85055a29d242bc7c305920af44b7485393020b0c565484f856e27aa425c91507de2472424c2f521dd16562cd8595002d211e133921a886b175421a484385ba09fa41fd0c70f6d0d4e1aa8352884315b47ab8e80801b00342108fca907b12a424f89b28493092490d483b81fa14f2410c4fb104120e627185030b5a142c93e85c2906f03cc009483585820dca418c79d05ed1ab628183ef0eb5034e15580d28a9703fc2a580f7011a0eac09b85070d5a4a52417c6d121811ab6768822b0622065c099889105b609ac71181d50b0e017c03c888f21821b6c3a290d1214622622a5c54b01ee48b22a5c0ff01ee05cc07e8137026622244408885056a05ac107854b0c8a191c2fb85ab0d59152e4408889056a068c3268899003e0cc416d8cf50aee3cc42b88cf72212152c2c4879d03b201e44474829852a3a9a40ec3f30c9a09723f6c5751be51efe4dd91b913810fce0c58135031620a43f6825d105e0fcc07a8b430c9642b43228647206e21547f0911d0ac6481408e87bf103920be3f6847304b920a609a812f132d209624f8a689043406c9068610903f16b478a481b8b9a032421148198b32164c00b46658b5a342a12ec18b04ba199440243f384420fca332c66504ba0804804825d031608a411389fc900b089c11089ce8ccb09740c58665044e28621f9c22914a9097612e818b07e6207c537881b100a2d8c4108ac7214e2c0c327806310323f848ed84f50b522e4c04085d91871208603190a7160631b42fb8edd0b5603d491a8b38903f0fcc40d881f06223b743278c6d202e3ed419f481f84ba20145b1481b84ba062c09b8b968fd714947b146c989ea136a1a1c513079d09761f9834304ba1fac36484f51033193c8ed8519102f047c19d46c98fd609741f983430316193c85391db202e3f8440385a901021b2461c47eb868609741f98edd229a31b21a1c25d07e61fac1a14813896620461ab845e8fd7062c09a87ea8ffb170c8ba86108fd71d54003800516aa0ff427887fd03da2d3427a866d0fd62d6c1ab80df1066117c26c85d32032161c2c583d300f229523f5c5d51fe212843f541ed861a13c42c481ed2115203e259847a874b0d3c1d24343900a0d0a406c6c10f430acc871434383162a6c186834314aa018c382858b20e50d0e12e818b07e62a6c1a18b4d09ea1ff428b87a107d62d5456e85ad18c639a23fec48909662d6c5a18ff10baa101c3f5c7430e8a1974739860f22ea170a1a1c30d06851e8618a825d09ea0c342788a9b0a2e0fac5aa9157011e16b402d8cab0cb50d0e3f5900c84bb0fcc0c587ed0ffa19945c583fd061a13c407a8b37101a2c042eb86c304820ab43a187450d4639cc12e814d06860c440cb822b03ae161c3d0480d8fca29b450c87050b1638aa403c5d70baa2bf23f6c7ed100b04d40c547b3863e1eca3fec6650ff9200e38288019e321c2a3fec30d09e22b140c587fd17022e2c8ab808f0b5a) (ReplayFast.packedGroup 6 0x42147f882a50e8e0cdc33e830f1fc616a40238e1a8faf41a4276877e886b106421a47ad88321f5a3aec1451f0e02f2394c2c70651119e18f86b085cb079c172846713222f840458963135216b418f8213010e11cc4d884f10d6225d418a8729130a0acc3ee85d30eba17541d589ab01c638ba3aec98505660c544d687ef020217e410b80c90ffe2f4c26d84f313551ca618f821309e21ac44ba82ff1dce064c0f586970d3638a435f8ff11c86438c4d585d3054a33a4824446783ce0b942338729111611cc4cd81ed13251ca623381e705ca13bc045895f08e6264c4cd85ad0b120c3431387451ce61b744c741439dee1ae471986a70285124637782ee88cf079c172872910ca11cc4d785f50eba20ec2088f5f07e60c04845873d1d3a1d5c2c4839109da11942828d0b07c216ac32485f7026a124444284670f5a3084443483b826a224a3aec58909da0c0484587450db6073c02f87490d821d0c351873d0eae18642ea8d9b07e603fc09a8129110a22243ae819710760c74159888706520c540ac8bc89bab0acc3ee4d9b872235da6cac8570c9135de28290b28e53079c172808b0e520c04276858921161d0c3a287490cba1b6c73986c11b2a0fc43ab903312c20d341a792270dba259c19385ab0c9217dc30a8611092e174c3af8d769b2b0c044b290e3058e24f2394c08b08e625b44dc82ff0b5a0fc44d38e1f0e3a1ca474e86c105c2438c4e182b301fe263265dd2af12891b761ff85bc85cb079c65d82e51b2a252c36e89909b2b2f84172830121161d1436d858909da361c0e788649977079c04582e5197626444a5895f0d22022c4af8dd7132532ee0f382e51976253c0458963063e1cfc4d44cbb83ce0b940458cbb128e1d5c4a84cbb81160c0484587450db616242768cbb12ca01ac0e74cbb8602422c3a2868f0b1201ac85b4be1826a223a172c2e50ede2ee64cd89af826a2262432c13511210b96045886505ca26c2489c2b316d12196432882713352196045882712b225b410f831f137216b45dc8d6b0e39209e04582e48dbb187c65d43a589ce0e441f683a485cb0b942cc4691842608244a5459989ee40dc32585818c8e19147d5856321aa181423b90c685cb13dc81b864b1e3a191477182e4887f0c5c3bd42e5a1aa1be425c90c7087e18da170c50507220fb443241e7935e079c44b82e5138a250c11382e085cb37540f3858085c30c3487a41e79baa166418889af0462079c0cb8ed1054a13bc4db8be9138a162418692a70e861d1435186db039e017c09483bf17c207544be814d122607420f3cdd50b3226bc4b589b717d227142d683f11b361624118871b0b820b9417083070e3a25f47198fbf03cd16666ea89af12ae166444b82b90c9a209a2ccc9570d22375411790a3138a0c2c4d7858d211616643a2469192ae25ac4d7858d09de0c24035906d0d221b746ca41e79286079c4c54dd787e239526ead295011626bc4cc896b136e16b41f882ff1baa1c743948e9d0d82199487185052316452a413c9b721fa27123f9c9a7008225122c0c827112d0e8e323864523421fcc2c083a2919f08b44674dd5a55e250a6dfc2430501166673989b707e242d44a14547863216642a3863e9b6f36a46f28387180536ce11489388493065c12445f587e2100c44843d987b20b042fa4da7930e0acc4c94d9d8426083c49c4d9b841e250a6ccc5050cc936560e789b69b0f019403588829af308944404d77811625a26bac4cd0e19210e0e4884299ff33fc0d046738bf219ca6b5ce331e293586870852e9abb1b1c8d749d7844a275a68dc08f0332003c88b4d0d859a3dda67fc1fb19fd14be18983cb21d607ec2974d09881a02f2682c1b90ea1340675d864899ff47343244bafa33e15dc5d74cf98486179c674828099db4394329911299d3038c3144cd5862a3b9c0cc81590c5133462b18528998b0674773456b8ad628aa5f3c21b0b4d15ae8348ac6827704cc2b5813b011604dc447456b97ce04cc09d8cc5199215ac87e8507252a32ac61e456b82662f9c664813b198a48b4655856b1131332609b8890998b152c6314cbb9326222c87e899a8ad715ac8344cab879607e48514be7811604ea5edc7350c2902260448012922708fc12d47cd87b20afc2fa47b98ba6185a3cfc58d2181153673990b4828f0b345f3413b8dce051c2a6854b10ea04ec4b1888f1362253c3dc89a88277152c43a813b11a22f6c3cf891b0616333410482730f9a244a64cc5d720ad1c562d682090d0d15360a386e70a0e03fc0e9854d0266258c4c289a91362253c190873e828f1b9c0a3854b10ea1c5464ac133026e221238ac54b0266318c38a8c3c90eb08dc851471589c20c2c2c786270e2a1d1436d806b218222420a3c1470dce141c07f81d30a9a04cc4b689650c72251c2b5c5890ad5051e37380ff03a6051a389c23115f9074e189864d21d60f2c87086450df207ec16d81d32511051e37380ff0a0e15340998ca1028e26344dc871312b1051e2c4887506164a6c3a2868f028d21d64a88875254d30be20087138642140c1c885ad0e2521d62d68c2f0e79153607e86cd062208c477f806f15fa05640ea891703b20bd45e985210a9a0a0443780e310e9324e184806b0b1a320a643cc87255d324693e92ae990f38d46434c838802320c348906c990f0c8484d4c8389c2))) (q (q (ReplayFast.packedGroup 6 0x3d400140758e5e1842034cb4500c3125c7f5400383ca266452b808b153a021c5ab82090b5a000c18b806116220c8478a86970d3238cc346865d0e3a01a41d591a3017e2d3c03a818f16ba12940b185870f721a120b1cb570b8a2d1205fc309213901a618b8a9d14ae2d8408087ef0a0a032410b8567221e2d3c1c984fd09b501860f2800316ae022c54e8a5702c603fc5a78b610a0a159a001c08b153a2d5c2d68a57032a0824184899915be033c2a18b1106420aac1208f151f5e1a5c34c84c5099e186c30e86770d421aac05f812d0f06096c144806900c21504001454395be022c54e8b570b5a295c1048087133203fc3148b61058614142a18b5d0ace2d3c03a835714da0f3c44286450b0e18cc3454a6d96c22d5c0598b45097621548b8468b810e18a403a8a57153a2b7c5b089990586150c5ae84fb01f6033c34581fb05ee0a747b48a6d122602cc6934a6d9ee232243e0c02f004632fc4ff468b8c9222147658d928acf0c242c6806b0cca1a2c836454385de2da437682e71ad5074e045852f01fe074a0c7d1e723760ebc2a1416383ca13f44cc83171dce090c893898509b603fc07d842316c2179c8f387c1093616444428017034219242bb80050ace27fc11a8163050211040c747bf89361efa0f2c08b03ca2f245f081e5149228b4109831f05fe03dc5368a650b5a17e48a48e4897c3079407a8bc98262255a2a1c4fd0bce038c1ab854283cb04c40f24bc787ee31e20f2c08b03c92da6177903f0e49079610f82ff178e448c0f280f717910796891914916d21af40f2865d158a2a3c2fc8b811551079635c8e3303c92f264b589b70cf6262a5e3c21f064603d44b589b7063e207c34d86bf222a0ca25c0c4970c29079610f8195103e0794596816b142126167d5816892270f3c1e88357111f0e5400943538bc60d4a444c7c109fa16bc2d885df01ca1074342828f08c1221e15e90fe910b16442cb853a8b8b0fdc2e2486387fe312a349c2af067a1a4a0edc1db169e00dc17f808b1566084c18f80f701ea2e045bc8b250b5a0acc725467b832a16b40f5869b0d7e1e820edc03703b62d5c4ff867b01162a7233dc5ad041e03dc07a8b61162214140b5867a907719947589212901b158468347d78bf2141419085ad07ca1eee748828a8e4b0c149054679860a3f8c2ec86788dff342c74e871d255e27fa375cfe3204e0bba0edc03703b60bb234fc33d055e082c349c6b91ded19ee0f4869f0cc90bb604585f484930b945648a1d01ea092459d833d0d720bb22fac653240115e6276903885db0bfc77b424996760abc50e41db85da022c2bc4171845a065c18c82491d92076c0b885b10f7515e618c803705fe15e4891867b0bea2a3c54082b301ee2b14043826901ae17e40ac82e506521ae435e86a70cba0a2c308823f225917d617f80f7229217d4871467ba2460bfc127809d0cf62a3c07b8ac50bf21c1c35586bd05ca0ca233dc0f705fe0be42fac6bf1ce61ae474e85f5067a40b459645f59422366450c457981ea00da1b2cec30e4a1922176c03706ca022c07b80f5010e0bfc1768a2d14da29242828665101a1baa176c2ff09de03dc1c8806b043e16340e786d50dbe1b6c74e869320da47b456282ed0a0a35dc37f8d0b1582105c2d584fb09b61924710839686cb022c01b80f514ca2aec596912300d6163485b868d0d76244a17cc2bd21c5035e06b80dd00250b96112821313b1079e13f862b21e103e62bb85470ae100de0f382e5006e0be41b2888f01fa01f476e8c6d0c9e26c42d585ff13523c5c787894f202e03e21b2c2f90c9e03fc1b2867b22ae03f476e8c6d222617fc2bc80f91b0e162463540f9a22615e407f80f886cb1f5c2fa864f1fb603fc4df8edd18da01942ff85fb06ca19ee8f291db0ccf0c3c217c2db06750d9607e80ff22ae46a48898f29010a148c2f58365085e03e618880f910c510be609866718d210bc62445f58fae22642fa8edd0c9e162418685ab0cf61c6c1008efe8faf104432147c9891a45ba340d0631d2e3fca17cc68105f226ac03e89b104ba31b432785f7061a3fcc24785d50e86421436382a505de0cdc187897485f30be4340c4f308224202333c5a50102309217cc07d0c9e097476e8c6d0b5617dc33384ed0b120be480b867b8b4a02046c38c6a8ccf26fc4dc85051a1606dc83142f99dba31b42d585f705f2224c3e4896685f316242ea86210e861b1c32e8e7120ca0a9419d833704020be4187900d10e5194617790271fc9190e27b86510a3500de01b82e503ce3ff4321894f00fa3b74636864f0b4a26c42fd8fdb0b1626ac2ea8e1b0b5217ac18785231fde444a321c07d0b4a199c1178c130c9e3fd47ed830f0b5219ec321466780fa304c2d28edd18da193c86a85230ccd19ee5e38e1a8ccf10ac709413f80d61f5a01bc2e503ce3ff404882e50646079c09f86810cce00da321c67b134d00de21c85a501160244321894f1352258c4d88c6d0c9e1c1418685ad041213c42c58d5f0cb605ec3a280af07ee34743478c1d006e1eaa321c0870872022c76e8c6d0c9e158c7d581fb02f643543028523102a0a6c26086a9015e058432190810a3a32fc2798489128a24c4035883a8cf726e44ac89bf12fe0fc4609867a8b7b0fac2de483b9076254c4b38c13254e0c34839483b98da17dc32785d50b4a) (ReplayFast.packedGroup 6 0x6d483441718a6231ea042c171045e08c41008003010a2c1451e8a810b161c143a28e7315f209162d685be810b05c411780850462000c05580b3048a28744e889d914220c1c39f870505ce0c843a189f10d4603d44a185d7019e0b0c12f4245848a095483c8a651d6616b436187451ce60924957424594e22e3c0a7824484ab41e45164245848a0fdc5bb424987ee2972122ccdf20fe2ea20edcf290a423a1a0b8c0850402000c0ed8b6515be0c1c124822d00ee2a744ff84f1010e02cc0578b570b5a09842c38f8923ee4394225825516ba09142ed8e8b02e1095612a887d0a0a0eac5b0426196ae16b483a862684ab3b1c1c78b4507ee0f9412a85c28493076c56f800316ca295c83c89fe83b7076c124822d15020c7c4f38003160a0c04100813112fa03d404e854315a9092604581db147a2a0418f8003160a1cfc57c41db857a076c1308003045a092409889c484c3022c00181db14e20bec1008ac9063e3bdc35c8e33103e2e3a0edc88708ae08b404281db063e448c07a813112d5076e17d82010f5e04c410083290d7638a435c822d0166021c86885871f12076c4b58943137a0cf443e86291315076e07a826906ae2854560833d166506f627487ac83770f3c76383550d9505c61e88ce482c30aec605415597da04146454085837a02bc00180850462022c2d2921f02c205547db8ecd1789058650e89d11416276450885ad07e22eea0aac3a3057e05dc2908160810b000c0b890e5010a08b42bb81770402076c0aa915d015e06f414f86410f4e20b20b8c085045a05c40bd872b0c9105c605781bd03b602140018201045a05542aa80ff037632fc8fb87a7053e19247b0826102e1155611680af02e632fc3d380c7053e1fc20fbc1f7233906f62aa8231037915560de8331065614fe322864703f6444222bc08b04690f4668c818118310e8e6c482c59a2e061c60a42bf99c636240c68c14856304a463241558562055215dcdb707060e245fa42b1943a162450541d380620d82042c1db02060214001921f0376194c16f8d96837706ec0e989fe848b3eac7a385f2810b02140dec2b103b5021600181db125a040c04241bb857e0b1456f417196ee2aa45b58b450eae2db20aaca1d13fe279c50589d9063e0c0415d8578810b194c61f8f311b21000e001808518de000c042831900ee167446788a502e2040c0aa81d9037a335413782e5222a06ea0dec003010a05543c0819b114a0c6403b859d119e07642aa81bd01ca15dc0b88103187e0b9416f8d24837b42fc2f8886f0b8e19220aac003010a167427e8077114a05c408181a3012203e412291e7016602bc7c4827b07360b74137870301fe12dc2628eb5037a37fc6f28ce11b9a302c29f8154873743c4682884684f703046384245800602140b88103063201dc2ce88cf09fa229416f8245016602bc0888f8907a211341c990bf0b6604f4324424581d202cc22b40858116000c5f48084837b2f340828c76817301cc8854085810a0e8c1cd408582e2040c88a82e501720b7404281bb82e633bc2b0855d02d604c44ff40b9810a0e6c001831904863b9c66a819901720a0431581d900e618a205cc0030736335404280b903b201cc3cd40b980060c641cd8cd51dce066467c80ff130a164c07d8422810b05c40818003073602e404285e723ce210c073c0e30f35021605580b902e605c408182dd00060e6c073862d01f202140dc8846810b040c0f381bb0109039e1cd800301ce05640dc921b048a1b32073c1710206000c1cd8319230e09ec13f80e700e6212431880f9037704c43e040b980060e6c0b881030632090c7738cd501f603fc8b481bb033206f43ce8cf9096e13142b8828104f6446c0118703053619242d980b30aee02e491e8a0a8ae318b45e9845487470e8c001456182622a722aec1311621134e2b1801685cb0b9454e820f13fd131608187be8737000c5f4808b09a60e6c54e8b4f02e2000c588810315be033c12082ab06322d5c1c883f10b5a1f5c5b080fd0aba13ec262455d953a2d5c2d682d915be03a45ae8c8d0bb23eac42d85f1191d151e5e984da89a70e6c54e8b4f16ae16b41f880ff16c2141437f439b826205c61cd81710006229427e80770b3a0c6446783c30c9a26645ab8a9d0b5a03d4588854723ce2d744ff84eb041e05ac0b980f701f22d8422a81e9173e141420c838f09a5151e00183190b3a01dc46783c30c9a2a7407a84fd16ae16b4262c09d1622000c16b89ff02d6344c2a3842b10190e6e0018be903b5096e1188f7882e305c412d82ff098a45241cd4543867a38e21cdc00301e21b3407b83190b3a01dc4679123114a174c2a191e702b2076410083290d7a197430b839b092e12845c8454381e21b340258087000603dc18c859d00ee233c0b984fd114a172c8b48541217e15dc0b1814906ae02cc8b6845b10aa047c130919f140d15062d98d00898b0bfc00183230632167403b88cf136e25ac8d184c521c505c6001832301ea05c44b582ff0a8244548714541800603d40b8896b136e131635f8e7307d2269212dc32303b507968db807083a70aec4f3416380e2244a001c0030682058a0c7c9e7048227c20b1c1d3000501a6166824324b615c42b0855d0ae5000e04581e514ae000c54e816316220c8410480f716ae2d8440f85050bf21a6474a806882c7)) (q (ReplayFast.packedGroup 6 0x288c5518763155515361fd8a968a5303dc54d849501ea2a142fc8501152e13941fd850b0e1a1bd40308a928953098c09c803b095204dc4644509a0aa4a9a254c4a9213e03dc40e80f509ca140409b88cb113a12542fc82b50c2a1cd43808ceb0a1512a609b88cc8077098c09c8529007604cc4ad403b8076142409d86cb0e3204cc4b18561194212a4285870f1c5218e201dc509061e1534118803b1f7e0ccc152813312ca25a42b0895d095213941fd85f90be51536004813312ca24cc4a3896d07f61c142c5854d0e8914a61318c948a1304cc4af42638272141c13185090a52021c07882690096163c2fd92010c9a189c11881451a11189e07a80f70c4e1a445798ad7185e28fa348c3fb0a06138c38a8a350d2228ea313c0f7008e28dc57d8af715d60c340358495190517ee07a80f70bf51746104881e8b1f14a4284808704d2012c07880f501ee3ad4131813900e217ec004862704620c4405e833307d6047c2e8858f16062ba44f4820f22e1163e2d6850309c61b0c24a850b10721c342c789de8d87279457284a7107117465678af70ba22782313c0f7001203d4272862715f62c0c56b8ae90b5a0fec36146278c4e16b41fd8715147628c451986c3892a17e46ba83f48c3b02cc90e45fb95ba2b2c56d8501092a17e42d683fb09ca21b2294c50904c614a430e813b0d8617ec365c64d1ac11b0e09d84e3026625dc2b0897b12ea3284348c5ad10c21254370461d8a1214a413180090c3a18c4099897712fe25ec1fd8495107224d2318c3110e2518b629691fa8c3b098c2948009026618744bb4627946e2b84104929b0b161014730461d92fe1c544a4460189f2181c89b452984c604e409989708a13098c29485090a9604dc0c5889f01ea23642e8c4950d0d14262948263027204dc46d88b50682142447445738ba20932294c26307a1142638a88e0897b149c7c1919e87a304cc63942638272141c131850901ea03dc0b9808704d2035c02584bd061e0b4c73690eb024e02ac0598231091214c417b8eb50ae2057401982670a52435c25a8e5f09ca16941a283a30d6a296c280850b07a22c5c58f871514850f462fc83d08ae309fc883844d24b914a6283815d0066099c86b84b51cbe0d1435a89cb14021c5450444bd810e09a402580d701e203d40b980f70a0e15cc18a814502b214a425e81e7023e115c2b84573810e09a402580f502e603dc2988573023e115c1358571886648f4272857113f115ce07a80f702e6021c13480d70096049c24484e5046a18745d785718a0627f42a189ea8a63443c0fd8e210c91142613180f70a120b4c07a8e6d213e43ac100881d026e139424a85310d0e23c45d188f88a63125428088a111521cc429845098272098c09b84e501ee0fcc28088ff07f616b424a850b1922228a25ec3150ca614a21e8c2b50be1098e09c862d04c600ec1e890e1046219347df81730266115c2728e45097a083c67a816b130e2e8c4c644bd8ac224f44a08543126d115e79986270c910f46131803b026615844c98997092a16b41fd861b0e4e4abc49c41998bf2133201dc315010e04ec07f857100de06641d5800902e608c40ac80b903aa166c17a889521ae19247d58791026600ec28385eb050209ec0118bf1097a49ac91e893a807746ec07183af00760a02131c0870266098c22b830f0a5e0f4412182cd09823efc4c280690c5247ac1b281930342160c10080ab015e02cc2be86010ad2148c74d8ce9037618c42298f7717e605344ce89a70ec2253222bc2630266158404389931296265c27284950d22159c2d683fb08ae264428583170d861c3477384cd03f645ca131c133010e04ec07f80fd075601c42b9830f00121b2c13185088d9725644dc898d128a16b41fd8c868a1314241fd8715186a20e4498450992a2261c4d9883d127a1c142ea85088ae703fc09d8993129626042818691064216b41fd8457103e15cc34e88b30c350f4604387ef07a21e6c42891c28d8713f418b87ef226e449c10b426389f246ec20d80e306ae46c4230826704c600d405783328d1708242d683fb0a060c8440f861b0d3906662838199027518764fc820f0c3906660cc86530ae11a1e2fc82b5074e1cdc30a4677856a1852318c44908822f42316d22d0c5a152c68d462d90ea04dc099889911061c5444846278aee3d22294c6470c8a43542b1819b0a5118764fc91971615115e4cd8457129510ce24a9254874b0d3c1d281290865186e38086e91c4e142a1fac50307ea30e22aec2b30ab9184e1ab83aa8bf704cc4bf45f38a1617c68d38710895312a424a89688b2b3eac42b91908b1f3a745e34579846a02f22b9d1bb0ae60e5407183aa8ae713f42b9457180ee0c5432286470ac615c42fd8595222621bc291819b0166240c1b18f8887370fbc2854199914a179c1cd80ff05ba06621cdc59d00ee2cdc059827b1f11066603b859d114a43c41cd81590f0206641d545738bce479c20d828f1d3d15c68dd83932225158628087668abb17e43ff455581ee0fca2a1c3fb0a6316b42fc886c88af16b434343d587f6248a1e8cf6919fe0bda173c29305360cb4128c2f703f619220dac4f10c320c0c03581b520d21cf43a386b30cfa0942130c241064219541ea42558bae184c396872f0dea38a48e7424989f220ca0c2cbab030a30b20dac58f00d6) (ReplayFast.packedGroup 6 0x139450f8a8b15120fbc1e6813909220d045424261811600ec13184cf0682139413086ad0939133e13081390a99098e07b808b07ea00ec13183410d5a28bc248c4e50a022ad455e849508021634035882e84c7098c09c8a2084c71394280813917aa098c368849087eb14040438269009606d40a4808b007603c41e4807106ae00d41fa84e30c3a02f41f583cc87eb0fd407a8139099e29041a08a4a899f06d407a80f101160f24043814904d2012c1ab8071006a0fd4267813909ca03dc75a85f3068218745978b1f0b5a08241b392711f52350a2f9c501161612541fd85ad0a161c3474e8bc7160d133e548800902722a121fac08b00761ab4045803b027213941fa84cf0a9a0d0424eca67092a12722a6c3210482140452882ad092a17e42d683fb0516186c35744cf945e002451043f5811600ec1fa82618642090428082ad092a17e4130828b099e3a4a1fac4e501ee03d4045803b079204e42a68341157a2aac15685f907ea41645c0454d89ca140442c82630bf215342f9449387de0f32248ca95152e01ac3cf443787e60d0412e4349858218420dac1b506921f5c21b80810a0e04dc09c8915109624040358341082616946668c58869303dc07a81b5086e139409b81390316124428088fd0a8623fa0dac43709ca022c07a80f700761a2c09c870f06922cc45348b5b157e0c841a08195036a2e4a1a4c03b0e1e03d4280877106821f0424a85010692124c594434987de0d223e0c50117122cd456183ef04820c8424a82ad0bf21ebe2858bfb05151dc65298a990ace2d4a387c0f516962dec590834116fe1ab624a84928d17022c01d80f701ea10dc27281390d161c3c3b883410f5e41ac53187c10d591ebe5378b390cf301ac12082ad0cf11dc652a8a9b0e232d5428185668e1f03d45a68b23068209045c182ad20791a2e045803b01aa03d4280848b08321dc434585430e1e0d043ff8b2e8e1f1ffc585468b8076035424584190ee203d434583410ffe2c9a345c03b0ffe2c222a1c48b07de0e44285870d1d3a1bd41f291751cd510de27283c9086e04dc09c80f501ee062c2a188e3120223cc1a089290a52124a2a1c437026e04e407b818b01ea0f242a18491868210642458501092203543b887ff0f5d12461e48491093e401a2a1c18b11b61ffc475449f87f62382248c8e90e0a22d221bc71101ee12441a08437093e2e4c5348715170d127e24a8501086e03d404584910076127c2498a450b1e2c6224fc34101ea2e2424e8b34886f021c134804b01ee03c407a808b0682124401d80d50a86127c038803b079219cc2ed90030ee21d0c26386c70eb610dc1f5834d017a0f3c3f5857d03b6093475686468ce72ce4537868b1719150e045803b01aa03dc75a834101ea0f24283848b08321dc42d484b50ffe2cbc58f85d906ce374a24ec5010a8506660cc870c89270ab43394491811600ec07b8341092228a45618abf156e14041fd87050e8e1c0428584931549124624e8491158e2ae42ed850307f63a62248c0d50a0210643b88abd07f6142c248870e844719247d582228fbf122c3ad4711811600ec1e4813901ea03dc3f387110a021f7a388d13110021c445a98543161920065878b55064216b41fd861b0d3a174452a47118ffe0bbc36387110da62c2a3ffc241055a2da23f3ca8515322a6c42c85e584822da21e4c4e5079217943f3922c8fe304cc1fd89928bcb17943f3c24f0eeb022c01d472d872e4552361c021197d1796127803b0792141c07b875501ea08f492686ff0bca194c8ae8647223a10ac39680250ee9179607a86ff249a08f43aa80dd01ee0fcc2f2811f02361b0c5e08493249d1b0e75a855702ba435c0ab924e8bcb1bfc11e85e5175d0f562e38afe8793093c01d808b049e0f2401d830f23ca19340998cc318c631d461e821b0d850f2612783d5007639b483783c88faf04dc46043c9849e00ec07a80f703f21924438861f04ba1f5c28083c925351f5e2fb825d0a02125409b88b7113622fc15a83fb0be50f56169830f049e00ec07b8e6d20de03d487587bf03f207c432482f71c4244743f385070f5e0ad41ea84151af91f0624a88248ec310f4147436b983636440c68ce68397331406b40398072072c1b54713889a1d821a5c4950695179618b808d0dfe475411e88510e2600942f2827e8f7f04dc4584275892637920efc27503bd1ee610f821b11451ebe09b88f887ab10241ea41f38bbe07cc88f4791a23a16823c0c225043622e23bac77519cd1d9e2c481ce8ec7038c0ae922a8ec3155c227827e82af49ac930815717f91cde95084608e6b0dfc6e640ef81de4762398c02524891cb660d8b6f1ab50bd617a82f323d51c666a88e010b6e37fa389c2f5048e177c0ff47038bee421237fc1fd1d5e1ce2374c41b23c51b861188e6e8d970c3c40446c39cee4a6a009c04b00251a460ca820910024a6a31cc1331359080e0ca820320f9189e03b81d88bf735ac35c449d89161274553458f89c64a6c20290068a53125412e44a981ae049a131c495153500ee01d84a90272098c2948a7501ee29fc07a8a730bf2125453d850324020fec3268a8309c6142c38686f500c229da294c5291cda08c407882d301ee0c3c07a85070a620d0405580af01663ad422b80870d9a0bdc06b8127091215c42ab8267096a397c1a286b51542))))) (q (q (q (q (ReplayFast.packedGroup 6 0x117c244850b039a1c345da89b883fb428c09084e5027604cc2b0838b03f910de09086e6886704e44cb4275827604cc2b08275129e25442498958850f04e44af41fd827604cc4b683cd12d107362728508833341c432f872483070b5c09341218116060c023812104620c4412d90a3066615d415284e5008e1dd407b817301e2046c21d8145017a0fac0cc8e690e7a1a9c2338b1b140a090421b4199963e0a1c50441218306139409c80f701ea2a4c59f8b4308662c1c09085ad0332037a0c1c08b039a15d43ba84a7008e08c41888333054a428c12d844703063f3485180f702e6047c08d8a1b24b235420c1c4a7008e08c418883332146096c2728501080a07f41e689f3041e060a223c4a709ca111c7e680f7158d111e280840503fa0f3454841cd849a04e425380470a0e48042fa80f710aa0c640e6808704d22f54206804b0aea379435a84b5089a10f422384918b2618fa233c501079910ee5538aab0d5a2a1a21bc32102d60a2204ac4950bf217c404a44358426119a0dac4e90369058e27c8162884f139c43140618a0a0182207c505178d01a61878068881313a421a4341868214ba04ac4e101290e6e37f817285f704ec31c42038642080a15dc48905750be617d82f88717328401b434b8bd21d8a1a2c4df006d096e188825a84eb243401b427380762a02126c24f0075032e0658572839b1dd409c80470b3a01dc27e8319119e229427280f701ea09340b9808701e209a4489814906ae012c05981cd0aea047c8cf89f513d607f44fe424d9f4242fc07b80f50a81081e1b3838a83fb129c202850120b60d120f1c2c1029e335c7db8d8c836b176c80186f1087506761ab803520fe3f3c8ef4183823e3542090c40507f62cfa06fc5030da50256281839a808f06d40f1819d008e0d0407b8437012a023c02e8507082609cc09b85a5199a060c22084951bcd025602380f103c603dc0ce81b5010203d41a083c90a0e1d54209827301be04840c18ba5023a046c04a87ec830716940408ccd10b904868ed832f00ff07e40f88f070c91011e07b81e3086e01fc023819d03c609cc28384130472081c126409581ea1d5488e80271e16117a03fc49101ee06d40ce84fb00fe02540f1819d0a0e104c1398047086e192407a911d1cfe09d4927409590ae136c20f841d0a7a0d6c2ef407f836a078c023819d0a0e104c13983c9011a0524213845f086e178c2ee85df0c8e192494c823d0695011e0f1819d036a047c090811d0a0e103c1e482730b4a194c24e8dfb0c8e02346668047240a215c04a844900fe00ac6c04121824200ec28381e3033a06d4207811f079209cc11c82071a42060c789844d089e48fc66f4183836a12bc28383c903c606742078437010209cc0908239040e060c2b481fc8307047c690811d0c923d5c07a8ba51a7642bc1b38e74824306d408f84af023a06740f181830812191c2b185af0242168c07a911c881306d40f1819d023a047c0c18273011a13ec283840f0c82102421e84db072e148c2bd8e7f047a2492204c1b5095e3ad40ce81e304e607f625780f5223a10220c1c2730a0e103c32481fd240a060c926419d833a03c407a834101ee06d40f183c90a0e127c1fa84d9099e1d54786920703b619247108790899f136406f835708be3a9420a91aa893f06d427c81e30a0e046424f914122ae136c224843d082a397a24fc19d0232047c0da811d01ee3ad40f1843701ea0d0427c83c90a0e1d5420a8357093e388488e8f0b0b421cda24fc507082a21c41e4864903fa07e40c185750f7e1ad44f686ad13bd067607b819c893b08e410384150ca6353a126c4951a9106760f18871033907368b68ea2833b06740e683c9049a0c6c0f1829f230106760e683c9049a0c6c0da849d01ea0a7c88e82f71e1606740a4881104d112761e481e3086e09340e684e50a0206d4244850b011a1c340a486f50bee13e407a826908da44741ab84171e161182248c3c90636141c329853e839b09340e6426181ea47e20e6c1cd0c8909360f1887103c609342b481b50792141c07a829f239a447424884f92282023c32b856304c2191a248c0f10a0e1d5406f835708120fd422f84d9083a177c323862b082a32f2204c507023a493c20a8e7f0d6909360da81e30792141c12643f589f2136c1ca8248849b191432480f501e20fd40478fab049a09821fac6450c9213e43aa85b10b5e037c1ab80e511121184319841510f50fbe204849e868b0ab4131c5f9170109861ca915700b63c9c90341e384c2022c07a80f703c62a345958a470a061c5409c856716722c3c0048b2283c70984045803b01ea03dc1208263055a0d1419083ef06820fd41828619214a1cf474e86a70d660a240ca81e314be218453143ef87de04e43888b4c868b022c07b826104c613945158ab1157201ac2c68139039e2a6c36d83410e8a15aa131c08b007606d4130808704d2012c0a480f701e203d40388357006a05341568263068a0d0418283f50bae1f6c85243f5a4a619ca1f7c13914a90d161a2850302722d521a2c13908662002131c26101ee022c5158ab90a0604e454d8341158e2a9c253858e84c3022c1fa8501007603d4130826307de0d04272834509220f3452544918a020f3424a8c93164d0fbe1f7813914810fbe24a813919262c22131c26101160fd4280803b01ea) (ReplayFast.packedGroup 6 0x34465443fb82d633da1f7c03b026a2a721f4c03b026a2c421e8c505083212341b3846a879b00ec8ee43c98076282c50e8a1103da22ba18dc2011886069c0d48c2885770e447d68d0a8523022c01d80030be9088e0458aac827300ec09c800305d904e609c81a301ea022c29880f104460a4418d422385ee46f411142b981ea0aea09cc1390572093404583c9158e2e341308b7487930ae409c808b01ea1ecc27886b10426275a09cc24d05da04e415c824d01ea022c07880870d9a012c1e484b305750f261e482f915861ffc54843c98d721aec35386ef208a0bbc59a43538aea373209cc2b90bae0af4734873d0e861d24353865d0d820be409c80f5011641145434303838e32fa15cc24d05722c0c17f80f501162b5c5d98a8315f617e415987a1042616b434a42b980760ae458084f101ea022c56987b314fe2bdc07886cd0566084c3ab87dd15de174c409880685730934176824d09e203d404582b908163ad418185a92402144c1a985d5091e15746e98acf06ce2b321a9caf514fa1d5c576430381ea12cc04380b1057705240c142b9811603d440780f10d9a012c15c8a390aba28c215cc145017a080422b82d7057217542ae8a7313b60c7c16387dc85732b4457a8a7d13c616b4689428780760c643bd800284c30fa489a82f8849b00ec1488002849309247018d8d0c16385a124c6091c0a18346c7416182c20aec6db83851b6107f60fe8a170bae278a0fec5d50bb227a20eac03b0571073601d8776837b2d1c2468b5e833329642c68b50829718640de41478ca6039209dc48f0de2102201cc37b007104e624b8616826f162c2c48a4e81cb00ec15c8904814700ec5ab4095832e0c5472c866b03a9011e2e986008077011c051850702760f2401d8e590116396c123854b01ca04ec1e480470076022c2a58e5b01460fcc0908139249a490409b82b511fa025447f413b808e028c01d808b027204dc46d413391f221dc4774121832e458427e859d120614da072c65322ba2bfc32340df80ae4862023c1330272028c12780470242037c0e6843301fe1f0c0458287027626043f8899309ca090428185ad0332265407291bb09120e3c5db40478272028c91680f707e6125428080f101be011c18c80f5049e490412085f9055a051c27d87a5029622942e5887904c1052e920922d008e0c640a5808d10f2172c06584908297139409b88fd119a100419087ae828f04dc3ff890081cb106c8dd835307260e543c586130c923d14660856501c9037e09980df028e138c051922d01160a1c21a89930296263a0a3c0a30242051c2a580df07e6028c09080f502721ab492040df81be04e40518121026e241a0a3c04701be051c0fe808b008e028c85287490d820be414341fd828e022c02380df0146252c4af87151325051e02380a32459037e0fe80a38146022c05182490a96093406f81470fca45843f7853c849b193412640df8492152c12e80df01460c447768ed1053e1f2c15286490b5604dc28083ef11c2236424a861b0bf22f6a126c3111dda065c115917d0c8a20a43e84249808e0f241e880df8146093c655808d01be0c442a58ed11dda1f2c75a80cb053e031c7b486490b9614f442d929d023e16bc86b82490b3e1f12124c8710a96141c12480790a520efc147841502ae42a46f540df826604dc02380a3195630f485287470e02139444891b301bd028e01d824f0146193418983cb0012191409d856321d6428c29f829b053e152c75d921b0afa4a22051c133014600ec12783cd0606093431889c3136a052c4d14303826e0f3401d80a31132152c7b2830318e90f3601d824f01460c44090834581ea0986078915323520bdc418853304c10c0e85285d71069028e02384e50606028c4a3929b0e8e1c044b2881901bd028e0238303061a00ec1a280a312a2052c4a640a3849a186494d81950e2a028a1a2c303008e318c38a804719910c0e01d804712b225b461e8303032a082412689c3137203fc28183fb0b5a0d144c640a38e7a028c4da80ff130d01960328a4e871708541108227138d0d161208321211e13447d7434190ae136a17dc5970b221e2a13ac1b707cd09363ba8275049a138c2808121079a10144cf4275849a138c28083fb079909360e68121092a1404045896d137216b41fd861b0e4e32ea0e6c495024204ec004808b050e04e44c984e50b5a037c3868e9d081e2f6209dc1cd049a08bc01d822f0462048409d8133068202ac059827512c626a44a78715136109d62d28133071604ec6098c5900d609d44aa41fd8272266a0e6c24d039a1dd40458121027604cc2b085072146021c1a2843703fa25a417d89b50ace255221bc31122d23da4199434589fe0e5c39691371e062614211424d811610da0fec133071604ec2b08345087609340fe848b12ce26cc38a8952887704cc4d587df136109364dc8543137d07f63ad84c312a50736045803b024204ec09984370ac2428c0fe81cd13860bec41d89b4839b428c09084e5027604cc2b0838b039a0f344d841cd824204cc1c5813b0ac2139485181fd049a0c4419982a5039a0f344dc898d0cca090419085f90f7507364c280fb0399093609d81330ac209d403585670d2226e20e6d0a30242139409d81330ac20e2c1268311028a0ccc7b4829b22d219242d98521125a17b448b885f23ee)) (q (ReplayFast.packedGroup 6 0x5c0ae81d5065e019c7e78fbd1f6e05b42c587010b22488c29785db01aa32c20b6d07f1f9e05b47db819f0a7e164431f84fb201e14ba0cfd07f1f9e05b47de8fb71e3e16340cf85650dfe488c031860901aa308a0cfc6850c7e163c27d86330bb2078a0b6c5030b1a162c270868509c9019e0ae81d50456005c78f907f065e3e0c0cf8fb7035e3f3c117816d09ca1a1403384e0835f07d41d1419fa0fe3e0c7db8503074649e40f7829c82db187c0a6820107b5057611580171f9e41fc117816d02b9061e83c849482db150c262858b092a0c4c342415d802e08bc2b984df04563f3c7c18fbd1f6e41fc1d1927903de05746cb8cb704ae386a0aec32f0539005e1a2822f002e1254115854309be05b42ab814d0402026e2c590d10e8a1a3c73981b1241e017c34583cf07d642d200bc34502da0c3c115814d045e080404d9125002e140c272858b07b5005e0f881f503f2067c88f8585004a057400b8577035e30b45d58187188106be0cf802503e2099404981291779067e0f8918f0a79026e37f80811e12104c04d8fb31bd9019e20183990b1a019c918416d861e08ac2a88587029a08bc10083450fd61ddc0b687e9033e130411f879109be150c36984950612434439e87450d4e1a3c0d782e90c9217dc15a828a8f230f6c29f853707fa1e7a1edc06303621a34347871f0e8a1c14272913309850d16187909280af08042838057010a08c436780030d5e162c1a287050e8a39cc3c8848b015e19241ba817b216a16fc1ed87af0cfe0ad46b98f4f1ae11ebe1878ee700d215f41d147918b5616fa1a2c05704621b3c00186af0b16080419887050e8a39cc87b85be80af1b440ea850706623db43678791068a03dc07a84910cfe1ebc2e9915f0a0e03dc24880f50cfe1ebc02b80e10c1619342ea86ae8f5f0ad42fc86110e5e38a472187ae80af19fc28382b504d2115c02b8efc8f5f1934357479f9cc243421a2c7911eda1b3c19783448f231b4409786b28f1719340ea47778a424702310c58b0b122892262cccd211a1a2c2c68542896f162c458437386e6188204dc09108263c2404d81558126316204dcbad01363012086c155021a041c5df40eb898a12dc075824b0b52008c608810d1b091dd612080cf24291b9e37780f50dce197c15a84fe8e2b08ec001865280e70c5417b82170cd601cc38a4771826a13fa3b1c07324e91d6e48f89250b7238323abc58909251cde18a80b902b23f1c93a472d84963562393c401041e133a38ac2f123291c4618090388e1f49a48f38454802b139c00a470d80c206dc640418f8bee31b20b1c40b02c500ee01d818e85cb00ec172408580760212001c03b000500de01d8036849700ec12547018076298237fc03b243d027601d809c8de300ec67e46ef80764452373c03b22911b7e01d91768dbb00ec89146d78076255a369c03b11ed1b4601d88d68d9f00ec51646b3807625aa357c03b15911ab601d8b848d2b00ec482469180762de2345c03b123119fe01d8a8e8cef00ec592467380762c7232fc03b1621195e01d8b3a8c7300ec493463380762df2318c03b1379187601d8b328c3700ec5ae460b80762b02304c03b172917fe01d8b8a8be700ec5b945f180762d822f1c03b1331177601d8b648b2f00ec5a7459380762d122c8c03b1479163e01d8af08ae700ec473456b807625f22b3c03b15bd159601d8b048ac300ec4e0455b8076262a2a6c03b1389152e01d89a48a8700ec46245418076292229fc03b14e114de01d8a648a6700ec52b452f807629aa294c03b1285142e01d8a188a1300ec4f3450780762762281c03b13a1140601d89f089ff00ec4ff44e580762872271c03b1429138601d8a0a89bf00ec45744cf8076281a261c03b171d129e01d8b2c894700ec508449f8076248224ec03b112d125601d892e892700ec559449180762b12245c03b1575119e01d8a9c88b700ec4db444780762be221dc03b16ed10de01d8b6c886b00ec487443380762b9a200c03b15510ea601d8a5c874b15a488e8e7f1b86144c6e642e18d060b821d0c08d0c510b864398cb881db1474076851a82b7015c054921080df2d6401d8b4707ee2d94037815b16c612c44cd80ff162611fc23c82b70c8a1924289850f218e4a342ad820785ba35f20adc03b00de12245a38b6501162a7c0ad8b5116b20d9c28285ad05c21b943678e95040e0d3c5af84f300c206f623585f7082e0d04324419986ce0fdc6e3415b80762d94205808b153e2d1c42a8b5906ce0fdc2d68dc31b8e10ac2bb8523251904b675a8dc080df00ec5b2905316a204b45af84e700de2d8c20c81bd16b2022c54f8b470b5a0b841d286e2825b00ec5b2905316a2022c54f806f16c62d1c5ac836708f616b417086e51d3a1b3c38e8855015a125c10386dd0742313a037c03b16ca414c5a8806f080203dc4cd406f80762d9403785ff10aa1f8a037c03b16ca11ec8298b5109e62d641c883eb083613bc0378a5924c606642d2806b07521b7c33f812d019a38bc22d8e3d0aa61c24632406f81162d6454f85ad00762d1c5b2847b083613cc82980f700de02cc26d92851336021c42b864903b212ac1d58e0102b639fa204c5ff22fd10162fc848f20c61bf433b420787ee081a1d2c6d70dde0e92200cb4716be0d3c2518399080215d46d84401968e2d7c2518ed71d9e) (ReplayFast.packedGroup 6 0x82452641878116193c636813f240211fc07f8f010166199c19c415384620c4405c8afc827f193c045813f240202cc076409b86ce06642058513006e12646e840158136193c00a809b09e63f6c28d80b3027f022c40a81ee802b026c04581bd03962e6c8708621002a2adc557813f145100560a9809b030e072c5cd90e10b4a022c0de8621002a00dc0ef81e303e22ac20f1c3f10722078a0f8cc6d094a11fc70441e381a217543e78759069e288a0efc08b0446289c068872282a7022c0de81cb1736026c8708621002a00dc232815303c6077c53d41e3837a022c0e58b9b013643843108015006e054c282841908ca13a430c81e31dba16ac15d41ef9dba3d2c63641e394f2077e76e8c6d0d963d2a0e5c64f013506f604d8187002a022c561896d09d60344327808b0136061c55e8b9b21c22ad451783f107220c24035858d1fb9061e94180b30c85026e0c3809b01163ad40ef813115322a5c54d84f31526126c1fb83670396141454a839107c21b9474a81bd08e1072e20581ca83bf061c75a809b002a022c01b896912ce2594205896107ee0d9c0e5cdc30aee3c8471e856f0a8a0f3c47a8029054506be18a80771cbe0d5c3148851064a09f20c3c09b002a061c0988087011603fc2cc80150136061c54c84f31ebe106c256840b0166136c42a928515263b541cb848709561c642918e7e830f022c01b884d12cd026e0c3809b002a06bc045813112d106be04d8015011603fc2cc81af12da25744b084a105662fba0d7c1310135067e27b84b90a2d061e04d80150186119421280d282bb0f440db840e818704c401b409b8116026c54b80ff1536141406184dd09ee13d40378a950c320e4418687ac8187026c07d80ff084a022c54d8a97130a108c00a84db01ba2a5442b86470c96030c03740dd81fe034e25c90528137026c037808b150a00544af82b70f25026e04d83170c96022c27b801512be2e6c31e863b152a2a5c2c385d307222a4c1a784271aba1b6204dc08b150a29d404d859900dd026e00a808b01a6257a00ac08b002a026c900864f01e2021c0098269049a03dc07a8a8715562a9454982b3101e04e4727840b016602b439b86f31445026e00a808b049a2aac04592010c9e026c00a80f51526157454340c38b1213a430c841901861cf480040c38a0a0e4435b409b802a03dc0458aa6802b03c40438013049a03dc07a808b002a030c06e84f5081601c4840880f017a026c100815d15362a34563831d0e9d05761b38a971516157455e40dd8116088c1b38ab08187005407b808b01862e6c7f0864704462ac455785ab07ee141413a83d081870054045824d01ee3ad407a864f018603741fb8a9715162ae455e855d156d037607a808b01ba2a6c5588a8d0816414c159811f1ad9037607880f501160374205905300e20d446268129193503765448ab5152a157455740c3802a03dc75a80f50116203c25983eb0816088c5448ab10bf2125c1d28c84802b03c40438013049a03dc07a808b07fe00540618a91158e2af4561850506ce0e440a484b307c2049c37282a50cba098a061c01507fe0e6407880870026022c134824d01ee3ad407a85892402193c03f80670136203c0a484b3016602b409382a501860d9c54b88ad02721bcc39b8a2681872a6c5468139063a1cdc3798a2a81372afc1b38ab680cf3714289806680ff24b479486491c4244742cf406797fe373c1c38dd90f32368200ac08b01ee0ffc12680670b120d3c07a92010c9e01fc54d8a970baa128420c8391002901fe2c484e710ee1d1436d90331516157455c4067958e1f2455e40578b9e3cba00bc057018605740c38017025e08ac04d86d703aa0cbc07a8755000e01fa00bc15d00ae08ac0618187013614fc09786d703aa019c00b822f061a13c407b80f5103a15043aa80d501ba17e413f85d31fb2189204dc017045e026c0cf8565029e130c1fe841519bd067e2c5819f21a21d147399133088d067e031858b17ce1a3c3a28704813704bc0ea832f00ce005c100809b0b160f343cf409b8a9a018c04d86570eaa0ad406e81f703f209fc3248f410d8631020c3c0c3030e04bc294418780ae08ac281815d09ca162c86880f701ea1cf4251850b0a021bd42fc8061099d05763c580c281ab0ad42a040c380ae08bc26f80c302ba0354165849c81ab030c1178067002e137c0c38313013603520aec057018608bc115854309be019c00b849502ba0cbc0cf9079059615cc04d849c833f137c0c3c2b50da5057611780c309be019c117908701ab0b042b940c3845e08ac2a184df00ce005c0618573029e03541978cd881ab08bc115854309be030c2b9815d030d032e06582f68187019c1a2822f0456150c24a830b002e019c061827f0ba6035410086230e861d1432e8e730c2245d42df416d8b561922061c22f0186127406e875482bb019c84940c381860c3c11780d50456150c033801704fe174c0ae864d092a0c2c8e986230c721d0c2f4865d03e645cc308415d861e019c19b40c3861e019c19b830f045e08ac2a18067002e057489d80c30c9a125418591d30c72038c29e415d83e2077a06ac22f0456150c2c384c50b16125418990968137072c7bb406786620cac8f24017845e08ac10080170662432c0ea806720fe07c413540678a86137c2ab814d2512026c24a40178456))) (q (q (ReplayFast.packedGroup 6 0x42b43d4846308a64542000c2310026000405781c5010e06e4019822d0392085c27984ad089a10f42ba885524ae146c26d87cd072e215c295857b02ee043465f809a842f0d7429285230e760e5c95c910c838b11ec13d81108373004c829808703720d5412641b9810e004c11881b904c20b720dcc01320a6072485680af0aea00cc00082310372112c65f81c48393113c13d41c583921f340e28c8883930c5413c827f089a0a0a0e2c0cf026227720dcc4f500ee414c0578b9b0aea00cc0008013045a08c432487b7112a0dd40bd853b197e0d4489b83b3021a43c43e6809b9912033c4f289e113be35f42da809a806706e40e2803323ee021c10b4001802600dc03b84f5081600040e481b9038a3cdc7c48033042e47da007c00f05bd00060098037081600048298255015e435c03f836f03ed00060098037081601dc118822d010e15d40d1807f0002095c130c62906ae037212bc17304ad000601b8399012224f4499893904c20fdc057800084c70fdc6e1425785ba02bc65f4255802600dc20584f500ee1494290859b1e6e414c7c481bb049b0d641d584b8845f04240878bbc845719ac3d34223826213fa10cc5890efe4a9a00dc3f10e35000666f8c571806006c00041f78d6a07dc1c2837717f907de5fa837f1b3d07ce65a812918cd07c626b851a83c735dc41141cb8f3a003a0e3c64f1dc506f627b8c44826f3ae42bb8f21026d034e06980b11a9506be04381530755067617582e30f1207aa0ccc5dd04261aba065c5dd02621532056c21300e304c43594067982e376c1bd8dba8027004c03f806710aa03dc08e811f010e03c408c8269019602141488333096a0c440568071033902b6001840d015a1bfc2d280bd1b8a3014016837b1b55032e0458067000617d404382690026046408f811d01ee03d442a808b00fe019c1878e6d08ae12d411880ab01661c4c29891070d6a0bdc1338e5f0159004e033807f010e03c4009829101960b4c25440cb90aa03c4043801304d2022c07a80f70196049c018845702ad032e04288550522060c0788087002609a407b80f501160cb422b8157006600b405e840d075a0eec1dc862709b614c406541838116480209cc20f0412140a056c3f707fe1a42033c07f030e019c00a8213015904de09b8bd717b904de6988387070234ba056c0ad010e03c400980f710aa022c90081370332060c2878575046a034a09bc08701e2004c42a84b3101e02cc2ba80d397be34fc1c08d50815b021c0788013011609a412680f70816414c038880f023e046409c80bd015a0f3c7cf90f1046902b62be8235062a05642b882f680cf061c04580ad010e03c40098067081601c42bc4067810e03dc045806709660664287920080cf061c056824d00de04dc2d2807f01a6021c078801301ee215407a808b2402019c0de80b3035e192488e8e7f0e320e0460a41bd9bce0e0460241af8b56022c03f818701a6021c0788013049a01bc07a817310aa02b400a857502ae3af43f089c9177627da056c0ad20a6102c2ba80f5011605cc27a90ab101e01dc0c3801500fe047408f80bd038e32fc4fd89fd13f216b40ae40ad830e01fc056818381e2021c009808b04d203dc42a80f5240215d40cc850f02ae00c43d88182833303c40cc85950c91066671090891f95034e1fb83ff169102b60c3880f09660934059808704d202c40568737057101fe0e58015030e01fc59f80d301ee09345a18505033206bc59e86650dc638a40de41af81e2051404580f502e6021c009840b20a6203c05e811f13ea15d418141998396061c03f8b3f01a6005407a8b07064209345a385ad149a06640cfcf150d2e38a438240d3839600540c3807f167e16b44138b4701a629340cc858b20ea1c12069c1cb030e01fc0cf81e301a62cfc5a185050816414c4138b47131e00542d68087035e03ec0b1858713ea3aac86841af96861224583827106a217e484282550ba606bc56c41e380fe072c0c3819f0816209c5a3898f01fe3d7c13887931681067e0e5818700fe209c5a38015167e16b459e83f1061a1c6c10789f480ff09340cf81310396005418f8213030e01fc0f19293134e1bec4d041e3839601fc17f819f002a03dc0f1831f042607cc27481f10baa375458d41f384262c643498a0283e30c7c109855d0baa13a43ee82c713d901fe17f81cb0116067c0b98131002a0c7c1098087030e07c401b80f701e209a400981390966203c03f8e4101660a9410c80b91dee15d435c92491c66272c2e88a0083e30bfc0cf8131039600540c3840b20a6203c7af848913064a4c4d187a10bf21f4a0cfc1310396005418f80f5133e269c0cf873f1299078e0e58015163e1a7c50441df8a0a342a0cfc1cb01ea03fc07d81df0262269c01b840b0b3a058c0cf41df839603d417f8015063e084c2788131133e16b449d81df0326003c358897283bf0c7c0f5869b0d7e1ca20e5c1cb011610020e5c00303be10ec0f181cb086d078e2c9800303be19cc0f182af099d078e2c9800303be19cc109843b061a0c8419486b9067a133a0efc43b03be10cc2eb8e690e86197407f80f50a960b0c86d861683bf03d42a581df0596133a0efc0f50a96077c07f84bb21b615d46c141df859a04c42c941cb83c219cc0b983210e7e0ea411887270aea044c26741bd968e4a9c59e41998426) (ReplayFast.packedGroup 6 0x1ce66a84ff05ca197c0b983fa80d301a400f808b05c901a60008077010e01a400f80a3008e0c3427880130bc602b42c38627010a01cc1d580b9005e027416a8170815b007c04584670b5a011c32d83f70b2501ce2f18073010b0004313808719aa18a42b38025005e033c27f859300862ec2039c00100ee3ad42f880a30fde1e6c03983670b2501ce619812918f901a600080130116011c18080ad02621acc22d85ad00fe2154042856102ba0d9c3188d4300d201ca042c0ff0ab61a4c294407381163eac27c807700023ca42d981bb0afe20fc03f837107d602c41e9843d026e034a034c003003e022c2958cec808f022c001801f0ca6191c322856305da1bbc02381991a5a01a42d98f291d96066c8844069803e000c17686ef0ca606642ee86af063e191c2d5853f0bf60812023c01f0006177410080010a7e0bf402386570ca60bb4377808b02861aba023c00301ea007c065403b89e201ac10c401f803e086c0458003094613942d6830d00763d1c02384e11eaa422c1f8839100361cf409c8e9d035e4824282850a808f022c7a3821b003e128c2d6800309ca021c2158047002601fc42a852909560fdc03485870b16140c0a9850b09761e1a034c7fb21a1011e186800b0c520eac13485010a1614a42fc849b056e40ec842804709c500ee10d801f094616b400184e5007601a43a28e730dc2140c09c867080d3000c27287050dc2140a01dc01f0c9217dc00184e5061a086c152829b01d61404281832100760b4c294903b09c601a495390d109c2161c05940698c920a6c04580870c8e007c00184e50bee0a9410d8501064200ec19880eb0a0601cc18682d30a5240ec2718245094616b4034808507ee01fa042c0b11bdd01a600f86490536140400184e50c8e0cc40758503010e17dc152821b064200ec0398193061a1cf425185ad1c6607ac3a28e7301160b4c294903b09c6091403480850b0e070c2de80bc810b2e643ad406985a614a43238331010e01cc32485f7094606fc0e080bd035e0fac285849b099900ee280850900761984734401f803e02140c1817706220ccc06a8649053601a206ac01f010a060c0bb83110666051410d820f0116000c7a38fab085617b406a91f71f2e059401580251ab2092c22f91df023e00dc63f810517bd060e150844b0c9105de0bb801f010a15d425e417782ee007c173806882ef007c0428815030610ba0a2c08b0006051487081db0c8d051600f80850116000c0a287eb0eee076c83f81770c9206347b78526831b0cb41738afd0c09051600f80850436083c043808b00060c4419982971ede01a407d862905360a4c0a2864903a220dc3f0892d0c5a02c401380231cbe1cb2034c01305b5007e10d820f010e022c001830f00d205cc075801f000201cc199818d2332070c7b787e11df60646011879a831b0c3c001808b043601a40b980eb003e0004199820f035e115c76080d5037e3bea06ac001258a1f82059c30f00020ccc0d78ec11cda4a2c1378600803f083c2a080d50a6e14fc0b585ad003e07a416986990dae1a240c88043075101a618780870116000c3148fbf1dce0b340348001016602ac05781a103f615f417a83650a46160c0c6817b1d363b1c37f82c48437022c00b824d0a0e435c12885450d9e06bc188821b08ae0b34199424d8116141c045801704a2093436781731f7e086a126c08b00061abc186801704a21b3c188821b049a0ccc736860b054a474c3594251802e022c00186af01d641e47df8272849b022c00186af0916005c043821b00e6093420682508437005c1888333054a022c00186af04e62bf473485d7043612443a1825b0cba466c359424d80ee005c045848b1cda1acc12a80b100fe093402180e71779095600b8e6d0116122c05e807f1fa60fdc5b342518eae124c1f88b67038237b2126c0030d5e13c4094810504322eac03b8492848b435c22b834b0755086e04580eb0d9e005c1888333054a19fc00186af048247cc06780130d6503ae0458003043603ac357421b8346022c00180eb0986195c19085d10d321aac10d830f09ca1b7c15a83a7051217dc11f8250843703ac00184c30cae0c842e886970412022c0b980850aca090432a86df173903ae075808b0499080e10d858b048903ae10180eb094d080e045848b245238cc10184a281d703ac045848a81d71c143a2868f0b16068c18682090f5641b40a6805f01d6021405784a3059a1304034857d057d03ae07f85ff01ea116c24d80031f7e205422382e70bae0b0c69481711a461144075424d849a095410d850684ab1c143a28e730b161714200424d8e0a1d14739858b04120912118c0e905be3222117c49b0d0d06366c58d890b6a35f2085c18d04a6042a0c0cd1103023372115c22b181508b666f9273180508ae033822306fa2ff2111c3890e69019e6018de50702370a000c001010a004c1168231010e08ac11180670a51088e0438001010a08ac11682310446019e05787150c8e3d1c225842b0a69000603380010b5602cc057864906ea01fc10bc57503ed019e059807f00ce08b47a3842b000202bc42a81f680cf15d4000807f015e215403341c589aa145a0dcc2c9109d043616f809b862a36fa000c0b3000100ce117923c800300040dc8033002608c404382dd05be18a418a8243006245a414083970aa6)) (q (ReplayFast.packedGroup 6 0x32741bb8c9681a7193c7f0409f8c9e1b2a04ec31501a6445c0809161011d017603f805c80c313d4205908080bb19cc4768e4d160e04bc4c180f700ba19b408f864f1dba31b419d81f9067d01767268b070ce623b4097898301ee10e458f8b15080616244f682270f3d016e27a864f23ca1602028c36125220d7a026c1a30b160884901401f80b6007c02680510a1203dc40e80f50c9a140427285f9055a175c8428497099d0146028805b0866013400f80f7103a3ad422383670aea1054131405181ea013400f80f7103a0144326805c80a3207400d82a900a207840b9806080a320741888017013a014404f839b0a71027e40e8641082a17e406a809f0142353206acbe3014a301a04ec48b0802125c2fc804107f20d9c30a84bf0719018610685750c9a01740b58061066233d202ec05d0ce50186154904e80bb195c18384f1092e027202dc0f5003e006c736801704021f940b9804d0c9a017402d87451ce6129c2d6871680bb007c7368017009a193410080f7103a1f9416985f900c2139418684f10036455c04783c9094601742d683fd0a0a196c2c392070d02138a030c16b056a20ac7998d0280b7195c86892a71fe2161c33b861d01be023a026c1d521c2006e00480d700124a5400d80090da603dc0c585f901e21a5418e86e700b619243228653009a1ae435e86a70cba41141458573047e0c5c87382f70c7207ec8a391790f39016e36980f7031617e40788695063a1b9c710805b092a194c37986470a86158c3a686050b8e03548af857280b71b4c07b818b0bf21a5418e804d0d721af4353865d208a0a2c2b9823f062e439c17b863900b6451c93382688037002400d82dd0da61b9c02686b901ee062c2fc86f5093e018421a404d89be1a54369831d05fe408a00dc0f5252a002609c849d0012006c32684690c8a18e4068814121d61934136817909be48ec02685348283193491d8cb481070c3c686401b892a0c340048139093a006c0f0808d0106005c26f849f0da6389416591d30c72050c34584f9028244dc0c58ec10c0e17e424d85d32109050e278821900d6017c04a85428283184c42a8435082a015410b401b8da20c340048139093a050415282cd0da6137c10791d30c7208bc0c5849f011e16b400d805d23761a2a0a0c009061e05048c186d2828304e424e8009028219240bd86d1056e0c840a185430e7e127a0a1c1a302850506187833304021b442d581410da605cc15b8321033e050e3b584de82830c3c19b864106c9002609c849d0ae6033c1618009092a13c473485d70e8640bc32e86d301fe062c24d87c709bd002609c849d0ae6033c004864d08d21a2c074849f08260fc4653413982721254655864d23fe0f2a09cc0f50da603dc0c581390ae60c3c1698e6d002e078419081730282068c3be84de8283078418686190a8614c40ca83470e0904e62fc8e690bae1d0c32e834909bd04de27687671fa221da090c57502ad03e6278821881d70c1417f856681cb04d42cb408381160784072801701fe03d412e80eb03aa020c3228495093a15cc2fb82c3093644aa075c1e1002e1f2c0c182e706660bc4179907681cb022c06bc0f5252903562788c21092e10d2063c02b01ea035401580470d2a007429980a307fa039437380c710f2197c07580f7011a17c42fc80f90242035c335841309fe060c0f3815b137503e68de85cb028235fa075c02b0236197c0238695003a14cc05183fd01aa21e407b808d0be2141416b81210cd613fc0c184050c3613ec20980f90459031e00e853301aa031c43c40d5808e051a069cee701f61e72065c5d5091e421205fc0f71db5019e0338223045502ce07484411fbd01ce0398590815b35542da8d56813b175c41a8624810b0c6c8e240738b161592038c07113a62832038c58b0b122732034c0690fb10196031806480d31d7c0188e2e803b0074015c0472529007602386950442068c072810301ee03d41f980f10cbe018c03484670a7a028c75a83fd00e216ac90285b10b5e190478885dd0dce17e43868d2b187635346a2811f253a0204015802d07820da46a98be30ea6333c69b848f0ace053c0a8801c80e3011c07b83f300d2119c05185050d2a0ff407a864900e21b9c88e82d7008e1a5405183fd082a39fc6be40718c9217dc02383f300e21bdc38f872f008e039434a86530dce0c5c83184ff1042186a038c649008e1a54031830901e208840d1868d223a060c11e81ff032613fc86b81ad029a10a494e902880d3027407a865f064206540f080470d2a03dc1f98063061208840f586970d1a02fc385906d0b2e17742c384fd22821c3c2fc92350acd011e038801f0146007c045807108ce011c03485330e0a1d14739820309fd01c60238071063e01cc09880850e7e116a042c01f052101ce034801f00060bb40394071811601a4367804700e204c437986b301ea0acc33f407181161b7407a807080e704c436b406980d2007c001807305da00da039c13100e6007c00190e500d2000c496808b1e5101ce00f807300be01a42cb804709da007c10c80a280e7011c00f80690b2e1624045846700020764039801f0116119c14885e3010a02762d680a2810b011c00f8567060e00040ec814d00d2165c042865f0eea1a8c3a192a6810b011c00f80690b2e484c39e8e9d003e03fc05181df0be1) (ReplayFast.packedGroup 6 0x5220aecc5d18a206ec62340e580b203920acc227045213fa052c64507aa191a03cc079014a05260488229041d029603c838b012a0804804409580f2025400f86f0812b01e410a82210d9d01e603c8229018e007c0ae408d844e088411489c880f301e4100900900f203dc0468eb509ea1d5410085751a7a047c08e833b0a262e940168140811b03dc402809101020804046811d08222e92046c0910102029404c808d03c23152046c091082101e61148091041e052404880f707e61d5404680a501320804110822713f227242828197012a0c540ac807903ae27dc2c384ef039e0e4436a8e9d02ca0f820a4c0f5044e277416b8091041e03dc1f980c7011a02643758257096611ec0a4812721a607842ba8c5c84af08a411389fa81cb0ec41cb40b98aea3a22025c131006e039402580130822203a025c131006e03d409a8323009623bc48a855d0aa9012e098803704aa03c436680b9248e012a072c0e50646095c00d8131052200da12bc3230c3e0732072c25506461ab414380e50035095612a8135117909560988013006d094660c8df103823772126c061008d04ee068813a849701740b28d3a827704ec7f942478b8e134a09ec01b0c96093447e8ed9049a23f400d824b0342091c32584f7084a0c5c78e86350c8a236c7d090bf0b561bac177813d00be1bb485683d31d3a0fac47f838f0a0a05941ef424d8036092c0d0824d062e0c6446d8651117109363bd801a8497006c32584f711ca1462123c01b0c9613dc31b81ad0c76236c18c86451172091c1f98ee305f623ac33c88fc848f006c27b864b0c760c6445c8645035a236c31b86eb0ffe01ac475888511f90916323864501be0d0211dc80b1cfd08d66688646845f078477a422d845a08bc6d681bb1bd508be0df81b91b6908b66e98da3033e3722115cce119ba06ec66d422383c20fca10dcd331a7e06ec6a8420f8436228c10788cc8437089c10a89d4843315d4701417d9a7e34440be8cdc842f343c699817d19b5051e2ba8de08007000c0a3420d803e39a42c842058aea332a00cc38700310106020801884070fb400c41ff894200620fbc407003107b61c2801883d30e2400c41e7893200620f0c4970031077e246801883930e0400c41c186fe00620dfc37d003106f61bd801883770de400c41b986ee0062079c4af01e5012e02587628367000431341af80de241a06fc4831035000e00180de830f061c02341ad837a044a00ac015008d068e21f811283430fcc03e825c833f0e0c00c419b87ce13241f14199846a000411d418d903a0fcc850825c81e7106c07983f4807f00fc00c40ad8eb602b44924111824e044401b4121824200620bdc1050212303a0bccd8b1afa16e469240d58cb2114400c8eb501a905de2ba814082c3058400c417187fe00620b5c41f08c1035e00c80d71d8a1fe2089c003022505961b3801882bb0884113850282af19342b24145828a0b2c16382b5130105160dc8cd28287219c434404380860062033c067003105060fb8018827f055c00c41138036037c3c58eda81bf03d406f8113002e39b2089c0df00360fbc00d8135018d037e07b80df00360fa410a81e103aa20742fc8173027e447438a81e1003605cc1f482150ee2435c089413f83c2006c3b8823b19f5037e3c5801a80ff11c4263846e80bb0fdc00c40398956006600c8143027e2d1c186859300fe1de407a80f700ba2d0c2fc8039167a19b424484b316823fcc20c873d0dea11b42828b3e807300640a180df027e00e45a3413f828600642c9864b09ee04fc59e85190a36191c322848910ae0fac2d585f708fe2cfc26d8b430722141420b83e5036e11b209fc1430032164c81b81430032164c09f84b30c962e6c3bc413f8912050c00c8b3f0b26192c1e18a4d09ee2d045cd851b11f60fac031843f0c8a191c56c85f70b563f8c33a877901ee13345a14103887a23d201cc1ed167d006601c8019027d00e603f810300fa097463685f70032193c07683eb0072126c76e85ab025e2424266873d122239a446e830f0d9647940f7403980fa006401b89a70cda050439e8e691c86434438289730ba6161c4a6830f0071050600c899f003201f401b866d09122234081825d07fa31b476e85f70b561332081c019020604fe2a5812f00fe10d2081c72100fe193c0a240cb80c200da01cc14117a2016a00cc0f701ea00640b2815d00ba034c63685f700fa093c3b282ad027e05ac0a287ff091242145b8401982ca0574081843901ea3f8484f816b00ba03c45718ae90b521d942fc84eb091e10647218e1d0196382c76e88550e7a1d0c8e682b5023a3dec6f186f50d8e1d3460f8d1f0ab2418c21880190a0a00e20b2c15d03aa01fc004415d8c9a057432781648173000405c416b80fe09720b2c30d01ee03d402e816500fe17cc2c5870500361cf43a2806304421a9c347906d0366005c17482eb1cda1e5c2194165803e0ea20aec64f0875054e7a1801682a30b2c8e9414f88364a1207ec4ad237603f4374888e829b065c72c824712dd05163369010828701fc191877900fe050c07a805d01ee0c8c1f98135028a24442ae890b101e42c47f0414581ea0174325843f1fc223743ff890a828701fc09a8434828313d4014811903920efc8a083d2827311dc25c40df80fe23ea06bcbbd192e0e1465140d59946)))) (q (q (q (ReplayFast.packedGroup 6 0x6620dbc02d0179063e0c7888300f603dc0c5418f81a604c445c40d38036085403d818b01a6230400d80ff01ee0c3445b8883056e063c81d40d3803601ec3ea818a80f706dc45c80d3116a0c3c232801b0c9e3b740fd807a836f079410b923701ea22dc18e82b303da1d2436081b7065107b600d8217118e03d445b855d118207b445a80e10966390c2e9845f0f32078442a81db117d085e0f681a3116907b610b88c70262220c06988b9003607b445b87ff179e230210bc0d3117207b473488b704171cf4353904481a7006c1058883042e231c73487430d8e0bbc06988c0842f01f400d420b8036082c10ac07d118d082e161849b0416078c00d420b8036174c2eb9287118d07b607a81e58262220a0f1c70318d9077e20c81df03c5011e699819f1a9500ae07a802b008e006c09780ff01ea00220edc1651b9907363278336813f027c00d40fd9b7a03f460d41b7844a226a0cac213113905ae0b58194803b007429941b3844a083a0d6c4f3009e1fbc25689ce833b0f140f2419b80fe02f20cbc1ab0321023e0478dae832b36ac6e281bd1809064612a8a4e82fb192c7b5416b82d606e40e08bf682d736840f68bfe82c7085c0dc817c829b3e340e9412d9afa35a40f68bea81fb06f46f040e78bce06b2071cc0d0382373a060c64b0c8902be05781b903822fe2057cc0103da3692055ceb5024102966f681ed1829027660a8dff03923762043cc151b7200646ff407f830e022c0cc407b846a191203bc5130212302a03acfa50eda02f202dc1e10c29002e0b281e700fd00062ba80fb006e215400584f500b634f400089cf00e9000607d803709ea016c69e8517001600041d683bd2376111411783f280c307846a8400181f600dc27a805b1a7a2154005800100c20b6407f807580ee0fca030c0fb006e215402d84f51a7a002c000807707e603fc3e18d691b0600645f5405b81f600dc42a800b095a002402d80490a26191c0cb81f9042a015469c8d47037a2f9202dc0fb095a0024005803704ae215400084f500aa05041ab843d09b60e5431487c305b235f2005c00101f600dc205806120a60dbc00580750322016a03ad053011601842058141087a3ce40cc80bc80b701d4057807a801713d47b785771cfa3c840b180c102d5000601b80fb09ea002c07380011ede15dc79081631c7a05aa000c0fb0016016c00080759b3a0052000c00b01f6039c043803720a60dbc00a840b00b601d403d80af015600040a083570c523bcc02e899312a2369c18f86f280f700dc69f8d4b037234cc21e8f391df5002e005803701f603f402d83f310aa15d403bc1e11b9a05944328992801700dc07d84f50016136c20f841d01fa1124220843d10aa44dc03b85130c8a191c0cb829b0bbe309c29e40779cbe01dc7ae400b806e03ec27a84d9072a038c03d83550bd2002c230408f981206f46e5407b806e03ec09680fd01c602741c985a1072a023c86b807b0742002c05291df0092095c77940a5889a0d0c05240e387260e5426c80fd09ea0d5c07184610bd2178404785df0f521fba096c4d923c61364461839501fa13d475a86290202036c3c783ad009e435c033405b806e002407f805a81f701d401b845b008e006c0e683fd001204b48dd80ff0ab614a4023801b006e0ad4113879f0b161b5c0a6856b0bae39a43a187450cba39cc07d414d872a45041d58409029904b603a804700360734186800908b60ff43188ff30baa1d0c3a2865d1ce603fc2ad8529056a03ee11387fc81bb011c00d40779ede464c0a040759372037444c807712fe15341fe80fb00ea26fc2d481ff0bb2086409685751be104b628988e480eb03ec03b897f0a9a00dc256841b237603fc1ca898d0c260c1412082ad0ebe3a8c2e9862d019a0dc412f84870d4217dc03a40fb8366037603b897f006e15342058061011601bc82989b912da0af418f82f9042616b435c86bb033a38cc3508f1512b2000439289bf095a270c75a824a80ef00dc2a680770336270c0968899011606544dc896d1d6a03ec06e85ad02c63dbc0ed81651bb504b60cd8009133601dc4ac8091043a04b20cdc54d006e03fc0ca8899036e016e3278845061e016a0cac98d0a9a01dc4ac8309006e0184045806f137225b45d982130cf501de2a68037062a01dc07f819b1336082c44c840b000200544dc85750329082e2a6807701fe00dc18a819b036f04d44cd419b8c9e016c42240778a9a00dc0cd82850366102c00080770fde00420d9c0091771066e004899b128a263472d8cd512da066c105812c833700dc2a6840b000206cc4dc8f6f032b01741098d4a825b002401b9295135e13d432590370c8a191c0cb823b03f2356a02bc22121f1002602b85610012116a053c0630329015e02b803700c2068202bc0cb001222440538951025a015c768412d806e13d432781971a79029e03e89b90e0a018c3a282210cde07dc0538041127900260f08165001204b432784ba825b061c02e812d0c9e1052004c05d02ca061c0cd81d50011066e76e8c6d0b5617dc0cd81b700fd065e27a8b9b0c8e19142b1921709b6173423b8fe71e52108c21e915707a5015e0cb831118da3bb414a805684130eb42224195832a08244014215842a35e4445425783ee08a602e889080f301e40978215844e36ca0ebc7b50cc5073e04681d90e66) (ReplayFast.packedGroup 6 0x5da007c0f1003e031c0078153023a491c01a400f803e031c031800f012215d475b804c801f018c00f80c7001e3f0c01ac36f02ed003e0318037003e02f40638575001e00d40a0812d08fa041c06b4035803e02f40029247087a02ba007c007001e00d475e81411d6e11f48678f6903a100d601a92470a9e113421e815709b61fbc2bd810d0b45003e1e380810386050423e800f0201018e2ba8023006e007c063806300fe04940158ca3020e35f2031c01f017a09940ab87ef00aa008c01280c70122022c794808f0892018c121809b1eea1cc2132c005097242e479641119d6a050200fc575003e099c132811100aa058200fc26704ca10440cf801f1d69099e13280910aea04441b8819e84cb044492382638226032a12fc25f1ae104460888013082108ee6998d5100322f7a088c263018e099413180c70f7a3f0c3a58111000e1044048808b011e3ca411d841b23c20402132c575027e1044048837084c702c4208417b82f632ba130cecf06ba1db4290837100cd090608989ce833f067c120425784ae32a212fcd83037635a20afc15f083610441d6820c84bb05c42d4425b81e20cea12ac5bb1bfd067e12a81bf033e367a12ac2551b51095e64b81bb193909560dd8dc2845b028c45d41b18362012c1fe8b488363100c1f888fe829f106c11a40afa172136a04ac113029d007e00f812301ce057c0d880a30cd1007e12a811b024606c4051815f015e029c00f8257012a0904306822c84af1214124425584aa057c0d880a3248d095609181b10146029c00f816084a701fc11e424b813a1c642db8ddb0392305a04ac24b04a606fc04a42539aca06ec6b6424f83c2076a023c0471aa1092e6b78d7b0372359a120cdb11bca06e46e64189831208aa001c76f000507960f2800280ef01dc001417d82fa000a060c0c1000507360e6800284774ad400141ad835a000a11acf67000508be69e8002844f211400142218d4a000a0d0c1a100050146028800280d301a400140b38166000a0e3c1c7000507c60f88002838b071400141ef83de000a10ec80f000503b6076800284333c040014217a0a6000a10ac6430005083636480028417204c00141fba0a2000a0f6c515000507ae636800283c71f8c00141d58ebe000a0dbd02b000506c68558002834742b4001419da11a000a0c9d081000505e67ed800282e340dc001416d9fea000a0afcf5f000501f603e800282b33b740014157895a000a0a9c4b30005048e2588002822713cc00140fb8c96000a078c64f000503ae205800281cf147400140dd8a36000a067c5190005032e28b8002818f144c00140bf8a22000a05ec50f000502e62868002814f13dc00140a389ea000a04ac19f1ac5024686782871259023e2bd885280c70f6416f817880af000c01b840b00fe018c05e84f500ae414c04784751eae3ae426d83b70159023e01b805700c615d4001840b00fe02f40a083b50339015e02b800280e71d848234063815201cc00180370816018c2ba8ef280e7000c01b812320a5018e001805d00c6015e02b8037081642b400084b880c7000c01b840b1ebe26cc27580731326005407f8d9d063e369c420806280e7032c0014063a15a26e202bc00320a600da026c017028100ae0fb81710095007e4968f30803b198c00bc07f004e06da001c0dd0006005c09781d50c9a03ea001c0f5002e007c047801703aa193400b801f0006093c00e802b09ca02e47db815e8057018c00b81d5012a000c12784f10e0a162c40187450e8e064c3478e730cfa169c0d8833504a60964026832d09460bdc02b829f02d9007600b801f012a000c127853f0a8214dc2eb820d055a0ff43a187450cba39cc3fe4017826a005c0638466802f04d405181d50ca600ac00b84fb026a007418c865f0642000c120824f025e178c075815907fa16b407880730b82161c31f85cb2436064c0f58faf0d3a13442658fe880e700ac09a86e703aa197c190800304821c743538091017e147c40e4017826a197c001861b0ffe02fc2f84003826a04bc048801700e6000c2f14073825e01cc067861f01f501ce0738017819e187c09a812f0ace15ac04a801f0b2201cc053870500c600ac13980170e8a200c7398193088e015c2d5917d2251033e09a812f019e044c2ee854d01cf007c0478e6c819f04d40ea81570acd02be2a78b96811b02343dc818e813f00646de408f80fe054a035c0af011d006e035804b254e1d14739858900363b7484c900880d7012c2c4801b031e02042d2806b0c9e31aa025c0cf11de03fc0c5809f11be039c01b801b009623f403e891b0586175c24d81e2819f027c46f80e7006e0aac120804b11fa033c00d807d23e6246a04fc01b009623f404f830f11de3b743278ff51ef607e4468905d114d039e025821711f9012e0f6801b01ce22f4239891b0096237c098803701ee06841058e688097006c07388bd08e6246c098803701ee012c10c81a081cf07ec46f81a3042a030a025c0e71236085410b804b11f908662ae8914842f006c3b78215117a03dc07a88ef03420c4432790a7039a3f8446f82a50bca245210ac01b01ee03d447781a1042a23f432790a71fc2237c3ff8914842b246c07a88ef063a0acc37941fb83f6085448d81310de600dc15380f511dd08563b7801a83f70c740f6c8ef01ea030a0f2c6f918da)) (q (ReplayFast.packedGroup 6 0x8f4022c215061e33ca01ac5d3103a00d43208f7b197e22a445588a102ca13ac2fc8ba103bd00d60d18e9b0c9100b60d185a88057003c25c800f00223e7c08c811f04fe008c0038f2300560ecc047802d197e05cc7bd81f5015900b60d181fd04a100ae1ae911d1b29008e008800f014602f41ae85250a421e32003c0170022003c22a80070fde1e12003c1a3023e003c0088f9f023209fc0158f23000e1494011400783fa0d8c00384db04220942015cf23001e3e7c65f87390a5a008e39d84da802f0044007801680430044791800f0336005e01683630a4a1cec79c8fa48023005c010807f001e04740298045004a00ac01b808b06de02240838011052e008c01a839d061e05b201ac16316cd008e08e80228057028c08e836f004201140448057020e00440c98023801e1dcc16e40219966005e1b78140801f005c0a9800f00aa15d442a801f816e050200bc017018e113c0a9800f00aa15d400f80370056300c2ba8046803f008400b800f06ae15d4063801f1c5a008400b844f001e15d406381531de60174454804311210086227800f06ae15d40a98055177a3bc400fc43d0226136c3da8ede802f00d4024800f082100566fa8de10382306a008c0a51af9003e006806301e2003c006801f00c6054c0ab84890aea01340cd8011002e008c0778e5f0042161c2e9862b01aa0144109801480a3015c083806f02560dca026c00d01521ed40a0402180fe014402c401f82ae3ad2007c1571d6a15d40a9800d003e003c0a08053001a024200fc00d02a6005c0088113087a0082007c00d0226003c00f843d002e00861b0852310fe136a00fc153003e014c0068157013d007e00780210aea00340ab8eb50099003e006806302a601fc0ab819b002200942ba800f030e3ad400f400f801e1d04102401f80fe003400b8063001e007c01b809d017e069406240bf80fe027401b80bf034e03160c882030262294205fcc490372314a04ec0bf013a0e7c0cb40bf986206e46194011801a01fc00840a59ad206e46b840a180fe096a03ac15300fe003403a857502823d5c0ac409f8aea044204ecd41037234d2048c02100463bca028cd33037234fa023c10519450076048809d00a205ac00e8663005a00c404f885d0382314c0948c9e803b027c04e8051012205ac02381c10392379c00e80a502a900760238113003a024404f81c10392379c0ab818d02ca01440b5809d02ea32940a981051121011e00e809f013a0144048816b1b8a07a4071817502a6327c05081050451007604e804700a2024400e816a813f0274028809102d62ffc60281bf01c6007404f40a5805a3c6c33181031e71007600e819b002e10f479c8f1a813f0144048816b013a2ffc60281bf01c605d404f80a5177e04a45d640a5805a075a04fc0910056301204ec09100a230546f681c11bb10246028800d0aea02740868411010e32b41de82b0810f02e47cd8031089e0eb43fb84db0a4a021c06281230845021e018926480a301441a68575010e02440638e12812315d4052805180a2024404f8eb906de028c6ff81e91bda0eb4058ceb5015f120426d409f8aea36e2028c0511d7236e2034c00d0821014675a814d00a200141b887950a420d74229806881232fdc2af8c14811f048c75a4089994632740dc8c9680e30f641184059801a01fc6a540398072085c006826304c1011e01c8047042e3c92023c00d0072066c02c811301463e9201cc575007200346f2800d008e039c10b800f04a9011e006807f008d016600680ca8067023c6a840198026009c029400d816215d40068019006604fa006c00d01d60dc475a852b10a6027a019c01901ae003200cc01900fe00cc29085490a9e0dc404d80c701c900ce00c807f001a03ac0e98361000a01c404f80331d6a15d402c407190a61e5485c852b00e2031c2ba80e480e3117471e809a80b303ac00c800d022601fc0098057019e003c057817a8067044c615401980b201fc00680eb1eae215c2ba844b0026015c00c8ebd00e2074c07681d91d7a044c22984db02fa10f4019809c80e303ac42b800d02260d6c7a38f3d011100667ab8575016e04fa006c57500fe0244080800d018e3d5c072400d81d601c41ae807f001a02c411d400d82020244075807106ba01fc7ab80e50e3202fc1b88eb50a56003400c80f700ae05bc08785b7021232b2087c109195d006604385b71b76006460b410181d601c41ae8101016204fa080c0eb00e20d740638100821b30546dc81bd1bb10246075809106e203ac038835d001e040605880fc81db03ac7aa8287053103967098e150b6e356a038c0710c8e03ac03f80c7001e15d438c8039802600e402b407181163d1a019c03300e1035e0ab8eb5016f031c07e409f82263afa02cc0590aea02e405f80d7016e306c04f8e0680b3039402c836f01ca016406380b701ae15d407e4059816e035c09080eb00b21e52072c57501da039406380b701ae03f2076c36f01cb136c06b80b7027e120406b80b71d6a04fa06bc0eb0e123e94291811301ca30ac05b80eb1f323e94384852301ca004c02b80d7181604242228bbc81af043c0828445195102be2d5809b8e32092c047cd3f03922f7a031c0e7006b054c0f680ec803f01fc003875c801f007c05e800f006a023c26d80c90d9900d600f836f001e007c7c9874b018e) (ReplayFast.packedGroup 6 0x8e0fd800f800e04c402080150912001c1918891001e224c27580231132021430c873d0e8a1bd47398039064e050c07f818b0a0a10646bb846b07ba0f5c2e1403980821d0c32e8015001e224c01188990baa01b2011c0fb11ca0152008c1571d6a15d4006835700d601cc0be400f8082055c0c58015001e2242003c02301fe001a007c5751d6a059402e800d0092370a003c0410316008c00888a3000e17f406081af00720054007888b00f6240201cc04100460044451800711fe0114296818b03c23a840ed4011838e028c008822e804700e4011408b9f3a04fa044c47f03d500e60f580f10146089c0c9837508fe00e400940238082008c0c588eb0bf2022444582b711fe002c37e805a80470104044888b0286008c0208157120204f43c981ae80470104044888b028605c40d780230f262402044c0f70082005447f818b010f05940f08eb506a5021602088931fe22262011c041035a057c01140838062008a03fc157012901ee186813a8057055c015407781e2479203ac0a70f4901c600a812680df055c0a7406b802a3d42032c11308b1018e02080651796012a030c11523f9015600a84b880a70eec4354043833200cc0a480410366065410740418aea018201cc3ad01720054024813909b500b61f98009809a0022012c027009d008600d88f8802715d4006c0110026003409f801f07e60134012401f83c2007c654813f002604a4869815c803f04fc08a8024802f046c05d40138022067a003c5750086010400380130042005c00f8067027e0eec1de8053005a0eb401c8c0b2376088a021c0070026008400b801f00ce04fc1dd83bd00a600b41d68039008622448dd8039049e0fca021c0170072007c00380130042019c09f83bb077a014c01683ad0086302c8dd81e707e5014e09f803904a601ac019402d827e3e7c01c90ed062a0c64074802d00822ef40298cc71831014e605813f00ce3e7c5e18259085a25e403b8c1a805b03a401c8873177a32a40e48c9c803f011c00bc021000e15d400f8017010e0ef4063857503e5005e2ba80210026001c029801101fe051416e8016804b004401c80548043004c2ba802500420152012c00d00a9004e016801323ee00fc7cf4013800e00b400980150aea04fc012802f823604548b2402d8aea0054003802d005e019c1de813e805f00b40098f7c805b001c017811502360054016825f03120144031822b02fe345468881bb1a1d00be00a8067027e0eec0378063005d01be00a813f0026013401981d900d7073c3c04063809a07d40cc402f802a019c09f83bb0026013465f923d005e07245e181670066094c876831501ea0b5a003c007014601ac11740078aea001c030c00d0043008401c400786de001c2ba80611d6a3e44031840906e101861b7806080d70db40f54061800e15d475a856d014600e402c8cbf00d6018411d806f084200e402c81610ada028c03e848106e21ddc26d801d076206140d4809901a501be0519141015d01ae00385751d6a15b40518cbf02c2120411684db0762045c07f82dc80c700e40cc81b30475004600a801080b303dc02a40078abe016400340618662033a003c00703f501661d680a30161006600c8f8080af01344bf812f030e23a2028c5750026005402680f700c20fca00ac01501f6005405380dd0246054c00a805101ea191405380df223a4734741817d048e191a028c015014e054c1224015802a031c01ac575000d00560a980351f3e15d400a804d024600341f9836f023e04740a3836b02ca03d44f78a13141e15744fc40358aea0dbc08e80fc802b00d41b7811d02a60054767806a802b0dbc08e8014809b015c026805101e2073419d8311046d015e02882d101ee07ba026c04d0142046c126807480a7028c0c9405181e201348ed8816809b08640098411008f028c11740458a4a39ea01fc04502a6038401f811b005900fe0708153024e0b4c2ba803f008a0d5c01c811301960eec0798eb50eaa454c0cc9109011a00ca022c57502a6038411a8045038a434c0a78eb502ba04a412b404582a603840a780aa807f054c01c8411043900d605180dc8063055c12040238aea008a017c18117f900b601c8127004e4592015c14f00721da409f402382ae05840a780230836044c26d83af0762055c0a781d502c204fc00683710c5a06742f7802f02f218bc876823d011a08ea011c41b02ae044c06d86e9111e136a00bcbeb1ae207046be4011801e12e2003c36f000e03fc003802100223c8c0078f9f0972068408f81190346005c3fa828d0aa616a42f5809701063ddc0b485c9062a1cac147808d174a0074102807b035630da00bc1a304fe09440fe8183197d001e0088f23000e11f400a800708f20044007801706be08b41d54017817a001c23e8123002e00840088f23001e3e7c2448f2d007e00740118325042a0cc45d281d9015a063c7d880b5096d008e0188f9f069a008c0158215005a00d201fc3b3248d00d62d4868304a100b601a802d174d00d65de803f00821fcc49f81b5126900b60fb8cdf0216300a015c14500e22e9c439402380623e7c678827f0ea20d641d98903008a05145f58ba7031e02141198c89020a07d43d18880800f005c01080111e46003c7cf834d0046001c1c781f1005639741468553076612e4047811f005a1d448788035174a))) (q (q (ReplayFast.packedGroup 5 0x3c089841b03aa01bc2a3827700fe0772007c0410006001c0d7830d1202054445140078082000c07d8005036201d4031808100d2316a001c007008203d400a8003063a03dc0c5808711e1000e020800501ea003c00180f70266062c3a486c1002600fc46c803d1141004e02080f5000a04cc3a186c7009623e42c484ef0026005447985d5002d003e0208005000603dc0c585f9003e003c47487070d561af401e88b0801f007c0028003008200fc0078922803f010407b818b0bf20acc002804b09de162443b86f30e22157439e818f044a084c353828b208a08fc00f8e59007e234a00fc041113d005e738848f025231843628c5e8027004c002832301ea0b5c00b4013800a004c00bc02902b601c2009c04100be001401f8013054a005c00f891d11e2000c18e86fb1245007e020805f000a00fc0258137001f007c020801501ee062c28281710082003c2028928803f010400280031161005e02080050096089400188a9026e22c2009c041000a020418a901d04860b3c8f881ca801f010407a88f8800f030c002c005000e003407b80410105001e0518007001e032a003c041000a0d5c00f800f000e0c8c05183ad031e087c26d841f10aa14f42ba823900660144027400d9d6a004a002c5750082001c007801f002e3ad400680230146019c09f83ad09b60324211852506c600140c78649043e1aa401940238146037c2ba8024801b005c75a800f001a037c00980a309b60eb4065400d8082005c75a800f0aea003494b80270055005e020800f10aa008c07b804f2326009c0178f45125608842ba8041000e007c0c7821f001e086c32280171e560922017c041000e007c0c7821f001e0c8c2ba8603033e086c0a1801704bd008e00788550146008c2ba8483004b022c03340238082001c00f818f043e003c19186490aea4814019401f803e492c7ab801f8082003c2ba801f001a016409f401f8082003c00f81fb01463e7c1d6805309b6037c32481f91e8e46a41b1401f8aea008c00780a3004a032c75a800d06aa0eb4324801f0bbe1074106401f8046001c191800f004a007c75a800d06ae010c020800f0057013c08d8248803f01040078023004a062c01280a301963ad400f84431f3900960f18f570c91008e0118575001e028c067889506aa21540154023804615d400780a30ad2003406583ad08a5008e1ba85750082008c00780a3019e19043db802f004a04fc1aa815f075a1ea489b4025808200c4012800c805f010400780a30046033c32087b7000e17dc10582ff005e01040078007027e0d540af83bb04121ea40c5809b00e20804152875511aa0ca435e865d00b5) (ReplayFast.packedGroup 4 0x262415982068013001c00d80890011006e003804d008e00da00bc0410059000e03c8002802707dc001400f80820fca005c0930005001e0978002800b04d4001c041000e000c03e80050036248a003c041000607ac2fb8005009a00dc00986e51d2a001c301800b0315001e02080130dca3a5437186a1000601f40788005009a00dc007801702f21a0c00380210f06015a00bc04101e2191c002885703d617dc03e804d031644dc282811320c6001c49440138082000c0788647000a215c2d581eb00fa01340258d0b0a0a06840bc847f001e097405982e0801f01040788647061e4a9403b81cd230208dc79a81e52205001e020807d000a006a001c0410006001402588ff0722001c0d7861909da003c0c58505002600dc00b86f500f61adc48084170082001408984db006e062c6ca85f70015005e02080050096000c0d7873d254d004e020800311fe003c0c58505000a012c00381af09da162430c83910362005418692a70f9e052c39e834d12021adc20b8065046a038406c80611f820072007c041000a012c0018007035e13b447f839103621f3c009800f11b6326407f88ea802701041a68003019a01bc48080d10025003e0208003001e004e07b888a801f01040018007035e001402588ff007622e418a80f900be0e440d887cf069a)) (q (ReplayFast.packedGroup 2 0x240098001002a03dc2ba800f001a07841de800318ba002c605400381ee00640064001800e00040048007002e000c002899a800707fc2ea8e430e861d1432e8e730c1e17dc004801307d619242d580030b85005e0048007000a2652009c5750026001c0048035036e37940ff81e1002e03dc07f8001132a) (ReplayFast.packedGroup 1 0x201a400940018002000c002801100a900160098003018e2392001c1710003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28439 : (runProg 6 (evenMask 217) (s28439,get4 s28439 0) p28439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h52 h56 h60 h64 h78 h79 h80 h84 h100 h103 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u127 (R u93 (R u79 Z1595 79) 93) 127)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s28439 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4443,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1201,(R (R (R Z5374 u84 84) u100 100) u103 103),Z1201,Z1201⟩,⟨(R u56 Z2044 56),(R Z6855 u64 64),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u127 Z3043 127),(R Z7819 u52 52),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4735 u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1358,Z5516,Z1358,Z1358⟩,⟨(R u75 Z2230 75),Z7235,(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3471⟩,⟨⟨(R u75 (R Z562 u67 67) 75),Z4852,(R u75 (R Z562 u67 67) 75),(R u75 (R Z562 u67 67) 75)⟩,⟨(R u29 Z1504 29),Z5638,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z7580,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3735⟩,⟨⟨Z992,Z4991,Z992,Z992⟩,⟨Z1827,Z5802,Z1827,Z1827⟩,⟨(R u113 Z2720 113),(R Z7711 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4042⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4523 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u56 Z1217 56),Z5420,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 Z2122 109),Z6906,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u16 Z371 16),(R Z4787 u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u75 Z1406 75),(R Z5542 u100 100),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u60 Z2256 60),(R Z7264 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3564⟩,⟨⟨Z605,(R Z4878 u103 103),Z605,Z605⟩,⟨(R u29 Z1564 29),Z5673,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z7635,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3828⟩,⟨⟨Z1091,(R Z5014 u100 100),Z1091,Z1091⟩,⟨Z1943,Z6595,Z1943,Z1943⟩,⟨(R Z2782 u120 120),Z7736,(R Z2782 u120 120),(R Z2782 u120 120)⟩,(R Z4091 u103 103)⟩⟩,⟨⟨⟨Z160,(R Z4564 u100 100),Z160,Z160⟩,⟨(R u29 Z1255 29),Z5443,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2166,(R Z6986 u52 52),Z2166,Z2166⟩,(R u127 Z3242 127)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4806,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,⟨(R u60 Z1428 60),Z5567,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2298 45),Z7496,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4946 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5710 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2531 49),Z7655,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3875⟩,⟨⟨Z1128,Z5042,Z1128,Z1128⟩,⟨Z1966,Z6799,Z1966,Z1966⟩,⟨(R (R u56 Z2864 56) u64 64),Z7769,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u14 Z255 14),(R Z4627 u103 103),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1335,Z5476,Z1335,Z1335⟩,⟨Z2187,Z7019,Z2187,Z2187⟩,Z3341⟩,⟨⟨Z501,(R Z4830 u103 103),Z501,Z501⟩,⟨(R u29 Z1468 29),(R (R Z5609 u100 100) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),(R Z7546 u52 52),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3680⟩,⟨⟨(R Z931 u84 84),(R Z4969 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1761 u100 100),Z5738,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2605 113),(R Z7686 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4006⟩,⟨⟨Z1148,(R (R Z5344 u84 84) u103 103),Z1148,Z1148⟩,⟨(R Z1999 u7 7),Z6826,(R Z1999 u7 7),(R Z1999 u7 7)⟩,⟨Z2982,(R (R Z7786 u52 52) u64 64),Z2982,Z2982⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4452,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u56 Z1205 56),(R (R Z5380 u84 84) u100 100),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u56 Z2050 56),(R Z6862 u64 64),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u60 Z3056 60),(R Z7826 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u71 Z329 71),Z4739,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1381 u11 11),Z5523,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨Z2242,(R Z7242 u52 52),Z2242,Z2242⟩,Z3510⟩,⟨⟨(R u16 Z578 16),(R (R Z4860 u100 100) u103 103),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5654,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u16 Z2453 16),Z7585,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3741⟩,⟨⟨Z1000,Z4995,Z1000,Z1000⟩,⟨Z1836,(R Z5821 u103 103),Z1836,Z1836⟩,⟨(R u56 Z2748 56),(R Z7718 u52 52),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4531,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u56 Z1221 56),Z5424,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2150,Z6948,Z2150,Z2150⟩,Z3183⟩,⟨⟨(R u71 Z380 71),(R (R Z4791 u84 84) u103 103),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1415,(R Z5546 u100 100),Z1415,Z1415⟩,⟨(R u60 Z2261 60),(R Z7272 u52 52),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3574⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4887,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R Z1628 u64 64),(R Z5680 u103 103),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2510 113),Z7640,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3832⟩,⟨⟨Z1111,(R Z5021 u103 103),Z1111,Z1111⟩,⟨Z1948,Z6723,Z1948,Z1948⟩,⟨(R Z2786 u120 120),(R Z7742 u52 52),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z4096⟩⟩,⟨⟨⟨Z165,(R Z4572 u100 100),Z165,Z165⟩,⟨(R u93 Z1292 93),Z5449,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2174,Z6996,Z2174,Z2174⟩,(R u127 (R (R (R Z3263 u95 95) u111 111) u125 125) 127)⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4813,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,⟨(R u60 Z1432 60),Z5579,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2303 45),Z7505,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3642⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4953,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5717 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2551 113),Z7660,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3879⟩,⟨⟨Z1134,(R Z5316 u84 84),Z1134,Z1134⟩,⟨Z1970,(R Z6805 u64 64),Z1970,Z1970⟩,⟨(R u113 Z2927 113),Z7773,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4294 u84 84)⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4651,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1343,Z5488,Z1343,Z1343⟩,⟨Z2210,Z7028,Z2210,Z2210⟩,Z3357⟩,⟨⟨(R Z508 u78 78),Z4836,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1474 29),(R Z5615 u100 100),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z7558,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3686⟩,⟨⟨Z936,Z4973,Z936,Z936⟩,⟨Z1783,(R Z5755 u100 100),Z1783,Z1783⟩,⟨(R u113 Z2615 113),(R Z7691 u52 52),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4012 u100 100)⟩,⟨⟨(R Z1171 u7 7),(R Z5350 u84 84),(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨(R Z2003 u7 7),Z6832,(R Z2003 u7 7),(R Z2003 u7 7)⟩,⟨Z2992,Z7799,Z2992,Z2992⟩,(R Z4384 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4487,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1209,(R (R Z5392 u84 84) u103 103),Z1209,Z1209⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6866,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R (R u60 (R Z3074 u52 52) 60) u64 64),(R Z7835 u52 52),(R (R u60 (R Z3074 u52 52) 60) u64 64),(R (R u60 (R Z3074 u52 52) 60) u64 64)⟩⟩,⟨⟨Z353,(R Z4743 u103 103),Z353,Z353⟩,⟨(R Z1386 u11 11),Z5530,(R Z1386 u11 11),(R Z1386 u11 11)⟩,⟨Z2246,Z7246,Z2246,Z2246⟩,Z3533⟩,⟨⟨(R u16 Z584 16),(R Z4866 u100 100),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1528 93),Z5658,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2475,(R Z7599 u52 52),Z2475,Z2475⟩,Z3760⟩,⟨⟨(R Z1014 u52 52),Z5003,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u45 Z1873 45),Z5838,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2768,(R (R Z7722 u52 52) u64 64),Z2768,Z2768⟩,Z4078⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4536,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1241,Z5431,Z1241,Z1241⟩,⟨Z2157,Z6972,Z2157,Z2157⟩,Z3198⟩,⟨⟨(R u71 Z386 71),(R Z4797 u84 84),(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1419,Z5553,Z1419,Z1419⟩,⟨Z2275,(R Z7280 u52 52),Z2275,Z2275⟩,Z3579⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R Z4937 u84 84),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1650,Z5687,Z1650,Z1650⟩,⟨(R u113 Z2514 113),Z7645,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3860⟩,⟨⟨Z1118,Z5027,Z1118,Z1118⟩,⟨Z1954,Z6752,Z1954,Z1954⟩,⟨(R u127 Z2831 127),(R Z7748 u52 52),(R u127 Z2831 127),(R u127 Z2831 127)⟩,Z4102⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),(R Z4592 u103 103),(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z1315,(R Z5456 u103 103),Z1315,Z1315⟩,⟨Z2178,(R Z7003 u52 52),Z2178,Z2178⟩,Z3306⟩,⟨⟨(R u14 Z472 14),Z4817,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1445,Z5591,Z1445,Z1445⟩,⟨(R u45 Z2309 45),(R Z7511 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3656⟩,⟨⟨Z901,(R Z4958 u103 103),Z901,Z901⟩,⟨Z1736,Z5723,Z1736,Z1736⟩,⟨(R u113 Z2555 113),(R Z7667 u52 52),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3976⟩,⟨⟨Z1139,(R Z5322 u84 84),Z1139,Z1139⟩,⟨Z1974,Z6813,Z1974,Z1974⟩,⟨(R u113 Z2939 113),Z7778,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4314⟩⟩,⟨⟨⟨Z277,Z4667,Z277,Z277⟩,⟨Z1349,Z5501,Z1349,Z1349⟩,⟨(R Z2214 u11 11),(R Z7209 u52 52),(R Z2214 u11 11),(R Z2214 u11 11)⟩,Z3405⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R Z4841 u103 103),(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,⟨(R u93 Z1485 93),Z5620,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7570,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3710⟩,⟨⟨Z980,Z4980,Z980,Z980⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5772 u100 100),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7699 u52 52),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩,(R Z4020 u103 103)⟩,⟨⟨(R u71 Z1177 71),(R Z5358 u84 84),(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R u56 Z2033 56),(R Z6838 u64 64),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R Z2996 u124 124),(R Z7805 u52 52),(R Z2996 u124 124),(R Z2996 u124 124)⟩,Z4403⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4514 u100 100),Z35,Z35⟩,⟨Z1213,(R Z5403 u84 84),Z1213,Z1213⟩,⟨(R u45 Z2084 45),(R Z6871 u52 52),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7845 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z367 16),Z4749,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1395,Z5535,Z1395,Z1395⟩,⟨Z2251,(R Z7256 u64 64),Z2251,Z2251⟩,Z3539⟩,⟨⟨(R u75 Z595 75),Z4871,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u93 Z1535 93),(R Z5665 u100 100),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7620 u52 52),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3764⟩,⟨⟨(R u93 Z1076 93),Z5007,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R Z6231 u64 64),Z1924,Z1924⟩,⟨Z2778,Z7730,Z2778,Z2778⟩,(R Z4083 u100 100)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4556 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1251 u120 120),Z5436,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2161,Z6979,Z2161,Z2161⟩,(R Z3206 u125 125)⟩,⟨⟨Z395,Z4802,Z395,Z395⟩,⟨Z1424,(R Z5560 u103 103),Z1424,Z1424⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7291 u64 64),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3614⟩,⟨⟨(R u16 (R u14 Z793 14) 16),(R Z4941 u84 84),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R (R Z1656 u80 80) u95 95),Z5696,(R (R Z1656 u80 80) u95 95),(R (R Z1656 u80 80) u95 95)⟩,⟨(R u113 Z2518 113),(R Z7651 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3866⟩,⟨⟨Z1122,(R Z5034 u103 103),Z1122,Z1122⟩,⟨Z1961,Z6756,Z1961,Z1961⟩,⟨(R u56 Z2850 56),(R Z7754 u52 52),(R u56 Z2850 56),(R u56 Z2850 56)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4604,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,Z5462,Z1327,Z1327⟩,⟨Z2183,Z7011,Z2183,Z2183⟩,Z3333⟩,⟨⟨Z489,Z4826,Z489,Z489⟩,⟨(R Z1462 u124 124),(R Z5598 u100 100),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2322 109),(R Z7521 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3674⟩,⟨⟨Z926,Z4964,Z926,Z926⟩,⟨Z1757,(R Z5730 u103 103),Z1757,Z1757⟩,⟨(R u49 Z2591 49),(R Z7675 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3992⟩,⟨⟨Z1144,(R Z5335 u84 84),Z1144,Z1144⟩,⟨Z1982,Z6820,Z1982,Z1982⟩,⟨(R u60 Z2962 60),(R Z7782 u52 52),(R u60 Z2962 60),(R u60 Z2962 60)⟩,Z4336⟩⟩,⟨⟨⟨Z292,Z4687,Z292,Z292⟩,⟨Z1354,Z5512,Z1354,Z1354⟩,⟨(R u75 Z2219 75),(R Z7221 u52 52),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3454⟩,⟨⟨(R u75 Z548 75),Z4847,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1500,(R Z5627 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2360 109),Z7575,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3719⟩,⟨⟨(R (R Z986 u67 67) u84 84),Z4984,(R (R Z986 u67 67) u84 84),(R (R Z986 u67 67) u84 84)⟩,⟨Z1820,(R Z5791 u103 103),Z1820,Z1820⟩,⟨(R u113 Z2708 113),Z7703,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4028⟩,⟨⟨(R u71 Z1184 71),(R (R Z5365 u84 84) u103 103),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2037,(R Z6847 u64 64),Z2037,Z2037⟩,⟨(R u60 Z3009 60),Z7809,(R u60 Z3009 60),(R u60 Z3009 60)⟩,Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4444,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1202,(R (R Z5375 u84 84) u100 100),Z1202,Z1202⟩,⟨(R u56 Z2046 56),(R Z6857 u52 52),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u127 Z3044 127),(R Z7820 u52 52),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z298 u78 78),Z4736,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1359,Z5519,Z1359,Z1359⟩,⟨(R u75 Z2231 75),(R Z7237 u64 64),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3489⟩,⟨⟨Z565,Z4853,Z565,Z565⟩,⟨(R u29 Z1505 29),Z5641,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2384 45),(R Z7582 u52 52),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3737⟩,⟨⟨Z994,(R Z4992 u100 100),Z994,Z994⟩,⟨Z1829,Z5805,Z1829,Z1829⟩,⟨(R u113 Z2726 113),(R Z7712 u52 52),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4043⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4524 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1218,(R Z5421 u100 100),Z1218,Z1218⟩,⟨Z2133,(R Z6911 u52 52),Z2133,Z2133⟩,(R Z3180 u64 64)⟩,⟨⟨Z372,(R Z4788 u84 84),Z372,Z372⟩,⟨(R Z1408 u95 95),(R (R Z5543 u100 100) u103 103),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2257,(R Z7266 u52 52),Z2257,Z2257⟩,Z3566⟩,⟨⟨Z606,(R Z4881 u103 103),Z606,Z606⟩,⟨Z1606,Z5674,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z7636,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3829⟩,⟨⟨Z1095,(R Z5015 u100 100),Z1095,Z1095⟩,⟨Z1945,(R Z6651 u64 64),Z1945,Z1945⟩,⟨(R Z2783 u120 120),Z7738,(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R Z4092 u103 103)⟩⟩,⟨⟨⟨Z161,(R Z4567 u100 100),Z161,Z161⟩,⟨(R u93 Z1281 93),(R Z5444 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,Z6987,Z2170,Z2170⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨(R u65 Z440 65),Z4807,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1429 60),Z5570,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2299 45),Z7498,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4947 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5711 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2532 49),Z7656,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3876⟩,⟨⟨Z1131,Z5045,Z1131,Z1131⟩,⟨Z1967,(R Z6800 u52 52),Z1967,Z1967⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R Z7770 u52 52),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩,(R Z4270 u84 84)⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4631 u103 103),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1337,(R Z5482 u103 103),Z1337,Z1337⟩,⟨Z2188,Z7020,Z2188,Z2188⟩,Z3351⟩,⟨⟨Z505,Z4831,Z505,Z505⟩,⟨(R u29 Z1469 29),(R Z5610 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),(R Z7552 u52 52),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3682⟩,⟨⟨(R Z932 u84 84),Z4970,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1762 u100 100),Z5741,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2612 113),Z7688,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4007⟩,⟨⟨Z1161,(R Z5345 u84 84),Z1161,Z1161⟩,⟨(R Z2000 u7 7),Z6827,(R Z2000 u7 7),(R Z2000 u7 7)⟩,⟨Z2989,(R Z7795 u64 64),Z2989,Z2989⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1206,(R Z5385 u84 84),Z1206,Z1206⟩,⟨Z2071,(R Z6863 u52 52),Z2071,Z2071⟩,⟨(R u60 Z3062 60),(R Z7831 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),Z4740,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,⟨(R Z1383 u11 11),(R Z5524 u103 103),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2243,Z7243,Z2243,Z2243⟩,Z3527⟩,⟨⟨Z579,(R Z4861 u100 100),Z579,Z579⟩,⟨(R u29 Z1509 29),(R Z5655 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2456 u64 64),Z7586,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3756⟩,⟨⟨Z1001,Z4997,Z1001,Z1001⟩,⟨(R Z1839 u52 52),(R Z5823 u103 103),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u56 Z2749 56),(R Z7719 u52 52),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z4066⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4532,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1229,Z5425,Z1229,Z1229⟩,⟨Z2151,(R Z6953 u52 52),Z2151,Z2151⟩,Z3195⟩,⟨⟨(R u71 Z382 71),(R Z4792 u84 84),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1416,(R Z5549 u100 100),Z1416,Z1416⟩,⟨(R u60 Z2262 60),Z7276,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3575⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4889,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨Z1643,(R Z5681 u103 103),Z1643,Z1643⟩,⟨(R u113 Z2511 113),Z7641,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3854⟩,⟨⟨Z1114,Z5022,Z1114,Z1114⟩,⟨Z1950,(R Z6725 u52 52),Z1950,Z1950⟩,⟨Z2787,Z7743,Z2787,Z2787⟩,Z4098⟩⟩,⟨⟨⟨Z178,(R Z4583 u100 100),Z178,Z178⟩,⟨(R u93 Z1293 93),Z5452,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2175,(R Z7000 u64 64),Z2175,Z2175⟩,(R u127 Z3293 127)⟩,⟨⟨(R u65 Z452 65),Z4814,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1433 60),Z5587,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2304 45),(R Z7506 u52 52),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3652⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4955,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5718,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7661 u52 52),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3881⟩,⟨⟨Z1135,(R (R Z5317 u84 84) u100 100),Z1135,Z1135⟩,⟨Z1971,Z6810,Z1971,Z1971⟩,⟨(R u113 Z2928 113),(R Z7775 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4295 u84 84)⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4655,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1344,Z5489,Z1344,Z1344⟩,⟨(R Z2211 u11 11),(R Z7030 u64 64),(R Z2211 u11 11),(R Z2211 u11 11)⟩,Z3375⟩,⟨⟨Z509,Z4838,Z509,Z509⟩,⟨(R u29 Z1477 29),(R Z5617 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7560 u64 64),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3688⟩,⟨⟨Z941,Z4974,Z941,Z941⟩,⟨Z1788,(R Z5756 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2616 113),Z7695,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4015⟩,⟨⟨(R Z1172 u7 7),(R Z5352 u84 84),(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z2030,(R Z6833 u52 52),Z2030,Z2030⟩,⟨(R Z2993 u124 124),Z7800,(R Z2993 u124 124),(R Z2993 u124 124)⟩,Z4387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4495,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u56 Z1210 56),(R (R Z5395 u84 84) u103 103),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6867,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7836 u52 52) u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z364 16),Z4744,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u75 Z1389 75),(R Z5532 u100 100),(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2247,Z7248,Z2247,Z2247⟩,Z3534⟩,⟨⟨(R Z589 u11 11),(R Z4868 u103 103),(R Z589 u11 11),(R Z589 u11 11)⟩,⟨(R u93 Z1530 93),Z5661,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2478,(R Z7606 u52 52),Z2478,Z2478⟩,Z3761⟩,⟨⟨Z1042,(R Z5004 u103 103),Z1042,Z1042⟩,⟨(R u109 Z1905 109),Z5841,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2769,Z7723,Z2769,Z2769⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4546,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1248 u84 84),(R Z5433 u100 100),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2158,Z6973,Z2158,Z2158⟩,Z3199⟩,⟨⟨(R u71 Z389 71),Z4799,(R u71 Z389 71),(R u71 Z389 71)⟩,⟨(R u60 Z1420 60),Z5554,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2281,(R Z7281 u52 52),Z2281,Z2281⟩,Z3589⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R Z4938 u84 84),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R (R Z1653 u80 80) u95 95),Z5688,(R (R Z1653 u80 80) u95 95),(R (R Z1653 u80 80) u95 95)⟩,⟨(R u113 Z2515 113),(R Z7646 u52 52),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3861⟩,⟨⟨Z1119,(R Z5029 u103 103),Z1119,Z1119⟩,⟨Z1956,Z6753,Z1956,Z1956⟩,⟨(R (R Z2836 u103 103) u120 120),Z7749,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,Z4103⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z4595,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z1321,Z5457,Z1321,Z1321⟩,⟨Z2179,Z7004,Z2179,Z2179⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨Z475,Z4819,Z475,Z475⟩,⟨Z1451,Z5592,Z1451,Z1451⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7516 u52 52),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3658⟩,⟨⟨Z904,Z4959,Z904,Z904⟩,⟨Z1737,(R Z5725 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z7671,(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3986 u84 84)⟩,⟨⟨Z1141,(R Z5325 u84 84),Z1141,Z1141⟩,⟨Z1975,Z6815,Z1975,Z1975⟩,⟨Z2946,Z7779,Z2946,Z2946⟩,Z4318⟩⟩,⟨⟨⟨Z285,Z4668,Z285,Z285⟩,⟨Z1350,Z5509,Z1350,Z1350⟩,⟨(R Z2215 u11 11),Z7211,(R Z2215 u11 11),(R Z2215 u11 11)⟩,Z3437⟩,⟨⟨(R u75 Z542 75),Z4842,(R u75 Z542 75),(R u75 Z542 75)⟩,⟨(R u93 Z1486 93),Z5623,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),Z7571,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3715⟩,⟨⟨(R (R Z983 u67 67) u84 84),(R Z4981 u100 100),(R (R Z983 u67 67) u84 84),(R (R Z983 u67 67) u84 84)⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5774 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R (R Z2678 u84 84) u100 100) u124 124),Z7700,(R (R (R Z2678 u84 84) u100 100) u124 124),(R (R (R Z2678 u84 84) u100 100) u124 124)⟩,Z4024⟩,⟨⟨Z1178,(R Z5361 u84 84),Z1178,Z1178⟩,⟨Z2034,Z6839,Z2034,Z2034⟩,⟨Z2997,(R Z7806 u52 52),Z2997,Z2997⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4515 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 Z1214 56),(R Z5406 u84 84),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u109 Z2110 109),(R (R Z6873 u52 52) u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7847 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u16 Z368 16),(R Z4784 u84 84),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u75 Z1396 75),Z5536,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u60 Z2252 60),Z7257,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3540⟩,⟨⟨(R u75 Z599 75),Z4874,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R Z1552 u78 78),(R Z5666 u100 100),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R Z2485 u80 80) u111 111),(R (R Z7622 u52 52) u64 64),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3773⟩,⟨⟨(R u93 Z1077 93),Z5010,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z6387,Z1936,Z1936⟩,⟨Z2779,Z7733,Z2779,Z2779⟩,(R Z4084 u100 100)⟩⟩,⟨⟨⟨Z141,(R (R Z4559 u100 100) u103 103),Z141,Z141⟩,⟨(R (R Z1252 u84 84) u120 120),Z5437,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2162,Z6980,Z2162,Z2162⟩,(R Z3207 u125 125)⟩,⟨⟨Z398,(R Z4803 u100 100),Z398,Z398⟩,⟨Z1425,(R Z5561 u103 103),Z1425,Z1425⟩,⟨(R (R Z2293 u100 100) u124 124),Z7490,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3615⟩,⟨⟨(R u16 Z795 16),(R (R Z4942 u84 84) u100 100),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z1657 u80 80) u95 95),Z5700,(R (R Z1657 u80 80) u95 95),(R (R Z1657 u80 80) u95 95)⟩,⟨(R u113 Z2519 113),Z7652,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3868⟩,⟨⟨Z1124,Z5036,Z1124,Z1124⟩,⟨Z1962,Z6757,Z1962,Z1962⟩,⟨(R u56 Z2856 56),(R Z7755 u52 52),(R u56 Z2856 56),(R u56 Z2856 56)⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4615,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1328,(R Z5467 u100 100),Z1328,Z1328⟩,⟨Z2184,(R Z7015 u64 64),Z2184,Z2184⟩,Z3335⟩,⟨⟨Z495,Z4827,Z495,Z495⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5600 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R Z7525 u52 52),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125)⟩,Z3675⟩,⟨⟨Z928,Z4966,Z928,Z928⟩,⟨Z1758,Z5732,Z1758,Z1758⟩,⟨(R u113 Z2602 113),(R (R Z7677 u52 52) u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3998⟩,⟨⟨Z1145,(R Z5340 u84 84),Z1145,Z1145⟩,⟨Z1983,Z6821,Z1983,Z1983⟩,⟨Z2965,(R Z7783 u52 52),Z2965,Z2965⟩,(R Z4339 u103 103)⟩⟩,⟨⟨⟨(R Z294 u78 78),Z4702,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1355,(R Z5513 u103 103),Z1355,Z1355⟩,⟨Z2223,Z7227,Z2223,Z2223⟩,Z3455⟩,⟨⟨(R u79 (R u75 Z550 75) 79),(R Z4849 u100 100),(R u79 (R u75 Z550 75) 79),(R u79 (R u75 Z550 75) 79)⟩,⟨(R u29 Z1501 29),(R Z5630 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2361 109),Z7576,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3721⟩,⟨⟨(R Z988 u67 67),Z4985,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1822,Z5796,Z1822,Z1822⟩,⟨(R u113 Z2713 113),Z7705,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4030⟩,⟨⟨(R u71 Z1190 71),(R Z5366 u84 84),(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨(R u56 Z2038 56),Z6848,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u127 Z3037 127),(R Z7811 u64 64),(R u127 Z3037 127),(R u127 Z3037 127)⟩,(R Z4432 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4447,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1203,(R (R Z5376 u84 84) u100 100),Z1203,Z1203⟩,⟨(R u56 Z2047 56),Z6858,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3049 u124 124),(R Z7821 u52 52),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z299 u78 78),Z4737,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1360,Z5521,Z1360,Z1360⟩,⟨(R u75 Z2235 75),Z7238,(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3491⟩,⟨⟨(R u16 Z576 16),Z4854,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5645,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2393 45),Z7583,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3738⟩,⟨⟨Z995,Z4993,Z995,Z995⟩,⟨Z1831,Z5809,Z1831,Z1831⟩,⟨(R Z2731 u125 125),Z7715,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4527,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 Z1219 56),Z5422,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2136,Z6912,Z2136,Z2136⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z373 16),(R (R Z4789 u84 84) u100 100),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1413,(R Z5544 u100 100),Z1413,Z1413⟩,⟨(R u60 Z2258 60),Z7267,(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3570⟩,⟨⟨Z611,Z4883,Z611,Z611⟩,⟨(R u16 Z1612 16),Z5675,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2508 113),(R Z7637 u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3830⟩,⟨⟨Z1107,(R Z5016 u100 100),Z1107,Z1107⟩,⟨Z1946,Z6719,Z1946,Z1946⟩,⟨(R Z2784 u120 120),(R Z7740 u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z4094⟩⟩,⟨⟨⟨Z162,(R Z4568 u100 100),Z162,Z162⟩,⟨(R u93 Z1286 93),Z5447,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,Z6994,Z2171,Z2171⟩,(R u127 (R (R (R Z3260 u95 95) u111 111) u125 125) 127)⟩,⟨⟨(R u65 Z441 65),Z4808,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1430,Z5572,Z1430,Z1430⟩,⟨(R u45 Z2300 45),(R Z7500 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4950 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5712 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2549 113),Z7658,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3877⟩,⟨⟨Z1132,Z5049,Z1132,Z1132⟩,⟨Z1968,Z6801,Z1968,Z1968⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),Z7771,(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩,(R (R Z4276 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u14 Z262 14),(R Z4632 u103 103),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1341,(R Z5483 u103 103),Z1341,Z1341⟩,⟨Z2189,(R Z7022 u52 52),Z2189,Z2189⟩,Z3352⟩,⟨⟨(R Z506 u78 78),Z4832,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u29 Z1470 29),(R Z5611 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7554 u52 52),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3683⟩,⟨⟨(R Z933 u84 84),(R Z4971 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1763,Z5745,Z1763,Z1763⟩,⟨(R u113 Z2613 113),Z7689,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4008⟩,⟨⟨(R Z1169 u7 7),(R Z5346 u84 84),(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R Z2001 u7 7),(R Z6828 u64 64),(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨Z2990,(R Z7797 u52 52),Z2990,Z2990⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4470,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1207,(R Z5388 u84 84),Z1207,Z1207⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6864,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u60 Z3068 60),(R Z7833 u52 52),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),(R Z4741 u100 100),(R u79 (R u71 Z340 71) 79),(R u79 (R u71 Z340 71) 79)⟩,⟨(R Z1384 u11 11),Z5526,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨Z2244,Z7244,Z2244,Z2244⟩,Z3528⟩,⟨⟨(R u16 Z582 16),(R Z4862 u100 100),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5656,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2472,(R Z7587 u64 64),Z2472,Z2472⟩,Z3758⟩,⟨⟨Z1003,Z5000,Z1003,Z1003⟩,⟨(R Z1843 u52 52),(R Z5826 u103 103),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u56 Z2750 56),(R Z7720 u52 52),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4534,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1230,Z5426,Z1230,Z1230⟩,⟨Z2152,(R Z6965 u52 52),Z2152,Z2152⟩,Z3196⟩,⟨⟨(R u71 Z383 71),(R Z4793 u84 84),(R u71 Z383 71),(R u71 Z383 71)⟩,⟨(R u60 Z1417 60),(R Z5551 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2269,(R Z7278 u52 52),Z2269,Z2269⟩,Z3577⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4892,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1645,(R Z5682 u103 103),Z1645,Z1645⟩,⟨(R u113 Z2512 113),(R Z7642 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3858⟩,⟨⟨Z1116,Z5023,Z1116,Z1116⟩,⟨Z1951,Z6726,Z1951,Z1951⟩,⟨(R u56 Z2797 56),Z7745,(R u56 Z2797 56),(R u56 Z2797 56)⟩,Z4099⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),(R Z4584 u100 100),(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1304,(R Z5454 u100 100),Z1304,Z1304⟩,⟨Z2176,Z7001,Z2176,Z2176⟩,(R u127 Z3294 127)⟩,⟨⟨Z459,Z4815,Z459,Z459⟩,⟨Z1440,(R Z5588 u100 100),Z1440,Z1440⟩,⟨(R u45 Z2306 45),Z7509,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3653⟩,⟨⟨Z883,(R Z4956 u100 100),Z883,Z883⟩,⟨Z1712,Z5719,Z1712,Z1712⟩,⟨(R u113 Z2553 113),Z7665,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3974⟩,⟨⟨Z1136,(R Z5318 u84 84),Z1136,Z1136⟩,⟨Z1972,Z6811,Z1972,Z1972⟩,⟨(R u113 Z2933 113),(R Z7776 u52 52),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4296 u84 84)⟩⟩,⟨⟨⟨Z270,Z4656,Z270,Z270⟩,⟨Z1347,Z5494,Z1347,Z1347⟩,⟨(R Z2212 u11 11),Z7034,(R Z2212 u11 11),(R Z2212 u11 11)⟩,Z3393⟩,⟨⟨(R Z510 u78 78),(R Z4839 u100 100),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1481 29),Z5618,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2337 45),(R Z7565 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3707⟩,⟨⟨Z953,Z4977,Z953,Z953⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z5763 u100 100) u103 103),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2617 113),Z7697,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4016⟩,⟨⟨(R Z1173 u7 7),(R (R Z5353 u84 84) u100 100),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨Z2031,Z6834,Z2031,Z2031⟩,⟨(R Z2994 u124 124),(R Z7803 u52 52),(R Z2994 u124 124),(R Z2994 u124 124)⟩,(R Z4391 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4496,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u56 Z1211 56),(R Z5398 u84 84),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z6869 u52 52),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R Z7839 u52 52) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64),(R (R u60 (R Z3077 u52 52) 60) u64 64)⟩⟩,⟨⟨Z365,Z4745,Z365,Z365⟩,⟨Z1390,Z5533,Z1390,Z1390⟩,⟨(R u60 Z2248 60),Z7249,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3536⟩,⟨⟨(R u75 Z593 75),Z4869,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u93 Z1531 93),(R Z5663 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u111 111),(R Z7612 u52 52),(R Z2482 u111 111),(R Z2482 u111 111)⟩,Z3762⟩,⟨⟨(R u29 Z1044 29),Z5005,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),Z5845,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2770,Z7724,Z2770,Z2770⟩,Z4080⟩⟩,⟨⟨⟨Z87,Z4547,Z87,Z87⟩,⟨(R (R Z1249 u84 84) u120 120),Z5434,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2159,Z6974,Z2159,Z2159⟩,Z3202⟩,⟨⟨Z391,Z4800,Z391,Z391⟩,⟨(R u60 Z1422 60),Z5557,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R Z2289 u100 100) u124 124),(R (R Z7282 u52 52) u64 64),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3591⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R Z4939 u84 84),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R Z1654 u95 95),Z5691,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u113 Z2516 113),Z7647,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3863⟩,⟨⟨Z1120,(R Z5030 u103 103),Z1120,Z1120⟩,⟨Z1957,Z6754,Z1957,Z1957⟩,⟨(R u56 Z2843 56),Z7751,(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z4104⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z4596,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨Z1322,Z5458,Z1322,Z1322⟩,⟨Z2180,Z7009,Z2180,Z2180⟩,Z3325⟩,⟨⟨(R u14 Z478 14),Z4820,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1460 u84 84),Z5593,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2314 109),Z7517,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3671⟩,⟨⟨Z906,Z4960,Z906,Z906⟩,⟨Z1755,(R Z5726 u103 103),Z1755,Z1755⟩,⟨(R u113 Z2557 113),(R Z7673 u52 52),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3990⟩,⟨⟨Z1142,(R Z5329 u84 84),Z1142,Z1142⟩,⟨Z1976,(R Z6817 u64 64),Z1976,Z1976⟩,⟨(R u60 Z2958 60),Z7780,(R u60 Z2958 60),(R u60 Z2958 60)⟩,Z4326⟩⟩,⟨⟨⟨Z286,Z4675,Z286,Z286⟩,⟨Z1352,Z5510,Z1352,Z1352⟩,⟨Z2217,Z7216,Z2217,Z2217⟩,Z3451⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z4843,(R u79 (R u75 Z544 75) 79),(R u79 (R u75 Z544 75) 79)⟩,⟨(R u93 Z1493 93),(R Z5625 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R Z7572 u52 52),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3716⟩,⟨⟨(R Z984 u84 84),Z4982,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5777 u100 100),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),Z7701,(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2679 u84 84) u100 100) u120 120) u124 124)⟩,Z4026⟩,⟨⟨(R u71 Z1180 71),(R (R Z5363 u84 84) u100 100),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2035,(R Z6842 u52 52),Z2035,Z2035⟩,⟨(R Z2998 u124 124),(R (R Z7807 u52 52) u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩,Z4415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4516 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1215,(R Z5410 u84 84),Z1215,Z1215⟩,⟨(R u109 Z2115 109),(R Z6877 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7852 u64 64),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z369,(R Z4785 u84 84),Z369,Z369⟩,⟨(R u75 Z1400 75),Z5537,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2253,(R Z7259 u52 52),Z2253,Z2253⟩,Z3542⟩,⟨⟨(R u75 Z600 75),(R Z4876 u103 103),(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u29 Z1554 29),(R Z5667 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z7626 u64 64),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3826⟩,⟨⟨(R u93 Z1082 93),(R Z5012 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z6403,Z1937,Z1937⟩,⟨Z2780,Z7734,Z2780,Z2780⟩,Z4088⟩⟩,⟨⟨⟨Z158,(R (R Z4560 u100 100) u103 103),Z158,Z158⟩,⟨(R (R Z1253 u84 84) u120 120),Z5438,(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2164,(R Z6981 u64 64),Z2164,Z2164⟩,(R Z3208 u125 125)⟩,⟨⟨(R Z405 u80 80),Z4804,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u60 Z1426 60),(R Z5564 u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7494,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3616⟩,⟨⟨(R u16 Z797 16),(R (R Z4944 u84 84) u103 103),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5708 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z7653,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3873⟩,⟨⟨Z1125,Z5037,Z1125,Z1125⟩,⟨Z1963,(R Z6758 u52 52),Z1963,Z1963⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R Z7758 u52 52) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4616,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1329,(R Z5468 u100 100),Z1329,Z1329⟩,⟨Z2185,(R Z7016 u52 52),Z2185,Z2185⟩,Z3337⟩,⟨⟨Z499,(R Z4828 u100 100),Z499,Z499⟩,⟨(R (R Z1464 u84 84) u124 124),Z5602,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2329,(R Z7533 u52 52),Z2329,Z2329⟩,Z3677⟩,⟨⟨Z929,Z4967,Z929,Z929⟩,⟨(R Z1759 u100 100),Z5733,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2603 113),Z7679,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z4002⟩,⟨⟨Z1146,(R Z5341 u84 84),Z1146,Z1146⟩,⟨Z1989,Z6822,Z1989,Z1989⟩,⟨Z2978,(R Z7784 u52 52),Z2978,Z2978⟩,Z4344⟩⟩,⟨⟨⟨(R Z295 u78 78),Z4703,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1356,Z5514,Z1356,Z1356⟩,⟨(R u75 Z2224 75),Z7229,(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3456⟩,⟨⟨(R u79 (R u75 Z551 75) 79),Z4850,(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,⟨(R u29 Z1502 29),Z5632,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),(R Z7577 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3722⟩,⟨⟨Z990,Z4986,Z990,Z990⟩,⟨Z1823,Z5797,Z1823,Z1823⟩,⟨(R u113 Z2714 113),(R Z7706 u52 52),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4031⟩,⟨⟨(R u71 Z1193 71),(R Z5367 u84 84),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u56 Z2040 56),(R Z6850 u52 52),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u127 Z3038 127),(R Z7816 u64 64),(R u127 Z3038 127),(R u127 Z3038 127)⟩,(R Z4439 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4451,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1204,(R (R Z5377 u84 84) u100 100),Z1204,Z1204⟩,⟨(R u56 Z2049 56),Z6861,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u60 Z3055 60),(R (R Z7822 u52 52) u64 64),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),Z4738,(R u79 (R u71 Z328 71) 79),(R u79 (R u71 Z328 71) 79)⟩,⟨Z1369,(R Z5522 u100 100),Z1369,Z1369⟩,⟨(R Z2236 u111 111),Z7241,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3495⟩,⟨⟨(R u16 Z577 16),Z4857,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1507 29),(R Z5653 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z7584,Z2435,Z2435⟩,Z3739⟩,⟨⟨Z997,(R Z4994 u103 103),Z997,Z997⟩,⟨Z1833,(R Z5817 u103 103),Z1833,Z1833⟩,⟨Z2734,Z7716,Z2734,Z2734⟩,Z4062⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4528,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u56 Z1220 56),(R Z5423 u103 103),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2144,(R Z6916 u64 64),Z2144,Z2144⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z376 u7 7),(R Z4790 u84 84),(R Z376 u7 7),(R Z376 u7 7)⟩,⟨Z1414,(R Z5545 u100 100),Z1414,Z1414⟩,⟨(R u60 Z2259 60),(R Z7271 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3572⟩,⟨⟨(R Z617 u80 80),Z4884,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u16 Z1623 16),Z5678,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2509 113),Z7638,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3831⟩,⟨⟨Z1108,(R Z5019 u100 100),Z1108,Z1108⟩,⟨Z1947,Z6720,Z1947,Z1947⟩,⟨Z2785,Z7741,Z2785,Z2785⟩,Z4095⟩⟩,⟨⟨⟨Z164,(R Z4571 u100 100),Z164,Z164⟩,⟨(R u93 Z1287 93),Z5448,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2173,(R Z6995 u52 52),Z2173,Z2173⟩,(R u127 (R (R (R Z3261 u95 95) u111 111) u125 125) 127)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4811,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u60 Z1431 60),Z5575,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2302 45),Z7501,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4952,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5715 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2550 113),(R Z7659 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3878⟩,⟨⟨Z1133,(R Z5313 u84 84),Z1133,Z1133⟩,⟨Z1969,Z6803,Z1969,Z1969⟩,⟨(R u113 Z2921 113),Z7772,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R (R Z4282 u84 84) u103 103)⟩⟩,⟨⟨⟨Z263,(R Z4643 u103 103),Z263,Z263⟩,⟨Z1342,(R Z5486 u103 103),Z1342,Z1342⟩,⟨Z2191,(R (R Z7026 u52 52) u64 64),Z2191,Z2191⟩,Z3353⟩,⟨⟨(R Z507 u78 78),Z4833,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u29 Z1473 29),(R Z5612 u100 100),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R (R Z7556 u52 52) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3684⟩,⟨⟨Z934,Z4972,Z934,Z934⟩,⟨Z1770,(R (R Z5753 u100 100) u103 103),Z1770,Z1770⟩,⟨(R u113 Z2614 113),Z7690,(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4011 u100 100)⟩,⟨⟨Z1170,(R Z5347 u84 84),Z1170,Z1170⟩,⟨(R Z2002 u7 7),Z6831,(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨Z2991,Z7798,Z2991,Z2991⟩,Z4378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4483 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u56 Z1208 56),(R (R Z5390 u84 84) u103 103),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6865,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R (R u60 (R Z3073 u52 52) 60) u64 64),(R Z7834 u52 52),(R (R u60 (R Z3073 u52 52) 60) u64 64),(R (R u60 (R Z3073 u52 52) 60) u64 64)⟩⟩,⟨⟨(R (R u71 (R Z349 u67 67) 71) u103 103),Z4742,(R (R u71 (R Z349 u67 67) 71) u103 103),(R (R u71 (R Z349 u67 67) 71) u103 103)⟩,⟨(R Z1385 u11 11),Z5527,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u60 Z2245 60),Z7245,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3531⟩,⟨⟨(R u16 Z583 16),(R Z4863 u100 100),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1527 93),Z5657,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,(R Z7591 u52 52),Z2473,Z2473⟩,Z3759⟩,⟨⟨Z1006,(R Z5002 u100 100),Z1006,Z1006⟩,⟨Z1871,(R Z5830 u103 103),Z1871,Z1871⟩,⟨Z2754,(R Z7721 u52 52),Z2754,Z2754⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4535,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1235,Z5429,Z1235,Z1235⟩,⟨Z2156,Z6971,Z2156,Z2156⟩,Z3197⟩,⟨⟨(R u71 Z385 71),(R Z4794 u84 84),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1418,Z5552,Z1418,Z1418⟩,⟨Z2272,(R Z7279 u52 52),Z2272,Z2272⟩,Z3578⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4896,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1647,(R Z5685 u103 103),Z1647,Z1647⟩,⟨(R u113 Z2513 113),Z7643,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3859⟩,⟨⟨Z1117,Z5024,Z1117,Z1117⟩,⟨Z1953,(R Z6730 u64 64),Z1953,Z1953⟩,⟨(R u127 Z2828 127),(R Z7747 u64 64),(R u127 Z2828 127),(R u127 Z2828 127)⟩,Z4100⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z4591 u103 103),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1307,Z5455,Z1307,Z1307⟩,⟨Z2177,Z7002,Z2177,Z2177⟩,(R u127 Z3300 127)⟩,⟨⟨(R u14 Z471 14),(R Z4816 u100 100),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1442,(R Z5590 u103 103),Z1442,Z1442⟩,⟨(R u45 Z2307 45),Z7510,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3654⟩,⟨⟨Z894,Z4957,Z894,Z894⟩,⟨Z1723,Z5720,Z1723,Z1723⟩,⟨(R u113 Z2554 113),(R Z7666 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3975⟩,⟨⟨Z1137,(R Z5321 u84 84),Z1137,Z1137⟩,⟨Z1973,(R Z6812 u52 52),Z1973,Z1973⟩,⟨(R u113 Z2934 113),Z7777,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4306 u84 84)⟩⟩,⟨⟨⟨Z276,Z4666,Z276,Z276⟩,⟨Z1348,Z5497,Z1348,Z1348⟩,⟨(R Z2213 u11 11),Z7203,(R Z2213 u11 11),(R Z2213 u11 11)⟩,Z3395⟩,⟨⟨(R Z511 u78 78),Z4840,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5619,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z7567,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3708⟩,⟨⟨Z954,Z4979,Z954,Z954⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5769 u100 100),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7698,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,(R Z4019 u103 103)⟩,⟨⟨Z1175,(R (R Z5355 u84 84) u103 103),Z1175,Z1175⟩,⟨Z2032,Z6837,Z2032,Z2032⟩,⟨(R Z2995 u124 124),(R Z7804 u52 52),(R Z2995 u124 124),(R Z2995 u124 124)⟩,Z4402⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4507,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1212,(R Z5401 u84 84),Z1212,Z1212⟩,⟨Z2083,(R Z6870 u52 52),Z2083,Z2083⟩,⟨(R (R u60 (R Z3078 u52 52) 60) u64 64),(R Z7840 u52 52),(R (R u60 (R Z3078 u52 52) 60) u64 64),(R (R u60 (R Z3078 u52 52) 60) u64 64)⟩⟩,⟨⟨Z366,Z4746,Z366,Z366⟩,⟨(R u75 Z1394 75),(R Z5534 u103 103),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u60 Z2250 60),(R Z7251 u52 52),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3538⟩,⟨⟨(R u75 Z594 75),Z4870,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u93 Z1533 93),(R (R Z5664 u100 100) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7618 u52 52),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3763⟩,⟨⟨(R u93 Z1070 93),Z5006,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),Z5855,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2777,(R Z7726 u64 64),Z2777,Z2777⟩,(R Z4082 u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4555 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5435 u103 103),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2160,(R Z6976 u52 52),Z2160,Z2160⟩,(R Z3205 u125 125)⟩,⟨⟨Z392,Z4801,Z392,Z392⟩,⟨(R u60 Z1423 60),(R Z5559 u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R Z2291 u124 124),(R Z7286 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3594⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R Z4940 u84 84),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R (R Z1655 u80 80) u95 95),Z5693,(R (R Z1655 u80 80) u95 95),(R (R Z1655 u80 80) u95 95)⟩,⟨(R u113 Z2517 113),Z7650,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3864⟩,⟨⟨Z1121,(R Z5031 u103 103),Z1121,Z1121⟩,⟨Z1960,Z6755,Z1960,Z1960⟩,⟨(R u56 Z2844 56),(R Z7753 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4599,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1323,Z5459,Z1323,Z1323⟩,⟨Z2182,(R Z7010 u52 52),Z2182,Z2182⟩,Z3331⟩,⟨⟨Z488,Z4821,Z488,Z488⟩,⟨(R (R Z1461 u84 84) u124 124),Z5596,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),Z7519,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3672⟩,⟨⟨Z908,Z4961,Z908,Z908⟩,⟨Z1756,(R Z5727 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2558 113),(R Z7674 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3991⟩,⟨⟨Z1143,(R Z5334 u84 84),Z1143,Z1143⟩,⟨Z1978,Z6819,Z1978,Z1978⟩,⟨(R u60 Z2959 60),(R Z7781 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩,(R Z4332 u100 100)⟩⟩,⟨⟨⟨Z289,Z4676,Z289,Z289⟩,⟨Z1353,(R Z5511 u100 100),Z1353,Z1353⟩,⟨Z2218,Z7220,Z2218,Z2218⟩,Z3452⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z4844,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R Z5626 u103 103),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125)⟩,⟨(R u109 Z2358 109),Z7573,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3718⟩,⟨⟨(R (R Z985 u67 67) u84 84),(R Z4983 u103 103),(R (R Z985 u67 67) u84 84),(R (R Z985 u67 67) u84 84)⟩,⟨Z1819,(R Z5781 u100 100),Z1819,Z1819⟩,⟨(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),Z7702,(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2680 u84 84) u100 100) u120 120) u124 124)⟩,Z4027⟩,⟨⟨Z1181,(R Z5364 u84 84),Z1181,Z1181⟩,⟨(R u56 Z2036 56),Z6843,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2999,Z7808,Z2999,Z2999⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4519,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u56 Z1216 56),Z5419,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 Z2116 109),(R Z6882 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3158⟩,⟨⟨(R u16 Z370 16),(R Z4786 u84 84),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u75 Z1402 75),Z5540,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u60 Z2254 60),Z7260,(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3543⟩,⟨⟨(R u75 Z601 75),(R Z4877 u103 103),(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u29 Z1555 29),(R Z5670 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R Z7631 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3827⟩,⟨⟨(R u93 Z1083 93),(R (R Z5013 u100 100) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R Z6427 u52 52),Z1940,Z1940⟩,⟨(R Z2781 u120 120),(R Z7735 u52 52),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(R Z4090 u103 103)⟩⟩,⟨⟨⟨Z159,(R Z4563 u100 100),Z159,Z159⟩,⟨Z1254,Z5441,Z1254,Z1254⟩,⟨Z2165,Z6984,Z2165,Z2165⟩,(R Z3209 u125 125)⟩,⟨⟨(R (R Z429 u11 11) u13 13),(R Z4805 u103 103),(R (R Z429 u11 11) u13 13),(R (R Z429 u11 11) u13 13)⟩,⟨Z1427,Z5566,Z1427,Z1427⟩,⟨(R u45 Z2297 45),(R Z7495 u52 52),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3617⟩,⟨⟨(R u16 (R Z802 u15 15) 16),(R Z4945 u84 84),(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5709 u100 100) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7654 u52 52),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3874⟩,⟨⟨Z1127,Z5040,Z1127,Z1127⟩,⟨Z1964,Z6759,Z1964,Z1964⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),(R Z7762 u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩,(R Z4258 u84 84)⟩⟩,⟨⟨⟨Z247,(R Z4623 u103 103),Z247,Z247⟩,⟨Z1330,Z5475,Z1330,Z1330⟩,⟨Z2186,Z7017,Z2186,Z2186⟩,Z3339⟩,⟨⟨Z500,Z4829,Z500,Z500⟩,⟨(R (R Z1465 u84 84) u124 124),Z5603,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2330 45),(R Z7540 u52 52),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3679⟩,⟨⟨(R Z930 u84 84),Z4968,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1760 u100 100),Z5736,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2604 113),(R Z7681 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z4004⟩,⟨⟨Z1147,(R (R Z5342 u84 84) u100 100),Z1147,Z1147⟩,⟨Z1998,(R Z6823 u52 52),Z1998,Z1998⟩,⟨Z2979,(R Z7785 u52 52),Z2979,Z2979⟩,Z4351⟩⟩,⟨⟨⟨Z296,Z4704,Z296,Z296⟩,⟨Z1357,Z5515,Z1357,Z1357⟩,⟨(R u75 Z2225 75),(R Z7232 u52 52),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3458⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R Z4851 u103 103),(R u79 (R u75 Z557 75) 79),(R u79 (R u75 Z557 75) 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5633,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R Z2381 u78 78),Z7578,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3733⟩,⟨⟨Z991,Z4989,Z991,Z991⟩,⟨Z1825,Z5800,Z1825,Z1825⟩,⟨(R u113 Z2719 113),Z7710,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4032⟩,⟨⟨(R Z1196 u95 95),(R Z5368 u84 84),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u56 Z2042 56),Z6851,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u127 Z3042 127),(R Z7818 u52 52),(R u127 Z3042 127),(R u127 Z3042 127)⟩,Z4442⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28439 ok28439)
