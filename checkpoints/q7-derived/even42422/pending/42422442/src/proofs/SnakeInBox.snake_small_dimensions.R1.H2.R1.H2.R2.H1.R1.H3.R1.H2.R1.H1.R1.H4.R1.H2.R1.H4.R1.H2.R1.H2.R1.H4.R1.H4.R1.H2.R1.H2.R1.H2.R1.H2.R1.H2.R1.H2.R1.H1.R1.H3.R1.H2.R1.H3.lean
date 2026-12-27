import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s28921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 57349) (lf 57349)) (node (lf 104464276209806) (lf 8264843990133075312664) (lf 104464276209806) (lf 104464276209806)) (node (lf 499755) (lf 9932333076) (lf 499755) (lf 499755)) (node (lf 761939) (lf 8560118002699601379364) (lf 761939) (lf 761939))) (node (node (lf 9740061028098481635332) (lf 3473761) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104447402149) (lf 7895963154052764991516) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197728433) (lf 1153011673687425032) (lf 141300197728433) (lf 141300197728433)) (node (lf 7047258149) (lf 1062977067220303976) (lf 7047258149) (lf 7047258149))) (node (node (lf 14026907785) (lf 810733699330375708) (lf 14026907785) (lf 14026907785)) (node (lf 97318524510375) (lf 7896017198347805163550) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455614601) (lf 82473304375316) (lf 114912455614601) (lf 114912455614601)) (lf 130307833233580)) (node (node (lf 100615985488007) (lf 95668450983982) (lf 100615985488007) (lf 100615985488007)) (node (lf 1499191) (lf 6715425586424339398702) (lf 1499191) (lf 1499191)) (node (lf 14564352149) (lf 15973351534) (lf 14564352149) (lf 14564352149)) (lf 17249001663))) (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608610) (lf 8264898033328603856920) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1466523) (lf 15838961772) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 140749300875302) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160329) (lf 8264925057125391384604) (lf 128105521160329) (lf 128105521160329)) (node (lf 1613893) (lf 1107982274484158472) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 9076843020541638803512) (lf 7449944167) (lf 7449944167))) (node (node (lf 1220629) (lf 1008913529384468508) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 7084324435803647606824) (lf 11879702701) (lf 11879702701)) (node (lf 8560226109437932765320) (lf 130851950936086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 202317522370664)) (node (node (lf 48932092846103) (lf 1008905283517022260) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802102669463) (lf 1008901980485681198) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269451923604) (lf 118760409858116) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 3293443))) (node (node (node (lf 13221568645) (lf 3195205) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 810731500911099928) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559197) (lf 936856485035114564) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401323098192) (lf 1062950678941237304) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 11610988683) (lf 878287699444989976) (lf 11610988683) (lf 11610988683)) (node (lf 8633859947400709554314) (lf 900805692481929244) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512007) (lf 1153035862943596552) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 8707800060372300988486) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537345173) (lf 107212987531294) (lf 10537345173) (lf 10537345173)) (node (lf 12148170899) (lf 8265006128515753967656) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 8707754997987748134934) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16443547829)) (node (node (lf 119309428007061) (lf 105558217064483) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362543159) (lf 864791189114060854) (lf 4362543159) (lf 4362543159)) (node (lf 135804250415303) (lf 135253889826896) (lf 135804250415303) (lf 135804250415303)) (lf 3244303))) (node (node (node (lf 2617434119) (lf 3178833) (lf 2617434119) (lf 2617434119)) (node (lf 1384489) (lf 6198817663272125448220) (lf 1384489) (lf 1384489)) (node (lf 12819292335) (lf 91268592222216) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1062958375522631750) (lf 1990885) (lf 1990885))) (node (node (lf 1171591) (lf 83567984533528) (lf 1171591) (lf 1171591)) (node (lf 130303739076749) (lf 7084324430306089467934) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874309) (lf 140749300662284) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235)) (node (node (lf 30238650327047) (lf 819749701120606252) (lf 30238650327047) (lf 30238650327047)) (node (lf 101716973740197) (lf 7896017206044386557996) (lf 101716973740197) (lf 101716973740197)) (node (lf 130855441318030) (lf 11812519974) (lf 130855441318030) (lf 130855441318030)) (lf 7986683961)) (node (node (lf 10478164998020038606860) (lf 123151745384483) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 101717107974313) (lf 1008916274136842312) (lf 101717107974313) (lf 101717107974313)) (node (lf 5973401625) (lf 135255903092846) (lf 5973401625) (lf 5973401625)) (lf 3408159)))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 6641539518842936737816) (lf 352291) (lf 352291)) (node (lf 516123) (lf 1044920335768289302) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 8707908128071660404772) (lf 1810643) (lf 1810643))) (node (node (lf 9740205152083657170950) (lf 3162467) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 101716168335497) (lf 6715389547731715719196) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231151800) (lf 8560036922513145774088) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564517) (lf 1071986465498316908) (lf 7852564517) (lf 7852564517))) (node (node (lf 114358739894408) (lf 864780749122306076) (lf 114358739894408) (lf 114358739894408)) (node (lf 131404458762415) (lf 819741998700740638) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311039013061) (lf 135249863294996) (lf 119311039013061) (lf 119311039013061)) (lf 7449927727)) (node (node (lf 6715326495144419672198) (lf 1008901984982138926) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633258023) (lf 7084369475098456277038) (lf 65424633258023) (lf 65424633258023)) (node (lf 16443482329) (lf 107764488110136) (lf 16443482329) (lf 16443482329)) (lf 140753999085758))) (node (node (node (lf 1409359877) (lf 3391803) (lf 1409359877) (lf 1409359877)) (node (lf 99517413531813) (lf 7084324427007554584600) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362575925) (lf 16510050422) (lf 4362575925) (lf 4362575925)) (node (lf 1810589) (lf 9076626837863919976486) (lf 1810589) (lf 1810589))) (node (node (lf 9597722763) (lf 3187075) (lf 9597722763) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 810733699934355484) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 11953940559313576148996) (lf 1153022668803866632) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449927719) (lf 1153052358839484472) (lf 7449927719) (lf 7449927719))) (node (node (lf 29139004497941) (lf 783715955963707422) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751766697) (lf 7379481348182792060968) (lf 106114751766697) (lf 106114751766697)) (node (lf 1663051) (lf 792724803948953622) (lf 1663051) (lf 1663051)) (lf 7852679219)) (node (node (lf 48932092846089) (lf 864791194952532022) (lf 48932092846089) (lf 48932092846089)) (node (lf 7010591510958326464662) (lf 8264961099116549947444) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254343) (lf 135253084520516) (lf 65426915254343) (lf 65426915254343)) (lf 3482023))) (node (node (node (lf 11074183301) (lf 3162439) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 7379517368183718068248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 864795044384964764) (lf 1044953871208480856) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345441489) (lf 891820490170613828) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 11611119757) (lf 774702703288090648) (lf 11611119757) (lf 11611119757)) (node (lf 11068532865973856059428) (lf 1008892084881031196) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1646665) (lf 1153049057083326472) (lf 1646665) (lf 1646665)) (node (lf 860233) (lf 1153051260267364422) (lf 860233) (lf 860233))) (node (node (lf 99516339626117) (lf 774711505823563816) (lf 99516339626117) (lf 99516339626117)) (node (lf 8929043885775664726162) (lf 963862685006004264) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027415695) (lf 8707836062781040951318) (lf 14027415695) (lf 14027415695)) (lf 7986667575)) (node (node (lf 972878684850667668) (lf 1008911880586788928) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542185) (lf 7896107283534492270646) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116066455) (lf 130856380121176) (lf 135804116066455) (lf 135804116066455)) (lf 3277077))) (node (node (node (lf 10134560903) (lf 3408215) (lf 10134560903) (lf 10134560903)) (node (lf 31338833174537) (lf 6715326497336932417564) (lf 31338833174537) (lf 31338833174537)) (node (lf 1564847) (lf 108860778528776) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 140750777352262) (lf 1990887) (lf 1990887))) (node (node (lf 10671480971) (lf 1008889885857701912) (lf 10671480971) (lf 10671480971)) (node (lf 8707709976289488486540) (lf 8264916051025648255006) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57729259970569) (lf 11812323342) (lf 57729259970569) (lf 57729259970569)) (lf 15772246187)) (node (node (lf 87421443301523) (lf 94563100811308) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859493557) (lf 819749695282135084) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223433) (lf 127554489745446) (lf 6510223433) (lf 6510223433)) (lf 7047159865)) (node (node (lf 990895282651873428) (lf 1008923975214694486) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 101717107875993) (lf 738675560167014408) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101272279) (lf 17181884534) (lf 15101272279) (lf 15101272279)) (lf 3178789)))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 711652309108768792) (lf 1400995) (lf 1400995)) (node (lf 1564861) (lf 12349300792) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 882802295128490022) (lf 1728667) (lf 1728667))) (node (node (lf 13490004103) (lf 3342691) (lf 13490004103) (lf 13490004103)) (node (lf 97318121808009) (lf 7895981168451274506268) (lf 97318121808009) (lf 97318121808009)) (node (lf 565315) (lf 882802293115224072) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 140753998577782) (lf 15638241477) (lf 15638241477))) (node (node (lf 114361021595784) (lf 89620667269148) (lf 114361021595784) (lf 114361021595784)) (node (lf 7010555477762724118670) (lf 7896071241543333707806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119310502109321) (lf 91269531746326) (lf 119310502109321) (lf 119310502109321)) (lf 1958119)) (node (node (lf 7896026205551489900678) (lf 864790095440904244) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 7379562416274619760686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443449493) (lf 127555697705016) (lf 16443449493) (lf 16443449493)) (lf 17248821441))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 6641611576436974796824) (lf 99517413499013) (lf 99517413499013)) (node (lf 4094074925) (lf 828752501791981604) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 8707800042780114944038) (lf 1843297) (lf 1843297))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3154485291) (lf 7379517370382741323804) (lf 3154485291) (lf 3154485291)) (node (lf 1026930679425286276) (lf 8560172030501967134728) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040927463) (lf 8560181070686570725444) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321931657363) (lf 819744752982736926) (lf 86321931657363) (lf 86321931657363)) (node (lf 864788446912544936) (lf 7379508369780556333096) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 44535388921869) (lf 1107982275423682582) (lf 44535388921869) (lf 44535388921869)) (lf 1108019665060905138)) (node (node (lf 10330573028832560971784) (lf 100066497495094) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651826838) (lf 8265006135112823734324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 127556637229126) (lf 65426780905495) (lf 65426780905495)) (lf 3211529))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (node (lf 96218610196615) (lf 864774696439644184) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592287) (lf 792710509358055432) (lf 4362592287) (lf 4362592287)) (node (lf 140752589652176) (lf 1062957276011003972) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 25840603750411) (lf 810731500307120152) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304007577771) (lf 7084306415907579953182) (lf 130304007577771) (lf 130304007577771)) (node (lf 40136939708425) (lf 107761535320076) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474212521) (lf 1153051260938453072) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 6641530511650192507012) (lf 864783498371137576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 29140480991253) (lf 6715398563727063498796) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040681671) (lf 11812503588) (lf 16040681671) (lf 16040681671)) (lf 16577781943)) (node (node (lf 237595) (lf 109964249628744) (lf 237595) (lf 237595)) (node (lf 3825639465) (lf 8265105215404137693238) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270018969750) (lf 129757942218856) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3408153))) (node (node (node (lf 11208351879) (lf 3359067) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999397) (lf 7895918118056491204636) (lf 57728185999397) (lf 57728185999397)) (node (lf 1441187619047702584) (lf 129751499767816) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925315) (lf 1071971072335528016) (lf 1925315) (lf 1925315))) (node (node (lf 11745353871) (lf 756694358065217564) (lf 11745353871) (lf 11745353871)) (node (lf 25841409253391) (lf 7379481342685233922078) (lf 25841409253391) (lf 25841409253391)) (node (lf 57730333745161) (lf 135249460641806) (lf 57730333745161) (lf 57730333745161)) (lf 893005)) (node (node (lf 100615985504407) (lf 1008900880973979692) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702859460773) (lf 7896071249239915102252) (lf 134702859460773) (lf 134702859460773)) (node (lf 1843409) (lf 17181229094) (lf 1843409) (lf 1843409)) (lf 1693418338057388088)) (node (node (lf 10551816850382935736334) (lf 6346382606463792283672) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288604825) (lf 10403020812) (lf 106115288604825) (lf 106115288604825)) (node (lf 123709622509721) (lf 8707610890496253411364) (lf 123709622509721) (lf 123709622509721)) (lf 3326245)))) (node (node (node (node (lf 1204363) (lf 3359031) (lf 1204363) (lf 1204363)) (node (lf 24741763391493) (lf 6641584554839210524696) (lf 24741763391493) (lf 24741763391493)) (node (lf 1564851) (lf 13959913552) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1044931881714122790) (lf 6510321741) (lf 6510321741))) (node (node (lf 13490004101) (lf 3482023) (lf 13490004101) (lf 13490004101)) (node (lf 128104447385737) (lf 7084333436405832597532) (lf 128104447385737) (lf 128104447385737)) (node (lf 1614019) (lf 1044931879700856840) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 8707800052675719594040) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161191059) (lf 963856087936163868) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715618958) (lf 8265042151815214858270) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 128107132035209) (lf 108861718052886) (lf 128107132035209) (lf 128107132035209)) (lf 7449976913)) (node (node (lf 31337759301653) (lf 98961147322420) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669491) (lf 900815588086579246) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854691524) (lf 135252279214136) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 3195139))) (node (node (node (lf 4630814725) (lf 3506497) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 783709903146827800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 499757) (lf 882806692436803640) (lf 499757) (lf 499757)) (node (lf 12986944728738600517712) (lf 1153055656166457382) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932933) (lf 3539325) (lf 42333143932933) (lf 42333143932933)) (node (lf 11611234443) (lf 7379562406379015110684) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 8560181037701221892104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 8560262135479863541828) (lf 16577847527) (lf 16577847527))) (node (node (lf 10537312403) (lf 900827138461597726) (lf 10537312403) (lf 10537312403)) (node (lf 7717953587) (lf 819747496258879528) (lf 7717953587) (lf 7717953587)) (node (lf 59928820162573) (lf 8560117995003019984918) (lf 59928820162573) (lf 59928820162573)) (lf 958565)) (node (node (lf 119307280507017) (lf 900825483422728227) (lf 119307280507017) (lf 119307280507017)) (node (lf 31339772813337) (lf 963869282075770932) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511405016791359471638) (lf 118761215164496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3244301))) (node (node (node (lf 4764803079) (lf 3391821) (lf 4764803079) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 8265042148516679974936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12953575607) (lf 6124994647185017716744) (lf 12953575607) (lf 12953575607)) (node (lf 843843) (lf 140750643134532) (lf 843843) (lf 843843))) (node (node (lf 11745222795) (lf 864780748853870616) (lf 11745222795) (lf 11745222795)) (node (lf 130304007577765) (lf 8264898036627138740254) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745223) (lf 17181016076) (lf 57730333745223) (lf 57730333745223)) (node (lf 1049465172316979368) (lf 1153051262549065832) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 47830836387863) (lf 1008913530189774888) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864357) (lf 6715425585324827770924) (lf 64325255864357) (lf 64325255864357)) (node (lf 130855844004038) (lf 129753378816036) (lf 130855844004038) (lf 130855844004038)) (lf 7986913369)) (node (node (lf 1269907) (lf 1008916280780783688) (lf 1269907) (lf 1269907)) (node (lf 4362543129) (lf 963875879145537600) (lf 4362543129) (lf 4362543129)) (node (lf 6510288983) (lf 130857722298476) (lf 6510288983) (lf 6510288983)) (lf 3473693))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 10920940896786378440712) (lf 6715371533333206204444) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 175926223011896) (lf 792723703497785352) (lf 175926223011896) (lf 175926223011896)) (node (lf 8929278100447367282850) (lf 1071975470382039128) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11879440521) (lf 774704902311346204) (lf 11879440521) (lf 11879440521)) (node (lf 61026049777679) (lf 6715425577628246376478) (lf 61026049777679) (lf 61026049777679)) (node (lf 128106595147973) (lf 8560117990604973473806) (lf 128106595147973) (lf 128106595147973)) (lf 15906717924)) (node (node (lf 118209782161559) (lf 878301994572759086) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857885867424759956) (lf 8265042159511796252716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 13960085584) (lf 16309215443) (lf 16309215443)) (lf 208914994659388)) (node (node (lf 86441664369572064459407374) (lf 7084252369413516525592) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864792845495894168) (lf 10403037198) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564270233) (lf 972874287541846052) (lf 14564270233) (lf 14564270233)) (lf 3260711))))) (node (node (node (node (node (lf 155659) (lf 3375405) (lf 155659) (lf 155659)) (node (lf 1335331) (lf 6198817661073102192664) (lf 1335331) (lf 1335331)) (node (lf 499739) (lf 10403086356) (lf 499739) (lf 499739)) (node (lf 761883) (lf 8707691955289546227748) (lf 761883) (lf 761883))) (node (node (lf 9740205143286557491204) (lf 3490145) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 101716705222823) (lf 8264898035527627112476) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197695665) (lf 792724803009429512) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693637) (lf 1071984266475061352) (lf 7315693637) (lf 7315693637))) (node (node (lf 14027202701) (lf 819744752848519196) (lf 14027202701) (lf 14027202701)) (node (lf 105015240155303) (lf 8264952079822667284510) (lf 105015240155303) (lf 105015240155303)) (node (lf 128107668906183) (lf 11812372500) (lf 128107668906183) (lf 128107668906183)) (lf 15906668716)) (node (node (lf 118208171532423) (lf 107214061273134) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772698647) (lf 7084360467899201519662) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443400389) (lf 16376004724) (lf 16443400389) (lf 16443400389)) (lf 17248936127))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 6420241640352802766872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1400987) (lf 15973179502) (lf 1400987) (lf 1400987)) (node (lf 761885) (lf 7305739406784581795878) (lf 761885) (lf 761885))) (node (node (lf 7379454317793297612932) (lf 3449251) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 6789194545579406164104) (lf 6715425576528734748700) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 42336097181701) (lf 140749300629512) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047274567) (lf 1153049060304551992) (lf 7047274567) (lf 7047274567))) (node (node (lf 15944596496403) (lf 756694358199435294) (lf 15944596496403) (lf 15944596496403)) (node (lf 106114751783081) (lf 8264916056523206393896) (lf 106114751783081) (lf 106114751783081)) (node (lf 8560262138234951729288) (lf 135249997512726) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 202317522370640)) (node (node (lf 31337759285257) (lf 1008905279020490804) (lf 31337759285257) (lf 31337759285257)) (node (lf 100617327796375) (lf 8265105211006091182126) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269854576788) (lf 127556503011396) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3227973) (lf 10000375941) (lf 10000375941)) (node (lf 56628003282983) (lf 7896017195049270280216) (lf 56628003282983) (lf 56628003282983)) (node (lf 12685058221) (lf 972885282054144068) (lf 12685058221) (lf 12685058221)) (node (lf 123709890961617) (lf 1098979475960266808) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95118293049483) (lf 734173610880778264) (lf 95118293049483) (lf 95118293049483)) (node (lf 1417261) (lf 7896107269240841109532) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 8560262102494514708488) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 8560262136579375169606) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190661) (lf 963857187447791646) (lf 99516071190661) (lf 99516071190661)) (node (lf 16308936883) (lf 900812289551695912) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939107644646129676) (lf 7969930271034297679894) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 134706416615604)) (node (node (lf 119309428007049) (lf 105564055633984) (lf 119309428007049) (lf 119309428007049)) (node (lf 31339772715033) (lf 7896071254737473241142) (lf 31339772715033) (lf 31339772715033)) (node (lf 119311441649815) (lf 17181573200) (lf 119311441649815) (lf 119311441649815)) (lf 3178773))) (node (node (node (lf 4764917767) (lf 3211601) (lf 4764917767) (lf 4764917767)) (node (lf 31338833174565) (lf 6346391615862070296604) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292319) (lf 11812274184) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 1071965574777389126) (lf 1876163) (lf 1876163))) (node (node (lf 11745353871) (lf 107212584878104) (lf 11745353871) (lf 11745353871)) (node (lf 6936768500368374268044) (lf 7379472335485979164702) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535120437257) (lf 8560117989505461846028) (lf 44535120437257) (lf 44535120437257)) (lf 15906726091)) (node (node (lf 47832447049751) (lf 864785697394393132) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 8264952087519248678956) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 101166210285606) (lf 1712209) (lf 1712209)) (lf 7852597337)) (node (node (lf 85837127663780156267462668) (lf 123156241842252) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107974297) (lf 8265105225299742343240) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288969) (lf 17181818990) (lf 6510288969) (lf 6510288969)) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3408175) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 6715326495137909162008) (lf 417827) (lf 417827)) (node (lf 417835) (lf 11007123492) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 1153049058962374692) (lf 1810635) (lf 1810635))) (node (node (lf 9740205152083657170948) (lf 3195235) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 128105521160359) (lf 7084324429206577840156) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231151792) (lf 8707610875103090622472) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778560549) (lf 140753327489132) (lf 6778560549) (lf 6778560549))) (node (node (lf 936845489046913160) (lf 864776894858919964) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 131403519221903) (lf 8264961087021922041886) (lf 131403519221903) (lf 131403519221903)) (node (lf 128107132035269) (lf 17181081620) (lf 128107132035269) (lf 128107132035269)) (lf 1958123)) (node (node (lf 7895918115861830975622) (lf 1008901980485607470) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633159703) (lf 7379517380278345973806) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832836757) (lf 108863999754296) (lf 14832836757) (lf 14832836757)) (lf 17181884606))) (node (node (node (lf 2483101701) (lf 3473723) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552453) (lf 774702703892070424) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362575917) (lf 2097179) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1153022670817132582) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476770955) (lf 3219847) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034123400) (lf 7896017197248293535772) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 11953940561512599404548) (lf 7305793433487435923464) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7986798663) (lf 1153055657374416952) (lf 7986798663) (lf 7986798663))) (node (node (lf 29139004465157) (lf 878297595452440606) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686313) (lf 8264925063722461151272) (lf 11879686313) (lf 11879686313)) (node (lf 1925323) (lf 7305658333195195957270) (lf 1925323) (lf 1925323)) (lf 16577896691)) (node (node (lf 10330573011789929414664) (lf 864791188510081078) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653869361651925158) (lf 7379562419573154644020) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 17181474884) (lf 48934106488855) (lf 48934106488855)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 819738700165857304) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 1071984265065775208) (lf 1564735) (lf 1564735)) (node (lf 1153045214430691536) (lf 936856486444400708) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 95118293049477) (lf 783715955561054232) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532865973856059404) (lf 6420223629252828135454) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 44535120453701) (lf 1153051256106614792) (lf 44535120453701) (lf 44535120453701)) (node (lf 860201) (lf 8707836094666878156880) (lf 860201) (lf 860201))) (node (node (lf 10537312389) (lf 783718705078321192) (lf 10537312389) (lf 10537312389)) (node (lf 1482805) (lf 1008898681950797864) (lf 1482805) (lf 1482805)) (node (lf 16040730823) (lf 1153040261929697302) (lf 16040730823) (lf 16040730823)) (lf 16577880279)) (node (node (lf 7969822186296669536392) (lf 1008911876090257472) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953542169) (lf 8265042165009354391606) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108004270019068102) (lf 134154915053656) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162391))) (node (node (node (lf 11208302727) (lf 3424599) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999399) (lf 7084261378811794538524) (lf 57728185999399) (lf 57728185999399)) (node (lf 1564831) (lf 114358336749576) (lf 1564831) (lf 1564831)) (node (lf 1892547) (lf 972891880533196880) (lf 1892547) (lf 1892547))) (node (node (lf 11745222795) (lf 734173611149213724) (lf 11745222795) (lf 11745222795)) (node (lf 8707709974640019669132) (lf 6641611579735509680158) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333810761) (lf 101164599672846) (lf 57730333810761) (lf 57730333810761)) (lf 1071986469458493610)) (node (node (lf 100615582834835) (lf 963864889196724268) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973625493) (lf 8264961094718503436332) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513262256791060552) (lf 129753513033766) (lf 1513262256791060552) (lf 1513262256791060552)) (lf 1693418338862825560)) (node (node (lf 990895282651873420) (lf 1008923970718318659) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115288703145) (lf 747682759421771784) (lf 106115288703145) (lf 106115288703145)) (node (lf 14564384969) (lf 792724804888477732) (lf 14564384969) (lf 14564384969)) (lf 3195173)))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 7895918115857467949080) (lf 1466531) (lf 1466531)) (node (lf 1548467) (lf 13153894427) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 891809494383247398) (lf 1663131) (lf 1663131))) (node (node (lf 92919001325703) (lf 3285391) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104984289445) (lf 8264916049926136627228) (lf 128104984289445) (lf 128104984289445)) (node (lf 581699) (lf 891809492369981448) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 8707746009480191049784) (lf 15638241445) (lf 15638241445))) (node (node (lf 1543675923) (lf 85767007789084) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 8265006123018195828766) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595131529) (lf 11812388886) (lf 128106595131529) (lf 128106595131529)) (lf 16040911023)) (node (node (lf 7896026205551422750854) (lf 864790088998453300) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 864786791067549742) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16443482309) (lf 129754720993336) (lf 16443482309) (lf 16443482309)) (lf 17248813248))) (node (node (node (lf 4630618117) (lf 3408193) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 6715398552731947221016) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094074909) (lf 1044925283906158628) (lf 4094074909) (lf 4094074909)) (node (lf 53332690018385) (lf 8707908129171172032550) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 3154468875) (lf 819740899189112860) (lf 3154468875) (lf 3154468875)) (node (lf 1630279) (lf 8707745983091911983112) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 8707755023276515573828) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516071190675) (lf 864780749256523806) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 8264952085320225423400) (lf 1466419) (lf 1466419)) (node (lf 59928551710789) (lf 140749300744214) (lf 59928551710789) (lf 59928551710789)) (lf 2007157)) (node (node (lf 84122774184073) (lf 100060658950198) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 900818886621462580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 129755660517446) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 7896071238244798824472) (lf 100616656707719) (lf 100616656707719)) (node (lf 4228309039) (lf 792711608869699592) (lf 4228309039) (lf 4228309039)) (node (lf 140752589619408) (lf 1071964475265761348) (lf 140752589619408) (lf 140752589619408))) (node (node (lf 25840603750407) (lf 819738698689306648) (lf 25840603750407) (lf 25840603750407)) (node (lf 95119232770189) (lf 7379454321087469649950) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852103) (lf 114358605185036) (lf 48933703852103) (lf 48933703852103)) (node (lf 128108541542600) (lf 1153055658985029712) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1237015) (lf 900812289283219496) (lf 1237015) (lf 1237015)) (node (lf 64324987412517) (lf 7084333445201925619756) (lf 64324987412517) (lf 64324987412517)) (node (lf 13624729743) (lf 101166076067876) (lf 13624729743) (lf 13624729743)) (lf 16577650871)) (node (node (lf 253979) (lf 963880284506996808) (lf 253979) (lf 253979)) (node (lf 3825639449) (lf 900825483691229248) (lf 3825639449) (lf 3825639449)) (node (lf 1108003719927611542) (lf 134155988795496) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3424537))) (node (node (node (lf 13355835527) (lf 3391835) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 8264852999531353325596) (lf 57727112224777) (lf 57727112224777)) (node (lf 1441187619047702584) (lf 135249057988616) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 140751448440912) (lf 1925283) (lf 1925283))) (node (node (lf 9597722761) (lf 756690503801831452) (lf 9597722761) (lf 9597722761)) (node (lf 61026049810471) (lf 783713201681711134) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754527527676485877828) (lf 17181032462) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 892973)) (node (node (lf 118208171548823) (lf 1008913530458210348) (lf 118208171548823) (lf 118208171548823)) (node (lf 134702322458773) (lf 8265006130714777223212) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101206729) (lf 12349472824) (lf 15101206729) (lf 15101206729)) (lf 1693417238545760312)) (node (node (lf 10551960965571011592206) (lf 6420169582758764707864) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 864792845495992488) (lf 882790748511567884) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 119311441666201) (lf 1153012775078117412) (lf 119311441666201) (lf 119311441666201)) (lf 3162407)))) (node (node (node (node (lf 1335435) (lf 3408183) (lf 1335435) (lf 1335435)) (node (lf 29140078338053) (lf 7084306412609045069848) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564843) (lf 14496235547) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 1062946280223637542) (lf 794717) (lf 794717))) (node (node (lf 11342651529) (lf 3252619) (lf 11342651529) (lf 11342651529)) (node (lf 101716705222793) (lf 7379481341585722294300) (lf 101716705222793) (lf 101716705222793)) (node (lf 1630403) (lf 1062946278210371592) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 8707836081472738623544) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013723795) (lf 963877533110681628) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959233624260750) (lf 963857187447865374) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107668906121) (lf 114359276273686) (lf 128107668906121) (lf 128107668906121)) (lf 7449944145)) (node (node (lf 48929945346069) (lf 963869282075574307) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 7896107279136445759534) (lf 105015777091751) (lf 105015777091751)) (node (lf 990910679371776148) (lf 17181376568) (lf 990910679371776148) (lf 990910679371776148)) (lf 3219847))) (node (node (node (lf 9463472261) (lf 3522881) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 8264925054926368129048) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 499741) (lf 972878684984377400) (lf 499741) (lf 499741)) (node (lf 1585320401457348696) (lf 882806693846089784) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 15772000427) (lf 864776895462899740) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504384708614) (lf 8707754990291166740488) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 8707836088069808390212) (lf 16040911047) (lf 16040911047))) (node (node (lf 12147925139) (lf 86866519154718) (lf 12147925139) (lf 12147925139)) (node (lf 3691405331) (lf 8264961092519480180776) (lf 3691405331) (lf 3691405331)) (node (lf 59928551661581) (lf 8707691947592964833302) (lf 59928551661581) (lf 59928551661581)) (lf 958517)) (node (node (lf 119309428007063) (lf 900825489529700416) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825655861) (lf 1008905279020564532) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215052822) (lf 127557308317776) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293453))) (node (node (node (lf 1543626759) (lf 3457357) (lf 1543626759) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 963853888912982040) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953575599) (lf 7305586267904576503816) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 936857585956028486) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171595) (lf 864774695835664408) (lf 1171595) (lf 1171595)) (node (lf 103915728511117) (lf 6420241643651337650206) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933166964745) (lf 8707601870102859120652) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541313192) (lf 1153052362329145452) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 47832447000599) (lf 783720904101576748) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987297813) (lf 7084360466799689891884) (lf 64324987297813) (lf 64324987297813)) (node (lf 114362766901390) (lf 130852890460196) (lf 114362766901390) (lf 114362766901390)) (lf 7986913337)) (node (node (lf 1269899) (lf 117653516156963) (lf 1269899) (lf 1269899)) (node (lf 3825541145) (lf 1008911876090331200) (lf 3825541145) (lf 3825541145)) (node (lf 53332287348761) (lf 134156257230956) (lf 53332287348761) (lf 53332287348761)) (lf 3490077))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10920940896786378424328) (lf 7084306414808068325404) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 141300197744825) (lf 6789140484234552836104) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 1098997068146311256) (lf 1876069) (lf 1876069))) (node (node (lf 14026924169) (lf 878296495806578716) (lf 14026924169) (lf 14026924169)) (node (lf 11142112669538808283150) (lf 7084360459103108497438) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 110514274869385) (lf 1153022669206519822) (lf 110514274869385) (lf 110514274869385)) (lf 130307833233580)) (node (node (lf 100615985488019) (lf 864786796906020910) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002839869819446395028) (lf 963864884029259820) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 14496956504) (lf 14430134419) (lf 14430134419)) (lf 208914457788476)) (node (node (lf 855771350710796430) (lf 7379400274593406222360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864792845361676440) (lf 738675560569667598) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 123709622395033) (lf 1044931881579905060) (lf 123709622395033) (lf 123709622395033)) (lf 3309863))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 6346391613663047041048) (lf 303139) (lf 303139)) (node (lf 516147) (lf 828747553519894548) (lf 516147) (lf 516147)) (node (lf 778315) (lf 1153022670682914852) (lf 778315) (lf 778315))) (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 97318121824393) (lf 6420241642551826022428) (lf 97318121824393) (lf 97318121824393)) (node (lf 869299194305118384) (lf 6789149491433807593480) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7315693605) (lf 1099005864239333480) (lf 7315693605) (lf 7315693605))) (node (node (lf 14027202697) (lf 819740898585133084) (lf 14027202697) (lf 14027202697)) (node (lf 97318524477583) (lf 7084369466302363254814) (lf 97318524477583) (lf 97318524477583)) (node (lf 119310502125705) (lf 101165002326036) (lf 119310502125705) (lf 119310502125705)) (lf 1957999)) (node (node (lf 118209782210711) (lf 963865983540641827) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508519) (lf 810743595539005486) (lf 65424767508519) (lf 65424767508519)) (node (lf 14161584277) (lf 16510222454) (lf 14161584277) (lf 14161584277)) (lf 16577847487))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 6641602569237720039448) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 855787295240175770) (lf 16375832692) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1843421) (lf 8560118003799113007142) (lf 1843421) (lf 1843421))) (node (node (lf 1138699) (lf 3506553) (lf 1138699) (lf 1138699)) (node (lf 8560118009301034123428) (lf 7084360458003596869660) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 11953832472922519257092) (lf 8560117987306438590472) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274535) (lf 9003074058645175894072) (lf 7047274535) (lf 7047274535))) (node (node (lf 29139004465171) (lf 774708756708950046) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702697) (lf 6715398561528040243240) (lf 11879702697) (lf 11879702697)) (node (lf 8560262142083443769480) (lf 17181098006) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 202317522337872)) (node (node (lf 48929945329673) (lf 1008913530995081268) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968418983) (lf 7084369478396991160372) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 129755526299716) (lf 1761367) (lf 1761367)) (lf 3416479))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 8264952076524132401176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12685058205) (lf 1044942876092203076) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 1107986675215024184) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 10537246853) (lf 711652308504789016) (lf 10537246853) (lf 10537246853)) (node (lf 24741897609229) (lf 8265042150715703230492) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430036103) (lf 8707836055084459556872) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 8707836089169320017990) (lf 1908841) (lf 1908841))) (node (node (lf 10268876933) (lf 963877533244899358) (lf 10268876933) (lf 10268876933)) (node (lf 12282388627) (lf 7896107275837910876200) (lf 12282388627) (lf 12282388627)) (node (lf 14027415751) (lf 8707800033984021921814) (lf 14027415751) (lf 14027415751)) (lf 2023543)) (node (node (lf 828746454143238280) (lf 105558217089088) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3825655849) (lf 8265006136212335362102) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 127557845188696) (lf 135804250415255) (lf 135804250415255)) (lf 3195157))) (node (node (node (lf 4765048839) (lf 3244369) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 6420178592157042720796) (lf 22542605918217) (lf 22542605918217)) (node (lf 1564855) (lf 101164197019656) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 1098987172541661254) (lf 1876131) (lf 1876131))) (node (node (lf 1302671) (lf 963853888912908312) (lf 1302671) (lf 1302671)) (node (lf 8707709976289488486564) (lf 774706002426953758) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745221) (lf 8707691942095406694412) (lf 57730333745221) (lf 57730333745221)) (lf 15906726059)) (node (node (lf 84022336846697872777953286) (lf 864785690951942188) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 7084369473998944649260) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448841) (lf 114360350015526) (lf 5436448841) (lf 5436448841)) (lf 7852597305)) (node (node (lf 846763051944411276) (lf 123151745384515) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115288719529) (lf 1008923970718318668) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510288921) (lf 135256305746036) (lf 6510288921) (lf 6510288921)) (lf 3490079)))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 7084261376612771282968) (lf 1351843) (lf 1351843)) (node (lf 417819) (lf 11141341222) (lf 417819) (lf 417819)) (node (lf 1810587) (lf 1153051257985663012) (lf 1810587) (lf 1810587))) (node (node (lf 10268778631) (lf 3260771) (lf 10268778631) (lf 10268778631)) (node (lf 128104447402121) (lf 7379472334386467536924) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231119024) (lf 1153012773199069192) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 140753461706862) (lf 15906709733) (lf 15906709733))) (node (node (lf 114361021612172) (lf 900805692213452828) (lf 114361021612172) (lf 114361021612172)) (node (lf 96218744414351) (lf 7379562407478526738462) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912455598217) (lf 8707691946493453205524) (lf 114912455598217) (lf 114912455598217)) (lf 16040943791)) (node (node (lf 7896026205551489900690) (lf 819754099167117364) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 93694038668630720082395158) (lf 819750794793762862) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443449541) (lf 114361557975096) (lf 16443449541) (lf 16443449541)) (lf 17181819070))) (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (node (lf 125905692598437) (lf 7895981166252251250712) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575901) (lf 2097307) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 8707745999584586399782) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 3375485) (lf 13624254603) (lf 13624254603)) (node (lf 8560118009301034107016) (lf 8264952078723155656732) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 15369576645) (lf 7674728314962298044424) (lf 15369576645) (lf 15369576645)) (node (lf 7986798631) (lf 7674737355146901635140) (lf 7986798631) (lf 7986798631))) (node (node (lf 10182836929063844724740) (lf 810734797835231262) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953460909) (lf 6715425583125804515368) (lf 12953460909) (lf 12953460909)) (node (lf 1663115) (lf 828759098526203926) (lf 1663115) (lf 1663115)) (lf 16577880243)) (node (node (lf 10330573028832560988180) (lf 900819985864613942) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 9076653869361651925142) (lf 864790089602433076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254295) (lf 114362497499206) (lf 65426915254295) (lf 65426915254295)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3227975) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 8264961083723387158552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362592311) (lf 1108013062084804712) (lf 4362592311) (lf 4362592311)) (node (lf 123709823844560) (lf 972885283463430212) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 774704907278172292) (lf 878297595049787416) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292645) (lf 6641584558137745408030) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964805) (lf 11812306956) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047028777) (lf 1153049061915164752) (lf 7047028777) (lf 7047028777))) (node (node (lf 12147990677) (lf 810740302842593320) (lf 12147990677) (lf 12147990677)) (node (lf 31339638579237) (lf 8265105207707556298792) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027382927) (lf 1153049058022850582) (lf 14027382927) (lf 14027382927)) (lf 16577880247)) (node (node (lf 972878684850667656) (lf 109956263641123) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362543157) (lf 963870381587398710) (lf 4362543157) (lf 4362543157)) (node (lf 972895731106496662) (lf 135254426697816) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211543))) (node (node (node (lf 13355786375) (lf 3490135) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 7379409283991684235292) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 118756383326216) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1044949474571255888) (lf 1892515) (lf 1892515))) (node (node (lf 10671480967) (lf 711654507528044572) (lf 10671480967) (lf 10671480967)) (node (lf 8707709976289488437388) (lf 6715398556030482104350) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933703852041) (lf 118756785979406) (lf 48933703852041) (lf 48933703852041)) (lf 1941613)) (node (node (lf 118207768879251) (lf 963864884029186092) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702591025317) (lf 7379562415175108132908) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206729) (lf 130853024677926) (lf 15101206729) (lf 15101206729)) (lf 1693418338862825528)) (node (node (lf 8117414155484147122316) (lf 5829873772398985314328) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288703129) (lf 828747552714588168) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564384921) (lf 6789149506826970382372) (lf 14564384921) (lf 14564384921)) (lf 3260709)))) (node (node (node (node (lf 1335431) (lf 3391797) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 8264852997332330070040) (lf 1351717) (lf 1351717)) (node (lf 1548459) (lf 13154607172) (lf 1548459) (lf 1548459)) (node (lf 120960373571738) (lf 936845490657034278) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 10268778629) (lf 3408241) (lf 10268778629) (lf 10268778629)) (node (lf 101716168319113) (lf 6641611578635998052380) (lf 101716168319113) (lf 101716168319113)) (node (lf 614467) (lf 936845488643768328) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1153029269094957112) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 107212853313564) (lf 10134659219) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 900806791993557022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 128107668971721) (lf 101165136543766) (lf 128107668971721) (lf 128107668971721)) (lf 1958063)) (node (node (lf 1253401) (lf 900818886352863267) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 7896071250339426730030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832672917) (lf 130854232637496) (lf 14832672917) (lf 14832672917)) (lf 3162371))) (node (node (node (lf 2483200005) (lf 3440961) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 7084333434206809341976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 499765) (lf 828753601303609382) (lf 499765) (lf 499765)) (node (lf 53332555800657) (lf 1153049059096592422) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 24740957888523) (lf 3473789) (lf 24740957888523) (lf 24740957888523)) (node (lf 7181033515) (lf 7896026204447548293148) (lf 7181033515) (lf 7181033515)) (node (lf 12027664485213765386246) (lf 7674737322161552801800) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257863) (lf 8560226106682844512324) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268876947) (lf 864777994370547742) (lf 10268876947) (lf 10268876947)) (node (lf 3691421747) (lf 7084369471799921393704) (lf 3691421747) (lf 3691421747)) (node (lf 59928820162629) (lf 7231952421693516349462) (lf 59928820162629) (lf 59928820162629)) (lf 958579)) (node (node (lf 101715094462613) (lf 1008906383028650038) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515577) (lf 7896107282434980642868) (lf 1515577) (lf 1515577)) (node (lf 103366625961301253300994070) (lf 135253218738246) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3326217))) (node (node (node (lf 1543577607) (lf 3408201) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 8265006119719660945432) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309023) (lf 81372987424776) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 1098986073030033476) (lf 843877) (lf 843877))) (node (node (lf 1215997189164187654) (lf 819744752580083736) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 103915728511141) (lf 756691603917439006) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729796874311) (lf 129751768203276) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108541542568) (lf 1153049062452035672) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 47830433718291) (lf 92369916100648) (lf 47830433718291) (lf 47830433718291)) (node (lf 64324987412501) (lf 783720898263105580) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040681615) (lf 114360215797796) (lf 16040681615) (lf 16040681615)) (lf 1112522164304265398)) (node (node (lf 1286299) (lf 1008916274136809507) (lf 1286299) (lf 1286299)) (node (lf 35737953443865) (lf 7896107289032050409536) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777753) (lf 135255500439656) (lf 1777753) (lf 1777753)) (lf 3375389))) (node (node (node (lf 11208417415) (lf 3490139) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999369) (lf 6420223628153316507676) (lf 57728185999369) (lf 57728185999369)) (node (lf 175926223028284) (lf 17180983304) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990851) (lf 1044953872617767000) (lf 1990851) (lf 1990851))) (node (node (lf 11879440525) (lf 878294296783290396) (lf 11879440525) (lf 11879440525)) (node (lf 61026049810447) (lf 7895990176750040891422) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912455614661) (lf 972874286065451022) (lf 114912455614661) (lf 114912455614661)) (lf 7315497005)) (node (node (lf 100615582834823) (lf 810743601377476654) (lf 100615582834823) (lf 100615582834823)) (node (lf 6936804533563976614036) (lf 900814488574951468) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761491) (lf 13154779204) (lf 1761491) (lf 1761491)) (lf 208914994790492)) (node (node (lf 10551960982613777399830) (lf 6641530511643681980440) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864792845495992472) (lf 936833944040112140) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101272265) (lf 828759099465728036) (lf 15101272265) (lf 15101272265)) (lf 3211559)))) (node (node (node (node (lf 1597579) (lf 3424567) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 7379454317788934766616) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564827) (lf 14496784472) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 1098975077242667046) (lf 6510321693) (lf 6510321693))) (node (node (lf 13490135177) (lf 3375481) (lf 13490135177) (lf 13490135177)) (node (lf 128105521225897) (lf 783712102170083356) (lf 128105521225897) (lf 128105521225897)) (node (lf 1663171) (lf 1071953477465128968) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 8707908139066776682552) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161207443) (lf 1008895937198424092) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 1008893184392658974) (lf 97318524526761) (lf 97318524526761)) (node (lf 8560262142083443769540) (lf 118757322850326) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7315726417)) (node (node (lf 31337759301641) (lf 963869287243235380) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107859607) (lf 8265042160611307880494) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269854691476) (lf 108864805060676) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 3227907))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 6715425574329711493144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559221) (lf 1044936279022436408) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457348688) (lf 936849889374634040) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9887797121270128132100) (lf 98966985793588) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11745452171) (lf 7896071240443822080028) (lf 11745452171) (lf 11745452171)) (node (lf 14430052551) (lf 8560226073697495678984) (lf 14430052551) (lf 14430052551)) (node (lf 16040911015) (lf 1153051260133146692) (lf 16040911015) (lf 16040911015))) (node (node (lf 86321931657349) (lf 89620801486878) (lf 86321931657349) (lf 86321931657349)) (node (lf 92487031301390908245950482) (lf 864783492532666408) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100344827939109294114947140) (lf 8707745990788493377558) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7852564533)) (node (node (lf 101715094446217) (lf 900825483422752832) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558569) (lf 8265105214304626065460) (lf 35737953558569) (lf 35737953558569)) (node (lf 119311441748167) (lf 129756331606096) (lf 119311441748167) (lf 119311441748167)) (lf 3162383))) (node (node (node (lf 2617368583) (lf 3490125) (lf 2617368583) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 1008889885857775640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575583) (lf 7969669054559328321544) (lf 12953575583) (lf 12953575583)) (node (lf 1892581) (lf 972886382975057990) (lf 1892581) (lf 1892581))) (node (node (lf 10671480967) (lf 900803493190197272) (lf 10671480967) (lf 10671480967)) (node (lf 130304007577741) (lf 6641602572536254922782) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 8707610877302113878028) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108407095464) (lf 1153055660864077932) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 30238650327059) (lf 810742494416699427) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025198314593337380) (lf 7379508371979579588652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130855844003982) (lf 135250937036836) (lf 130855844003982) (lf 130855844003982)) (lf 7986815065)) (node (node (lf 1286173) (lf 117653516156995) (lf 1286173) (lf 1286173)) (node (lf 94298575369917379513745432) (lf 8265105220901695832128) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5973401673) (lf 135255768875116) (lf 5973401673) (lf 5973401673)) (lf 3522845))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 97318121824421) (lf 7379454319987958022172) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744817) (lf 8560027915313891016712) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852597349) (lf 1108004267401068632) (lf 7852597349) (lf 7852597349))) (node (node (lf 14027202703) (lf 783712101566103580) (lf 14027202703) (lf 14027202703)) (node (lf 11142328850567594852390) (lf 7379508364282998194206) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311039013063) (lf 1153051256509267982) (lf 119311039013063) (lf 119311039013063)) (lf 130307833233580)) (node (node (lf 118208171532435) (lf 900827139535339566) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 1008900880974053420) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564352197) (lf 15570698344) (lf 14564352197) (lf 14564352197)) (lf 1711431637323710524)) (node (node (lf 87421510402190) (lf 702645109854011416) (lf 87421510402190) (lf 87421510402190)) (node (lf 516157) (lf 828747553117241358) (lf 516157) (lf 516157)) (node (lf 1008925627905540248) (lf 1098975077108449316) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3326247))))) (node (node (node (node (node (lf 1106053) (lf 3457325) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 6420178589958019465240) (lf 319523) (lf 319523)) (node (lf 516139) (lf 738675561106538518) (lf 516139) (lf 516139)) (node (lf 12765570287955020955674) (lf 8707745998485074772004) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289447) (lf 6641602571436743295004) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595545776) (lf 7305658325498614562824) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564549) (lf 140753059053672) (lf 7852564549) (lf 7852564549))) (node (node (lf 96766553849992) (lf 878301993364799516) (lf 96766553849992) (lf 96766553849992)) (node (lf 131403519221927) (lf 7379517371482252951582) (lf 131403519221927) (lf 131403519221927)) (node (lf 128106595147913) (lf 118757188632596) (lf 128106595147913) (lf 128106595147913)) (lf 7449960495)) (node (node (lf 118209782145159) (lf 963877534318641198) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424767508503) (lf 8264952088618760306734) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832836805) (lf 2097328) (lf 14832836805) (lf 14832836805)) (lf 17181884654))) (node (node (node (lf 872488965) (lf 3359035) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 6715389545532692463640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548349) (lf 16509747227) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 8707691956389057855526) (lf 15101304989) (lf 15101304989))) (node (node (lf 1006739467) (lf 3539321) (lf 1006739467) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 7379508363183486566428) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 97926681079912863791333380) (lf 8707691939896383438856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927751) (lf 1153051259327840312) (lf 7449927751) (lf 7449927751))) (node (node (lf 15944596496389) (lf 774706001822973982) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953460911) (lf 7084333443002902364200) (lf 12953460911) (lf 12953460911)) (node (lf 8560262142083443753096) (lf 7969732112650693017622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 202317388120144)) (node (node (lf 48932092846101) (lf 864791188308672547) (lf 48932092846101) (lf 48932092846101)) (node (lf 135801968320663) (lf 819754093328646196) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106587159) (lf 130855037943876) (lf 48934106587159) (lf 48934106587159)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 7084369463003828371480) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12684992669) (lf 1044943975603830854) (lf 12684992669) (lf 12684992669)) (node (lf 141302345474257) (lf 140749837828152) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 11610988677) (lf 774708756306296856) (lf 11610988677) (lf 11610988677)) (node (lf 59926403915789) (lf 963856087936237596) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486466154191170060422) (lf 8707908112678497615880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 860263) (lf 9076770970644182138950) (lf 860263) (lf 860263))) (node (node (lf 12147957909) (lf 1008893184392585246) (lf 12147957909) (lf 12147957909)) (node (lf 16308953267) (lf 8265042157312772997160) (lf 16308953267) (lf 16308953267)) (node (lf 16040730827) (lf 1153035863883120662) (lf 16040730827) (lf 16040730827)) (lf 7986896951)) (node (node (lf 972861642219094152) (lf 963875879145463872) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825655833) (lf 900819986133090358) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 129756868477016) (lf 118211661586583) (lf 118211661586583)) (lf 3227925))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (node (lf 57727112241189) (lf 6641539521041959993372) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819226783) (lf 107761266884616) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 1107994371796418630) (lf 1925351) (lf 1925351))) (node (node (lf 1433743) (lf 963877532842246168) (lf 1433743) (lf 1433743)) (node (lf 8707655931444491223180) (lf 7895981169550786134046) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933166948361) (lf 1153003977508569102) (lf 48933166948361) (lf 48933166948361)) (lf 16040943787)) (node (node (lf 84023517546404981246148614) (lf 94568939356204) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447573) (lf 7379517379178834346028) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223437) (lf 118758396592166) (lf 6510223437) (lf 6510223437)) (lf 7852466233)) (node (node (lf 990878240020267148) (lf 123158389325900) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115288719513) (lf 10402988040) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973286937) (lf 17181868148) (lf 5973286937) (lf 5973286937)) (lf 3522847)))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 7379409281792660979736) (lf 1368227) (lf 1368227)) (node (lf 11584834534455200006170) (lf 1441947) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728715) (lf 828759099599945766) (lf 1728715) (lf 1728715))) (node (node (lf 11342520455) (lf 3309923) (lf 11342520455) (lf 11342520455)) (node (lf 101716705222821) (lf 774704902915325980) (lf 101716705222821) (lf 101716705222821)) (node (lf 1153027620096901296) (lf 828759097586679816) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16443580645) (lf 140753864360052) (lf 16443580645) (lf 16443580645))) (node (node (lf 114361021612168) (lf 900827138327379996) (lf 114361021612168) (lf 114361021612168)) (node (lf 131403384938639) (lf 864777994974527518) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906181) (lf 1153035863748902932) (lf 128107668906181) (lf 128107668906181)) (lf 16040943791)) (node (node (lf 7896026202252887867526) (lf 864790088797028387) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855654) (lf 8264961095818015064110) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564237461) (lf 118759604551736) (lf 14564237461) (lf 14564237461)) (lf 16510730430))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 125906229469349) (lf 8264916047727113371672) (lf 125906229469349) (lf 125906229469349)) (node (lf 532541) (lf 747687708499165220) (lf 532541) (lf 532541)) (node (lf 6376054815) (lf 7969885243834116915238) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624270987) (lf 3391869) (lf 13624270987) (lf 13624270987)) (node (lf 1400875) (lf 7084369465202851627036) (lf 1400875) (lf 1400875)) (node (lf 13490495621) (lf 7969876220142187741192) (lf 13490495621) (lf 13490495621)) (node (lf 6912794663) (lf 7969885260326791331908) (lf 6912794663) (lf 6912794663))) (node (node (lf 10182836931262867980292) (lf 810737553727979550) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460905) (lf 7084360464600666636328) (lf 12953460905) (lf 12953460905)) (node (lf 15772246155) (lf 972874286602321942) (lf 15772246155) (lf 15772246155)) (lf 16309182643)) (node (node (lf 10330573028832560988168) (lf 100060658843683) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076626847213796245654) (lf 7896071253637961613364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426781003847) (lf 118760544075846) (lf 65426781003847) (lf 65426781003847)) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3260743) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059377319) (lf 7379562404179991855128) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592303) (lf 140753326931995) (lf 4362592303) (lf 4362592303)) (node (lf 140752589652184) (lf 1044942877501489220) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 1171471) (lf 810737553325326360) (lf 1171471) (lf 1171471)) (node (lf 97318390292621) (lf 6715371534432717832222) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 101164465455116) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047028777) (lf 9003074071839315427408) (lf 7047028777) (lf 7047028777))) (node (node (lf 12147925125) (lf 819747502097350696) (lf 12147925125) (lf 12147925125)) (node (lf 64325255864371) (lf 6641611587432091074604) (lf 64325255864371) (lf 64325255864371)) (node (lf 16040730767) (lf 91270471270436) (lf 16040730767) (lf 16040730767)) (lf 16577781975)) (node (node (lf 972878684850651272) (lf 109956263641155) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 31339638497305) (lf 1008906378532192310) (lf 31339638497305) (lf 31339638497305)) (node (lf 1108004270019068054) (lf 17181638744) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3277079))) (node (node (node (lf 10134610055) (lf 3539287) (lf 10134610055) (lf 10134610055)) (node (lf 31338833158153) (lf 711654508132024348) (lf 31338833158153) (lf 31338833158153)) (node (lf 1441187619047702584) (lf 127552476479496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 1062963873080770640) (lf 1990891) (lf 1990891))) (node (node (lf 11745222791) (lf 878288799225069596) (lf 11745222791) (lf 11745222791)) (node (lf 1433647) (lf 7084333437505344225310) (lf 1433647) (lf 1433647)) (node (lf 57729796874249) (lf 129751902421006) (lf 57729796874249) (lf 57729796874249)) (lf 893035)) (node (node (lf 87421443301511) (lf 1008900885470511148) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702591025301) (lf 864785691555921964) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712329) (lf 135251071254566) (lf 1712329) (lf 1712329)) (lf 1693418338862694456)) (node (node (lf 1302559) (lf 6198808653873847435288) (lf 1302559) (lf 1302559)) (node (lf 101716973658265) (lf 1044920334828765192) (lf 101716973658265) (lf 101716973658265)) (node (lf 123709622509769) (lf 8560036937906308562980) (lf 123709622509769) (lf 123709622509769)) (lf 3309861)))) (node (node (node (node (lf 1597575) (lf 3424565) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 6420223625954293252120) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548443) (lf 13288824902) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 972874287676063782) (lf 1810525) (lf 1810525))) (node (node (lf 11342520453) (lf 3457393) (lf 11342520453) (lf 11342520453)) (node (lf 128105521160357) (lf 6715398554930970476572) (lf 128105521160357) (lf 128105521160357)) (node (lf 680003) (lf 972874285662797832) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1153030368606601272) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 963859940924637212) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 7896107270340352737310) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311039013001) (lf 107762206408726) (lf 119311039013001) (lf 119311039013001)) (lf 7449976937)) (node (node (lf 13745439023113) (lf 98966985867316) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 8265006131814288850990) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443285653) (lf 134152767569976) (lf 16443285653) (lf 16443285653)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 3473729) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113757855906) (lf 7379481339386699038744) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4094009373) (lf 1044926383417786406) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 1153051258119880742) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932939) (lf 3506557) (lf 42333143932939) (lf 42333143932939)) (node (lf 11745468587) (lf 8264961085922410414108) (lf 11745468587) (lf 11745468587)) (node (lf 12027736542807803314182) (lf 7969885227341442498568) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 8707800059272789360708) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339626131) (lf 900806791725080606) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 7379517376979811090472) (lf 3557187603) (lf 3557187603)) (node (lf 44535388872717) (lf 7969822184643240591382) (lf 44535388872717) (lf 44535388872717)) (lf 7852679221)) (node (node (lf 101715094462601) (lf 1008906378532118582) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558581) (lf 8265042163909842763828) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038939215151126) (lf 17181491270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3375437) (lf 2617319431) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 900803493458673688) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228243487) (lf 82472499068936) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 1107993272284790852) (lf 827427) (lf 827427))) (node (node (lf 10671480971) (lf 864774695634100248) (lf 10671480971) (lf 10671480971)) (node (lf 97318390243469) (lf 7895963155152276619294) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535120453641) (lf 135249326424076) (lf 44535120453641) (lf 44535120453641)) (node (lf 1049465172316979368) (lf 9003074085033454960744) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 30238650343447) (lf 1008898686447255592) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638464533) (lf 8264925065921484406828) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040648847) (lf 127554355527716) (lf 16040648847) (lf 16040648847)) (lf 7986913385)) (node (node (lf 1302683) (lf 1008916274136809539) (lf 1302683) (lf 1302683)) (node (lf 4362543145) (lf 8265042170506912530496) (lf 4362543145) (lf 4362543145)) (node (lf 53332287348809) (lf 17181769832) (lf 53332287348809) (lf 53332287348809)) (lf 3391773))) (node (node (node (lf 13355901063) (lf 3539291) (lf 13355901063) (lf 13355901063)) (node (lf 10920940896786378440740) (lf 6641584557038233780252) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 175926223028280) (lf 6125057697579801018376) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990819) (lf 1062968271127281752) (lf 1990819) (lf 1990819))) (node (node (lf 14026924173) (lf 774708756574732316) (lf 14026924173) (lf 14026924173)) (node (lf 61027123585063) (lf 8264925058224903012382) (lf 61027123585063) (lf 61027123585063)) (node (lf 119310502125765) (lf 140749300678670) (lf 119310502125765) (lf 119310502125765)) (lf 7315497005)) (node (node (lf 118207768879239) (lf 819750800632234030) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424759972) (lf 7896107278036934131756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728659) (lf 13288996934) (lf 1728659) (lf 1728659)) (lf 208914994790460)) (node (node (lf 10551960982613777399822) (lf 6715317487938654404632) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 833265998702641304) (lf 1044920335097200652) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15101272217) (lf 891809494249029668) (lf 15101272217) (lf 15101272217)) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 756688305382555672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1466539) (lf 15570526312) (lf 1466539) (lf 1466539)) (node (lf 761933) (lf 1107982276497424422) (lf 761933) (lf 761933))) (node (node (lf 13490266249) (lf 3408249) (lf 13490266249) (lf 13490266249)) (node (lf 128104984289417) (lf 7895990175650529263644) (lf 128104984289417) (lf 128104984289417)) (node (lf 1728707) (lf 1098975075229401096) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 9003056044246666379320) (lf 15369543845) (lf 15369543845))) (node (node (lf 7748434236364146507923) (lf 1008892084880957468) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751783085) (lf 8265105202209998159902) (lf 106114751783085) (lf 106114751783085)) (node (lf 7969930299079227113608) (lf 129752439291926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1657385143260479568)) (node (node (lf 48929945346057) (lf 963869282075697204) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802102669479) (lf 963865983540887598) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098997070428668052) (lf 114362363281476) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 3260675))) (node (node (node (lf 11074084997) (lf 3178821) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 7084360455804573614104) (lf 1368103) (lf 1368103)) (node (lf 12953559213) (lf 1071957876786708536) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 1044936280431722552) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 10537246859) (lf 734172511369134104) (lf 10537246859) (lf 10537246859)) (node (lf 15772016811) (lf 8265006121918684200988) (lf 15772016811) (lf 15772016811)) (node (lf 15503794375) (lf 8707800026287440527368) (lf 15503794375) (lf 15503794375)) (node (lf 16577781959) (lf 8560226107782356140102) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516339658901) (lf 86866519416862) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282405043) (lf 7896071247040891846696) (lf 12282405043) (lf 12282405043)) (node (lf 100344237589254090412032012) (lf 7969885235038023893014) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662517)) (node (node (lf 119307280490633) (lf 900827140743299136) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737953558553) (lf 7379562420672666271798) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441748119) (lf 130855843250256) (lf 119311441748119) (lf 119311441748119)) (lf 3211535))) (node (node (node (lf 4764852231) (lf 3539277) (lf 4764852231) (lf 4764852231)) (node (lf 8486322024707295297670) (lf 8265105198911463276568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1581247) (lf 90169080578056) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1044943977013116998) (lf 1925349) (lf 1925349))) (node (node (lf 11745222791) (lf 83567984271384) (lf 11745222791) (lf 11745222791)) (node (lf 103915460010125) (lf 6715389548831227346974) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933703852101) (lf 891809492638416908) (lf 48933703852101) (lf 48933703852101)) (lf 7449976939)) (node (node (lf 47830836371475) (lf 810742501865848876) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025198314593337364) (lf 810742496027377708) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130855843971214) (lf 17181212708) (lf 130855843971214) (lf 130855843971214)) (lf 7986815033)) (node (node (lf 10478164998020038606868) (lf 117660831105100) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 106115288719541) (lf 963880277192048712) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106505241) (lf 17181802604) (lf 48934106505241) (lf 48934106505241)) (lf 3359007))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 756690504405811228) (lf 101716168335525) (lf 101716168335525)) (node (lf 141300197728441) (lf 8707601867903835865096) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 140751985311832) (lf 7047258181) (lf 7047258181))) (node (node (lf 11879424137) (lf 810737553593761820) (lf 11879424137) (lf 11879424137)) (node (lf 11142328850567594852366) (lf 810734799445983262) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035271) (lf 1153056754067488782) (lf 128107132035271) (lf 128107132035271)) (lf 15906717868)) (node (node (lf 118209782145171) (lf 95662612267043) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 8265105209906579554348) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443449555) (lf 15839133804) (lf 16443449555) (lf 16443449555)) (lf 17249001711)) (node (node (lf 104464276209814) (lf 7895909108658213191704) (lf 104464276209814) (lf 104464276209814)) (node (lf 499763) (lf 1044920335231418382) (lf 499763) (lf 499763)) (node (lf 778333) (lf 140749300858916) (lf 778333) (lf 778333)) (lf 3424553))))))
set_option maxRecDepth 524288 in
private def p28921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4436c4feb9082020a045d03d010502263568fea80030224000808aa0a313e4369504f873e0972823c491208d4136073810ea0971f5c3f04fdd8aae043a420cfdd108141260169032a08f00b425450458d6e410e14386d4a083081c357824a9f1b1adc7c6503f870216943aa503d8f6a20bc4298fe68d57124c35585a9097140ee1838f84a07311ac0ff50378aea174a16dc2db059e109281acf59109516fe2df8614a067124434384a8a06317b47c4502187164082817c6ab0b6212e2816c0870f6721e43d941b9837201a405143b18d7e01b426343af875e10641d8502b8d1e1b627d5c2051f5540861039020a053117c79b47f78fee1f0644d87c0a04f170c26350258016001c0c45023800e062a810c6a500c2092a3fcc207022606641c1824b02ce1fe43e7c8930f9d0dfe2b8864c86f70dfc209837aa03f12f42e54f5780f23d5a80ec1410c5216727b0c4691ec1406e28586910da54066217843916b506460c88d05034a363a0c8c1a30352341a0c6c191002606326f3cde71abe0d6c6855017841a011411a501588a218b47ce501387b60f5c51f5011822a0542807c6250e0717d432646ff8e06197c37f500d8596402e45a88079132201a804c2b105fd401e34f823ca00b18a40f345858b0a1852801c72b0e8503a60748022a003283450483b714153ffe08a818a83d707540f54ffd8d2e3ce2111c20500620b1c11141eb8c5207aa738c14d06f139b67378e710e2e39b27e2c40f1f8a22b27fdc1391fe53fe6107825f8d82097a7ccc45b1f313fde30585589feb1894326482d881e20f4416481d914620727f9c62908f1080623382009fe307540f54fef84220ae40114fd980b23f627f6cee907e205427f5c38504953fa622d84849093038408747978f5e1e5c42484b69fcf1abc25bc493096d3f96249806509713f8e1be83fa9fc3083c35e86789fbf1fcc3d747eb8fd63f7645587b09fb715f430a48619f7621827ecc493096e3f5e0428fd5909222a43d74fd3856e0c427e8c6310f253f3e34a86f89f9b143c3694fcb8d621b527e4c0050fd222a43ca4fc7881e20c47e2c8bb104d3f0e1028f4f044d3f062fa8792915f113c23847a5915e1e9443e863a9f7f10b423948a191661dbc3d3c7a711413ef630d8774894f12442534fbb915221227dccd511afa099c6b04fb7840a088a2bfc57f0c293ed621a87769f6701e42ad4fb186de166a7d7cc29183a1d7460f4fad892219fc27084a69f570d5c340803504493ea6235878c9e07118c7814f9d9f3a18ea7d3c7530f153e960e9845502ae07d27bfc44f1efd3e8e21c86f70ef53e863158f9f8c7a3e7623a8f9b9106221441c41ff83ae07fa7ccc2b7063e0c5a77bc61f0de23bda7cbc7911f2b117c3c64f938b6e1e6e43587e2891f083401f869d06da0a5411d448d891e10442464799800a1e6c3cc4f91863e3cea0d8c1b110fe1f4e45187d29f1f11a43c74f8d841e0e74145825c9f171a0411147f189361fc27c4c5750b9d3e1e2e084c69f0b083c35b828704b53e0e34786d49f030cfc1d54f7f885e11d2412c89310493df62ba86148f8b22ac3e24f7b8d3e0134258484590f221127bcc8ab0fd51fc62e184fd098d1e8e3d187f08163076c058430186060c042124f6d8a9a152c18b47ad8fce18f43d688868fbf3db43ef4f7784be1af4360878e9eeb1b0412e4f73841e097a08dc11b03113dc608a81889edf111c0f44f6d917621ea7b5c14b0272008a7b4c135028a008a7b3c66f0e8507a631481e89ecb3d4c31e4f6387e210fc19484848403075c07882009ec31c543c64f5f841e1b0c12f4f5d8882122a7adc5750b411ee644d87b89ea307547a847c991261f227acc8ab10813d5e361825c90cf22ec4334f558fae21f2402c8b110093d4e779887c90db2214436486b8f4e21aa7a8c44103d53d3e42288790fdd3d3621f8f329e971cec21a87789e931b2c10b8dfa9e731b8437d432386463ce27a3c817114622ca7a2c2b706253d0e35986d29b971a3c3a186690da51b7636e87630eca363a36ecd910ece371236dc6db0cba1b726cbcd971b961da46e94f418f5622da79fc0b30dda3cca44bc8af0de61e9444a87268f531ea444b4f1f886e3c7a79ecef31e5d3cee21f84849e5f10cc7974f3987e2121279bc3ed1dcd3cd6108821308493cce15b82e89e6305e40e347258d961c92797c6230e761de2796c8330faf22c43eb4f2b9e2211c2794c2291e4f110c171481591622052792c49d093e185277acef50e4d3c8e09087330b393c8637982ca9e3f188c379877a9e3b0cfc78c4f1b915e22c43e84f19856e110c2124f1783a2188c0ef4f15824206b2789c3cd0e7611c43bb8f119de620ca787c445027e11e2786c2411ac13c2e19a83909e130fa40e64f078c461de2782c147039d3c0e0eb817103fd3c063f487f391521fca41dc7ad107522263cb88890cb5203644c880c9dff051c0e448099176202277ec11500453bee0eb82009df315d42ce4ef78e461dec77ac8951de722c44574ef183a6114423a81f71ddf20c4776c8bb0fbd1f9644287e49dd702cc1744ee987d63b9e21e84848fb7110c17247ab8f561f6a0f4c1d5028207a223cc1d503d111de23c83fd08ed3b960e8861d085a077a771c1d30c5a11440fa46418142073a31fc6410bfe18fa770c3bf089a11da76fc52b0ab1) (ReplayFast.packedGroup 6 0x8d289fc4f9096144f6361825aa2770b342125139804e44d289bc6a700b2009c89984b6a26b014c82c91339faa020a898c06b01451ede3ca87b7017944be01b8357044944b60308383049544ae34e823aa2530cfc23083aca24f1a4c28391258d6a1b62891c16d023d448603481b70145447e14c803f00d6443a88ec6930471446e42387a30449446601c868b2181445e86e87e8a22b15dc08f51138d621b4a888c7ed0f9204b27a7c68b1f6e3d3c254510f8d6e1a4c886d05704b608ec78e8238a2171a7c11d51098d3e08e2883c03f046944167bc83bb0449440e7bc8224a20300e425450ff8d4a09b412450fd8f621ebc7bc87f3044a3edc124824b08620d441588453101e206c1c850fb80ae09b484850f98f2611ec3c744a5806e12927e6c11501d23ffa187c30f1f9916062c5858082cb044c0cc81648b2b018c2ca50f787ce121287ac63b102221f2879c33f06e943c6360825aa1df165c1bb42bf857e19e2876c6130ab51b9e33386f881571b9c05582c0a1d7117c24550e988ba3bea873c6b121c93eb629a8fac90c33f9c430856aa1cb1a3436a50e388ca1092870c7d71dc9437e41587d4a1bb3eec7f350db8276047a85fc033217d2f2686d8b1702ae2f2286dc15b02b22c1a3cec79d01a9436635986d8a1af110423c50d588ba07ea817c03720651f068178df48f3b1f043ce50d3a06a12e2868c28500d63f3a432c8651085433e03688a2a19b1ac42af50cb8082432634884b0910b22142af50c78cba12c2862cf590949430e29b84a6a1833d6425446bb8d76131a85fc5371f5942f629b84a4a1771a5c25848bb822a22ea85cc60f0ab542b605f8022a0ff3bcc78f50678c4e079a821c0d50fee0922817cdfb04d637aa7e7c3071f9b1af412d4f8b806e12a27bbc6250ca13c862358efa9b2f1f2400248bb8316063c458c4631df522a636184c691471ad4263489b81a21e6244cd0ab0c99224e0cd906684bb0a0c12e48918dc23f3a447c20f1eed223621c8f208dbb1b746cb48858d6241fa32bc0610cad220e346904290f3124c8174877840a3e2a43ac6911f99077e0e881de83e3074c0f841f783a607da110c2050441089e1028226843f081410f4225840a08920f0c1d103c1078e0e881e2894b124425244ab892212aa0fcc1d303f107d60e981f483e7074c0f9424d840e0932122c207048912e624984b88493081c1244247840e091a25dc493097520f627290ac904720f441147e7907a1f9a3eec83d0fb920a6442882890bb2214441482f910a21723dac82f0f691e8643c87a090a321e442847bb90f21eea42dc89910b5200644c8800902f228c40b47ff91461ffa408c8b11021203e458880e90b322c442c482b917620aa40cc8bb10311e7e449879e90cb226c432479591521e5232dc8910cb521ce447865a90e3223432d460790ee181a415c8710c0d20a643a8606902321cc303440f9056103a407c829081d0cf6408833c8f3f203c19e40058f3e00123cec79d00091e563ca80048f431e84002500583aa401282cc05f20b142062f48ff4a083019482048ab89b622aa803c20d200d088e34282229fcf01947f34fab84e23eaa7c8c45b1f211fc603b87f0823f076408f42c184220b0212dc20f04b50966107825883cb07540f241e783aa079a0f6c1d503d908f6106823c8477083411d4237841a08da11cc20d0471095e1078256898f126c263434984260d2211ac20d046907f60eb81fc83f7075c0fd4f0788763c1a258c49909613dd603a8f748d7f1afc8404f8d80ea3e327c2c0711f093e9e2328fa69ebf01e47af4f7b89323dea85bc0230cd6096a85ac5750b9542ce0b48022a1630a247ab42ed80d6083c142830504b50b9e173841505d9422e272908aa15f010427d80a2a15b00dc84543b18a0a126c2e083b0a157182c2ad50a98d2e418a78ec4611e39429e0358289209d1ff641787fca14b0a6c24183faa1470e5c21250a1808214440dc4f75841e0e9c7ba509f8c1e174a84ec2ef01a9426e107839f0d82096212ec20f04ba096c1cb8300a09f083c827509985063d5a846cf2d08dd1656249908c8b0b16542c25097840e0be412444a9892212a2125c20704954256141839d07f11e5e351879684bf01d410783a704bd424e35184b69eaf083c7ab509180520694043508f81d6008a846c5ab0971422e248867f09513d5e1ce8f56a11302b430a504f8d82413a843c7151f1d42164208086a107044c0cd8166a0fb06f483e502780ee409a2c0c5810c29420624d80770b92131a3fcc0610ff141fe14f86d68007000c06a47bd91521ef2830c1bb20c106fe0df907d807a028a83dc0a501a9209e45d8827081d414635a905085b70b6c084507988860df283bc84d20b141d683980829e731a3479c50738f6a20bc42984b5892612d2838c45f1dd141be1078f568b4706cc051459f8b3e18242d1506d887e0b8a426c0d50f822132835c68f20d31acc36a50538a26414a833c037022612a40b3883f0f9722a43e546578cae19541c1824aa0cb183c2e550638932011c25850618b8a0e840c6503d80b240f40434089840e022282fc6910da941760898166a04f1ad424d8503204d3e161828f84a0b719ac3368022a0a31a448284f8789361acc2818f86a0b31a9c25b48ab80b21aaa445c8ab1116196a82bc20f04b9415635a84f920a7)) (q (ReplayFast.packedGroup 6 0x405295bc62308761dea95aceef08e5310e27484f1188544f603c913ca567201c41b515389ae454a6cbcd9702594ac634686d6a30f067c2d59186a55f198c3328022a55b126c2ac52ab83b2076c24c804100454aa61f782a2a54f184c952d0e70ab14a8e35b86d4a1b343642e752a18d6e4a827b3cf670df54a8614586d486e701241b9529f85021b5225cc05909713f863708fe0a26715bc0884879a26621e2284c6970a1212c294dc05904de4a6a94ec269253706a4043505b83b2076c82d5299810a43143d852978b1a0df294ac6b120354a4e316925ea0bb16941c08055032e4172948c6b704b54a3e2e083ac9883126c2b04bf588a211ca5f9cbf50a7214d45f94bf597ea14ec620528d82b207ca886c6c300f24432945c36d046d4a2605d81e0a50f051c1f781caa50b186c902481d903a20d2941c629015e1852940c61d238149fe0be8183004549f62ba85eb0b350dce1b9926aa4f70af418b527988c606140ff527782e607fa93ac463030207ea939c60f0b9d497e0fb909f8fbe18ea75fc5ed24bd3ad684f8560997b3ad465e84d11d7d49c6067810ca4df023c192810ea4db10ac90e526b8d3a08f2934c2510545499e1f4825305450c6638a83158632106c18a52658166498e0a09004a4c3097c0e25241888a49027d1c61923923e8a923c753248d497e0a0859aa4bb1a4c11e525b88d21e3292cc6271e1d48ae39d84390de61ddc45988b5102e201c915524d88be1e4492651f9866a47e292bc6c104b1495630d8f4aa4a7117c24252518af6047a7a4c21707a21b2c7a484831c010c8e22d8322a49f11040f4524d887a0fb4244524b80e2095a924c5712101491e0bc83aca48b14b4058524388b60c9c2425241827e079291fc6990471476609091d8a43f116c90f523d8c3e1dea91dc62706fd45ae158916aa473094412a83f6a2f31cb48bc5237887a122291ac7911eed48ce3c886509007209c40182c8a463189c8e9522f80ea095a90dc699046d3d1e7a3835c83c7486c7a081e2a34318948d0522d88823fca2a0c5410c0a18da915c2170592102c1ae52298e8a1dc2913c4150822104c12783130efe0eaa912c33507760d72911c7450f1d488615888ad116a202440387a905fa0b2413387209f6b1cec7da521f864e3cda90ec2b10595486e37b861f0ef9486630f8fa2a42f46f4419520b8a5a482a90ac7331e0d43de22c90f6a427039c18851bf8c4646fa908c3e5090947ae22380c903ca04c409e91950c16023404d80231fde47ac07c80b0a41b031c906520f856e0c84073871508d20c5a906c0c10045482e06d80b0a4130cac11482a2a40f3cac3bc51c3855e470a902c47124073c443bd519da33a14f2900c6cb0ee147fe312837ea3fb054c0e351fb866a479621a91e4a3f3115431781630e9207e41c8881d0fc547de34d84b0a3eb09647af87110abd47ce35e8258a3db111c8f651f184ca38628f7c83b114d47b63139194a3d703240f282e905c604f48f4c6990475479e36582411c6947961af881711661de28f1c6cb0e4d478621d86230dda1dea8efc22906ed46be21f831f235d47762ba85cca3b73d2c55351d98e660de28ebc241071d47560908478a3a715c432851d18be219328e7c14706f1473631291cb8bee0dfa74fc6cb0e760f4474f4f778ae23dda8e4c8b710ba18da8e3c6f31e3e203680582c8881f0cd4120840f101a0bf28e2c5d90c7d470e10a82e2a38304a40ef51bf866a10d439d8f4b02523d1c1af51bd9de63d2a8ddc37d2373107c17251b7890a106c17251b588be1e4424551b38c0a15028d8c14d08f146be22d848aa35b116c18b51ab82b60e428d4c335104d469e2fb91a58c4a193a8d1c3f1065e12328d0c5e90c9d467e35b8258a33b20bc45b519b8d3a08da8cccf2f0e76465e45987a70ee546560648ff0a3271a5c8c8c2e3231f0aec37c518d809642ea8c5c6950e8619bc37c4ee788b20f7c7735189809208d2695c3e50db5321e349823698b7189c7f84c599a56316c032806318b1316e6958c8700c2316a695c05500ae0164695518780ae136c35780871faa12e28c2c1b31ffd460e3499181807e08e28bfd0cf0a0e05e405150cf8a0e433a8bec1a3225e1fac0004efd80de3bf28bdc6af049145e608b8348a2ef00b40d49085a10a40ca8bac6930da9422e01490911082422a8b9c045022145c60168300861f01c418743dd833a0e0c1ee516b904e200c165489b805245aa32cc045047105963d787cb0fe61ec4103912d0706044c32c8245113605928b7c7eb0449456e024915aa2db1a2c880516b89ce12a2886c69f009a44328b4c0490d3a0dcc11d516790d216ca160c2c1084945960168086a2c70a3c1b6823a8a8b161c2a285bd8b7a1852888d111044943fe17c90fea2c3161c2be85490c29418e348850b20c5457e026910f8502443a89fc691227d45762a98614a2b70a5c349836b047545561ac9154a2b31a3c36951578d16129a7efc6a9004e3f7a8aac6890449430e34590c2a2a71a9c8a751518a161b5a8a7c0271fb1453619f83aca297132436d51498d5209228a3d0dd0f5d1b66348850f0db1451635480571fbf0be40428fdf04910c061808086a287145436d51418d6a140c36c50c1814e0be406a4301a1821ec212ec2d504ba197411d823906c20b3418084250736095a16ac2d506ca) (ReplayFast.packedGroup 6 0x20ec23b52e5889a2e3a971c16303e14b86330865d0ea949be937837ca5bf109479a82bb0cf14ab624e92aca277110c1b0913aa5bb41a43c352db8de2377a96ccc631ac24b5e0358256a5ab102c17e52d384620b9a968c36108494b3e235878ea59b1bcc6bf52cb829a07b2389c7130cf14b263a686789f2718a47c952c7889a3caa960c83b08e54aee09087330b3d4ac631781f6a54f055c0f852a588c6109294ec1530391432e22290caa537058c94cc62f03e948f6378923ca51b1c1417e528b8982157a944c3d508ed4a163798ddea5070cfc8a8526f883e0baa933c6f31d15491e1998378a457111423c51eb84520ab28efc4bd0ba105960308164a38f10ec8e3427f9b2e47aa12ec27f04b90c062678300a087017482151d983aa4a0a8e0c42f250946e602b929ca363136c94d508b89ca422a1eec26907b941de02f90769fbf01747ef4bfd8d122ff225bc059096d46562329246a30b024c9334ebf8aea3afa8c1c0df24dd45f6317928ca2f70f449155157886647028a8c44323bd43ee27890faa26f135c89b50ff8d224542861c05721fd00c601890c29e9f00e47a7433d84160cf23cfc20b0f3d44be21b8fb6984b10ec612511b8072455a441c28711054426032917aa093139c82450d980d24612869c4472329432e31491b085ab0a3c16a4f13885e3c4a84ec04d2211416e14c9182a09f144c86548a980f222a2803c04d200d40ce22e9276a05b18647f1c5670c793ede31092889f67187421985e50c763d549404faf9ef642a41714f9388f23fc40548f6a9ecb052c0f64f578876188c3eb8ef303be47647834d9781924902626c7931ec1312e3c98fa8989318ac30e863a988f0f6423b4c459f2607d2621c41b08220cac1724c3f888a07a261ec0a7005e365a61dc62f02b207d261cc0e5021130de196848a986b039477d4c3388d61e2a0b8c17108c60ea2618c41f082608a41724c2f888646e41bb4c258c460782603c73b06b912a60388ff8872b1eb40fb4291807e0a4491f4301805a19fc18086a3005a19fc2f090d309510e4e1ca84050725301628390ca980701a408a81b3031d2ffe2f385e50bc22f8a5fec35b04492fee14e906897ef305460e84cd182d2fbe345803920660d6c88d4bed80721a2c7db4be9805a4a62140c28105c12f9e3ab81a3205a1fba455c68b22f91d5e345912e8c271d4c2e9441d9eca1dea001c003181d0b8602282e080073084001868d04c2107483490e70f1d0096024923e80073084001869904c20b64012928b0c2648fc02683058092167a001cfe304c2184c012865f17d22f9c60387571892000c03c8c470b56136c619802b033e015483a400384c2184c012865f17d22f9c6038757186600ac624819f00aa18448278c4d0b9e000c3d780830992136c4548c46800716b40cf805504c23eec3de87cb1156311c89e906f05de0c141c08bfb0006059a5f3c1d90c22075c03a8f75073a3d5c2e581928eaf09cc60540258cbe00943ab8c0321b11d5e5f68faf17dd009632f8beb0c26098491f8049008a001c012804d1f9e2ffc07e8be70cbe2fac130875717fa014c6028c49187a2fdc62284e70352029c04191350f5e311c3de909d227930160298c4304ea301461c8c3b034a3fac41e4bff97d609840038fcf18492fae61a8bef17d609ac5f64bfd987e09d4625475797fe09d45fe46138eae197c1308613186e30c43468c2e986f0b6437f4c3184c2184c5f492bb2582184c7d98be8985f45049524c258c264aec2ae4be9986e2fa45f74c1f8ea60eca604c04302111d5e2b78c2f1fc60984604869905b2450c1308c1f04da09d46068c11209e4a2c6148757184930267f192a71fc609846044c2f9fc60984003923f186130269618c2e97f72ffc1398bfa980f30241398c069fc7197c5f34c359fc6416a618d2a725861454617c883186209bc1348c2e986330d41328c30a54f302c1398c1ea1b330f41398c30980709d46014c37a1b230dc1328c32a1b309b41398c2ea0b730f41368c3497d32fac1338be89fc709d41348c369f5f09c413a8be898072fbc1378c3291071adc95842e18d320b8411c48458d6e220a32fcc030cbe303435b8883181d197e32f8c1104c2098c4224c038cbe09846088c1f04e221166058845181d197e130865f0386300c7f1904f1f5e1a349514fe38cbe06dc0e182610c22416c7f1868d0a0e4364867505b9fc6098436d82610a324a9a601c26100ce01ac0368c031fc7098460792cb108a302a601c61321ce1582422c03f247d197e130905b004a010401f803b007a303c7f1865f0cce1bfc1618bf1181630543458105183214dc60182270fde21148ab90bf09921b5c60f4c0398060d2c1ad918b18493f8e7f186fea24b1a348924fe3981e0cb482d803d007e098420b84210df21a547f1505b84c24b2460792c720b64b3495786fd06421b54130905b04b64b2c60552af83b2076c95752cd83b2076c338867300454b1e0368c0f01f24b1c87652cb981a099c60f52c984c248fc60752c7820a303a91fc2d9247d42464209090a2c71a748b151118d120d6c88852c58d260a4c36b4f019e023eda25bc4d1096d4b0e14e9142a5833f3c2ae52bb860a01c47e792baa57f099404252ab80da010495584fb0cca12c295ec075073a095a821c2f90d52410a95dc613227a156295cc42d0c3a))) (q (q (ReplayFast.packedGroup 6 0xa9615282a301421b4a1a4c72d06914b5612083c525aa475aa18c25725ae01d40e2542f83a2074c539542d882207a2a15cf11115d50a68bd8ad8a84f45ec59d523787d648da9f7c15727dd50961368e209ecb18a422380cb1ec9508e03a811aa7d310c41628359069a4fa2a10c2171aa11dde3798776a83f0be4710541d88520d7a789c6f31e25506e217877aa83318a47be5417856210c440747778e761dda9b3c33507724d9a3bec4350ef94e8e32e869927450d4e402880f06a60b22a0acddf25f71bc497d481d866a11349e6881d071d4fb621993eca82704a40a88d02980f0854603541188ca502c385878ea81f0ee41c8540d8dda0b9a8d4c45323514f662298335105a4f62a05c67925921c443c74f3f9e7e20ca397c72f0af60d22a04c3b727994fcea0493f3176150261e683bb1789501e1a383aaa80b0c7412784611e89500e2168474a42311649085401897a14929ffc43524794ff61e5908d22ad4fee106820f05494fe621f848aa7ef29349eac62327a94fd63a99086a6ab04a4681473d88ca4d5239bc45907ca121a32dc7370e7a196a9f9c3c117513ede90e87d91f6d4fc622893aea7df115440c8eed071a07c411f80cf06214fb679e883327d70f342394f6787ca1232721ce431ece39029f4c82d11721dda7b3c6951ecd4f9e2288474a7cb05e43a99030a7c71a4c11d53e182d644529efceab27923a8a9eec68f0daa19a43a153db8d260b9a9ecc8b91e5d4f5e0bc9030a7ab4f1c79753d387a20f6c52253d18d6e4baa9e7c833279b11342394f3f8876188c3eb8ef31e7d4a6e22a929aa79719743a14f3f984a3cfc3bd510b809a442a9e4c68f0e854f1e45b87ab22ad4f1617482e527870114895539da73a3642165c42b05954f06371856098c30fbc6305319a6324f0232cc4450cb14dd6389803f06e9196609f865924814c6698c9374a7834c645e253bf8dfe377a2dbc6010b6d4ef621d8f17187a30929b0c4bd26c12c7e0ad8157163d4eee33786670ea94ee641188a6857b0af492253b78a563df29dad00b0eed1c4e1ba93ab04711c3e3878712a7671a3436a93b18cce1bea0c0c18102f6008a9a3c0750621318619f934698bf31bc630826718bd21964328030a5674acc9d751ab8e9246aa9d7c42b08e94a3611f928c8fc71f8c3e981aca75b278c4f380228cb34eac32c8374a7570dd434e8378a7531bfc6bf53a788720b2c805877ca54b0cfc95253a586ee109410a82af05914e8e15282ad00d63dca9d0c6f71bbd4e167888474a6fb3c44783511b8a6a446a8f8c6c90e4d322689e855e990b09c470c4c77990a31dc1388c889bf74df46328d6304da36426f5c6b1270931163178c4498f331e46fd91f1193131e663c826d04e637aa9cfc4bd0b994d769ae939916814e761338d62a70308549c0530fa61e2d041ed8a54a737328c71082651bfd31e663c826719054e661e283db14994e5e3c6878b0e164b229cac43b1e2d12fe25f855e86371c5418d53939ae20e146cd53918e2a421c3608312996b133c65a538f867e0ea297ac43b25e94e3626191dca71707fc0378efa99d3358467482f91b011b9e32e86e6a713182c2b053879f961b549c2c6b30f1d4e0e199880e991b12f42ac4c8199023232937c68d0d1e49ba3c4c6d51f961acc3c4538182420dd2911c70524454dfe9bf826f04d2353a9bfcc6104c6317a9bed37d04d609a4637537d9ad209d4630537b8d661d5433086d4a6d709049b5535383fe4d4c77d537984e2353a9bbc0b3267d4dd61e38a54a6e7117c2444c2f846630ba9b8d1f324ae1e229b7c06b21e14db60359056a6d70f146b1536986523ba27fcc06b1ff14d9e0ab8390a6cb054c0ff52cb8c524b2a9b1c61f0a721dea75ac0751d694d8685c85cca6bf0ccc1ba4c819902099c66452f59e2e3c1c09092f4a6bb4d741ea83bf16754d7652683bd14414d6e3c98d9aa60f11ac9835359868204541ba5357885e1de29aac7530f1d4d4e0b480e8a5e712f497985cca6a31b243b9534f8a561c2c37552b3a56649b29a6c4bd0a3d4d2e05981e0a6931b2c6be47078d963c348cf8d7c856b0ad438382fea68f093c0b853458f26361a9a1c4bd0abd4d0610992f6a67f3d04612533d85761092859c16f21654cee37982b105914ce698a8f16a66f3d5c4198474a66b05a488a40ed83fa03a607680e8a667058c317933188de4cbe77781f4a03b17b42ba901c8817188c3bd42f388160bcc1c7508f8f2630b2077c0ef211d4cb60ec83411e314cae311843b264a077a994c5d5039947d692591f4a64f09046b153259e823c1a3ecc8070fb14c8e0a38374a6431ccc3bc531f8c523c9298ec07504b54c6e09b814900454c661ec83c114994c5e399876ea62b3cb423a53139dde11d2988c45107b24ad461d4e71888a39c2987c3d707b22882986c44f08a22bda985c6f326131bfc7455307911e01c477d530588ca1e3a981c0b318494c0612083bd1c1d0afe20f841508460afa97fca5f02c6285297ec41f082a0dda620c49d188125ce5268bd102b22c2a1a1c3430e6125be4b789730cf14bee3798b7ca5f3187c3118ac8a5ef0d0401152f58e660df2964c75125914bce307855886270c4c9758316857f3cd415f8424a5e311442268b0aa5df011488e52e5889e4b92976c23f07254bae0389056a5d33cb423b52e79172) (ReplayFast.packedGroup 6 0x380c1328e269f873f0c255549d8bca18faa4dc15708aa31f277cc6250bd23be2825d395209607d2a4cc6cb078a1dca8e7c33f07c6473aa4bc8a126ad5256194843f21ed524e21786f324064ebaa48c7230f522202a45c3cd2915523e239948da1d620e2a45d46f23894fae21493eaa91318ac2ec863a9987330c27484dd1c910c0602c8300a36300ac8d852e388aa4b8a99ac13526694be630d92f897fb00d45fe52818d1e4a8215ec433250103ae07582bca1fb00d487e4fcd80de3f32449c4911125107630d841c9c7710b471d548790fa3122617c68f185d397e2e18e5ea6e333d49b88e16a90b10e43bc5445829e5112a41c43703c1520690c8a8a9bdf08c46f7547f8022001c06650b7841e42da846d12f16c938ee84681e08b2704cc2c94e11992238441348e3aa8fb3d0490c546d88a230ea775cf57184a107c7754fbf88a23efa72fc077098d393e3ef863c9987393c2688e5e995f3ae4657946d198551ee307860b2889326664c8c91099e324aa22d4450b4151e6307860b0b3951de6668d7f0a7635d2a3ac41908220ddaa39c63f28df3e6c23b4cd38a76334a7f4c20d28dd1c4e21e8fe88683002c1a0813b0e254b2e22292caa1b715dc86d547198c635f41368d60a54b075c952546b9eae21f2761c42d03c13ae6a358eb909a23b0aa37c21105c951b62678cb6a8d713742748eaea8d3178c54d54678bc629f2a32c179271d385664a82691c29518e347869306ed37e66fc8e1704ca325aa30c59b0b3a1d04258545f885e2fd2a2ed1dd04bf097c2e5545b82a631f2a2cc45718f919d6235867503fd515e106820f0551164e2bb8592a60b083498254459ef60dea3d6c62d0f5a07ca33ac46b259e49dc78194450ce951561f781470c81514e587945195c244bc535544f95ce1bdc58d544d867e512e23283a8a1b70d0486d54498cca19cc3805123a40611da2c9c3412245160e2c9858322b9497e217925ea13f18b484f81f2a7cf10bc9f353f786d64fdaa23c74106ed4e760a381c6a1e301c48784589a73a354a2bfc5890afd511633b866d0ea94b7e22192dea80f00fc7dc5305841e0a8a968c7d7225d43c68fa90f126092fce5f98c20a377110c8dd50e3876a11ca3a6c4650e9a501a6f7c143009d37b62278b1e8fbf1f7c0fa4c7d8c5a427c0fa436586ca4b4263dc33f21c531de63e8ded18f6099c1398c769bdb31f413a826b18ed31ee63d826d1bd931f663e8def04c609bc63b4def9c4a09946524c7d9c0237bc1348c7ca88717942f18a1ca88330c41f79150991f323c7078e1904ea320a647d441193209ac647544184da09a471f5429868204cc08f542782e617cc2e6540d8c364d5a9fbcf7b27bf0db42cf52f79e6a4bdc21253d38c5a20aa9c2c42f20294dc617c8e78a6cf1ccc9a9c42f270a4d5a954c22925514c2e22b845517114bfe7799218a56b18b42288394a4bf1144910d2b503ed47c622b9292a3af114c8eb51e78bb22b9a8e3c62d08a2497a8dfc60f0ac143ae42e863ea0ff17943b84fb78c563e722d9c62b0b6519d60b993530cea19ac3aa4f178656026c083854f022138e622b81d327a530de2b291f0963f44bc79693ae92b3118c61a478981ca3c821ccc0bb0dea3eda110c2211ec23e54382943d07322ccc5c38b0308ae103c5b18bbb25f610e4910923c881f117c61b43998442117c1cc840f0882122492783f6881f117c61b82211ec250f41cc895921d608847b0845f1f2a1c141cc943d285e256458f84570f1219849b8840f1e2e2dac9e4873b048238e23c4d3710f123c5e20791e716d5103e21a82b1081e509a4accad915062cec5918f1716550e667b08f9508be1e2c4ac81d508823d74244832d07324bfa4acc45f186e2562830c457187525661108f611f2a1c2c388943d08be1e2c3a6895907a208847b08f950e161c44a1e845f0f161d344ac907f0d960f9c83050eba2f62d5a83fd17b288e2a4a58fd42915d12566a178fa715b225644ab8a8316462cac5a684570cf210cc1588b1f07ce510a58fcad9163e51145104c37887e30da2dbc5b71e95418639d93de9ecf0ba402491e8934b01d42e6473787ce12322e4c2b1238d088622f832f1eba08841da848c844350f419791a308be1e2c7ca8f611ece2c0c5228b87155a115c39b8a4516062ea40ab8f6113422694388870b04c241fc16190eb0e9619e433d822d0442391a205c43b0fae3bcc612840b01665032110cd331bfe097c83085c90442388473f8e690fd2179c86e50eb948a2c0c5d48157031a34ca83fd30b16c51cde7d38737177a10fc61d8b6320fe1f827b3d43d065e468c22f878b1ec23d9ca208745285e43ac21f9367171e2a848df8a3aa6cf115c9fb8a01156e2a4c9b38335282e206a9fbd3f71e2e511e9ea8a2ea88b04a42f081590fc630ea78bc2b10866074c22983350c461bcc41388030faa22b43be835b1e2d510e39d86231e3e1bcca2188b5274e201c9f4933aa8871cec3798eab0d2a3a9aa20ca73142a46fc585543f8c52434aa1ec45d18694f4e7768819104e07c4178838ca78f188c9e38f1e963f4f4c59983d3144125ce58f8972a8770f1c0d7523788be48daa1cc45f0f151a7634e87429d7f18a475f4be7805a2f9a97fc425015607aa58fcb1f25fd50de065813d03c94fe622f93f8a86b17cc9cf54338a963e5232fc65f05d5)) (q (ReplayFast.packedGroup 6 0x23ba8ded1bd10f943ae87588b6aa3309946aa55178e763aaa960c3df0911239e2f285d911cd10161e6873b085e3d2c8f288b9080a4b02a8ac7430e76360a490c8e312424c7e0ea931eaa271cec6ed5071865e41c2a88cf1117e9543e06492caaa1710f4a85550d88d649da903cd8b18ca13746c84c6f89a231ba8a8c42f240d30c66189150aa170cfc1ef8378aa130cfc1ef8459075151f624d8db728fa133c6eb550784520deaa81d12f2a033d5431f49d18ace274248dc8c11236056447754ab98ea09946b8537fa6fe52aaa52c1d529493d3618f8f4c9cfb39f472e4df79cc237dc1638cdea36f10fc8db4fd388b63f4aa7bd4f72a061364a8084c90cd6198c24c86d31b45540e24c950109363672a80d4f7099a139424d947d1b6153f6313864ea9ef53dca3e8dc4a9ef53dc26784991b4153de24d8dae9d733ae426d84f109ce3ac2a7ac4cd09b232c27e1c0391f8553be24d849f0b9553ae2728cb8a9cb36846d784d118d935de31684551c9d194e314856f11c6191c49086530936126428f849b215603e46bc46538ace2452323c8e30ce2198c24d84990c8e35dca72865329d653bc32286270df2245428f86f11b4a36f429b8cd501e642aaa77c8e30c8e35dca72865329d617d4a72864ca9d7191c48786272a061932329c6471aee127424f86530bea243c3138614a9cb15b432388e31aee243ca52c6271e4935de0ea890f17ef15cc8074647893612646bb864717ee305c26586428c8f529424e849f0c8e53943228614a9cb126ca3e85ac8c8f127424f86470c2952966bb849b1b6e529426686431b9d35dea72849b093236ac6ce8c1509a6540c6d048e39aee126424d8d9d11c653aca3e8da309ba319c6cf81051ae935de47194eb28fa35dc26784d118de36ec0828d7c9aef238ca75947d093636b46d884e918d204146bb54eb91c653ac24d849929de367426a8da2a9df132c2708db0a9d751f447154a5893612646d584cb1b6d51f6264866b0cc61b4a65ac4e91969260e4a091f113053d067a09394a84f51f4897480f8412082c40752bb8c46467495b49d98f521c7a321c6431832540c6e148e393b2238c2fa94a493cf0c9c77349df865608a417348e391c653ac4ec86710cc615bc4f386f10df236f2471c8e329fa277c43e87d71de6309429d92b693bf53ac4ec866b0cc6126c24c863f0baa15bc28f94f70a39238ea7589d90c46509c4ec849910f621f477692bb29de17e42f588e313be126c2b79500a84f126c24f863f0c7a47142f2862d13be238ca138940a9cb53d4a7284990c8e305479254ff82424e52a7ec9d90ade53aca7ac4991b3d53ae4ec94f529fa53aca7f89e6aa07191479254ffa9da22dc3d58c250a7219c433184990df23692a76c43b247953aea7d85d50c4653fca75887d29d953fea7d86232a0621f4a7f5505887a122aa81c62329f653fc43d8eed0ac653ec24d85f90bd653bc47189df2a03540485554f593b253ec2b1862309361274a7a94fd13ce53fc43d8eed0bf217ac47189df0ab6540606780e522fa2502a7fc5d529db17aca7654fd8bea53eaa76d4ed0c7553ee2b184990936147428f866b0cc653daa7cc5391b4953de04f86d4a9db18ac316856309361274a768944a9d710ec3eb8ef326c6309295dc7d71de64aea4ecd4eb13b210eca7994bf13a153d629b8535267d3d067a092b6a9e718b43c48938a9d753aca52c499093e1894a52859b29e31ccc090932aa94b126424f94a4a9d717544e894eb087619c433186f90de252fc61089d91e4a19146ef54ef8932127c3eb8ef3272a3c1c09087330b4153ae24d849d29d653c44e985e913b218b4a7754f18936127431794ef927253b6072855aa9d72744a7589d90c8719246168642a9d7158ca74c43b0c7e21f4779923c8c87190c79254e781664cfe99f92b6a9cb12646d552bb9e0e4aec9ca4e7d9cfa16c469754e38a321b6a851c39b21451b9637086e5062d4ec632e93b0a9c31a347a154df80d641f2a6ec05309de0212661c05500560674137808690f3015443c4c9999863262a6cc4390de6186c3bd54c588823e4a68cc683298916b6a6c8dc51b7213546d745a98b5234642d68db48b5316ac2d48d22a9b737043b08d8c9f93044c7e454d9a9b236ec26c8daca9b313ac2698db0a9af1b2c3648b469e5710ec79592b6a9ab070c05154d381fe482aa68c05f2125531601994c4a99f1a8c25b54cd80b200a40d18086a9971ac436b424d8ffa0932947d06f251e22a2a64c055033a45927d6c02d1f59531e3d890479eb219fc2749046a183015c8604027804e0212a62c53b094d45962749164a087029c82154c3813e293aa60c69b1df152fe2b386f1083952f622081e4a9771a4c14982d9046d52e624183309a9f317c139826d1a9d302601e8c0888df1144214833508de38e44184401889e11d420082fe9f3f11443168f9ea96f10e4379841ca96b0f049e654b382ae3e941dc87e29f871a2c7e153c386da4f0a2d1c069007a168aa58c7eb22a94bbe14992eea57f00ac95f52ef85ae4bba7f2c6af1fc90b8614c82e0a95f00e48aa46a78d4e2222a56cfbb097552ae6a98d6304ca3192a54c039044d529e98a8ee49e5b3cb49ca54a58c4a1662a51c44103d55286307860b0b31121e21e9475090d527ea4f8c7f194e098c645549fa93e09bc1348df0a93f) (ReplayFast.packedGroup 6 0x12c22b6c56d0c950ee6a9c83b9076e2362a9cc8cf077e2642a9bc73b12bd54d639d88ceaa67114498981f4aa6335fca97c2c71aa1546660582c71841512e10782132895503ea8c8d648ceb0cd4a07431788c20adc18b81d5088e10941a283470cea030c0658022aa5b18b4a5f4caba9ea32aa785c16307761d2422a8f0aaa57051c77c55298e2a0c5aa93c1590bb631f2a92c61908a2548637b9202aa3712842b7934c9f331c547cc55018c321794a7dc63b25ff4bfc43e54f78bb618ea9c5cefb27163e4aa79c74f0e9619e2a77c3530ef9480e217920308e919d615b867489330adc24c83210ceb0c44799867505c550e63c89438a9ab04843eb93948fb71bb43ed54c59dda3b8a3f1c4510fc607d2a56c3d9295710bc7774f238fae3bcc9ca8f230ef1529604d81cea92f1cec1e69496a57f1c443858678a4d7138c0134f018056099402b8f010495387e1c383831c3d34a669883851a5102a60548043001d440677d84111fe121060cb92be8fbf1a2c95f8841220118e645688b71dda1eac9de81f686e318b43ef863885bf14ac385855c808b011416f837124d53bf635e830721460962007c00f1df94b7e00792dea683003c9a052f7801e4bda98dc00f263506060078180a167003c859540b801e502aa08c00f282103b600780ec8e1f003c3875397801e4e5a077c00f01dd03a600780e8857f003c15f52c9801e4b227c9c00f1f2549fe007927e9ed3003c7b44f6b801e3daa906c00f241909fe007827e9f9b003c7e64fef801e3fba33cc00f0cf1008e0078022a92b138c88d549180aa067404046a789261a9a882c6a500ae09bc0159491049644141e38086a20b1a0488287b0a923015c340826f00561fd43fd8f790f6608941e9808690f300b42688878a21f010427d84b0a21b0124887427d84fa4432848d091113551f6a3e8c69099a319aa3ec4e709b63672a0fc00f29894c7e2c88376a62b01ac14281bea57f00ac02a8086a55b22dc3d582bca1c31bcc3788b5ea15b1a3437d507780d60a340df50238d6e0a349b64027806221040134fe1850a44c2682c057257d3106a0b883298130a24a6a4be7a95a1fa2597c6c31cbd26fe98a81e093070f2c777459b8aea17a42cc41ed83da166c2ce804723ed078e21d80bb03c5248620f841506e9246e053907691f7003c06290ac91df345463281971a09238e0078c09004602fc0a848c19182286c1e68a1891830f4c1ec8b2e8ceb003c34c8fe08ce3002c81145278ade149a1e4c3c908ed19ae2288c7c8cc710b4a5a46538f261e32323d0e110f9126615b8321062d003e00786471241003e3188499001e1e4ca3e4499930653cc00789bf0c6219ac33186d309321e4c6f18dd7085e1c6c38b841c893b09bc5f3449b88ca1e3200bc0cf19d1003e00b800f0935005e323861b1241003e22f8675065a10fc338866b0cc6003c24280171e6e0fc436a823b1f72194c06486f905cd126ea1e92ad11de126c323892108be50f424c88c10bca526c62080cf093a1e3c3a988fa893b1eb4471891a8937126424d849d0ac61562956d43f0ce946d63a2801c983b116460e50b787be3e02495c5e5122900866078424803b117c3c740178cea10fc24c866b002e116c18f82b7064624ac18940178cea19ac0108017001e00747b99495216d310624c8c409fa733dca0f8e8c9e8b116c18f8f449e4b35bc6f082f919e1250606482e2920f055c6bb48fb91c6241a33ad31f0cea25042b186471242230447188fa9c9f22dc42e949c91f723eca4e8cd390fa321677994d8983b0f7c8a649d3990209941398e34927352ac6af47c18f8224e41318c848ceb25042b18647124219d492788ef0c5a238ca9046758932003c33a49d19e9617648e4498781ce0c524c1c56f128125f62f2863a92f3493c066494589aa13bc655494189324ab20ffc46303fd24e670782671c7d24ae1f38f90922b540415e490f8fae520a2d8c5370a6a335224cc90f124216c42b184990baa126c24e87150ab61e2430d80cf0ace260a487c5b10932529447189150aca17d448748f5865e0fc424f45b1a63e16c2473c0cf0166042a329c8e311e9190e19686528b63126432185b0919b10b4a8d45b18e0a126447189210baa16c437889148ca710fc8da46139b3e334c6de45b1a92218fa2d7c09d021d09361268852873310dc1cc4533863e3f4a24fc44109091266323892129ee1264a7d89d0893314cc24f854f0c8e2484a7b849b093217646e1877f29de239c4e995250a3d127ea7b849b093a3c842ad849f0ade24e224fc6471242186c299849d0936156ca7b849f0bb2549a24fc7151e4216bc22b8647124218b424d849f0b9a054c72745af8c8e248424d849f125617642f28987119a184c2e6897902a635da299c6471242186c38a94f70e0a126c24c8c1d1b72306c6d78da11e4a153c7908dcf0efe53bc6e685330ca625f2299c647124218fc44087a910f63bb42d88941128a18ac2d790f50a661c8a2d8c647124253dc316845703ea16c4a93c56f13a5549633586630936126428e80a10da9500e2289402aa4710bc91e4eefa8da3bbc5fa48c191c62302a90d4b711f5547e30e951e9f3f186c2178f9ea8fb1264a3e8daaaa3f10b47cf4cad89ba32b2a8ec85b11013e6e7cd8472a5a34b4443e551b889e11d2309c49b093e05e430948ef91c6)))) (q (q (q (ReplayFast.packedGroup 6 0xc2c332800d003e19dc4ba830b06ce1d143128575216a3fd43258fb10b350d9e4a6830b0cca003400f867712ea22fc185895f08960da41b38c291e69257e1da842d08e64df4419873312bd24c6399846686d3253418588bf0cca003400f867712ea0ed42168213041a1d4c1b38c1f126211cc9be88330e661f5ca7f837c86cf0d9c1b48ef892ef25341858665001a007c33b89758e86054477c494d861622fc4a683b512ea0f8c4bb952b0e6610b49be4977889649dc49849758cca19dc3a185f10c4a166c77c81b523ba192c7fa494d929a0c2c33286770e8619b44ba86d30c4a166c80d900e92eb17c433286770e861b724b5c3cd078226324afc7d71c892536107830b1ea61044a329277126222fc10689258c4610b423a939326a5245e10782130ea605e41d948c78bee3fd2185c8c7117e2534185891708a21134492895ba5ce4ada492c6f327f63c0c49249178c463caca4994e486172534311842d04220834185937d1c763cac05986ed0de20bac221899686172534311842d08a20c2c498847710663bcc48b87788617113c226844b0cda199433b821303ae3c0c79092df0eaa25dc3a19545259e0c2c6c1494d876a188c1e083d7079a31844a6896b12b6257c4ba496b9296257e227949292b719b4332809b28ae1b4c2fd9454929b31843368665041e08344a682a50656256c4b5895f12c2113c7bf944d1e0620c40a989251dda4a624a6c94d25d22522630ce0f18c241e44a692e988864c8283cc66d0cca083c106831d05493186107896b12be25844a4944d18c2054c49284510c5e4cbca014e0f8c460804707892308a2524a707c66d0cca083c10683250549231e45f8789003e00540c5846d118e383c1da944b0771383e311842d1c1e22e43bc95432a6a114477793fd1339383e216883b0fba2fd49ca88c3025224ba463ce0f272a048483c87331e0e22e441d8477003e00540c58623041e0ed4a2693211262110c1ec88c69c1f007c00a818b08da083c3ee88b9256e4ba41da944d2642110c7075079841a0dec83c83b52892114449292e71e3d5126311842d118e11cc4198ef328923bbca498924a8933c7c4b550798426083483c48c7a926231a9c9c733106653541bd5321842608348e8c37729e20dd27a9c213041a4c8a48bc733041a3c0caa1814707c60dea45fc33b117e0f64217847710663bccaa04911a8de522247fd3931bd10cee48b950d122e0cec48183c10cca19dc4758f530e8623fc39d83352a5e247477c8121122247927a9c91723a20cec481820d028e0dec3998f53123a244499049178676240c1e091d10cda19dc3aa89170e9236628e8c33b120610bc33686650cee474448b87550e9252d44188eed253623ac60f94490e8623fc39d8de4a893110ca24953d1bb9474619d89030782113421791d102a605cc475954d0bfe4cc2aa6c42f0676240c22683c123a2054c0b988eb2a6624740da9321885e52d44198ef91de64c82a99c62d2661474619d9533123a186c8e889031ea61ccc0a385ed0cca47742cf910f038d3d4e2178f53281954ce488833b12060f0422691d12a561ccc8a851d18676240c21788ff1e963d4e45c883b29690cee33286770676245c0bc8f5311d61144a99874311fe0f3439d952f123a45442f8861723ba166c32591d0aa67083c109820d07c64e3c2089322aa5f186ca88c42f079a54447a54f53867649e448b433b86763c0c475433b86760f8c47f873b076a10bc5fa88331de61de4488c61f12213cb67a9948891ef176463e433b8c5e10bca2581532a6504be0979305076a11dc4198ef3067623dc90c891086773cb423b412f9b0e379c3c9820d02424c141f783e1076a0d2c1308d511b0611dc01a8bfd106220cc3f688190fae3bcc3e4952f2a9a240c226812f1df20cec8d58916aa9b08346a881210ce61994aa6954f0df635faaa7c2c718495536336867712c23be43aa896b0e923612a97c20d118e22fc612952f256d4fee3798960a60b4c1404f93fb0cda19943694e0f8de6383a666d53119aa54bc666554b889a113c498831112ed55263168fa4a6fb4df42394e1f8bc21d243b74c1f83ae387a0c2c463041e084c0c28c1e926311442268930aa8f18b42f291ef8c3618ea4f4c9e9133a186c39d93569c8b4e54233c1211df10c46107821108ce0c4270fc46b1e690b161628826879711cc8f7877087730ee41e54e0f92c6231c1df8960879726344d483cb11a934c621c94be9a5334c47078d291a59383e1c58e1f1c1d34c67228e1f1a613f161588fc49bcf117c6f355458e762632aa1c73b125d265e39d89968adb17d42b64e7d8de6539270ec5a91cf9379e6f38e1d29cb1bc44b350ad84c23fb633686650da938763798de69bfb37f470e8265193d0c4607183109bcf303c79a8de7041a083c7dc86732159379e21e86650cee379ca8a894c9bcf110421e8665001a007c33b954308fe3fb46f3874329c9550e33993fb215b42b46bf4de7888210f4006801f08fe3fb46f3895f267e0834a2495309bcf199433b8743041a379aa72c20d1bce23fa010c211042610fc010547d916a22e4403883b0596101c2384d4fa8fa539249ed23d1279317e6a78c5f1ad209946ab5541a47a2442a9fc6730cca111c37c8fe8aa7b1bcc47b553b81364c129e7c40b279d54e6226844f12ed192e332800d09ea) (ReplayFast.packedGroup 6 0x348c03b80751b6a35bc26d808a8b0734246e681a50052019c678805300fa054c0e3858304c20a741438d991ade0594040458380fa37342c18d5d1f6235bc03d82650d6a13e450e90ff09da37027d8ccf100a601e46da85a909b641d22c1c00700fa4bbc89f807b0d6e43fc08440679a12160c037806700e601c46918c731b6a35bc0cb8029225635746c290791b9a3ec426d91251faa3f9283cc293207b143c36d45838b06357481e8dcd0a1e3dea81ecc290b06357483c8db522be35bc684903d18e600a40d284db228e449602b8082a0f3013489f503d81f236122c1cd090b0635bc3fccf851b09160e6c280f918e6099481e8db509f2228c2ab854d0b4a37846e086a90e323774892829d1b32160c3fc84ed20f2348a81ecd8501f231cc01a8c2922ee37048c3903d09b645846e6503d84ca40f28c3c1a3034a36649618dcca2ef1abc6c280f918e609947ecc4d71fb144ae6c280f918e60994015806f00e6348c6da91871b9a163c2c68d091bca44460cb81132221437686e8db48b07361407c8c730056099402b9123010e1ec47bc91551bca1ebc7dd8c290b4a3f942c18db4a24706a40d18dcd0b1e3422887c58d1a122ff46f251098b1a1d946f250c5a16e3782860c55719e142a68548ddca16f152c6e05085a2da36a283cc5c31b9941de3b48dcca04301ac01f825c9f8f1da46cc4fb180de01cc2d448a18c361cec4508f4a9f3f0f4c39d91970eed3e6e1b6912a9ea700b427390849e4f139c8bb47f785f243043fb91089df310e48914e45818248347b493e089331bc499f434788c2104c1a28347241a1262707c3cd0f09378e21793129b0710b441888331dda1f5c771819b03bd36062ea859c903b10a440e49838852260a0f1c62103c535b626d94f49a4309d4a644cb589c232d22b6c6250ad933ce22c90b68b3718942cd4c618a3641da144c28929bd30f614f94e2985f1354a684c2b8d1652a215fc41b057d0d4e218835298470b1c9f44c0d88a64b525fcc037218920761db881c93d311a49c849b5889e4aca3bbc4310eed26c6232940a93431a349d1499d878e46aa4cbc43926750bce22982f2915709bc455498d8d1a30ba4a7c465272d250604e85f90a4d24f6a79878a8e630d1c39849038aea17ac9cf48ffa27a0eba3c2cf9b0c751e06607875d8422084c22f84248bff188c108820d184a455c0598f2713210e26223894086133dfc4198ef3185a113c1088213061217fc1018425085e48f40068015003e006c3ae83891b863e7c2b893ac8ebb003400a801f0036185c30d91d327590e266c3866d0cca524c9ab941b0e3a375c36a829d06560e24a9b45ff9efe20cc77988311dda361c1078d71089e0be467981f70bfe03f4a0d87191b850e261068445124a22fa184cf7f10663bcc3c4842f12790bc60b18d2484070bc46f182f1040611f46c0420385e2083c6b68411002a007c23584650f0237841018309070a0e2c6ca8d21031206d423c86270f250c2622589a9085e11d44198ef3247a26c2101c2f108221e046f0846508d611a41068d5b041e35b422583091b2a0e144d4890306164c844da820302e10c263c983b5041e35b400a801f061625ec49989a9121209041c4838b0876188c4a88d211c72062445683ef1e9605c2178c7830ce61994107875d1bae361c184845f08ca1e1417886fb0662377c14e88ff27f50bc618487851bd2119422f820d08961044108836705d608346af820f1ae230ac07f832b01ea31d4679826505e11d766c3820d1abe083c6b8826708960c2422f846b08ca1e146f4894f0eba31d24a7cde9041e35c461586730cca03e467982f106560a6c37d88ff27f6377a178c9511296253c1788389085e3f1c7bf475d841a357c3568015003e015c015898d010a3f643d78db70fe640843ae8d251b9e170c0c9498d89ba13bc6db854b1b8525de4848991001a007ca0988d8804300846f34975876e0cd4a0e496188d210924afcc0d17f20be4611494d885a529a46ac60f0aa2172a467c5ef23bd22f636483ca8cc726a4229897a8c7319b423e84110cca083c108820d06560c841b382eb019203fc31c846b0c961b5462f464b92a2248c478895706d2255231cc30b0cda1994107897b12a2270c23289a90daa090437886cb1c65175e3af8d8c86d3159ca8f43678ce6199437c42038876186ca53835b26a505c60b88990830b120c6b841738bae31220b8c30b134222fc30e842d08da199433b820d0e860d9c0b8896b131a080c22686631c7620cc41c94a71de62174090948913d2307c22493cf030a05cc46785e50c7e4d8c4cb41738cca05cc2f681cb0b3e443c8ee418586560fca0b8c8bf061626841b3836902e206144ce85d928de31220b8c20f04260ed41ec81712a690da645f830b13420d9c30e954308a2080c1da876728b6512a101c30b134222fc1b395430c5a114430e88bd085a080ca998e3b294e405492f81130bca016c61e43678c3a22f421682032656503445688b711723bb442e883b291252d44ce898d030a24bc228862d2a8e07dc771805b022618e2185c30b0bd2253418588bf06ce0da44bb820f04262354990864b041a257c4b094271361257e216844d279a4e4c9be48d592be0f641e088d492bf083c10993210c9710443a983aa86d325341858665001a007c33b897506ce4ba445f4367929a)) (q (ReplayFast.packedGroup 6 0xbbc0388d5d04ba36d48138dcd0352020401a8da909c600b4029926b010e335c3d780430f7a41ec011425d985201d48868d5d1f1a366435b931d00e200d46d480d91b82138c0168059010a44643d840d9809a1adc01a8da901b231cc36d851509fe37346da85a900b23e3498e8d9900e23c9c7c18de48477330c13794b081b301342d28c610a32433c6e685a30b510136026915b1aba036411d8c730a320a2211dc0351b5200e47c68d2300aa08e442387b522863734273819f010508e601a8da922864a046e690491bc9036601a8da9009a456c6ae8dc101b24a4489e805100d636d463984d1096a212c7ac94951bba1a3495040d99b823614052c3071bc21c644228ddc809b013436d4063a58a3612026c04d18e6366461484c900c636d42818079227a373488680711aba1fe401a8da90d1631cc0d48cf100a645c2031c4c9006a36a40268c73005a366435b805900c64c74691819d20e9018e6cc804d18e601c4264806280e330a41378d5d1b0a012488e93e306060d8c78c406398e6016401a8da9005a41cc042404d841e01ac01e929105de01342d181150992141c01180d91b6a0294678805f109a12d2026c06b25221adc9b684611852447c6ae8d2322520eb402684c90a32141c6e08db500c601c2040c7f919e101c601a8da9096a212c7ac911b1bba21146c2404d807a083c03586b726da0d1401192911852447c6ae8c611b9a00d46d480a301b20d1c0268db527ae433a026c4b3099a17445a28bb5042e2dda01ac04d1baa00d427c404b98e60a7c6c24035806a01346ea858f009635748ad8dcd1b32165c033c7671bc9012e0158035009a3754348804b227e12c46da850b1b82019c6b782650d5e3f62033c035009a37542c78dcd009644fc6da85971bca019c6cc802b05163e34691819f1b0a3e147d88fd480cf1a2401591b106b209bc8b7404d806a165c6f2804d0ec63732026c58f006b020401a8d9900ce44246ea40359b0a019c6ea80350d4614346da4035810236140338dd51a1230a411d8d6f05060a3c639803500523574026869f05aa09f412e82391b6a01c403a82cd09ba33c46918efd032e1fda01acd85047635bc1418081051e31cc0338dd504e600d2147c0410a22070c8984035806a13d46f240359b0a08ec6b782830102019c6ea8d0917fa1fa43e58035073a31cc020828e873b132414184dd1b6a426483788a920ba348a01acd0917fa1fbc3d98205047635bc6c2803518e621040008de91a46065424190948477081c11d8d5d00ce3754133839d006a31cc68484f51bca2ff43f787b31a0913d62c68080806b342401a80811b0a0104288858d053603e40e190a1014603fc4a98de519e2348c0288cd717fa029c7e4439d847635740408d8500ce37541ce8c7300820a6c147439d80ce3754133823f00ae13742778db51b82152c27a87e90fe60e7412444f5a21e0202275c5bd098d0e762a68f24851f13240e180a3020a01b46e084d51b6908ee6c2804d0d3e0a3c11c8c29047644ec91f8ddd00ce0e746ea44b98e3a37021cecde90e2e1e0c6f040819b0a019c6ea8dcd0972366404080671baa36141ce8db5097236642868dcd09d631cc6848029184e1a0413984f51ade015c87d90fd0f621ebc0a98f790fe6071c112824b06960e041fa84831bd113d60338dd509d631cc1398d85073a36d425c8d991a1237340d284f1213201e414181c71f9e28746f084f50e363702286c6a50d4235bc6f0807905063f3a25cc06720ee37521cecd091b9a13ac63980671baa13c402c839d1b3209d43cb94cc873b019c6ea8d091b9a13ac6398d85073a02066ae804d22c602021cec3b500b21a8c25981a509e200a4613868104e6021c3d887af1bd23de47dd8483044a12e42ca834b0b5243f46b78283073a0fca275cdcd1b0a019c6ea8d090b06357427586d91b6a1da46cc8de905361434241884f10a61f3c3fe87c50b56348c0db909507f235bc1c08267208116ae03185ab21060e0404e83f88f8b37342c18d5d09d61b646da8d8500ce37543b48d990536143442787cf10961f146f484831a1200d402091211a4616a42e8811300c6066c8418bd5168a04b4133881c8a1b019c6ea86a3008236142ca8d232242143407c8dc1185e33c236ccdcd00ce375402084fb0ec647dc6f244eb9b0a019c6ea84eb0cab04146e0458380ce37546e68fc7091e0202045cfe71add02063b18de480cf361403386911a12022c2878583010231cc602888481033424033808b0b06370467880810caa433436c47f7a26a378232ac69122810206014805304c20a7414982871b3235746b7912306ae02043d881651ef2348c11290270caa3f646da45838a1e33c483192c319ae36640178c3d18e6448c2c1826105260a1c6ae83571fc9160e8318cd70d2243fca6590550d6e37846da8d6f04d21fda045c08b09f3413c639408b9b9a019c6788d0900fa014c01481a501163f54130829d05260a1c6cc8d5d06ae3f946e084ed0106160c3d88db51ef213e41128685215204227f2cd6f19e2014c8318cd701021ec43d78f790fe6087c1128223058619546ee82491ffa3c927eaccf10d223f54831850b2996415466b8de11b6a136c89c4fd599e23704276858320aa36d22c1c05301061ebc7dd8fe7226a35bc81d8de0811734246e681a50052019c67880530b06) (ReplayFast.packedGroup 6 0x36140138d6f21a200cc07c81050abd00ce6c280271ade22a42d286c300d6083c01a8da9004a375433f828501fe0bb4837913d19e20e0407580331b9a00f4684883d108e1e8c026803f1aba3eac6cc90b11a46016c449404d80d6083c7f0802302f20d14928403d807a168c01181190b9d00ce07f8285227a03ac18182ef20de0e0436182ed19e222a42d2806b041e00946ea93150b863424691811300b600cc6cc928f03320d140b380230f9a00fc7bc8fab1ab900ce07f8cd7014e00d46d48033092230a48108d5d040a1e72013c0271aba01346ee82911b0901360128dd50e3a012e32a8d84804f00946ea80271b6a012c6ee871d0e2e4312025c0251baa099c6c280271b6a01b4052804b1bca1fd411f80f919e201744488070809700d46d480251baa1d8c5f787651b9a34246cc829b037d00de01a8da90063446442540279b0a19546c280351b5200946ea80ff01f2335c67890bf206a30ba012c0311ade012c6ae8037004a31cc01a8da922da20fc7dd80270a0e0362025c02518e6012c6e6851b004f009c36d404b809a34248ad804a809b0094639804d01023702026c02518e6009c8938db5006e00c46b780351b523f9c4258f59094a14d429b8ddd05c2335a025cd99004e45a40334037a296009e0258025806a36a40128d99004e139c2718dcd1b824b0c6c24027804a36640188d6f006a36a401b8027009a34240458d5d0d260a5c7e5408b80ae1a2c1329090809b009c01b80251b3200c46b7915b1aba36140268063853a1a3c7e5404d806a36a46f29049108e1ed46824027806e00946cc80311ade015c01a8da9004e37746c2804d00c6456c332868f1aba379413290491ea63d3c41f819f058e1fcc6918cd7015201c2031cde1004e377436f80351b521a0c0188d6f0d5200dc0128d9900ae00b41038491184e01348ad8d5d04ca018c6f290491ea63d3c41f8847033e1fcc44487a30492092c394822505ee505c40d867480c700946cc804d053a018c33486d480c70dbc9e4404d806235bc01b80351b52009c6ee86831a12226c02b802d034a3faa013c0370baa00946cc80311ade00d401382651aba36148ad93df2975009e01b80251b3200c46b78057006a36a40138d5d22b6342484886871bca0db4a5d8d84804f00c46b78de11b0a009c6e0810319ae3f7c07e8cf0804f00c46b78057006a36a46c2802d004e45140318cd6806f00946cc80311ade015c01a8da9005a373401b8d5d04ca36149618dc1004e335c0268de1228a018e07a8cf0809b37340128d99006235bc01b8d5d1b0a4b0c6e0829d006a36a48738ddd0db6525428190dd107d00de6e68d85004a366414b86db1bd2120c7e04025806235bc02b80351b5200b41348037004a1fec3d988512372021c6e6819d1a46409c06c4037806e357401a8da9099213446da86b500c500960188d6f04d2015c01a8da9005a009441f88470f6a46e40438dcd033a348c81390dc804b01346da80371aba00c46b7826900ae00d46d4802d011633c4038854b1b82021408a8d230cae05942538d851a1214d414980251bb904560188d6f00ae09a401a8da9011601346da8071006e35748138dcd2092379408a8d0921221a0c6ee8d8505b23ce208ad16905263612045c04d1b6a00dc6ae80351b5215346e08d8505264bbc66b85371a3212946ee80251a1101360188d6f04d2015c01a8da9005a3f5c018808a806f00dc02687b1014b3d6405240d99fce36d2052c035210901c66b78de11e4a4522026c0311ade015c01a8da9006e12746848269005a46e46618dcd1a46409c6da80311ade445c8aa85911bc900de0188d6f04d2015c01a8da9005a132426884e709c636d46e68dc10d6a409c2a68d2322b20e0c6f291550fd21fcc122854b1e4900c601882871b0900c60528071006231cc01a8da9009a342401b86b71b0a3e14678805301b21ec47ac8f790472366408a91751ab90456137875681b3452c04140a59b0a013468480351b5200c46398dc109c602946cc88ab1aba01c401b8f8525de33c466b80530a6e020c5fc87b0814b00c46398f8d1a46015401a8da909c601c40268d09006e020c3d88f59205e37940528cd7278645b46ae40a5806a42f46d44071806231cc0268d090346065c6cc8f8d1a4500c601a8da9009a342401b8c29223e01ac6ae929105de01c466b87f919e2029c0408dc10a6e36148688de1006202f41638ddd11061324283891b1b6900c63dc88430e3200c46ee84c91105020661e8d8480e304040798cf10076370403880811b6a141c36d40819a46016c01a8da91852447c6ae868b0d6e4db41c0806b009a342425984cb014a373428d8c090102028a052c5a9112502060268d090d6e0724040851b20563792038c03b006a36a4614911f1aba1a2c35b936d00d60134684917f1b6a132c0388f8a810300d46d484cb205e01c641f8fbb1b0a41648688de0809b1adc107804d0b4a01c46398c6100d64db401e90cf1b9a4a4423085a9036643647e68efa80e303646e080351b5200b427180711a4601540408d5d22b645a46cc8de5033a1a1c04187b11eb2129c29a85371bba0a0466b408180e2348c06c8dc100fa1adc61480811b3236147c280a504b20e6c1cb8de905b652e2040c0351b52138c0ce826f0fbd01c606c8dc10d6e083c61481151f1a01d498e8d99221a))) (q (q (ReplayFast.packedGroup 6 0x54108820d003617fc3ee88b9256e1f6c4bb401b8ce61994006801b12c60334124870102323352109c203042608e41f78991002a199433b951484730054a9d42138042080c00a866d0cca083c10682a5067610b41f783b508e620cc7798f2f02e1081e216861d0bb23eda010c20300420054103954b002a379c10989a908aa08044994213aa72198a103c207002a379c484800d003e4c141f483e111b2504c4c84207802a003400f8451040e23ac98283e907c2230c0a89355125d081e2278c1f1e06080446583d9002a379c22483e11ae500860108015089619b433286770426303c96f951502e1008600a844b0041080e11c895104060054108820d0622252c227825d11e20e244a48207275d097611c895104060054188894b089e077411c8951002a0834311830b04fa255c4a493af1aa2015441982c7121d080e49180150422083412e89570c360a0410189508503114413e89492a4a255213ec42f002a083490184750dda20cc7f4840b088e23c212ec0150ce6199411c8951061654fc4a486fb259908e600a8211041a080e6f38203087e54fc17280b311e21bb499f4203802a0844106906d1bcd06a62f28f9c82331bdc4e140a58b623342038c0e52201005608c801500e219cc33286f91bbe029473e4119802a01c43398665065e0cb44a486fb250901ae45f890880b302cc806401580e20d9c00a832f065a120403540158472005431c8118802b06a473e801512c6270c21c923d116a1ea43c98571201e30dc4dd40158f26016411c83310f12097421783670c4e0dfc13e8411088a00542388203106500563368665041e005400f8213041a0ed44b582a907560ea436985c50bf6062a101c62706fe15c473e81d500e20a04059810920ce16042aa820285033bcc402842f050109f602c82390662189c1bf85710f1209742178e7d03aa316c79a80b301ea1e0c2af827d28ae0ed42388833100a3bcc140d23d12ce49b44c0427d8cda199428186d284731e2411c42458de23caa11cc07104720cac140423980e23f44122830b035208e2122c95104920c9412241a981ce06a2101c20f001a08346de8c711bb235646b5915300ae36cc935871b1b4a44fc6e840598ce6199437c80ff01f20414108820d00b2105c87692ab05d62fcc5f8951912cd016613e80ff00e2080c31c832b00b230d4140c9510616192a101c27d01fe03e4038820d1cfa080c2088c350502112466a8249061622fc32581a9053609744924281882203e4082866d002a1114142809f0502157c26390810f250a0607c828501360a6c10782130efe0eac1dc8d92840703fc07c8071041e3cd466a82031ad6410c677427d80e219cc332832f065a120437d806b80d62522038c6730cca09f4140832d090211f437d8e7d00e10a0614180ff05020a2416a428184fa0a0c140828e8527184c2d894f8851f03e4130828f05250b5614180f904c20a4e0d48330851f18e410980f904c219b43328677050a4b7c0b886d50e863a7a140c28301fe03e413e82610cda199433b8213090606a4140833105124b7c07c81a90502120c082866d002a1e4c85283f3013a070c48b84c711310a26108820d082e197a142c1a905020464198428188fa0a02141c20f041a42b462f42818c720cc213ec261041e08347f68d5f1bae099c6b8425d889e1144494424992c6242405d89c2848b25ec4b189c3056210e437b900d243108e6339866d0cca19dc4e4896f13c626246f6891c840f20cc779921912a906fe21c92190dee20320d9c9d3190237cc1368e0a8353083c10884690635059e23b8f110eed059639d8ea4823307542238f34822b1cec9a940eba42e11da06cc44318f5029633986650df2377c37889c312aa0c2418e898081171894919408787423e3a040c7931bbd01c66108f3480d71bcc610875c80cf10f49b940598422083422382ea80ab186c901404ba13a0c1201ecf691ee100de8f992570f0d00d611893408067044c02d8794804f016c053879c804b00946ea80351b52009c2748c7309c2012a013c0351b5200946ea803718e6361402a8dc1004e1ec47ac8fad217e377466b82dd0dfd009e0128035006e009c02a85211b8231cc6ea8033007a1c6c6f04033806a00dc6d48c73005a00cc0424055806e31cc01a8da9004a3754a63803718e600cc01380251baa00d46d4805509fa153425e84c11b9a33c4029908b22ca34240ca819f1176348a02ac0351b5200dc63980251baa36d402c9093009b411c425403f8166041a01ec053218100de6c280251baa00dc6ee8105097100de1488d5d007a37848688d6f006e00946ea8027112237943b18dcd0a0a036201ec0251baa00d46d482911aba009c38d8dc10a0236d407c8cf100624162019c0250d963752013c02718e600d46d480251baa411c0128dd50d9636143fa87b1004e31cc01a8da9004a375433f80331b9a0c043b187691b6a37946cc8de90a1a120c01e9165212206540cf8d091a460dbc84c83f51ade0e04125403d80ae01546b790991a4500ce3d880351b52009c639802d1bd200cc0ca808700ae015402c8d6f1a462cbc6da40338f6200d46d4802718e600946ea86c7006636d401e8de10e36370432485fd0b86348c69090f91b3100f601a8da9004e31cc01680251baa155c67894dd216d00ce42580351b52009c25b8c72804f) (ReplayFast.packedGroup 6 0x23cc038891f0ef21cec4808f370652536447c438783f60924485845f03a60c24038891f0c5607fc24b84950616054c0b1890507ce12d44158745115a45347a58900861707ec1848071123e18ac185424983f601c448f862b070e1274482830908ca114424b849318fa18ec124815310f60ed443385b30e8a118a1c3c1fb11da07ec1848071123e11ac31584970926092431d83b510f6219c2d985b50e8a054c1c3890508c745341e68900861307ec1844397892212541cb941a83f707fc7b781e924c6104c20880c5017e07ec23184b780e2186c30f89e488c702cc0388491092e125423189e5128e25c40e9862f0dee20ac42b854288c718ac23184b689fb05ac0ba827c83f74cd4074821303f512de05980c5017e03241ce821320710e762488495124e0e7449f44a583a6125424b861b21e9127624b8493096d07fe0ff807111d2186c03888e90c56127425284631189127603888e90c560c2c0e987891189037606e927488c7125c24a81d321e907fe27e815903fe23b40ad890508c64d92124c497092a18ec2d1887b080620aa0ffc4fd02b6056424e862b049207fc2488497092a186c21790f50b46304c60d81990b1e30020ffc153126a07fc4d545a98c363cb47a545a3892e12543c2840921e9165e20f80b0849311047f981590c56124424a8249127e18a430c8f51016614342cb424982a6092486a45978c76547429f4249849201cc24884931b3a163c6d745958dee150a27ec4fd0939164641d8c4689fb124c24b862b0b6a21ac43f91ee893b01c448f849d128e074c317815900e213f44f2449d80e209fc4e58f21207201bc0a9849d136e05ec13e80d70b07008c802427f8882117413f450d80e2159c4a344a582a640e2233c241072501c60388bf70a1a26f425289c708ce236c2ef85831216432c4c983d30e7610d43648773113e3bcc91e89c488cf01c42868583121612944e38bf7137a3dbc92c85f712ca264c7fa85630bba119c3bb8ef310a9160e038850d0c4a160c8e588da8b0701c428685830f1224d22c1c4a500e214344e3862f03a22fdc4de85df02b2188c185450d8f221894328864f1f2e50cc2a384910926367460b8fda896b125c24984b48a17189c86b81d51f2e1e4491994fd0a8e160227ec61f061512ce1968ee688cf12442498466894b17a427e807117ee26f42528627121612cc4e244a589fa01c45fb89bd0c9a158c36484a50bce236c4e286f1060e13cc4858f6f12c9140642f87dd225d13f63c891a089f34e5431190de894b124424984a489e7124424a861f233a48621d4d43d11d90c2e24b8493075101c627c830b09e601c423b8833106a3bcc3d384fd11c2179c865899909ff1cec9a844fd861601c492c89990eee3dbc4b444f9861601c41ec83cd11c249644cc430b80e20c2c3c4893e89eb37ac36944f397ee01c44e744b99de61f5c9ca89311e0d12de0b1929b0f3616d225ac30122cd127624b84930e923b8424e85b8894b36846e290511b5d01c6038841d88a20d9a0eec61f240501c620e81dd17ee124424a86f10c3e10bc91e88b510b614f42a18565016624343138070883b2fdc2488495126e159420e44678d9213ca183c491092a0c1a0eec4a5096a11940ee8c3508cd12d65fb89ad09671bc425344a58c4211341b1446797ee1294185c30b085e2fdc248849508ce2434489923d0de215948ce446788a212cc37881d3085e125c24a940326a620c4419873310561f5c31781df08ce2772259c4512405129e24884950aca4aea252c491092a24dc49f88ed0aca0c1a24ec86d10711076217861f0839120679783cd25cd1186257927c88930ffc4ce441d8de2467491e43b9867e0f8c8ca43a9860221a42da439da4321bdc1cbc8b510b6150a1c1c1d3092e125430387e703e90dbe3a9901e860b074c24b84950c5e1784408886906090d9e30f83638de2480a1adc6ed1e990d5e04e81c6868f10bc0e98497092a20ac41888ad17ea1d9c9ab433b991a1dfc80f431b8af20a1218bc7530ba10c4604e8108839702740e5430b8c460c2630f8912860f1bc495d4305892e124c0ac85b485a70e2c780420d85a60d92055c20d01550c0e2f294728603125424b881085ef10ec20e42ed87820f1c1dd8a3e85c336246c884cf1b150b6e21792c726ad0b562ba80430b02174c056807900290a4e03988a2814b0a4c052408984c60222018c065099a00c435542a9994609a471041eb81fa4e22061c01502a2030c0f542a593b222d214dc5671de90936032824d1fcd00f637093c0801b003401e428f801a3912144c00d127902a600680a8850b003495f4283801a53ca140c00d062d09fe006938a84fb003447d425d801a238a007c00d001d0926006941e8473003498d4181801a0602109c00d2165084600689b0841f0034a0840ed801a03b2106c00d0e1d080e006894e81df003407740e9801a03a20b8c00d259104be0068f928233003493f406b801a3da2011c00d1ed50086006920c803f003413f401b801a19e200ac023001b00341308fed002a0034107820d1f71003600680150ce61994a9f86fb1cfa35fa006c015001a379c21f8780801b01ac00d82030042084c006801f023205440b8842d002a08346a88d0306ae0d6c9be4119885a005410684751066102c216847510663bcc00a9215025d006e10988d91212)) (q (ReplayFast.packedGroup 6 0x5224ec2e305ce1a348c7421d885a26fa10dc21b043a1272309c7a317d9181e2fd859e896f0adc25b45ff886607822fdd18b278916e63c891a68b6b54bc5dc45b3888e50da2d8d4d9152116ae78f85a3a016223225bc71513d23d1224ec49d096d167630d92ff0c7916563eb8eea827b4dfc6fd8693270d032e09e80cb2979150e0ea844525960cfc21280b3055e2232297c40b106501c608f8014806701c4019402780e2009a286c071277913e6038865a800b01c400244f380e21e5225bc07110e512d6038888a894f01c443844a580e2222224ec0710f41125e0388798814b029430944959f2e43a42a7808a831f4cb478e818e89274f545d74491889e4eba23cc435297d118e090922c88c33d2c55544118bca526a206c61b237a551a204c73b1f85101e925825700ea43521d4c45907ca127a165cb1f0dea02ec89784070fb20b2a1c1cf7b06f90dbe2218229067e47421afd23d0ace43aa1a3c05b01a20d0e3eb8ef306090c26418887b115a11cc8f7876728190c1e3c88f60860b01c421d8623272a078491e8113005e1eda025c2352336012a181d2d120590c06365872083f751acaa340af87b20c0a038c78900e202ba0f6c4650ea60b52057c0af127e1434183414b8ea63072038c0af00e2187418480af03a2125424b80710c3a18b441488b7029648540f6414b80e218b4090814a83db02bc21d80af00e218743168495092e074441488b7256e02bc038861d0c5a125424b81d10c0e1f740f0830110fa18f441488b70a7207b44e2830508aa26cca8581fa860b02bc038861d0c5a125424b81d10c0e1f740ef8829116e17541c18153033623840e483ed03f73cbc4cc41ed815e01c430e862d068d072e2fc81ca83071c2c144414b815e074424b849509f104e6216933281d715e41a140718f1201c407589cb015e188c4a3845108122792075c071015e188c07589eb027223a4182943d128d03ae03880eb11d204e605780710922125409c89e52576129c99f94270ac6275c0598971013a0cb408840eb80e202bc248849501d61ccc39d89a302964e54090950b136e060c4568eed287a04e44f289472576129c0ab84550ac6275c0f885eb097a033ca3c855a830702bc21d86230ef604e60388138829701c4057843b0c461f7445c877b02731bc44f240eb815e4c94038845f01d630d44a340eb80e202bc311843b0ef222b4776857509262794897830712e2158c2b2832d241e275c4c585eb097a115c80f91dd02a607c4067855f0efe39a2057c13900e2247c07580af13d61784474924f1396279425b92631ede02cc0fd40af80e204e448f862903aa03ac2ea85750c2a02bc0a0901d1d7e1a6c0a590030b96060c0f684110aa21e3a0c1c0710272247c057901d1d7e1a6c0a590030aea03ac2ea901e815f04e4038857501d6175447485e713ae0dbc0388139015e251c0e980eb11d2179c4eb891f03aa18a42ba86150baa26dc22a8157078e060c220845f075204840a689a3066a1cec21a835f102620644138675055e1d1421292730b96130c08d43a9827201c4916891e830704e403888e9136e0f1c07585e713ae247c4e5818302fa1ccc206418380e204e447480af128e26dc1e3815701d6179c4eb891f03aa18a42ba86150baa1244249814d07ea060c01184c31b15060e008852f1ee23e2469a84ad050502be09c807101d623a42f389d7123e075431485750c2a40e40c18009015e0ea2206c4b705b5102603883631395052e0388139123e03ac2ea814a8273186c09c878911da18b40e983010c5a04e443e902d1225100e26285cc830718a40c18119004611821cbc15323b904e60758491092a186c1cb86292196179446881391e96401423c88b50166111c42d88c90b2a238209cd0cb0c36175424b849511a2178c2ec8f4b11ba23944568139118a074c9e9439d8de63be21cbc0eb072e1ccc1ce861b092212540f49263084e02cc3bc88b510b61bc42a14397873a186c2ec8f6f249e498c80e80b3138e25b437b8396873b493c4e281e9084e050430d85d5092e12541ce81d30c5a11441c1882b02a620c487181c8873b498c05981e908223dbc30d840324ee0e72201c5d913b910061db82da829704fc2c9924104fa05dc04681c6827315d409c814b0752476408c938d00290ea62ba862903aa07f48809089023105f6314857502f90e1e8de863a83f70e5c37b897081e317b46e740eb81e207ec075430b8bd6407a0ffc7530e7a15442e9417d8bd61672075c07102fa27ac07589c703fe09fc4a140eb80e227ac07590cb133d05f60be81ff0f1224fc28686f109e650fc49342d58f261e2a075c61b079a03aa0bec4b700e205f44a3807105aa272c2288071219604544d1417d8aea40e40c1817d1e4209f48ec858285ab12dc038845f08820754314857521963fec0f490d71ea218544d188e9024202b439d83d3004647941998335136e1d4c39e818707660b5446a4309892e12540e9862d21e90926a15921881e301c448f80f111da07fe31684a481e301c448f80f10ace244a078c1ff121607ec48c8071123e18fc43d8887101220ec79080cf01e223f423b84010e0a1cf41e0890483ff07bc1d441fb80e2125c24981ff03f6247c31583090492242c1c388ed08ba40e47818153120a16d4185886910de1024201840d1de6208c3a48391078a) (ReplayFast.packedGroup 6 0x1d5e07d875691231e3c6748ff9111e51fc0834883a9da27c2438c32f0c7e21f4779845f1dd21f9a437c32f1af51f9e30c94ed0ef919ce22f87530e7a191e3d183df229a18ce388931c8a670cbc77442c18a5a0b0228ec5e50bc628da1b8c45706e110462f28a06829b15bc6e14119882221bc3c48855023219cc30d814d0a3a05f62b48b14829b1044437878910aa046429985e507b210bc2398785106618b477987791e961ccc57f814d02f90466299841110de28e42278119142218b4217861b0c6207b4a978a4b14820f0416d814d0c5215d43c287331b0106660cc86468a67104443787890a6619cc441841110de1e2442a86310a6610bc339879307b211cc4188eed120617ac0a98dcf1dc618cc43846a38ad22b02299c673082221bc51c887313fa113c08c86a314210466437867310e6158c3188793023112de3f38532863f0c7c25b413988aa04e2446c61d1b05060e0c18f948cdb183c336424d8d5e093211dc02b04750e8e1d194228e270c7c38943659f220adc22d831f181e10fc1b2446f876e11ba445c42b28f922262289330910b0f1c70f48838bca15a458a92b9158121ce2b48a5690ab113c2288af28d4710b423a885510611476316886c82331a8c619846b097a03942ad81fd0a5a171408c851d01321b443cb48559dda2154771486d8c3621b2438ca1115e6186c227886c9027186c409486d885e06a2208c7890ce618c40f6886d0c36159c5878411178121be2b3867290db212c339486b8252412a42ac15312051d9663e929302a6033c3b2484b8ace294240dc6f128351f2630e8619153907fe25e856f03fd19ce33987c910362154228884a90ab18b430d863d110e20ec43e8ef3147210bc2ce877914461ccca2f83b5085e54bca5a83d7146228cc9418a169037186c33987c90c5a18f4443883b1efd1f2633987890f9202bc50847c98ce61e243e480af140d1f26339844f00ab1bc402a46738f12186c3398a3515de18b431e887b1dda3e945c48fd11f4d19ce31881ed0c3619cc22b862d103618f406980d110f63bb40fa88550f9218b430d863d10f63bb442a887d1de621447d28869a4322d9242aca511f4a2f023e4c2c30c3618b431e887d10f63bb43e48fa5134e0d0c23c8aaf2a1e2e923e4c2c30c5a18f443e88d7068611e44fc950f147d00163e480048ce71e245878a0d0ce62b8472792188ce71e245878a0d0c36527443e8ef329da19cca878a6a8b2b110c20588550b29217e2b7934290af152c81b485584520fe2429d48d08e92146528859d1451213e8468aae909b110c2ca484b885e21162f283d9291d210ea7689f29083288c89789f28e47495455242ed8dea1c8a0d5c1ad03560ed41e382ed07b601f49048b34907f10ac4574249885e092241ec10d02220384051482988723bda411c0211e512076a1f8ae0829311140a481e490370e5495a930a902710bc3c2481183aa5062406c5eb1f11097e7af825f0b99165677985948e031c042418d788ff710eca5f42a98552391a3d6c0cf02a61eb23fcc45925811fde2f585d08fcf1b0c89e873d0d7a4c743b14595a3c2165212fcf5f04bd1f7e194843f24211f7639e874d05091f6e7bd8faf05c91f6621f9252861715d418547cf87ee1b0c64747cd9bae1f2e63a826d1ae11f16a078c6a8f7b18e4a1a47b79fde0b8a34ac69506f91ed66878d471da6444466044bb8d5e12ea0c1c45f03050dc681b85cb02a617541b84035816200d4175404f836e06d402786388a673e9c3614281863e10fc19184b682370c7c2998255050101be037811a8f5f01ac0e7436586ca0b8a28bc5170a2a51c23d1c75319e51e86565954916491e7634693da823f107c08f8fee8f37149428f86911f951e662f58db88ecb12f43b24797897a14949a68deb20bd0c3e18790f08f2b17042a5801c8f07434464447578eae1e0c81b478b92423ca23c1c4a905561acc341478180d201b48ee477d9e962a523abcf5f0ead1da677987d7184a476a0ffc55b217207fa3b2c55f21721d8e3bf85d28ebb12f4855457985ce0ba4114822d083e3fbc2bc811e8eaf1a0c35a82aa8e87157c2ad877f20c91a0e155868305451cbe4478f5f13491b5e35b86d68e53385471e470f9c423a1c1338dfe8e171a5436c45898b121c2c13593788e17355c1318d688e0336ec6c6826b1ac906460c88c5518ca069c63646fb95e235dc5c546e588b60adc21f8f4d0d321b9437c46d9a3220b9a363c22925fa3ca2361cf5f249647cc12b92571d6900f634c82e9007a1be234cc2e90d320b8a2bcc5790e5e4cf400d46ab9e8e1df2343c6871bad1a8e7d48c330e960a1228ec51d0082149234fc2830f0d1a6e3188c4c8d0f133c6db46838d261b4a1c3c62d070d1a066e5859e8aa315442de467f8cfe1a042678c6e8d0336c42748c688cff36746d184dd18cd0e2e1c0838b1ebe359233cc2b712c119de22893ea85f30be46b343958c5a0e52169c6ad0d160b4a336c18703fd0bb6176866c8ce73d2c57d42ed85da19ca33ac18702fe0052339c3d9079a28f2331c30f0cc519b61768a4707a62e92332cebf23ee4072331c33f07650c7615b831d05c5197e65e8cb5195a3ab232dc60b0161024e1f7831d0452024c93446578852502232ac88710764faa31cc1770c71193e8f992570039193638291b48c9737ac872463982da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4c3a5874f03ea40943f08ef324aa5364520806f145506e6316863b10fa3bcc3eb91f101a60344a2c80fd002e237ca6c8a2b060a50fc4fe40fd8bca03f2037c32d02fe036c037800f181e4b7c25687410b3d05fe25e85750b961d2c2b7885f0eba0a1425687410b3103f6a4d862d0c7621f477987d728b2054c8f880d301a2033c22b80170232536407e85630ad205fc4d78b69178e117c182832d0eca3d74559417f9de649540ff814b176503f677994d90fae005c07e89af16d20c14a1f8ab281fb3bcc92a94d902a6005c08c87530e7a307442b8b5f065a35e2012cb8522ae2a7200bc5670232005c07e80250ade50f42088798802f009408c8017065a1bfc378814d8ade36f200bc119029a11040ea802502fe17542ba943f1ff618a4a5186ff0de209f46de80f709861854677945d0a8e005a0a6c0fd004a04640bf943d0baa18642ba85e513da53b421d86f1116a22dca5f84bd0ade407c42d87ab0c0a4e5429e8121094249f47fb877f029905fe012856f0bd639aa01ec03d247903f607e86190c5a18f443e8ef302fe179442190cb04b905fe07e86190c5a18f443e8ef3023205fc19681b924322d44a4d8a22837304640bf832f01fa00942648381097a15bc39e871103724c746d6824d1ac905fe07e86190c5a18f443d8eed03de009408c817f052a117c774864f058235ec28b8d7885831e8450b42958c5a09747d284791701097623c8a3083d718b44218fa529da2a5a0bfc619004a12f42b781b902a6061c0bf909f019e156c29680150132043a0dcc7530fed03f601280fd0c3218b431e887b1dda115c1ca80cf03ea054c2ea81858ade4d8207ec61908ae00942b787651b8503ee2f185e5141d00f621d84fe804b186408c8025287a06e401e85d501fa15d40a985cd2866370a01ec1b901f61b6c08c8025006e07ac01e845f091206146e18dd70d4a50cc08281031b6e31d466c84dd04da453a0f5c11908be009401e848a837300947d340fb82320094a1e8619065e03ec2ea8f951f4e03f41cb854b1ce503ee08c832f004a117c7ca8f5d0e0a48dc9fc863f11021ea443e8ef305d900f631f887d1de6109c91e40258c32046401285d50a3a00f436d944301f6193c0dc8153287a03f20dccf8923ba1dfc380854d19d2120c0828dfa81f715d43a9873d0b9644f42a58700807b0464a1e80250aea14742ea8619023200f43bf85cf02a603ec07ec5e30bca283c6bb8a4881f7175408c851d007a1dfc2ba85cb0a960f94a6d403d865e15d422f873d0e5e35e422f878f0e9e1d2c39e832f20e233a406d80e10a9a03ec8ee800d007a0a9c80d8680807b3dec34e859e804b046401e81eb0db603f43bf802503720a546dd90cb07ee175a0dcc44103aa06e414a86291ff63df486b8ff10aaa19b412e40fd8882117c39e878f219603f20f5c119065e11040ea81eb058218a47fd8f7d1fe209f42aa82f9811e043a160c1eb052b151c40841eb8232117c3c78119065e0ea4774844101fb0754314943f1ff620449db8349058100f608c943d052a1b6c2ba863f023203f43bf803d065a120c012837103d636343af8dba83d70464327887d1de6117c30c810510ae04f40a982f928b207aa1b8c7050c7e21f4779861903721f9c294945906e2054c47f403d807a35e20f5c87d1de621ec77687a1108506e622f8646807b03f43bf8705052a1b6c2ba863f10fa3bcc30c81190a9e152c42b84b7037219cc0c3817f0fce0dc429482f9087e008401e8fef280e041a0dcc1530b961b6c31f887d1de6186481281b903d60dc4a3882f9a9da29820f5c63f10fe1f4c43e8ef310f63bb430c88430df61e8403f8c8f076a06ba07ec2950db618fc43e8ef30232117c30c873d0f1e193c2bc853f065a120c37f856101fa041417c8dfb0b8a1b1c86d81ea8ac336fc6dd87171b7907ae22f878f0aea03f4082895f05f21e542e281eb0ac201ec9db867c85f333b417c8dc88a7f046414a873d0c9e1b6c31f887d1de6117c30c853f0d8e0fdc3e087cf090a10fc88346c79e962864566949b165914fe2bc82950db6186408c873d0c9e15d429f8d7919d235ec07d854d0a92303c30a85870cfe2b4c50e949b166d19f6141852d0e82511400a4579852a1cf431f88810f5221f4779887b1dda210c3d086cb0de21c9a29fc43d0aea117c2428d7928e235ec7dc80fb0f2a3dec1b6836b2712168214ac119287a0a5227fc43514cd0a5608c829509fd0bb629f863f11021ea417686f1186e224a29fc2ed113113fe1978d78895308a401089df0e161b1a14ac119065e15d431f887f0f4e1f4c43e845f0c3221bc3ca887120e212a4382877f0a9e1d8c1b881530a5210fc24283b509fe02cc083807d052a06bc20589ec89ff1f5c3b48c2509fe299a294c63f11021ea41768add14c6245450244a9823241c4438857510de1e5419782610c7e21fc3d3845f0e7a1e3c3a2874f0b8a1d5c1da847f112214a407b80fb01c215242548c0f18b218542c085870a7e538433f876f0ee219f46318d7522e2318c68181971a2514fe60782e7045615e2294c3b50f1e1d1431f887f0f4e21f442c86192712158467485291ff2223c0838013000e02cc0a8853f09424c5c2d048918dfe224407b8549181e18542c394769133289479789f091272d744958a8c8eaf117c39e832f0eae3cec22f832f1121) (ReplayFast.packedGroup 6 0x53c23581d7002e0aa415b80e3031e07f21e7c99d02421ccc92343798a2e2cd2154c14f260e005c2f286190c621e4c6198fa927764b8435c801b0df20394395872d03fa054c25b862b0c7621f443f87d3055208a461891bb076a3c52154c44307f20f3c1bc8c0305510f3e2ca8a7a829f005c9078619079e18ac2ed863b10fa3bcc0a743cf8c32159c1e7433b87f234520f5d0cb03d50c7e38983eb063d07aea1e920f067618642ed862b0c7621f477981eb0a3a056c00b832d031a344a28ed4ed14d10ceea1e8017067612b61768a7088c718ac256846283d718642ed862b0c7621f4779887b1dda030c0f5403d94e22c04956803c867718b419d44a1857a128427fcf1d0642303a250c2bd2196128415e801709fe12da28bc567092d13fe30c85db0c5618ec43e8ef3088618c40a792a502760ae4076c33f01da0df4625873f0e820a12261cef30fae4bd20a7c61929da130a09dc22909fd03b60a7813b030203b227fc443254a0ae4232833f03ae4cf4119823102e20604967866303f9130e54c80c314d512de1768abc892f0f6c24b44b38c561864256d52707fa52fa250c4b3057b483ca1f82bc89272bec0618b8288c3186431585db0c7621f477993fe857b005c15e8461057a176c30c862b0c7621f4779943d29da1c8a230d43d09262af215ec2bd08c2118e30c862b0bb618ec43e8ef30079118630c862b0bb618ec061887d1de61f9a15ec46310fa1f5c779846116020af453844618c5a18643fd8460892f21fc3d388810f521b2c392922320fd122e064832b07c208a47948921057208e404782532411013602694ce891330746798075031506c60d88880879f2c444838bc28753125c3df438b865e0ea20c7d347031d0cee30c833b02ae159c6bb433b8ff62ad212ac0e104a9097690c925516c1030e22b9526802f030c34d8016834311342288b08833310b430e862d08a2068431d8785033231f208cc56917a503ee215842d151d030e061811901f6005c2448872823303ec061833b1456005c1008a110c5a52da061c017040203ec00b848b0186046457287150716097208cc01701f6122c061845b064e127c07381190ac6043c18c90a7210d0466316949d023221ec77694b7079d122e00b80e701f6122c38a8f9907162b9412ec17d04b9122e00b80e70bca03ec30d862d0c7621f4779949b002e4fd45598f991e3e2da2201ccd32a8d046630d8118879f2b947d28b68834f2e9c15e8ab2830f29bc8ab8afe80df01bc547414b889a0d9a07dc017040203ea08bc42f297d03ee0d38187022e283400b920f140a10ac07d93f5210e1c541c58a0b0e8a283c22683c11179045e0c381a7002e0cec50286f50ace116ca6c88b50f52478c5018533029602ec08b89ec829722dc07d814a84bb536445b885d09150956048810e830f069c0c3856706761864316863d10fa3bcc40d8850830f159c316833b002e186431e887d1de6097412a818684bb167444140fb891203ea0d3c1a7015f159c05741a784ba069c1e785e5052a21f477992191039069e30c862d12fa21f477986191036097412a83cf0c5a18640d34389888e0adc06483211eca0e24799869923d21be43709404834f21ec43e81a71dda3bcc9658fa5019221a20d3c87b10fa3bb47798fa51e962e920d0c42d034e22345fa87d5034253120d3cee5085a22340d38bf4879f097400b833b04aa0f3c20185670917039c38a863f10be03ea201c87d110e1f5c41d9451080611da1e7c6190c5a0f3c7f144898e2a0e2a1e7c62d079d118e2b3949c88234fc4543440387b251421e7c87b10fa3bb43eb85e51f4a213c1ec862d0c32526c31d887d110e1f5c41d945f109d00ee01d80a2872f0fec6cd834991820f3c809425d84ba095400b8187864e116c24f90cb030d09569fa801683631ea48f14187822e0fda08cc62d064e116c24f83b50aea18a41b890d704aa061c06f8121080613142ea807b0c7601f40d84117864e116c24f81d50aea18a41b886152472037c8c185470629030e22081d5064e0adc06483490cf20e2408c86e5297a045c11580df01850e2e073885e86e31104a518ffb04f90d2606483648677483c00b430582ae115443542ed8bca159ca7442c187be1c4a12ec017241e1794193825d052b159c31f425d90f621f47768ef324324954a768a63150e18b47d28ee71511093637882f683ff159c7d141b9a32e3d2a0c1ce1b0c9638620a5c61910ba20bc2a04119888203241c48f67297903f687594d880df455c5af40178c36005c08c943d00de2bcc3168a390bca526c31d8b8d10fa3bcca6c925516aa2e1421f832d0f4619cc1ef814b04a608a49ac84a880df186c0378017023250f450880fd0372240c0a9902503fe2bfc25e856f0aea17ac0bf85cb01b6003c3a5874f03061d041428edf0035060e2f5857528f2167c19d84ad030507fe7a58f1b03fd06e6a1e845f1206054c0dc87d103fe2bfc299867283ff17941e993d5035a118c53741b99de64954a6c8aff09662b9207ec017023250f450885e5162a05f4364949d10fa21fc77987d30f4e4954a6c8aff15ca0cb407e8ee716120f1c0d681af0ee6048403f873315aa0faca8340fda87a28440a9814b16120f1c3b88745003a40dc42b838a80df0464a1e80170c5a115c07e845f037217542f18a57097a15d448185cb02a6)) (q (ReplayFast.packedGroup 6 0x14e22880531456524c05b862313f9014e22888df085e47b44fe86232a22290419f844309fe28e47bf8831106620dc77687d71eae130c40081df076a0f8410a84b9143e296c365862f04f607d40fb8053015f044c2864085810a1e245084085949611340428a2b29264ebc311883313fa3bcc0574085949647b44fe80c314723dfc41888331dda4a6c04240c3a3da27f43118a4b085e0c84a5a95111066165452040b9806602e420e80c30dfe035c30f842f247a0d9c45b844f0f5621045118a0701ba0e741e68a3081af187c1008a050de20e741eb8a03064a35fa061d20f085e48f445c883b1efe256450340b98066187c217923d116e22e43d5883b1efe02e406194b51465030e1008a0b089a4f349d783bd200228145018443045247b418e934b13d902e645c883b27cd02de22893f11e2620cc52088050a8502be8658777148100ce52a80af13f200cc3c48a0c8067294430f843b29da22dc3d581df116a1ea445987a7115a3bb4378933f016e02e40599427145222e40e8920f146a115c2b880d7018615942988a4f0066286c195809f0216033c0fb81f10c5e054c5298753119d00ce23284571dda235c36587210e0a1cf43c78a530e8a18bc0fa81f71056057c01982f50b4e1f0c416812d06aa1daa061c57108ae478c50d832b0186294c31780ed03ed030e2b8873d0e0a1c7c36286c9149e17bc06140d794a21bc4a7688ad284e28a445988b50f52483c51a857108ae1ffc776933f0166291c94d8a5301ae159452785ef097a0524195809f02164d3429280cf0d2207c40a992f306364e7a0a4ca47146a286c36183f9078a09043658e2304f244dc39040d7a9da22d43d486f1284e28a48f18a1b0656035a076c0cf186e530c08540d78ae235e2061c09f280102be52886f123da28a490c88b50f5230dc2b8900f149d021625c8a5a80df548c52a4029a9b22d52012c0252196035a012c025007a005c06180ed00de0f1c0ad861b015e221c41d887f0f4e1f4c43e8ef310f6219c40c85db0c5606b40d78029110a053c3a48abb138216ec83f8393256e1cd439c808480df00f4012861b0186005c076862b00de2f02076c631179a2b1c5ec843b1dc203b41e3844d106a11ac79588450f4e0b543a2871d20fd030ea1e861b002e00f40128149015e21fc3d387d310fa3bcc3eb887b10ce20642ed862b01d2030ca4d893b14de10ec9ca8779256e1d241e381270e6a1ce41c985bb20fe06bc042c6af00ca137413680850f621bbc25a40c38c3602bc43e8ef30fae2c2455992b7018630943768b8d01663d342018b6882932f342f2949b0301046e3a488a081af1e2406b40e982b6056458440d781ae009400b818d007a18c40d4862b0bb604bc0ac814901d2046a0a4c62b08a221b2074c62906e2434c86b80511a3a1bfc090858f0bfa347c68b84c90122438462b94b317d245ec5b440d7804a00f400b861b01ae176c057887d0fae061ca4d81a681af2f345638b1b01ae2ee206ed03901ba3c840bd827d029203a20f0c85d23dd046e2d48bac804b046c011802482370094865811a83af10a41e5876f0e3a0d4a0c7c4650f1e4a341d9411b8c36005c01e80250352046c057887d110e3bcc41d94d9031e2c3c5728f7f07122bca0c7c0af10f63bb401e8631189a063a08dc1a90c3602bc43e8ef310f63bb40979527018645f41fe80cf0ef616a4870811b170906a658d840d177104ee2da8b1a825f16a457f40ed97b2066458d4025807a005c30d802501da02bc43d887d110e3bb4779883b02762aeca368a6f03ae04bca6c8f7f151e3c7454e413b8c36005c01e802501da02bc31581a903c221f4779813b00de53645b7413b867e04ec22184c283c3186c00b803d004a03b4057887d0fae455c0fe8bac8353186c00b803d004a03b421d8631189a02bc43d8eed0c56063c58788550351063ea3680c3172503b630d863117b22b1c0cc8b1b27aa2ee40eb8bd907b20e745bd813b01b20ae422180ec80df17940c74025a87a186c00b803d03f602bc43e8ef3004a01bc53794d901862a3c1608a9c80df0cfc1ef843d28d602ba012c61b002e00f40fd80af10fa3bcc3eb81872a4e030c1fe8025057a078405994d90ef60d6c03742bd807a04ba0fdcac7030218b47d98bb9087a0f7c19f81fa855311543a48c44830350f458d412f8b522aa206bc62d0609008e06e88b101ae04bc2c180230826031413e8181222902be31594f6807b02bc01e418f831e18ea0fec3d9122107ae2b381eb0605063e2c88886829f113422494b481c70f7c879403d8f1200f4071818f219618642ed862b0c7621f477984b305da053a0c7c03d01c6005c865818f095900f63c482a901c600f40fe8631189a186423084928553038c01e81fd002e2c441548b708357039c0d542a98c5a54020fec27f002e1bfc0fe85db0c62159c3788dbd1b8e09762b785fc83fb005c37f81fd0c5a513c2b38dbd2946040c6bf41fd8bca186431d887d1de6097201ec789007907ae37a91b283570c941278318807b038c30c801708c600f40c7c62d205a21f477994ed0b61053e90c8a6281c70af4a8784a1057a07ac0a7846b0886186400b85e501c60c84195930707f2063c315863b10f621fc1bc88190fa61e9c0ad81fd164e114c44283cf035507f619583c3035e01f409e418f967e159c24b949c81c7) (ReplayFast.packedGroup 6 0xac43798263069a308c8b5426390060d3c11d424384860bf4350827684774ed416441938016001c0c941bf81f23c8201bc037065a0c9c19786ff25f606fc1c4823b220e03fc082826b04ce413c139827504c6337471682711c6109d697d86ff19b635541388e0684e74bec37f8ce51d323a4c138c53716fa45ec5dd426ba1a20eda133c26704d609c41318e3284d738241358df084cf3a7470182671c4d08ee01b832d065e09cc64381bf0dfe4bec193949f0d6e4c7436d904509921a3c11d4273837e00dc19692fb0dfe0cbc193838904e608dc11a865d000e096c136c26d072e09ac13a8c8a872f38cc1348cc687134bec5918b3316962cac30f82b10e764e9c05980bb29462a0a139c38904e609bc1388cc684e7329c1398e9c8713380c704827518fd06fe0df80378f2600dc1958389282900de01b81950f260e5a136ce9d194e09b4713419f9a0e34040cf8c54830f061c574423b9b2631c468f8ddb047635621e5c07703150ef66de8dd109c236921dbd13d061e157a1d2cae9030e2c0a1c9c099012200521c4c32b0dfd0de606392d286cb001c0a8435d8d6a157a0bac17502d600821adc09d22650d5619690f6842702541094353838a0c7604d937486370d1409a9114862305bc36d4305a02e441c083428f8d960f4414742f996660cd459d42bd813a0af217ac6cb1d390bce1ef833f28c61b5495186b319e5082604f8208857309541b842b381363c22147ce3f190e37d20dfc4830441061e10b8ad882c30f340c3414982d202540df41159796058c5f1409380d6071a01bc033006e0a3c15c8bdb022a2f3c0b08bbb1b2e110c56482b308d20c84996814901260ef45a542b3857205845dd8d97159204545e78bdb17423dfc41888331dda1f5c94d9395184a2f9409080b303fa2d2c361824105e5058615c8115179e05849078ba082c30cd45ed83b7058611440e9842f13c222bc4188833104e0acc7b7846f159205841a1411597b6114421781151776365c221833f07c64cdc564411597b6114417a92f902290bd6869861702290ae66268bdb08a22df497d8ba1292626d493292f8851f1e2458e422d81c20052113c4fd0389087619f9322841315bc08741dd81ce05be2b785ae82d330d481c841b02d205bc1098021241506fe81c80e502d205bc0d7c021020d020e310821c806f07743788033037e0b0c3c4920f1626089c1048b9716822f141208793035e1b2c01b83f31c6e388471a834b0d1a2fec0414209806607740df82270f122c4c907809b178a2e5c0e986f1045a0fbc5d8843527fe22b445a88190f523c2c1048bdc845b1e4c195822d1d4e4fcc1148c3123d61a3c15c422d8f260cac4d086f9057219bc114869d17624fcca8b422788ca089c5a086f10f261b2c3c687050e42225477992b727fe2afc6cb8bb0844f0fa404d832b08ca1e4c16a82030f1a08b478b918505460e9414741af978a2d041e286cb172e090417c865d04b20bd471292e10db61a440d7408396820f1436586db044e020c5ee42f9978a2d041e286cb172e090417c82f50d864a8c5ee87491d410bd65a083c50d9638a4712874905ea1b6a17cd25720d2389215cc2ad05720a8a15dc2bb269d06fe37f8c4d172e06fc5e2845316e60ac421c861f0dea1e4c627877b115a22d44138807066a48745d880b32482069a0dfcb73172e3c0c589845708ca0ac421c861f0dea1e4c3c6877b037e3a2c38288ad116a0cc441488090f52026c1f4856505fa1c8466591051d4d0bd61138bdc857b17e40e741dd857a1bc40ee42f38f2635c20eed20f05e61e240ee8af715b210bc30f844f07ae48120eec45103b90bce195934485e3023400a42ed867e196215ed2fb0dfe0202049c321056e024a15cc6b705723dca113c56f013a17cc25e90650171020e12081630e92119c40f8821103220043f2889d04ee09e497187710eda00ac06985dd0d12089c3f5808285731b4c12ac56f04a9050e2328f81229a18cc3c741338266050c00a427b8ade0c42105c6db1af9024e04988228413206422b83350776209c71c8153120640c45eb874505e6056a0fec32b03f903ae14180ea83fb08a41f7878a83f70ae490541af8be615bc04e934c835b17b485a41a98be606120d3cb7301762afa09cc3c10271061e1eb8b3283030824105882682f710ec21c89f082bf10d421d89f482b71594364871e829f038417c41499e7e517a09bc43b1e45042e222922b026e09f47f840ed889e0edc19a8c41107d037e30f952081bb0abc06bc45b064e039ca9440c381be1c542b7928a81731e6c64640b7995e3ae46554033806602dc52e80b901861bfc51786f1284e280490c88b5100e11046bf84831b260c9c1978a3b1442265c8bd86cb2732098c5228dd1067e35aca319044818750fc05b8a5d00662804061943d1429030e21d86f1267e02cc19694ed1166205c60780d71476117c06188ad03a2115c06e8a210d96192c6be40dd865a10fc24283b50a660f945228a4d0e760cd41ae91c3104d035e22f843f090a0ed415b867906ca0b8c1998c071489030e1968d7e817302dc52e86f1277e103c01940b78066190c37f80b70f224a1451540b78066190c37f879125b502161fc932680df1b6420f869480a7063417840338066014c52e806f117220ec7bf8c4d1475014e01980b9010a119402989591421))) (q (q (ReplayFast.packedGroup 6 0xffe22b834b004a06540578f7f151502be21d80ae85830d2c0c0803d0bb2186c1a5802507da10f40c0802908ae051c63e815305820d4c04a808d0832107c21092f729a6121218fc5d903e90bde04d92868303009490f869a815f3bb40e981f7030202ba160c1cf038a1754a2d424d8ace540a0fac62d0c7621f40e9843b101e09320b1c73302c50616914908682c73c1ca428a62827b41bc17b9056804b00941a581630c6204f478e82c1211d04f61a581630c623134012834b063e058a012c1f5004a186c0c2862b291221f44438ef310760ffc207813d27e2206c515440f804a186c0fa8185291221f477983ff10f63bb494d840f0696279c0b1440f9496486451343ff942248645024185804a005c0c28a5b145a18b469842f78d821742139c6f3267d02de65780b71d7235b4a7542539946509474341a39a16068c63a41df886e18740ef41f5869608040b1417b8c361b2c2ec862b0e920f143b8889d113e229440488191de6217460691d70c6e1c641ff877a82c7058c0128273007a0bb43c490cb05ee186ca44845707be0cfc21e862b10f621f44408eed0f5207d40a9950921b63d5c4fe94bf0de2159c0bd91e3065a27bc12984a882c7009401e82ed0f12186c17b84572196103c0b188f685ef18ac50894bf08760bda154d29b02c63bb443d91c52912180431a82a8881f234c4fb85d90c360932201c43d0ff10f3ea6c8ade87130f1c1afcd251a2a120c68942f7a19627b2139c03d05da0094139862b219627e421d94bf14a104f6514884b296d00f6176878900aa0f3c1af832d205204f4316834d007a159c37882f7219627fa1afc2ed0f1201541e7813d0c5a0d7c1c486ff0ace40b443e8ef31a621bc4a76845f1b7a2a4479b810324810e26316803d1a6228b21afc78905da01541e7813d08060fb421e8b7b0c360e241af80b324822b1a201c3cf06990d7e21b82b108ae074c78f88ad116a22dc41388070f560ccc4cb938103bd04f658d835f08be3cdc299832d15ae2b9c09e839908051036911876a880729842b386cb07710f3e02a801707da10f422f8485065a17b40a383cf1e0a072420f809501fe482c31c43fd8ade1e5a1e7c5ed028e0c721dcc89729b10bc604a82f0876f193c9b54397815207321c4c2b10b4653621afc03d14250d360128a5a868f178c55c43378bc60d0c5e9424d887618b49498c7d0c763d5405741998bc60d0c5714185804a284a069d29d1dc502e6a6c8a6280ab0bb486580b900aa061422b862d085e11d4418883310723bb43eb880510ba07dc771902d01a2034c563861d033225347618113005e04b43e187c709e61ee41028997017906163168abd087652fc5ec40f18c3a115c3168c7d252618ec02d80d110fa3bcc19b405585da02e486580f108ae18b41a385d500aa18740cc842d2a3e253423a85670ad220c44198eed0fae07dc7718ec3019e03440698153022600bc0c2812d0f86273427940558baa115c00b85e306860154560417f832a0092078c62d01e217540bf80170bc60d0c08c824d17a50d0e2ba84bd0ade027428f84af0f7a14b406d855a82ff17542f285e313f22ae42ba84bd0ade027428f817f095e036c3de40f18c621e4c0788016866f3c7c1a141198ace046205cc78905da02e4588844f00aa2c6a05cc78905da432c19b844f069a175419c85e30aea186c216847510661f5c76180b3129a048400b949300aa04dc5728b150c1607f425e856f013a02e21a6c44f0c621e4c00b8339085a11d441c885d0c7e159c0be85f31b9d0ce602a8a6e866f29ac21d8017066e17542f18b0d013a2c3c2b386f1297e1814a8d92ba866f10ec1af8b0e85db00a45c2802905da2a5421d87892a5a2baa176c2ed1ede0cda176c029169e0bb454a942717090bb60148337067200a45a7878915d654945c241cb8ac6043209fc61b29b215a48e44029866e04fc3c481cb0c5a0bb41f68147057a493c0148388863b0c74782402988760d341f68147057a186ca13802910fa18ec2f18b988053509c77980288713186c5429469069f334c31d41cb83962b6c176c32d2051072e61f8a65284e2bca0aecb53284e2e4a057c05b015e077a09fc789066e30fc09f862d05da178c1a78451085e378c0fa81f7297e054c0a3815d07c6072c5cc415d832a016c2178a9d171a25fca5a815d10661f5c286434f953210eca5f8b92869b52fc5aa42ed8c5a186c31d887d1de64e1454c94ed172504fe577813f0bb22bd41dc82ed15d904fe61f8a65027e2b6c22182ed15da0cfc1dc83e315ea3d5ca4342ed878211348e086f115e504fe30d94930596215209ec3ed087a117c242832d0a6604fca5e82ed286203fc09e4337866e1e240128a070c5a432c51c902d10fa3bcc42143478c364e1219cd24f17050cde518803d17090bf633493ca85f71f048838c8e85930f14900422f845e511a15ac569296d09de229938284eb50fc5124213986a106c81c8c392416084a139c44f0c3618ac21785d91f3909c6218845704c5089e2f687ae84371cec3b7889d113e219c77985b6816b498c0a0822680e302540de807080c3115c15886f303a610d43118f1f267e02d413888ad116a1f844058827100e07c480482fb056a0ce419b899700c21c2410d4271886a3bcca77426b88a23dfc41888331dda07dc1a381f484cf1144311949284c7) (ReplayFast.packedGroup 6 0x12e36d80a9016a18b4057830301722ecc0258b43042e1b2c6ab404b800a02bc02581130baa2e644e680f0817302a431682b4816b02a43168005249e02bc05c917b28ce02d205cca77154e15a40b140a9800a1e2405780a9013a17e405c832f07e219040e68145017604d415140bba00e08f436885268173493c05d917b14c2509c56a40a9800a117c927878901da0cbc1f8809b090a186c20a80fd055a0a8c35b86d30d221a346669531017221f409d81cf039a02a4087813f1a9e09cc536413f80ea131c7b685c727ca097a09dc5d50bda18ec31f862b0ad22c5a05cc61b0fae3bcca4180b881fb0014076809b07e202bc07e81cf028a0dcc11e86930db903f63c480af0bda03f457e85a9162d03f62ea80fc81db00143c480af0db604ec07685e301f903b657e80ed15a503f62b480fc827700149278789015e401c11a8237220e46248cd80070cba167c2ea85ed098e19fc536824d162904d60a2813500ea005406d820881db1b2c076412f8bc602fa089c32701ce0c12076c2171e92382a038c071248503161cb81ce80e3105403840bf8d9215a43b5864d0e3d02d609f8a7c80e3039c8d6402f864e4132002c02f00e2001405a85d90bc62dc405f8b6c816b00bc057807116b6495445b885d0f122b843168b6f0c3218ea038c02f000a18c4038813b0bb2178c5ec80bf17a501c60028141200a031403880bf0cc901c60578789005e02d430d807129f502d630d8b0f070e2eb2038c62b0c5a2c42017c113005e0014a9780af085e114431683091dda05048028ee302a601c45b082a90bb22d6440980ed076a09f404680b4822700bc3c48ae50c3202bc56e811315ce04bc39d840515c61004090809d0be63cc456f40bf82823afc0389005095e02fc31c412f8f1200bc0578add000a2b9430c86310bc6525c3a2942d05a9044e017878915ca18640578add0c62176408d949702262b7a08ccae50dfe1bc42b3814c80e305042f6857503d240140e481c7082602fc0468070805f00bc00281410bda3afc8028047017e199431c8356805f00143c48141023204bc80280b3031e18b4017418f815e2c04a2783cd11164862069c62b01a500be2289219005e22dc2ea81e0825f04bc08c413b8dfe1e4c9d0412f8c5617640ff41198f1202bc09d8789015e04bc215861b0bb24052089c74508ca0b52069c5d91c1d00be90c86f7115a470477683b501a500160028789005e063c07381eb0c5a033c0d084570c3a4a4c2ea83950232159c08941a197260c0c5a941998bf207320b1c6cd077100be017842d000a033c0b1862d1de1058e3c4802f000a039c24080af15ba2bfc6f682ec81db05ac18d402f805e18b400280cf08a207dc7768831015e4fac208402f8f1202bc01740bb94ce2b74a138afe805f186c533873b0b5210040764005817600bc002818f03322dbc31680af02c506663168303034217540cc41a18c5a0c0c5c989c101e1063e002802f0c5a02bc552817d88f22aea089c343031d02ee08980bb005e18b400280af02fa175431683030333176419b8bd8831f17645ec4113817600bc3168005015e044c0becb6f02c711e45ad41138c3a18b41a740bb800a02ec2ea83470bb20d0c55e40bb815e00145528a8b005e18b455d8619205a21ec40c816314f60c940d58319210e2abc11f874508aa0cd41dd838e805f00143c48a6b15c2187458785010175001601780050baa044c0c785d90bc605f41b48b74831f00bc13381138c5a02bc08993f1190a20ca0bec34306d22dea089ca8f150e103c81640ed94e24f94534402f800a1e2405783ff034200bc0768113089a2b7c9f291e682271e2457284290baa044c0cc8ae68227159c7d040ed859617543c485d916360d0c2f18b14805f1e2405783ff0baa29bc13b902d0c5629c42f1834314d90016089802f08a2074c05780050c3a18643e480fb15522a3c158849101da103c4188833106a2acc31f8eed1012209c3d38ee30666054c0c783cd0e8a075a017c0af0f120ffc214802f15ca2b6c2b3844f10a500be3c4802f079e0b2c0be41138c36001408941a18c3a18645374113815e1e241ff811315ca159c31f88871076195c56f93e529162b9a089c02f015e1e241ff82cb022605f641c885d189218fc58d817d025b17b41a14113a75e0f240d081ab15a900be0578789052a0ffa002c62d032a471c335863b10fa221c3eb883b27e20b0402d80af082225747728ec3005e044c09680a7000907ae5358ae1161e0e6457740bb95c22c3c05d81ea881f114432a43ff95ba2bfc1658a66852b1e24537827705290f3e24882cb15e50ece23283b2858310a480a429b8de22dba13bc3cd28dd046e2ec83bb023506c60a382bc830353b4378829a82c71bd42b381b10c6d02be16083ff069606043c480af0c3600f4014948910fa221c3eb883b0922514c1a58181007a1e24057861b291221f47798025028e09dc0b1950a84ef0d2c0c0803d0f1202bc30d948910fa3bcc05c83ff086e07441a5802507da10f40c0803d0f1202bc30d948910fa3bcc01482b11eae09dc1e743ff8f1202bc30d8a63015e0d2c0c08789007a522443e8ef329da2b92057c34b030200f42ec80ae858330fc01240af8c36009461f834b030200f4315863b110e20ec43e8ef30fae00a422b8c7d10f60b04012819507fe124405794811575)) (q (ReplayFast.packedGroup 6 0x1401280550c5a05fc2d494bf02be17640ff827480ab00143c4817f004a282400b85a9142500a60e481cd011a01aa005c73104210016002802900160c840ee402f8ade00ba025c0b30ac6044201ed25b0e1a0a22005c029013a032c002805505da002c22b803d065a05bc067805a807b0154176800b08ae032c30e819500960c7c01e404b8016015417680290152046c054862d0052032c025812d133609aa054c457019618740ca831e80b718b430e81f7072a1f842b187d726060442005c05505da00143c4802900c2016c19680bb08be04ec79b8f6300162b3457c813502f62c0202dc02900aa0bb43c480cb0c3a016c57d803d291221f444387d71de620ec0b1405b85da1e2402d803d01e1016e227820701950156014809d0196187400280bf0c5a15bc02a845700b60cb4054405b817e00a4065862d086654bc2d494bf00b502a60768f2e80b704b45ec40558ade0014065809d0c3a0154097832d0151015631680cb0866187422883cd00aa22240698e3b019e029c0a9805b129a06a406a812b024a26141d4412f825a16a45ca40ed915a22dc77687ab03ee239c2ff40bf80520274065861d000a03b419680bb08be3d8c030943d0ade04ec8fa800b026a02fc56b812f163502fe1a585d9017e1b2c2fc8df927c639d205fc62b017e2b52097c6cb030103b601480ed0f1204b409740ed8f12032c1a5861d01da5222097caf5025e2c4208dc12d175d034e219861d01a5045e0b480c7042503c60968b0080530014907802881731dfc2e740558c5a114408b4029817218b40658029000a0154196845f1e6e3d8c36d80f1087652fc5d940f1800a0cb422f843f090a3d8c05d862d0196187407884571e5e22b445b8eed0f5621740fb85ff0c7a033c05981ca81e3046c594873b0bda15d439786cb28e2374c2478fb880ab012c0a082ed028a26e45d580f10bb201520a2c2ed0c5a4ae42ec803d132a09aa0a0c62d086654bca5f8bd2817300a400280b9065a117c7b186db0f124d2456940b98052032c05c878905da2bf4586844f040e015205cc0290f122c340978af0805300149078029019618740ca85e302820514065802901720506002845f065a3cdc06581410f121b240c08afe82830014196843f08be12141da8140829b193c70c41418bc6032c36491988053032c30e81950bc605341a58055005205cc43e88870fae3bcc41d814102c700143c484430196058c6128f07028e02cc39981fd239e2b440bd8b0482c72334065414d8bc6032c3c4814d2572058c176898f01e1058e06580b98c3a178c05c414d8bc603b42b4863e81db21f477980ed1e5e2bea076c887107603b47bf82ec817318b405c414585da050622b81f482372e6c08d8b8a825f113c9f58f1124a9045e1e69220812717e404940cb822e001421f832d025e007c06481e5019604c60838131027f0184116412f800a045c05d8141028a159c09792550de222d43d491e314f2117c7b1412f828a18640a08117000a0cd41dd813f0e76495408d86f123ca22b445988b5024220643ff87a70f52053422f8f63150204bc53e809d0be60ff209fc14107760cd40a28619069604fc0028117017610fc196877d086a1cec08d86f1115a22cc45a8a9f0d561e9c3d49033025e085422f8a6515363d8c0e98455013a29d432788271bfa0abc2fd4145800a045c05d8ab3028a05040028117066a0eec22f8f630c361cec92a91e5115a22cc09088190ffe1e9c53f814d88a61b2c120949904f20e342ea807d23f9051609f8a9c828304fc002811701760cb4176814108be3d8c79b8aa314ee1bc436582410c9e060a0a0c005022e0cb422f8f37155104fe002811701760a0209ac57b0f79045e0028f6f022e1e24535862d02fa045c3c48a6b0c5a00145528443157640b443d887d1dda3bcc3788fbd0e66483c01e929b239e2aba08bc1172a5e04d43c48a65089e0ce208bc13f0c5a045c554813f0c6204d401e87930c360014221845102820cfc1f1820304664d9c1bb414188a2378c94d8ab2827f1e245338135007a18ac21794bf14dd04ee1ad8255004104d690780048233098417d4113887a0bca07ec017069903ae33080ea8183110492140bb887e0d52057c2ed170d012e161804a807b0d2c01e4029869600a2030c0c103f500d620f8034800b03f4316804b000a493c05780bb00c217e402580af16be16a41a18b7a81fb01840258789023102a608893771e95018602580050f12493c054862d00c202bc05dd02d10fa3bcca768479150d01860258005249e01840578a8f16be02ec5ba40ed9e7a21f2054c0a915c502fe2b389d0815302bc56e8a6315ca53b437888b3116a1e9c3d485e30e7602fa030c61d0c322a3a025c0af000a012c05480ed0bf21bfc1a194270ade027401786f3267e371c05985d904f62ee45cf89db019e0182076c00500961bfc30d85f9015218b492780af0de6536445a88b70f5221741a1856f01da159c5548ac722f6176453f832f1ced03b631b91e30bb22a041978e6e8177178c05cc7a51e5d012e00280a90c5a012c19783f1013602e430e80bb0ac6044408780b3019e520c3ea87d71dda21f40f9863b02a64ca205dc61d0c5a18f443e87d703be520c09080b3038a1eb408340b9800a012c197845f07e2121421380a90c5a493ca5b94bf0d4502d67a191130039) (ReplayFast.packedGroup 6 0x263436b413988863dec10e4077812604c408f8077018e024c0b68131003e052408f804f02ee04cc08380b301060c44647413388860184070854d01ee04cc1bc81c5039e00549ac8f7b22863262063c16d088604c400f8149023e02ec049804f00c2043c08880e701c2031c0108133268207141ba816b1ef647d40bb81390e52323c70884cb1146138c649417784e605cc0d1930105d905b602781b08263013c01b81b101261e4c098412f83ae0a540bf82b504e604bc0b9408383c207a40d481ab08a2020a098c32b07fd047e049809d013604563c983fe8177013c03083a9009e01840bb8639012a089a049c04f00f70cb43ec40638302090416d401f8b66007c031404f80f6013c1f880fc80c70324223813103c9013e03d920f009e426c07e80bb00b647cc87c404f80f6018c03080fd009e10fc04e808d012a0bc483e81b703860ee42bb811e809f0ed40278063029201ec04980fd0176045209fc28929da0a0208ac115022f0e546be411582de2504067910b18f207dc0f481f523f2079a07ac6f10341024e03d80630292018436d80f50d221a3c07e80bb04aa17e42cf800d012503d603d8fcb20d203f487c805a80f7018c0a4804f1b2e0fbc1f183ed0f2604e403d80f504a64dec0bc939a81eb0fbc1f680630f26027436d83951d0d01ee1f683e307de018c030906f00ee0bc40db92d726da50a407386bd237d01de03b86db0d6e15bc975810e80ef483c3c991f51d0e15bc1ca4063806e0cac190832d07c61e4c03b806323ea4b0c2b783fc80c7013c195832d006e365c1f18077037640e409c81c30f2605b408a83ff0366140c0318109217201eca14802080c70cb401b8793065601dc0e18d97037640e408a83ff009e0f8c09c81b30a1e070403080e101ea018c6f79340822b0cac196803700ee05b40dd81c305ae08c408490db027d01de19680370f260f8c6cb83210656013c0308115036e06d4917816d022e064c09c807701c203d49a087cd0f264dec031817984663f2c3c3406388860df40d780630daa1b9c175841b0f1901de1968793006e110c195806102120b5c1ff81b3038e1a44347851f06fa01dc9a0413983ee06ac0f481e7027207820b6c7930ade0ffa08ac03700c205b408a8105273905b607080f902d9045601b8061022a436c1784115806e0f8c1958117065a1e4c0278061022a06b40e3869102f2147a0e3c6d51f9612fa0d7c44324dd06b608a852502f313040b6c133038d045636d83951d9a3b546a68cc909da045414a413b83ae0a540be8273025b1bc42288f2a809f01841e4817702f206dc0dd863902da0084096813b0222041c0d780e7009e3dec11586c30db602dca3881a2809f06dc31c816d02ee00841bc8179009e0b9c3738697035a3dcc36c83cf087e0fca1bcc44306f208c48c98dee825b0cac1968793025a0ffe36d83fd872a375a1e4c3c900c217b40e383fd098a01aa1fec5ed23b90f3ea7082a6835f13142a681ae8793018404e808d012a026c178907d0386164c2bd9251023e00dc20983b98fb6181a1d4c5ed00510e9621792048733023404d825a84cb3584631947104ca4e1c3498d50872f02bc0c0831f13060cda002c00526190456002811485f3001417c4187800a061a01bc005006d00ce0028032834f00140d34395800a535a1c9c00512e50e3e002942e871b001497d4387800a4c621bbc00526b90dce002939886d300149874357800a4bc21aac00525c90d3e0028860869b00145e84347800a28521a1c005145d0ce60028b56866f001457b431f800a28ea18dc0050ad50c2600289e0860b00145c74303800a2ada17dc00517510bce0028bce85db00145e542db800a2f12160c00516fd0ad60028be2855300145f2429b800a2f7214ac00516310a260028a728503001458e427b800a2c2a13cc005160509de0028b1284eb00145ed4273800a2f5a138c00516c509360028bba847f00145224237800a2ef211ac005176108b60028a5e844300145004213800a2962103c00516d5080e0028ae883ff00145be41fd800a2dca0fdc005144107de0028b4c83eb001459941f3800a2caa0f5c005164507a60028ad883cf001459d41e1800a2d020efc005152507760028abe83af001456241cb800a2b220e4c005155906ae0028a82835300145a541a3800a2d1a0d0c0051741063e0028aa0830700145d14181800a2e5a0bfc00513a905f60028be082f700145db4173800a2e720b4c00516f1058e0d18d9a816302c41c94161885a3bba0afc693253d051603684c6828331946c88c1109de481c27484f11b1a36246c781410a8a22a20a0cc651b2213bc6c692070282153467541419bf6358c6328d9109e2363c2748d8909de3634903814502821fd20a2d0c30a9636520a0cc111ef23dec6a9802b028221dc6c982c30a121a5c9d886fd0b0e001c37184ea8283088c0818cce826b154c2de412f8c5e09aa095c1d304e104960028aad284e2eea08dd2230e4103f600291cd006e4d12078c09d0db503be234871501de49ea076c00518be2d1a06ac0050749034e002816117620f445a040cb8c3e47ea05fc005015e2e845c7873b0c3e0b6a054c6f30535016e002822080ab1adc1d7402580d2062a00bd0172312079a002c00502fe005c02a862d00b603f401284791485016e0bf8005004a016c2d48a4080b7)))) (q (q (q (ReplayFast.packedGroup 6 0xb3c052810919aa36f46ac8da502f2132436d83bc821300cc2b880a50286191419f834b02c21b6c09b84c902123e143e287190636218c7bc817f0efe04720bfcda71856356a0b0c571014a050c1a586cb02c105e6432831a82c3355c7e18da282872cf456a85e9085e4c445a440d980a202dc082813b001602142b8834b058603646108c151816306429a8fc280170b34119836d057603640b886110015021605b8035010a00d4028833f0886050a08ec0e1061e15541d986150b7e04740c5413b85b2014419f8443006a04ec0a1c58f252d04ee05b82d905a20b740288443069615c41618c7b182a302c60c8bf10a6e3f0a096cf77016d0416028803506560c84082833f0886050c15d817104664c7c9d5410580a20cfc221803505b24c7c87940b780a200dc3c4816d06560c8419687930156432c6cd80b7020a0e6c84d82d4820b0cb41958793020a00dc01a83ff127235c43e584c90ade0b5c16c82331bae370c66c8ddf228214e41a78db6820b00d41958321065a041407f80f90f061e4c1ff8dc31ae2336426485050a2236dc6d580938a6e0d3a028c051065605b4196837707f24d6a028c05102da00cc3c4803506560cb48f68571012642041fc818d0bea04b41e386db1a2a36443648bc8825b2cd453c8acf07b204b2049c32b006a024c09b80ff065a05b41fc83210ae247d402885f50b120a447bd80a4826f146c36d4093865a0cac0b6803507f20c842b891f5012631dc076c5f50db5024e1958035064215c48fa832d02da0fe4049805105ae0b640524093a07a31dc042c5f51ef5014601a809300a217a41794051806a024c076832b06421b0c196816d0066014409b8085034104de01a85e9012503b619585e90351024e195832d02da00cc0288789031a024c09b91ed01da2f345598161161104de14094ab055103b60b6878906560cb40198103031a03b2081c0e902ae2c6a076c03300a20cea049c16d00661e241958321065a09d459e8b9317822c3c2b88157048247d4688405180a20f541e18bc080a32cf41df8b38806b01440828ff500a206fc1968051020a03fc07c803701260c8405b80350302063c002862301ea480a05bc32d06560c840f081ab000a188c90180838de206a201ac16d065a014408280ff01f200dc0498083065600d40ee827708ae09d437894ed1e8222b416f81211dda30ec14d8781016e377c05290af0e8502de37c87410d2e167a01ac051020a03fc07c80370126020c94488330fae0c8400283d501f204140279395024200d485590b925f204da01ac321000a013c01b80f901fe4be48a8873328f201b422191511e561ccc376859f006a13ec1c140938886018486981e5047201b4855408382da00ca028c16d006647fc19580830db60cb4190832b02fe04840d68789016e067c041805106d6024c62f825721363f3c1cd878e816f07840d5800502f1024e3c4819f02fe0cb4190832b02da020c028836b076a048405b913d098a317c07681f703c207a42ef862f01261f8a05bc17f035a0cb43c4819f0656020c028836b076a110c09d80b70b5a463408182eb0836108c32985470b09014636d80510f260e5475141ada196067a0bfc17f0322067c04193f7088605b4195832d035a1d0439f83f90742083a0d6c37d067e0fe20cfd1ff006d020e2b780831fea00da0bfc19f02fe065c0d28d1c82ff31b40cd8c56810705b4196817f01561e4c221856f06560c843c481ad0166032416782d7010624e46168d9b214647d20d6c0ab0f2615bc0848d9b07f2126c2ab879a82ff15bc7fa4179885e4ce20bbc65f02ee138c2658cb882ef32c426b8eb082eb0d5c0c0845704ed05b60b685f7003d05b60b68625003d05b61bf801e82d711b407e4149a4b200ca09cc6db1bd61b4c195879c8267077c09987910ada05ac099ca8b027227c41ec813308ed04e609c8a631e062a241e0844d085e04cc238413983be04e43c88a8b08a20d9c54740c581e6031209cc13913e2469c0ef413982722a2c0a4816b951a1b240ef8f970e0a1e4454786ff0c3e1bc40ad8ed9112a1b6c77992371e962a1a0a4c1391516077c3c8856c82730f64a2f813390663bcca918a8e80cf45ec0e44003864e000ca1e8336800704cc0c7832d06721bcc19781f31e3e22d43d480030e0a0c02001c133031e0cb419c80671e3e22d440388b30f4e22b440c847d02720cbc0f986f3000610e401b843d02920c1419f8c7b274a0abc399823b042a24840b1c1211e81052636586f3000610e421e8455078a1e3c3a2876d05921ccc2ea93a506660e440a981571dfe0c7a033c13900ce00da09cc133031e0cb419c86f3065e07cc24186cb1e3e22d43d487210e0a377c6eb868d25b904ce865803682633bd495b412f8de21bcc57240c7a32e1dd205dc3c703cd02ae0198051832a0e1c1ec83d3046a0da41da84650f261e243c687931f4e0a6c2f08fa7053609dc0ac80ab03ba09840ca8d251b9e17f4264809f02c631d4090858f1ffe3d046d580510de22fa2055c33f03aa122c22292cb1ce231ec117873f0155024e0fd815903d101de176922502f5013e0e592f906c5007e04980fd0262047c027816d003e47ac954898d0d6e1b4a00fd20f018e05b4098801f0292047c05d8093009e0b0c03b812f0266041c05981750272020c0e6816b2286323a0b5d13d1932) (ReplayFast.packedGroup 6 0x21401a4053a49e06aa01ac07101be00d40a58272806b037c038827300ee00d402986f129da509c99f88ad16da1e240598eed0016483c2b88b0d1722115c93892b080ef01c406f8bd280e301c43c880710c4a19442b8807180e2084c01a805327aa117c0bd817d284e1bc40b48f41267e002c09080b300de04e4114811680e316e403891a307fd01c63c48071028200d4029843b0f220a5406084550de63c7c99f88ad1166205c22f807707da487c2998173076e068a03bc141006a014c0e8817b020a01dc19a82c48183007c0b440718f2200d4029801f02d210dc0e88f1f0de63c0c45688b51e820a54403816d024205cc22b82b1132e209c10a835101c605ea01ad0cb006a05ec06f827304fe0a540be86f11f6a22b421a8037029201c422d80c102820ed419a819f249e084a0a4c0df04e611040b9845f090a0ed40a483950415052606f827304fe0a541c588f50282084c19a81571c7100d628580df006a2e445e9814923da2db437f8439243222d42b8923b100e060c90e4035829247b437f85710e2a36f46ec871b006a35fc19286da829348c43c880df0de22f4a06fc78901be0524a9188b910763dfc20e8af08293052402986230f12037c0ad8b9910aa273458a8f7f292609ac419862f09722f7a0a4c78902b647b40c0814927e2114441983671de6432c3bb8bb2830702cc833858f0149037e0eb815b0316037c0e9818308564c440ad908117bd037e0e9845101be060a0ebc57102b5074e0c182010293052402982cb162905260ad81d3117220ec23b83cd07b2052457e41d3a4322c520c0c18115c5060e100815b0306074c8f68ae283a7060c0c091ed02b506060c093e68307014c100920f03062b8a0d7c3e106dd062e463803282b71e2414a845102b6007c0b494930c3e05f20adc213085e1e2414a815b035e062c7d341af842605041df842f279a20cc779952302f9056e98882b4829749245ea405382962ae40eb8053092a29b2029c15b1586052c55c81d7035e050494d87e11de6014c9268aa727fe2b02029c14b1572075c0f7815b158606bc0a0879100a506be0ad8ac302962ae40eb94390e8a06bc55381d30b7227ea0e9c62f02b217841e9821a835f052c55c81d70f22100a0adc1d70bd2075c0a58ab90f2246920a5c14b13f60f640d784768297056c5368f03029605020d7c8331de6548c560414b82962b020c1c451085e11d4133818190663bcca918b7482b711441b38ac08283056c5df878902822c1a0adcbc705da142c3218ab1284e2d9a0a0c41d178d032ea6084b0817f00dc001800b2196060419c818f0f12099c19b40238696024c0658023072e060c0f680be8047008c05fc09303020f341a580be804749e4049818101960c7c9ea818f0e76060c011830506aa0cd444293b91339032e049834b01f9024e065831f003e0ce41a58141035e000c39d809307e2074a065c34b028206bc182873b27aa063c31490d703420484065414182b6050418f415ba7aa063c1c58093287e0ce20a0c34b0006007c1f3815b067205040f941d3858605de3798e4282b7117c29980af0e76000c1f8849f031e007c19c8f1f116a1ea445987a70de606840f1812102ee0af42ea81730d9210340ad413b84f204ec14441cd84e24f541a141c78d960f4471f41c1a5f23d2a0dfc45f090609920ddc73b1c85038e21e80e2836b07741448451009d069e0d38274836710ec2978470835f0c141dd80ae835b01743f98108833f11540e98827055e4fba08ac09d0229062e236879282ff0a8436d417787e25292081c09722e503a608180e9179905b6183807082c7039c0b641518d960f443b6412d84e248641264071864e01c42468071210e46bc22d83271eba1d440bb89e7073e1cdc0bf812d02a2441c0b1870e80e3421c193877f00e20e7c4c3417f825a019c0994071a10e0c9c3bf807082f31bcc138417787ca0c9c9089227091905c674087191d0505b62b8810c82c70f9469593dd20a6146c2cf8161871a058a0a8c253190e4e6a051c6710145050e17e902a8283085c147413ba7aa0d1a09bc1eb0356509c0d4412d83d607ec0d593c703e904960928270823b0e349d441098d52425a082c73b02f503b619a916a80df110c173806f05c5036615292b6816f002c79d4093a2f607ca028ca6f28da2b1a026c171075500d66dd87191ba1002e0b68033009a1974005832d065605b41fd80b723da01443c4803506420d242fa809301b2096c98e8013000e054447740d98db60d241fd8dfb02822cc49ea8a7c812717d436d8f7707f615c407f80f90f0604142af80930efe42841d7404d865602dc01a80ed00160cb4195816d07f602dc0288789006a0c84084811d00660d2409680d91b12362c0268c64825b0cb4195816d00160c8402883fb227a1d34096852b042104b61958321227a05b405b832d006a014400583fb0ae21f743a682850422157433380e10bea131a08ec32d06420cac0b680350f12014405b800b021217d41fd80330b1e12c41a488ef0bd219c2084c3fb0ae203fc07c8783020a024c02085110961041628283b100da0ebc05185c30ce1024e019834907f615c46c48d631b160b8466780931b190366019834907f63642042c1770cbe32d44a2400b816e15c40288789006a05b41958321065a0b0c082812d0276021400580d90846)) (q (ReplayFast.packedGroup 6 0x65e0ab87890322068409482fb032e066c00181a7087a117c2428ee91af6318c0f381172691069e00193448343055c3c481911e821bc41794193819212720c8c30302ae0a220c0ce591cd2074c651417d9b5a367c0e78dba80e701cc0a4417b856216aa0a3c2c308624062057cc9703a63932053c0a704e9024e04980ae81eb0c547458fd301e904de09b820b0302324209bcc95006a392a018cd51040a04dc36d826105420a2c0bd817d006207b401a8e67028e384c724868f0d5a418c94a8cdf1cc6456433386f91cc237dc34282230dbe3c043f48747094900c60bd8c831926328401887591922327c3489063252a45646288c9d0cce064437c8c9a83231abc03282050d0a088c36f87e90fe61a9c3a3824a82fb05ec0f78d5129c205f46418c931936019435781a51922418c6288be7044505f635981ed006a406c724417b82f632540f68e5a82f7075c1058c92828f39943ac8e66826f1b6c35a8d5104c20a84145813719064144648818100721a2c64a854d18a61b4c346868f1936327c09e854b193904f610286a900ba1b7c3fa87fd09f2440a09bc137006a414435a91591caa1d6472b82270d6a1b4c330915900660fc41f487550b361e4a09bc03520a23962093c7931bfd02f69078854814f047c05382f3017a0f04226842f08da11cc419800b2a1e072c426840b0452007c1fc40bd87821134217824d0e7611cc9f684011066072c30b8815088e47544ba40a7823e04dca1f81cb014e4fb412640a7823e50fc0e5813d023e50fc0e5920f0342110c1a581d125f204dc0058381085e0c241eb88af22a20e944188833106e1ccc39c87350dda20243eb8801239e00cc0d98e3b272a0854059812702460ba4157882704860cf43cf87bb094e02f436f80a705fd04f60d781a8826f114422782810402068208fc0fb006647340ff40fb81f60f6409b40fb82660f6409e883301f6047c0ff931109722dea09ec1331f7e047a09bc1ff21962fdc5af8109044e1cec3b988a710761e2433b8ae4823f1e24572407787b61b6c0c880771949038e91a8002817f1d14084876a806f493c01940058dea01c2001c0030f120cbc192803700160e3486580bf01c607f400292f92405038e3c4843925f21dec45a8807243a069c002949280e3048408487268007002c038800301631e4c05840958156366a038c0372196002c177817b087a01c41f68147057a1b6c04a833f239e038c9ba93ab063a0d4c39f8215023e04dc7ba820e826f0cfc21e8beb009a31ec374857e812b0bbc0bd803700e20fb40a382bd0db6002c21e834121961e241c79431027a04dc2ba85ed1e0a0c7407c80ff012a0bc420f865b28c104f60f581e70356047c229821526be05f209bc00b006e0d040a3813718ee248407c80ff248a0bc209bc00b006e051c3c48137038a064c91f838d04d904de0058341028e03e407f918105e24dd43a0947b0b2d01c6177817b001601c424180b1871a4efa038c2ef00e205ec3c480372196002c09e8137036e467c058909d209e0e3437f949e836f002c01b90cb0f120bbc0bd8071027a04dc36183730b1237ec0058291071a0bd2058c00b006e05ec21e834100e2432c8cf86db0bd6117c9c3874128c61a4c34694a1083e04dc1c6949f01f203fc058413d8726063409e837306bd04f60c6839303ce0e240fd411f83d617240d54071806e05ec21e87890016044c1ef84590682047c09e81b7271e0f2c012807104ba148c04e41b7806e1e240bd800b087a0f7c1a0811f027a1224089913d26de01c412e8523072a37140a1cbff03de08b209ec17b0ce600da08fc33f213a43bc8794115887610e409940fd88563bba04ec09d1b6237140d28da2813b02740f2822b1b3902766d781cf1b41014e02983e307ce03f2029c11507da007c02981c3037a047c2cf809d209e04f204ec1bd0386167c04a809d218e4db209ed107006e3ee208fc053022a007c1f6910705fa4db401b809d02863ee2010c00b0041023600f82711e5e493c0994053836e014c1f9808d023e3c3c920827d0c1250a208fc11f026d014e029862303a20fb40fa873b006e023400f81eb08620be40f381b7038652144568819207207a422a8f0b104e07dc15782b1027a117c909809280031324000403589ce00d2115c4e50069089e2f38034843b138c01a421b89c200d2109c4a30069082e276803483df177401a41ed89b600d20f2c4d90069078e26b803483bf135401a41d789a600d20e9c4d10069073e2678034834b133401a41a3899600d20c8c6cf006904263648034809b119402640ef832a0d22004c00901dd017602e810882bf1adc0af40eb8cde03aa0c5c43904c5060e21a86aa8027004c1b2418189be00d2011c023015d05f621d8fc51e3d05ee005833082e714b4035414d88be05349b481e8829b007c1a383db0d96098422f920f066e05cc13d8241029a467c3258e1b0de20a020b9c3df022638fa0b8c51902fd05a669f8eaf196e3b1c1698e2e82b70adc21f845b0849052e73681711cda1c6c38e8e8882931ad4047c135098d005604b808f0029028e03480a28283073c0c88032804300843db41058a26041209ccca71a1a069474d41218aca00d208bc51b02fd041614c86da81bf35fc6be871d1af10306889835d0da50216046884880ff00d43438daa80ef01fc01a40718a42) (ReplayFast.packedGroup 6 0x152c18a814d0f2633a404940bd853a1e7406480b30ae24cfc02740a98de20a84348868d0da20642038c2a1197e028c01a807081473b040e98cbe800b028c054829d0da2001405180a90da20a84013857118d6074c6d640a9853a0a8401386910d1a1b4432e86610f2602a401983e90eaa1bc4768818f0a961e1a054c793032a2ffc2fe8e7e81470a2c15080270d261a4434686d10cba1984a1e83f107ca00cc3aa818d014617f45ff83931a96350c6a48d2718ba11ec37a81d30f1e152c0b440a387ca198432e87552871001600288a281171cec0dc40878d221a3c2cd407198420a741508ed11d961914087814f029101461d88ddc802f1c6400b402780061b44090868d004e0144053879324cd014601380030da204842b186930d221a34028808700ce01c4019809b021e002c14985f1026d01c600181210ac61b141138f9f00e20f647288e41043a0a8464d407180062eb40a780711576022ca98817a81172aec0018b9329ce058a043c0510da2048434986910d1a1a3c1618d591bb610246d24051804e000c36881210ac61a4c348868d0d1e1bcc6a88067188647b461a80511576231c01993d51f8635d2028c08700660f6421791ed000602f423881b30b3620c47768050810f000ca20816a80cf047c5b740278da204842b186930d221a3434780270b36019a042d4750a65019e00186c5010a019c97c8087071a10fc00f82e500664f5412683eb25f9021e0438413087a093402d93d50e7611fc0198ea5232a0eec17940878006117c0438485044e0fc40194087800614cc242824d076a1cec06340858006053c1b84027a87a000c36881210d261a443468087004e072c154808508820e2c0c981ef006617f4074818d071a3522043c0030da20484348868d0d1e009c04280330bfa4f54126859f07d626340b040858006158c00f809b010a0e34451800a804f158c04540179ca6068c731400b8016068c0f18cb280173acc10e8cba800b15c40a7400380062fdc04380270f12065c00b817d014611dc41b87a910623bb4005800500a2099c58d400b810e009c0058087014605f400b878915ce1144099824516f5028e043817d002e1e2400580a315ce11441b38b7a8147021c01390cb010e05f400b847710663bcc05195231771028e0b3808782fa038c00b8bd902fa038c00b800300162dc437a80fb243101de09184f280e3189c085402787b2065a00bc0170f12038c013807114d61e24071800b15c22c3c78f88b50f521bcc07c800280e3009c00b81970f12002c1ec812f12b61e24005813314de187c1ce4027832e52b40cb802701c6002c03880a9256e22b4776906102b901c60cb802702b218bc00b85e1064a065c071800b00061bfc05492b7115a22cc77687a71f4a01c459e86cb07b60612038d2b7116e1eac45a87a9284e01c4427819b164217d438283db1a92021c74d4027802e002c0718115032e178409986f3004e112c22b8a99064a29ec55d86cb07b648f445988b50f4e1ea408d8770804f038c00b800b022a009c456923d1575009e0cb8eed1875005e0138017032e000c31385e11f3e04242b98702802f028c8658027032e005c03b80e30de6000c5d6923d01f722d43d480f997ee01c2051c0e32196051c013407787b203f2013c0172196065c071800b004e52b45ad4027802e065c1e980030bc2038c00594ad0e762fdc0848773113e3bcc9ff8b6e802f432c00181970bc21e2400581a107b2005c56e873b17ee04243b9889f1de64ffc07d40178016432c0d080030f12065c1ec86270b4a0654071819f125a0694575832507f62b3400b86cb17ee1b6c03b8e0101f203fc051821919f2338c69c8155004d06960cb83d90f12092457f41a181c61e248658afb00162b840cfc003032e17847cf8bf70211065e00180330bee065a0cdc3011641065e8ff8002832331c46d281d31b65063e6658ec903a63af20c5c18b197633140d28cb28317062c75d81ed1d65062e01a81d31d8905f60be9081000505f62b880028153038c00580a8819713dc2c780cb098d055e7658ec11cbe351209bc1371c9a39ac10e8c9682a305f40a88da3034636c20a8c21b03be36720a6c38d2611013e0a6806703ba0c0c226804e829b019c4ac81b480cf05341818003031604cc0c8818f04020a2403381c9243e08840ab83c7032e22b40a8419788aa3bb440c81f1019e421c0cb831882a348640e54067829a0c0c19a8191031e0804144845b0316045409980030776019c110819f0335019e0a683030006062c1dd834b0266019c0a881aa8323053418181910392062c09982b1022a50f41c791a9033722b43bb419188be10f4001848503360bbc001814d06060ed41f683eb044206ac0c8835f257a3c320cdc2ef00060534181845d0a6606ac2038f0c831750f40c5920f031d062e0a6801f044206441448303078e066c0e48335086a38e40c5419b83360fac03d419b85de053418180030e0e06aa0cbc74525d9062e45681c082a30fc46b9414d829a05b40c7414d829a06ac22c81cb0de2062c0e493ff116622d43d387a90e761b2c08d81508317000c773414d88b20f940a680b7026505361f28003287a11640a685330391053637982c30512115c1c7834b031606ea09fc789032e09ec0c88003050204fc378942711723d04101883b02523b8413c814d04ed))) (q (q (ReplayFast.packedGroup 6 0x16602a879300461e2436d81130a32141c04c85130a364f7402c90d90b3d01663a986750b96036c85c4057813603c201fc0031a5238741a64025868a0092016d3d50499008e362800300be00b403381a7004600fc2208057052e064c1c683eb07ca1e2402c86170c06187c7a881ff0502093417980b30872115c076405987e200cc1f583b500b2089c00182b880b30e340458271025a528c158843900b1015e0d480650de2432c0fa93dd2a2500fe0d3805f005a019c038801f009e1e24001843b0c46015c0f481fb27aa07d477381e700ee22b445b8eed0f5600a461280cf007d01de041877a80af069c02f802d00ce01c400f83e507d60a5c011878900ee015c09d4077803e00ca02bc0031aa20814161804f0f1204fc9ea8c631ac2102c68982fb00ae00ac3f090252022087c0148d030fd2034403b4071809e008c36280710097000c379817b009604c2038c1eb07d60fc40e6402383e60fac011403d88d200f2033c0030e2a261a016c1a7005a01ec37f402d80be000c01682a30106019c22f806b090a10f40fa93dd02c901ae001878903d201ec0f5845f090a10f40fa83bb0256079c0b681f280cf000c01682a300be1b6c3c980671b3606c405540678f2607d406993dd2a2d01263c98094805b1a4c001806700d6117c242843d190e08f4024810302821454016406b8162019e161807b0f264b6c05340658dce439202fc261000601543c981bf1ac235cc1348c6280bb10ec0e893d880b73ee4607820c80ab000c6c340318006010401840538006025c018405187a60f1c17d404985460aac024925c808f056c37f40438072015436940398db600147a14031808e0442016c4f5000a1b6a014c455254d009e113943a803302840cc40138136014a006c1fb047e085c1a1400b81de35ca004c00b005900160048019001a1a3c3498005000615c4009401980321b4400680090d261a44346868f04c2009c75e8edd1c1a00e48aa87e90fe600a467e854d031e0a7c74540299d16098414f8287031e38dc2a5805d1db5009e00c800d00121a4c348868f0da219741308003004e010c0288d51006239a40c087e900be0a343f98fbb1c4202240148e9080a3010c006800900321974368868f0d221a4c00180270d261a446a88cf7030203cc3ce806719c1010e00486910006396201ac01f0719009e130854d0a96009c1468e591aa200c465180390fde00d43d98e7f0fe25244699402784c23f4c72c8e2100863a34354805d004e091c35f838519fd010e3fa8f7900633544a578e8e805319743309041207e00c2013c6a900ba44b467340198da2003400480050d261a44346868f0cf609847558e051d2a3a9c01c8e47053e0a1c6548e2b03a63a5c2a6854b19f604f47544013890e016a006c009004e000c7394009804e00240068649000635e2006c0090ae23fd4004c00d000a1a4c348868d0d1e1b4432e879308be002400c80b7071a000c24f85990b3e15d4009810128fe01c200cc005004e1a343478018801300143c9845f001a009c346868f0012006605b838d1d323b3c3b38eca8013182400287930006117c24f800d0d261a44346868f0da2197405b838d0b3e004c080804303161a0c066854b11520064004873d04bd004e001849f009e121477484152416004c019809b005201ac03a8682802733349ea8270801b0014349868d0d1e1e4c22f8003093e02dc006858b06f60e34a898124801b1e4c00286930d1e0214346879300a20e34610845f000a000c24f943d0da2009c348868f0d8a197403285ed1eb63df401980130a8e14b439e800d024a04fc1e98d3a80cb0e34610845f0006127c02785fd01361a0c4548065020e51fc03c81730b0101e62d091bf0e0a0362032c54f0a92039c3c7858124c101463c98051000a1a4c3468065071901462368693004e35542ea80050d221a3434786d10cba098474c8eb71d9e00e41ac91550fd21fb47dd8825010e01443418cbf005a074c4548079204e3e1c0ab9031033a00ca028c28d1c6201442d2809b0bf90146018875b00a23b02043c29f050e32fc71881d3006a0f740ab40719146062a033c53b058e019a032c329236d00c603284ba805b028c75b4005853a009c6bc8693053a354415086910d1a1b44016854d0062175403881810f260fc41f580f700661e74002838d1ca101c636886910d260a8414e802d0a9a00c43248180806300c40578e5c805b15c401683eb07e21a4c14e8d5105160a8434886d10632024c01980710baa35d4002c6c50cf6098401c8005095609344238f9f0c2501c60189371192e39342a581d31cb900b614e828b05421a4434686d1005a1e4c0c0854b01e900b6016829d004e35e2016c02d053a19246c3402d8d260a746a8828b05421a44346868f0da219ec1308137006239ec70b8e77192e393401681d31cba33d409e854b1cf1001604380050d1a1b4401386f100e1021e2b880058da200141f5868d0696084c145829d0542009c34986910cf609843c98e730de238340c78e37044a15342a587e919fa06b476d40058da2084c14e82a1004e1a4c348868d0d1e098400280a91aaa021c063859f017a170481387b51fba43e2063c6d10d1a009c15080a9017a001414e86f1184232fc01a8ecb021e162c09a40bd8de2028a043c087000902a605486f1017a15c42a6828b053a) (ReplayFast.packedGroup 6 0x4635880108013075420b8423255e0b94a3f40058036002401586db000a0302000d0c700010026015801b0012005e01890c8801300bc00d80090006005c6bc40098db600bc00d85590c1e008476f80e500520024079802d002219a436d8005000e08440c6402f8032000c0178c0f22b900be00c861100e6006c001802901bd00b60198003007205fc00285d3008602940748d1b002e35040d18d3c8057006c001814b0053009400d80290056009400d86e700220542015c6e7004a006400d8003181e00b4015810e805b0384047402b800e0512012c00f004900a601890ba8003032c000402797ee0002012cff50001008e8e98000804317dc000401f8c4a000200ec7910001006e32480008033191400040138bea0002007c571000100363288000800f17a4000c00d0002001c0ca8789001e013c0d3816d0126004c09d801b046e41843f08ef329da006200dd3d5000d004e00687530616042400f400d8002001c0ca8051001a0fd49ad400d801a117c05b800f009e004c3788019800200b400340138002001c0ca878907ee013c09d813f00064adc7a0933f115a22cc09480b31dda1f4c17d8029019e041c104807d004d003ea1f800c8003069c009800d0002000c22f9071003a3b9c03d922f001e02cc064804f00b612640d4400f803a001c0ca878900063b9c8128019001a006c037800f1ee201a4083401b80060034607878908be41c400e8ee700f6001c0ca818d204a541422182331f360d84075933d00360a0c38890f8803b0034a87907100063b9c00e8007027e0d7a00fc001000635f200ec007032a0dcc05d401980c20032009d20f001b000c08e40078066007c37f838d010200dc0198003004240a40278789071e008400f800702da004c101820704e210ec0468455066a003445640138042001c22d816d009e007c000800300320bec0bc8f1f116a1ea400e81f50d960f148f187211d0238fc2b187052762486c009810f06260c3463c40198042001c0b6801922f6079c00ec323082a035a00cc007009e00840008003066a0eec31186f30e76060c10a801901360fc41564019866a0eec02786230e761bcc0c18f1f115a10dc00f8789071e061c22a800d81ba209a003c04f004200040018093000e003404d83f1055a085422f8485084e172400f820704e2023419a873b07763d1a006c093003e0004001800d040e07ac13882410d961cec70c8e8505fa0962006c0930002000c158934903ea01740f340078042013c00f800307ce001c00680190d9607d4035873b02ed0066049801f0002000c71f806b0de6012c08c8e8127620e62006c001000607ac0e38270800f008400190f708264f9422c83e701261e2400f800101360ab40038203058209c404684570c5e1cec45688b31dda1e9c01a800d02a607e4067816f020e1bfc08480451dad003615983ad0baa17e405f40078042000c00083e701360ab410a85c9009d0006006800705161e2400e8001003206341c98023006601440018d2c8033003435b80110032008c00e8007051a0a2c000878908be17ac2ba872f04a200941d181891ee207640ad8033071a1bfc0288138804b001c002801908be007400686b70022008c2f585750e5e00f440691dd01721d2c141900320a20afc2cf8599294245e430680470dd5008e0118019801a001c1458018804741c4003401d8006007477381a6803b069c00387df000e0e2c0008033009e4f540924007801a1adc0088007233e030c82b4007801a1adc003816d04b600440018254800f001c00cc0010091001e003834b001a1e4c35b815f0daa439434880031aa23a2c72c86f10de63f0a003c3fb0003003435b8007002200040b6824f21ca007c3c980030039004636d80050da5000602b8007001a1adc00083e700224c740cc4011800e000c00083e704120d6c2fc80c480030034008828b04c21e4c0af8057032a1adc00181271946391c01580010f623de48aa8e8f0032396443a8e7f00461d847484023800a001c00683a705ee400a00cc00317da0b0c0a640118f2600340af8057000e065435b8003227a4c7436a90e51a661a447458127194639a472c808304de21e4723839f1d21001e00690230d6e001c00286d300420a2c008802f1ee5004603a8018800f0084001800d003e408c35b93d120ae041c008800712f1008600f80b0803b0e34745400d804600840d3800d003a1b6c03d81050a36123c8ad859e8043069c010800d003a008c00184591dce02dc36d93dd02e2045c28385130c960b9c07990ab21721662010c00d004a007c21f801d00461e24001845f016e05fc08b83f70a0e02640488021007e15ec32585cd0b963dc483591ba807f1e240c690da804b0034012801d004601f400f804f00060ddc21d840b1066483c3c4800302ea11cc96c806303c100960018447032500760028023013e1b4c35886670072026c150800d0f1200742fe8143007e017c012804c807f1e241c9818d1a6e01ec055400d8046015c0068059000a0a8404f86d30072199c35886b5007e007634f801d0f2500fe3c4818d0bfa00fa02cd3b300060e346bf400d8046015c82d805900be1b6c283851b034e1e2400195091aa203540068067062e0192033c1590bc234ba032c00303ee0b04a10823680bf0014150809f0085016601180550f260164002809f0169)) (q (ReplayFast.packedGroup 3 0x64003801503b200ac00240078006015401280190002003c0ed80db0a5a00ac2ae40038002000c007810f0aae009400f80050045000601280010022003c7fb8005001900060078151004a00240038025002e00040094007804a001c7bd801700060a9c4548012802f003c00b4013801e004c0048053000642ec06f4013813a054400d807e80170094004c02100260154004802f001e000c087810d00da00ea004c0130db6003c0a880030026003c02a8029004200c4016858d0b1e3dec00f857d0962002430a80ad006a00cc00e83fb001500d686591bb019900b60078003107900ae03685510d75000603680410001) (ReplayFast.packedGroup 0 0x27004a002c000800300aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28921 : (runProg 6 (evenMask 217) (s28921,get4 s28921 0) p28921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h64 h72 h80 h102 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s28921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z774 u80 80) u111 111),Z4916,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u29 Z1470 29),(R (R Z6173 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),Z7516,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z162 u8 8),Z3761,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1019,Z5082,Z1019,Z1019⟩,⟨Z1647,(R Z6805 u64 64),Z1647,Z1647⟩,⟨(R u49 Z2526 49),(R Z7673 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z392 72),Z4139,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1175,Z5241,Z1175,Z1175⟩,⟨Z1851,(R (R Z7173 u16 16) u80 80),Z1851,Z1851⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨Z555,(R Z4386 u102 102),Z555,Z555⟩,⟨Z1360,Z5509,Z1360,Z1360⟩,⟨(R u106 Z2166 106),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4947,Z905,Z905⟩,⟨(R u93 Z1494 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R (R Z7577 u24 24) u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z187,Z3860,Z187,Z187⟩,⟨Z1035,Z5110,Z1035,Z1035⟩,⟨Z1712,(R Z6827 u24 24),Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z7721,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z459,Z4172,Z459,Z459⟩,⟨(R u72 Z1230 72),Z5316,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1867,(R (R Z7303 u16 16) u80 80),Z1867,Z1867⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z575,Z4450,Z575,Z575⟩,⟨Z1396,(R Z5554 u102 102),Z1396,Z1396⟩,⟨(R u106 Z2187 106),(R (R Z7446 u16 16) u80 80),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,(R Z4982 u102 102),Z941,Z941⟩,⟨(R u93 Z1529 93),Z6538,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7638 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z276 72),Z4052,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1091,(R Z5148 u102 102),Z1091,Z1091⟩,⟨(R u103 Z1798 103),(R Z6862 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2616 113),Z7771,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4220 u102 102),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u93 Z1286 93),Z5368,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,Z7365,Z1948,Z1948⟩,(R u106 Z2992 106)⟩,⟨⟨Z607,(R Z4517 u102 102),Z607,Z607⟩,⟨(R u60 Z1420 60),(R Z5654 u102 102),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2223,(R (R Z7466 u16 16) u80 80),Z2223,Z2223⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3689,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z989,Z5057,Z989,Z989⟩,⟨(R u93 Z1590 93),(R (R Z6780 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R Z7655 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z4087 u102 102),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1140,Z5211,Z1140,Z1140⟩,⟨Z1830,(R (R Z6981 u24 24) u64 64),Z1830,Z1830⟩,(R u113 Z2708 113)⟩,⟨⟨Z529,Z4322,Z529,Z529⟩,⟨Z1335,Z5437,Z1335,Z1335⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R (R Z7411 u16 16) u24 24) u80 80),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u60 Z3062 60)⟩,⟨⟨(R Z695 u16 16),(R Z4601 u102 102),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1441,(R Z5756 u102 102),Z1441,Z1441⟩,⟨(R u60 Z2252 60),(R (R Z7484 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4924,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1475 29),Z6270,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),Z7552,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z166 u8 8),Z3765,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1023,Z5090,Z1023,Z1023⟩,⟨(R Z1655 u80 80),Z6812,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2531 49),(R Z7678 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4146,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1183,(R Z5249 u102 102),Z1183,Z1183⟩,⟨Z1855,(R (R Z7200 u16 16) u80 80),Z1855,Z1855⟩,(R u56 Z2794 56)⟩,⟨⟨Z559,Z4402,Z559,Z559⟩,⟨Z1375,Z5521,Z1375,Z1375⟩,⟨(R u106 Z2174 106),(R (R Z7434 u16 16) u80 80),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z920,Z4955,Z920,Z920⟩,⟨(R u29 Z1501 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z7586,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1039,(R Z5118 u102 102),Z1039,Z1039⟩,⟨(R Z1736 u42 42),(R Z6838 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2588 49),(R Z7729 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z471,Z4198,Z471,Z471⟩,⟨Z1238,Z5330,Z1238,Z1238⟩,⟨Z1871,(R Z7320 u24 24),Z1871,Z1871⟩,(R u49 Z2902 49)⟩,⟨⟨Z585,Z4470,Z585,Z585⟩,⟨Z1407,Z5593,Z1407,Z1407⟩,⟨Z2197,(R (R Z7451 u16 16) u80 80),Z2197,Z2197⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z959,Z4992,Z959,Z959⟩,⟨(R Z1552 u126 126),Z6630,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2478,(R Z7643 u24 24),Z2478,Z2478⟩⟩,⟨⟨(R u72 Z287 72),Z4063,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1117 u24 24),(R Z5160 u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1818,(R Z6873 u64 64),Z1818,Z1818⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7790 u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z502,Z4254,Z502,Z502⟩,⟨Z1304,(R Z5384 u102 102),Z1304,Z1304⟩,⟨(R u103 Z2007 103),Z7378,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z614 u80 80),Z4534,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1424,Z5666,Z1424,Z1424⟩,⟨Z2235,(R (R Z7470 u16 16) u80 80),Z2235,Z2235⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z997,Z5061,Z997,Z997⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z6784 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2512 113),(R (R Z7659 u24 24) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4103,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1145,Z5217,Z1145,Z1145⟩,⟨Z1834,(R (R (R Z7070 u16 16) u24 24) u80 80),Z1834,Z1834⟩,(R u113 Z2726 113)⟩,⟨⟨Z539,(R Z4335 u102 102),Z539,Z539⟩,⟨Z1346,(R Z5445 u102 102),Z1346,Z1346⟩,⟨(R u56 Z2047 56),(R (R Z7417 u16 16) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z720 u80 80),Z4674,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1447,Z5974,Z1447,Z1447⟩,⟨(R u106 Z2269 106),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4928 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1484 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R Z7568 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u72 Z174 72),Z3774,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1027,Z5096,Z1027,Z1027⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6819 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),(R (R Z7687 u24 24) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),(R Z4154 u102 102),(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1195,Z5262,Z1195,Z1195⟩,⟨Z1859,(R (R Z7294 u16 16) u80 80),Z1859,Z1859⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z563,Z4426,Z563,Z563⟩,⟨Z1383,Z5532,Z1383,Z1383⟩,⟨(R u106 Z2178 106),(R (R Z7438 u16 16) u80 80),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,Z4966,Z926,Z926⟩,⟨(R u29 Z1505 29),Z6358,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z7607,Z2435,Z2435⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨(R u29 Z1044 29),Z5128,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1761 u102 102),Z6842,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2602 113),Z7735,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z486,Z4206,Z486,Z486⟩,⟨(R Z1249 u120 120),Z5342,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1928,(R Z7341 u24 24),Z1928,Z1928⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z591 u16 16),(R Z4478 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1411,Z5603,Z1411,Z1411⟩,⟨Z2209,(R (R Z7455 u16 16) u80 80),Z2209,Z2209⟩,Z3352⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,⟨Z968,(R Z5003 u102 102),Z968,Z968⟩,⟨(R u29 Z1556 29),(R Z6719 u24 24),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2485 u80 80) u111 111),(R Z7647 u24 24),(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩⟩,⟨⟨Z314,Z4071,Z314,Z314⟩,⟨Z1125,Z5197,Z1125,Z1125⟩,⟨Z1822,(R (R Z6936 u16 16) u80 80),Z1822,Z1822⟩,⟨Z2670,(R Z7811 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z506,Z4270,Z506,Z506⟩,⟨Z1315,Z5419,Z1315,Z1315⟩,⟨(R u103 Z2015 103),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u127 Z3043 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4556 u102 102),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1428 60),Z5693,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R Z2240 u111 111),(R (R Z7474 u16 16) u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1004,Z5067,Z1004,Z1004⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6788 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R Z7663 u24 24),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4126,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1160,Z5225,Z1160,Z1160⟩,⟨Z1838,(R (R Z7080 u16 16) u80 80),Z1838,Z1838⟩,(R u62 (R u56 Z2748 56) 62)⟩,⟨⟨Z544,Z4351,Z544,Z544⟩,⟨Z1351,Z5458,Z1351,Z1351⟩,⟨(R u103 (R u72 Z2065 72) 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 (R u72 Z2065 72) 103),(R u103 (R u72 Z2065 72) 103)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z745 u16 16),Z4906,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1456,(R (R Z6042 u16 16) u80 80),Z1456,Z1456⟩,⟨Z2275,Z7496,Z2275,Z2275⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z895,Z4939,Z895,Z895⟩,⟨(R u93 Z1489 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R Z7572 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u72 Z180 72),Z3830,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1031,Z5104,Z1031,Z1031⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6823 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2555 113),Z7707,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4167,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1199,Z5272,Z1199,Z1199⟩,⟨Z1863,(R (R Z7298 u16 16) u80 80),Z1863,Z1863⟩,(R u56 Z2843 56)⟩,⟨⟨Z568,(R Z4435 u102 102),Z568,Z568⟩,⟨Z1390,(R Z5542 u102 102),Z1390,Z1390⟩,⟨(R u106 Z2183 106),(R (R Z7442 u16 16) u80 80),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,(R Z4970 u102 102),Z932,Z932⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6494,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2457 u16 16),(R Z7631 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z265,Z3879,Z265,Z265⟩,⟨(R u93 Z1076 93),Z5138,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1789,Z6850,Z1789,Z1789⟩,⟨(R u113 Z2612 113),Z7748,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u106 Z492 106),Z4216,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1261 29),(R Z5354 u102 102),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1940,Z7347,Z1940,Z1940⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z600,Z4513,Z600,Z600⟩,⟨Z1416,(R Z5619 u102 102),Z1416,Z1416⟩,⟨Z2213,(R (R Z7461 u16 16) u80 80),Z2213,Z2213⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z984,Z5016,Z984,Z984⟩,⟨(R u93 Z1580 93),Z6766,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2497 49),(R (R Z7651 u24 24) u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u72 Z329 72),Z4078,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1134,Z5203,Z1134,Z1134⟩,⟨Z1826,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1826,Z1826⟩,⟨(R Z2678 u124 124),(R Z7836 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z519,Z4296,Z519,Z519⟩,⟨Z1322,Z5431,Z1322,Z1322⟩,⟨(R (R u103 Z2024 103) u111 111),(R (R Z7406 u16 16) u80 80),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u60 Z3055 60)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4572,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 Z1432 60),(R Z5719 u102 102),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u60 Z2248 60),(R (R Z7479 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1014 u24 24),Z5076,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6794 u24 24),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z7669 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z385 72),Z4131,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1167,Z5235,Z1167,Z1167⟩,⟨Z1847,Z7122,Z1847,Z1847⟩,(R (R (R Z2781 u102 102) u120 120) u126 126)⟩,⟨⟨Z548,Z4376,Z548,Z548⟩,⟨Z1356,Z5468,Z1356,Z1356⟩,⟨(R u109 Z2121 109),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z750,Z4910,Z750,Z750⟩,⟨(R Z1464 u124 124),(R (R Z6110 u16 16) u80 80),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u106 Z2283 106),(R Z7505 u24 24),(R u106 Z2283 106),(R u106 Z2283 106)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3527,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z830,Z4921,Z830,Z830⟩,⟨(R u29 Z1471 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2301 45),Z7517,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R Z163 u8 8),Z3762,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1020,Z5083,Z1020,Z1020⟩,⟨Z1650,(R Z6806 u24 24),Z1650,Z1650⟩,⟨(R u49 Z2528 49),(R Z7674 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z395 72),Z4142,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1179,Z5242,Z1179,Z1179⟩,⟨Z1852,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1852,Z1852⟩,(R (R (R Z2786 u102 102) u120 120) u126 126)⟩,⟨⟨Z556,(R Z4388 u102 102),Z556,Z556⟩,⟨Z1368,Z5510,Z1368,Z1368⟩,⟨(R u106 Z2170 106),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,Z4952,Z906,Z906⟩,⟨(R u93 Z1496 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7579,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z191,Z3861,Z191,Z191⟩,⟨Z1036,Z5115,Z1036,Z1036⟩,⟨Z1725,(R (R Z6828 u24 24) u64 64),Z1725,Z1725⟩,⟨(R u49 Z2578 49),(R Z7722 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z460,Z4190,Z460,Z460⟩,⟨Z1232,Z5322,Z1232,Z1232⟩,⟨Z1868,(R (R Z7305 u16 16) u80 80),Z1868,Z1868⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z579,Z4451,Z579,Z579⟩,⟨Z1400,Z5572,Z1400,Z1400⟩,⟨(R u106 Z2188 106),(R (R Z7447 u16 16) u80 80),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,Z4985,Z943,Z943⟩,⟨(R u93 Z1531 93),Z6542,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2472,(R Z7640 u24 24),Z2472,Z2472⟩⟩,⟨⟨Z281,Z4054,Z281,Z281⟩,⟨Z1095,Z5151,Z1095,Z1095⟩,⟨Z1800,Z6863,Z1800,Z1800⟩,⟨(R u113 Z2617 113),Z7776,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z499,Z4231,Z499,Z499⟩,⟨(R u93 Z1287 93),(R Z5373 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1949,Z7370,Z1949,Z1949⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z611,(R Z4518 u102 102),Z611,Z611⟩,⟨Z1421,Z5657,Z1421,Z1421⟩,⟨Z2224,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2224,Z2224⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z991,Z5058,Z991,Z991⟩,⟨(R u93 Z1591 93),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),(R Z7656 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4088 u102 102),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1142,Z5212,Z1142,Z1142⟩,⟨Z1831,Z6986,Z1831,Z1831⟩,(R u113 Z2713 113)⟩,⟨⟨Z531,Z4326,Z531,Z531⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨Z2030,(R (R Z7412 u16 16) u80 80),Z2030,Z2030⟩,(R u60 Z3066 60)⟩,⟨⟨Z696,(R Z4602 u102 102),Z696,Z696⟩,⟨Z1442,Z5774,Z1442,Z1442⟩,⟨(R u60 Z2259 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3538,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4925,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1477 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R Z7556 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z167 u8 8),Z3767,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1024,Z5091,Z1024,Z1024⟩,⟨(R Z1656 u80 80),Z6813,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2532 49),(R (R Z7681 u24 24) u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z402 72),Z4147,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1184,Z5253,Z1184,Z1184⟩,⟨Z1856,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1856,Z1856⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z560,Z4403,Z560,Z560⟩,⟨Z1380,Z5522,Z1380,Z1380⟩,⟨(R u106 Z2175 106),(R (R Z7435 u16 16) u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z921,(R Z4957 u102 102),Z921,Z921⟩,⟨(R u29 Z1502 29),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R Z7587 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3868,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1040,Z5121,Z1040,Z1040⟩,⟨(R Z1737 u42 42),Z6839,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2589 49),(R Z7731 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z476,Z4200,Z476,Z476⟩,⟨(R u72 Z1239 72),Z5335,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7323,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z587 u16 16),Z4471,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1408,Z5598,Z1408,Z1408⟩,⟨Z2198,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2198,Z2198⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,(R Z4993 u102 102),Z960,Z960⟩,⟨Z1553,Z6658,Z1553,Z1553⟩,⟨(R Z2482 u111 111),(R Z7644 u24 24),(R Z2482 u111 111),(R Z2482 u111 111)⟩⟩,⟨⟨Z290,Z4066,Z290,Z290⟩,⟨(R Z1119 u24 24),Z5194,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1819,(R Z6877 u64 64),Z1819,Z1819⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7798,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u106 Z503 106),Z4258,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1307,(R Z5385 u102 102),Z1307,Z1307⟩,⟨(R u103 Z2009 103),(R Z7382 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u127 Z3037 127)⟩,⟨⟨Z615,Z4535,Z615,Z615⟩,⟨Z1425,Z5667,Z1425,Z1425⟩,⟨(R Z2236 u111 111),(R (R Z7471 u16 16) u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z998,Z5062,Z998,Z998⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z6785 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2513 113),(R Z7660 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4122,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1146,Z5222,Z1146,Z1146⟩,⟨Z1835,(R (R Z7071 u16 16) u80 80),Z1835,Z1835⟩,(R Z2731 u125 125)⟩,⟨⟨Z541,Z4346,Z541,Z541⟩,⟨Z1347,Z5449,Z1347,Z1347⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z7418 u16 16) u80 80),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R Z721 u80 80),Z4675,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1450,Z5978,Z1450,Z1450⟩,⟨(R u106 Z2270 106),(R Z7489 u24 24),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4931,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1485 93),(R (R Z6309 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),(R Z7569 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z175,Z3823,Z175,Z175⟩,⟨Z1028,Z5097,Z1028,Z1028⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6820 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2552 113),Z7692,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4155 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1196,Z5263,Z1196,Z1196⟩,⟨Z1860,(R (R (R Z7295 u16 16) u24 24) u80 80),Z1860,Z1860⟩,(R u127 Z2831 127)⟩,⟨⟨Z564,Z4427,Z564,Z564⟩,⟨Z1384,(R Z5533 u102 102),Z1384,Z1384⟩,⟨(R u106 Z2179 106),(R (R Z7439 u16 16) u80 80),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z4967,Z927,Z927⟩,⟨(R u29 Z1506 29),Z6378,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2440,Z7618,Z2440,Z2440⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨(R u29 Z1056 29),(R Z5129 u102 102),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1765,Z6843,Z1765,Z1765⟩,⟨(R u113 Z2603 113),Z7736,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z488,Z4210,Z488,Z488⟩,⟨Z1254,Z5347,Z1254,Z1254⟩,⟨Z1930,(R (R Z7342 u24 24) u64 64),Z1930,Z1930⟩,Z2946⟩,⟨⟨Z593,(R Z4479 u102 102),Z593,Z593⟩,⟨Z1412,(R Z5608 u102 102),Z1412,Z1412⟩,⟨Z2210,(R (R Z7456 u16 16) u80 80),Z2210,Z2210⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z970,Z5006,Z970,Z970⟩,⟨(R u29 Z1564 29),(R Z6736 u24 24),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z7648 u24 24),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩⟩,⟨⟨Z317,Z4073,Z317,Z317⟩,⟨Z1127,Z5198,Z1127,Z1127⟩,⟨Z1823,(R (R Z6938 u16 16) u80 80),Z1823,Z1823⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7816 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z512,Z4275,Z512,Z512⟩,⟨Z1316,Z5420,Z1316,Z1316⟩,⟨(R u103 Z2016 103),(R (R Z7400 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u127 Z3044 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4568,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1429 60),(R Z5708 u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2241 u111 111),(R (R Z7476 u16 16) u80 80),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,Z5068,Z1005,Z1005⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6791 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),(R (R Z7666 u24 24) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4127,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1161,(R Z5226 u102 102),Z1161,Z1161⟩,⟨Z1839,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1839,Z1839⟩,(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨Z545,Z4352,Z545,Z545⟩,⟨Z1353,Z5459,Z1353,Z1353⟩,⟨(R u72 Z2074 72),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z746 u16 16),Z4907,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1461 u124 124),Z6062,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2277,(R Z7500 u64 64),Z2277,Z2277⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3574,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z900,Z4941,Z900,Z900⟩,⟨(R u93 Z1490 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7573 u24 24),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u72 Z184 72),Z3854,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1032,Z5105,Z1032,Z1032⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6824 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2556 113),Z7713,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4168,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1200,(R Z5279 u102 102),Z1200,Z1200⟩,⟨Z1864,(R (R Z7299 u16 16) u80 80),Z1864,Z1864⟩,(R u56 Z2846 56)⟩,⟨⟨Z569,Z4445,Z569,Z569⟩,⟨Z1391,Z5545,Z1391,Z1391⟩,⟨(R u106 Z2184 106),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z933,Z4974,Z933,Z933⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6506,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7633 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨(R u93 Z1077 93),(R Z5139 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1791 u39 39),Z6851,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2613 113),Z7749,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4217 u102 102),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u29 Z1266 29),Z5358,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1943,Z7348,Z1943,Z1943⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z601,Z4514,Z601,Z601⟩,⟨(R u60 Z1417 60),(R Z5620 u102 102),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2214,(R (R Z7462 u16 16) u80 80),Z2214,Z2214⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3675,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z985,(R Z5023 u102 102),Z985,Z985⟩,⟨(R u93 Z1581 93),Z6770,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),(R Z7652 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4079,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1135,Z5208,Z1135,Z1135⟩,⟨Z1827,Z6954,Z1827,Z1827⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7845 u64 64),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z522,Z4314,Z522,Z522⟩,⟨Z1327,Z5432,Z1327,Z1327⟩,⟨(R (R u103 Z2025 103) u111 111),(R (R Z7407 u16 16) u80 80),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u60 Z3056 60)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4597 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1433 60),(R Z5720 u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2249,(R (R Z7480 u16 16) u80 80),Z2249,Z2249⟩,Z3456⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨(R Z1015 u24 24),Z5077,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1639,Z6795,Z1639,Z1639⟩,⟨Z2522,(R Z7670 u24 24),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z386 72),Z4132,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1169 u24 24),Z5236,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1848,(R Z7127 u64 64),Z1848,Z1848⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z550,Z4378,Z550,Z550⟩,⟨Z1357,(R Z5475 u102 102),Z1357,Z1357⟩,⟨(R u109 Z2122 109),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R Z771 u80 80),Z4911,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1465 u124 124),Z6114,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2286,(R Z7506 u24 24),Z2286,Z2286⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4922,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1473 29),Z6190,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2303 45),(R Z7521 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R Z164 u8 8),Z3763,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1021,Z5088,Z1021,Z1021⟩,⟨(R Z1653 u80 80),Z6807,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2529 49),(R Z7675 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z398 72),Z4143,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1180,Z5247,Z1180,Z1180⟩,⟨Z1853,(R (R Z7191 u16 16) u80 80),Z1853,Z1853⟩,Z2787⟩,⟨⟨Z557,Z4397,Z557,Z557⟩,⟨Z1369,(R Z5512 u102 102),Z1369,Z1369⟩,⟨(R u106 Z2171 106),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨Z907,Z4953,Z907,Z907⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6338 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z7582,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩⟩,⟨⟨Z194,Z3863,Z194,Z194⟩,⟨Z1037,Z5116,Z1037,Z1037⟩,⟨(R Z1734 u42 42),Z6833,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2579 49),Z7724,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z465,Z4194,Z465,Z465⟩,⟨(R u72 Z1233 72),Z5328,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z1869,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1869,Z1869⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z580,Z4452,Z580,Z580⟩,⟨Z1401,Z5587,Z1401,Z1401⟩,⟨Z2189,(R (R Z7448 u16 16) u80 80),Z2189,Z2189⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z957,Z4986,Z957,Z957⟩,⟨(R u93 Z1532 93),Z6546,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,(R Z7641 u24 24),Z2473,Z2473⟩⟩,⟨⟨(R u72 Z284 72),Z4055,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1101,Z5152,Z1101,Z1101⟩,⟨(R u103 Z1809 103),Z6864,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,Z7777,Z2628,Z2628⟩⟩,⟨⟨(R u106 Z500 106),Z4232,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u93 Z1292 93),Z5376,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2004 103),Z7372,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2999⟩,⟨⟨(R Z612 u80 80),(R Z4519 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u60 Z1422 60),Z5658,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2225,(R (R Z7468 u16 16) u80 80),Z2225,Z2225⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z992,Z5059,Z992,Z992⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z6782 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2510 113),(R Z7657 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4099,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1143,(R Z5213 u102 102),Z1143,Z1143⟩,⟨Z1832,Z6987,Z1832,Z1832⟩,(R u113 Z2714 113)⟩,⟨⟨Z533,Z4327,Z533,Z533⟩,⟨Z1344,Z5443,Z1344,Z1344⟩,⟨(R u56 Z2042 56),(R (R Z7415 u16 16) u80 80),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u60 Z3067 60)⟩,⟨⟨(R Z718 u80 80),(R Z4603 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1444,(R Z5802 u102 102),Z1444,Z1444⟩,⟨(R u60 Z2261 60),(R (R Z7486 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4926,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1478 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2317 109),(R Z7560 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u72 Z172 72),Z3771,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1025,Z5092,Z1025,Z1025⟩,⟨(R Z1657 u80 80),(R Z6817 u64 64),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2549 113),(R (R Z7684 u24 24) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4151,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1186,Z5258,Z1186,Z1186⟩,⟨Z1857,Z7243,Z1857,Z1857⟩,(R u127 Z2828 127)⟩,⟨⟨Z561,Z4422,Z561,Z561⟩,⟨Z1381,(R Z5523 u102 102),Z1381,Z1381⟩,⟨(R u106 Z2176 106),(R (R Z7436 u16 16) u80 80),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z922,Z4960,Z922,Z922⟩,⟨(R u29 Z1503 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),Z7592,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1041,Z5122,Z1041,Z1041⟩,⟨(R u106 Z1752 106),Z6840,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2590 49),Z7733,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z483 u42 42),Z4201,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u72 Z1241 72),Z5340,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7332 u24 24),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z588 u16 16),Z4475,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1409,(R Z5599 u102 102),Z1409,Z1409⟩,⟨Z2199,(R (R Z7453 u16 16) u80 80),Z2199,Z2199⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z962,Z4997,Z962,Z962⟩,⟨(R u29 Z1554 29),Z6666,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u111 111),(R Z7645 u24 24),(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩⟩,⟨⟨(R Z298 u102 102),Z4068,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1122,Z5195,Z1122,Z1122⟩,⟨Z1820,(R (R (R Z6934 u16 16) u24 24) u80 80),Z1820,Z1820⟩,⟨(R u56 Z2647 56),(R Z7807 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u106 Z504 106),Z4262,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1309,Z5403,Z1309,Z1309⟩,⟨(R u103 Z2010 103),(R Z7387 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u127 Z3038 127)⟩,⟨⟨(R Z616 u80 80),(R Z4553 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1426 60),(R Z5674 u102 102),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2237 u111 111),(R (R Z7472 u16 16) u80 80),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,Z5063,Z999,Z999⟩,⟨Z1606,(R (R Z6786 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2514 113),(R Z7661 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4123,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1147,Z5223,Z1147,Z1147⟩,⟨Z1836,(R (R Z7075 u16 16) u80 80),Z1836,Z1836⟩,Z2734⟩,⟨⟨Z542,Z4347,Z542,Z542⟩,⟨Z1348,Z5454,Z1348,Z1348⟩,⟨(R u103 Z2061 103),(R (R Z7419 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z722,Z4904,Z722,Z722⟩,⟨Z1451,Z5986,Z1451,Z1451⟩,⟨(R u106 Z2272 106),Z7490,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3564,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4932,Z883,Z883⟩,⟨(R u93 Z1486 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7570 u24 24),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨(R u72 Z178 72),Z3827,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1029,Z5102,Z1029,Z1029⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6821 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7696 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4156 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1197,(R Z5268 u102 102),Z1197,Z1197⟩,⟨Z1861,(R (R Z7296 u16 16) u80 80),Z1861,Z1861⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z565,Z4429,Z565,Z565⟩,⟨Z1385,Z5536,Z1385,Z1385⟩,⟨(R u106 Z2180 106),(R (R Z7440 u16 16) u80 80),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z930,Z4968,Z930,Z930⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6406,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2446,(R Z7622 u64 64),Z2446,Z2446⟩⟩,⟨⟨Z255,Z3877,Z255,Z255⟩,⟨(R u29 Z1057 29),Z5132,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1787 u39 39),Z6848,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2604 113),Z7742,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u106 Z489 106),Z4211,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u29 Z1255 29),Z5352,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1936,Z7343,Z1936,Z1936⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z594,Z4494,Z594,Z594⟩,⟨Z1413,Z5611,Z1413,Z1413⟩,⟨Z2211,(R (R Z7459 u16 16) u80 80),Z2211,Z2211⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3653,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,Z5007,Z979,Z979⟩,⟨(R u29 Z1565 29),(R (R Z6749 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),(R Z7649 u24 24),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4074,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1132,(R Z5199 u102 102),Z1132,Z1132⟩,⟨Z1824,(R (R Z6941 u16 16) u80 80),Z1824,Z1824⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z7822 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z516,(R Z4278 u102 102),Z516,Z516⟩,⟨Z1317,(R Z5422 u102 102),Z1317,Z1317⟩,⟨(R u103 Z2019 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4569,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1430,Z5711,Z1430,Z1430⟩,⟨Z2242,(R (R Z7477 u16 16) u80 80),Z2242,Z2242⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1009,Z5074,Z1009,Z1009⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),(R Z7667 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z382 72),Z4128,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1164,Z5229,Z1164,Z1164⟩,⟨Z1845,(R Z7111 u24 24),Z1845,Z1845⟩,(R u56 Z2750 56)⟩,⟨⟨Z546,Z4370,Z546,Z546⟩,⟨Z1354,(R Z5464 u102 102),Z1354,Z1354⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R Z747 u16 16),Z4908,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1462 u124 124),Z6070,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u106 Z2279 106),(R Z7501 u24 24),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3575,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z901,Z4942,Z901,Z901⟩,⟨(R u93 Z1491 93),(R (R Z6322 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),(R Z7575 u24 24),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u72 Z185 72),Z3858,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1033,(R Z5106 u102 102),Z1033,Z1033⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6825 u24 24),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2557 113),Z7718,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4170,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1228,(R Z5280 u102 102),Z1228,Z1228⟩,⟨Z1865,(R (R Z7300 u16 16) u80 80),Z1865,Z1865⟩,(R u56 Z2852 56)⟩,⟨⟨Z573,Z4446,Z573,Z573⟩,⟨Z1394,Z5546,Z1394,Z1394⟩,⟨(R u106 Z2185 106),(R (R Z7444 u16 16) u80 80),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z934,Z4979,Z934,Z934⟩,⟨(R u93 Z1527 93),Z6510,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7635 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z270 u8 8),Z3923,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1082 93),Z5142,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1796 103),Z6857,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2614 113),(R Z7762 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z496,(R Z4218 u102 102),Z496,Z496⟩,⟨Z1278,(R Z5364 u102 102),Z1278,Z1278⟩,⟨Z1945,Z7357,Z1945,Z1945⟩,(R u60 Z2961 60)⟩,⟨⟨Z605,Z4515,Z605,Z605⟩,⟨Z1418,Z5638,Z1418,Z1418⟩,⟨Z2217,(R (R Z7463 u16 16) u80 80),Z2217,Z2217⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3677,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z986,(R Z5024 u102 102),Z986,Z986⟩,⟨(R u93 Z1582 93),Z6772,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2506 113),(R Z7653 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4083,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1137,Z5209,Z1137,Z1137⟩,⟨Z1828,Z6966,Z1828,Z1828⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7847 u64 64),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z524,Z4317,Z524,Z524⟩,⟨Z1329,Z5433,Z1329,Z1329⟩,⟨(R (R u103 Z2027 103) u111 111),(R (R Z7409 u16 16) u80 80),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u60 Z3060 60)⟩,⟨⟨Z671,(R Z4599 u102 102),Z671,Z671⟩,⟨Z1434,Z5738,Z1434,Z1434⟩,⟨(R u60 Z2250 60),(R (R Z7481 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3458⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1016,Z5078,Z1016,Z1016⟩,⟨Z1641,Z6800,Z1641,Z1641⟩,⟨(R u49 Z2524 49),(R Z7671 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z389 72),Z4135,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1170 u24 24),Z5237,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1849,(R Z7166 u64 64),Z1849,Z1849⟩,(R (R Z2783 u102 102) u120 120)⟩,⟨⟨Z551,Z4384,Z551,Z551⟩,⟨Z1358,(R Z5476 u102 102),Z1358,Z1358⟩,⟨(R u106 Z2164 106),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z4912 u102 102),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u29 Z1468 29),Z6126,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2293 u124 124),(R Z7509 u24 24),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4923,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1474 29),Z6238,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7526,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨Z165,Z3764,Z165,Z165⟩,⟨Z1022,Z5089,Z1022,Z1022⟩,⟨Z1654,Z6809,Z1654,Z1654⟩,⟨(R u49 Z2530 49),(R (R Z7677 u24 24) u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4144,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1181,Z5248,Z1181,Z1181⟩,⟨Z1854,(R (R Z7195 u16 16) u80 80),Z1854,Z1854⟩,(R u56 Z2791 56)⟩,⟨⟨Z558,Z4400,Z558,Z558⟩,⟨Z1370,Z5516,Z1370,Z1370⟩,⟨(R u106 Z2173 106),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z4954,Z908,Z908⟩,⟨Z1500,(R (R Z6341 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z7583,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3864,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1038,Z5117,Z1038,Z1038⟩,⟨Z1735,Z6834,Z1735,Z1735⟩,⟨(R u49 Z2587 49),(R Z7726 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z470,Z4195,Z470,Z470⟩,⟨(R u72 Z1235 72),Z5329,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z1870,Z7313,Z1870,Z1870⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z581,Z4469,Z581,Z581⟩,⟨Z1406,(R Z5589 u102 102),Z1406,Z1406⟩,⟨Z2193,(R (R Z7449 u16 16) u80 80),Z2193,Z2193⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,Z4991,Z958,Z958⟩,⟨(R u93 Z1534 93),Z6578,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2475,(R (R Z7642 u24 24) u64 64),Z2475,Z2475⟩⟩,⟨⟨(R u72 Z285 72),Z4062,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1114,(R Z5159 u102 102),Z1114,Z1114⟩,⟨Z1815,Z6869,Z1815,Z1815⟩,⟨(R u60 (R u56 Z2633 56) 60),Z7780,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u106 Z501 106),Z4235,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u93 Z1293 93),Z5377,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2006 103),(R Z7376 u64 64),(R u103 Z2006 103),(R u103 Z2006 103)⟩,(R u60 Z3003 60)⟩,⟨⟨(R Z613 u80 80),Z4531,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1423 60),(R Z5663 u102 102),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2230,(R (R Z7469 u16 16) u80 80),Z2230,Z2230⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z993,Z5060,Z993,Z993⟩,⟨(R u93 Z1593 93),(R (R Z6783 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2511 113),(R Z7658 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4100,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1144,Z5216,Z1144,Z1144⟩,⟨Z1833,(R Z7067 u64 64),Z1833,Z1833⟩,(R u113 Z2720 113)⟩,⟨⟨Z536,(R Z4334 u102 102),Z536,Z536⟩,⟨Z1345,Z5444,Z1345,Z1345⟩,⟨(R u56 Z2044 56),(R (R Z7416 u16 16) u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z719 u80 80),(R Z4604 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1445,(R (R Z5970 u16 16) u80 80),Z1445,Z1445⟩,⟨(R u60 Z2262 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4927,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z6302 u16 16) u24 24) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2322 109),(R Z7567 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u72 Z173 72),Z3773,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1026,(R Z5093 u102 102),Z1026,Z1026⟩,⟨(R Z1658 u80 80),(R Z6818 u24 24),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2550 113),(R (R Z7686 u24 24) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4152,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1193,(R Z5259 u102 102),Z1193,Z1193⟩,⟨Z1858,(R Z7271 u64 64),Z1858,Z1858⟩,(R u103 Z2829 103)⟩,⟨⟨Z562,Z4425,Z562,Z562⟩,⟨Z1382,Z5527,Z1382,Z1382⟩,⟨(R u106 Z2177 106),(R (R Z7437 u16 16) u80 80),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,Z4961,Z924,Z924⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6350,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2395 45),Z7598,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1042,Z5127,Z1042,Z1042⟩,⟨(R u106 Z1753 106),Z6841,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2591 49),Z7734,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z484 u42 42),Z4202,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u72 Z1244 72),Z5341,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 Z1917 109),(R Z7336 u24 24),(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2939 113)⟩,⟨⟨(R Z590 u16 16),(R Z4477 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1410,Z5602,Z1410,Z1410⟩,⟨Z2203,(R (R Z7454 u16 16) u80 80),Z2203,Z2203⟩,Z3351⟩⟩,⟨⟨⟨Z87,Z3647,Z87,Z87⟩,⟨Z967,Z5002,Z967,Z967⟩,⟨(R u29 Z1555 29),(R Z6685 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7646 u24 24),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩⟩,⟨⟨Z300,Z4070,Z300,Z300⟩,⟨Z1124,Z5196,Z1124,Z1124⟩,⟨Z1821,(R (R Z6935 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u60 Z2648 60),Z7809,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u106 Z505 106),Z4266,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1311,Z5418,Z1311,Z1311⟩,⟨(R u103 Z2013 103),(R (R Z7398 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z617 u80 80),(R Z4555 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1427,(R Z5675 u102 102),Z1427,Z1427⟩,⟨(R Z2238 u111 111),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3724,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1003,(R Z5064 u102 102),Z1003,Z1003⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z6787 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2515 113),(R Z7662 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4124,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1148,Z5224,Z1148,Z1148⟩,⟨Z1837,(R (R Z7077 u16 16) u80 80),Z1837,Z1837⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨Z543,Z4350,Z543,Z543⟩,⟨Z1349,(R Z5455 u102 102),Z1349,Z1349⟩,⟨(R u103 (R u72 Z2063 72) 103),(R (R Z7421 u16 16) u80 80),(R u103 (R u72 Z2063 72) 103),(R u103 (R u72 Z2063 72) 103)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z724,Z4905,Z724,Z724⟩,⟨Z1453,Z6006,Z1453,Z1453⟩,⟨Z2273,Z7495,Z2273,Z2273⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3566,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z4938,Z894,Z894⟩,⟨(R u93 Z1487 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,(R Z7571 u24 24),Z2329,Z2329⟩⟩,⟨⟨(R u72 Z179 72),Z3829,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1030,Z5103,Z1030,Z1030⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6822 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2554 113),(R Z7704 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4166,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1198,Z5271,Z1198,Z1198⟩,⟨Z1862,(R (R Z7297 u16 16) u80 80),Z1862,Z1862⟩,(R u56 Z2841 56)⟩,⟨⟨Z567,(R Z4434 u102 102),Z567,Z567⟩,⟨Z1388,Z5537,Z1388,Z1388⟩,⟨(R u106 Z2182 106),(R (R Z7441 u16 16) u80 80),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z931,Z4969,Z931,Z931⟩,⟨(R u29 Z1508 29),Z6426,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2456 u64 64),(R Z7626 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z256,Z3878,Z256,Z256⟩,⟨(R u93 Z1070 93),Z5133,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1788 u39 39),Z6849,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),Z7743,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z491,Z4215,Z491,Z491⟩,⟨(R u29 Z1260 29),Z5353,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1937,Z7346,Z1937,Z1937⟩,(R u60 Z2950 60)⟩,⟨⟨Z599,Z4495,Z599,Z599⟩,⟨Z1414,Z5612,Z1414,Z1414⟩,⟨Z2212,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2212,Z2212⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z983,(R Z5012 u102 102),Z983,Z983⟩,⟨(R u29 Z1567 29),(R (R Z6764 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),(R Z7650 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u72 Z328 72),Z4077,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1133,Z5202,Z1133,Z1133⟩,⟨Z1825,(R (R Z6944 u16 16) u80 80),Z1825,Z1825⟩,⟨(R Z2677 u120 120),Z7834,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z518,Z4294,Z518,Z518⟩,⟨Z1321,Z5426,Z1321,Z1321⟩,⟨(R u103 Z2022 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4571,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1431 60),Z5712,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2247,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2247,Z2247⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3741,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1011 u24 24),Z5075,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6793,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R Z7668 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4130,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1166,Z5230,Z1166,Z1166⟩,⟨Z1846,(R (R Z7117 u24 24) u64 64),Z1846,Z1846⟩,(R u62 Z2754 62)⟩,⟨⟨Z547,Z4374,Z547,Z547⟩,⟨Z1355,Z5467,Z1355,Z1355⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R Z748 u16 16),Z4909,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1463 u124 124),Z6078,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u106 Z2281 106),(R Z7503 u24 24),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,(R Z4943 u102 102),Z904,Z904⟩,⟨(R u93 Z1493 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7576 u24 24),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨(R u72 Z186 72),Z3859,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1034,Z5109,Z1034,Z1034⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6826 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2558 113),Z7720,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z455,Z4171,Z455,Z455⟩,⟨Z1229,Z5298,Z1229,Z1229⟩,⟨Z1866,(R (R Z7302 u16 16) u80 80),Z1866,Z1866⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨Z574,Z4447,Z574,Z574⟩,⟨Z1395,(R Z5553 u102 102),Z1395,Z1395⟩,⟨(R u106 Z2186 106),(R (R Z7445 u16 16) u80 80),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z4980,Z936,Z936⟩,⟨(R u93 Z1528 93),Z6518,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7637 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u72 Z275 72),Z4050,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1083 93),Z5143,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1797 103),Z6858,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2615 113),Z7770,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z497,(R Z4219 u102 102),Z497,Z497⟩,⟨(R u93 Z1281 93),Z5367,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1946,Z7363,Z1946,Z1946⟩,(R u106 Z2982 106)⟩,⟨⟨Z606,Z4516,Z606,Z606⟩,⟨Z1419,Z5653,Z1419,Z1419⟩,⟨Z2219,(R (R Z7464 u16 16) u80 80),Z2219,Z2219⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3679,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z988,Z5042,Z988,Z988⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z6779 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2507 113),(R Z7654 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4085 u102 102),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1138,Z5210,Z1138,Z1138⟩,⟨Z1829,(R Z6973 u24 24),Z1829,Z1829⟩,(R u49 Z2682 49)⟩,⟨⟨Z525,Z4318,Z525,Z525⟩,⟨Z1330,(R Z5434 u102 102),Z1330,Z1330⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u60 Z3061 60)⟩,⟨⟨(R Z694 u16 16),(R Z4600 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1440,(R Z5755 u102 102),Z1440,Z1440⟩,⟨Z2251,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2251,Z2251⟩,Z3460⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨Z1017,(R Z5079 u102 102),Z1017,Z1017⟩,⟨Z1645,Z6801,Z1645,Z1645⟩,⟨(R u49 Z2525 49),(R (R Z7672 u24 24) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z391 72),Z4138,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R Z1172 u24 24),(R Z5238 u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1850,(R Z7172 u64 64),Z1850,Z1850⟩,(R (R (R Z2784 u102 102) u120 120) u126 126)⟩,⟨⟨Z554,(R Z4385 u102 102),Z554,Z554⟩,⟨Z1359,Z5494,Z1359,Z1359⟩,⟨(R u106 Z2165 106),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u127 Z3242 127)⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4915,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u29 Z1469 29),Z6146,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),(R (R Z7511 u24 24) u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28921 ok28921)
