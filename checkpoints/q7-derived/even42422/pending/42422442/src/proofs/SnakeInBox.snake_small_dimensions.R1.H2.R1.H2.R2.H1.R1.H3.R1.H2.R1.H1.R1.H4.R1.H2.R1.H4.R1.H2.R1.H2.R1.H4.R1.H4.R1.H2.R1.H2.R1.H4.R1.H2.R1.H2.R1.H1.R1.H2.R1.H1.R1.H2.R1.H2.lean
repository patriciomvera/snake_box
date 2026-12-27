import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s38064 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 8707800042780114944038) (lf 57349)) (node (lf 8486322024707295297670) (lf 900819985864613942) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 9150368781461153497132) (lf 1630279) (lf 1630279)) (node (lf 57731139051561) (lf 1130538755796418572) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 40133315338247) (lf 3424599) (lf 130855843250256) (lf 40133315338247)) (node (lf 1062944631225090188) (lf 1117009263874179139) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040730827) (lf 9150404811357684154414) (lf 16040730827) (lf 16040730827)) (node (lf 17114718439) (lf 138004279394360) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898509) (lf 756694357259911184) (lf 44531361898509) (lf 44531361898509)) (node (lf 134152566751396) (lf 7822194185559232315408) (lf 134152566751396) (lf 134152566751396)) (node (lf 65426780905495) (lf 9371954894725486215220) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827109511223) (lf 11812274184) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1220745) (lf 963864889196724268) (lf 1220745) (lf 1220745)) (node (lf 1126004372394033306) (lf 9298275985030361579536) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 876579) (lf 9150548940839411433544) (lf 876579) (lf 876579)) (node (lf 14093884496544902529086) (lf 91269397528596) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204363) (lf 3326247) (lf 1044943977013116998) (lf 1204363)) (node (lf 92919941079177) (lf 1144014369366499382) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 8264961094718503436332) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 1130531059885998102) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13490069641) (lf 3195235) (lf 13490069641) (lf 13490069641)) (node (lf 131403384971431) (lf 1144031966183538774) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978771065127054) (lf 954858786031042606) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16577896691) (lf 13288562758) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316510998665) (lf 954870333050617872) (lf 97316510998665) (lf 97316510998665)) (node (lf 93696104730989123407757334) (lf 9297942718657935556624) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1007711) (lf 900819988549009462) (lf 1007711) (lf 1007711)) (node (lf 140204310421719) (lf 792711609138135052) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 15033958544) (lf 1144021519279570988) (lf 15033958544) (lf 15033958544)) (node (lf 4228309039) (lf 783718701655769128) (lf 4228309039) (lf 4228309039)) (node (lf 1990819) (lf 1144030862041284692) (lf 1990819) (lf 1990819)) (node (lf 17114603713) (lf 7674593214670058078230) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 10000343173) (lf 3178809) (lf 1071986465498316908) (lf 10000343173)) (node (lf 3154485291) (lf 105564055928896) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 9298059827641410191404) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224444023324234301610) (lf 137999849816102) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957189) (lf 3457393) (lf 1140957189) (lf 1140957189)) (node (lf 106114751783057) (lf 136352529055856) (lf 106114751783057) (lf 106114751783057)) (node (lf 1728595) (lf 9372062977818008420398) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 16846323828) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7748434236364146507923) (lf 1135014318145765392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 819734304535265296) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305045) (lf 1135007169977909302) (lf 15101305045) (lf 15101305045)) (node (lf 66528440295481) (lf 936825693676175372) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88255274414891845003001860) (lf 95668451278894) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1441187619047702584) (lf 9371765736944066543656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241445) (lf 9372081019704308629600) (lf 15638241445) (lf 15638241445)) (node (lf 3293443) (lf 8560036937906308562980) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3211591) (lf 114362363281476) (lf 4764852231)) (node (lf 11068316684945203691532) (lf 109962102440008) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1663115) (lf 1135001672419770412) (lf 1663115) (lf 1663115)) (node (lf 130307833233580) (lf 138001998282822) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1140973579) (lf 3375485) (lf 1140973579) (lf 1140973579)) (node (lf 16308936883) (lf 6420223621556246741008) (lf 16308936883) (lf 16308936883)) (node (lf 1531287650685304852) (lf 7896107282434980642868) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 136905641074869) (lf 7305586267904576503816) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3691175955) (lf 92366493474856) (lf 3691175955) (lf 3691175955)) (node (lf 516147) (lf 8265096187314162008080) (lf 516147) (lf 516147)) (node (lf 2089183) (lf 8265105220901695832128) (lf 2089183) (lf 2089183)) (node (lf 1007723) (lf 792724803412082702) (lf 1007723) (lf 1007723))) (node (node (lf 88859811084653856798556166) (lf 963869282075697204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 954855487496159272) (lf 1613893) (lf 1613893)) (node (lf 7986798631) (lf 1130531058946473992) (lf 7986798631) (lf 7986798631)) (node (lf 3244303) (lf 96768163774502) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3490079) (lf 114361021104184) (lf 286739)) (node (lf 57727112241189) (lf 963870381587324982) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 7084360466799689891884) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500509225) (lf 16845488142) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9740061023700435124228) (lf 3473755) (lf 9076897076931306881104) (lf 9740061023700435124228)) (node (lf 61026049810471) (lf 1008923970718318627) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027382927) (lf 7822284274044454305838) (lf 14027382927) (lf 14027382927)) (node (lf 1144045712696983726) (lf 1130512371275055172) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10035389073414974177288) (lf 783705503086960656) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1499191) (lf 9150359758868735950864) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 9298276004821570879540) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260759) (lf 9127264264) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 19059081228) (lf 1008913530458210348) (lf 19059081228) (lf 19059081228)) (node (lf 8389140541) (lf 6715389554328785485864) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 9371954905720602493000) (lf 1925349) (lf 1925349)) (node (lf 17114783983) (lf 1098975076034707476) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 1062963873080770640) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 900825483422752832) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 9371765739143089799212) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150634525732254580904) (lf 1130494776941264932) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1006739467) (lf 3342691) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 123158389456992) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965257) (lf 963865985285799982) (lf 7583965257) (lf 7583965257)) (node (lf 16577880243) (lf 1130538759688732742) (lf 16577880243) (lf 16577880243))) (node (node (lf 114910844559501) (lf 1008885487811190800) (lf 114910844559501) (lf 114910844559501)) (node (lf 135801968418967) (lf 7379508356586416799760) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810635) (lf 8265096208204882935862) (lf 1810635) (lf 1810635)) (node (lf 140204310323383) (lf 8707529812508821061644) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 352291) (lf 864786790262095907) (lf 352291) (lf 352291)) (node (lf 8523341871) (lf 6715425583125804515368) (lf 8523341871) (lf 8523341871)) (node (lf 7852597349) (lf 9150593984532266614870) (lf 7852597349) (lf 7852597349)) (node (lf 16711950529) (lf 1107982275423682582) (lf 16711950529) (lf 16711950529)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 13153894456) (lf 11074117765)) (node (lf 11745468587) (lf 1135012667535654947) (lf 11745468587) (lf 11745468587)) (node (lf 114912455598217) (lf 9298113870836938735660) (lf 114912455598217) (lf 114912455598217)) (node (lf 8389501035) (lf 16845684774) (lf 8389501035) (lf 8389501035))) (node (node (lf 3020005381) (lf 3424627) (lf 3020005381) (lf 3020005381)) (node (lf 106114751733905) (lf 139646433361987) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430150867) (lf 7896026217641687826484) (lf 14430150867) (lf 14430150867)) (node (lf 112434676557187076642734132) (lf 1130538761970434152) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3556941829) (lf 1144021517400522768) (lf 3556941829) (lf 3556941829)) (node (lf 35737953542185) (lf 7379562399781945344016) (lf 35737953542185) (lf 35737953542185)) (node (lf 1826911) (lf 7896107289032050409536) (lf 1826911) (lf 1826911)) (node (lf 1693419988264583224) (lf 8707745985290935238668) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 125905692598437) (lf 1135002771931029550) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575601) (lf 8265006128515753967656) (lf 12953575601) (lf 12953575601)) (node (lf 16443547845) (lf 738675560167014408) (lf 16443547845) (lf 16443547845)) (node (lf 3449251) (lf 1062946280089419812) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 3424585) (lf 129755526299716) (lf 9597689991)) (node (lf 11068532865973856010252) (lf 1135017070347386952) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7315480645) (lf 9372080991117006307372) (lf 7315480645) (lf 7315480645)) (node (lf 1957999) (lf 127555161251944) (lf 1957999) (lf 1957999))) (node (node (lf 3154239495) (lf 3473789) (lf 3154239495) (lf 3154239495)) (node (lf 8929043885775664726162) (lf 7379454313390888255504) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206597) (lf 9371846808334429126708) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 90169080578056) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5838921751) (lf 1144006675268616232) (lf 5838921751) (lf 5838921751)) (node (lf 1007659) (lf 9371900831738748370960) (lf 1007659) (lf 1007659)) (node (lf 23623114846) (lf 9371909865326282195008) (lf 23623114846) (lf 23623114846)) (node (lf 2056427) (lf 11812323342) (lf 2056427) (lf 2056427))) (node (node (lf 96218610196615) (lf 98963563118627) (lf 96218610196615) (lf 96218610196615)) (node (lf 5704818693) (lf 1008898683024703528) (lf 5704818693) (lf 5704818693)) (node (lf 15638257863) (lf 138000521592844) (lf 15638257863) (lf 15638257863)) (node (lf 3178773) (lf 1098975077242667046) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 130853695766584) (lf 1138821)) (node (lf 31338833158153) (lf 1008913531129298998) (lf 31338833158153) (lf 31338833158153)) (node (lf 127008023060679) (lf 8264952087519248678956) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 16845537300) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9740205152083120300036) (lf 3375457) (lf 135255500439656) (lf 9740205152083120300036)) (node (lf 11142328850567594852390) (lf 117660831318102) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 13624729743) (lf 9150449847353957941294) (lf 13624729743) (lf 13624729743)) (node (lf 62129722695761) (lf 13154345028) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 79724190736521) (lf 810737552788455440) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508503) (lf 6715398548333900709904) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951430) (lf 7822284278442500816950) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113038991888536552793096246) (lf 108860778528776) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 157236471185422) (lf 1116999921515298860) (lf 157236471185422) (lf 157236471185422)) (node (lf 499757) (lf 774711502401011752) (lf 499757) (lf 499757)) (node (lf 1925351) (lf 9298276015816687157320) (lf 1925351) (lf 1925351)) (node (lf 17114718399) (lf 108861583835156) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 15570698344) (lf 2483101701)) (node (lf 128104984289417) (lf 963875879145439267) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729796874249) (lf 8265006130714777223212) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742763) (lf 137999715598372) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3342697) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1135030262339436640) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965201) (lf 1008901981559586862) (lf 7583965201) (lf 7583965201)) (node (lf 66528306159701) (lf 1130533262801600592) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14027202705) (lf 79172353941520) (lf 14027202705) (lf 14027202705)) (node (lf 855784546461073558) (lf 810727105280507920) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056415) (lf 963870383332311094) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363702) (lf 8560036924712169029644) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1400995) (lf 900827139535339566) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 810740299420041256) (lf 17114341567) (lf 17114341567)) (node (lf 7315693637) (lf 1135024762163953750) (lf 7315693637) (lf 7315693637)) (node (lf 139654621561024) (lf 108861718052886) (lf 139654621561024) (lf 139654621561024)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 1044949469739221048) (lf 13221798021)) (node (lf 15772016811) (lf 1144019866924613667) (lf 15772016811) (lf 15772016811)) (node (lf 936859236700815496) (lf 9150548925446248644652) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584194605) (lf 1130534359494672422) (lf 7584194605) (lf 7584194605))) (node (node (lf 95117487743109) (lf 3252619) (lf 95117487743109) (lf 95117487743109)) (node (lf 864788446778294416) (lf 1135043458626453624) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14430134419) (lf 7379562419573154644020) (lf 14430134419) (lf 14430134419)) (node (lf 139104664576213) (lf 7305541231908302716936) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12147925139) (lf 864783498371137576) (lf 12147925139) (lf 12147925139)) (node (lf 11511056563710617616424) (lf 9150449830861283524624) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8523604055) (lf 9298059838636526469184) (lf 8523604055) (lf 8523604055)) (node (lf 136905775554793) (lf 8781587004781436207116) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125906229502117) (lf 819754099167117364) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 9371810772940340330536) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 138000521560072) (lf 7449944167) (lf 7449944167)) (node (lf 3383707) (lf 107763145932836) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3457357) (lf 8707800060372300988486) (lf 10134610055)) (node (lf 130303739125901) (lf 1008922871206674467) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436383245) (lf 810743597954924590) (lf 5436383245) (lf 5436383245)) (node (lf 62129856897071) (lf 135251742646390) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 96216999387271) (lf 3383707) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 9150341744470226436112) (lf 64325255864341) (lf 64325255864341)) (node (lf 990909030104334484) (lf 8265105214304626065460) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150688575524852891828) (lf 7305658325498614562824) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12282159239) (lf 878297596391964716) (lf 12282159239) (lf 12282159239)) (node (lf 1564827) (lf 9371909838938003128336) (lf 1564827) (lf 1564827)) (node (lf 15101321425) (lf 9371954901322555981888) (lf 15101321425) (lf 15101321425)) (node (lf 14020088513050675347516) (lf 1107982274886811662) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 127004935774343) (lf 1135006073083625524) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111478853765) (lf 1116985074618597416) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 1130512367516958732) (lf 16040911015) (lf 16040911015)) (node (lf 3277079) (lf 1044926379994841126) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 936856486444400708) (lf 1138823)) (node (lf 10920724715757726105608) (lf 1135007172595253302) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 15503777927) (lf 9371756731943835041836) (lf 15503777927) (lf 15503777927)) (node (lf 128108608430249) (lf 138000521674774) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9731907717) (lf 3490145) (lf 9731907717) (lf 9731907717)) (node (lf 131403519221927) (lf 1135024764781297750) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071978771065159878) (lf 8265042160611307880494) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1657386792527921232) (lf 1130534361507938372) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 11879456911) (lf 864780748316999696) (lf 11879456911) (lf 11879456911)) (node (lf 93694038668630720082395158) (lf 7895990169053459496976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553853078) (lf 9150449851752004452406) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204444672183) (lf 9076734907762302648328) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1581201) (lf 1135014320024813612) (lf 1581201) (lf 1581201)) (node (lf 4362592311) (lf 6715398561528040243240) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 9298167936022699835476) (lf 1990891) (lf 1990891)) (node (lf 17114833121) (lf 134150351650836) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 16510222454) (lf 2483200005)) (node (lf 1044928033423917192) (lf 1008911880586788928) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12101532530700077006856) (lf 9371810775139363586092) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15906726091) (lf 1130537657895387172) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3244399) (lf 1155085) (lf 1155085)) (node (lf 106114751783085) (lf 1144037459110920259) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192721) (lf 1116988373153480750) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867061) (lf 16846258284) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422724115) (lf 1116971880478695440) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220062870) (lf 7084369458605781860368) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728667) (lf 9150593966940080570422) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 1044931879969292300) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 24741763391493) (lf 1008901984982138926) (lf 24741763391493) (lf 24741763391493)) (node (lf 1144019871287656622) (lf 7379517376979811090472) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6778560549) (lf 1135030259722092640) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 134150485868566) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 16375513144) (lf 2617319431)) (node (lf 24741897609229) (lf 954873085252239432) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 9150593961442522431532) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 11812167736) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 94567664820362) (lf 3449251) (lf 94567664820362) (lf 94567664820362)) (node (lf 7717953587) (lf 1144052854756982908) (lf 7717953587) (lf 7717953587)) (node (lf 64327135158293) (lf 864790092018352180) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028053) (lf 9076437670186895654920) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14295670933) (lf 1008898686447255592) (lf 14295670933) (lf 14295670933)) (node (lf 516157) (lf 900799097828081680) (lf 516157) (lf 516157)) (node (lf 1843423) (lf 954868681635692608) (lf 1843423) (lf 1843423)) (node (lf 2056315) (lf 135249326424076) (lf 2056315) (lf 2056315))) (node (node (lf 8412526037914533249156) (lf 900818886352986164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 900812291967615016) (lf 1614019) (lf 1614019)) (node (lf 7986864231) (lf 10402988040) (lf 7986864231) (lf 7986864231)) (node (lf 3293449) (lf 129753378816036) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 134153707094086) (lf 13355901063)) (node (lf 130303739076749) (lf 116559172206676) (lf 130303739076749) (lf 130303739076749)) (node (lf 1495239061718728716) (lf 7822239238048180518958) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 13503521126143666995246) (lf 1269816) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745222791) (lf 3506559) (lf 11745222791) (lf 11745222791)) (node (lf 99517816152213) (lf 6641602564839673528336) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269653250196) (lf 9371909858729212428340) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69827109511283) (lf 96766150508552) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 963870385950048390) (lf 864785690750451747) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 2056371) (lf 9371954874934276915216) (lf 2056371) (lf 2056371)) (node (lf 1843409) (lf 9298276011418640646208) (lf 1843409) (lf 1843409)) (node (lf 16980549853) (lf 127552879132686) (lf 16980549853) (lf 16980549853))) (node (node (lf 6715398561535624495238) (lf 1144021519816441908) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 954873085387358340) (lf 7084333445201925619756) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870068535266164902) (lf 16845471756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440925) (lf 8560172046994641551398) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 127554489745446) (lf 155653)) (node (lf 1384489) (lf 900827140072210486) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 9297942734051098345516) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 96767426281486) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 22541129293829) (lf 3539287) (lf 134154378182736) (lf 22541129293829)) (node (lf 1062946280693858444) (lf 1135023665269669972) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14027415695) (lf 9297978763947629002798) (lf 14027415695) (lf 14027415695)) (node (lf 140203773452463) (lf 138004547862584) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 44531361898505) (lf 774698303698001936) (lf 44531361898505) (lf 44531361898505)) (node (lf 134152566751380) (lf 7895981161854204739600) (lf 134152566751380) (lf 134152566751380)) (node (lf 12618104422856248672326) (lf 1116991671688364084) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440279127) (lf 1044931879700856840) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 10067542152) (lf 1008900880973791267) (lf 10067542152) (lf 10067542152)) (node (lf 4362575925) (lf 9372062961325334003728) (lf 4362575925) (lf 4362575925)) (node (lf 942147) (lf 1008916275210747976) (lf 942147) (lf 942147)) (node (lf 14093884496544902398014) (lf 882802293920530452) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335435) (lf 3424553) (lf 1098987172541661254) (lf 1335435)) (node (lf 128104447402149) (lf 1144021519950659638) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 819749697698054188) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 1130537656955863062) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13490266249) (lf 3228003) (lf 13490266249) (lf 13490266249)) (node (lf 131403384971407) (lf 123152819290147) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770662473870) (lf 9298113871936450363438) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443662547) (lf 16845946950) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697043081) (lf 963849490866135056) (lf 114908697043081) (lf 114908697043081)) (node (lf 93696104730988573316399126) (lf 9371729694952907980816) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558312547588390986) (lf 9150485880549023481910) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 140204310421687) (lf 9076437672385918910476) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1335331) (lf 810743601377476654) (lf 1335331) (lf 1335331)) (node (lf 516151) (lf 9150368779262130241576) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 9298276022413756923988) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16980582625) (lf 91269531746326) (lf 16980582625) (lf 16980582625)))) (node (node (node (lf 11074084997) (lf 3211577) (lf 1099008063262589036) (lf 11074084997)) (node (lf 3020251147) (lf 105560633008192) (lf 3020251147) (lf 3020251147)) (node (lf 114912455614601) (lf 9371846803936382615596) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 1130511269750145062) (lf 1941613) (lf 1941613))) (node (node (lf 3020038157) (lf 3482023) (lf 3020038157) (lf 3020038157)) (node (lf 106114751766697) (lf 138549404860528) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 9372080992216517935150) (lf 5839167571) (lf 5839167571)) (node (lf 112434676557187077582389332) (lf 16846340214) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1220629) (lf 1143993478645309456) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 9150404794865009737744) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980386013) (lf 1144014369366868022) (lf 16980386013) (lf 16980386013)) (node (lf 66528306077753) (lf 9395699724) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88255274414894044026257412) (lf 107214061568046) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 175926223028284) (lf 7379562412976084877352) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443613413) (lf 1135043453861691504) (lf 16443613413) (lf 16443613413)) (node (lf 3326211) (lf 96768029556772) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617434119) (lf 3260743) (lf 8707800059272789360708) (lf 2617434119)) (node (lf 11068532865973856059428) (lf 109958679560259) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772246155) (lf 1144008871808729132) (lf 15772246155) (lf 15772246155)) (node (lf 138554371817644) (lf 138002669371472) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1140973575) (lf 3391869) (lf 1140973575) (lf 1140973575)) (node (lf 12282388627) (lf 6641584550441164013584) (lf 12282388627) (lf 12282388627)) (node (lf 12544308434414017740820) (lf 8265042163909842763828) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104664461525) (lf 6125057697579801018376) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5838659603) (lf 1134999476013858856) (lf 5838659603) (lf 5838659603)) (node (lf 516139) (lf 954842293356625936) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 963875880890449984) (lf 1843297) (lf 1843297)) (node (lf 2072827) (lf 96766553161742) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120682653817520134) (lf 1008905279020367907) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5704851525) (lf 8265105207707556298792) (lf 5704851525) (lf 5704851525)) (node (lf 6912794663) (lf 1130533257969762312) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 936845490657034278) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 548883) (lf 3522847) (lf 1441848) (lf 548883)) (node (lf 31338833174537) (lf 963877534855512118) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430052551) (lf 7379508371979579588652) (lf 14430052551) (lf 14430052551)) (node (lf 108807751488355205487820872) (lf 1130533258372415502) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9740205138888510980100) (lf 3490139) (lf 129757942218856) (lf 9740205138888510980100)) (node (lf 61026049810447) (lf 1008923970718318659) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040845521) (lf 7896071250339426730030) (lf 16040845521) (lf 16040845521)) (node (lf 62129856946281) (lf 936856485035114564) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1225023080250851340) (lf 783715955024183312) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 31339772796951) (lf 9297933711458680799248) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211661586583) (lf 9372062981116543303732) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975162455) (lf 1044909887320424456) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 19059408916) (lf 94568939651116) (lf 19059408916) (lf 19059408916)) (node (lf 4094074925) (lf 7084324435803647606824) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 1117002666804641864) (lf 1990885) (lf 1990885)) (node (lf 17114783967) (lf 936830091722686484) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 1089541) (lf 3391789) (lf 1071971072335528016) (lf 1089541)) (node (lf 97318121808009) (lf 900827140743299136) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874309) (lf 7379562415175108132908) (lf 57729796874309) (lf 57729796874309)) (node (lf 1117020816129196200) (lf 96768030367780) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 5033287691) (lf 3178857) (lf 5033287691) (lf 5033287691)) (node (lf 7010555477762724118670) (lf 1117015860944044067) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436416017) (lf 9150548926545760272430) (lf 5436416017) (lf 5436416017)) (node (lf 16309182643) (lf 13959913552) (lf 16309182643) (lf 16309182643))) (node (node (lf 11879456905) (lf 1008913528579162128) (lf 11879456905) (lf 11879456905)) (node (lf 105015642742935) (lf 7822230214356251344912) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 954863184077553718) (lf 2056413) (lf 2056413)) (node (lf 140204310192311) (lf 792723703766220812) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 417827) (lf 864786796906020910) (lf 417827) (lf 417827)) (node (lf 1040447) (lf 7084360464600666636328) (lf 1040447) (lf 1040447)) (node (lf 7047258181) (lf 9298167937122211463254) (lf 7047258181) (lf 7047258181)) (node (lf 139654890193120) (lf 10066788374) (lf 139654890193120) (lf 139654890193120)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 1062957271447273528) (lf 13221601413)) (node (lf 11611234443) (lf 1135012670153392192) (lf 11611234443) (lf 11611234443)) (node (lf 128106595131529) (lf 9371900847131911159852) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584194661) (lf 1044926383417786406) (lf 7584194661) (lf 7584194661))) (node (node (lf 106501) (lf 3195253) (lf 106501) (lf 106501)) (node (lf 864788446912544936) (lf 139651063988336) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16309199059) (lf 8264961099116549947444) (lf 16309199059) (lf 16309199059)) (node (lf 139104933028083) (lf 1130537662727225452) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5704425477) (lf 774711505823563816) (lf 5704425477) (lf 5704425477)) (node (lf 66524816023605) (lf 7822284257551779889168) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510338135) (lf 8265042170506912530496) (lf 6510338135) (lf 6510338135)) (node (lf 1693419988264484920) (lf 108861046964236) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 99517145063557) (lf 1135014320159031342) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575601) (lf 864783494948585512) (lf 12953575601) (lf 12953575601)) (node (lf 16443547813) (lf 747682759421771784) (lf 16443547813) (lf 16443547813)) (node (lf 3482023) (lf 1098975077108449316) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 3457353) (lf 134153572876356) (lf 10134560903)) (node (lf 97318390292645) (lf 1144024264971190339) (lf 97318390292645) (lf 97318390292645)) (node (lf 5033730061) (lf 7084360467899201519662) (lf 5033730061) (lf 5033730061)) (node (lf 69826572574827) (lf 138004279984232) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9961448974183116652550) (lf 3506557) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 7822176171160722800656) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 8265096207105371308084) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298276040563618513108) (lf 8560027915313891016712) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10256777044238822162438) (lf 1144006672785104936) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11585104751533025017898) (lf 8265105194513416765456) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 193520556818512) (lf 1008911877164236864) (lf 193520556818512) (lf 193520556818512)) (node (lf 2072701) (lf 1044931880103510030) (lf 2072701) (lf 2072701))) (node (node (lf 127005338443943) (lf 98966986162228) (lf 127005338443943) (lf 127005338443943)) (node (lf 6778560517) (lf 9150593959243499175976) (lf 6778560517) (lf 6778560517)) (node (lf 15638257831) (lf 137998104985612) (lf 15638257831) (lf 15638257831)) (node (lf 3195157) (lf 1107982276497424422) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 134152230699064) (lf 1204357)) (node (lf 57728185999397) (lf 100063074869302) (lf 57728185999397) (lf 57728185999397)) (node (lf 118210990497927) (lf 810742498443296812) (lf 118210990497927) (lf 118210990497927)) (node (lf 108807751488355205487591464) (lf 1130537656821645332) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9731907719) (lf 3408225) (lf 135255768875116) (lf 9731907719)) (node (lf 11142328842320922066958) (lf 1117010366271782998) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040681615) (lf 9298023799943902789678) (lf 16040681615) (lf 16040681615)) (node (lf 1657386792662171752) (lf 16845930564) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956877) (lf 819744752043212816) (lf 9731956877) (lf 9731956877)) (node (lf 65424633258023) (lf 7084333429808762830864) (lf 65424633258023) (lf 65424633258023)) (node (lf 999917328870719638) (lf 7896071254737473241142) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775538391) (lf 114358336749576) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 157236471513110) (lf 1135001672419213347) (lf 157236471513110) (lf 157236471513110)) (node (lf 8389107757) (lf 9150359772062875484200) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 8265105231896812109908) (lf 1990887) (lf 1990887)) (node (lf 17114587327) (lf 114359142055956) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 15839133804) (lf 4630585349)) (node (lf 792726454291169416) (lf 963875884313002048) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12101532530700077023300) (lf 864785693971841068) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449960523) (lf 11007123492) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3359083) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 1135030259721961539) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192777) (lf 9150593962542034059310) (lf 62128917192777) (lf 62128917192777)) (node (lf 66528306159669) (lf 15570526312) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 7674638247921714299016) (lf 107212048302096) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1107989974220161190) (lf 9150395787665754980368) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826971) (lf 9298122883533751631926) (lf 1826971) (lf 1826971)) (node (lf 9372063017957968232630) (lf 96766418944012) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1466531) (lf 963865983540641827) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 9150395800859894513704) (lf 12819292335) (lf 12819292335)) (node (lf 7315693605) (lf 1144031961552912470) (lf 7315693605) (lf 7315693605)) (node (lf 138555109933248) (lf 114359276273686) (lf 138555109933248) (lf 138555109933248)))) (node (node (node (lf 1105927) (lf 3440961) (lf 1062963868517138488) (lf 1105927)) (node (lf 15771984011) (lf 1144019869408149568) (lf 15771984011) (lf 15771984011)) (node (lf 1044945627757707400) (lf 9298122878036193493036) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8389501029) (lf 1130537658029604902) (lf 8389501029) (lf 8389501029))) (node (node (lf 774698310208405636) (lf 3342711) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 1144050655733727352) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 7822284277342989189172) (lf 16309182611) (lf 16309182611)) (node (lf 139104664576181) (lf 76974940848136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295408787) (lf 864783491928686632) (lf 14295408787) (lf 14295408787)) (node (lf 11511308765289750364200) (lf 9298023783451228373008) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 778327) (lf 9371846814931498893376) (lf 778327) (lf 778327)) (node (lf 16712130793) (lf 9076734909961325903884) (lf 16712130793) (lf 16712130793))) (node (node (lf 125905692565637) (lf 864790088797028387) (lf 125905692565637) (lf 125905692565637)) (node (lf 581699) (lf 7822320299542938452008) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 85221278416904) (lf 7986815079) (lf 7986815079)) (node (lf 3178761) (lf 108862657576996) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3490125) (lf 127556637229126) (lf 11208351879)) (node (lf 97318390243469) (lf 1008922871206674499) (lf 97318390243469) (lf 97318390243469)) (node (lf 7315529741) (lf 9150395804158429397038) (lf 7315529741) (lf 7315529741)) (node (lf 69826572574767) (lf 138005219508342) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9731956871) (lf 3408255) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 9297915697060171284496) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 963869283820683316) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298262528114529304756) (lf 7674593206973476683784) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14429642887) (lf 810742501865848876) (lf 14429642887) (lf 14429642887)) (node (lf 2056383) (lf 1008885488885170192) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 1116998268758130752) (lf 1843423) (lf 1843423)) (node (lf 1711436586065756220) (lf 107761669537806) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 100617059360903) (lf 1135006070465912884) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907571875973) (lf 1134999473396514856) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577781959) (lf 936833944040112140) (lf 16577781959) (lf 16577781959)) (node (lf 3326231) (lf 1062940778772758566) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 13154779204) (lf 1204359)) (node (lf 10920940896786378440740) (lf 1135007169977540662) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 8486466154191170060422) (lf 7084369473998944649260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 1130511268676403222) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11342520453) (lf 3514795) (lf 11342520453) (lf 11342520453)) (node (lf 131404458762415) (lf 1135024766928781398) (lf 131404458762415) (lf 131404458762415)) (node (lf 999913480043151502) (lf 900815590502498350) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7986913395) (lf 1130537660042870852) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026940559) (lf 864770297789153296) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855654) (lf 8264925050528321617936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 9298023804341949300790) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775440087) (lf 127552476479496) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1843345) (lf 1144008871808172067) (lf 1843345) (lf 1843345)) (node (lf 4362592303) (lf 7084333443002902364200) (lf 4362592303) (lf 4362592303)) (node (lf 1925315) (lf 9371954912317672259668) (lf 1925315) (lf 1925315)) (node (lf 17114833089) (lf 90170020102166) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 4630683653) (lf 3522869) (lf 1062977067220303976) (lf 4630683653)) (node (lf 1044931881915957384) (lf 1008911876090257472) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912455614661) (lf 8265042159511796252716) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726059) (lf 96768164585510) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140957195) (lf 3285391) (lf 1140957195) (lf 1140957195)) (node (lf 97318524526737) (lf 1144037463741677664) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101206729) (lf 1135002771931398190) (lf 15101206729) (lf 15101206729)) (node (lf 66528306045013) (lf 15973179502) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12013707411) (lf 1134986279256350736) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 7379517363785671557136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 9298167919530025418806) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 1062946278478807052) (lf 2039929) (lf 2039929))) (node (node (lf 55528894308389) (lf 1008901980485607470) (lf 55528894308389) (lf 55528894308389)) (node (lf 1581121) (lf 8264961092519480180776) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1144037459111051360) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 792724804888477732) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 16509747256) (lf 4764803079)) (node (lf 59926403964965) (lf 963880284506996808) (lf 59926403964965) (lf 59926403964965)) (node (lf 876619) (lf 9298167914032467279916) (lf 876619) (lf 876619)) (node (lf 139104127590573) (lf 16845766712) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 94567463469188) (lf 3539321) (lf 94567463469188) (lf 94567463469188)) (node (lf 92487031301390908245950482) (lf 1144052852273938499) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 9150449850652492824628) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028021) (lf 792714907404632072) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 117110136283269) (lf 1008913530189774888) (lf 117110136283269) (lf 117110136283269)) (node (lf 499763) (lf 9150485859658302554128) (lf 499763) (lf 499763)) (node (lf 17114603743) (lf 9150539929242110165056) (lf 17114603743) (lf 17114603743)) (node (lf 1024123) (lf 792716007318929422) (lf 1024123) (lf 1024123))) (node (node (lf 8412526040113556504708) (lf 954862087988478004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 9298059825442386935848) (lf 1630403) (lf 1630403)) (node (lf 7449927751) (lf 9127813128) (lf 7449927751) (lf 7449927751)) (node (lf 3326217) (lf 130852890460196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3539285) (lf 135253218738246) (lf 13356032135)) (node (lf 792728653582860428) (lf 116555749425219) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495254455284219916) (lf 7896026214343152943150) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 17114718443) (lf 1007672) (lf 17114718443) (lf 17114718443))) (node (node (lf 783705509597364358) (lf 3539327) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702322573477) (lf 6715389541134645952528) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 1008905280094470196) (lf 1761367) (lf 1761367)) (node (lf 66528440377431) (lf 882802293115224072) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1237141) (lf 864785697394393132) (lf 1237141) (lf 1237141)) (node (lf 1400987) (lf 1116971880479064080) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 9372062987713613070400) (lf 942181) (lf 942181)) (node (lf 16980484317) (lf 134149948997646) (lf 16980484317) (lf 16980484317))) (node (node (lf 8486322024707362447522) (lf 864791188308672547) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1026930679425286276) (lf 7895990184446622285868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 1130531059214909452) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 108862791794726) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 548869) (lf 3440927) (lf 129753513033766) (lf 548869)) (node (lf 31338833174565) (lf 954863182198366262) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 9371729710346070769708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642281) (lf 138000521609230) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 40133315338245) (lf 3359067) (lf 135253889826896) (lf 40133315338245)) (node (lf 1433647) (lf 1144030862041055299) (lf 1433647) (lf 1433647)) (node (lf 14966988999) (lf 9371765740242601426990) (lf 14966988999) (lf 14966988999)) (node (lf 16040911023) (lf 138005084799032) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 774708755769425936) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098977826827436180) (lf 8264916043329066860560) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12617996332616565440534) (lf 1135006070466281524) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528440279095) (lf 1071953477465128968) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1269907) (lf 1008900885470511148) (lf 1269907) (lf 1269907)) (node (lf 4362575917) (lf 9372080975723843518480) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 9150593976835685220424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544365527102) (lf 11812372500) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597579) (lf 3457321) (lf 13960085584) (lf 1597579)) (node (lf 97318121824393) (lf 900825483422728227) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874311) (lf 9150404810258172526636) (lf 57729796874311) (lf 57729796874311)) (node (lf 1117020816129425576) (lf 1130538756467507222) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 7379454313395251101828) (lf 3260771) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015105872015) (lf 123156241973344) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 9371900848231422787630) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 1130531063107223622) (lf 16443662515) (lf 16443662515))) (node (node (lf 11879456909) (lf 963849490866397200) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 6715425569931664982032) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827037) (lf 9298059833138968330294) (lf 1827037) (lf 1827037)) (node (lf 135805995245751) (lf 7231790286609372577804) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 303139) (lf 819750793317302307) (lf 303139) (lf 303139)) (node (lf 8523341879) (lf 9297942731852075089960) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 9372062998708729348180) (lf 1876069) (lf 1876069)) (node (lf 16980582593) (lf 96767090032662) (lf 16980582593) (lf 16980582593)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 1108016362028974190) (lf 13221568645)) (node (lf 7181033515) (lf 1116998271643877440) (lf 7181033515) (lf 7181033515)) (node (lf 128106595147913) (lf 8265096202707324796972) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930667) (lf 1130512369261789222) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 139277) (lf 3539313) (lf 139277) (lf 139277)) (node (lf 97318390276241) (lf 138551552344176) (lf 97318390276241) (lf 97318390276241)) (node (lf 7718215763) (lf 7084369478396991160372) (lf 7718215763) (lf 7718215763)) (node (lf 112434676557187077582389300) (lf 1130533264412213352) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3556941843) (lf 1144003925214478352) (lf 3556941843) (lf 3556941843)) (node (lf 66524816023607) (lf 9297978747454954586128) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353237) (lf 9372080996614564446262) (lf 16980353237) (lf 16980353237)) (node (lf 1693419988264583272) (lf 1062926485121597452) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 99517413531813) (lf 1116999921649516590) (lf 99517413531813) (lf 99517413531813)) (node (lf 175926223028280) (lf 7822284270745919422504) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676933) (lf 1130480481410842632) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 11812503588) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 9076734940747651481668) (lf 4764917767)) (node (lf 11068532857727317475340) (lf 109964249923656) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7315529803) (lf 9298276000423524368428) (lf 7315529803) (lf 7315529803)) (node (lf 1135037413930598572) (lf 1441947) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3154255887) (lf 3416479) (lf 3154255887) (lf 3154255887)) (node (lf 16308953267) (lf 6715371526736136437776) (lf 16308953267) (lf 16308953267)) (node (lf 134704470319301) (lf 9150485879449511854132) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461493) (lf 792723703497785352) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691175943) (lf 1134999473396146216) (lf 3691175943) (lf 3691175943)) (node (lf 1007679) (lf 9150539902853831098384) (lf 1007679) (lf 1007679)) (node (lf 193520556818512) (lf 9150548936441364922432) (lf 193520556818512) (lf 193520556818512)) (node (lf 2089211) (lf 891809492772634638) (lf 2089211) (lf 2089211))) (node (node (lf 88859811120685952352403462) (lf 1008905279020490804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899512325) (lf 963862686750916648) (lf 4899512325) (lf 4899512325)) (node (lf 16040927463) (lf 1130534357481406472) (lf 16040927463) (lf 16040927463)) (node (lf 3457297) (lf 11812519974) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 127555160834104) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 1008906378532012067) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503794375) (lf 7822230229749414133804) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820840) (lf 1130493676355878932) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9740205152082650513412) (lf 3539291) (lf 130857453863016) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 117655261069347) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730767) (lf 8265006131814288850990) (lf 16040730767) (lf 16040730767)) (node (lf 62129856946257) (lf 1130517868833275972) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1225023080250851336) (lf 878297594512916496) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772698647) (lf 9371720687753653223440) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 9372080995515052818484) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826975031351) (lf 7674728314962298044424) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 19059408908) (lf 107213927350316) (lf 19059408908) (lf 19059408908)) (node (lf 499765) (lf 7379472340983537303592) (lf 499765) (lf 499765)) (node (lf 1876163) (lf 1135017065582559304) (lf 1876163) (lf 1876163)) (node (lf 17114783935) (lf 9932570644) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 872488965) (lf 3457325) (lf 1098992670099800144) (lf 872488965)) (node (lf 128104984289445) (lf 954868679756480547) (lf 128104984289445) (lf 128104984289445)) (node (lf 44535120437257) (lf 7822284272944942678060) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020815994978472) (lf 138000521789476) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1117015860944044099) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7584096337) (lf 9298122879135705120814) (lf 7584096337) (lf 7584096337)) (node (lf 9224480056519836713138) (lf 13959651408) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14026940553) (lf 79172353679376) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322663) (lf 7896017190651223769104) (lf 135802505322663) (lf 135802505322663)) (node (lf 1827027) (lf 9298113876334496874550) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 90169349013516) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351843) (lf 864786790463569966) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 7379508369780556333096) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 9371954913417183887446) (lf 7047258149) (lf 7047258149)) (node (lf 139654890193088) (lf 1044917583901818902) (lf 139654890193088) (lf 139654890193088)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 13288128568) (lf 11074183301)) (node (lf 15772000427) (lf 1135012667535679552) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 8265105209906579554348) (lf 128107132035209) (lf 128107132035209)) (node (lf 8389533805) (lf 1130531060959739942) (lf 8389533805) (lf 8389533805))) (node (node (lf 368653) (lf 3277173) (lf 368653) (lf 368653)) (node (lf 864788446912544912) (lf 1135043456478969976) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 819754095744565300) (lf 14295916691) (lf 14295916691)) (node (lf 136905641320661) (lf 1130538762775740532) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5704687637) (lf 783718705078321192) (lf 5704687637) (lf 5704687637)) (node (lf 66524279119913) (lf 7896071233846752313360) (lf 66524279119913) (lf 66524279119913)) (node (lf 8523620447) (lf 900825486107148352) (lf 8523620447) (lf 8523620447)) (node (lf 1693419988130267192) (lf 114358605185036) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 125906229469349) (lf 1144009971319988270) (lf 125906229469349) (lf 125906229469349)) (node (lf 1581247) (lf 9150449844055423057960) (lf 1581247) (lf 1581247)) (node (lf 15369543845) (lf 1130494775062216712) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 11006312484) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3375437) (lf 135253084520516) (lf 11208302727)) (node (lf 95119232770189) (lf 1144024269602144328) (lf 95119232770189) (lf 95119232770189)) (node (lf 7315480589) (lf 7896017207143898185774) (lf 7315480589) (lf 7315480589)) (node (lf 62129856929839) (lf 138004548419692) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 96216999387275) (lf 3539325) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638464533) (lf 8264898028930557345808) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 954862084565925940) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513076) (lf 792724803009429512) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159251) (lf 1144021519011135528) (lf 12282159251) (lf 12282159251)) (node (lf 1564851) (lf 963849492611383312) (lf 1564851) (lf 1564851)) (node (lf 23623114832) (lf 9150593972437638709312) (lf 23623114832) (lf 23623114832)) (node (lf 68727329366077) (lf 1071953477867782158) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 100616656707719) (lf 98963563241524) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 9298167911833444024360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 882790748511567884) (lf 16577847527) (lf 16577847527)) (node (lf 3277077) (lf 936839987327336486) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 135251742343224) (lf 1335429)) (node (lf 57727112224777) (lf 1116992774085738550) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503909063) (lf 9150395803058917769260) (lf 15503909063) (lf 15503909063)) (node (lf 136904835915977) (lf 1130538756333289492) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 11342520455) (lf 3440993) (lf 135256305746036) (lf 11342520455)) (node (lf 11142328850567594819598) (lf 1117010363385823299) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966907023) (lf 9371810776238875213870) (lf 14966907023) (lf 14966907023)) (node (lf 1657386792662171728) (lf 1130531062973005892) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 97316511015053) (lf 819734301515366416) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424633258007) (lf 7379481334988652527632) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951382) (lf 8265006136212335362102) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775538359) (lf 8560226073697495678984) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 157236471513102) (lf 1135001675037114412) (lf 157236471513102) (lf 157236471513102)) (node (lf 1024061) (lf 9297933724652820332584) (lf 1024061) (lf 1024061)) (node (lf 1892547) (lf 1008922872280514644) (lf 1892547) (lf 1892547)) (node (lf 9408965512754617893054) (lf 9002947938064399990804) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3277107) (lf 15973351534) (lf 1409392645)) (node (lf 1044931881915957412) (lf 963875879145463872) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12101532526851584983048) (lf 9150449846254446313516) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 109412288176133265261412394) (lf 16845668388) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624270987) (lf 3162479) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 1135030264486920288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 9298167915131978907694) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329415253) (lf 16846225512) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1204243) (lf 1116971880478433296) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161174) (lf 9297969740255699828752) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728715) (lf 9371909859828724056118) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 936845488912203788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1351717) (lf 963877534318641198) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 9371756729744811786280) (lf 17114325175) (lf 17114325175)) (node (lf 7852564549) (lf 9372081014206750490710) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 127553416003606) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 1098992666072973368) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 1144019866924638272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1044949476249747592) (lf 9371909854331165917228) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792429613) (lf 1130538757541249062) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 79174300680324) (lf 3375481) (lf 79174300680324) (lf 79174300680324)) (node (lf 3691421747) (lf 1144050653250650179) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 7896071253637961613364) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706483601589) (lf 9076428662987640897544) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12147925125) (lf 900827139132686376) (lf 12147925125) (lf 12147925125)) (node (lf 11511308769138242404392) (lf 9371810759746200797200) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1040479) (lf 7896161332227578953792) (lf 1040479) (lf 1040479)) (node (lf 16712114409) (lf 127552744914956) (lf 16712114409) (lf 16712114409))) (node (node (lf 8412526040113757855906) (lf 864790095440904244) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 7896107275837910876200) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1130511267736879112) (lf 7047274567) (lf 7047274567)) (node (lf 3211529) (lf 114360215797796) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 129755660517446) (lf 13355835527)) (node (lf 130304007577765) (lf 1008922877850550356) (lf 130304007577765) (lf 130304007577765)) (node (lf 7315431437) (lf 7084369475098456277038) (lf 7315431437) (lf 7315431437)) (node (lf 69826438324271) (lf 108859906113592) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 11745239183) (lf 3441023) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337380) (lf 9371702673355143708688) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098995421161226388) (lf 9150548929844295155764) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040562678857908) (lf 91268592222216) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14429905047) (lf 819749701120606252) (lf 14429905047) (lf 14429905047)) (node (lf 1466539) (lf 9150593946049359642640) (lf 1466539) (lf 1466539)) (node (lf 15101305041) (lf 1135012667536048192) (lf 15101305041) (lf 15101305041)) (node (lf 1711436586065690684) (lf 114358739402766) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 127005875364007) (lf 1144013272338382900) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377182341) (lf 1144006672785473576) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781927) (lf 1130517865075179532) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 7674728331454972461094) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3260711) (lf 1044942877501489220) (lf 1335431)) (node (lf 10920940896786378424328) (lf 1135014320695902262) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1646665) (lf 7822239236948668891180) (lf 1646665) (lf 1646665)) (node (lf 136904835899561) (lf 1130512368188047382) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13490004101) (lf 3539297) (lf 13490004101) (lf 13490004101)) (node (lf 131403519221903) (lf 1144031964036055126) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074081079438) (lf 7896161322331974303790) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 7986896947) (lf 1130538759554515012) (lf 7986896947) (lf 7986896947))) (node (node (lf 114910844559503) (lf 900827137522073616) (lf 114910844559503) (lf 114910844559503)) (node (lf 93696104730989123407855638) (lf 783705507516235792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778323) (lf 9371810780636921724982) (lf 778323) (lf 778323)) (node (lf 136905775440055) (lf 129751499767816) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1843393) (lf 1144008874291871788) (lf 1843393) (lf 1843393)) (node (lf 532543) (lf 7822203205952626606120) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 1117009263874408532) (lf 1925283) (lf 1925283)) (node (lf 17114800353) (lf 792724803948953622) (lf 17114800353) (lf 17114800353)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 1071984266475061352) (lf 4630814725)) (node (lf 1044931881915941000) (lf 1008913531800387648) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128106595147973) (lf 900814490990870572) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 138000521805862) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020005387) (lf 3375473) (lf 3020005387) (lf 3020005387)) (node (lf 106114751783081) (lf 136347495825443) (lf 106114751783081) (lf 106114751783081)) (node (lf 14027399313) (lf 1144009971320356910) (lf 14027399313) (lf 14027399313)) (node (lf 66528306044981) (lf 16846274670) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14161191059) (lf 1134996725959720976) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 7822239221555506102288) (lf 35737953558581) (lf 35737953558581)) (node (lf 1663131) (lf 9371954895824997842998) (lf 1663131) (lf 1663131)) (node (lf 66528440393833) (lf 1071953477733564428) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88253503491431971867082756) (lf 1008913530592428078) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441187619047702584) (lf 819747498674798632) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 9298276029010826690656) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 747687701855387684) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 1108013059601662008) (lf 1543626759)) (node (lf 59926403964941) (lf 1008916274136809539) (lf 59926403964941) (lf 59926403964941)) (node (lf 614411) (lf 9371954890327439704108) (lf 614411) (lf 614411)) (node (lf 138554371817700) (lf 138001864065092) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 94567664820356) (lf 3187075) (lf 94567664820356) (lf 94567664820356)) (node (lf 12282405043) (lf 1144052856904466556) (lf 12282405043) (lf 12282405043)) (node (lf 1531287650685304900) (lf 9298023803242437673012) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 136905641205973) (lf 6124994647185017716744) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954862087049461892) (lf 92366493253667) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 499755) (lf 9298059812248247402512) (lf 499755) (lf 499755)) (node (lf 1827031) (lf 9298113881832055013440) (lf 1827031) (lf 1827031)) (node (lf 1040507) (lf 792723703900438542) (lf 1040507) (lf 1040507))) (node (node (lf 1368103) (lf 954862082686738484) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 9371846801737359360040) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 16845438984) (lf 7449927719) (lf 7449927719)) (node (lf 3162383) (lf 134151425392676) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 127557308317776) (lf 7305658333200028598407)) (node (lf 1062946280693907620) (lf 116561319690324) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1495254455284170764) (lf 8264961095818015064110) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 140203773485231) (lf 2056248) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187857) (lf 13087146019) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 7084324422609508073488) (lf 134702322458773) (lf 134702322458773)) (node (lf 47834326425623) (lf 9150593965840568942644) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440377399) (lf 891809492369981448) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 10134659209) (lf 900827139401121836) (lf 10134659209) (lf 10134659209)) (node (lf 2056363) (lf 1134986279256981520) (lf 2056363) (lf 2056363)) (node (lf 827459) (lf 9372081002112122585152) (lf 827459) (lf 827459)) (node (lf 1139548161054703836) (lf 90169885884436) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8486285992611741450374) (lf 864791194952532022) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 8264925065921484406828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642343) (lf 1130533258238197772) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 114360350015526) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 548871) (lf 3473695) (lf 108863462883384) (lf 548871)) (node (lf 22542605918217) (lf 963870386754863158) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 6715425585324827770924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 1130512367651176462) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 40134926016521) (lf 3391835) (lf 8707908152260916215888) (lf 40134926016521)) (node (lf 25841409253391) (lf 1144030866671910996) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730823) (lf 7379562416274619760686) (lf 16040730823) (lf 16040730823)) (node (lf 17114718383) (lf 138005219033144) (lf 17114718383) (lf 17114718383))) (node (node (lf 1224988445433233416) (lf 878296495001272336) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134152566636692) (lf 774698308261478416) (lf 134152566636692) (lf 134152566636692)) (node (lf 12618104422856248672278) (lf 1144013269855240244) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440148023) (lf 1098975075229401096) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269899) (lf 1008900880973979692) (lf 1269899) (lf 1269899)) (node (lf 532541) (lf 6641602578033813061672) (lf 532541) (lf 532541)) (node (lf 1892581) (lf 9298167929425630068808) (lf 1892581) (lf 1892581)) (node (lf 115457101795695841518534718) (lf 1062946279015677972) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1597587) (lf 3244331) (lf 1044949474571255888) (lf 1597587)) (node (lf 128104984289447) (lf 900825489529700416) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535120453641) (lf 9297978762848117375020) (lf 44535120453641) (lf 44535120453641)) (node (lf 1049465172316979368) (lf 747687708499165220) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1138699) (lf 3309923) (lf 1138699) (lf 1138699)) (node (lf 131404458746023) (lf 123152819290179) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223433) (lf 8265105211006091182126) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 1130534361642156102) (lf 16577880275) (lf 16577880275))) (node (node (lf 14026940557) (lf 1008885487810928656) (lf 14026940557) (lf 14026940557)) (node (lf 135801968418983) (lf 7084360451406527102992) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 9371846809433940754486) (lf 1810643) (lf 1810643)) (node (lf 140204310323415) (lf 7674512144379207122956) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 319523) (lf 819750794189783086) (lf 319523) (lf 319523)) (node (lf 516143) (lf 9371729708147047514152) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 1008923971792142422) (lf 7315726437) (lf 7315726437)) (node (lf 16980385985) (lf 11812388886) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 936856480001851448) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 1116998268757762112) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 954857686519414828) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584194667) (lf 11141341222) (lf 7584194667) (lf 7584194667))) (node (node (lf 3020038157) (lf 3391859) (lf 3020038157) (lf 3020038157)) (node (lf 106114751766673) (lf 139648916504688) (lf 106114751766673) (lf 106114751766673)) (node (lf 7718232147) (lf 7379517383576880857140) (lf 7718232147) (lf 7718232147)) (node (lf 112434676557187077582258228) (lf 1130534363923857512) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5704425491) (lf 1143993478645571600) (lf 5704425491) (lf 5704425491)) (node (lf 66524279136297) (lf 9371765723749927010320) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553499295956) (lf 7822320312737077985344) (lf 138553499295956) (lf 138553499295956)) (node (lf 13872496543863466164280) (lf 107761535320076) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 95119098552453) (lf 1135002771930857507) (lf 95119098552453) (lf 95119098552453)) (node (lf 175926223011896) (lf 7896071247040891846696) (lf 175926223011896) (lf 175926223011896)) (node (lf 15906676901) (lf 1130485978969063432) (lf 15906676901) (lf 15906676901)) (node (lf 3416479) (lf 1044931881579905060) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 127556503011396) (lf 4765048839)) (node (lf 11068532865973856059404) (lf 1135017065582231619) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436432397) (lf 9372062976718496792620) (lf 5436432397) (lf 5436432397)) (node (lf 138554371768492) (lf 2056368) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 3154239499) (lf 3441021) (lf 3154239499) (lf 3154239499)) (node (lf 16308920467) (lf 7084306408210998558736) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 9298059832039456702516) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664330421) (lf 738665109437841416) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5838659591) (lf 1135014319756378152) (lf 5838659591) (lf 5838659591)) (node (lf 417835) (lf 9298113855443775946768) (lf 417835) (lf 417835)) (node (lf 193520556818512) (lf 9298122889031309770816) (lf 193520556818512) (lf 193520556818512)) (node (lf 2056435) (lf 936845489046421518) (lf 2056435) (lf 2056435))) (node (node (lf 100617059377319) (lf 1008913530995081268) (lf 100617059377319) (lf 100617059377319)) (node (lf 6778691653) (lf 9298122875837170237480) (lf 6778691653) (lf 6778691653)) (node (lf 16577798375) (lf 1130538755527983112) (lf 16577798375) (lf 16577798375)) (node (lf 3522833) (lf 1044931881714122790) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 129754184122424) (lf 1106053)) (node (lf 57727112241161) (lf 1008906378532118582) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 7896017206044386557996) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 137998641856532) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9740205152083120300038) (lf 3318163) (lf 134155988795496) (lf 9740205152083120300038)) (node (lf 11142112669538808283150) (lf 117655261069379) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040681671) (lf 864786793483468846) (lf 16040681671) (lf 16040681671)) (node (lf 62129856913489) (lf 13154607172) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1225023080250834952) (lf 810727101253836816) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424767508519) (lf 6641611572038928285712) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116066455) (lf 7379562420672666271798) (lf 135804116066455) (lf 135804116066455)) (node (lf 113039213253971786519593014) (lf 107761266884616) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 157234323701774) (lf 1116987273641295907) (lf 157234323701774) (lf 157234323701774)) (node (lf 8389107765) (lf 8264916056523206393896) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 1144024264971518024) (lf 1876131) (lf 1876131)) (node (lf 17114718431) (lf 7674728321559367811092) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 1107999869354557520) (lf 1409359877)) (node (lf 128104447385737) (lf 954868679756505152) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 7896071249239915102252) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 90170355810340) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1117015865977405536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6510223377) (lf 9371909855430677545006) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 16846028880) (lf 2007157) (lf 2007157))) (node (node (lf 114910844559497) (lf 89619862257680) (lf 114910844559497) (lf 114910844559497)) (node (lf 135801968320663) (lf 8264952072126085890064) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827019) (lf 8265105215404137693238) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363734) (lf 792724803277864972) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1368227) (lf 900815587817930787) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 8264952085320225423400) (lf 12953575599) (lf 12953575599)) (node (lf 7852630117) (lf 1117010363386036310) (lf 7852630117) (lf 7852630117)) (node (lf 139654889996480) (lf 7674728322658879438870) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 13959299128) (lf 13221666949)) (node (lf 11745452171) (lf 1135014321366990912) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747652) (lf 963864885774172204) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68727060930605) (lf 1130533259983028262) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95117487743115) (lf 3211639) (lf 95117487743115) (lf 95117487743115)) (node (lf 864788446912512144) (lf 1135043453861691459) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 16309215443) (lf 9371765743541136310324) (lf 16309215443) (lf 16309215443)) (node (lf 136905641320629) (lf 792710509358055432) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182981059645083369476) (lf 810740302842593320) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023593) (lf 864770300809052176) (lf 66524816023593) (lf 66524816023593)) (node (lf 794719) (lf 9150485886046581620800) (lf 794719) (lf 794719)) (node (lf 16712130805) (lf 8707800028486463782924) (lf 16712130805) (lf 16712130805))) (node (node (lf 99517413499013) (lf 1144021519413788718) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581233) (lf 9298023796645367906344) (lf 1581233) (lf 1581233)) (node (lf 1892455) (lf 96767426232328) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 1044925280483213348) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3391821) (lf 114362497499206) (lf 13355786375)) (node (lf 130303739125925) (lf 963886874261880899) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315529797) (lf 8264952088618760306734) (lf 7315529797) (lf 7315529797)) (node (lf 69826572574823) (lf 138005085290612) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9731956875) (lf 3359103) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 756683909751963664) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364932) (lf 9298113875234985246772) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 747672308692598792) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429642899) (lf 783720904101576748) (lf 14429642899) (lf 14429642899)) (node (lf 1564843) (lf 9298122862643030704144) (lf 1564843) (lf 1564843)) (node (lf 15101321425) (lf 9298167925027583557696) (lf 15101321425) (lf 15101321425)) (node (lf 1711436586065756268) (lf 1098975075632054286) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 127005875314855) (lf 1116991674574110772) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 9371954888128416448552) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911047) (lf 1130511268005314572) (lf 16040911047) (lf 16040911047)) (node (lf 3211543) (lf 11140530214) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 891820490170613828) (lf 1597573)) (node (lf 57728185999369) (lf 1116999922186387510) (lf 57728185999369) (lf 57728185999369)) (node (lf 14430036103) (lf 9297969755648862617644) (lf 14430036103) (lf 14430036103)) (node (lf 136904835915945) (lf 1130494776001740822) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13490004103) (lf 3473761) (lf 13490004103) (lf 13490004103)) (node (lf 97318524477583) (lf 1117010368419266646) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040648847) (lf 7896107279136445759534) (lf 16040648847) (lf 16040648847)) (node (lf 1657386792662138960) (lf 1130533261996294212) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 9731956873) (lf 864770297587589136) (lf 9731956873) (lf 9731956873)) (node (lf 65424633159703) (lf 7822203192758487072784) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 864791191529979958) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204444672215) (lf 8707800026287440527368) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1288081174635397134) (lf 1135001672419401772) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 1564735) (lf 9371720700947792756776) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 9150593983432754987092) (lf 1892515) (lf 1892515)) (node (lf 17114833145) (lf 127553281785876) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 16376004724) (lf 2483134469)) (node (lf 8560081976655523119240) (lf 1008911876090232867) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12101532530700077023240) (lf 9298023798844391161900) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040960235) (lf 1044925283906158628) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3211631) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524526761) (lf 1144037461594194016) (lf 97318524526761) (lf 97318524526761)) (node (lf 62127843385361) (lf 9371954891426951331886) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727597867093) (lf 15838961772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1543675923) (lf 1116982327450206224) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 9371756716550672252944) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056403) (lf 1008906379606097974) (lf 2056403) (lf 2056403)) (node (lf 9372063017957162926262) (lf 11812306956) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 29140078370853) (lf 1008901980485435427) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 7084369471799921393704) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 1117015860944175200) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 129752439291926) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 15570108472) (lf 1543577607)) (node (lf 1417261) (lf 1144021520621748288) (lf 1417261) (lf 1417261)) (node (lf 1044949476249731208) (lf 1008900882047959084) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 8389500973) (lf 11812429880) (lf 8389500973) (lf 8389500973))) (node (node (lf 774698310208405636) (lf 3424633) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3557187603) (lf 1144050657881211000) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 8265006135112823734324) (lf 1744981) (lf 1744981)) (node (lf 139104933028069) (lf 792711608869699592) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295408773) (lf 954855490918711336) (lf 14295408773) (lf 14295408773)) (node (lf 11511308769138242388008) (lf 8265042144118633463824) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15101321431) (lf 8265096213702441074752) (lf 15101321431) (lf 15101321431)) (node (lf 136905708437736) (lf 129751768203276) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 8412490009117514285188) (lf 864790088998453300) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 8265042157312772997160) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1130512367248523272) (lf 7047274535) (lf 7047274535)) (node (lf 3260681) (lf 127554355527716) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 130855172161606) (lf 11208417415)) (node (lf 130304007577741) (lf 116555749425187) (lf 130304007577741) (lf 130304007577741)) (node (lf 1495254455284219972) (lf 7379517380278345973806) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 69826438291503) (lf 138001997414456) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745222795) (lf 3473791) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 6420241635954756255760) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 9298122882434240004148) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 8560036922513145774088) (lf 2023543) (lf 2023543))) (node (node (lf 118209782145171) (lf 878301994438541356) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 9298167898639304491024) (lf 1466523) (lf 1466523)) (node (lf 1843421) (lf 1144019866925006912) (lf 1843421) (lf 1843421)) (node (lf 16980549869) (lf 9076734911060837531662) (lf 16980549869) (lf 16980549869))) (node (node (lf 127005338427527) (lf 1144013269854871604) (lf 127005338427527) (lf 127005338427527)) (node (lf 1026937276696404162) (lf 6715398563727063498796) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15503777959) (lf 10403020812) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 107763280150566) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 13288996934) (lf 1597575)) (node (lf 97318121824421) (lf 1144014371850010678) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535120453701) (lf 7896026213243641315372) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108474212521) (lf 16845553686) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11342585993) (lf 3162467) (lf 11342585993) (lf 11342585993)) (node (lf 96218744414351) (lf 1144031961552699459) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978771065159822) (lf 8265096203806836424750) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 111830139851395719213236274) (lf 13288824902) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9731940489) (lf 954842291477438480) (lf 9731940489) (lf 9731940489)) (node (lf 93696104703966975552176150) (lf 9150368766067990708240) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778315) (lf 8265042165009354391606) (lf 778315) (lf 778315)) (node (lf 136905775308983) (lf 134149546344456) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15101075601) (lf 1144008871808360492) (lf 15101075601) (lf 15101075601)) (node (lf 8523358271) (lf 8264925063722461151272) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 1135023662652325972) (lf 1990851) (lf 1990851)) (node (lf 17114800321) (lf 7305658333195195957270) (lf 17114800321) (lf 17114800321)))) (node (node (node (lf 9463472261) (lf 3424567) (lf 1108013063494090856) (lf 9463472261)) (node (lf 1400875) (lf 105560632983587) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 9150485875051465343020) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 91269867438118) (lf 16040943787) (lf 16040943787))) (node (node (lf 106507) (lf 3408241) (lf 106507) (lf 106507)) (node (lf 97318524493969) (lf 136350381572208) (lf 97318524493969) (lf 97318524493969)) (node (lf 123159329702032) (lf 9298276001523035996206) (lf 123159329702032) (lf 123159329702032)) (node (lf 66528305913909) (lf 16375570548) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 1134986279256612880) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 8264961079325340647440) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956932425629850) (lf 1116992771199991862) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393785) (lf 882782497342423052) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88255274378863047984037892) (lf 95665028186147) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441187619047702584) (lf 9297978760649094119464) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638241477) (lf 9372063005305799114848) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 91270471270436) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 108864805060676) (lf 2617368583)) (node (lf 59926403915789) (lf 1008916280780783688) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925323) (lf 1116987273641852972) (lf 1925323) (lf 1925323)) (node (lf 1135037413930598572) (lf 108863463317574) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 6346436645261274316816) (lf 12148170899) (lf 12148170899)) (node (lf 1531270608053633044) (lf 9371810779537410097204) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905641205941) (lf 792716006916276232) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237015) (lf 92369916395560) (lf 1237015) (lf 1237015)) (node (lf 1007677) (lf 9371846788543219826704) (lf 1007677) (lf 1007677)) (node (lf 17114587351) (lf 9371900858127027437632) (lf 17114587351) (lf 17114587351)) (node (lf 1007731) (lf 90169483231246) (lf 1007731) (lf 1007731))) (node (node (lf 30239724216359) (lf 963869287243235380) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 8265096200508301541416) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 1044920334828765192) (lf 7986798663) (lf 7986798663)) (node (lf 3211535) (lf 135250937036836) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3408215) (lf 129756331606096) (lf 1122313)) (node (lf 1062946280693907596) (lf 1117009266760155220) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027415751) (lf 819750797209681966) (lf 14027415751) (lf 14027415751)) (node (lf 16040943791) (lf 127553751547960) (lf 16040943791) (lf 16040943791))) (node (node (lf 9346855575561) (lf 136350381572163) (lf 9346855575561) (lf 9346855575561)) (node (lf 99517749035156) (lf 7379472327789397770256) (lf 99517749035156) (lf 99517749035156)) (node (lf 65426781003799) (lf 9298167918430513791028) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511255) (lf 936845488643768328) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1237129) (lf 963864884028997667) (lf 1237129) (lf 1237129)) (node (lf 2056347) (lf 1143993478645940240) (lf 2056347) (lf 2056347)) (node (lf 843843) (lf 8265105225299742343240) (lf 843843) (lf 843843)) (node (lf 2089087) (lf 747678905762365460) (lf 2089087) (lf 2089087))) (node (node (lf 8486322021408760414342) (lf 864791188510081078) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026937276495052932) (lf 783720900679024684) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642341) (lf 1130537656284774412) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 8560226090190170095654) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p38064 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5aa900c3db0b7e4802899c2972265480e2ca8597005147768ee8864a403012c21e83faa3ff142429f51df8aba14fa42fc79123be217a8fec5db080947ee02380d4a3f315843ca51f78eee1eb28fac327065a0e028f9c84d11a547c646f88a10b0907fe0d781fea3df10f42df917f8bd2189a048c1a700b2023e2f0917e8003023c00080908fb71f6c32e51ed8fee200a8f5c251070147a62f582270c49479e0d385e303c5479614c9132a3c717241fd48b1916220828f0c30d0e860bc440b91bc8a33146404651df91ba1f4c04651dd911e207a8edc5ed0f12463c8ecc5990d11475e2d38610a3ab18448e9c40523a3457c45551cf8cbe1f6e2cc86ea8a331f6c42688670809145e28b852d0a3147362648514a3971a842e485a2a38b47140b550c587b24312001c05702d6000c04651c9806602328e3c047231122c642688b10c1947163f88862a387177c2808406a38346ac02d88af011a1f6644787d8867317cc037841a866f0cdc1b68338a2b706948ad51bd834e46f2309c1a7061e08340f1916b0c25206e40d87e191a21f828dfc1a7041607848b9808ca37b175c03181e2a377069c09b830d03c605ac40e87f191761fc20adc1cb02b60c1a8dcc75d0a9a0eac3c191b7a156064a8dac55d08161442881c07b220546ce22385bf0c451bd61ce86ef8a9e4542333c6f50b161bba331c6670b12198a8d8c26711d220b6461882ca35f1ae435f8d5ca35b128424c80b501f546ae2ea8610a35317340ed44e789ce14fa8d3c6a10dd9469635085c90dd9468e0638f4ea3430ecc1985199a33241f28cfc587233b16243444f7b9ef21d0c7bd519ba10241f4345907e837f069401b825f037d46668418743209d465e350918ea32b02b407d4737815a035a399c7330b261cda815d02920561a2c8135193835e08062fa8200a29b0ebc8a6519191f6212e1b5885b109520fe46c883ea31f17b43c48730a31b09f4141824b01a9462e398872f065e144a8c4c0ad01a9461e0c380d4a30b132c35648cb91be232a8a1d1432061460e0d8824b005146063c48688a2ff0c3c0f1517d803a168a3c8c5e3080b0f4c202429b85361e443445095a12a1d0c82d517b87a6019c20348cd917623328bcc2dd070145de39f9056a2eb06bc2f885a2a2e743043e951718ab2126a8b7c06901b945b68b68b350d6e2caa8b6c6b90d7e2d9a407c80f11be1f528b5d0c1115545a612482aa9c273a141768e12a2cf1374473887991b221e28b2c68701f6126a8b1c5a30ece1a9c29f51618bca1892471c36b109e23c442348d787360efa3e3c8e30f8e224c2b447c98f92235a792c037007a3c928afc8dd10bd45760d281be8ee31d6c3b8476f8eb61dba351c7670d4614fa8adc2ed0b5a00e40e04841834e018c18681e1102f0d4c40b88dd1081037612480b301f5036606c801101b94566257810aa2a345442b4512d873644b28abc6e30da2168a8aac3930cae1dd28a9c56b22a30f0c8a7c8991136215a8a6c24905720ac28a5c7630a8a1b643be50b98c9a42e2283c507110220128a4c04f07f11eee3ea87b9801a1eec3dc51478ad61e148a2d0a91121450e8058741207145061db8794a27f17041118626a27b0f3c167513b866a145416e84c902b944e627284e90a7d44de2b181a0a26b1f440c85133835e17ac11381fc853f02cc14f80faa2630b941c0512f85ba0cca896c389078544ae89088428f2b1d943ca4845917621121ffc3d907fd44a617d8380a24f17141fb48b58b8a0ffa3f5c8df0fd5142e46e88b4890b11fc242850b0a7d449689088aca247173402883faa243237c407481582760e023e2c7c5102902de0c380b6a1f703f40d04801a1f6200288fc1c7005144662449118a21f443c400511d8cd20ac23e8c8010fa2446e448856aa233121c15851178eca08042f885f50f2944562fa81fea22706bc100511184920adc158510f91e22242886c15302ae00a2885c2490561442687e856aa20f06bc2fb8200a20b1e743cf87971add1fb645d87ec90771a8437547cf8f9e20ea42ec8df10b9440e2fb81fea203224443ec8f110f943fe3fb88929057239441550fda16a224a87dc8f111c122063e48880a1f3188422b50f7907223643fc50f591821a52879c249055943c62f38622a1df072413e462d8b0e1cc2315c62b0b0e18b2876c7cd11d543ae05c864321c523be2f68730918323bc47888bc8f971f2c46050cf8722433a874d0a911c1437e1c690dea1cf0cec1ba82b4a1cb06c40d98380a1c7092413f50e18c0a1a5a3b9c75b0ee5437e3ad86b90ee543763e587e50215436e42887f791ca1fda86cd0c9077d435e0e2827a906f21444728836a1ab0f741ef853ea1a7130c28350b7a16e1a62868c1430d5e13ca867c64f0ee9433616e90cb84920e02864d0b510a1431e16a831ca18b17241fe50c3901a430646e8816a17f42941e250bd91f6227e1df88598f9e21623dbc7b7113e1612418c8c3106120be478882ea177132427950b98d2a1dd485bc8bf216b239447150b3873a0f0c858c195215f213c856c8f1100142ae47c880991362022854c8f111dd429e1e190a591de23c442750a3870e0f0c06187fd90ae06343e6c7cd0ff94286061818d0fc7042c1e3c7f711ca1f8a1e2c3c706b20f1284fc387031542762a7909b873a064a84cc64106f614fa84bc45f0931) (ReplayFast.packedGroup 6 0xffa8eac5d50b56475292ec5910cb93f661a48b329e5b3f4c2228fd684ef1a3c2e885ab0c1622ac28584710cf23cb43178fd904ee2dec16887a50cc5493e2f291778b7618920f2cf5f1f7e184c8bb844b088a10747e981e51fa145de3098fd5083a05fc7df9177249e3f348aa8f9aa2ef05fc20e805f249e3f347eb8f9b0f220c348bb47919fa610fc7e841e58f22219c41085e307a6017c0d3817f03023f347cd8f7d061a00ec09b81e501ce1f0a92dc3b50701483e031920ea4531a9c91452598a8213c2925c6a10e9e48a28e5c8ab2383457c3c851778b5622ec7ef85d703c648ac39d874321823f7445586a1239648a43478fda9b0316a43a186108b6b16d41f647bd8f7a03aa309cf5f1f8a360430991770302492c08f803f24ae3f4c03083d323823df47e68fbf026e069c18687910bc6219c41081e5051a039c7ed87c3114200ec2df8fd0a38305fc7cd5177a2ee01b4925803f023e02941128fc4a2ef184c6c0817f1f9a3e6c7df924f061a47047e95155861a4702309c06f238623c447283391b0205fc3098f5ea143127c691c0b101a9184e7ea8f9b00ba0cdc7e6861322ee348a309c73b1fae3f6c34786129b033f548508d8122a9495e114806d014945567ea91550b7e12744508fc49b03492c01f806f1b01445e17181408fc3445c7e147bd8fc21ef2925cfd524963f442388f2ca4ab089403690cea143428403788e51fa210ac7eb524ba49601140c088df22d6494e1fd83f90b9213ca928c8ab0c15493e7e68fd7041a3efa926c4ed2189492e03780451b03106c2c383fa9a4736040b48d228c273f347eb8fdf0c263efa90dc06f11c9478e2df83faa1cf0ecc87351dda15a064a8e5c5ab0c1d470e2f7841aa3831e448dfd1dd23cd462e2e283faa2ef3f5c3a08fdea2d714b429a849aa2ab3f4c2128fd6a22f3f1c1068fbaa19f0a6485cc5f103f942867e9841f1fa1237e29288dea1331fb400648f18bee106a472c5e90835237e294849a91bb17d48c548d9887e478a309c5d70c25234602c91be919310a48e048c78eb642e2461c391214122ee2eb916a89d717b4275484780b2211a459c1af222d22a63b490989143179445048a7861e237a452c3d92395228e1e991c29137019c90d48998e7a45da447c75b22a92236098913c838706940e141bd834a06f20e0c1a5038107960d381e4880f0f4c20341e1834e07823c0c75d0f011e1e3ae87868f071d743c1485b8eb6433a204c3d308111dd63ad87748f0b1d743c2480b90b6202a3ffc85b0ffd1f9e42d87e69053226c414487391362262426c89b10e51f0e42687c28f83223c3e04865911e2192438c8c310e121ae461886a904b230c41247e591861f9234fc8d90d3d21a646c88689073236441c482391b2208a445c8e51115209e472882686d723941b5486f91ca21ba31ac8f10c6920d64788834907b23c441e42db91760b6a3dfc8d10f7d1ed646e87b48d3f232434f488b918e1a7a31ac8b30c69161645485849113229c2c24887914a1612442c8a30b09148e4468522909322242914835910a148a414c88b0a45209e443852286d721241b542db906a0b6a123c829048d1efe4138246801b1efc00647bd8f7a00323dac7b500191f063e0800c8f871f0c00651cf8eee170c8e751fd80c247f28f3c06723cd0ce61ed8338a35306b48d451858ece46120dfc5b3037d1e4603387909e4b00e4792515b8426456a8a4c3d92291449e1ec9126916b0f6445a513f8bd644fa14fc073053d05060c281408d5b1d9c3564255836209520fec1af03f907ee0d781fa83b706b40ed41d9835a07620eac1ad03a9075e0d681d683f306bc0fc43f987b20fe2320c7690c81106e1ed841a85d306cc17444d587be13523bec7630ef949261ca877287f70f641fd43f787b20fda197c077065d47fe2b091fea3e717cc8f9513380e644ca883c07b220d448e1ec9122a48f0dd41b78332a48b00a42ca81fca487132428851158f621b643d741e38bae069c88a81e2a48301b40d78225052e07f291fc529093d478e02283db23c548f6345860aa47718dc32e52398b8a483291bc2cf21960b42866c3b3219920864268820a41f083490752298bda48a284bc637212d48d62af9140a3c308348f0516b841a1d040479115a2d61842197c1af065e4452919c5350a3548c626e922f912621de4728876a45b436c1de413d827a14fa275d1d90e5d139e27584e687db0f441f6522b834e078a907c1a70bae483a914c7890e5d080603b81af065e0802913c5d50809489607b8028a44702c429f51d38baa474a910c6390a7d487e2e186370eee19728ffc6872281143628691fe892b125429f51f387b601e4287841aa377018c8dd514782ea0cda46fc20b00b2178439f91f291a715348a340098bb2002245cc3ad06692286118862689430f642df804507f5127624e852f0941211e105830f102e023a3eec8dd0fb91fce46888b88e2323c4423836a801318bc38888cf11a6237c42688a10fe61614004816a824b0494140521d8d421cba90dc30d23cd440e0d79102a3e7023c34d871123e6208227cc71f066d13d627a852709f1486638f851687fb0f641fe52178bce189290ac5350a5e1442909c2dd05fd4846023815ca41f0c340f1520d87b2012c1fd520b850a19e2904c5eb0c49023e0d3808ea40f16fc3125205826e)) (q (ReplayFast.packedGroup 6 0xf0293fc07b24fd4f661dd81a0a13342640a753d78c6e0dc41bb85bb249e45d438a8334a7ab16ec31353d39d1e3acc2108e9ea7a316342c78028a79f1714022844907f54f361ed8498a79705d49e4c71f06694f1e0d6804300511b2e36586aca78b088c31252dd8aaa4b729e1c17503054f0674f84231d1d4e8e02693a2a77f18dc8ba53bd842202329ddc20b0119480e0c28187240519962c8866497530c3c5d453b980ae022294bc1e1218606fa409d29710254ede2a7938ea76b17ac0fe4df3873a0f026f6cdf308e611bc6f64df39be611d4745431386260a429d9c0cd03194ec60ac8182a75f0f7c1ed8512a75b17142e184eea7570e6418c83c1275320fc429463d8ed218f429f53a78a9a1d7441353a5899213c29d1c2fd27054e8612782b0a73f1b4c37285a2a73b153496391450ad14e6e37e86b10e914b1e1d292c6a7334e1c9cbd0ff0ad14e569c39393a1fe15aa3f3c7e711394e4629a852f0a294e3e0ca8269a21e15a2132c26906ba09929c6d0a9215a0eac9ae81950cd2037c25152338aba48cc251538b8992157420591b50a264e2637b815f23714e1e1c880c303194e16079841709394e0e2e581daa70307a411942b38d0e0abe159836f055d4dfe2ae937d82de14529bdc71723fd4de60f38336a6bf1cac9af419782be037c0cb5377a48e0ab29bac6ff21a54dce37b9140a6e342d4968536f8e02343a9a5c6b90726193c3b888e711d220e4416934aa6db0efc9b5d0a50f054da62fa81faa6cf13440a053518aaa0eac3869350a6cb01cc0fc5363a20612729b0c67326b94d7e0ba8334a6bb0eac2aa8784816f118405b50f5895a43d29adc5c703ad4d660a192eaa3b3164c8ec53578eba1c0416a91910f054d563b2926ca6a71aa409d535182d21e1c8558196a23b037c88e534f8db60c029a6c07703f14d2e0db826326930d9c17a53478ce61e029a2c2d506820bd29a1c1d50b96171c3be52c78a9a4b1a9a0c24104cd4cfe32b8770a67b156c3ca533b88c203bc05b533983e6468297ec55125f94cde3579248a66b0e7c3c153338c6e4cc62e1865ca65f23b496844eb86620ccc0ba84eaa65b0e3c3608772a657071416f82fea587154c1d586ff25864b42991c0d126454ca612482bb01ea1a1c1db82b0a64f071417f53258ce61e12991c0cf00514c86162931f838a08ca98ec2dd06054c6e302900ca63320a44755317a1b21dca3e7c2f70f9e21ea98ac6f702be0cda989c55525914c461df884da1921dd223bc84d08ed4c3e302874aa61b077418d530b907e2012984c5c907f54c1e2f881faa60b42a43c25303899a0502980c7ff10f54bfe42c88daa5fb1bfc3c152fb84f6171c0ec52f98c0a1a6297bc3950c861dd297ac1c525e24bce3bb827ca5e3071418052ef8992144a976c4150b454bae3578302a5d3077c18d52e780e600a2972c67321e94b8e20b81730a2d4b862c592aea1eb43d43c252df90620a4296ec3ab0f064b6e8558194a5b317b439752d786ea09f296ac4c909dd4b4e35b8772a5a31adc92450e9a1d21dca967c82911f14b361d782b0a5971c343c152c9874a4b1e3808782a58b0b5438852bda57a11e2961d0e90f054b062f581faa57f11ec95ec8710ff5213642688eaa57709ec95cc24d0cb94ade27992b589de4ace027918aa563170c37692af8b3219728acc15f0dee0cd27cfc1e705553bc62e081d49dc3031c072819522b21f944034edd9f3e3b8403380651db93b867cf8ef100c63b827cfc05700b2016c7cf52ad8b824aae02181d6a437111490d512ba51a0bbc89552a58b7a4a92954c5e303c14a9e8bc86f0827704ec1744fdd80e63f72952c5e525471d5431245b589b616d2894c011016644a40ec4fdb80e63f6a950c04903ad4a7e17681bca4d31734934529d8d4a0ba294dc5cd00a2499a94cc1fd219a07fa94bc7d901114a5602685cb05fa0762949c04b07f118fe2e6805107fd095631f8254a52316642c486f0a27b046489e4001818a0002934c05107f94936027924c909321c44244495844649a221ec5bf087912462488494a51b0bbc946528f8b7a1d54311528d8b6e0702945c42308094a260ac8302a50f0b7419a512ba2560d4a942c04b23c54a0e14288d0a50302a414680ea887b10f41fd527f8bee07f293ec42100ca475293dc5cb03b149e601e8421038244948d5527785ba0ecc19a52758a4a1452939c159217549c60b78140a4df17040eb526d8992477a8e0d1c110190d5e176915b22560d5a935c5e50c4549a62f585c124cf07fc0fe81d9219a075a932c5cd03b1498e2e681d6a30b09cc0eb50b98aba14427efc06f088a02927eec2a90be2444a7edc2a921713d7e1e781a09e5b22442b441e583ca3d7a13bc569104e224a0f2cfc504ee10040f2806d044a433c24e47918bea07f2309c2e5230909de13b8fc48b0309442d1450b8a5a14d424f427784ee1cec0f2806d044a060486781af0c263cb47e98fcd07b617dc88187410e8602740bf8fdf1fba0c9c350872f0f16127c29a8461028200a213bc1e500da08940c08613083a3f5413b87911e5a3f4c7ed8f7d07a216ac2fb85d10d1e00ec0bf860b03fa3e6c455828500ba04dc285867901c216043da4277825607943098fd5044a01b420e87911e5a3f4c7ed85f703fa0a1413b52618a6614f424d4fdb9f8a433c7ed525f89da) (q (ReplayFast.packedGroup 6 0x5a42a994e1877a537e8578192a9bb071411a54dba98e2f8a144c36705120c6aa33d4670f6553661d38194a44b03e491254d7830a0b7c86554d585fe534e357814329a30e54a67d4c3031553364198809031d532e0e78155060d53267b193651fc1531e07283a728c153169f094c3a1da4922a60c82d0ff552d6a6094b517d553061a783431a7152fe0e79188a97b1fdc0c554bba6b2200aa5cc07703f952de3758302a96b0d145dd54b386ea0ab2a58d0db078552be85783c2a95b0c1c93184f4a95718dc13e54a986ea0be413d54a7a8b20f0aa31d46306ea4d62a31d46304fd529699b8756a9470b749ac54a1847e0e02a4fc37506f61602a4ec37506012aa617086ac93130c04181804d03ad26164c289890b452a965528aa90b45526e3ba9499a8b623b291ac7172469525e22f8640a92b0b7c0145493a196439417085a2a9230e4c32b877511d61f349d9546d8e5251b2a47c5350931523615694870561522e1db87650e521c8c2c0d0e50b020e02a44c2d306ea0c6c0ee82b4a4df0124937548780e607faa42c0dd232a435a885c3b72215520e1708380a90303940ca547f81ca32caa3ec58b0b0e1cd2a3dd441060951e62078450a7bf0e04872824d0b454f361ee93cc916701dc4595001a7be40028fec8ab22be47f2a3bc04b07fd1a9e35385a2a8eb02e4087547380da07e2a38c367052151be34185a2a8db1c8c2d1546b8712513aa34c4cb09dd519e38c91fea8cb49240a186af09e9518e05c93f8a8c3154c0ca545f873a0652a2ed4590781516e42c83c2a30b01248c2545990a2515e3fb93e0a8ab05a4a29c553032542de32684b1216e513aa28d0b5289f19343ba544d82b213d2a25c6430eea512647587cd27c1511e42d90ed270d51162d1871d03ea0ccaa21c2dd25e151061ba8280a87f1ad48f8543d85060a0412482ce8e3b1c5438e85a2a877071411e54398aba127aa1bc40b0a2d44a60c391289dc30e9c77052e587524b929f1c41f23a5234e3ae88d2a2bb08848ae53bb8bae4f8a988c389262149e602c93ba8b7316e493c51d588424752992c3a92649434e2a590d2a47b174491e528b80b64a2a9afc3b526bd4dfe268937ea86b00bc9dc534b869a4d2a94fc039253d1d860238d228c6b1d8431a469f8ebe1a7a445c75f11150b6e0d582da848f06a412347bf83521efaa19c3912765509e2aa9426a5970e9496553f9872a0632717c5ed1c5d4aa611393f88b6b019c954403b807616d299fc393267d228e03288a2a12b425439e874120b1497e2e4925ea7d30f6c9f4526380a2498a956c22f2559128622584a091e301ec47851a980a246a2a18c3ab215a42a42aa942703261bdc0af8514a69312b42b54261a6920982a17c3c121b64ecaa16d123247209eaa15c579097d50a642c912ca84f0eac3c15359872a1fdc85a818b26b249228eec6af0e9e492419a88e102be4772a12c1590dce0c0aa11c1e723414b2e2a892caa843155485690a903260c443c1541f8be6142420d541d8a9a15a2a0dc6e109e5506616f92e6a82f4dec3d954158a9615a26fbcdf91bee14fa283c5070325426605480352131504e2a7875d0ad6234c4488669215a453406f8194a82315a4a07d1450f053e7e1d98f9ea81b0dd40e2827ca5cf0ab415880ad25cd502e96b8300a813071496b92f0a80f0e2496954058962042aa01c0c528030e549fdc18d0ffe23b43ba53ed80e6464a3e8c7d103294f86062818ca7af1b3c2d151c780da089405243618b864efa190c113238d0c7e1908361063d497e027925ea47b169c91e529b8bea07fa8bec4450941457603685f52535433e36783028fb7170c3ed4ebba2260afc0ff49b193621a1c5364e4b861a078a723ce9f1d1e107c7554e3f82fe145271dc03d0b72457271bc07301f538ce00f917c9c5f18dc8c04e2ba2121dd208ec11d1cc9374e73482171cad372e0248e4683ab38ec71582071b9d047675b8dcb023a07547198dc883ab0474101935b009a374c2dd827503aa11062c8866083ab16ec13a81d50c4a1b6c331411d823a080c75d85eb219e0a6400f807727ae07ea08ec5330cd2080c9fc811d0a7a38bc220849e9c5f080c08e853d0a6619a42514e2780a24d6a6e9ce3304060ddc6e4830304ea3bc26e5cdcb1d6d04769f08073023a4fb26e5ce331bb23acc10b8e789b93389c6e48dcb040a374a6efce3727f6377a713ce2f0422082c7134e2f9c7e081c7174e37a802392c1038e36a803083c10a8e26a7f7372c1048dc8a7f317ac9ea53ed830e0a5c07d4e478b8e09e40eb4e33a7f639e4a0084451c66399403693ec9c67080c72382051cca4fe4719540184065004a0180a500d201bc73285bb0a7a14cc450c8a10945500e0958e64a803080ca0194011cf1500e2dd85eb013a189aa00c0431c66081472353ffa7fe084c1068e26a7ff38bc1048e3ea7f73acc9fd8e64a7fb113c05253fb84064fe471982131cf14fe6021935aa7a306140c393d0a7ef06140c3859b0b3a00a29adc27526b54fd62e0822d0c4d4fce0668af8a7e3430c8ae53ef86f6061c06a80d9009209f29f6c53d0a6644cc8f284a2a7d708c473253e9830a061c0d7807b00514f8614b8073219e4f829e3c185030e4f1a9f3c41d01154f962aa8194a7c7169c107860ea7c314f4299927f09314f7e1048fd4a7bb0e543ba53dba15e) (ReplayFast.packedGroup 6 0x190c3ba88e111d642b43e6818f031656ae0af9570ab0f1e7cac3544b81ca3da41ca80fd01ba512aad1c18102fe53bcad18c7d173e56ac3cf8cb3068e402aad5cc7d037a0e54ac58cb72b5a32ccad59312ab5b2e7ca728cb12b5a145c20584151932189c303903f1fce0c3c80655ad8dee509cad5d45711e5512e8ca944b04fd569e7178516ab4753bcad195a6ab531c0496e55a781ca3da2ad2c1df068e3f82ac6c79f2b0656347f255a380fe06f406f80c5020d5686205959f8aba1262a9cc55d2a71567631281d10b7a0c02a9ec2dd2a79566e2fa807303f95666919958aab2f19a424e551d87561554a8e55958bce1cc2a91c14302b2548c997c39503161ffc997559380d2029400880faab2312dc3018696ab1f561c63e54ef879e53ba083d3f9078e041aac6c1df2b0d562e63e8ca7196e56262a983ab259605a48db55879a6e34f4ac2c3a72ae5560e5cf8be917762fbc1d09572ab030ea497e557f8b161892a7fc39527c243b4a7f557d88b211eaabbc1fd0bea05fc19a5575849a525aa77d4ef01fa0b3aab8c143030554f6a7b871caa3b1e0c9ac88f2a9df03f416181a0a99b0b7438c8332a20b00fc13d4f6d8dee1e1a558c1d10c4920ce07294810ce653bc40341bd956a2ac4aba8d6f037a0b747b694cd106638dc3b2837f2a961eaa71bce65219920ce1d68cb5074e441465a80e510664b7437b86ff066a05d46d5483381fa32d40728e03074e0774a8e8dc1070208fc147935f106636ac40494c69c07061c71b8e02a99b55d46b781bd075a3db416e83332a7a533465a553d8dee092487982ab0f12037c96e8dc0a99b06f416e95751ade0eb419986f706623db455a80e525ba54740b681711cca54f272bce57299a3d8aa9ec38129ce05548c154cd8702521603880dc837b06f455a8ab12aea35bc69d83a31eda52141d78249299a1e7c6e095152a7a52348a685870b2217d40fb80df25ba1c346d580f726fe00a4a9fc1cf0cba09f2a9ecd3b037a0e8c7b695751ade52141d794cd0f3e3704a8a91030aaa03f433485f126ba07fc47c801900ee01b4404819302d236ac2ae8513030614dc29c90cb23f652a2a8ac249055643cc06f86692ae24f92a66cf6d2aea35bc0de94850f5634ec5f68dbd068e0ebc1248ab51b72181472b900d299a52342f582aca99b1d94a9f92a5249e0744a0554859a760e8c5f68cb52a2a0394a648347220b36f43cf8dc12ae636e27b6d575079e35ba7b2c06d0f213d7603681fe8647179434441bdaaea35bc55a8ab1037a37041d58322837b55d46b782c3037a07147ae823303ce06f416e92f1038a55d46b782c301fa2ad41d687651eba08f42de823303da07745588cb5074e0394a428e0329f20e04a36823f066a0a3c0af94cc9ebb071416e818105fd06f655a8ab12aea35bc69d83a3037a3704191c7ab1b7255cc65a83af0586092486b81c51eba0c8cabe4f5d838a092413e8e65046a43cc30e86170c6e55dc1b0c76729250c8e12490d7007e071413e81eb03020bfc9eb8637283106f669d83a3038a55d46b782c304062ad4558825705d61d941d891051b7a36e41b08233047a07742f581bd0492535c13e90d70b763994a9f90cb25ce4534169815501be47fc37b818302be063c9858322837b34ec65a9107222654f4072805300e601dc7ae8f651eb63b5c188816900623dc40de8789101a3db48af8671081154f665a911301ca54f21b0c1c506c255e60c080a3060e0bfc2de928f24ba50321b0c1c5156a2ac411a818101360c1c17f837505c20b7ca0690d706c24b9cabc9142aafb08f43aa92f1060e0b8416f80472aee4b9aabdc23d046a55e60369192aaef071430e86170eaa168c31b940aaaeb0eec87d55738ce65204ab8d0ab26b954fe1db953eaadf0dd417f556d8dee057c19d5563a60e558aab5c4730ee949463db9250aad345ac289556785a60bfaab2d369220e07e403b8516aac7441c9b2849caa970b74a7b90cd0ece552aa8ad5151a7555861c48772aabf1cac3ca555d856a087c158555b909e0f12aacd0a9284d555e37b9426aaab08840c15553873e53a2aa8d4bd10a14d1e86d88d68f031c049a3428985121e02aa7c38728b955361c3818caa970b7486683b30ed25112aa4c55d11e1551e37094acaa8b1b84aa1c159060d4f5ea7293d7060d5106a2082feaa8301fc0c154fb870e53eaa9fc6830cfa524aa9ec0731ec554ee1289496aa73523c28955378c061d32a9ac45f0cf61902a99c40b08a154c640194c6aa5f47b49f0552d8aa642caa6dd4db173d54ae3be86af0e8d54a68ff948d0bea0ab2a93c1cb060d549637b91feaa47327c0ef8d28aa4303143f1551f8eee0c1aa8ec7650ec63702a8dc345285f0e1ca17551982aa0bfaa8bc387294d54565f681df1969544e1c393e0aa23448c27a550f81ca2e7aa86c40b0939542e8818516aa130f8c23e541986da0dd4a0c5507a36e509aa82d42722b2064aa81c39d2961540642883c2a92b06cca4a54ffa89e2fa2a7ac39f29e944769ae911d27c953f623a9046a7f702e49fd54fb873e529aa7cc769049a0e02a7bc1d10dbe0c02a40c555290153d647088ed113f508444f54f3871252baa78c0690149098e327824104c553be4188294a9db039465854eb828653a6a58818aa9cf0e0417f81cf230553960e886df060d437686e8806a9c7)))) (q (q (ReplayFast.packedGroup 6 0x3c141d7824925ea435c13e82e10cb61ddc183832123f60ac41558025277d3c1608381fb0586071407e8f630f363c1416e92f105fe4bd436986e5036209340bd8f6703de168c55289bd2b0a2aea782c10703f603f416181c527ae1ddca4e8f05060d4f5e0e2940d04fa502c17f824d0da61b940c08233047a17ac71991129ec70714161836d06de0eb417f8f05a1ae4f5c6e7c18104651e061d0878086c30ffc31f804b04f507ee08381fb075e0ae43cd876329ae09247b18dcf12b625645f78f7b244a0ac433485f10cfe4d749cf88f30fee53bc0a18303060e0ddc0e883609b9f041c0fd82b90ec638dc6e74e578c0a39a26e7c10703f6092415c83af1ec61e6c3d2876329ae03f472b8f0503660b84a2585f103fe006400f8dcf277e0354871544b857209241d7914d291a16549124f63839e4bcca654f05849243cc7828f631ef636fc98d8dbaa49f073c8824f63a2c2493c0e8827c9e0b3dec6df83471a79395e1248e059cca0e02701c5f10d1107ee083879b03f5374e340939e83f70f3c0fd4ab1a9f21a220fdc1fb1ba62e7a0fdc1fb020e1d8c3d283cd2b1e0b747018cb7156e2aec6df8dbb01ca181470294db29da07f4a39807306022ac47b14e0585ba03f47b384eb02f605fc72b817105fe3c141814e0385ba041c3b180fd0756512c0ee950701ca52047018807070220c414f8e04aa0f06bc16e80fd137a32c4659860529da07f4a398019001e0c0406a81d1018a189479c54ed8bea17ac8a154738dca4e7c3128e6929f1512e2aa83ab05ba0ccc7b388338dee057ca8341fb8612560c184883303ba441c0fd930726d24d940fc94730bd601dca2580e52b3120ce184950f2a2a20cc1a38701202a4b74a768605201a54762f3957f0e61545665b95a51b7d20ce1d18db71966077c419550f8f4a041aa77c0c503114a6e28b806d25355316334935ca9431bfc96e5493828651fe1ca818aa7f7103424e4107820e43ea9ebd1fb0032444c0c085eb0479485e26787130d9e2aa2901c39527c1041e1e68106a3bb1d543d551b782fe145a7b0c68705691fbe1d58555236e4d72083c10721f506f61ca9456820f041c0de87ef05724fea3f7c1070fde3d8415c87ab0eca38da3f7c7ef020e3d8415c82490f5642de34391ff0bea52321b0c36122e93d8608382b90f3e1fbc0d781bd1ec207d485b87691c6d42de16e94f7216e0cd40bd83030d9e168c55d83ab0aaa477285bc2dd0dee54f4a8e8aba9ec3041c15c87ef04923d8415885f103fe03f41248dcf003e19fc71987671cca524a7b0c7ef020e0ae43cf8249290e3d84a4385eb0bea165406f81af244a0b7c0a894d726fe14dc0a0817f29ce2fbc5dd8be30e1a4b727b0c5910b0e54fa3f7c10705723d8408382b921e606f43f790b69b9f003c00c81d11b9d42de34387aa9ef70eaca8a47ef85721e7c12482ab21e61fbc7bd8bef15762adc89494d7244a19fc34281cf02aa4f5a3f7c2490556037c879817f030253947b38f7b15762adc69e83a30fde42b40ca85530cfe1a1424b8dad0b461c4c28b4f7ba1e619a43f790a926b93dae24b85169ecf0b741984f2181ba0e023b8c8ed0ee1373e06a827a820f43eca7781bd27f6041ca778dcf03793b5e76b8f21020a3d9a7adc5250a52128a702ce0529420a3a6e9cbe92b0a2fba6e7d4db1eb60b7490183350dee374c6e7839526b223cca138cb70f3e32c46598605216d373ea6d8f5b05ba480c19a8dd30bea07f4039801f035e373cace8f63072a51fc7bd86af29893d8e76b8f6b1ec53dee0728f7b1ec5374e37b82dd242e543c39592dd17dd373e16e953d0e3e1d4ca7c92171ba6373a901c2dd29b601dc0bd817502da07f417f92170b2a17ac0e791832406539c1c054ff9006064aa73cdd11cb6085c7354f5ba4fe07740fd930726d207e49b285eb00ee3d6ca738cb3173e31f41a390150e0e48cc65354e78f3e5594ac54f5ba9ce2eeca878f5b29920c447b854e781ca512aa6dd47300da0b74abb4ecf9dae3b3c0808efea99f1bac18054bb8a76128aa25ced729923dae10b8f6a820f53bc0838f61838a08cc7b08234a7f707141ca93fb25e20bfc3578143299d4fee1ca8375281a435c32193fa9ec30714abc4107837a041c16e833306621bdc7b089bd13720b740b8817b02da0bfc9ac81cf11e600a4a138187196e1d94a734f61820e53bc7b081bca253512c72d4f6181fa0b74198817f066605c40bd817505fe0c0c92592171e0a396c7f09011051a395a782c1d101fa512c8948f0501ca3d82782c20b1dae0a347825129a25203eaa25ce3d0416374290bd4bb29b5041ea7781bd2b46041c63e8b9f072a485c65983471df23f8410790b71961485e1d1879f196e15543f790ad215250840c99427062e3f823f7c3950fea23840c593f9266e1dd40a180b90606190c1ba827e820f512c90b8bbb01ca56b4ad895871a722eec0298071020e3f84a918182820f34e45dd81071dda085c1088fe71f7607443f78d3d0ac23b7e8b086251db7179c3ca47ef874e0394a4092dd10061cfcad9410781ca283c506820b2a46041c76f8edb0172030405d813704fe1ee41ba87ef26b254c40b55217ab1a0394a7f81df1dda3f847b08217042201c47f38fbb1f3a074418892171fd556ce85a9248ab633d8476b820b1ec556be06e919504fd56b61ca83a701ca) (q (ReplayFast.packedGroup 6 0x5aa61c48774ad4f133c29f56a58e26133c28851638be6458ab51c6f70e915a861d183ab1a7958062c385c72b39563e2ae9601287120ce1d981e707561554a11883306650a3e401880706d620c4169958f051d5a7eb4f8c5b0ca236e2b4fc64d0cae315ab4ec39d2a2d4ea616a83992bb24ea418d569ba616200ab0ad61503155a662e3865c85ef0e3417b56978b924a9a17bc2f72c250076011801d01f55a561da85612d0e19ec3ca45fd8ce217f434b56938cb2196ca3656918e2e4732b47c7f102d55a3638c8794ad171afc6cc56898c860a0a962c3a125895a1e2b085a328da1a043ca56858e564732355c6ab09a20ba214ac2b9075e0a52b26d64d19ae593c665564dad0a593cb2656859ada0d0468a568385ca0ccab40c2b703ce0ecc7bd523f8a4a48fab3fc2b703ce0ecc87955cb873e572a269c4d30d594eae16a93aaacfb449430653ab867a4eaab3dc2e90d521d5ab3cc76705ce0e02b3bc02100260352b3ac2492a470e34a919673a15a42a488e5671871a56e2b29c3832ca559be3fb9668acdb028c228566b870e0f0ab34c38d27c154be1ca83a72a5d599e2058454a8bb0e1ca2e483785aa0cf441b56658fee584ab31d61321da4cb2b30c3c321b6584ab18c7f72c61597eb098d94acbb071c04d823cacb706b40d7823485ef053417b5659807e0352b2bc5870d115956171833485131d743808288a8b30d2ca2c83c4aca70e7cb28c34b07814c36380930cac9f0cf41a28cfcac9b0d2c69c564ba15a42a49f2935d01be592aa58c0a303054ece1c894b12765592e33482b4a61b0e941a082d50aaa509c96e935711ea037c11f883f261a0aaab24c6432c8d096e12d9190ac8f1abc3be56458d421cc23f1c38d018a4f8425887e2aa5f54bca40555f876a557ab21c6b30d7a1612b20c5e90b45529e1c694a6a8b30e34a2c563f87361ff63fe83c2ac7b130c26f563b807e011c0c15341a68253049d95639878658de8579454ab7b079c7cf82af06ea56f2b1ac62104754dde1d981e7057a58d440488f9284e4d7437b866926ed58d615e83ab0aaa4f940c980df02be58ceb198f9ea96706440af937928461e24a59563386ea508ab18c8512b194c2e1ca930a85470b8ca11425585460952b17c14502921f0ab12c5c72c4958b619282aaac570b8c1c056298492438c13e80492c4f17040ec510b8d0e442a0a0c181028155060c9814302be5502b12c04303b1588e85690a92a0a0dd488e4295849243ac479880322390a4e14a83630525588638f817509f249fc28b561f8b7a18942c986ecac3b1704141561b8d1a1dd2b0cc1752c2f15748e6561585e64922b09c38d029a062a875c3950fee42d487550b7875e42da88ec3ab2239584686f88eb0f9a480aadcd5b92a4542de12490b6a8ab0e8ca2a560f8b0e1bb285bd0b70d0e43ca875d3f921d61dd2b06c019001e0352b05c1df2c1549960289264ac170394a64530b8fee42d40c582f124910c760b48553063a4c2c0c94837877a20dc17a56098b7a1bb2a2ec33d28b943de87b8ccb0692345287bc33f0686335a17bd0f705ed581e36e85a28ee30e543b893f8ac0b09fc13e804924f5580e011801501a91b263648dbf0e0e36b2364c7010e1a36a2363d559109d15ee364857b0d8d51be33e946eac03128caffc40b097d57f61c28266abf718e42514107820e43eaad1d5a30ef957e602782feabef3dd47a680ff1e2557d600b939f2be70c0c0268300abe3009400b80d2aa33072ca8c55efab721fd2af6c3a5284350843fa55eb8aaa0eac0c94107818a03f408380d9079e3cdaaf4c6e70a8a1df2af3c3ab284157960c095deabc700fc8e353e587564f92af0c40b2465577eadf804305fd57768549312a897512c15a55dba88e3132aecc3990779575e2e085bd060d575620595698aba55a2ae9c66901be0aba9b1d363055d57462cc85910e6923be47782acab9f170c32f55cd8bea1cd2ae5d0bd0f0956f63c495bcab93093c05b55c7836206bc15655b7a44a56daae2c45f24d9570e2af8794a5b74d741d5855525b5570610a8ef8ab7f0bfcad881d6a88b171c32f46cf85ba1b7c3679444a3d71da48f555bd85420ccaaddc67f0d0a168aadcd0a9298a1d741d190ad21524f9418a80df0e2208fc15855b7855e4e840f98028862b0e942aa9427062a064aa41c76729053b5e15882ab0be207fa12ac0b304a93b3e7678ed701fe040c79a55b589a214faad9c38507854bb624f849d08be4bb2950d5b125420bfaa82c555075642b48549504ab630bfc2e58302ab5b1bdc28d55a38602171c4c4559d846a08f40369112ab335304133558f83ba0ccaa93c1552a4d56361cf83c285130e84854883d05121c42ac5c719066951261ca94492b0f0e54a2755318e2254c2ac1c6511e9d55fe3018698aaf31cac94348b985ba22e2abbc5f50e6154fe3f4814eaa7b0b749af55318722548a3ddc7bb0119548e3fa93e0a987530c9c34ef783be0d1ca644eef84263f9a3b8c7ff0ee13b8e7778ee304263bdaa8ac5370a5613c2a87c7fb105a099276dc5e51db5541e38394ed8986141e2a98506a9b7092415b827c9ba719ec6e943c7878e043aa39d195001e4622a25d10309454f5e2058512a67302dc342802903ee0ad27b1c06900da0aaa782c1712671041e08390fa83f7031479b4107820e03f40fd82c3038a) (ReplayFast.packedGroup 6 0x1b4021822101495efe2e493ac9c5712b43268e2aaf7b194432b8b7caf7716ac21091aaaf73175c30857b780ca140420457b58bca189abd9c39d07060b541de8319109d58b61ba962caf6319cc46957af89720394bd457ad873a153c8a957ab8726193c71557a98a9e1f427e0c3b31f815e9e3a9862aaf4b0d14aec41c3807216dc0e157a3809e5e860228182902f205c8f34037806e0bbc0e1579d845a5e72bcfc27324c55e76139926ea2f7178c8bd50559faa41547c5c2f31f154dae1cf855126d65ceabcdc7f728fd5e662a084eeaf2f152c2b38891215a5152bcac54f0ad64514a1357939faa3c4c108904eaf2314d429484eeaf1f155c9774b59895e129c5ac540f8a9a503abc6c65117294eb62a090ba8acb159487e9248a4434eb432e876924415e2e30283470e995e26ab0873f07815e1e16e9288a8330b84add9418909b0e24327884d2b655e1636d877ca17b0e0c1a590bcaf070eac97e5781870659428c8c75d04824644992577f871a062aba4c07327694086810849ca03b0ea4a085017a03a10bc2149016abc70e1cba441218242578a8cbc74f232d572607b95c889a70b9c269553b8cfe54eaa09c3ab28254b9eae392e684c30e2c130538d8aaa4e329abc3a526ad48b61c3922cacf30614b3c577d91265052982c54d260a15a2bbdcbd12b122edabbccf0f08563c6abbbc391031948660ba9218aa8f0564aa3574987225d22bbac1cf05fd5dcebac8498a48b06bc922577198724e7460d5271a866306a916d22d03193f8e0a892709dff3bfc1038fe2a91f179ca4756e581ca5b92bb7cc75192a5624645576d8aba128aa6cc0e529b15dae2a79398aed314c429d849eaecf02e40c457658aba144ab70c52d2dc1443e887856aaec717dc2d1576198365624617575f873a56cabaec3ab11a54086a1c841a842b08541038ffe84a7094c320501da03a108c81051fda3fa48f2badd0311e02085c805574f80a20fe277ed73d1df95cfe2a6974e9dfb3c3cb9f8f1a9df73c0c77d84211df95d6629a852909e55d5e1c8818aaeab0e1c8a9540fa81e15aaba9c38729d14c169828890ae9f0e1cba7575186da0c02ba7c39f22a552fe13e94bf04fd4d960399364ae9b14c429d8498ae970dd416e948cae930e5461b572781aa073cb93574787562e9aba2c42f20c15d0e02584f4ae831cc428d573dae7a419c2119072ae7f1084788573d885210bc82f573b87125632938c4d124e15ce61cd95b2a6cb4d943c89286ae6f05d47b3548fa91e146ab9ad12307ee45242e48306ae67402477f820b1fc55cc62de85c106015cbe2388f36ae5b1c043868d64ae5703145aa5729873e5262b7ac38722a1416e7d5905b062e3fba028c0512de95c9e13e80472add5c969cf877ca8231534a0857239f8a3f941038f00ae430804288571f82be09a2b7ec1ad2df944d62a79134ae3b5154519571b85ba0ed419857198b8e4aaa938c2df24e119962c38664ae2f056417f5715870e5c4e1ce83c2ae232c44a2a8b18ae1f0e1c37a570d8dd20c02b85c011001e03eab84c87709b95c1ea57818ea9fb53f482957058286427ab81d43318695c0668d94551acd5bfe1c387fcadfb06bc11956fb8fee50ca75bd06f20fa10a47894ded9bda3adaa3bc5c528ed1c8e1da87232d055be61cd93b2adef05a4134525b80de010c052510fa21e064a7e7c63f060d09a62a7826903253f06a3687949f7b010ca784f0b8eca0b7492d4eeba8fa20ea773cc1b27322ce2031c0631c953b8e7758f0b1dce082410a8ee29e173bac10b820d1dc53b9e773820f1f793bae7758f0b040a08447714f0b9fe2081c7854eeb9f9e3f041058eeaadeb012c027947aade70dd4182540b83a216f4a054eedade63f847f382171dd95bceb798f03041a3be2b79c20f04164032b78c15102aa48923b7c6b70edd5bbea2a8b38addb153c2b554cf835a06cca6756eb80e201a40c1549987125264ab054cf8b42163ca6750d9a80e0e2486c56e98a9e0e743e856e78a9e42ca9edd3db03295b961d393b6adc73f941868fa6aab70e740ca90ad2ab54e3e2a7839d271d5b8629a84a2a96f0c0c35095b1296d5b7e439856cadbb0e141c48b0aadb7152c28156d98b3e165439a511da15242b412482bb07664472b69c09f0c2e5b4ab03d1ed28a9006e00d800f02b90c661d383188d9b1b34b03557f895255fa85ec39f217a4bf2a87c0cd0ca2543ca195341819a19449a056d783ea1a14157519da2c217948ce5689872a1fdc85a93f90eea02e4b4442f78d7e0bda18cd0ad107a1c440c7828706315146992945111e55b560f380f505554d4e9a98380ada707bc11d56b78b961bb2b45d6b72d1633fab5bc6b92d6d5b2614f91f4803b0074b6485a2ada3117c25150f780ee444a194d0f717762ebc19e8bc8827f0ca409f56cf807e4622b66c021003603ea353d0d50d4e14fab65c349069a35b2b64ce33004a03eab63c2e907015b1611a82330146188a7c4c2ef05da3e2209fc13f28e1072e0e5809b046551c635482e8863b0e8c18e52e983be0d1ca3892e8ad87151427756c18b861bca151c16d05455afe3709288878f03141e393e0ad7b0e3498656bb875e0ae4b394f1584123c52a40c3a929015ae61d99622ad6f1adc67556b5909e56cab59c04d04f55ac62ae9430ad5f5a9437956ad882e01f2b55c3830785))) (q (ReplayFast.packedGroup 6 0x217e7498ea3083e3aba40fc81f083a448c74948479d2e023c72e481f843e10ac217841d1bba000492d8eaf025e399a3ecd62f0b09087e75a81db835a17040ed40018002087c73347398ed21d9c1ed976280771d9c3b285f50e5d000e210803a8003000c0008eb48e6f016407f92808003000430b87630eca1eac17ec19d0f59078e2bc8eae800306b42e081db045a078c73e80012f961da43b397c90b460bf474480332fb6080c3b387650e721d4c39b47399c8a3aa4048881f0fb249e217ec53106e61d941bc85371d26108c39c83331ce60bf43108a6d14061c342888a5a85fb0de41b9833304061d94724830f1446285c37f82fc8e731d4c3b387650e6f1cbc0ba873085fb46fc8bd41e380065f2c6f0822d1ba1076e3b4876707b65902001c0031a49045608a87368007000cbe585fb0476080c17e81db00b6475421485d5108e10a402d91d283b70bf400197cb0bf608ec73e8001040606b40ed8e431d1201642eb81e301224304455885f08623a342438e991a421ce242fc5d7108f475c39cc08f1d2d078e74487670eca3a74046850f0be647cc2d28739083a0c240f141db84060bf421785ab03b61f6445797b91c91076e10181db1c910bf60018e7d0ece1d8c39d87431d82172c37596b705fa54520edc059113502363b4853b06fe14c42958e9d1d120f6c8b140039cfa000c692808d03b613b63a18ec083b75f2c2fd823b00063494046820303b613b42d385a9011e3b2a276c02d1191023604684ed0c7d076ebe585fb0476076cbe487630b4e16a46ff8ecb04e619920edc20300063494724842923965ee2046ce490852016c101885f005e3842001d7c90b9e17341ec97cb0bf608ec73e82030ed214ec1bf853106e614ac3b28379035a000c6e68dd7034e458c2f783331bce37943a0830f18ee023c6a18a131bc6169c3178d21115a47c438484151a61000e00197cb0bf608ec0478eb88007080c73e97cb0bf608ec0018ea32f9214c42e681ad07b214ac3b4853b06fe458c2d385cf1d8639243a088b10121000e04783e11a4e1a2c75c40019cfa34d4000822d1d69000669a8003011a392404786690e82174c69286f704060164048881f21821f644558d21108e0bac000889b1d2d0006047822d04065f242fc91a904e637f40168001011210c407f8eb10912382a046c0031a6a349410181db011e228c2d3808d1c9d228e3a085d30c1a22ac86088a3086202444688e509147392402c88ba83b71d042e9808f011a393c70b8e510b4e1a4402b88d10c2222ac457915f0fb2228c44d81da91a310bc21481db9b8e3912047c7690ec62342046c059011e4304455881f0fb21d042e9884705d6375445d808d0002475c2d2802b03b609d41398dfc9bab0164047881f0fb2226c2148d269b8f17bcbe497d49a4f3a8c7498ebd0bde5f22692d7cb1bb931de3b487630d16378c468c27528890d562438de4800734d4116837906e60cc4be582030006377472483550be63b0a44dc42f23910d5602c83db0ed21d9c3b281ad2f92168c2d285cb06aa3ad4468889b0e7123467128ecd0e86392a44dc0590ece14c43b285370a2a1cc439d8e4b1c3d0d5675a842f1d25000e69a822d06f20dcc19897cb04060d54be497db1dba1d9c3b2889b000637846e68de71baa0c3439885ab0e76078a001c89b0006234244dc7670eca38847128e1d1c365f1c39c873109f61cec20391d12f75000e18680031136483c75240038ece1d9440e881f0fe21f64001808d09f600cc39c8e9c91a31d9c3b28e4d1c8a395472187310b5600cc39d88c886ab39242e797cb1dba34d4116820306aa17b47648de71c4a3aa4214920f103e43043ec88ab000202346c08e01005e3b3413993a31c290d562e797cb1dba34d4116837906e60cc410187650bf20d541868dc71c42387421488d10e66474c63b48d18a6214dc28943558a6214dc28982030b9e48ac86088ab103a21142c3822d2f961da43b187650e661cec7518355050a0adc32f88d11a4a37846f28de31a43169c345860c91a3173cbe5820311a237848eb8de291a3161c2e788d11a420d4a1aac7650e66080c2e7922b218222ac40f87d9103a21143f8822d2f960d5463b4d25af96080c21483532f860bac8d44d2185d600ac0ed4c779b8e38842148d810e9e388a1aac355083a45521aac7650e661cec3b18c771a423794763842900060d54692936b1a4d34863b28d211c32349a690c6731c32348263bcc771c333ad42148ddc9a6b0de41b983312f96080c2988537035a08ec2e097d92fba173c30b85e50bd2146c7618edd06e60de41988e5b1cc20df41b982ad0eca386470b8e5106221404bef8d350ce634c270cc08f103e2194bdb8e18afbf320463d86ff19095f760d6837906e60cc4be5823b0b825f643b487672f925f742d14a0b9446282c37f8a16afbb0f6c1bc837306625f6cbee86211cfa39241ed85310a6e146c70f8765061a288c5058a170dfe3b0abeec5310a6e0f6c28d837906e60cc43b28a0314b629b43868e871caa0c3471257db9bba3a8c2118e92afb31da43b385310eca179c39c93af0b455f5e749842b1d5d5f562438e8cafa73a8c2108e92afa31d0473e57cf887e0feabe6c46f1cd95f2e1158e66af931da43b381ad07b217342d157c78baa175c72257c59d724f3c75757c39d4a3a542118de0af83) (q (ReplayFast.packedGroup 6 0x39f4be485cf06a2448c22484470876377475a8ea3005e085c02d8518822b000c31f8001000649941bc9288811b5f44761404d8002000c0268eb91c4e399a026c08d022a3744000800324c6190c1be811504fe1294026811b00065f2429d853109361a14034811123290136026811b800610fc8914115800618fc00092650ec61d941bc83cf2d7e1eb2047c7630eca1eaa046c07f094a000cbe49123011e1a3408a84550bde023208ac5e51d79023e00184a50002448c04797c90b9a0f640d6811503b61794026411580fe1da429d837f0a6214ac22a873922c616c4764408f80fe129400197c90bf6023c2068454811f448c001408d8d221a34763404d894a5d32001c04d108e000c23880010a7614c429585370bbd018614b9768809b3a4c2378003809a000c0308ea5114600042e080031d1239848c284751be1018610f804d800601840268e891b8e3a62026c0611d5e023402680031d4501360268354811b0184001808d1d4e00cc45185a700060d443b487651cc20a6472297c700b239dc45d8ea90bda4a0c344408d80c23abc2438ebc80c3399c757808f00c21744451868b1bba045445185a700060d440d68e7d042e183c45590c102363a6c2e58739011a0244721411b9d82172c08d41159d5e228c047868b0ba201846ee81150c5e000473e85a70ec6085c5f986af0a6e14ac2778961114104562e8868b0c5e169c1a88001115a22dc30793bb042e3904905927e811f228c0018e891cc211d46f88129108101860018ea3009b0004221812d24b5000e001804d00c237d473184010a7614c408a406180063a4c026806108ea3ac2030c08f1cc50136749800308021da429d85310eca018402685c10bca2114344849b053a5f32026ce93000211bc238804d1d8a372c6fd404d809a01847498471041d01360308e9308de01340018401000214ec298808f0f6e3b14727820d1d05083e00184010a7614c424d80011fb637a471e8049009a000c2008001041e3744034811127f904560248273022a126a030c40100065d32026c04d0ed21d8c03096991d2d0186001804d1d1a0d4400085ab1d2a1a445ec85ab00c11ede7ed849a8b570004001804d0b823a342398def230a3972026c04d08de16aa026c0030ed21d8c02696991d61013602685cb0ed21d8c32e8eb88bbf3ae46e58df6809b01340a19515000610041a8800108e21edc26d8bd3089e207c2ef48b1879e1eb2026c0010a5614dc708929509de01323dbc0011d96372c6ff404d809a16ae0018eae809b38442378471009a16aa2efc5c100021edc6fe404d809a00042e085df1b961ede8c28e6c8bbf00046fe935b1bd116ae238846f00024a541a8806117a60f9c1f481810b5637ac6ff8dfb1b8a1d0c02d93e32f7516ae00092951b963a0c7628ecb1bc61d0c464406180061004227400386a2000403085ab11623a4c73e8ec30e86000c10b820d1bba392473385f5011e49549208eb91d7a47f470440039cfa1d0c76185d51b0222b4455885d2182457c00187b71c2237742ef8e49065e49f470f48a192ba50fc5f045dfa41e177a420c27301b11ede2ea928a8237000429d85310a5614dc047811a8b5701847618ec10b961d3c450411b9d72461442040619d2622c408d8ebd0b560d440008e7d2fa21edcbdd88ab22be23447248fdb00c1234603388ba8f6f083473382991c91177e0be8e1e8b63393437b837306f23a04199820b061e2ef2030c351244e018470442998ed21d9414c8e028237207c45897d11d2616ac2ef86f702360f4c1a88eb90d1618bc91e88ab0b623b043ab869b157a1eda2d8ceb91d2616c42c380010ece1d8c1bc92952a2a1bcc23a8df9254209cc73348b182363ad239ec3cf0f5d16c62ef86f7023610041e983510a6214dc75a8e930a2216ac2d885c70b963ae4760868b0c5e1a6c39e860b115a47c43ab8abc8b6316ac1a887690ece1d940d685a30b62228e75c881f811e399a2d8c68b0c5e23f45658a910dfe1c24928411b9cce023c08d8eb90b82228440f800122c23af4749862f0b82000431285e70b9e48241e985b11d823b0c724869b034e47c440c8e7d0123082c04848a180021d9c3b192952a2a1baa08dc08f0236170400087690ece06b430a85a3002e075c139853b0a6214ac29b8eb91d26210623a8df6823750ac08d8840903f207c0968001103e11347de8840903f207c0478dd0903f37742e08401000214ec298844d255a5ed440f8fbd09452106298840100021704bda94ba903f0df44204351883a207c1a891232fb521163b487630cb920767518ddd084e3aba1a8c81f0002010c1a8962724ca2074be98ea49083048c097827e903b207c000835124ca010cb13881d08423ad240ed7d31d290d4645180690a62007c40f87690a761d9c0d68351103a3a942e088d10b452076451806b103e38740368e4500d2381c04982eb00020dcc1bc97c71cfa0834186833115ca0394420860317790d4645182eb06e601ac03680010ec61d941bc88a11cfa0cc47248e1f061a08349078817177e2f0440e874107562114a13835111f60e24a2d48a191623ad44518069103e107429d85310b822282458c8a300d214c440f853b116239ac468c5e5094522c6451801f0ed21d9c0d685a30b823ad2451c00100861074052812d083a207c891885e91373a8c75a84252f89) (ReplayFast.packedGroup 6 0x22aa63bc3b529992fae257856a9783057c84e4bb38dc2513254dc22f03b128761c390b288ef2ecc25d83db07b211445e085950b1a11dc3d188a088ef2ecc25d84770ab20f6c1ee849b0b2a166c5f58689055219a406f83d908a22f042c688a10ea605fc501833703c62b7454d935114392fae5e085950b1a0f6c1ec879d0c4659b43124bd38572438a5e0c3db07b22ecc5dfc4bb089d2ece0198bb3033a28aa5d9c57907b60f742ac849b01be11dc019801f004a0e1c0cd80fb0d0e29b42aa90b2957b03944e14a9181ca273a52dc64d0cae2632274c4e9203d288e2ab8512908b0dbc13d44d9875e45a2097c3af21e5048e0f18ab4806700cc1ec812f14b6048c26c8231144515c60bf8fb2824704bc0198571045208c452d820320163f94091880d2182479c0bf96e282470f6409780330ae208c480d822f1f8a211481982031c7606fc12b8f37024657c22b8ca9107b22af41ed93d3083a15c2548c12d00652116019812d025e2a4420e8844957b0f6c1ec97d31d6921162c688450ae12a4601983db07b24fac9e94a5b806604bc1ed8a5b1ff6089480f4a5b87b6296c7e9812f0066413480f823120e605fc0c08fb11f22483c861915a8ae315c425f4a7d876a56f252dc3db025e00cc115901e825f005c00f841d006602941ed812f0256407a097c017003e107401980a507b2296c26c812f2062108480d4a5b883a16342ca86269447409420f901a89b31364830842120f91366212841f20cd00ce20e85950b1a0f6c1ec84d92e7a00cc3134a17adbe23aa2efd61313f100ce01984d907b60f648268423209100ce10183d907b61364b9e841d0b2a00cc21185df20da285c11393f51fee3f44048803110324484946928f20d5285e26c803308460f6480d45df89b216342ca83d907b65cf420e83ec806716341ec83db09b25cf42ca841d0c461d4c1ec83db09b25cf42ca841d00664a3c83c403387b641ec26c83d920be00cc2ca973d083a080c80f822727ea3fec7e985df012122962af853e89b3107426c88a5097e04c47804a1387b20f7cb614a0387b60f7c85c48bb82f613d2452c3d907b65f6c452857109b30f6c1ec84d91e1e3c4420f8f1289b30f6c1ec84d907b60f64830842320dd22961ed83d92782376242fc54f0746443a23bc5592799078e08b81e308ed15c61ee83df0ae1078e1ed83d903c622942bc8e4683c70f6c1ec885f094a078a2b8c5750ae214fa2efd0c3251911de45d811708ee10ac20f842d0bbe0f6c78890730462407a23bc8bb0bbe11dc08b83db20de108c2108f1320fa2586118902491fb0e74a4c48bb87b211dc83083db07b2417c2ef8117084a109c1ec8f0f20ce08c480d45df88ee045c20e85950b1a0f6c1ec85df20c2417c212862720cd177e20e85950b1a0f6c2ef841f0856189c83945df883a16542c683db20de1084313907c89b310b4213905e88ef0e541ec84d908ee29d445d8199147a0e742ef95008c7718eca3f48d185ba4c9a464c55321351ede4ae920288ef136425283d90f6e232444985df08ee29f2464c4a50ad91ede25288fd0ad915be0d481ab06d51366252856f0ada224c3fb90b528fe492426c90b527ba1fdc9fc875b08da153c41345ab874e5eba2b7c56f2cc6045c2cd85950b1a167c45589e7024e04c40968aa50ed6166c2ca858d0b3e0f64326865d0b563d2446880cd130916ae2c68595083a0f6c1ec862706a115be1f181178ade232408b85ab14ea598c2e6c5b1115516ae2bb87b703c616ac2ac90d48b5715e475541178b56173429281168b9b0f641ef85cc91a30b140e28282822f232445d856f07b60f741ec84bd0936045c22845b187b60f642d848c99192234447ec8930fee42d49fc847527b923463db96ec91931edc2b788c911fa12f445d84771266480c06288d092bb031495e48fd8f6e0f6483048d18ff61fdc43888930ad6147c23c4477872a38aca27864d0a3e11da2b2c6b70ac923262bc83d91d1a3a2c45245b1897a16c23dbc7b70add228e1cf83c09143028c31247b7894a0f641ed88a108a202843b5859b0b1a005c012865d01aa1edc45d8559114522ee2cd85950b1a167c4959449154922ae495810713cd228e1ec84a51bda22ac2398e97114522ae1ec8def114522962b988a38aee4352450c4a5103f0f641ed8451095a12bc05089328bbf1fdc85a946528fd16c605084508adf16c452f881f2dda16c41ec889111261fdc85a947f27f249249ee81430d5e13d452c85df09b23a4c2b74847872a1fdc85a8841aad64fe240fc5b114be12b453245cd8b9a13ba3dbc47108de500231dd0ed27b9177e3fb90b528fe136c92445b1833616c22d5c3d907be15042d585cda9a613c22d8c91d289229922d5c3d907be5e622b7c4d70ed61d6c1ec8e8f0a8e43542a4846d1069146632180b9280113a681c85011f4d110e31b863b056111062c3844087db1d4c311408981fe02221aac05700624ef21a8d0171df50a763739786852f1d3c2e18777234d087e278930909e5083e3a18bb283b71d0c8954129a04e084c804411b8b860fdc27484e50eee488432e86630ade18ec25f8561222a0b1ca1641158c6e595c32e405b80b62fac6db86071b09016e02d8be90c062f5a02dc6050c12360a026c03d07d900be2f988a4800300040268eae80071c6c28840018002045494a8e110006))))) (q (q (q (ReplayFast.packedGroup 6 0x747b48abd152212e41efc3a92f6104be24583b123f1009e39d80330b3616542c68027003e005c2cf8025025e0f7c922801d123a0b0c072897d1ee10f7e097873b006611dc24583af0572453412480df07be59fc24c91ff0f561d8c3c58e7107011e2e01380170b3e0ba48c490d689331cec23b81170b2a167c39896d90f16126489a815f275d0f7e2458033229a037c12482b90e7616542c6801f0c4a07fc4b683df0eca1e6c8fa8a131cae259a1efc32f0b2a0f6c2cf83df2eca1cba4b6c5950b1a1cec31291ff12da25dc96e8aca92ef181481f496da5ba25b2097c12f0b2a166c2cf858d091600cc4aa801d0e760f6c1ee897692fb122c2ca83db07ba167c4bbc9772eda1cba4bbc48b07b60f743c584a292ab0ebc15c90f2923b11dc08b8b59138612e4bca879b139d04be1e780330916166c2ca858d0b3e04bc00e8955123a3dc24aac5950b36167c2c6848b006604bc00e8477022e2d644e184b91ee25e543cd8a90923b3fac1469044920f15345f542c9879e3f1c78182112019035e1e7823c8067066401984a508ee045c06b8d35120d035e23b81170066129406b82c912ed035e23b81170a9a00cc252856b11261fdc448819912aa1dfc48e83af270e0f3c06b49558f4a25524bbc9a10a9e4e523f0c7e114da0814777495588ee00cc2528199022e293c08b8a2b0a9a25524b8c3a9232124764b8891d074e2432164c79b059125c648e890d12925ec4499495583c64e4c508491d923a268454888c2923b15342b58891112642a43fb9387131a4c944b840d7a152588c06b42c98066066423b8117094a2664164881f91265bb2164c7f7216a4f7450842c19456075e2a796732235035e4d08991258e25da019c477022e207c568881f0b2a16340eb862700660b040eb80d7044e40a206bc0330582075c06b82312051035e48e83d900660b0483183db20e2207c1198f170592108c06b491d80660b040eb822d20510b062cd858d0cc1075e2cd858d0cc200cc40f83db07b241c483190870842035c81483db20e20f6483184210b1a009c00f8017004a0b04164924503ae40044aa40d792fa005c01280d723462472019c81f006625f43288a64903f166c2c68661103e2b744cc907e95bb1e946fd4ac5818a3cd240fc477103e045a54bc0011c69282e3e3877491430df445049219242282c56b870d152d2a1e77f8fd494db3f84104900c94d303144a44a5b829a3c9a52cc03314d9295e0db8f2a9427078c562499994b62b14328899893f317ec34b496783c6259a4d8c38707360f0a4a0c2490b36163415c827f0f361972490ca0b0e021c1c55048a1800209f23c7c1432ecd136623b81a0891711dc24581a11142122c23b8117006612f46f1448b9142129423b8117006619a424584d90f1e25042b58891112642a43fb89b10316050c6e28a59097a24824d8c359071a1e144fc8a870dce284a4a0c4770a9e045a490c18b27c2050c6e289208f1f078c2528a2b14d2153446984bd0ad60d644a094571125177e1c8934089b31e6c0198017004a0f3c0f18a6909b203540fd894089b312f4450448b88ee135c24584d90a8e1d943c783cf1cca435226cc79b091711dc08b88a1094a19a42cd8595003e005c01286890916123456e87631bda295c25e894901aa153c2b5889111261fdc2ef938713620ae426c82491cca435c94c4add914219a45158a5788ee045c252975c9457078c56e49b187b60f749c689a09143295c1ed83d9114219a452b8a2b08ee045c019854f1bfa22448548df526ba0e9c4d84dfd88ee045c2b58ad183322b42515c477006637ec5158a65073a37d444881170a9e4d226fdc3db07b222826fad0a9215a11dc08b803307b60f741ec854f032a4d7406f849b0ac222845364a5788ee045c019866907b60f645278df51bf62b2c5368a57089e0e742fd966b10aa1f2c25686969bf711dc08b854f26ba23e443984770ad2045a6fac19908ee045c52781e31bf637d46fc89489bf711dc08b8a4f159637e61d593049beb11dc08b84b92eba11dc08b8a4f0f4a2b726f8c2b909b137be25684af126537b623b8117006629b453283ab095a234a450c8a108a137ae0af885e957b2af449948a18b2a16341ed83d91142113a6f3c38922a1126625284989bcb4e4cb094a4f83c61e7c3cb970f149d378e5328a2b1bc312b46ebc3872f5937562a58e2a96b3078c4e544998ac20f6c00f83dd004a459424c4ad195a224cc25a8a6495a312e4259891c957712b45ac4ab590e2225a557c0df094a5ba251ed14f078128464a093871331279eb7d8892937b0d141e2495b83c62b42495c033145522ae00092668247584c98084e0822f048c51e8387022e0e74a7445cd85ba3732091c59f0b1a16542cd8aa502462ad42e689bd0f362aec1d481992ae624aa091c76b024517362e68dd51575173645589e70b3616542c6859f1422256c1e785cd155e0d3455286252635284645589e7071a17349bb8aaf057a0ebc4f3930d142137563cd812291570bac4554dd1a19237ca6e6c6db0605371e16e83b52b1529d635796a294bf0b541a08707063917363d28122822f00cc2e68117156917360a18dc514ea053401985cd14bd37161ec83df1b0715142784d8185ba0eb41984d43838a0c1a69ad43321fe15b20c8c0df0321349e1d493049a4b12e42b548ab8332) (ReplayFast.packedGroup 6 0xde471a8e7d0b5a084c0268ea3037e46ac456912122b6384492683011d82167c9468bad006237741128e66809b02440008e351cfa084c01e811b00c606bc2fd87590ec61d941bc873911e217142e48eb9060213b4760859f19d22eb46738ce50eda1d5c38f86f723e6441c6638e1f29b60e941858c0b04b6509a01ec11b00c606bc04880011c6a39f4749804d0e7200f43ea88ad011a47cc70f835500c102360008e351cfa084c2d6808d1d86174c308403d800238d401e8e7d042616b43b191211c7607040be859e809b000471a8e7d042616b43b387631d4606fc2dc91ab05d6167c456885d2242013471d84d70de605f62e1817d1d7106fe3b385310eca14dc39d88dd011905f632886571b19046e031809102365f4c749842f00c301846ee411b8122018c73e811b0d5e13b400081af1c6a084c0be87390b8a3ae40df806180c2399a0dfc0011c6a084c3e88ddd090e00c475e928d0ba24494690417d8bf63a8c2ea8e19113605f489088ad1a423af414c8e6682fb3a8c2fd8e19000206fc71a411b823639f2030c7630eca1cf4030411b823637740d780011c6a3b04109817d2fae5f4c2fb8739090e170c75e8eb90ba21a2c3178373116e44840dfc1bf11460484733437380da19e41428e67044a07f20bec017000238d410985ad035e17ec3b487670b92493439c91750b46384444d8ebd0b9e17d48ad868b011a59f208dc1af085210bc7608ea30b623a4a031c0910bf600040be806304720dcc3e88e491cfa166c6ee800106fa14ec1bf85310a560de429b842f1c6a3b0474985c9249a046c90682ff1c223ae41408df705da097c5c3459b800217ec11c8ddd00020de4357830102fa10a471a8ea30062167c946859b101a47cc860920f1c3d203e3278e6c86e70dcc73344ed89da39f21b9c3cf012217ec000806304721d940be8bdd0ec62f6c1bc87ad17860dcc5d683010d5e5ca21b9c0910bf60004031823902fa0dcc5dc833d1cf90dce04885fb0002018c11c876502fa2f743b18bdb06e60de4199871f0dee4dac5ea417d8002203c0be8e30901f0004109820d1c5116a62eb91ba80c7399c048806302fe16a23c5c74f0cce469427845a9952e05f43b487630eca39f47248e1f241e2064890915b1c2249347498e3b04ae573c75c846f1265018e0008e3502fe02440be85a90f1639f47248e1f09da018a3c5c7630eca1cf4beb804503021e2a0bec21304123902048ceb51cce0244118862b0eaa05f40c0891c8b3f39f41778ec082fb3ad47338091046218ac3a9875502fa0de40008301152e166e1bc8373066639f4724859b1d8505f60008379060208c41be83730ec617ac0908f5d25520a0419a817d123a3ae42cf86570c9a304a2cfcc170ca23412048c0911bb9166e1028ba88123000471a8eb51cce167c11382030062207445889410b3602444a48e87101e39524a4c0311282166c048837906e60ccc00083011cfa3924177830f198d02467428e531d9a49e48b980908b370dcc1bc91f30662166a4a0c0311cfa3b047518e4923824a32407d28d101e49e2458ceb51cce1d8c3b287551161207673387630eca252475a8e670ec61d9445885e9251e167c11387690ece1d4c30e8e3311ca13ec73e8ec11d86229c724459f8c561d544a084a5152e167c40e842d23de3a4a2cfc00106f20c0473e8ec10422167a4a4c73d103925063b1876512671cf4757492b8002396c71682ef1cdd24863aa9608923b000448e8e311c720bc4706491d9c260bbc1798e0e921b00047168de904be39b2096c12d0935166e3a9859a80c3089492a80608e7b15e439e48a38a7614c429585371bed16a600085ad0b5238e23e8cddd08623aba030c06124fd1e2e295853724a516c62e487388b3f0bbc5d6459b8ece1d94aca4595873a5bfa2c6d12d215e520226cc01704fe09f4056911e89470ec4ae14477836e0992160c0170b8e4efa08bc6a12d05007600e81171e9a11bc7a3411788e611d4830401da0fe3d5c2389068802f005c23b8117271e037c00e82c086b70d6c1e0448b873a09a21eec34f07890b0600b82c1073e11dc08b83db8a9e5bd21ecc4ff10690b0652c847707b20b0423b8117002e122c1ed83dd0aba568455784a287b3005c1c38a59014211dc08b801707b60f6422884a52f590b065508117058243fca0a42c1802e0e1c534818c802f0b042d8801689330b74a824017802e24aa160c01709b1078e4278df2825f1bdc8694033a83a453c00f402584920aec158401f870e228a00bc199002d007624583db07ba04ba00bc477022e00746f78033003e005c01280d503c603ec4a094131291078e23b8117003a37bc499803309160f6c1ee914d094624342b083a72f62252200ec03308ee045c00e8a4f03c60ebc15c82490f4a284c25c82c083c7007424c81e30f4a272a24cc477022e37bc23b811709320e9c2a78abd0fa1126623b81170a9e11dc08b83a701ca065485688911a49007623b8117003a00cc56084b909322b5ca0983ab2f62271224cc01d0f36256a097c5610945009e2a69324803b1cec019848b004e1bdc00e91ff025e59fc5018920825f00cc15c812e803b0f3c01386f7003a04be2ca858d0e7618948a1401d804e1bdc019848b0b3616542c683db07ba167c161801d025e12644e786ff2eda26d224cc477022e16542cd859f0b1a)) (q (ReplayFast.packedGroup 6 0x2b645698a1f15a606cc0d6834b1bd227d250fc387198e06b43fb90b528fe492486f81430d5e0c1c4fa4a07940e2a7450f8ad31bfb58dc4de4a07870e06cc0d6839f140e007c427885121521fdc85a8dfd25fa2a6498b947f21be1abc0a1830513bd281e5038acd15262854386936a940f0d1450c8a070dfe4daa6feca93259628526fdc8512f4937461c4834b1ba2437a6fbd0fd282937d6a5781929bdf05a4a834de3a7ca574c9ae4b59a8fe2b0e0a193ac95431fdc663496d87060e144b947498e924bfc1e2496787824bfc3a5492b8d8e007a490c3931c55203e407892112ce3e92490c31712da3f82407d01512da3ea232fc3cd1bc634d43b1859d0b1e197c4908ac32cb62a844078962924316742c787630cbe16844908def0ec624ac5ac8e6c9bdf24ac4b94de3836606b46f18def0eaa0c026f7cd350ec637b60d981ad1bd30bfc0ac94ce9bc734d43b18ac32cb6258c6eec1b3035a3716a6a8300901f203c4af4ac3835e06b47358e2d041238f2550c1af035a2a82541c6570ca22b0a53fcdc51dc9276e4ed8acd13e21afc54149db94fe276c35b89ee9ba73f2c7f482071e0d37161058fba9b1b3f0c77c82071fc129fe35c86c114fd34d60d881b31c0934964f58abf0d722b0a690c14d129d33a61fd84f099cb19741404ac78b2e163c0d781ad0fc23f0c7f08627040e028477c4771813e5bf2318c631048d07960f2819d028633940cd87a30ee224f456389188ee3067467287a30ee1339e19e83c4958f0e74b55979b10a11dc63b88a4b289229020f2c19d19ca066c3d181e5149624f43b8c39d294d0796672819b0f46339c1c7839d03ca1e741e1884f215a4f944a28771158d079606f879d073a0e3c1e1884f10a21fdc0f292031289079685a87f7215a57ac0af90a926ba19a42ac81ad0af2142ca18838f2c2a07940c14ce7923229043b8c59d0b1e0054011864d018a035432e8f451e520bc43b84ce583361e8c48889f1033a27541c395032405121e2438516998f21446f94beb82be57aa5eed71d13f92f6e0ba84f897731b6485d4bad8abe5a425d4c597035e16840d98331066e0ed43974b5993e2193c4f54ad781ca268a568c72b23fd1f4604d81c70465164637392728a67079c897437996ea2de43808b3e85f35ef4583864d1615005e7328016859314cc29c8510802f0de41d7824921ca432c17c82c9002d14c61ca854f1c550b261d782c905f209e418387770492520c2e1837921961f442b18acb15a2535c298924f15ae1bac866865d0f56164431c974b28764a3c06f91ff276257440af95a115bb129489a4ad78b860ebc3bb87550cba50ec2c8974a95a309e490f830695970ac427682aa8fa30be416487d1159609e4a8f4acb875e0be41bc90cd2196092413e940d0092066456547d185f20ebc1bc90cb21ca09243e8801784fa0744024801695974624b068ed68fa30b2417c8279060e170c357864301720ebc32e844302261f440ce81068fa306743b88b7685f30de486683af2196092486b827b039e0be43e880f71dad2b068818954957b0434486c7e70ad522860838b5685f3092413d83af06f2438c2e3948321ca18448a6807312a90b261248379075e0b24a548e0485930ebc12482c904fa0de417c8381038a061c71b97270642049c155910324c10b261bc8e65219a0ebc12488a10b0e0c8415582c903fe0664b0642c9914216ec0c0943a842f0b2410b82132b81085e77282171f8522861d783791cca432c8728047002d0de61bc87630ed20004180890d26622282557c17d0bde1794227490d833a066406c837900020c0435782ff0ed21d8c3b287ab23ba573c36f890d155e00043b48767046a596c0f5817c955f050c3b18aaf0302539a557d4d117292a8611a87e112952a6e0b483410e0e0e8c8634a979766448caa24a9184423d72536c159275929a63ad882694cb0e74a5794d894b312bcbd64a4faad212740af86690fdd28ae25e9532907716f441d4a138d0e4532508c7e70219282e35f84e094071c9c390817c939f4bf4852801e9397153ca6c49c58712526a4e1c40b2ec9159e2618567245e1382160c249058126d6124802505760b0615590e3058209ea4d0c3872aa2007a4ccc1432f352646856909c931b1fdc85a947f21a21dca091c14d024525f6340867b02f925de018820700b24fc4915426f84de0e024b6c311061a3faa4b3cfa9061e3e724adc09d012e00a2351d16b236917be31b85ef02f9022635191390de5015602a802d01112526a3f909927f125062ab92429267153c887491d8d421d3c39a48dd8ac2117c33d849e916f1cd4785872e9163012ca3b83ff114717243be4017802e506244dc0171f81217600b93de903b005cb9247d1802e52523c8c0172de11b3600b86cc8edb005cb494759802e5a1a39cc0172d291c7600b95b68d9f005c3674611802e56ea2e9c01728dd173e00b8dd28b73005c99c45b1802e4bb22d6c0172449160600b85808b47005ca4f459f802e552a2cdc01728d914ee00b948a8a63005c97344ed802e4efa214c0170e390dce00b93c686ab005c8864299802e4e7a12dc017264507e600b91828383005c8ba41bf802e455a0bec0170b4500a600b802882370114be7409180862a6a046c54d1415018e02283f880c31e4419a81f8809b05ec28a403d807a046c03180910002) (q (ReplayFast.packedGroup 6 0xf24482c7a303410c5e18b87631cf2439218bc33b125e0c5c4888919057a0b0c48585df1209244619d81af03660eec48886ed144e05ec49b8331068a244a488c91912220d2c7048936862f0cec3b185970b1e06bc0d68901079e24647af87a3126e0d3c18b90e527fe189473f4317867624041e789191ebe1e8c49b834f0b2e163c0d785a1125e0b3c6ef86250c0a0ecc1db817f1fe23eb44898731062e41726efc33b126e246448087630b2e163c0d781ad059e18946ef90e5078a0ecc1db884f122657744a24d8d835e06b46c644e78392536a1fac4e707ea4f42705c4c90aba10540014e0983ca0682703c1e901f20aba702d18b09e90cae03680430b9622aa192c32b064a0e02700c13700ba1ed23dec05d01521ef26ffc7770fb5206e17193668e6f01ec24a47158e2a0b9419a45b5851a1cdc40d85b4825304a47ea49b58766092415581f30ec626d412d81852c5526d63b183b30492399489889b49bdf0e74b7a4ded869628f26f4c14d134133962af8ce49bbb1c7cb0c4ad787660dd41728aca93e30e0c56b4837870620da38ec3b30e3914be29789f084df00041374d25874637ba690c36d2c5933960ba9684806f16dc01b4cc781be3b3a561c3b315852f76000915c892b000424a4bb98a8a2ee25ecc3ad225d2ea62a092d483870bcc0e145a386de168a048c5c101212d661018ef687430e8497445b98b2e16e256cc36d29112b5e19e93a8906f0e6441b4ad3871a585238ed5c70e391b3e1d986ce8b6315742d84acda24e5d3a561c2bf2da92afe1c193aa8eb30ed43ac4ab78b765802552c0152be9098e1c98262954316eca0545a386fa168a54ec2e50d5912d625a84b917b12a6626489c2952715b48a29782947b28f42b44a8385c605b48d04a798ec60e02529c3b7070128cead085352369289e0d981ad269d287e85f9360943319a49b94a15870e0e742a78dd7078604048584a07870e59824fec6f10ef9273e1d782b91a690cee19d80fd0ec6273c0d083cf1a69255e0628956939f03f44e783c92c0626624f8c535091e14424f7c14d069626824efc54f1dc1276e0d781ad1e563cbc1028f32939f0cec87d46a388161a8a4cac4b12a42544a19dc5790f321e9c3d180fd0b2e1684b4e8a41148a294c1d589950676509c96e88f901be2024af5815f139e1cc45ee8a4f0816289c25b9084939f06bc0d991a0867706bc0d986f70e021bfc4fe8a3302ea0ecc19d49c1948226ac3398a52933306c40d6827b0cbd26564d58919148255cc52949579396253e07290dc879706c40d683cb024924f64a8879392be37844ac43cb826216742cb829b0232190c15d82c5079604ac3c983b5127a253c4ab819b0f61253e1cb81ad12be25344b48555264a23ec42c83c32e760e0c4b1894f0eee5d424abc39707960b1415d86430b3a165c14d811902561e4c1da893d0b1e06bc2d081ad12ae1d4c3aa975103ca0cdc0af88c904d22a9455b89818ce61fba464c8c91371255e0d781ad1dc524f60d781ad135625445208a530aaa19cc99288f70f961a4c2fd8ee28f270e5c2ce85970b1e06bc1dc8793093e19743bb87970f32189449e89ab12a229044fe8a391302291249ec5970b1e18940d781ad070e24f4a74817b0dda3b8cbac8d2112ad260625681df0c0a3ffa49ec3872ae253a2464cde113811bb60d981ad05fd099e3578ac28347099c0d188c9127a1bb4566493d84ce23240d1819b127a1bb61ce86ec927b27c4a2c893c91ff066c48046ed8b1e168437683870786526442889db0fee2d62464c2671bd91f661c383c30fb25262133c1af034607945ed879d073a0e1c0d981ad05fe37740a18ad914322684a10818a834723fc13388c9034525d61c394ae919323244c08975073a0e1c86c931714f21abc6928159132925d6464897493032afc4bac39d12e7193498848c992e62a4c6ee89ef26160cf44018a151752057c4644973868a0d3c1a5899912e6095c4ba894d12be0e6c42649758776165c2c781af035a5b140cd82cc92e726642cb858f035e06b450f96c5139e25bc4c0897312ea0e6c896971b109e057c8569452939f0e1c1628ddd13be244456b952c933326644e78a07143f37744a74a078b2e163c0d781ad056e5b124e7c1af130225cc4ba971b02be0e742a994df2e2926664cc89cf125e0e7485149999332257c4e7c39d109926662cb858f035e06b415f96c4932b06cc0d6830491ff23fc133c26703ca27c4566834b070e2a84a8989ce84cf2a640d181af04ce26543fa90ad28aa286463b8dec932b0e1c2ce858f036206b40c680b919c9099e4ca8387286603349d987fb06c620b454182668fb31abc4288999060d068e0d187d911ff37740f247d983ca0e1c54c8ad9073e1f6447f49cf833624f247fc1e5070e06cc0d682ff0286062caac87f48fb315440d781b3035a1bdc3868a19066e057c0c982ff1006050ca5e41a38b2e16843978a07143e0e7c4e78a930aa22a742a88acd11fe0e7c1c381a31be653849889317134248b442781670b5e42b48548ded032a509c9ae89ef01521c2c384862f0fb12a7656681af066e057c6f689ef2d36064a4e7ca1f073e16842cb872f035e273c1a5833702be37b44ef92fd215657aa4e7ca1f073e2a744e78a98953b287c1cf8387035a2a7498b89a10d5e1ae40a1830713bd2a761cf89ce943f) (ReplayFast.packedGroup 6 0xf5c1ea819b033a246c29187ff240522861e883d30a92155425d819b033a28d452a84c9081646d4977905f0f1205cc0b783f1093a06c48d6488391060674517488387a20f5c35b84dd10f2239c924487f87a20f5c40ec6b722ce501a283c40b149d14162838553033614143fb83d107ae0f4c1ea88270eb60d7c7508e91127e063421d843f1d5a04146ed4505833a066c2a983d707a6200c428887f28aa1414281815f0dee207450d891513fe53644d391ff2e76288240ec8030f3a06740cd83d707aa207456d893f149a1d749f294d90a4627243ff84bb24ee4de4aa689f312ca04041a4904e903b066c1eb83d50eb6148c41487ff11d65294310881d2926060a40ec09d07a20f4c2258fdf20bd141e2a983d707aa141c567875b0a461ffc0cd92031271156e1eb83d302d21414441880b28a9141e1eb855b0e0e0e8c0b485068ab7156c2a983d707a60f5450d875b0336067448a89ff1142209c414850310a223ac40e455b8aa60f5c1e9855b0eba1bfc281873910fd156e2a983d707a60f542ad875b104e20a4428887f11d61414281815f033a1bdc86f881d14aa275c1da92868ab72b6c1da855b0aa60f5c1e9819b033a24fc52683871142140c37b879514ca1a1c4e448a1873a0f441e9887f11061fdc39c880b2a9a3a847488195020203fc21d843f1e25226e0ce8a4c903b0e241ce97888f27041c5bb479186ea20ca3b8c0c5129e53623b6c9070eb343fcb34473987aa0f5c41346ed8d2e23049ae46cf80ea2392366c5430ef91a9eb458cfd1b2e1b046de465f856e3e7a12ec36304ba1ff2314c8a119c5081e3148f09040e3f32314c20504163ba2308c249056917be446913d0939174e25697548b9f19344e245b189724e522d6c6372bf50fb62f383ec8b43170c31c8028802b00544da459f802a256a2cec0150bdd166e00a897c8b2f0054501458f802a2aba26cc01509b100be00a802e8a33005444d4429802a20721aac0150d4d0cee00a8790862f005436642c7802a1db214dc0150eb10a6600a873884b7005436741e5802a18420eac0150ba506fe00a85ce836700542d841b1802a16b20d7c0150b3d06b600a859a83470054214417d802a0d52092c0150531036e00a825a81a700540df4029802a05f2011c029002b0054069812500464f62069c1ad01b606bc0f287e10b2e080c2c786248047005406d81af03ca06b43f082030b2e163c0d986250c4e2b1c3a9875501420d241a1830103aa44a44f589d121ca0ecc6ef8337134627d40af8980802b00540cc80d3002a036c0d781e5035a1f8410185970b1e275401187550346028431341a383ca036c0d781ad1b1a374c1778a7e81a7036c0d781e5035a1f8410185970b1e06cc95183008047005406d81af03ca06b43f082030b2e163c3148a4501420d346c64015802a008c069891901aa068a069c0db01a60f347338d3481a70cec069829b01b606b40d8827d0a32292a14dc0db035a06c413d40d383ca036c00a80230cbe25ec06989190186276a130c1b704c1079616380db053607943b881a0858f036c14d96fd014600f41e68d3483cb0a6c06d85970b1e06bc0d696c501b60a6c0d781ad03ca373c376429b81b60a6c3b1833b12020b1c4a8865f1a6a273c1cb83b1129a067c4af896912b212b4bd842c78f260a6c19d88fe853737244b180db036206b432f81a3017209f432194008347036c4cc41258f46068a06dc3cf01b60a6c18b8125058a3722092c0db05360c5c09282c703461ebc2ce85a0858f0c5c4a889b9057e2612092c0db062e158c3d7859d058d036e18b80db0b3a1e6414d81250b420b1e1638387073a232449ec4ad2f5923269d9898a8b3b03d470742c7858e290206dc29b024a0c5c06d82bf12a2252c1ce93b281b70a6c51c81251c22036a163c97b0bbe26aa06dc7b1058e289c06d42c793820e1c49e40db8b4216742cb86890596008c00a80db12de0b1c4b689b8858f16842ce85970d120b2c011801501b625bc4dc839d11920b1c1e1496f862e06bc0d681311ea212b425382390c42298249ec9c1073a0f0c4b782c7909e214485487f72866262c9b0899c824b0b1c18b81b1035a0492163c3170b3a163c32e8661058e0aec162894d12be25441cd8387127a1e641e18969109e42a49b04dc992a2068c49e429b862e04ac14d43cb826e00d43de429b862e04c418b811904060c5c2ce85970b1e0f3c1e582cb1c1e372414d923f03361ebc3d88e150cc21df270ac1af035a1d547714dc984060c5c1e783cb0596383c0cd8dc89c271d4c3514dc98f5e37243b190e49c23066c18b43cb862e0f2c0d881b31b9229e41e7819b0f5e1d948724dc9835e06b46e44a3982560c5a4b7d3b312dd26e6066897a930b26ac4bd8a4b04820e4c32b91b1111d16862ce85970b1e168451c89852df226e2707c1af03620edc7b04e0d8ac63d7a704c3bb226d0c5e1e781a1079e0c5c0d18a41079e0c5c0d189192892292a6efc765076a4392420c8410ad5251635c9498921742a485685551216064a49bc4b92f5524be884932c922743a4bc143c982be56b21dec4bb093d0c5e19d8317079224641cb81af070e0ef448983b5128a0f0c4278911a15a42a4af5890ba62a509a1dec33b062e0f2448c890b070e24dc1cb8345077a213c854891126262512488c31707921e640d0490b862e)))) (q (q (ReplayFast.packedGroup 6 0x1324b58431d8a0a0c7455c85550a0a138c51d8387063a2ae41cf875d1191138e0cc850512520f541eb8505063a2ae43ae84e3106a1fd4083966913c9138e282831d0aaa2ae218ec50513462acc18e879b14750c76282831d14e6138c54583d107ae0e1c1ce87cf155a349450783b5106e279416e887b0fea21d40c5897b89ba25be0a188d78d5e4c7243dc55307ae0f4c856887d03264564281483787ae048a3e7c50513461e5c559431d8a0a268c559831d0f2e2ab218ec50513462acc3cd8a3b0f9e138c545839d063a14a4507431d876a14144d18ab30a8a0c74357879b14760e743e78561285e261c3be82c70cb61e54309859a8f9f14141a58345106e279218ec50513462acc3cd8a3b063a27941ce87cf068a20da3e7c50513462acc18e89e50f3628ec3e78837853a283a3e7c50509c62a2c294c38729c50c7628289a315661e6c51d834b20b214144d18ab30f3628ec37186e713ca1b441a584e3151614a44dd91ff0dee1ddca9d829b141e0b5418e45298a0a268c55985610f3628ec37389e506961b8c368859b070e235c4278853107a1f2429496a30f2914a628284e315160ed454d8a0e89c714144d18ab30eca157c29487970f362ab451d896f070e138c8a087952abe0e744dd836d06de0dc450788d710a21fdc3e78a730a8a49b4b7c909f245a261c0a180b92eb21abc3bb86e7050227940da88368f9f0e1c46b885110ee1fdc28283d107ae1f3c0c589e502864bac26e44e38a0a268c559897b0d5e21ec37186e509c521ee4bd859b0d5e14144d18ab30da21b4c271ca7313ca138c43d87ff2c2525ee33d86690a0a268c559879b14760e1c3cb8aad12de14a41ce8df310a21fdc4bd8a732c2648b40c589e50172050c4e089b90a0a268c559868113a200a24e0c4cf155125ee42a87cb0a0a268c5598aa70f2e2ab429485450efa190c264850512f61a4a4dac65b0b3514a639587170e42463c29447cf871a0b5435f8341029a1f3c27142f785aa0d0417b45298a0a26d4539872b141e1c5c55689a315661e6c51d838712de0e644e08529137a48b4a1788510172261c3fb9613031627940a189d5049a196432049d58e4e165c09289d18cb6273e0e8947a938314144d18ab30f3628ec38b8aad12de26d4539872b141e1c9c4e08597073214144de88510fee584c4f284290cb626e24e0c3990a0a268c55989bd13821abc3be8659137127061e883d72e1221424dac789136926e6a178986936b14143958a0f13462acc2af879b14760e6438b8aad12de15142648727285e261c4d380d30b2e26ae32d877c934f117c32c88a8934714144d38a3b073a1dac4d149a78a0a269c3cf8aac89c70f441eb814d09c5269e28281991252041cb0889e4934714145538a3b0b9e2aca0cbc55d082a000c28b81972dc12676253856a92bb56cc4ae884e93334e44a1c498b88161e143c186690dee24524c2c4172ec926061e883d709bd25f6248851a92f7180c8da8a5c92db1cac4b6955e92df14141a2834b141e54f44f2496d891e146a4b2c3d707aa153c4b2827692d30d141a58a09053a27824b2c35f0de9258e1eb83d50a9e09da4afc3892f492576b5c890b03ce0b424a7ca850e7f152c1e883d70ad2253c4ac88930e7e5c224acc3d707aa15a44ac889106be20d24adcdf721bd25661eb83d5147a0d9413b4951889641ca4a7c3d707a65b6c88094149263077c18f48498c061d123dbc3d107a6180c21945058336067449885051092295448d87b70f322932492c0e5280914160ce89310a0a28a42558924909306743ae89310a0a28a40cd891b095615541e883d707aa031442447b787a20f543db4267a16a1fdca3f8267249125362ab91cc92632534498494b87f62ea2498c50514c624c4255894a929b247c282894f12a21554282879914d612a44a5894c929f253c3cc850512a3299c254894b033624fa4a7c39d2a2e253c3ae894c929f0e1c1ce88c8929b066c4a3491f8c9a23061ce89c482471afc09145058a0a247c46087990f4e2952460c5050f3223024a5c3d107aa2574a8949398aa62872460c91f1181005615d8014924b066c48d491f924a12ec48f49258a0a1e8c4a585550eba0f5c1ea882711e6066c49c9783124924c60cd8930929714143d3875d0aaa0f441eb83d5018a20d43fa886d2a2611e42588a429093212423c491f8aaa0eac48cc50701be065496e88090dee23e4a6284bb1465245690a95a09203132439591b49183066cb4e894691431c5c8da489b8d6e5262441c5c9274921fe39585168a0b141444d850503365a7449f45058a0a0f441e9887f0a821564450888308163a8c9778e9f20be49b40b9816f07e21184011487f90fe141448088c1033a28d2460c40b09760674523879d11822952480c4bb07a20f4c48096631106102c82f88c1122a037c48c94372a723ec43c48ad524323f74510904d061a3fea48cc39d072a057cb83491588161a8cab4849d0c7e05d40bd8789232e0c1c4fb48c187ae0f542aa8a4f14d2037c40193e491070e740cd9517124921fe282888310fe2304480c19b123e512453d48ff828623f605081829183141447f8549110623f435786b9122a2404a00864d1181245626493ad02f64f5a480c0c50336249247fc883073a0e243ad88c987ae0f54a2d852291832a3c53689ec9107220c450c8a10eb6) (q (ReplayFast.packedGroup 6 0x15fa0dec1bd1125258e1e589631b4e5b946544963a8920f2a4acc5c11dbd1fce2aa839d0b9e0e244e294990786194c324884f21524cd49ae86798bb21a6c33c87f31109254e3b39130800b001470047bd800a1ef24a4c00512911eee00287ba929f0014b214947800a58ba006c00500191f0e00287c28f6b00143da4009800a0022442c005110922260028888927f00148f84585800a1612443c005110d1f0600287c08f7300143dc49298c061d2a491d0dd27c9246e83f912720c123fe33495ca91af3144a238dae919f520c45b48cb871e38aa464c8c90972313a464cc5517f60f7c627487b942a1652420c54f1b6216c46294837a1d6224a414c1e714fa037ca5947eb87561d74a4080e504824b7437b828e8faf5ae444847c79fe23b6c31285bb0c9a3fca3dbc6050dd91cfe854955686c74ecc32880cd28660d8ca6095fc8e7321444de470f838a0b746e246c5873e429c992457f8f8e4b4a21ac39b22a50f2e21a83cb0afe2d343cc8b6b1bc22db22bfc3cb0f3610d65b78435169a247c5b644358afe153c21a457f96de15fc5b58b6d033a247c5a646c383a20c022bfcb6f072a38ac5b643cb96e20f2c58c8b6d26c223ec42c83ab0afe59ac5a6457f8afe2dbc5b883cb16322db49b088f910e615549a487a716d515fe5b68b7107962c649b088f30ab742d4ac345238e220b4ca82431587561d7485690a9062a1c42282c2dd26b20b021eac2dd10650f2e00283cb165a0a145b883ab12460e341ea8b4d0786213c42890ad0fee57ac9f2909f2a9a05140a487bc87ab0f5421ac19d16d50f561e58b2d071a0a145b883ab12460f545a683c3109e214485687f72bd64f941e9c3d32a990f565b8855516da0f541eb8b0287ab12b4a0943cb96e20eac1e58b03086a2dac0ce83d4886b2dc41e58b030aaa2db41ebc9e726910f569d98b4c8797001414283ab12460f445a683870786213c42890ad0fee57ac9f283cb2a990f4e00283cb8796427a1e8c2b9002d0d961d5922d2bda553218ec36f2a090b0640188f3284e57ac005c6f702be22e2003c7f5112223844204005863a258c3ad8005000e24fc160800a800f001418e89630eb60b045268365276e037c2a78569112242b400393991396265c50989c88583259418e411b8b7e166a005c1991499001e002831d0a9e261c1eb83d515b61d6c1ca852310521ce43ff88eb11262102002c00505820c744b1835f0a9e15a444987f70316050c1b2826902be13242a283d107a63a8474884f30dc6046c0c14005863a001c002835f12c5001e18e836512c5001618e854f0ad2224c3fb818b0286063444e885904d2057c9db82c10a0a156c0d086c30f2e1b140028a2f2f4a594450289dd076a55e2002c31d12c639ec18e854f0ad2224c43b83d707a2137435788c90fee062c0a18005069e0d1c4eb931d13fd001618e854f0ad2224c28281a101fa1fdc0c5814302be00142c18952800b0c742a78569112621dc1eb83d109ba1d0c35788c90fee062c0a1889d10b2225c43582c109f6002c003800507a65e940b587f10fae4ee421a857f14024c744ec457f91261fdc44890ad0afd1b1641b831c8d870c742b4889310ee261c1e883d714aa2a144ac88c909ba27dc357931d14420d0c4b58583813e060a2adc31d0a9e15a444b886b12c60b044c383d30f4a1e6c0cc83cf15aa251c56481010f6e156c72f457f863a14141dd909d213e06840af88fe8afb17241fb455b881629aa160c2c1130e1cfc36284d7063a258c1af854f0ad20d94448887d05821dac4c3858307ae15fc2be83d30ab65b6c38788cf11961b0c3f58ad50f3620de8a88a468fd71b6475f46c5863a258c1af854f0ad2224c3fb818b10ee224443e82c10ed6261c2c183d70afe0f4c41b855b2db61c3c46787eb11961b14b098a850f2e2a02362c58307a2002c00283d70afa053c36284dc906f261c39fca9f0f2e2a52160c31d0a9e0f441eb82c112c615a41af8893113a1fdc43b88590316050c43d891b0e7e24a451a8a6f2f4a137446b8a088e7f0c744b1835f0a9e15a444987f70316050c1b2826902be227442c8877112221f41eb83d30ab65b6c37b873f145e2814b2883b5250e277239fc31d07a20f5c39f883709ba27fc46b89d692370c744c38a55129e2a7a43dc31d0a9e0b044b1836504d2057c2b4889110fa261c1eb83d30f362a7c2ad96db0dee261c5428a21106e22e44fb42c1863a153c160887b146a0e1c1ce89690782215c4399349151d21ee160831d0a9e156c4b1836506be21ec8a889fe90f70b0418e854f0ab6258c1b2835f282a227442c887b11261fdc0c5814307a60f5c448887d2db61bdc134815f112e21ac856829d133e59444d1891b298e47fc4d649a38dee0c7419b88fd1452268c2598a4293470f441e98a2911e210cc3a08e74933f0d7c1b2831d22a2275a43dc98714aa2884b28899e85830c742a7898710f6156c3cd8a210582267e14e89f690f7261c43d42c1871a0b044d1487b8f362a7a160c3ad063a153c4c389630ad24e641b2879b1122224c4cf93b7153e1fdc06f80e510f606344e682e501720ae4160914c9347261c3cd8199128d26069ae93e52bd6509c3348980930f0c742a683d707aa1d7413b498181be057c37b8998925329bc4f088c9ac2605343fc8879130121d638d871300511f3e0a18bb889c7) (ReplayFast.packedGroup 6 0x32b42e190ee973b2e742c381c916d656741ba93c8973b32b443a824d173932b63ab93910de6164c8ec902098db0b0cb2e803d287608f411d8ecf04f24fbcb06826d01aa0f341c08021183f28040c1815d1bba2f9e88391930a2d28060ba820114012f861038ef497432dac13f85ad0cb92e765b5827f16e3045432e859903652dbe31e868896db255c5d04b6b84fe171c13d4b4d8a6e1aac1c04b2d899e1aac58cd4f900512c5e0bb832583f20c92581d6af0ead2b6e88387530bd643dc28b4acd96262b345a74ad58e8a0c443a645918a8a1642567cd1107c6343a566cb55159312b41ef4ac7935606c255cca1d13925e1255ac5f30bce1152559c3f70b922b32557c40b2a7101e6264851100f2473228ec51d0ad12ab62f48516954f057c5d64aa58e560cda54fc4c90a8a1b645dc92b522952a6e6af961319bd2a5668596131b492a3e6a3961319a12a2e2e08622950b01248c44a81964e2d2cb318b5294ff598c6a84a7ba14e4cd2530ca6116d129ce236882694df01148c54a6d8c2627224d3c5450992157439087270f1227244d380d30ef929ae8b68a6996ca2ccc533d6631701298eb098b2694c32cdcb318b8494bb2cc45b1966316f929665b48b6307be2c5a52ac4cf1391294e04d943c93570614ada46d78dae26aa527c6150eaa27243be4435870610d2526c45514971144523c5bf07fd2916126827e94871d941248a5294830e74bc0411b88165684a99811b08a928ee1d38b128f7f28ec3df8ae294770d241a18b24947353e42cb4a358d5a2722519cb9d0b562f8207fcf531e3203fc7bb4a2fa20e08e4167496d8abe25b2514ca2919b635e43608d5a945346bc66e86b719a5289e174859303fd28861c186f4913f0e7c448889f1139287629392748c8319040144a1b8b0e179c1ff8452942b589c93284529423092415b827a90bb0b74396885c941f28442b644e18d6e1382504c6150c3600a2502c4150e36145a501c4cf0a29280694e87568fcf15b43f3810e93ff1c7ca3846ad899e1ab24fbd6e12ec927d60ba927693e70adc0e28095270127b626791b48fd705cc3f549eb881648624f2c2e314f127762ae9765271214424e5c6692465235e6c883e31b45232638083a0910b4c1c9b484a28fd705bc01147d7895a2dea3e2c27b050616ec95c47bf867a2b92364c7c50b09005e40f808307961e9c3cd87a5002e1efc62680c31b4e31340838cf10d9236a46d683cf110a4ddc5f18605036e0d348068fc324de3cca364cda91a5e0d043998d2f0d920f3c80a47bf802e207c04183cb0f4a1e6c3df83ad079e1f5c25c8c4f1b660e449c387f52d721fac65447d78a9e4e542b58c550fae23223dfc7bf075e0f3c46b8c4f1b6634c41c895ef270d235e2a784b9272a235cbca8c548f7f23249c389cb0fe9005e40f80830f361e9c1e583cd079e277412480170f7e33c4a918dac93af1fd4b3447bf802e1e943cd87a713ae153c3df856b1122224c3fb96b92cd233e24ebc54f0f7e275c2b549dd81060f3440f87a50f361e9c4ee83ca93c304dc0b581491399272e85690a9139632ac65792c718f52776442854f0f7e15ac4488893215a42a43fb89cb2cd232ac6578c6d258e126463d49d79122224c85487f72cd2275c67c49dbaade4bcc1834923838a435c141877729392416a9d80d2910b36b46d39585194d1efe25884af1b4d1be635f874c877b07d42c042d788ea10e2041c3cb2d3a276c1e58d630962068440f8083185e031c32882d71aca50cc46187fb01be21c43e5847b08b2156434a957f0cd20ef216bc905103d020e6b187991ad212c43d18d6507561d7412482570ab20a145188543018a248c06f80e301c227741d99681178e181437686690cde0ad40fa866b03e6278466a838d2cd21fd43fd90a90fca1f2ca13810f0bfe1be40418889110a1f043df82d70e2127861d98763219a0b74a6b81870a72008c4d38aa493bb1e646b48d650a86344c399972d284e15e447a88f7205e1f243e582b7178e222e1a3888a877b0ef46a449db8796358c258881f0342322c3b885550f3235a24eccab508f9275e67a92c71991222e30292f92c921d1a262c1470f86161435884c50dfa222a4e8c16b139b1fc400649c98cb6196401449ad849602da4d1c6db288517fe2ff864b0d31267e33686470d291b1e36389bc930f5ae43fa497f9ad25cb468948d7930e3152420d1f50d52573240fc97f103e235c1e588411b55235e46b897f833a207c6b3969d0795258e1c6818c91af207c6d583cb1b6212e446b85ab195a0f44a098cf71b6a0314b3487fb0fca272408548d79b5636c425c8d6714b2153cb7483832692037c0728cf7112222746568859078a235c69983b328ce0b74a828db491af0d0caf38be71b6a0adc885481f903e06741e5969d133d207e0d083bb103d09861a68260903f258c4d183cb103e51246d3481f935a0f2c40f84af0796153c2b58893072a235c9ca87f7216a1dcc2bf90df12fe51fc3578c0f02864c7460f83a310be05840b289492f51207e1e582b9095e43ac40f49c981be284a4d6c3cb135a369c3cf8dad052a576a4ddc7c1111126b61e584af0a9e26b24dcc7c1048d26b60de856a920f06f448349a38796267ea248d62932f1fdca31498798a21c0460f496b8c0a0d343a64969a3da4e1a4b2c1c504721d5418343938726))) (q (ReplayFast.packedGroup 6 0x71c1ba814103f1024620b8415157600f4058855d226e0f34161820300060eec67c84eb017200fc8c3818101aa092c8bc895301223f5413e8dff0b3a16ec8cc907d209e0d5c7c9409181220724953859b233215b444987f7031a0e3463944eba26e0b0c00184eb0c6e1a243cd865d16d60dd49af44eb850609fc0e497c106ea0934014872309d533e61e682c323b633d43b0803f27de05fc06a918d0a2a092c0e28b4c8ec339943b04cf5956e18dc32e879b0d111d86141827f038a071c0e481f9165a4df2058d137058602c435195d52a66080431f8232816344dc1618ecf0aba000c058849d093e10543b08a8b2786441a545c23b151608ca058c55d226e0b0c0018cad0162126cab48201242902c60019137058632b401e8ecf079a441c0ba8cf5030609c47178047016244ea67ac2c302ea060c02391fb231a00840e2815c995b08ec11985c124d531ce6818a9507be31ca5f0c4612cb12e862f691808f171e2c2794b038a2e133c8c74add8a722b0626881f916992af62a380d5230e488a542cbd3150a09f2105cf012016082c7f24a15a01640c41068fe4842311148db4207840e2f84108820b1f7d081e1038fee921b10542f2959e841314e459642058412084c1028ffe841341441048fec855301cc034823a812b071c11a4003a26e025400182a88c2b0ae412492fb17a5000e486861b075e0ae41e8840b01ee4864001918923f601240258e652cb2185422940038aba5a941248e6516d62d340f280032919243630d8621195a028c00080d68c370ae43d288bb2c1a37c48a685f1075e0ae4124855d081619fcb5292190052282476b81c90146035a154c095226e1e943cf890d01be38342ae840b055201fc03495af0a9e04548d684a515790aa604a890d1c1a037c15491370f4a1e7c56094732c42559477687530c3646d4a1b89650992057c31f8add2a65085e776821724fe4d9450a46158eaa1d4c30d8615060e2cb48da490d9c1a0aa404a91370f4a1e7cb108ac12aca24342a7840b0aba5a945818eed094a17ec3a98a090ad646d41268893112e5b845d087f70f9619a405c869727f25b9465d4ce980960fcc4b24b038816384c22a490d813a025c03f840b0a9e2434bb295d509a212942cf81f90ad6225c3f29475016d24362ae816f0fd607e423080b7093602e4252890d021d2b062578ce88553025489b82c30c42028c15444b5825208ea246c58724b90aa611d823d0253157420584530c7e132497782012369025689b8563012a04a412483d105720ebc67c8cf5096a2b04154848d0aba52340018a878a722d3225ac2490e3e05d49bf81830362011cb5942a9a26e0254094856305720ebc67c8cf5158212d42ae8abb2d4a2a1c15494872b3e14d40014a87857225545438eed0b820792560c497158112d62b19137007a025409482b9075e33e467a84b50f4a0ebc15c83d10492157469a8955291a440c2c3871b1c1617ac5814d358aba037c12484970d0a19fcb52802916d634cc0c192ef01624842699c15f226933e61248f63014a010c8824cf5897e37c41d782b91d9e33d438f921902ea4dfcaa48183008e44ea67acdf1075e0ae41248ed7220633d2094c095226e1e7c2b1812901be5c2cac98d33157612fcb1095651ebe33e47768a870fd633242e0846122fe567a699c4b51a63255cba397a899f33bb454387530b8245fc28b41298ac612fc89b879f0f4a0254706812919921d4c55d8ce92c42559467bc49d133217a40bf86270b822a1a094cabb19d25884ab28eed0252010c92d80a519eb05ccab44ce992ae2e944838ba69993467cbda4095807a44dc04a8443195b0ebc1e8824905861e945b8960d2312004cb2e87d109b218740f3865d1cca166417491ea96e30ebc12482c317a639945088b6b0cba0e042cc86372cfe2554174813b140308840b781828887092432f8df1075e0f44161803d0f4a22ec500861d227e110ca6d4a01acba461c06a838100424a74b3d48bb875e09245e98b6b0887110c32e4815ae165b34161943b0476057414f81831cca0f3450083808163061440a4095a26e0b0c3d280950c3a02c411788bb2d9e259695d828291770254058822f0c3a44dc2b184bf0f4a0b0c3cf809b16e24632058c0950c3a1d4c3aa8563226e0b0c01e87a5016251ccb85855d1cca0fec1e68c6d12ca22ec8e64965ae165b342a3815d12ca060a636c1c5293a435a4b2c55d2e1605d40bd94850fd62b6c4b28461173b2d3429f40b1812a1d4c3aa8563226e12fc1618ecf016213245ce8183143a145c023843d09dd2e760588563226e12fc1618ecf012a18743aa817b241a13d2058c563226e12fc1618ecf012a1d4c3aa803d0f4a1e7c2a380b103064e4402391fb0042157424f815d022a5022058d13705860f34767817502f62b6c4b282330fa2399413680d5169a02c48ef4095a26e1e94161803d012a51ccb668e65173a45bc86b827b04fe2dac110865d17b6307e2cc82e9079a53e25cec2c31cca5b34b2e943b04760a7c03983cd183e0e0204ad1370586158cb2e84bf18da02544ffc18102fe27fc38f874f2a2255ea4ffc4c90eae287436e8ce8812b44dc1e68563226e12fc6368095058606040bf89ff038a537417f82dd17cd27fe89b8563097e31b4161817f2cba025401e87a50f3e2e748c396590042092c1c089ff0eae) (q (ReplayFast.packedGroup 6 0x255406a9189002651c428840d581f203dc2ae83d1075e0ae4124827b10ba06c430a87eb2cf207acba04049a26e02441d78249057239942b1800311061eac53c914d1be217c41e88b4d0aba19fc240960d1dae0354273804900524464354851081ab15743b1877b139214fc354852e8093024489b83af0572092473283d1169a158c00188830f561574240960d1dae453433f8a791be217c413e84e70092125401480d50d4a1aa4230877d088e206c55d9009204e15b444888930fee1d04b398a948e831d043a1908889031d8c8a68df10be20ae41248bd304f61dec548853f09023b3a441d137012222944414959a55e0ba2452c2b91cca290c3cd876507a242dc8ff80f728e2004c06a8b70910744dc509809090ff07d4545485d8026071c51344878572092454244478ec6111a193c55d0a2e144c4fb83270bea14e455844478a8a49b2136d27f2aca085e0ba887e840352dc45c410d8eca2292048c26d226e0f3c67483570006158c24387ab0122132454c91b502f605fc1008d83088e3bb2048d13706ae121c674840b04da0f341e784a50122000c2b688970fca217406f970b28e6043403f888302ea145c10b872d1b91220e001856d112e1f9406f810d00fe51ccab288831b9e3bb242ec5630f561d8c205895902ea270c4fb85170a4e14e42678e2f233e21744fe4959aaca31cc441c17f0415121e0488ce906ae121cab2913704da0f341e784a50006220c06f820b00fe283a441c55d2aca31cc0bf876f840e2564776426d9106037c67484a506ae0244001913704da1dbc3cd8d308edf1dbc6998a9892af272413f49019c5e07e48cf92a70ef9220e67483570816129404888830a9e15ac44890ad2152255a441c003012244dc67484a504da0d5c20585630f361dbc2648a99120246d40bd91db2b1e3d6c22f88828edf285c3b74883aeb2220c2cb495792ae2e9cbca95eb26ba1bdc0af89ca8edf2db45198957174a19343b74d838992360a6e7c4111b9318946d2c5bb2c39104620885e70a2d36462af955e9b1b115422885bf22c133a689b835719d20f3c205855d1b2201a40bf91ad2b4e56ba674cce91b4a44dc1e783570816024425797332e921152674cce91b4a0d5c04884af01be102c00184552a6637240ba8d8c9b9316fc8b08aae99d344dc1e683570122000c205855d08aa54cc76d9206916b18fc67488b5231936961ab8d91881602c26c6c9572f522e9c1d28b988c5b162c3164357a8560d5a243c175090d34d63f596ac86af2aec706902484db255c5d14091a26e0b0c0018563079a02441ab8069014605fcb66916f2b5e465401e8e6521ae09ec110826d12a60cdc0a0872d13921eaa136cb4d04d92e764e48a8b8e5a0cda1abc091226e000c2b1835709920b0c545817519ca58644c287ab0e4a1cb44e495ae95175c2c26483cd05862a2c4e191b500e21faca4295af232a36340c390d7027e09ba545d42b0551286e267873086af024489b82c30006158c545970b2d9a51cc73283570aba51ccb8583cd0586286c03894851b1a56bc86b8001173a1dec2a34a1b8816270c28b93ed143608ec69a82329517024489b82c30006158c5454b9d8fd6521405a8b9c951751ccb66970b097e0aa41abc175030605040ae89230f550aa62ae811706ae01cc03882a9195a523c5454357822e0d5c8d685f1195933e60e2956f21ad09b62ae8515130a51c479041418aba557c3958f6a812309b4051814104da024400185630992339404d81810f56151427884f30dc60fea0a0d1370ac6000c048814104d92f868c5924d0ef90106022804109e105062ae814080d701ac03792ee8283028c0bf91cd097e476c0a08be12b1d05061e682c3016201bc20a840b19f20502136c091226e000c2b1826d09920b0c6c881751385364625f8ecf19ca1eac2a28d91230e151401e8d2324d93646264804b008e13c2136c091226e000c2b1826d0586132420584b5236a02c430c861f088e476cac7845f2f22165c06991dc84db44dc16180030ac612fc1368ece890f1574aaf872b090d024604891370006158c6c88da528561bc60ba83cd0586102c4e184b50a2e149c29b8539099e5b8430f872b10ba1bc4717877d0f5537161ba824d066a1c940144db58d1200a4ac78725242927b62ae955f0e5627b42cd44b5896a035a173c4cf05cd36460488d911b4b028ca154d91a26e000c6c88da3879a0b0c639817302de363400081c5038e39940fc8381169a04fc8da4d91a85602426c6c0d7046618648894d358c3e07145964c738816145c4e191db2dc12e860e289da822f441c08b42c9866e0cd411192d684db583401e83cd05860d5c2c984151742179c2f285eb0592128c3e88233263e1eac06a826d14f200841744ba1879a0b0cb2e80d72876461c06a826d00425b1a209c41300f92a762ae881b093a126c8b5851b12da1cb45b7481b8816237a3b0c45108aa012c275c61f07fd05de0bb881a86af444c5454117951617a411d40918162102c04840b18aba127424d921508be2e82048c0b10aba44dc1e682c30006158c20a8091247e142c24f84612cb20504aaf87ab1246045c6ff89c905cf1c9454e411785061df40e497c1022e1bc20a0c50b082e10548838141012b157424f84610a7a2adc31181b3046a025413782e70045050620b84150aba1d84141827f0a1e) (ReplayFast.packedGroup 6 0xbfc16e817280f3425484740778c9a2d9a038c0fb00e244dc1e6807701ae559203bc0b70ac63d7c07d807700f20d5c54c823502fe3bb203cc0b70ac63d7c03b84c900f22a648da817f0ea63bb203cc0771c1644dc3d280b70ac63d7c2ae80fb00e2084455d84bf0ea633249ea80792b5e33da05bc0fb00ee000c0388af5271602da07dd1370f3e01dc2af879b00e209b41d885631ebe03ec108c00304221f84776804302fe01ac54c80a484232bbc2988af2822b0e5471540d782ea559493f83272b36145a03bd137079a01c408a927f2aca05d4108807713860c9c7ed822280ef000c0389137022a559410880d70ac605d41e68f5f2aca49fc03b9593064d0846038826d022b44dc1e685631ebe000c0388211022a1eac3b180d706ae102c11a8eed0fc2025c0bf809d06e6270c28b8527099e1344111890123b508d6205855d00e2467411189c30a2205d4a8e42238816000c29a96e12b42037c2528222822b08442ae9137079a158c7af807100061e6c1ab82350ede102c001817f1386145c29a87890e565684b7084a501be0454bd4423595e22bcc57583950a9e15fa111d7a907560e9c591421186ae102c0389621226e1e943cf83cd0ac63d7c00180d7116a088c7f18235094a113ca998753042108d689b87a5000601c43cf80d70816153c2ae856b1122224c85a820b0b3e11849c68b7f2b0e2e12111c55d08165a9489b879f000629844ee853909a21aac5a694f9049628242cf8eec841301141ff41299f2e08347c0411587460e9c58840fb8abe18ac76d86250b8236942dd83ef0b7a09f427a824b23f5037697b899681af2bbc5708ac915e901deab2975b2e924ed403b8326816f2ba45778ae115ea12cc1ef4095a20e5c8203ac7692b8901ce91f84f680e344dc161856300e20eb404a970b00ea02dc03980dd1cca0004b648b17286d02de0518233047658d40e4861901ae1eaca3980b680eb025489b82c300e20eb42b1803d00ea07bc039829f2b5e465406e8e6516d6254c8fa84ed1392088411184a30f56586440a4075812a44dc1618071075a158c03a806922de05fc8a3919516d613e4396872b016e1eaa03ad137058601c4119823b039201d204ac095014644dc2b18abb097e0b0c81240d78aba557c391859a812b44dc038809501ae0eb420580fb0c3e04540ba8326822f102c9308116822b1574aaf859b099e1d0207dc2c30969035e2b184bf00e202540f7913705860eb406b928f01f604a41f686230f4a05d41648115133104a630e85bb233e1eac91f877c81f70b0c1d6879f0e56188c2dd81750591035e01e8abb0ac612fc038809503da07bc89b82c3075a000c06b943b0392071c7328b171b8a21748fa81b3053219a42a7856b2c3222444498a5921521fdc9ae9613166d025689b82c300e2158c119823b0392025403a40b7816a1c9401489c9148902d6b41924712ad0256161823b0c3258d411981c90aba102c4f687ab1b6a093422f85ad04fe4fbc22386f080eb0fb48a34071a26e0b0c04a96cd00e201cc14f95af232a03748898e6521ae164c17483cd04dd01c603880a3226e0b0c04a916f00d2465486b80dd2b5e2adc732855d2d9a037c2b184bf00ea02dc2c982e904de0e5c9db407581f602d489b80dd1cca56bcb6684150552307c32e4071812a5c2c89b82c30ac608cc11d81c9038a01d4b1a840b0c3208d424181290f560aa40388985079a0822154c0010aba56bc73289c90ef65a9a094c3b1041204a211ac0950816157489b80b700e25bac54c801a816f0b0cad78cf5235901d60e281c9012a1574b8591370586158c25f83ed05521e9473280750a2e14441e68071158101d6b6680752b5e0f344ac4095816e02540b9c06d02fe2f9a04ac0b701460252058d123285a09f204ac563097e02c489b83cd0aba2aec2b184bf016e0b0c0018417082a05fc0c0809b02e6153c2b58891046a1eac5d0809515ba145204ad1db2c8a48fc04a877c846b0f340bf81730136157416187a5046a08bc3a9918d19ea266211ac09b046a27fca6e81c914c20824a18417381361574161879f11ba05cc1178623156e46320b9c23529ba072410485970a2904a62af85110a26165c0b993f7027e28e208bc40b0aba543440d916b16dd02de05b9137022e368c56d812901ad045e89b80b7058658d46d140b7a26e158c25f855d079a02dc883926111be45ac24e863d1c0622cc24040b7879a00f425f855d058608cc11d81c9038e071489183ed022e1e943aa86170162082420b851502f613d49bf87eb03f22af405b4117995a045a519c4ad16fd289e2f589c892b3256413745a9841a16a250dc1731309045e25f81170939285e230958e941f286c28b49fd882218924e5c7eb13850c162e1830481bb03748ca827a914b10545964883849a52aa3a0c7250e8121761d689528e8305d428d46a581c603843e046158a9e15ac44b87e5018a043a249d39d177902461778f8a809315742498ac6800744dc04883af0572092400185631cca01240ba895310fe185424389c915a21eaa30ac091226e0ae402482491f3e37c40ba887f1cca0ebc4a983d10006158c50987ab0ec614be4e491f52c0a125650e877c8903157c3c4851a809344dc0488049090e220c15c8e65075e092400185630f561d8c53c877b01ab0f4412483af169a1574248853f0926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38463028e0f9bea1e543348cf49bef11cc3494df58dee0b1ca95402d8152080c162809f1df200b44ab80548e931ec407e8e0f0e92057c6fb8e0f019a30c46268bfd070e0e6c2a98df49c1f383453e8477186231645c7839d069e48b223bc39128661fdc42884771b6e35ac5f4834f1be511dea1987fb105a0e443b1865106c62f2408e8477116a335c11f89589c1b382c6188bfd070e58fa705ce0b191a0d8c6584e0b8bbe5be46b547498f6203f43a48df7850a29f406680cb186231644c18c4d171e0e1c2a9834f127313e45b6955a8e931ec449c80df015237dc14e80cd0196315c6188c59130631345fe8c11070e0e742a980e906960f0c27c885110aa058c3fb87cb0f86427c0a18e01094a17fc4cf85fd0b0a253c37d87489c0323745ac854509e613d4265850b0b3617143be4939819a30c449c8c4c9bef1ec41da8561019a30c462c8c4d188a0e1c1ce855309860f0c091884f10a2304443e87f72e364a1c84f85f50dee1e240a18503263a1004b6881249be31ae41c7891289c3130c2704ddf89864c649694dd3839e008a6e7c2db00192326ab5846726310efe1a783be90935e0c37f88f50f922122418c8f7106223d441f88c885331c6414c4dc98d9e127a6e2c54109e5078e88e81e2854b42a485696732d72378c152936286b715541ce8701068a4b7499a80df11ea23ec157883f10b207741ad831a931b0e544c64c6d838a435c63694d32add33deac08cf69b6b190c95f4987930e50ca6d1c75d09864b3c97e4d8fa4fe34ce06f95969a630e349ab478f92461e3c5d04d21857e3e7a67bd5eb27ca509c09b80e90e02274267ac69308e64382674c4cf03a51b1e38086c699931df4af49604995b18fc14049ab8cb616f43be407b80f626ac4784c738aaa1b12273c65b09cd307e5f389050ef92f9e3bb94691391279612483b313c92f86124967292cb1ae41a69012860b25941ba8304929304dc4a4498b8976262a5b8d5eb07de4f925b7c15f12992db60b187bc96b31b44371829a969b15343fa87f70ffe42a444988ed26ba586c2b548878eba0ea480e884b0e121c2c4434b2d849e008a58bd43318552bae200850295bb0d649f04ac7a8aa306a560cc371c5630ca55ec3b1057a20a255bd433180529f607a82bf14f909ae135956e95630b741da92f1024a1ca40f7912e9553196c3bb8659058e184c14d4a9d849e256254cc3750605221e16d8886952b050c2e64a91838a284252cc6db14b12a2e1248ac2950b50cc57e4a6188e63b4a52ec7b90fbd29660e28c6d0f1e0c1a51ed72d0dfe346212ec39f2d6a0e24a7a831504ba4f720d7c1af06fe38da51cc4b30ad90fce1f98456940319446ba49ff9c160c5a365c4cf0d9527b64b189ddaefe26660a48997828a1ef24c0d53b00511a5634a845901be19a4ac7419183ce4de4199815f032234824b6d0a9215a57ac6f1815f2a1525661d9917892af1ed43e9495181e2008a498c7cb25f1240607a8356802b03d400a4007872a001a46fc347126122ee25684af163922d6a1980cd2b3121fe0af94fe90772df44478b06811302243ab481581be057c3f047ed88160f223f0c4bd2ba901ee93f807b01b64cec13d87d7838e008a0fcc5f12971074e06d89c904fe0a0c12681f903a600a23b7c4a7095a363a1e4d0a9215a15749c695eb284e14d41e44741a8662c1a39bc54f07ad1bc60928aa88dbf03140668b0c8d57013c5f0465f857242da31ec4af0fad14a61d185288acf152c2b340f9a3b203e230dc53512d90cae21f89508443088419546178006005a2dcc2490cbd16763a8883a8b1f4fa439b4533876614ca044c5c9011114be19e97b28a570a145ac451b8c6e163a27cc39d29c113de0d885b883b7084c0ed44ed870e1b1225ac0df0a1650c208bd50d022e17b43514483870e28f2231c8f310062602221c3ab0816157485690a9032a064c06f815f2a1a45ac3348f6d0a350fa6a198c3887cf0fa41f389ba8873102c25e926115390fbe09b87bc872f346c4478c1a86e71fb40064357897a5432193c6db18d90b260ef86071ff10aa60668afc853f0b14636426f858a248a129c60307c610e211ac0db21ad084690b86df005105ce23182528277575c31240f9a33e167206ad5e3031901c6a4b81248007035489b8071075e092415c8e6512a603e40ba887f0ac6157400187ab1392121c03882490cbe44dc6f88763057205d443f83d1075e254c297400381f244dc03880d502ea0f4400187a50e3e473410840f980e22b4406ad137027601c41e8856301f21eac06a914d0d0a19fc0b984c90a8a034c27784f30efa4acc111c17b153105ce001822302e503563b183af05720924243877b1cca035453c422380e244dc8a686691bf103e62ae9137027601c41e883af0572092400187a5042213247058223090e03e473283810a56488207cc0f901ee05f424383d1046a59dc8c4929d2e8508d61e883af057209245b5827b0cba166433f82e912aa2804a4642238f4a0ebc15c82491176186cb0684431dad08462a783af057209245308a5d04224d2209dd137027601c2086cb4d021904ee1e882b904921a1c8ff90b712aa1c847328a4305d204ec09f96772aaa09ea108d6731121025688380952ec9037685a80dc82e72e0c5b48b3705ee2d1a07dc5e90a21035e1ca857e816f50ec0e294dd0302) (ReplayFast.packedGroup 6 0x1e5c16ccdbb06c63172137c3870f623394568953d1c16304462c8c4517fa0d2c9a3961283871ee43ea93b880ab0b1467c402d805a1e5c6dd8d71073a36b41b1855318ba015469e94550a520cf440183431a021fdc1198bee80ab1e5c6b8838707861e5c6b88dbb06c631744278851215a1fdc0c9909f02be050c2e68d012c26366c2a2911511fa1b5c0c184f501320fea016c7b1005a015499481c31ada358468a8c8d02d21c1ca2a8a5f1006201466b87f7107e08cc46f8bc884670b143c741c3805a01543d89329073a070c916964d296a0714162809f13b608f4119892302b22a8488385eb024e1d8431141c3870e0e740e18da92c7234e20e1c387019609bc05f80b9038634bc6d38a89137a0d14427885110aa08ec3fb8825213e050c16c8be303be181410d81b506a233c4183877728810d460a28abf13e206ec0b286fd0e0a26ea16cc9bd109e0b1416c892319e10b66162809f04060d14544838701fa0b540a282d684e3059413842d79cb23be418c805704e3255ca1a41c3873a070a11dc45b0cda191c1228634838702fc065838704ae03f42a98dfd1a6e28341e1884f10a2215442990ad0fee20943e587c928c2064c84f80e9000a1f4c406823b177652d4302874d0386385211dc203058a027c2a980bf019602e41c380fd0786213c4288855215a1fdc43587cb28aa51840c9909f141a037c00281330fa6129425e943505ae347a02ac0551862358468a9607286501563d880551c1a47fc34380f5076e0e74916964d296a0afc15982b12742381c0f58375123a54641818151004501560308055019a3162030c0cd186101560668c4d1bfa3082016c749005a01542ca8d6c80ab1ec499485951ad6358464683a700aa2f24302823b19ae0a746ab806102be05ec263406185ba4ca41da971b250e01849b2927f0f12024c7ad849d0bde049c16c423b92c65b2c02d83511aad01562a987b1265232341d38d6b076a0b1404f805519ae258c02d87f51aae42b42a294610326037c0af823b05b215141da812711ba2d643be82710cb639944a9829a85b3158479c8133097a0b6211dc09f058a17ec301823b1a9607b425e88fd02fa033c099432590a25c4a02acab105ba093497a402d8f621d2499483b50ac202e40168d6d1ad6358464683a70aa601540af817f02f6064c40388050f961f241928bc90c0a131c6ab829d0a8a335c2c196cb201a37d4098879520a219a46fb44c78aa6064c40187f7076a1584b0994ed19ae1bdc98e81bf0f290c960b68171076a1d8c1628e651246335c02d8d570a8a0c9476d89ab03a6166436881ad0c250c960b681712cba0c9411d40558f621d242b09329005a02e41da80551792131c66b971b250e259c9b2927f0f1206047ad85ef0b065d6a263cd6b1ada2f2430287b11ac20e34b65805b1aae0d440c58143098d160e76d89ab0c49131e6b58d6d1792181447e8d4b0c5612a4806813120a10d462a283b50ac21fe43e489b480ab1ec43a493290ac200b46468d611ad635b405f80cb01720ed410182c5013e248c66b838d00b6355c2a280550316050c47e8d4b05b208ec11e88f122460d4202ac553074e28dc05c87f50ff642b443587cb28c2064c06f80e902c604cc3dc84a5097a1f546a5805505ad0b6676d89ab0c450b5e30182d72afd016e2618122805b0e1c02d8db71b4e154c016815f02f613e41a5834f19f62fa41628ba0805b016c6d38db72652032c1c3826f073602e40168be907ba0d3c427885110a642b43fb87c9213e050c4b38e172cbe33ea016c55315460e6c1c380b9058a248c67d834b1be613e4427816702c642b4016946080b74ca4065838704de0e6c02d83c302be213c85682d928a636a216cc17b02fe057c99480cb070e09bc1cd83c310a21fdc84f88530f9221543e5884f215a02fc1da8561031e064c06f855305b22f8c1a78605098e364c2a28e0e898f0ed42b0931d037e1de46fa879485b34ca41c3826f07360f0c42887f701721584162878f0266364c25e84d70a8a35fa137c0b901fa32cc4db8ca705b20d2c1a78c6f04de2e7a16cc5531271016e1c380bf019602e4994825701fa0e6c1e188510fee427c0a1858312ce1aec2a2838707360f0c42887f7213e050c42987c910aa1f2c42790ad017e032c1da85611c2233f45558da9028a518406f80e91c021f0c6c2805b0952267c34c86970c86192c33486710efa1e542c286af0dee0b64263869e9c230e6c708834b069e2eba708c545076a158470b8e1117c5385e2a283b50ac2518406f8e0100b626d63a68df50d5e1e5430989b50ef9380625e8e008d770e1c1cd83c310a21fdc84f8d930d76291667e814d1b2d1aee1c3839b0786213c85685530326058ca3080e910a21fdc84f88530f9221543e588251c2e1aea4b3c3b505ba5c6c94395b124fe1e2416381ad0bde291235dc39b0786214c3e48855104a213c4f18baf19d600143e1834f0c0a20343a689670d621aec0e1870304361614146828708b6191c31a4e17869605345388bdf000a18143e9874d05e6385610e821b01160a3425490e08b07050c2c14d7f82860b145d0839b0786214c3e4884f1c2a0ed46bf8cf10c060d2c6fa900d0f2a26ac9354e15a15a0e6ca30855301d2064c0b18e150696278c1b9c373029d38561628e59005a384e0d481ab0e21364e6c9961319e1)) (q (ReplayFast.packedGroup 6 0x64c0af8335066e1c541ba81c116d604ac0c14071805a01340388dc1123e36ea038d3290f6601c41ce8cb11b7201f46d3871700f64dfc69b80b519f602dc5f483430fb2073c13740b7858a027c05b8adb263d02d63ad838705aa0cf46739663109e3654553831880fb154c03e8d3712ea515203ec07d1b2a598c67d8dc7294621fa03ec7190ac20ed43ca867b0d020e1c18b86130eae0a642df94eb09e901c6994807100f60e7403e85cf196901f61ce80710e2e4dfc2b083870786213c42890ad0fee42d4aa6909f28d602e40a18d3b00fa33fc90b94e500aa166c5f6879506860db4bba826e80fb584c6cc84c7175901ee38b93290ac21d940ba8bdb24320ed4b10861b02820cd421c8a1d058a0dd403d4071a6520e1c07e807d07360f0c4278851215a42d4038946b1b56515469d407181fa4ca403e85610e320ed43ca86810cf601c46e38c7702e205b40bd94b901b6015203eccb5194e26dc326946b2802154c1ce88e1019642b4a308b6d032501c61c3839b0786213c42890ad0fee42d484f946b028636ac67f855328c2584c0c980df1b32057c47e83172eb20cdc0c188f1025901360268d6f292230c2026d69f009a01f4a0b807080fb37046dd839d109a3172038d467073a17ec9d98c5b189a5aa44009454809b382c4608c5a805b00b405a80711ae235ac03e87971ada34540268d5705ee335c08c8bc9068e044a08cc79726521574162809f0a5e02dc98f892315423b6c4598127037e2abc31141139ad601f43cb8d6d1a2a01346ab82f719ae4ca46468a370aba2f24ab281130b0e1a0439384150bf21e542f7862b06de07c2089cfe32652559408981df0c0a1e5c08c82388227047c08980d1019e34d406d42399e5e3cc4098913d0c56189440d89aa8233077c30293292aca0bdc3cb83a30172032c05f824b02320b5c16588bd117e3dfc417883d048904660ef8fe3030205ec0aa95a51fe2008c89e84130c5501362ae84c9134e013408c407d986250cc2ef86510ff632343e5937b0d0e24046b6957f1a9501c601680b5073a01f40388d3d0f6208e46808fe3242e1b6ca65826f06862fbc162809f038a502411e8a27264109be1c3922d078202e4428824b0fee1fac011909f012655c211ccce710a21fdc84f961302862ee46cd41bf8cf606fc2cd8597138101c63cb9329073a08e46db8aa31a6e32c41a289bd245a213c42880b9019602fc417883d0fee427c0a181191b2a584c67d823317d255941228071082a17bcad2424583be19a48ed81bf07420a4414989c10e0a0d9c12280e90b36169426242398f2e4ca41c3839d047209c41379565296a48b41e0885110aa1fdc3e5909f02860b5c3408727082a17e431584bd12290b5e05c879726520b2c33491db05ae06fc4e089c9139e166a16bccfd08b62eba165c79726520b2c038c2d700e10b2e1658c6e8497092c99d42d78e4227544e495748597559467e8baf0c0a077cad28ff1227a0d5c315426f858a1e5c1c3855d0786213c42888530fee1f24aa6909f046602e406580bf0286593c08c8ceb028e09bc3408727082a1e541b7933b04f6071c3f5851684df050c08c89e3265231bc04f82c504061e5c2ae80fd059609bc3ca8669105e0b5c80a8367062509be1b6836f04de09fa165c79719fa027c16286f70e421d2c4e486030506338c31f8a2a84e308e43cb9329070e0e7407e82d5067a339c916884f10a2032c05f87f7213e584c0a181450232365c64f8a71047609c45ef82c5013e0b5a138cce710aa209419e860503be0d4410d42398f2e4ca41c3839d0aba34e41e1885110aa214c3fb87cb0f92553484f8143023234a4b098ccb04662eecab294b50c0a116c3a586690dee1e541b780710b0e10542fc85ef0c5607c61b084bd014254ca038c55d00e21e5208cc55d0a8a13244d38d8309e6490c2e487770da210542cd8583005101f601680b505b217ec1ce879700fa315ca8d8db680fb0e742cc87970bf615741b18c5918220d144de8fe30b2248b4427885110a6311405c80cb017e42b441e87f70f92427c0a38239013e04643408727082a1e541b6836f2a324cec01187eb01e607c403e4239868a2e3c302874b0dee47fc5fe82cb2aca569208cc1430f2e046434391db037e270418381cd0b35046604f81430f2e31641a28983073a157403881190f2906cea8c802280e30db41b783030eee01c208cc20301fa1bdc39081191df240441388fa5063e063c28785b5200d04660988119247e4e1446e81b31d7610a40e685bb047117ee69b8363184116663cb83870aba0bacb26942f0782308462c885105ee1fdc622909f0a8a13240a18d8309e617243bb86d10b36160c0148597082a490a2c1c45f115114be1b7836d058a4bd2263c15f03261484297426f9bfe28d205ac26f1ad635c43cb8ce515a23644a9e8d6d1aae382c3408cd71862584c3fc87c9016a2f24302834d0df102d6395817526be0cdc17181ed01b602d2137c1750aba09bc00a84c717b6486438f962103da105428a937f058a33a2263c0150f6233946c8953d0d0216642638db71b2a160c67d45999966327c63785838696584c86d83c4898f3644334953d19ca0e1c1cd83c310a221543fb87cb2a9a427c05c8143148a05dc05a845b175e584c5ef445b8c0a33d205ac72b076a0b1405a935f03da0b940e9426f84de) (q (ReplayFast.packedGroup 6 0x2e121a8c1c505fe4bc40a186af0acd0d267c382ed05e23f249c1904286530ed438c832782da5952009c013001e05e218fd7791e2501ce2858072863b17b4014431ba24e32b218cc17102da036a189c54519910b6e1c8884f10a242b43fb93e52bd655340c5805d019202f40d442d98986140a16bc0ed27410b2e171815326050a66302834d04dd0a4e16e97310c4a48242f38bd8850f15549ab402183320082137d00d1de23f0a122c347261d08d696f88f6837304dc0d5c14b0f7906a60a389d080f70f8c824407181e6008a016c07102a24caa010c02d0efe00843d7406185ba5c5a012c67310621e02010c02d01fa01ec6b581ab00422f240d480610576005468a95891ac208d43fa81b919ae1b6c7f1802511f22024af5815f0487485c50281d3139226142939784804b0aec9ae94270cd21bdc07a8025055e240411cc75703f344fcba841b9ac265dfc3e78d5680c30a142aa83ab146e1d8c61880610ca25ddc1c8811d0fea22d4a8790ad047e090c0db81b92bd6065466b805d12b203ac68a87df02c21ee20d4c021179235ac6b686050352005468a83470e02509c47a81af8f921d2a0d4cd6d18620184bbb84770fea577468a4021813e06bc11c802119ae06a45458d152b1207e46b041a991e623e43fb880917d606a20fcc0f5057e4d74a1386690dee009470382af26fe0db40f586cb03a506be15f8d6b1862018432897771cca1fd43fd80f5215a21c4af5815f2c663454a2a8d610fc2352c25480b708f6355c22c8446835701ec6b5802d191a177c61881ab035d078e1f384de835f35ac6468bc90ce615541d5877f26c21fbc47c815f1012065406f87b1035e3454ac48d610fc2352c25486070dd906be646936111e61fdc33987ef02be15543ae96211ac206bc66b85cd053a050c6ab81890986209c236846725c906beb09977f0352355c0a1809901421b64702914a83570b1404f8d6b191a19cc9b087ef11e6057c3fb82390352296466b41a9aae25dfa09ac287063501ee016813503f201ec1c38be9073e4ecc62b82bb035234dcac483432bb209146d341a983520aec0d781e3069233ea0d4c2bb1b6e06a41a781e31a6d01ee1c38285073e03f41498249057606ac00a801f06520f0c42788512ce61fdc03d401f870e0e7c3ae801f10a215bc13741ab81fa0a14149839f0eba0054a5a81ab04dd0a4e1b18387073e2e3c4c183c304de21441a7834906861fdc62c8c1118422a5484f4245909e08d639f896c843327f431541f981fa07e45518cb117d206ee1c38555073e1d741e19631109e214442a954d213e42b48548825017e032caf5819526ba509c09b805d000a19dc33a828b051a1f0400687d306d60c5434e888905b606ec1a4821b0432180404541f981fa0e7c2aa838707861b144278851136e42b43fb95eb07a6065209ac02d026a07e20d4c555048a36da09ac2350472008427382bf050a03f409a83652b1202e48718a112b9219640e381a919e215743f58875140a295428a41a9870e0e7c3ae8ce7067a0b54428826f03520daa09ac021151604d466540218db627cc03880211a8504d6545809f026a0e1c1cf87fc826b283407a8249057e0a141cf80fd0172032c8718a112b9204cc3bb877b038e12f405882930cd2381c157802303d604d44e484d30dee1c4c60f92dd1a5e34a43de94ec8527032c2aa839f26ba1fbc47988f90fee202484f8997032909be2aa8387073e007c91684f91342213c0658137215a1ef40ca41ab870e06a40d58aab141a0dac39c4021804202d211ac2bf073e08d462b80cd0aaa5ddc3fa90ad2bd606540af80df2c660d9469b423584de027c07a823506c617ec1b2958901723134ae4829318221b6c7f195270fd6008c0f496ac852756246268ce7067a213c4d084e3029a3112137c2bf073e09bc62b8db7285e261c1a28d3684df0e1c15f855506c6316411a8c21048b0d6c1a288fe846b1e4456141f9805a1dfc11c81f9046a09141dc8d37070e027c16281f12c620d94ac4909f0172369c0a18e6500aa09bc67d4245870e0b14b6989a319f658c484f9613028636542a286d9229613cc26589c8846b027c16281f10efe08d41228c7d07720d94ac480b9194e3994137832718dd09be2ae82eb19ce213c1e488a52861091604f82c503e20e7cb6989a3048a07b41378c6f070e0e7c8a59661193d09c61ba831c84df268c63782c50cb227243bb81a305ca134c30980db193e092cb0980230fea071c4229504848b268c63781f1121658d43e887f507f6584c64f854517ce452a11cc77f0f6107e60fc82351c16315a11ac38718e507e67058bfc83e318740e4823c839f0b7439481ad024a1b0a0dfc5450efa2d64096c24d2a6904ae1da968c80e30aec124807082330ed4897928703f21e52089c4bd28f102de2549508816b05440aa802280fb15141c6977f031a050c05c84f30eee438a03dd09f06da050c6e6407193e608d2026c34b27b500b6016804d00e235c49948c8d0ac235bc1ca8d6b0c9a1ecca27940111c223ac05c90ad0f9a092ca3f814300f63454a2a8d610e2e4dfc03e8cd7242e53942cd879506da0bfc0e787eb0046024c0c1407d872a513c47090ad28aa35841d3875b05aa598c3888d5709922eb4450815f1a96063c254828b118d01ee9948c8d074e158438c83b500f61e546b0867b0aa6) (ReplayFast.packedGroup 6 0x8cc55995650c5608ec0878a251786343c1a3860503be05849cd83e71ff1122e2ae87f702be2c5c30186990d2e190c33483e3086610047ad96e124661df42c186e50b2d0b6e09c82db18d6066409c8b0f0a9e31c425c93491122224c85687f70a9e03149f094ef0fce0d64aa043a188fa0d96325888885b704e46f08c708373153c0e885688273002c09c82db0332122c1b281b90c2e14143b5958907422c42245c365037232f40cc854f0c2e2c8c25c856b112217e4856945519090d960dc83650332185c1d5958904d250440af86f711721e9464143658f4a330a1a8c1990c2d06e60dc81990a9e1dac2cc9491120e2bda0dcc1990a9e0d443d281b886a32bdc1eb8b1c85b704e43cf800a8373300c2d88cba827304e4b8783950a9e06e213ac39d07121bba132d71f1b8d06e67158c8e8273002c89b81390372186a0e8c39d0a9e22440e8889283c7028408d41b98db61e5c0dc81592d7e09d42a2829d09a62a5c1708a4f014223f43ab815f269a1bdc77691b9174d06e63cb80fd03c60e740dc826505b60d4463f958919510d462a793490eba0e1c1ce854f1122224c44f90ad0fee15bc63c8c7b213a065484f954d02c606aa0dcc54f0f2e1b6ca6583b9070e09940dc8c7f113e15ac4ce84a506a2326a0dcc75d070e0e742a780fd26922244449889f215a1fdc2b781b918f10d46050840b2a66291c22a42659bc232f20f1c54f1352322464784ad2692224444990ad10ee1e5c64a875d075657acbca88d327ca057c02e86f70cd219bc335826519165dbc261870902c6173413b81430156078a132d217032e2ae209cd137001604e4aa28bb324c6027c9d8815f04ca324c84e88030fee2ada132cbb32a8a498c04f93b102be1e5c2c8829d09165dba09cc00b226e04e465180fd19260e744e3854f0b6a213c42881d1a15a1fdc0dcd753213a06540dc954c827303f409c879703a209941dc835117fe31fc65e80cd06c90ee636d82dd24321c7c5ed95f30602163c3ab4351870e153c1b18bf7180a227c9a442db8b9a050cba941d1873a50540e888930b9a1fdcb824265873a32bc64e8bfb13665d7c427852f05b50746a0a8269113a05a428741398a9e01861328c8e801701840cc800b0272185ca0a8891215a5154449935905ba31fca248b108273002c2a7949102722bda030c00b0a9e0184648839d1bcd0186005854f00c226fc647839d07123cb42bf90ad213a06540d4d397016f01744a4818a80c314c4005c0b70332002c65d8cbf0a9e2c8425c856d1122225c44a90ad21521f2c3e493991806185cbc194551986320c16e81a906a207140308ca2835332ec65f8ba50c0a4be432182dd0ac2046437b87450d5e0c0409681d10359002e0d4879b03320ee46558cc12b120eaca088c81001609a21dcc79b0352153c2b488911126225c85690a90fee1f2c24c861728aa5e0c1dc8cbd190a2c8c25c82dd06a22e9c30292f90d2e190c3348add032606540af80df117236042fa927f243a3d6c3be44998a9e15a444890ad0b2612642a7971127322feca2a8bf68353153c2b48891215a1e6c0d48cc107565044af586f702be0f2445c91071902579c82d41a98b2206642a7856911261fdc44890ad09f6000c2c983ab273a50449f295eb0dee01740af88b918f226940d48bf68a5f153c85695e7213a065491689a102c217ba1b9c03506e50ee6642829d194906a61c89777017a062c01a81a8816f02dc2a783b91bde324a1dcc54f07725c3c2974647839e4a1a297c54f1922322ca0a8891112642b4854887728aa5e0c63a8c9505ba0a741da8c890986191c2568351173614bc1af811d29f2073c2b081188a5f322c64484c312f614ba1afc7f708ea11a40c6835f104d191e2a782648c6b12b4bcb450f90b2143a05bc0b70c375c3c649460182ea17ee39683370bee145a1dccdef191d02de2b180b70f6109961eb8bf8816f54f42a78569113a216405b8c8f197226f463f40b78b2254f405b854f0ad2227442c88930fee09946488c81073a5d7c241909f2a9a30041a1814301720ee2132c5912a7a02dc2a78569113a216444987f704ca0f7430089bd04662e62132c5912a7a02dc2a78569112e1f2c4358c8918ea0e8c25683d7276e09a45fc80df02be1f84643810f8c060f8c21984010c0655fc34b86430cd204b47ad92330e4e10a205bc54f0ad2227442c80030a1e0e8c9db826900ba058405b8c8f2b662ffa05bc89d10b217ec44e8859137a225c3e587e5112621bc41589a919122c4c5fc84af018e038432880b704ca043c97c80310f7518064de850e8bf73244baf8c008bf3528c4494499875a12622f7c0350f7916d6649975f1805143e2878c748b332c8c6028cbd126e330a2c9cb23273230122b3c3850de914be6448c8b0a9e15a4917963c8a1f5d7c5fb43a18a9612bc2b58891112642a43fb83a10a1e4b2c9018c828a1f512466144e78b26583a269c15904ea2e82263c92116a51316303869688ef0734b8644678e32046221cca3d12fd009e01392cb1a2d104e3838b4684eb1b9caf482752a850f4e37f870d168504e60de8568811b0ea43ae824107225054982901d011a2244449889d0cea1c3432a87110fee15bc443813903150f062a686730ca243d21dcc05517450e8665e92cb18fd0d9e37f941086c34e1c633435ba70e31921abcc69270e)))) (q (q (ReplayFast.packedGroup 6 0x224c85a87f7050a0b4c1ba8411131e317c1ca93f927ba19141b580c10d4a091a208c30907464edc06f83af0a9e15a444890a92626035c1c083bd9eba3d821bdc3af0a9e15a444990b511224e641bd430186020004156437b8a9e0cec16e95052bbe035c3b282ac867730749688c2485674e64157cc2d25a230d2105c6af295907fe2a581ff0ad2224485694551dcd07fe2a5839d090507de1d196f682a3158ca0b40138ac6082c0d082b30ec60ab40bd82af00260f3c0a881f71dda18ac20886250b161b942dd8731092907de88181ff03ee145c28795772c8a149417095a282a3158c10581a1079e0ebc1598763055a05ec0aa8151055e004c399801706761664bad84e9081e18aa105c56303420abc1e7975b2bae4824105432f875e1d8c16e931d052656c436983cf1dda39941de42af85661d8c00982af055a124a157c2b30026153c2498563053a4c74909926303420a4c157832f024a473ca9d432f83ea17cc5ec42b38ac6004c3d541ffa20614640ff42af9dfa114c33642ad85ba3c1433780b48027158c00982558f360682009c5b10ac60edc1ed801302a205540bd868723fe0cec7af92cd0b320abc1ba81f7220627dca3e891d1311004e1ed85b10ac60edc0c1868723fe3d7c19782b3055a0dd41bd95b12b7e095400945b18ac60b7478287650cde02d4ad891ff1ebe399429d44938a9e15a42498891112642a43fb86550c1216c45cb92c7171119c637b87450d5e2a6418182e12aee23ba32ac655172519be0c38a9c81b72d4406d8b528cdb2ba49cc8b8c8cab4e1c578462181b2572230dd415098648c230ccb8b171226f45c9460995ea4b1c57244c7968a131c9ca8c26825f057c0974581aeae306a2b6d103253514662fa851685430b741d991eb12b207d415085810a3214b437844a398c6308c9ce8c5e89272fd42498bf087031a0c39384a284ab0edc3b2856d23d60e042cb8255094517e616e895900020c022efd4bd112516d621390728b332cb476b45939f661404837447786ea11dc2d1458f8c32187c014458391261fdc44890a9270e4fe461392cb18d10ace8ff832f056515b61ba82e103aa0ab2297d3f92eee2c2a287ca0f0a250d861b08b82898f350425c8b44847b188411e44639aa212cc6ba435181320d4416d80990352118c2638c4e88c7153c256877108c5131e4ef846383320f2a1c9cc65273a309a06bcc6901ae319a0ddd397286506a616d8099035206ea14fd0b508c506ee0dd8199000506ee0cc96e50ac606ec3a08b7f0fea1fdc1e495ff08c506ee56485df161906a616d96e50a9e02643cd81990006043c4499349107643b43a0410f85f21fdc85a943327ba2c2a06bc0d7189503ce05b819281bb0e540d440db95fa0e4c5a54099821e0b6c04c808301b6358c1cd854f01ba379c6d840dd951a03f436d83872df2313c3cb8db32c6206ec0c68be501720a7a06dc099021e0b6c06d8de10a9e143a06dcde1095a0f7c3cb8d688133043c16d80f301ba026430b854f1fc60e6c4d8884f10ae42b44398195213a15ac06f815f094a55a420b80db2ea6092c0a184c681330b6c08780f301ba44dc1c3854f1fc60e6c4d897ad109e214425290ad0fee065484e80df02be55a420b9753031a050c05c8183013e0264011933b06ea56fa1dcd0ad01df2f040c140dd8a9e0e9c29780ef1aea52440038c33215a06540c980df02be1f846a68a972e6a129c6ac856b07c6224c830813101b903be29783a70db60ee42c887971a2e35646bb80ef1a9a5cd425383e3281e217c18890488a5f000c5a789df186503ce6f080f28487141454b40f3821e0b6c2a780f304862b2408a8d7c878312b4bd4424387823f8c1d3854f0e2e12b42b58891112e42b43e5819302be281428b84170486036c12580b5098f008c04c818284871c5c33182430cd219ec10889f90ead090e38b855d242e1e541b6836f292e084401497310ead03ce1e08fe30a9e1b6c1dc85910f2e03bc256973507be34746af8d5307ae217c1f18c3902be4184098824281df102c25e81170142114407980ef0c7e02d418343c18a9e000c1e085ab098e2bf21e0c003074e1e5c2d58afd07822d52119c8e111d642b43e681932b5651fa0f1c8a1097a14d40f1410fa26e0b6c08782c90a9e358c119850f822a359a119cd631aca0e9c2a793b70ad2037c44b87cb046657a432184ad07ae4be461784d3178d08ce2b488970f96224c3fb8d63159235a46b28d55095a0f5c6178233178e181497c90e10c8619a4287862b1a922acc1f190668a1f12f446e8429a7f648fc214410f821e0f6a0d4c54f04d206a49db45058992157420584bd014211441f889cb08c203bc24d4499822a35e21edc5630f65043e16d810f05930e9c1ed410f85b644dc08783a70a9e158c13493b70ad2057c06f88930fee16443f094331ab2353461983e315661ec46a68d732a7a08cc68b95650c562f2c0ef86091ff1043e89b82db0b220e9c2a78269276e15a4564815f01be224c3fb87e1021e35ec6ad97031a9e54f41198ab307c63464ab2862b05922f32245c0cb02960622087c591074e4edc06f826902be1f84256854f0ad222543e488970f9621ac44987f71122039c02e8ac90ac6043c6af8d4707ae54f43018c2d0d2e08cc14695650c563f9c4468ffe821f1ec4a9e815f0fc21fdc2c885fd0916) (q (ReplayFast.packedGroup 6 0x4be6198c1b0c6a30ba070cc35187230bc03dc3ab06cd00262a78569113a2164b8a800901c207ac2a7856911220d6c03d812f0f4a306a097d0ad28aa1e94617407b801203840f5879706b61e9461c8c1b185a153c2b48891074609a40af95e728221bdca1b8c2b2e6a01ea070c54f1bde153c2b4889110fa0d6c00481ff01c2051c16e83b32a0a312c61c8c55033204bc0094147828e5d8461c414783320ebc00982bd002e06e40fb8c2881c300241ad854f0ad222440ff821103665dc4004835b03fe153c2b488910366128c7f18211112a1f2444987f7215a06641d7801301b2080c15e81b91896266c6148b0d074612b424586df29de24cc0ca8143028e059407095c90f7221841288f590ce2180c9138c430f76167c2058ed084a30c447a141b38ec60b741d982ad03665414aef8b97065e30e2108cc3518ce06641d78013057a06e20ffc54f0ad222543e4889110fa224c1ad80090ec60edc3cd8c33185a30d40ff8c2f1a4a130c60d82dd055a4c7409795b10d5e2e2c30d860506be1d1408e86f705420cca0ffc56306b630cc25690fb2a7a306c1d182690a9e15a444890ad032a224c3fb8c2d112a1f2444b886b10de47fc37b816102be017406f848b12f22a140ff87e1185507fe301825307c61d2c1a381c308ba02fc23c41eb8ec60ab42e640bd90f60e742a795b32ea6213c42890ad0fee42740ca977700ba04dc06480bd029e03ac3ee87e8837342a485696731bc6093c12881eb03d2049405a8a9881af28243ab40bb958e30ba004d70f01760e542a7835b0012035c0cc8ac081af14c458340bb86b600245858c49033230dc05d8c6918c2264c585854f050a074407a856b282a28e42528c530a0e310205dc35b00122c2c0cc8c37073a578c05d854f0ad209a4448889302be42b43fb8dc70316309c0a1945501ae314a05dc35b001202ec58541518a9e15a4449889104d24edc2b7871100ba373a06bd2170e2e48d4341867d03aa0844aeb8756817706641ed4009aed6153c2b48893112203f443d81510012207c05d82dd01ae0ecca828c3881af0b741d780c1a946541463440bb8a9e15a4062858280130544bb5854f0ad2224485680fd01ae1cec14284fb242e06e40ff83af0aba00246348df927ca0f24a18866901be105420b850b0e7a0ac49d083750b4602d4ad840098a9e15a444990b50fee2244856875b24924f741ca93f926b216bc06080bb05a60acc6148c1d0756504498293e52bd61ad407180088567153c2b4889311220e8c13493b70ade1c440b086a50c61054643d976b0a9e15a444890ad01fa035c2b18151103e51543cf94671835091e3cf81a083ff03f489b41518f3e05420dcc71f13e9035e2a7939901ad06ce0f3973681af153c2b48893216a1fdc44890a9215a06e41d78013048e207c7f180d718ca0e549ac93f928fe49243ba837505c202e40a186af0c86549c183953b09ee073401440d78a9e15a444990b5002606cc06b83d5273a0cec1c941b38372153c2b48891215a42a444990b5048e207c7f18013057a0ebc0ff83a3276e037c3438e07259a4e841ba81b2855f153c2b488930eb60e542bf856f01b9091e2a7801328aa07fc06b83d52f0630920ffc54f157a0cec26341b98a9e15a4449889d216a21640dc975f05660daa0dcc54f0ad2224c85a887b055e0daa097c2dd0a6604bca1140138026091c0dc81592bd21b9cb8c8306837307fc00982470ec60dec14281b90a9e15a444987f706c22d9449a8b0916865d5cbbb83a3028e052c20843618ec60dec2a7856913ce0d82229d5eb0f7a4f921b0cafb273a1e6c58641b983fe0a140dc835b8a9e06ea0dccafd1602240c0dc43578a9e4e1c9ca87f5097242b46d794551a7d07fe2a793990a9e114c1238569112e21ac44987f7112207fc7f1801300fe0d6c5c98c5f09720d5c3cd8c3f06c2181c21b840107910d6e229824703fe3f8c009876306f60d6c1ab862b0f36128c2498605068e415a1adc07f06b6308a229c54f2732114c43d8c3488a7153c0ff8fe30026091c3b1837b00fe15a44498897113a1fdc43588590c320f746168c33095e0d5c1298b1686b712e430a41ff8a9e4e6400982470ec60dec0ff835b184a07dc628435b802e505444890ad21525154bc1879b185107fe04181ff282a22441ad90ad28aa30921adc54f11222274856885928aa18641a78ee686af18842cf4247848e004c175835709ae05642a7856911261fdcaef82dd06b624ec5858b450a5e5d5c1d180bd019209a49db8161000a54fa1adc2eb02b2577c16e854f0ad2224c85a84d706b62bec48183a301b90d5e1238013050a153c2b488930fee14bc1ab893b16162d9cbab80c9028e050caef82dd168a0e8c208c269077b1ef49db43578a9e42d40dd8b0125a22c22123c24702b2004caef82dd0a9e0d5c9cc854f18ca2e54613939d068e0e8c2b48c69276e224406f883d23fe1a1c37b8ad886b7082c99f43578a9e15a444990b502b24cdca5642478a9e4e6400995e51c12153c123836b075e004c2b48891215a42a444987f706b610441ba82dd184e0e4c1d18357276e0e0406f83bc8823153c40f94552f060d5c3b2837b2732309a1bdc2dd055a577a1b5d399186d091e2a78569112642d444890ad1c12004c159837b28aa207c9cc837b2bca0e8c9db80e104d205843ad854f0ad2) (ReplayFast.packedGroup 6 0x26640c64201873a281a0ffd613181107a6564845283ab02e44b1413d82ba061409e41bd9f260bcc84141b98a8a0fc427a84f101a61034b7041b396524e1c605417999ce2d1a0a8c009161a03c460c40bd96a602f45a2414f8c9a30da091c4b901e31d642b540e189725cfa06ecd410f4a345a06dd6130fee224c28e812281834e5cb0940bda596429467340bb9abe58f46b440b7870a0efa046cd7d2b12346a004c0b7011a02f405d82eb001204e41d380db06a2152c134856902be05a4449889d1b8e42d442c9739072d02de175808d01b6066405e80bb001204e41d383510a9609a42b4815f02d2224c6e381b8811b02f405d82eb001204e41a880c1011a0c242a58569113a2164b9c8893216a1fdc44883a704d2058c9db80e901ce0904af180d5016e032406e8d7d0eb6492435a815081bb0e9c1348163276e039c3ae80e120390236175800906a204e405d80bd01820e9c2a582690ad205a444e88592e7234740468d1a818302ec00480c1075a0b74175813906a2152cb7285691122224ca82819929462e12060c0bd01760bac0048139074e0d44b72826902d206645a2808d168d02f6175800902720e9c06d80bd04ca02f406080bb05d6002409c83a706a2152c2b496f51126528c61b40c181760bac0048351282a0eb416e88910182224a05ec0bb05d6002409c8351017a0e9c2a582690ad205a444e8c272852306a05ec2eb00120d4409c8199017902ee175800906a203c4175800906a2152c2b488930fee22448568139074e09a40b480dd01b602ec3cb85cd0286427c6198ac907d102ee27d8c231bc202ea06ec7a501b70bac00483510a9615a444e885911261fdc09c83a704d2058c44893b701d2039c06e814f01b6135c0bc9739016f578c05b97572eee29241b94179874e0bacaf180b7031606344c9837281bb0664175800906a2152c2b488930fee04e41d396e501b6053c26b94331616240c06e414f85d6036c0d9829d001204e41d384d706a2152c27d93b70ad209a40738891112622740b490ad0fee21640bc97390b025ddc064814e82f3036c0de829d02f106ce0cc81b281c31c240a840db81b60bac00480f106a1036e17580db00120d4427d817905ba04e41d3826902c6057c9db80e901ce152c0cc80e1076a0cd437b81d52dea30d20eac54b2dea505444b87cb11261fdc4488979186630b40e5c87d0a96130c28184ad091608ec3dc87c310c217fc2fe8585080a1ac41f1861a81c30e9cb7a80e082f30bac004835102720e9c2a584fb03325bd409740db837a0bac00483510a9604e41d3817905ba072c0ea941504d2224c44e815f0fee2164bab97390286080406d41d592d2531a0e5d4152dca224c5808b0926e22c2a0bcc3a7017a152c27d96f702f20abc26341bd8ac606840d9c1bd03660bac0048139074e0d4427d941504d2224c0af87f71b0222e43cd97570bea050c90e931c837b0bac0048139074e0d442a596e516120d9c586879b2dea2bf20d9c2eb00120d4409c80f1017905e61ab8b4281e3279ca0a40bd874e5b94134816915f5004e0de94148013002400980bd2a8e03c40d980ed048605e416f96be81e30afc0ac86e1153203c40f482ab06da5afa0d9c09f2761056e47088eb215a1f340ad40ef908e200a05ec00905d603bc0ff81b303960a740ea84d7050a02f20eac387073a153c175815909ae0754a5686af04221dcc10582a111c10846a0a8c5283ab0e1c4488893113a42b43fb8859213a094c1e28c65069e2e520e5c1b305d6002426b8285017a06cc1758009002607541c3839d01de03f426b82850396084484e820b04a70e742a780b71e5907560ff8009002606640ac85630a8a1b9caf487b1076e13d427985c50a5a132c0ea87952ba219820d9c009002606640d9829d07b506ce0ff8013033204bc15881b32922094a158c5630026066400487b12bd21b9c2a281ff01de056427a84f324c614e426584412de622dc8ff414f832a064c02e8137029e1fa43da89fb02d228c2150c0b71321082e0ac87ff11da082cab041cb8a9e0e741088195213a309c4c98b950686058491685ef2ea5056e0c980b7a15a1d6c0ca8e13016d03be0048013033205642b1809f03fe056c07682a101de0e74ad983b9109d03be1ce821101dd03b615f82dd03ce0a8c78281cb004603b41278d208543153c09781b30306057c129888f11c242b40c983a3282a344a129d4151acd06ce4488893036642b485a81cd10b6094668b94551ac507366b381691a35056e15f819902b21b9caf4942502b6550c54c87b106da0b8416f81cd03aa2b2c16b8950842342b442794f318ca26f461341ff80260664004859107b506ce2a78891112642b485a909d03260e8c1cb40138ac600240099547034255140e681590dc22a640ad83af2d7e0b8416f81b283d712bc58640138026153c2b440138ac64f644f38012837342d43fb84c7270e216c5a0401391261fdc44890ad002606e42a78563042207ac55e87aa83d706e444987f70422198c44890ad002600240f581ff002e5154613920315f5084661b920315f907fe0ac838103fe0844aa183032eb2073417081d50c81084637486d5130107fe23b86d5153107ae2b187aa8373158c0dc87a5034106e600486e702b2004c0ad94252a862a641b682e105be07340d9c1e5036255720a3c1f71a39))) (q (ReplayFast.packedGroup 6 0xe342a789af190e0e74520834b10a213e491693db0fee2772005c36b00c24ca400540c999b226f4666400b83320dac03080c907260bac04c800b074e09a40af81692e1e35cc68c8531076a4a1c1638d788727153c064836b00c25c3c6488d7319b60e9c2598de50ad615846ad8891112642b40c9815f0ab635e40df8d1928aa35940e7c9a7239903262b180c905d6026400587b3282a225c3e5886b06d601840fb83a704d2057cb8783190966180c0e789fb2afe190caf48d11159e0efc21941cf876a0b749438729039e1624a7c86231d650c6618c8d168193158c3d9836b072e153c2b48897112a21ac3e587c92e1e0e4c16d8cd9198a03241d384b30c06217c56a93b702be1abc06f957f0c861df4293854519a60f8c219840109023d6a1c9c3972e1e153c2b488950f92225c3e5886b11261fdc448836b01fa036c4b1977f006a05141e084b30c060ef41d393b704d202a4074839306822b543a586af0d661af438283d7145a08ec4dd43d78a8a1df4321957e872702a40a2803513f6251c006823b07250ef64d48c7507460ef442f43c181b6153c2b488950f92323c68b8d59074e07dc1a082691ac615840af84c9239a29d41b0439780c20dac2a785691126225c43b886b0f965c3c1cb82db19b2274c1d384b30c0609a40df815f19a655fc1f18643086610041df8cd51b22120426085272c8e13721dfc3a7276e039c07482690a9e15a444b87cb11261fdc44881630a02072a1cbc54f0ad222543e488970f9621ac44987f711220c2403080db12c65dfc01a8145037e35646448a2d09660e9c05f823b055609a40748947001a0e4e132968e870313ec0b5437b895a075a159c54d05650dceb098cda86d706641ad43618a8a13cc35584ee86bf0d2c2a7848286b7158c3d84357952e2aca038c0cf00e10c5e26889ca81af1c64095867b0d020c5c30980d686a30e0cbd642bf857e074a18cc3b5058e4a1a02acdc708ce05c418c80b500a906fe55481be858f0b1c09681ce865f1dfc21c431ba5260c6a078c4fb147900ee01d80f0862312c43b842df8aa24dd2150c39d054106a627d81a880170bac00542d3830a279215fc7130d95092e16d8c6e83c70bac1a8413985d604e2067c0cf049506ce39d87c6832f0edc41441518e36065a087c55d12f903c61ba884081830c24295406186b60afc03080090a9e078c44987f7021e480cb348c1680c30d6c03080c10f4a1e6c15f854f02a203c41d58009157618f49c58367036503c61ad82bf00c203043cd854f02a21e94004856b1122138c07881b38366303a078c54f0ad6224c3fb8891215205440048a9301e259a460a40f1961a5e0c58440c185be030415f8b010a9e00240788c0c83d3153c2b48891215a07a20f5c4af272506ce3b683ca82a307ac0a840c18a9e030416f82bf065e153c0308009182a304c57c8569097216ac4488893112e159416d87f710d6305c1888c19273a5e545498c0706ae303c9bb87ed170e0b4c0d94357a15a57ac20085010792303a197c2df065e0b5c2a78009182e045460942d389720b4a19dc4b927250b5e1c682d6865f1e9403042dfaed60b7c15f873716c50c463cd806085bf153c15f939900120b7c2a783d716610b7e1c882d7829a0af2165c2cb28290b4e0438607086d0b2eb32889282df05bc0ba82e8857f066403042bd8a9e177c2b442b3ace63cb2158cd5b07c6353a14fc6571401090e25689d92691051e0a38d6883c74d242b584af160d044e2af840b2d4a078a049c093022507fe2a58dec8377351c6a88cd1053e4cb2064ccd503ee3312030c1ff0192037c0dd80f50a9e01841d3819510061fdc12180c903fe06ec07a854f01be01841d383c08557153cbd4856b074e224c3fb825285430eac1d38c9484a70b6cb098c8883ff0e1c06480df2dcd05b60b682ca81e312bc07841bb801206ec57e8c091866153c09141bb8a9e4e641eb8b4e8193158c06481a0825f036c53340c9ae1e153c06481bb18650326064854f2e1e07fc00482530e6e25e46048bf9095a4d241c683a72f52224444980e901ce42b43fb8193031a062c0658143028a251c00287d312f20e9c25697a901ce03a400687f10a9e4d2444987f7001230244658c370f2e5c0c44890ad0326151444a87c9112e1f2c435823b01fa04bc184816b04ca2c5c04580a1097a3c4a132d57f0c0611d421985010806253c3a242538e6e2fe45648c3881f3142c07c916a8193153cb87856911261fdc0648243a86630ca064c0c90a9e15a444a87c911261fdcb8781ff00121cdc60484ad11965dfc61b81430a8a1e5cb81812f23fe29f437b8253171504be0048c090a9e15a444a87c911261fdc09792710992157c1a0885f09e6057c12142538c0a0d343a5424394ea1452064c54f0ad2224c3fb8891215a0a14b8780fd00120fa4af593e5019225e44f68c088193224485695eb11261fdc1c897572eee032409b90ad0eba0eac709845284231514279420b805e13ca100ccd119aa110c66f41ff8402153c2b488930fee07fca198c2c83ff08042a7856911261fdc004943303fd08062a782110402378462396130fea1fdc8568893213a50544ce815f189e1f8461e4201842203f41b182012df2082c6504201840208461c380090ace24f4609420b94ee0e1c1ce854f050a5d7c4278851215a1fdc84e81950316) (q (ReplayFast.packedGroup 6 0x1fdc6f181a903120a9c121814307c201ca013c0610016006c15d80f52652033cb87854f06e60b242b581bf1122224c88e90ad09c643acb80401bae1e153c00580bb0142024c01380ef0226006c9a481308037018400580bb00e25c3c0508093004e03bc00d81131122224c85687f72e02094c1ca83a701b5006e2b084bd019e028438c83290256015406b867b0d02006c0b894b900461c8c14d8a0907e5006e19b88fd003607f2077c2a11afa0e5406d409380e202ec25e8061019e002cb87854f0f2e009c6bb84ad26920aac44980df0fee045c54d81470db6173416e94cb016a53dc1ff8092804f01c405d970f0a9e03bc2b48891112642a43f687f726ba094c339802681df01c405d84bd00160284b87806101ae588407787f51122094c5648131a82a358a077d0ad215224449f28d8f26b9035e16281f080e3002c05d970f0a9e018426b8505026201c40df80d7037615ac0ea839501de153c71581a88377224444990ad216a5c04ac381a9839e054ea2a8d1680e31e5c03841318ac61dfc030800b01761ebc038c4bd019e02848a586590632055c0a9817d00e2103c24e832308a902eeb87854f06be02ec09884fb03c60dcc2b58893216a07a4ac38d5d1bca3372098d70f06e6153cb87835f01760dac856856b11261fdc12983a7032604c40e6853104a104c605d813106be0184067970f0a9e002c0d485311aba35f46f2856100aa33720d4c06100165c3c2a780cf1aee0b1c2b0805519b102ee098835f2e1e153c00587971abe35dc6a9876f07c6379451c8cdf112606a436d8877028e08f405d413186be5c3c09881d309f6078c1b084a5094e06ea1b0c4fb03c6153c2b588930fee094c1ef81e9858e33620e9c1312e1e153c0f484a506d642b4af58361039a129c423977d1a9104c61d5835f2e1e153c005806106e615ac155940f11a607a444880df0dee19a42ae83c9286242b49bf8151082e133c285813103a50dce25684a71a9907a61af970f0a9e03f42b58891112642b485487f72bd6094c0f48373004f009c6b143738a9e15ac44890ad2bd60eaca0780612e1e244413888f1063635646a68d6307c6140482f435fae1e153c00580fd06be0dcc256856b112642d41bd83931bba561c6be8d1b1bd62eb21c9c0fd2e1e002c1b984ad06f6153c2b58891215a0d7c54b85311ace0e4ca2a8d1a8727002c2a7856b112e1f2cb878c9319ba35446be83a7071a158409580db0cd2027c2628bce86f7153c2b58891215a138c0f495ea86e703f4005970f06be2a5c2a78d751a9a3364253856b11261fdc85a930b28fe492456981430d5e13d48918fcc86d722442b5800708c50d861d590ad215224440ca935d11e234ca1afca970a9e1e5c8a586d9153e0d84150852d0a6a0d7c256856b2f52224444980df215a1fdc07c819302be07a466f977f028613d49e7818283d3153c2b588930fee2244854936105b626a4645977f12c6058c0a481e886bf35dc6b194152b12224468b938d11e2244211ec1432639035e2b080d683e307c411e90f9038e0ffa18cd14b0db2151427a84f307e2133403880f88593092416486d90a8a452c058817d06c22f9c20c86852dc10b2636c80b109e90b1e6ba892f1ab1002e0cc800a840f333c1bd8ccc837f35f408a8d7680170184005932906b501366838cd90d8e3332005c1990a9e01341638d7309320b1c02683191af635cc10383a7001612f42a78061269212b444888932f5242b43fb80df032623740af87e11aca515468c81bf05920dcc6ad4319809a0b1c6b98ac9040d0b1e1af8207809a32e46f08199192101360cc804d05b60e9c2a7836b001601842b1820703c607dca0a93b704d2225c06f815f0f960b1c16296f50f6612f446e806106320b245db84ad21c24be4334864308510b1e10381e3009a0b6c1d3826902c6057c9db80e701d2037c0fb800b097a0dac050856302661ecc0f1941511261fdc05c954d01be237444b87cb10de224416d806106320b1c16489fb1a2212b411d81cb09161bec38187c107ce0e82164c3b50c8d0b1e0df95e909a6558c5db8dcb2e45081e00584bd009a0b6c1b580a100c20b1c16282c906be33545d5953304da4994103435f874e002c050838707865d4c427814307710b261d3854f00c207dca0a82af276e09a4b7a8cc51122224c44b8cdd01d2039c0b189d319b206fc3fb87cb19a612b411d81cb091617f42ff86fb13750b1e1d3800b058e0b2466a93b7102a09a2163c3a7001612f40509415276e224c06f87f7026602e4aa68cd9095a40920eac4ad1ae901361b5800b009a0e9c1c680a101b70af4ad582688133153c25693492f52224c06f87f703aa04ca026c04d0332036a026c54f071a03f41ce834b009a13e404c922d01be02a40af805d2ea61f840758149028a26cc52e40db81b601846448505191607dc4ad8c75037e324a0ffc2f30439073e6ac85051ac502661c681fe801701841b59329001501362a7839d0099002e00580991b1612b46eb81991a9d0266005809903325c3c6a685311aa102660cc800b06d601840e782db074e5c3c5128d4d19a202640fb9415276e09a468788911126225c07480e702be058c1da81bf0fee1f2c9438d470dee072a0e7c00b06d6018407e80db058e0d7c6a68d470ac206fc2568d0f10be07dc0af81cf1a910d7e1d3835e858f) (ReplayFast.packedGroup 6 0x341c0018d0d288e306405d887b19bd000e009801500e2505444b87cb11261fdc44890ad0a96001c030824900062cdc68384b927c2544c1ac8cdf075e0ae473280eb28c21e944a980df1a16033c8a68bb50cd2438200ac00b002a01cc003806100e20924a0a889101e25aec0389415112242a407892cb11261fdc05e930b006659a459c40bd80e2505407888930fee59a405e40f180e2505444890ad00c2004c07880bb28aa3512078c071282a224c3fb889d10b20e349f0801302f22d5205dc0070c2e0ae441b941480e744dc00383b3002a0184038824905720e34a0a88930fee43ac159801327c22e1200ac01501e20054039876d00e215342b48891113a42a442c92cb02262ce2039c007002a01cc03080710492505444987f712c602e408a8061000e01c4a0a88930fee5dfc0a1889104920ecc2a280bb0db2452c36b865909e6068c2658757139217acb2540bb80260d6a013c1f50db229b48a540158176004c038854b282a224c44e87f710b200543d29669004d0056009801519ce544c5a340bb800e01840388249282a224c3fb8963017202ec08ac2b917a639945b5865910ba00a40fa868512a902ee038941511261fdcb3480ba819f0ecc0c892d92cfd01ce039854d0ad2227442c80cf02270e0cac640cf80e615342b488930fee033c078c00700c20924049c54d0ad25aec448407380e2024c03940eb802612bcbcb8cce81b7562459c40bb80262d54519835080e3002c03840158026002c00a8b5480e7004c1658b68802b004c005972b03d6258a003c00b000e04e4b728015000e078c0098b7f2b122d0416e892d02720e9c1b381132d7e2d8ca0a84c31126407469393b704d221dc384870b0cea03a4073816307ce13744b784de802b001c09c85ab02722b2400a81e30a9e004c0398115170901ce009829d168e28ccbcb401582722b240098b69002600542988b84802b004c51981e302720e9c1348169168e058c0af93b701ce03a4a0a88970f96224c3fb88911286375c07888b90dee072c3d28112800f001cb7280150eda0b6a00ac2db0a9e004c0918cbc800f153c039800705b6232c58e400781760f2c03983a701b6153c07595890eb62b245988b41071e0eb400a800681d7004c59b88cb16fd036e13a80f080e702ec1e5854f002601cc5918909163a22ec3ae83ab26925ea4a0788d311221c24385866b215a57ac0b3816309fe09dc22e80eb0fbe1ee449f864b07d6032c121407380e6036c08981270f4a03c2093c54f024e2b245108b30824f004c59b8a330869044e0098b8315922dea039c0bb0796004c0398b2311762a4a039c07300c1036e0098b8515922df2039c3a701760f2c0fb8013282a0d9c9db82691122224c44b8895166e250c5198b7f168e037c07480e704761fdc43587cb0f920e3415e818d05ae251c05c8b6904ca05b45af807301b503c60098acc81df1a1c1db952881bb0adc5d040d784920ad488885f5289614f446740d18cde0ab416e92131e0a374a067d6690141004e0058013226d02ee00180608143298c5a5409989fa209a049c7592829004e005801300c2000c01dc2b90f3e47fc34389551cca00ec52140718c2e0182009c79b00c201c4049800b0006207c00982db12b6002c3cf8b1e8127024c038800b00c2000c009881e812701c403080930016018400183950016375440f40938016000c40f83a701320abc04940998016256c049c79f16f501c600580610006207c2a5807105b62c840918cba80e301c42d5800b00e2024c3cf8b808127002c0308093166a0e9c49d8003103e0ec4a0a81f71122224c44b8b45276e09a43fb87cb05ba037c07380e902be058c19a83310dee02640ac81cb16cd026616e856105fe56c40e281ad24fe16b409640938f3e0e341d3800b1276000c40f812f17022d9ca0a81f71122224c44b8895168a4edc13482bd0fee21ac3e587c902da037c07380e902be050c4b18947017212b411d826516ba060c039c9ad0b3d01c600596e516f901562f58336805b104c5c140279706297c5a3401b81e235ec3838d1c802b42b48548523032a0a2c9ae400b8332018400d93290ac61ebc030801b057603d499480cf04925c3c2a780150016107405084bd026602e40688055028e0eac2b493051122009c334802d054901563f595d4804f153c44888930fee258c66281f70401002e030801b002a03d4994802704920a14b87854f01fa0dcc18d856b11261fdc02a800b1aa6357c5288d1d07c6122c42f81611ee61ef483081271e8d002e00586db00c2006c2a7856b112242a485682bb04920eaca0781d71bc61bdc11c40558a9e5c3c030800b00360aec1b9856b11261fdc44890ad002a4ca40138249050a03f454d83ab281e234c0eb86f70cd20db402a8de5198a07dc66a815126fe0f2420b82be80ab224c3fb8891215a28b466989632efe05140658452804f018400d82bb2e1e153c26b932901ea009c05084bd026602e402a876b072a4fe40df87f5169a42b488e81a880ab018400d93290ac61ebc030801b01ea009c05082bb097a04cc00593292e1e00548a582792a8a01546bb8cdf1a3a0e8c04c405580c2006c00a80270016135cb87854f00aa4d2406e9589039d0156b87802709ae018400d801501ea028415d84bd0266002c8a586430db202e4124854f1122224c85690a92ce6))))) (q (q (q (ReplayFast.packedGroup 6 0x6ce30281b287270b0c0f4802501510dee636892303a90de6a48822e86e70294a78841709350c568a497a107f10c16141830504f506561ca83150329007e50f801e86db1a4c239869686d70e0c00341958aaa1d740ca4367884a3c6a10acfd5042a3c547794365886216d2199c1ad06650d8634d86c886bf150c4d543158aaa514215ed04b20a611c47a2428ba4d257e41fc416580f23b8c5e640ab869e0e7c9b640a9857a067405482bd169e0e0c0558b7f0aaa0a2c5bd834b217a13e44958de90796057c37b894d16c502ae15e8b4f073a02a40558b7b128a1e645be40ab8f3a0af2054c16501562dfc1d5828b16f6001c49686c716820c54577834f078a24ac42786f70dfe42b485483cb27ca48b44d089f5006a02a467b8b1c862b0c54583800701562dfc1458b7b0d8e2d041c388d10286554a18ac0ab16fe0eac9d940ab857a1e64055428b857a1e8c055c0ab16f9097637093ac82cb2d3c0ce82bc81570af40558b7f0f3a2dec3d08b4f1ba20e741ca892d11360f0c5b1884f10a2099c85687f707965184079c55301e502ae1ca876b057a24b41d580ab0f522d3c1b08b632cc6001c1e189c5109e21441af90ad21521fdc5a095eb27ca4d749fc947f02c2059418a825d015218bc01a828b13710d865a783ab0aaa0af42a083950eb60f0c4e288510fee26349fc84c114e502ae3bf8b7d072a0af43d68b7b06c22d8c02683cb122637c4ac486af01565e1c5a04361872a598c969800711c242d485482c126262d02197c32f04a60aec3d281ca865f0cbc6b987a31ae90cbe3d487a71b85006e197801b1ad10656326819486bf528c428430185ba0c0498e4131897604c21adc6f70dfe005c0ba95e086b30a9c19f823c86a30ab4909433b89620f1a194c8712af90c8e1e78e64863f000417f4015801600540eb932f053506561ca95870c7650044708035215a384c0c983ef03290b8617090ce8633112c02283fc800f02ac003400380061a9a189c0030c510b6e001837885af000cb5042d380065a7a165c0031a5d0b260018926858f000c59f42c580062c6a15fc00319690af60018b728577000c6dc42b5800636f2159c00318f90abe0018cca8557000c68f42a7800634e2152c0031a750a860018d3c8537000c5b042798006355a13bc0031b3509d60018da684d3000c6d642658006352a129c0031ad509460018c108487000c597423d800633f211cc00319fd08de0018d00845f000c582420780063082100c00318ad07f60018bae83ef000c5cf41f180062fb20f5c00317dd07a60018aec83c7000c5eb41d780062dd20eac00316ed074e0018cb083a3000c65941cf800636520e6c0031a6d072e0018db6838f000c6c341bf800636ea0ddc0031b8106a60018dbe8347000c5bc4191800632da0bcc00318b905ce0018d8882e3000c6c2415180062d5a0a3c00319c504e60018c988193000c61d40ab8006067467d4093812642ea026c3ab0aaa099c4798803284e064c37b8b6e800f000c67d8cd9000e340c3d1879d1a0a341c0558b310b1a27a43f940078156000c66c8cfb009a341c3cc8d0507122cc41ce90a3182604e45d880c901ea31c4003889b19e6339467640c9800633641ce8cfb199a03246fe834510a233cc86c826719d904e61ce8138809b1cec3bf800319f6066c66c8d07075615546818b31070e013453290a318e2304cb408bb102730d3caa7413382b21b9c27941318aaa246207ac0f50b720a8c0d840f5acfe03d415b81e7038e0a0c91d85bb013608da097c6670d59044605681112cb103d615b967f0b72079c12480f5015a5834b3b91892cb213640e3923b0b7608da096c0030af235ba095c01908c20fd2093c5bb2475048e001819b1add045683092931e99044e3b387690051041eb03920281e317049e240eb80de106a067c003019d03860018cb11b7654bc6dc40cfa89232d205ec5c1045e189a05dc00319e25624665402180060082055c003033633ea050c00303360082049c07513fd01ee3c481730b2d01e603c86af11324254848407382ea2a92038c78d0e564d4a030c31f00c241f4216906680c310c4ba24033a0621d0c805402d8aa61d6c6ef4027873e257200ac0030f25002e001810680130f4c01640078aa62992001c0030016002400383d1226d004e3b182d301a1000e00580150026001c0308295000500560498013120e004c1ca80710a9600547158b308027009c03080070572004c0198249075e12bc0eb403380e2005459a87a500f62cca009c0150026009c0308007057200cc6868b371cca01c42a580150026341c25c856b11261fdc9f08359112242b40038061057209241d794552f52081c06f885d0b725b5c4e48312804f005404980ab014201c42a58033002a12bc2b588912152009c96580728157024c038854b002a2c9c598839f0ba5024e038854b002a004c59b8d070676024a050cd0501c23372013c07100c2001c1d990a904920054a13978310f6592c37b802719b5024e0098b372a26337a019c003000e01841248093000615342b48071002a00cc595887b19a501ce6628b2501c23332019c8930006130c9d387f7112242a48568015000e0a149f295eb26ba509c02e80ab02c617643198709006621ec48781d08067000c2a680150142274c66c80c509160f9c12186a506c9000e00a8013166e) (q (ReplayFast.packedGroup 6 0x5644189407d801a1cec3d883af0f560e3452f82f72d7a09a413b8545004a453433f868501a61df43218e65018a4f84258844706521fea012c00d02f2030c1d04015836a086a006c1a1039a0094163800d058a0f3c0478243002a0f2c56881cd004a0b1c00682c5079e023c12180150796075c12180e103464ddc0f48605069a1eacb5c87f52c260a6c264807d03d2022c121408f801a0f3c1628025058e073416e8301075a075c04782ad06a256c473291eb012a14ec19981f501e2450a04ac3d105ba068c3d583d5024a07a414995df03ea3bb200ac55303ae038400a81a326ee5e0c37f81e911ea0d3430281ae811706dc117401583ae03843cd81d50d72437c47088e7215a1f240cb81e92a4a0f7a006c025058e07340eb82c9074e0034121838d01c200543cd81d50eb6598c35c90df0536534447088e711d605b46728149028a42b443487c90f9a0f2c9fc855328a651840b380df01ce022c0a886032a6e0d340e1874509fe140446484368117075447587cd27f202e411980cd0b3e26b41174015839a075c006824301c2009416481a30aaa4c9433988f311ea4b6c3f787f710461f2407480e702be005437f8163012a050c0a487b50fa604640a8808b0306028c0f4834d0c0a07fc1ef41198dfe21241788928812b155499288f30fee5dfa00ac38d059227840c5400d8152009416382dd050a07340eb8095001a1e6c0ea8561026a0a6c00a92d3028623a490994b7105a06d408c826311a208ba09ac1d5074e056426b82dd05d64c74ad886af0daa49242cd8d910796154c0ad400d804a0b1c04a81cd0592068c3d5867305824b6c3f787f701d2039c006829d053500361d682dd02be0cc419a85f50316050c0a58137263a003490e87f10701025616e83ad06ba0e540ea879b0346155433987ef02be0cc419a81dd0dee073a012c1cd03ae0c2409d80a9012a07543cd81a305b6155401293250ce64b740f488f311ea1fbc3fb883f026a090c0b08391045e0e4c3c7416182be4c9447a87c911e61fdc01281e9031606340a180b92962074c0a8822f0c0625c4185874a826b0e8c1c682d5068204d41434095839a04ec142830903ae1d6c3b583950f560ec40b0824314be0bdc1a086b921be0f2c14d88e111ce23ac2af84c9258a20e43e68095047e09049a293f9045e06d405c81b304f5058605481610ffe23b4ac34161839a02a43b587ab072a04ec14283a30612075c9fc947f0172050c0b0829b1a4a4b4c1e588e911da20b410081e9110a0d1c0ef81aa84030e543ad820082c351fc0a193f9017202a43b587ab072a1d6c1d1958711c2239c47488ed215a208c416945507960584100c1d3045e0904131884b036a559a0e9c2c306f506ae7af8fe082c3157c1d882850612075c0f48885068e18140ef821b036a0c1c7f886e91dbd04ee05482c5061207340eb816103aa1eac0d581e9068e074c0a1813b04864d2c32f822e8277075c0f4860503aa0f3c16283d1045e193c807900d0cca04ea0e9c1d5058a075c31d94d10c9e1ae411783d1048506ae0e6816103aa0e543ad82c50746075c0d5824305aa0d0435c90df11c2239c475871110721f3417a93f9036a02e412c8a11045d06ae0ea82c507a20de20b0c2c5075e0f3c18481d705921e6c0d182db2b125af4a1392dd0796090c47988f90b220f443fb8809053608bcaf5839102c2062c0d5818c8367038416181e903be06ca0e7c3a9046a1e1a0e6c1a1048e068c1d587a503aa065405441cb8396067400141cb9a1228a41c48003073a0f0c42887f7033606340628b32837f001c1378dc30d823672097c1750e4a0b948e6812e81c30d9c07083cf037d03860708367037f0f9c0e682530732073a070c3eb01c21e6c15d83950eb60f9c0e6879f0396002c00382d521be1ae447388eb11da20e43e69345036a0e8c9c393f91096080405c823f04f503860df80e104ea0f9cac481cc81c3008407041cf8016517400340e181c206fc05483e7039a0e9414a835d03a6094c1e1800b109e001c27195e71bd2073a0e9c35d0152074c1f381cd079e0ebcadc42958aaa02a40e983e7039a0e943ae836b04a6002c00382d51a620e3419782952a6208021b5c3e7039a0e943ae800b000e0b541c188e319cd0386070802101ca02a2070c1bf0aaa0384129802101522994005836a87df028405443eb833202a2070c1bf07760fac0cc80a9050a03821f5c3e7039a1dacad4832e87cf0f9c1f4c02103410f9e0cc80a907ce001c1f481cb07d603941f781bf29024b7440186f70dfe1fdc00b96132c32073a1f7c0a907d60fa40e583e7000e1e6c15d90df2cc623840e790ad19ca531c13a43eb87d2072c1f3800707d606fc3cd961105750fae1e781d307ce001cb5c89d687d30eec39d879f065e06fca9781d3079e5ae414a87f5270e08021f3c00b06cf008405443659d6e0d941b38f1084df1ae435f8d9e836f06dc13743df8c0a0d343a343db871e1dd21ebd03b0d1a40f21e9c54300410a660db8298878f0f1c326978c878f2e4432b8bf2809f252c5d4804f27590f16a248d5087830fdc89388a2877f150493643bd9a9e0ee69b78d52828f051c0b886b9038d043e3b2853508be165c08743a1a8661fec3e5887101fa12c432888c30d2a11ea144c2d5071a59a406287f50ff60a243f29405037d0e5e0f789c909b1) (ReplayFast.packedGroup 6 0x1fdc03e40ed8f3203a2073c0ed01cd03c61e1884f0eb6384c6e888510fee42b4079952c81db0e749d9969d004e03a4076819b16bd03b60748799070e0c940768b5d26523102076c0ed123e4ca461e40eda16a51ac0544027a9f603b401380a881df43340394027873e545c01380ed01d2247c5ae87a3019e0d3c00f402781da0e7c013951715d1031e9d6841501a5009e013839f0b9e03b41cf951716b9009e07487a3019e03b42aa80c700e6009c27680e6804f5a0401340c78d8e033a013c555073e0ecc1ea81e7004e031c42790ad2152592c0c9942706ea55b2013c0ed07760d2c0138c0a81db066c074c0a12d3a0542063cdf32ca60e1460540c1829a50c42608a0a816f031c3bf80cf016e01cc3809589284e020c47c855709922024af5815f129a144c31685f32c8a013a05bc0cf018e02dc068884f018203a4b298b492b0a3532074c0d1109e1fd40748aff16522d241ee8ae92e0a2342074c0e525ba1bdc37f808302ea2532060c0c1190e039eb4e8b14818302dc01e83b301ce0304b4e8cd1017630aa060c30915fe030459440e7819e031c068884f01ce594c5a440e7818e033c4eb80d18aaa0eac85690a92bd61e0cbc1815f0dee253404140c7816e1dfc06480030f6102de2aa80cf2df623cc4018851016e039c18981510716594ca6c80c704ca04e41e783af01a215140749377261a01ca074c31305d6095c0f1934301b2295a068c55502a2536409c80c706260bac06780d1028e4c4c47388e91bc601cc41c882d03ce09840f140e7804202deb7d8851100623cc06780e72bd6057c2aa83ab2f061e0c37b8701129a01cc0cf8d4914825ce405b8ce1192e03b45ea40e7adf6200caf5815f11e615541d580cf2f061e0c37b894d103e1e9c04140d1838e0c4c32b83da819f03440678b5a81a30344b4e8d4e81a306740b840cf833605c2060c073076600f405dd4d701a102c60588d5302e6066cb4e8b5e816306740b94095833a066c5a4408f818a4fca045c58d0fe501f69f08b5d0b9e02a2039c0731a1e06741554073873a0aaca8b819b167501c61fd97bf07f100ee1db933c800706647af8199007601cc012807d001a000c1d780708007066401d8073001a038400182a12b0a0aca001c0030332003403e803b00e6009404580e10f4a033c0018199001a01f401d807301c2077c10180e52b0a532419f82368117080c1ac82a72c160742039c03b000601f40cc800d0f3e1e6c0708f5f0116023c04a80e900e603841018605201a4b04b0f95a512ca0a9204ac1d1057e0254159408f8406023a045c2030116092c047c24901dd022e157879f047a03940604073869a0d6201dc07d0332022c3cd803b01c201cc00680e1017608e201dc08b0d0e364401d408b875a000c101807d033200347af808f0492022c11b80b103761e940d480e11cca0d343028a790fc6403406f96290cb62b5a058c07d011e06647af83ad001a1dac058408b80fa023c0cc800d00063d7c07387a501c20eb404540e7801a038412483ad2ce61fd47bd81f50f56399442e89c9090e2f4c8a680b90cd2258c11e84b10f6d023e0cc800300fa003407080f12b0a092c1c6808f0cd2039c09c80870675039e0cc800d2b0a01f4125810d0f4a59a43f181d10fea037c1ad9558811f0384ac2824b011e4d72001c00301ce07ac03e8199001a03dcac280e081ef07f41e781f7075e59d2073c0f701ce066400683cd00fa0384ac2800d021a1e941618e65049607441d59669004a1fd413890a91222541442e935d25fa07b40f782e3072e19a400b89c9142e1f5c13e410d821a0afca2480e0821b520440187f7240659a411c40f781ce03c603e8199001a08dc0c880c52cd21fec3f2892501c1039e161824901ce3e7c15181e70fa206c2073c199001a0f34161807d004a01c603887a501630384045c249289206eca91823880e306a415396710479000e03e819907621e6c00182b90492284c01d91ff06462b443908a4305d205bcb3b807116d6151c087810c80e3092415c8765142647fc19180f7090e01c414b8a4309ea51c409f97a3062e02c2001c0e10f3606640068003017603840cc8073a8920032001c08b0f360ec43cf807d033200340fe82390496039416183a701ce5184a6c80170a9233940398d91025e4d7c333800303da19ec0e083751ede46545b540e7872a1d6c40187f7216a5a240c68775039202e4321827f047e09340d6828e811703843cd879f00fa066404582c301c2003407394490549039e070800d01ce512411c40e781c2003407380e9a8920ad2073c00d012a02ee15f80e50fc5025635c838f0eb60d0416a90df11c2239c47588390f9a0bd44b181b5017209ec11f83a30e21022e006944903e101f60cc800b80160032012c73b001a009415080e12b0a1ec415983cf075e01f4165800b055e0e3406293e107421fd45f0820680fb002c157808f2f050096045800d2b5202540708191001a002c11b82f704ee297c134838d0e761eac3d883cf004a01f4191844708b2121c06293e1096236d204ad5a9001608dc1a0828881170b5c006800b01ca022c12581910aaa1c043c1808facde23ca045c00d0e7603843d883cf01be0b5c005807d046e155438080bb0f0623cc47b88f90fee1f2c40495eb02be022ca19825081170ebc06f800b0492453454386691386))) (q (ReplayFast.packedGroup 6 0x25cc57940f18c5600c487840aba612018202cc13b1bb1002e16e803d00b20a2c300855702ea4f0c98e92132b62066c2bc97c11ece0cdc1b8872500524a3c021800b08be0dcc286822b03a90166005855702ea056426484f325de4f0c46c9258809b0eac0ca402d801a2c2401683cb03762bf41c3804d16020164586879916164b4cb3188ed15f22164a9e89bd15f501662aa86c713de2bec57c805915ee1b1405440598aaa0f544fa8adf0dee02aa026cb09005a0f2c0dd8afd001a0e1c0788b0d009a164402c8af8809b2c2401683cb03762bf4006838701e22c340268b0a81e300343cc8ce516162bec1338dfa80b30704b29402d805a06ec57e402d9612016458596dd073a00b40784059961200343cc8b0d0dfe0e1c02c411f83ca5682077d01b206207540b0848920490226044806080b315441cf8a7a80a70bcc10d40478c5649ac018c0ef0af207f407785bd0b761e640fb85c10b7e187c30e8047006241fc05082f88063187430f85bd0b7616fc2e081f703fa03bc023879900a600c41188aa100b229ac8164059806208c408f8da48063028430f85bd0b7e07dc84185c11faa080c82780530c3a16ec0fe80ef008e1e843cc8a6b060e502411381b71e1a05ec02c803080a7187430f85bd0b7616fc2e081f703fa03bc0238fd504062ea42a084f509de413c841801d064245ac90d88e51e26014c01840478f421e6407e9061036e2ea427a801d008e0c848fd8019039106de841904f1d5608440df8073036e35646ce83451a5508467ea904f21060bbc83f8eab0c9a01cc6ae88d719de0d140db8d2c840f5124b4e8d5c81df07f430f8021001a081c0d0879b01dd081e01081fd04aa187400187b283fb07f40ce820703ee16ec30e87b10af241fa103c1fd0af218740fe82fd0b7e07f40fb835f0336036483084751e9907f60fb861f0c3a1ec4010800d03fa000c06c8201818a3d320ffc00d0006036456240318062204c946405980b2015c7d0414ba0c23c4c0a5906e83af075c80f41fd804212fa0fbc1f70c3e05c41f741f78c3e032209dceab02763aca0fac57900c107c678e815120e907be6b986511869030622884eb0161025615e80c1012907ae7aa908b08e641f2013cf1314c23c72005c0270336149c0ba8525004e145438f8541062a002c16e819d0aea07ac030859d03de033ca1192f1059907be013854102ea15d418a81eb203640940b38f0083db44cca1c41eb804e002c2a081750a4e149428a871f05ba0604a5b41e98e3e28720f3c1390e95078e2bc80b083af3c040a5901a83ab40c480d8147203d074e2e2865d042208220e8c557215a12d49f241cf8b2642120e6c2ed1f2901a603480b0839315640e391c32141071e691917083871aa439741c181a2213a0ddc19d001906dea4e8f0a805b0e24968802d098623ac40e87cd08d64fe205dc3b3017506d606481390d3106ce00287d327cd06be064813920f906b6350831c824b1afc35b8b27024a048a0d5c187030a167a0d4c9c9287905e60bc813915e1068e0228070833f41e4841813f20d506662a0821e832f10743054191883a183a0c6c41d080d0096219802482f3181c0124173885e0092043c087004902160428024810302040124171895600920b7c4b70049059e216802482c310ac012415b87ca00920a8c4270049053621280248297108c01241478842009209fc41f004904ee21880248273180c0124135818a048a099c5450265039e2a280e68247048c5a9412f8b7e0c62092c799004d0466005877c82270bac1a4410f8aa2368a086c11306a9041e3ce8021048d03de05082ce81e71c4c50140ef804a031407e80d90cc60b4c25f84ab1e9d03b605480e9a0560f5c815868f0d224102073c6d128d1018603084570049033e012862b00c103262548024818311cca7e400b87a6150c00540b781420032004c009079502c622a83650049025615e8f3f08de3d02039c3e30049009e050800a804b00940138095004e009403983c51a9901ce013802504ca01cc3cc8d5280fb190ca014073804a009c0648d51016201cc03e80b68163009c01287a304c901ce01280271a8e01f45a482650aaa02c46a4855701ce033c0398d510d6e00f49689663298623846688c2b215a42a4a189481259214e40778c8680e7009401380e7019e01f45a48d4d2b0a321c3bf80b11a920eac2aa8d4701824e1c54794ef1856050c0098073077a1e0c47a87c9048a03745e140c1804e009403e8b491a9a5614643877f04ca155c3fa87f9215250c41e48879284e142406083b913ea3342073c025004e099406487a31aa10326013802500fa2d24013802528923532058c025004e351c058807300fa2d2413280e702be032447988032902321c07480cf284e1bdc93b8cd10f4629fa074c8f32f05032601280271a8e02c4039807d16921fdc9c38a8f1856032406786ff25864b746a880e50026321a064c027004a1fdc54782dd01920992073c025004e351c058807304ca57ac40188050fee220454782df05ba033c064c7a326b23542058c025004e01f45a482651a4a033c3d181071aa1025604a826480fb009c012819b04c900960ce81990016000c03e8151062603841e79447038e1e943cd80cf02e60094ac2813926ee0a640f1407d80060322013c0e90336009c05880e7073603b41c383c310a2) (q (ReplayFast.packedGroup 6 0x95cb2c80a72cee028c0b8809b0406056c7ba80e301ca02ac7fe81a70bae078440c91210f7238ec7ea81c502ba3e4c09b857081570894812407d814605c483e407b892e00aa03ac0a302da01d40518171013e5964100407582e2118424f8111040100f62f48030801700f4aeb803d001600bc034807b00fa179cb2280f12a3a046403a407d80f60284017806902da145c288921502fe133c3d6811903f65684351807d254a5c2c060407d823e07ea03dc03d005e05b409e807d0a2e14440bf84cf0dd60c1c055862b24d201ea055c16d0a22133c90a811a80fb04f42f380f10c4a01d6051807508a101ee11681d680eb16747e7403d805e05540c0817b1496078a005c02f001600f40c08155149500f630081752bae52c4312402f899205b4017818102ae01d401e80fb015601840278a1b00f304ac0be4075844600be264806902ee07042e4802f07e201d421e8187038e179c0ba87eb00f6591203ac4c9005e102c0f4402f899207040bb816d014205a40348021007a03ec0d18199224607a402c804b2272124403a848f018e00bc3d691ff145e02b2034c1fd00f203f4050864300fa01a40d081fb008607fe8cc82b1123507f603c80a10c8601f40d0969d015201a406481fb233207f45b241fb81f600c429a890c80d301f40d08079014205b4205806903f6425c50d85130a2216ec330817f0bce54cc8bb863f28ee284471791ac83fb01cc48d41fb881601a40f4d76502fe02c207dc16d006203c407d4069899e14d403e81a100f205b420595a1212e07ec0bf8069014607a406741fb8816599c2c78d8c834305a4264817704464ada03ec07902da170c6ff81690992286c3bb866325621974910815927ee0ddcbba4079820e03cc03e81a101fa35f41ce951700f106861d5807d00f203cc07e8643026206a44279715034235d20d4d0a926ba19a40d4407d80fa01e20d0c86d0fea05bc06294ef2cd211f40a18cdd00e60684103407981e603f4050864300f202a20fcc03516e101e608381f9170a048c1c3801f2e2601e442795e7168907e61ca93dd11da2164b89804d16a907de26481c083eb420c847816120d507b68418f1f02ce41aa0f4c5bb0431078e01880f11559074605082d083974234840814d20ed07260398d58828f407c812813f203500ae015906120be0534833402b805641bc0a3907c805704fc0b09072800700ac00141a38346000a0e3d78f000506660cc80028383496400141bf8392000a0dbc1c7000506a60e88002818f031c00140d181a2000a0d0c25d0005067e6e2800280e301c4001404f809e000a0ced171000504c6098800283371b3400141879282000a0c2cba9000505de9d6800282db155c00141698a82000a09ec799000503f60ce800281f31e9c00140f38f46000a077c579000503b62bb800281c315cc00140dd8a86000a01dc03b0005036e06d8b54819f000c2058bbe816f12ec00140b583c6000a059c1a50b6e0d8494640318c5600c43114089891a45da001c0b721f60f3c87d800301fa03640fd407993d60082034c5c50411015613c80550f32357a02ac3ab0aaa09e43d18d5b00d2202447c8055284d01a613c80a116963564ac28c8900d2235445e87f50f46356c1d585432bd601e40098d1102d21c046aa813102de53bc0a180dd11162f1203cc0a1169659a4669406984f21e646af83ab0aaa42a4a1387a31ab60156bc187011aaa34444c5802080831da41be837f04b617e2015c4d114450086005800d804250aa005c17500d258ec005800d0aba05d4015871f0a2a14e429b939100d25e8c0f487a301e62f6c00785fb00820674010805500f244fc3e291e503d901e63ab8061044201e2005c00d00d2003c00880b5001501e63ab80892d82294a02ac175001a00ac3d180692f46198c00e4043819205c4054402b80d200ac0ba800d0bf601040ce802100f2026c0228043007e015406787ad061202cca1e81a91bfe0b9a059c2d101661ddc00e40cf82ea1cac55291ff04d902ce80590371f8a076c818407980d205d402a8078815b3b3c076405582ea015203cd7a300c101a60ba807925c6105c38f95392ad2011c0344079801a010403c82dd015a2f6c9e5800b051606040fa875503f102b6006817500aa02b40c0800a815b0b740068041051607d203cc00d0082008403c87a3015a02941fc80ce815b05d400680e100f21e8c02a8527008214dc29a855d027a134401184cf033a00840c180f9015a02cc1fc80ef02da09fc1cb8b9c82db471c115833705021cb44e440ef83620b3407740f9801a1e643d18535008215740ba9569093e14249bc833701f2380c94886cc80f3038429380410a6e14d42ae813d001a133c010817500f21e7490c8bdb0e3e060c8e380a524ae4de43ab88d90de6467c077943880f305d402a80410cce038429385370a6a157409e802107f205b4535819f0a1201e4534416d80c20104333802102ea05b43958aa502e201e4be08fd5210602440e5416d85fa0032070c175130a03840c3818500450386006855d02ea145438f8a23130a01042bb803d0a1a0fe4230802302ee060407881f4808300340ba816d0992261401e80410046061c23083be808300342a081750992055c02081828043066c006c02103420f3c01083e9001a03840b784bf03fd0156315803101e20154311413b873a) (ReplayFast.packedGroup 6 0x6048a180bd220649fc18483b3066a0c9c1ba82e500461c74ae480d904ae09f44e4807526663e2205ec17f014201fc07e8337101e2edc572807d177902ce07790248073028407e811b023200e408f81048073046427d921b030205fc7c284e9204a179c07880b30ea202f439d820304523f1480596e3007244ac811803905da44ac40b8fe88233113408c9024823f028425280fd023d046605084a501fa046408fc44b025e16fc8be8035005e43c4041817f09d1046e001808282330414222809d20360284252809f2e5d041625281470006486a080c061089e06ac04b809d204a080c805901b2062285410985f71f8a22ac2e3846f206503ee39a8eeb28fa1aa418181d881d72d0c0b78d3e81c702dc47840cf803e2e0a066c0fd179a5a7457840c780fa51245e740c195e6065457a40b58ea603c203cc0e107f201e41fd40b3889a5e9a056c0fd0157028404140a7869e3f6204fd189036d026e033928501610246050960d083623942c3920d00c2044401f81be811f000c030407b81fa00ba03bc7bf16722b9c19f8b2680e301c41a78343168501c65a88347167101b607f8101020a3b6201ac0a1008a018c53791e322460fec54b81692296161c36e810700f603ac0c084f32eb213340218fd5006a001c036919f03620672036c09f039501660398d9e806b00d482a404f85a2184407b40498afa038423f9138808f05a49494031a062058480d402ba51e061200bc06d209d003e077806901de003c070802b0092011c00b80672566449c018848d0eee5dca024c00f01de00ac2dd80e101e6425c32e4017801e00ac2dd83ed01de0284021801702fe073a007c04f0092003c3bb807101c203b4077805900c2449c2729220809f03bc0344049801e1ddc037848d0835003e03880ef001e161c2e2806100de012420d400f80e2038407680ef00ee018489191272566462c91c92b7009e5d64007941f11e2106c8e180a1091a110424f804301f203cc06f82152e1628448cc816515e226545f840778142010c050807700060ce203bca6f00e21d5c077919900de190c0fa80fd0092060420d84f5091a07fc3b5839d00ee3e4c26d906080ef545c03b407181c203bc2f485bb006203cc32e81270c7201a46e4406da10a420c7fe85e1016500ae077802b14de02d2013c0a101de00748918027016a07ac031804509ae0fec2d285c9011e01c40a6806c811f007402281eb20de3d3483f8fd50baa097c01b8283011d00de12f9083238e413c1029199006e0bbc4089121119a22b42bd864d0c1901c67a5814d1ea9009e2df84a12246011c05080ef004e01c48378f4d1faa420483f825f0b66176c047828323d203c47fe908512ee0c3c827408f818a00b2038c1f102a211cc7a5406d88e641d2033c14b00ce3c3c09f8f1080cf052c0a8816720bd01965819764806b02440e64003814206040bf8071015601ac0e385172eca000c29b8539099e00d4047806500ce167c31f8fd31ff60cac7c8856d1eca0cb401c83092432093c0ed969720f101960558181034613ec0c0817f01560284038806b038e04bc01a808f00da3e042248069200a3e8c8018ffd0b4e01942ea86910136063443288af032e0d1c0c8406d811e05fc0508071015601acbb284cf0a7214dc28b81c7025e000c022818109f62f74036856d1eca0cb405280230612486412780a72d2e0c1c0568fb51f2e3f5c0328137018102b60568f7d1f32084c177820e815b175404d8f9b1f7200e40ed409b80ca026a047c035015605fc050807100d6071c097818109f602b47f78f8d1f56413482b856d026e01942ea8309011d030690281a500722732056c03502fe01c4010856d1fdd019e0558181034500d60508071015601ac0bf8181006a019c826406b808a01bc21f80a480cf01140b684fb00ce0294035806f025e43147d88f9120e6478483c4067887e0cac7d885a91f2100d6055817f09f6100403385e3038e04bc01a8fab1f6a08340568449031a01a47d988651f6e22bc2d38691032102b67da814d01de3eca01ac0ab02fe10040e3812f0bc6019c0c084fb006a102418681dd10c6219c3f8882102d648ac09b8128806b02ac0bf8401038e000c2f18067034e01c40c084fb1f1a04dc056818d0b3e219c05387c3006a00e47a18fcd2f3e402a056c12f20ae0534077904e815703bc024c04900d201c40bf80a1155e0042024c06900e2028402480cf00210126034807102fe028402487530a2e3f7c01f801c80931794038817f03f6086404e89c3286e57542c485270a6e1e24024868880230044b2c801c813f466c347868d2115026e09b808fa38a063203ec3870675006606c808f000e3cec79a868d1e7900460088019014901c6077807080eb0d4c42191211c764a7c7c140718302028c04d80710142010c0c081f700ea418203dc16d02d2132407e81811c7e00bca0d878a80ef2d940798b6680eb01d40518021013e01a40398b3d00f6413c03e82c3169602a41a28b6501e601dc83f407b813e01d4051807300f601f606c8b01019a3d3203dc09f0146008459e806900fa0a0c03d965880fb0714595904f067a06ec5a5407b815e01a413e4075814605c44b080a300c601a400e80a300ea018c0b8807d00f602ac0568225203102b60518171040613ec7fa85d7208e06040bf8f8f23763eba055c09f01b2)))) (q (q (ReplayFast.packedGroup 6 0x50c42a87cb0e7600641e594530046057c334845b29622bd200cc0a1016e01bc205807b00060062011c0e1014202dc1c396ff0786213c42887f7213e00540a190ad0aa637f4a969453168e037c0af849f0a16127488b845908c2117c20788350046130c0dc8b68802b028485490ad01521d747098076800304f4050873b01520d8c0168095077602741ce8001004a020ca9e8b45068a26f4916885110aa214c3fb88250f961f2484f8143006a2bcc3028015011602148714035838a33e4a2082ff060e021c970848d0b420ddc030401581422c8405480f715e60c1430281df00290096050839d0e7602a41b1802d070e1d946fe8b4505ba0ed405d83c3109e214485687f728a6427c0af814306620cd40c188d11ec90006050809d073a1d940548b351482213c42890ad0fee427cb09814316ce00ec590802515e601241e5945302be060c0518001046200d2024c0a10e7602a40bb81f700f6139c05b91b30069009605080a9148221443fb909f028621543e5839d069648b439d83870776080c302845b01ee3994024808302ee07dc03d91a50049012652088530f922154412834b2a5a0a34029874c8077028404e8b350152290442887f72c262d9c84f8143073a0d2c91680bf0196214c3e488550f96209442790ad12761cec1b1802d070e012409d860506da19a401d86f700ea1d1c26482f307960874a96945303ce015c0d9404981422cd41a587650e760eec07a82b7168a3994294808302ee07dc030807b234a012490a409d81421cec0548363005a1d9404a946b11da21641ee895f225a02740528dd1164a03d457140a5814202a4a3588ed10b244b46e88b0e813b028404b80bb0e1e2b8204bc0a115ca2a445884095873a02e4b7f40938816020a004c0a101520f7442987c910aa1f2c302834f0e760eec3a58009011650f431f80ef0129022e05080a90c8607f42528698810f0714183826b0fb60a02042c0a101c202a41dd8af301ee0d3c302874b14320db2040c0a30072000203ec0a1164a5a04571407982721d1203bd36103f100f60b4803c80eb05a43c5406f816e045a012c0252c2d002e07e800a809310ec024406d81ba0f02035c0b7155d018e06e88b080c305a49aa405f816e575202cc0b727f501460509236809702841d5839d16a9011e05080c5055101160778f4e80831ffc40580c529de544c188966901aa050cb808c9319ba0b7418f80ba807b05f410581c0806f03bc0d4403582720284021802f81de41f2015c0b72ccd009e02080ba804b05a42428186803b0eac0984017870e01aa008c0250142010c84086430022005c0138f4d003a12848918063008a0fec83e8fd509ae16942e485d1006d009e0508043210204847fe85dd007e02840c081112c1a03647c9904f1eea00d412b8273051a017c1018fd500da078200bc0a100863aac75780fd002e02c403083e1018a3d3408a960d0122011c025802f00f2024a00bc0a100860804050804301fa026cbce803d012248042f48fd501e6041c830802b034a01cc02c81c901163682008c0a1008642043178643233600447898085010e009c04d979d007a02447ea87530042005c1139102804f028402180111e26021c0408f4d2bee44cc7fe85dd004e478c891970b1faa0a1494b40178eaa005a013cf13006200f436787550ea613ec0f69085114e413a008c64301420042012c0a10086420432180a923360094008c23109420042012c643004a03cc01e809b004d0096050804301520f3c326868b0c860be40919715073a214442a96ff0fee21ac05c8475213e009400e81430802478c89180271faa1d5402881bd166901b6861929e80d70e546ba406781fe01b479181031da900e61e781d0806b02840524033ad3a3372018c45100cd0066b858a4c8003028407e80390166129400c80a303560004080806b02fe000c04184e92062402c50a821317ba3f1200cc0b3094a00e401880350142000c818814d203e0ce4478817f2286203c19b80ea800302cc0508019000202740214019814203f403a80a100d602cc252803901da00640d58e69006a05bc0bc4019807202cc0bf80fd0142000c04184e9030240c4348868f01c240cc81a85c50c6e17b4925810d0a6a074a000c0b3094a00e400c81010001006601c80a1014a01bc0ea4001a01600e405984a5089e103404b81ab01fa02840018083030201fc00c803309ea01dc0009103017a01f4399813d01f501f605080fd01e6041cbbd807d073a030203bc0a101fa01d6054969d1795000601980a10166129401c807f01fa00048a1875715e201f45e6400181c2000c050807f01fa000493f88ab0b16171c07486870e5e03cc06380c1073a2b9a000c0010006060498e962503b203a42c58589091e03b43c4853f0d122a0c26a4033800649ec2e582fb04424aac05e86a116320dbc3a788b6803300e405984a5089e103400180f1003224747e280a1030201fc07e83071f1201dc003807d175500660788fc501c2028405984a50072060418480192cb2044406c8461015e127c12b888304fa04147c49037006601d2082c5c3035900660c09213061203c47e2803901661294227840d00063c9408290370e9e028405984a50302487409e866725620704141922900320f1c0894105807200cc89540f19f8a00e405984a5089e103404b817f0142) (q (ReplayFast.packedGroup 6 0x47dc482405b8036154c69284c300b600c41d586ff29425e0c08780df11ea11644408aeb033900c66bb8d1d19be014405d8c94800703e401980b7027a007420580690056002c0018d5f1aee00c40cd8cdf005a018c92f8a5a80930124885402b80fa01ea005c07d0006102c005802a80fb1cec00d407982e63d5200fc01f00810116331801f008901de61b8d750ca20116016804480830a7c619402381be008a00dc015003500060208000809f0284027407582e20002039c207000101c605086de80df0284068406da8060002033c7e30001018607080d680bb54bc000405780ce0002029c0a1103d01461888000809b59a4000404ba9b20002024c0a1297d010e6638000807f0284a39403ba406000201bd4c7000100d6072800080670314000402d89620002014c0e1093d009e05080d8804b0424000402382160002010c0a1059900561ce8014803703f400d8d730042041c6bb40218efe03cc009401f8ca2053a00dc0fd003e0084011813d000202840708d7b0eba1554ac28c91004a336cb3487f5215a42a49f295eb284e4d7406f815f0dee19a401b8083003613fc873883508b24e34071849e804b0284124876301763464ac48083003a164418d80ef03f6023a011c0210142000461a80c3004602dc06c84b11e99008e000816f186a030c1c881ef2e060cec3fd88710f9611f40b98698804303cc00fc001003235e409681071afa5614649801f000601a40d4801d2a761fd409a94ef2cd203540a18cdd05c253941ab8029082a00c200fc0a1020e35f4041808d0002028409a84b1003e03643319583186d007e00084b12b0a324c1d980f50492009c5e78033071a59a43f1833b0fea037c03f96732bee09ccbc94019a8920002009c0011aea004c6bb4015aa2e0002009d52f00130004a249403240628fc6bb86490ca61fd43ff8555075642a447687850f0619e49244005814200fc04f40018142001400080a901fa03bc00483cb009a048c0798b510dfe004c02181af016a4212009c0a1000a00241e5855101de03f43ae80010152004c200804d024603cc5a894a12f06037c47988f9033a202422c80992bd5004e0508013000a00241e58551000203f448b877f0152012c026812301e62d4437f94a125fa23cc47a88f711f21fdc44087cb10120b64af58b4b02be058c0998b272efe258c0a481430f7a19cc22d94b115cd004e050800500120f2c2a880ef01fa1dfc3ae80010152130402580db009a048c0798b510dfe528497e80df11e623d43fb882711022a148b5840d0a16100491482d91696132c14e89c9164e424c23689628013028407e800101de0014054804d024603cc5a8801d03f606ba002c0fd014200140008b55027a028400081230152193400480ef0142010c007907e80130284000812301522d44ac388e70f9202dc0048b270d7225ac5738013010601ec54040138142028c00081230152561c47587cd11c242b454296ef0aa603d451d82328013028405b8001024602a45a8958711ce1f2443c80090146004c0a1815902aa2d2c52684e10125004e0508001024602a4ac388eb0f9a2384856864d28022a1405c870f006a5bbc1e54009814202a400081230c9a2d443b28ae70c0a04740048b39076a0b740289031011240ca004c0a100022d4405482452f161c1c092808300f62d2a002c0a1000203f40838b548003001407980a1002600045c180a90aaa0e1c1b1801f0d8a00b458f80091666029c19e8af12d022d0a004c0a10002004c5c180a90aaa0e1c3628b1f06c600b40028763017602841dd8001002602a41b1802d1706007c0048b65000a01c42698af0802704f40024009814200140008013001204f45c14013800a03cc0508013073e4ecc016401381420014054800900020e1c3bf876301de033c2aa86c5163e004c00e83cb2b122d0c05d9681014e0332009c0a1000a135c021806d00e64182004c0f3000b02841ce8387000202a4b8a884f10a21fdc85a818b2a9a51ac00a8b81020e2e12000c0a100020014142809501521cec363801f009a0d8c1a7834b005a01f4548809700262bca000c0a1000a0eec000804b0e7602a41b1802d003200241a2834b168e004c59b400981421cec1dd8001015202540258363005a00640028021166e004c5488b4715ea14a4041859100110086050873b07760004054971510a21fdc84f804b2dfe0d8c01680050492250c1429613028a2da405080a92e2a21443fb909f028621543e5873b06c600b404a83bb0042154c041807b03ee02dc09c912301160a02010c0cb070e13e43de955a8033028401080a8800b02841dd8001009602a400280190043173c5c2401981420eec0008005070e012c05485cf18e62c82002c0a1070e0eec000804b01525bfc1e180cb017e213c4288855215a20bc3fb87cb213e050c00a8943164608ec00c83690a421d7c0c9945f02be0174002813701be1f4c3dc87c11032008425280c900be4f9c1e58dfd168e008c334845b06da46f4148402381c2127c2858461222e167c6ed4021814202a42ff85fd1111006605080010776012c1c380a90786213cb7f88510fee427c00a88530f9221543e58019027206d4321846d03361abc011808300422d1c1a2874c804742b42a9945307b201e200cc0a100020eec025838701520f0c42790ad2dfe21443fb909f002a) (ReplayFast.packedGroup 4 0x4600d83b70d0e47fc3b28019005a02ecb3f8cdd179e4be4033864301be54ec885804f093a00a428581f308c200f2003c01b0006001405b80151aea005c009803b0eca1fd43ff90ad11da437c96980071ab200ac02980bb02a5002603e801900e604b403d400580fa03f403a8003002a00cc0028d7500761fd43fd87ff215a1f9443888ed0012323c01a83a7009600dc012818f0a3e014c0af847903c605cc03c803f1ef1002600d8d75050a002403690df0d0e190c003802f001a0042017c2490091001600d8015006603f403a800302720064017812d00fa07ec0024003800600c6077807d0066003c0cd800503f600ac2be808e800b01d47a68091000a026a001c01b0ec6005405b813d01f200cc00180ad0aa6016c02a80631aee014464a8031009a297c3fd8d1d10e21f2c037819b2a761b8c36880d303ca016406f806680df006c6bb802d0c86196c23e92f907c22f44073851b2cfd00c600d8d77005a154c3b1803119be5154af484d3100e190c4988bd080c7006c07c8763016e04f4056805b00aa154c019875d075601bc37f958929425e0c3fa80df006a23cc47c8963031220240a1945302be018c02c86850be217b419b8c7480c701f403184c10996142c41392d91392424c0cd846508d21394832406380fa03e4099819f18d6))) (q (ReplayFast.packedGroup 3 0x1e00d807d01561bfca5080df0086015c01c80210e662ad40e18832800b009c07e8663002a011c0228077008201b2001c02d2b05000607e807d000a000c00a8001000e35d4647803b006a01741d387f51aee42b401b818f00a6057c205806b00be05040324007816e0064649803500a2154c033805300163372000c005000e006c00c8003016e0054000801d081600246be82171a36002c17b8cdc800301f400d8019005a00cc001801500a6154c00088fb118a236cbc18d7d0eca47fc34386f7002602ecb3f8011145233741ef8bce8027006c03e83b70d0e47fc0018053002a5c0468d880714be1f9466e802300c1) (q (ReplayFast.packedGroup 1 0x1eb2001c001016e001409e802701fa001c034801d00e216546bb80031871001e000800501fa009c05b813d0102001c038859500e2009c6bb802d1e99) (ReplayFast.packedGroup 0 0x400180fd000a00540238075004e04f4007800d003e3d3a002c07d0062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38064 : (runProg 6 (evenMask 217) (s38064,get4 s38064 0) p38064).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6507 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h15 h24 h38 h44 h64 h76 h79 h80 h92 h94 h102 h103 h108 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s38064 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,Z7607,(R u1 Z3 1)⟩,⟨Z988,Z4475,Z988,Z988⟩,⟨Z1765,Z5428,Z1765,Z1765⟩,⟨Z2644,Z6096,Z2644,Z2644⟩⟩,⟨⟨Z148,Z3719,(R (R Z7799 u44 44) u108 108),Z148⟩,⟨(R Z1146 u94 94),Z4663,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u103 Z2006 103),Z5529,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u103 Z2830 103),(R Z6512 u92 92),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z357,Z3986,Z357,Z357⟩,⟨(R (R Z1355 u92 92) u94 94),Z4806,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2209,Z5646,Z2209,Z2209⟩,⟨Z3006,(R (R (R Z6822 u24 24) u44 44) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4346,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R u93 Z1499 93) u94 94),Z4901,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u49 Z2501 49),Z5776,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R Z3233 u64 64),(R (R Z7220 u44 44) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,(R Z7654 u24 24),(R u65 Z28 65)⟩,⟨Z1018,Z4511,Z1018,Z1018⟩,⟨Z1821,Z5449,Z1821,Z1821⟩,⟨Z2674,Z6272,Z2674,Z2674⟩⟩,⟨⟨(R u76 Z185 76),Z3767,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1187,Z4692,Z1187,Z1187⟩,⟨(R u103 Z2028 103),(R Z5568 u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u113 Z2921 113),(R (R Z6575 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z391,Z4024,Z391,Z391⟩,⟨Z1385,Z4824,Z1385,Z1385⟩,⟨(R u45 Z2304 45),(R Z5668 u120 120),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3037,(R Z6889 u24 24),Z3037,Z3037⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4368,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R u29 Z1564 29),(R Z5336 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2519 113),(R Z5849 u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u128 Z3300 128),Z7324,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3581,(R Z7678 u24 24),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R Z4538 u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1850,Z5471,Z1850,Z1850⟩,⟨Z2731,(R Z6408 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u14 Z258 14),Z3829,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1235,(R Z4712 u120 120),Z1235,Z1235⟩,⟨Z2083,Z5585,Z2083,Z2083⟩,⟨Z2965,(R (R Z6644 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,⟨Z1417,(R Z4845 u120 120),Z1417,Z1417⟩,⟨(R u109 Z2356 109),(R Z5703 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3061,(R Z6984 u92 92),Z3061,Z3061⟩⟩,⟨⟨Z907,(R Z4406 u120 120),Z907,Z907⟩,⟨(R (R Z1629 u16 16) u64 64),Z5362,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),Z5868,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3325,Z7495,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R (R Z7741 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R Z1116 u24 24),(R Z4574 u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5504 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6460 u24 24),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z302 15),Z3873,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u93 Z1287 93),Z4785,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5611,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2988,Z6770,Z2988,Z2988⟩⟩,⟨⟨(R u15 Z524 15),(R Z4299 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u29 Z1473 29),Z4884,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5738,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7095 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z959,Z4447,Z959,Z959⟩,⟨Z1712,(R Z5399 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2590 49),Z6008,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3385,(R (R Z7567 u24 24) u92 92),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3465,(R (R Z7635 u24 24) u92 92),(R u1 Z15 1)⟩,⟨Z993,Z4491,Z993,Z993⟩,⟨(R Z1791 u39 39),Z5432,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2648,(R (R Z6144 u44 44) u108 108),Z2648,Z2648⟩⟩,⟨⟨(R Z162 u12 12),Z3738,Z7815,(R Z162 u12 12)⟩,⟨Z1161,Z4673,Z1161,Z1161⟩,⟨(R u103 Z2010 103),Z5535,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2835 u120 120),Z6536,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z375 u16 16),Z3993,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1360,Z4810,Z1360,Z1360⟩,⟨Z2229,Z5650,Z2229,Z2229⟩,⟨Z3011,(R (R (R Z6832 u44 44) u92 92) u108 108),Z3011,Z3011⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4352,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1504 29),Z5315,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2507 113),Z5782,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 Z3242 128),(R Z7235 u24 24),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R Z7662 u24 24),(R u65 Z34 65)⟩,⟨Z1025,Z4515,Z1025,Z1025⟩,⟨Z1828,Z5453,Z1828,Z1828⟩,⟨Z2678,Z6352,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z195 1),Z3774,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,(R Z4696 u120 120),Z1193,Z1193⟩,⟨(R u38 Z2042 38),(R Z5573 u120 120),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2934 113),Z6596,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z395,Z4031,Z395,Z395⟩,⟨Z1402,Z4828,Z1402,Z1402⟩,⟨(R u109 Z2315 109),Z5688,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3043,Z6912,Z3043,Z3043⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4377,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1568 29),Z5340,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2524 49),Z5854,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 Z3309 128),(R Z7341 u24 24),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R (R (R Z7690 u44 44) u92 92) u108 108),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),Z4545,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1857,Z5492,Z1857,Z1857⟩,⟨(R u38 Z2742 38),(R (R Z6424 u44 44) u108 108),(R u38 Z2742 38),(R u38 Z2742 38)⟩⟩,⟨⟨(R u14 Z264 14),Z3837,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1244,(R Z4719 u120 120),Z1244,Z1244⟩,⟨(R u109 Z2110 109),Z5592,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2972,Z6668,Z2972,Z2972⟩⟩,⟨⟨(R u14 Z476 14),Z4048,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1424,Z4849,Z1424,Z1424⟩,⟨Z2382,Z5711,Z2382,Z2382⟩,⟨(R (R Z3075 u44 44) u64 64),Z6996,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z922,Z4415,Z922,Z922⟩,⟨(R u80 Z1640 80),Z5368,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2556 113),Z5974,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3333,(R Z7507 u24 24),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3654,(R (R Z7749 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R Z1121 u24 24),Z4584,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u38 Z1930 38),Z5508,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2787,(R Z6470 u24 24),Z2787,Z2787⟩⟩,⟨⟨(R u15 Z317 15),Z3877,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1304,Z4789,Z1304,Z1304⟩,⟨Z2179,Z5616,Z2179,Z2179⟩,⟨Z2992,(R (R Z6799 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z531 15),Z4310,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1481 29),Z4888,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5742,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7111 u24 24) u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z968,(R Z4453 u120 120),Z968,Z968⟩,⟨(R u38 Z1730 38),(R Z5408 u120 120),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2604 113),(R Z6056 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3412,(R Z7575 u24 24),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R (R Z7639 u24 24) u92 92),(R u65 Z20 65)⟩,⟨Z1003,Z4496,Z1003,Z1003⟩,⟨Z1799,Z5438,Z1799,Z1799⟩,⟨Z2652,(R (R Z6208 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨(R Z167 u12 12),Z3758,(R (R Z7821 u44 44) u108 108),(R Z167 u12 12)⟩,⟨(R Z1170 u24 24),(R Z4680 u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2016 103),Z5539,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2852,(R (R Z6543 u44 44) u108 108),Z2852,Z2852⟩⟩,⟨⟨Z380,Z3998,Z380,Z380⟩,⟨Z1370,Z4814,Z1370,Z1370⟩,⟨(R Z2236 u108 108),Z5656,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3023,(R (R Z6849 u44 44) u108 108),Z3023,Z3023⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4360,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5323 u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2511 113),Z5786,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3246 128),(R (R Z7258 u44 44) u108 108),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R (R (R Z7667 u24 24) u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1034,Z4529,Z1034,Z1034⟩,⟨Z1837,Z5459,Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R Z6360 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,Z4702,Z1198,Z1198⟩,⟨(R u38 Z2046 38),(R Z5577 u120 120),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2949,Z6612,Z2949,Z2949⟩⟩,⟨⟨(R u80 Z399 80),(R Z4035 u120 120),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R Z1407 u92 92),(R Z4834 u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2320 109),(R Z5694 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3047,Z6965,Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4384,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),(R Z5348 u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2528 49),(R Z5858 u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 (R Z3315 u120 120) 128),(R (R Z7363 u44 44) u108 108),(R u128 (R Z3315 u120 120) 128),(R u128 (R Z3315 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R Z7706 u92 92),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),Z4549,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1866 u108 108),Z5496,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u38 Z2750 38),Z6436,(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z285,Z3854,Z285,Z285⟩,⟨(R Z1253 u120 120),Z4724,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u109 Z2122 109),Z5598,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2978,Z6722,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z488 76),Z4270,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1434 u12 12),Z4856,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2394 45),Z5715,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3080,Z7012,Z3080,Z3080⟩⟩,⟨⟨Z927,Z4422,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5372,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z5984 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3341,(R (R Z7524 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3675,Z7771,(R u65 Z125 65)⟩,⟨Z1131,Z4653,Z1131,Z1131⟩,⟨(R u38 Z1937 38),(R Z5517 u120 120),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2794,(R Z6486 u24 24),Z2794,Z2794⟩⟩,⟨⟨Z332,Z3881,Z332,Z332⟩,⟨Z1323,Z4796,Z1323,Z1323⟩,⟨(R Z2184 u108 108),Z5638,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2996,Z6809,Z2996,Z2996⟩⟩,⟨⟨(R u76 Z546 76),Z4316,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1491 93),Z4893,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u80 Z2470 80),Z5746,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3180 u64 64),(R Z7116 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z972,Z4462,Z972,Z972⟩,⟨Z1753,(R Z5412 u120 120),Z1753,Z1753⟩,⟨(R u113 Z2614 113),Z6068,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3427,(R Z7582 u92 92),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R Z7644 u24 24),(R u65 Z24 65)⟩,⟨(R Z1010 u24 24),Z4506,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z1810 103),Z5442,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2664,(R Z6248 u24 24),Z2664,Z2664⟩⟩,⟨⟨(R u76 Z178 76),Z3762,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1181,Z4686,Z1181,Z1181⟩,⟨(R u103 Z2024 103),Z5546,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6556,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z387 80),Z4006,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1381,Z4820,Z1381,Z1381⟩,⟨(R Z2240 u108 108),Z5660,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3032,Z6861,Z3032,Z3032⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4364,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u29 Z1554 29),Z5328,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),Z5845,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 Z3293 128),(R (R Z7275 u44 44) u108 108),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R (R (R Z7671 u24 24) u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R Z1039 u92 92),Z4534,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1844 u44 44),Z5463,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2713 113),Z6392,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z3821,Z247,Z247⟩,⟨Z1229,Z4707,Z1229,Z1229⟩,⟨Z2050,(R Z5581 u120 120),Z2050,Z2050⟩,⟨Z2959,(R (R Z6636 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u1 Z414 1),Z4039,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1411 u92 92),Z4838,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2324 109),Z5699,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,(R Z6976 u24 24),Z3051,Z3051⟩⟩,⟨⟨Z895,Z4402,Z895,Z895⟩,⟨(R Z1604 u79 79),Z5353,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2532 49),(R Z5864 u120 120),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3319,(R (R Z7380 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R (R (R Z7715 u44 44) u92 92) u108 108),(R u1 Z91 1)⟩,⟨Z1101,Z4564,Z1101,Z1101⟩,⟨Z1871,Z5500,Z1871,Z1871⟩,⟨Z2769,(R (R Z6451 u24 24) u92 92),Z2769,Z2769⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3861,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u29 Z1261 29),Z4730,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2146,(R Z5604 u120 120),Z2146,Z2146⟩,⟨Z2984,Z6746,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z501 76),Z4294,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1468 29),(R Z4864 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5734 u120 120),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3105,(R (R Z7020 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z933,Z4431,Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5378 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2586 49),(R (R Z6002 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3357,(R (R Z7547 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R (R Z7779 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1140,(R Z4658 u120 120),Z1140,Z1140⟩,⟨(R (R u38 Z1946 38) u46 46),Z5525,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R Z2810 u39 39),(R (R (R Z6506 u44 44) u92 92) u108 108),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z345 103),Z3885,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1341,Z4800,Z1341,Z1341⟩,⟨(R Z2188 u108 108),Z5642,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3000,(R (R Z6818 u24 24) u92 92),Z3000,Z3000⟩⟩,⟨⟨(R Z564 u79 79),Z4325,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1495 93),Z4897,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z5750,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3196 128),(R (R Z7152 u44 44) u108 108),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z983,Z4468,Z983,Z983⟩,⟨(R Z1760 u102 102),Z5420,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2626,(R (R Z6076 u44 44) u108 108),Z2626,Z2626⟩,⟨Z3454,Z7591,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,(R (R Z7612 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z989,Z4476,Z989,Z989⟩,⟨Z1773,Z5429,Z1773,Z1773⟩,⟨Z2645,(R Z6122 u24 24),Z2645,Z2645⟩⟩,⟨⟨Z153,Z3724,(R (R Z7800 u44 44) u108 108),Z153⟩,⟨(R Z1147 u94 94),Z4666,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u103 Z2007 103),Z5530,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2831,(R Z6516 u92 92),Z2831,Z2831⟩⟩,⟨⟨Z360,Z3989,Z360,Z360⟩,⟨(R (R Z1356 u92 92) u94 94),Z4807,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R Z2210 u44 44),(R Z5647 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3007,(R Z6823 u24 24),Z3007,Z3007⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4349,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1501 29),Z4902,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2502 49),(R Z5779 u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3234 u64 64),(R Z7228 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3510,(R Z7657 u24 24),(R u65 Z29 65)⟩,⟨Z1019,Z4512,Z1019,Z1019⟩,⟨Z1822,(R Z5450 u120 120),Z1822,Z1822⟩,⟨(R Z2675 u120 120),Z6284,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u76 Z187 76),Z3769,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1190,(R Z4693 u120 120),Z1190,Z1190⟩,⟨(R u103 Z2029 103),Z5570,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2927 113),(R (R Z6576 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z392,Z4025,Z392,Z392⟩,⟨Z1386,Z4825,Z1386,Z1386⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5669,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3038,Z6899,Z3038,Z3038⟩⟩,⟨⟨Z830,Z4370,Z830,Z830⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5337,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2521 113),Z5850,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 Z3302 128),(R (R Z7325 u44 44) u108 108),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3582,(R Z7679 u24 24),(R u65 Z64 65)⟩,⟨(R u29 Z1050 29),(R Z4539 u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1851,Z5472,Z1851,Z1851⟩,⟨Z2734,Z6412,Z2734,Z2734⟩⟩,⟨⟨(R u14 Z261 14),Z3830,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1238,(R Z4714 u120 120),Z1238,Z1238⟩,⟨(R u45 Z2084 45),Z5586,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2967,(R (R Z6648 u44 44) u108 108),Z2967,Z2967⟩⟩,⟨⟨Z459,Z4045,Z459,Z459⟩,⟨Z1418,Z4846,Z1418,Z1418⟩,⟨(R u109 Z2358 109),(R Z5704 u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3067,(R (R (R Z6985 u44 44) u92 92) u108 108),Z3067,Z3067⟩⟩,⟨⟨Z908,(R Z4408 u120 120),Z908,Z908⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5363,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2553 113),(R Z5869 u120 120),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3327,(R (R Z7501 u24 24) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3647,Z7743,(R u1 Z102 1)⟩,⟨(R Z1117 u24 24),(R Z4575 u120 120),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1917 109),(R Z5505 u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6464 u24 24),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z305 15),Z3874,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u93 Z1292 93),Z4786,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2161 u46 46),Z5612,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2989,Z6793,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z525 15),Z4306,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u29 Z1474 29),(R Z4885 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,(R Z5739 u120 120),Z2435,Z2435⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7107 u24 24) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z960,Z4449,Z960,Z960⟩,⟨(R u38 Z1723 38),Z5403,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2591 49),Z6012,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3393,(R Z7570 u24 24),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3467,(R (R (R (R Z7636 u24 24) u44 44) u92 92) u108 108),(R u1 Z16 1)⟩,⟨Z997,Z4492,Z997,Z997⟩,⟨(R u103 Z1796 103),Z5433,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2649,Z6152,Z2649,Z2649⟩⟩,⟨⟨(R Z163 u12 12),Z3739,(R (R Z7818 u44 44) u108 108),(R Z163 u12 12)⟩,⟨Z1164,Z4675,Z1164,Z1164⟩,⟨(R u103 Z2011 103),Z5536,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2841,Z6538,Z2841,Z2841⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3994,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1363,Z4811,Z1363,Z1363⟩,⟨Z2230,Z5651,Z2230,Z2230⟩,⟨Z3016,(R Z6833 u92 92),Z3016,Z3016⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R Z4354 u120 120),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1505 29),Z5316,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),(R Z5783 u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3243 128),(R Z7240 u92 92),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨Z35,Z3528,(R Z7663 u24 24),Z35⟩,⟨Z1027,Z4516,Z1027,Z1027⟩,⟨Z1830,Z5454,Z1830,Z1830⟩,⟨(R Z2679 u120 120),(R Z6354 u24 24),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u1 Z207 1),Z3793,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1195,Z4697,Z1195,Z1195⟩,⟨(R u38 Z2043 38),Z5574,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2939 113),(R (R Z6602 u44 44) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 Z396 80),Z4032,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1403,Z4831,Z1403,Z1403⟩,⟨(R u109 Z2316 109),(R Z5689 u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3044,(R Z6947 u24 24),Z3044,Z3044⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4378,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5341,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2525 49),Z5855,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 (R Z3311 u120 120) 128),(R (R (R Z7346 u44 44) u92 92) u108 108),(R u128 (R Z3311 u120 120) 128),(R u128 (R Z3311 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R Z7692 u92 92),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),Z4546,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1860,Z5493,Z1860,Z1860⟩,⟨(R u38 Z2746 38),Z6426,(R u38 Z2746 38),(R u38 Z2746 38)⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z3843,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨(R Z1249 u120 120),(R Z4720 u120 120),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u109 Z2115 109),Z5593,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2973,Z6680,Z2973,Z2973⟩⟩,⟨⟨(R u14 Z477 14),Z4254,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1426,Z4852,Z1426,Z1426⟩,⟨(R u45 Z2383 45),Z5712,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7002 u44 44) u108 108),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z923,Z4416,Z923,Z923⟩,⟨(R u128 Z1641 128),(R Z5369 u120 120),(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u113 Z2557 113),Z5978,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3335,(R Z7509 u24 24),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3656,(R (R Z7751 u44 44) u108 108),(R u65 Z116 65)⟩,⟨Z1122,Z4587,Z1122,Z1122⟩,⟨(R u38 Z1931 38),Z5510,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2789,(R Z6472 u24 24),Z2789,Z2789⟩⟩,⟨⟨(R Z323 u39 39),Z3878,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1307,Z4792,Z1307,Z1307⟩,⟨Z2180,Z5633,Z2180,Z2180⟩,⟨Z2993,Z6800,Z2993,Z2993⟩⟩,⟨⟨(R Z536 u12 12),Z4311,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4889,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z5743 u120 120),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3158,(R Z7112 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z969,(R Z4454 u120 120),Z969,Z969⟩,⟨(R u38 Z1731 38),Z5409,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R u113 Z2605 113),(R Z6060 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3413,(R Z7576 u24 24),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R (R Z7640 u24 24) u92 92),(R u65 Z21 65)⟩,⟨Z1004,(R Z4499 u120 120),Z1004,Z1004⟩,⟨Z1800,(R Z5439 u120 120),Z1800,Z1800⟩,⟨Z2653,Z6224,Z2653,Z2653⟩⟩,⟨⟨(R u76 Z172 76),Z3759,(R (R Z7825 u44 44) u108 108),(R u76 Z172 76)⟩,⟨(R Z1171 u24 24),Z4682,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2019 103),Z5540,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6544 u44 44) u108 108),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z381 80),Z4002,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1375,Z4815,Z1375,Z1375⟩,⟨(R Z2237 u108 108),Z5657,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3028,(R (R Z6856 u44 44) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4361,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 Z1509 29),Z5324,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),Z5838,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3247 128),(R (R Z7265 u44 44) u108 108),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R (R (R Z7668 u24 24) u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R Z1036 u92 92),Z4530,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1839 u44 44),(R Z5460 u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2693 49),(R (R Z6374 u44 44) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3801,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1199,Z4703,Z1199,Z1199⟩,⟨Z2047,Z5578,Z2047,Z2047⟩,⟨Z2950,(R (R Z6630 u44 44) u108 108),Z2950,Z2950⟩⟩,⟨⟨Z402,(R Z4036 u120 120),Z402,Z402⟩,⟨(R Z1408 u92 92),Z4835,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2321 109),Z5696,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3048,(R (R Z6971 u24 24) u92 92),Z3048,Z3048⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4397,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),Z5349,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2529 49),(R Z5859 u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u128 (R Z3316 u120 120) 128),(R (R Z7370 u44 44) u108 108),(R u128 (R Z3316 u120 120) 128),(R u128 (R Z3316 u120 120) 128)⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R Z7707 u92 92),Z88⟩,⟨(R u93 Z1088 93),Z4550,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1868 u108 108),Z5497,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u38 Z2751 38),Z6440,(R u38 Z2751 38),(R u38 Z2751 38)⟩⟩,⟨⟨(R Z294 u78 78),Z3857,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1254,Z4726,Z1254,Z1254⟩,⟨(R u109 Z2128 109),Z5601,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2979,(R (R Z6724 u44 44) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u76 Z489 76),Z4271,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R Z1437 u12 12),Z4857,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z5716,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨(R u128 Z3083 128),Z7014,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z928,Z4425,Z928,Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5375,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),(R Z5986 u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3351,(R (R Z7532 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3677,(R (R Z7776 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1133,Z4655,Z1133,Z1133⟩,⟨(R u38 Z1940 38),Z5518,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2796,(R Z6488 u24 24),Z2796,Z2796⟩⟩,⟨⟨(R u103 Z333 103),Z3882,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1327,Z4797,Z1327,Z1327⟩,⟨(R Z2185 u108 108),(R Z5639 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2997,Z6810,Z2997,Z2997⟩⟩,⟨⟨(R u76 Z547 76),Z4318,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1492 93),(R Z4894 u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5747 u120 120),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7130 u44 44) u108 108),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z979,Z4463,Z979,Z979⟩,⟨Z1754,(R Z5413 u120 120),Z1754,Z1754⟩,⟨(R u113 Z2615 113),Z6070,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3430,(R Z7583 u92 92),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R (R (R Z7645 u24 24) u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R Z1011 u24 24),Z4507,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1815,Z5443,Z1815,Z1815⟩,⟨Z2668,Z6256,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z181 76),Z3763,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1183,Z4688,Z1183,Z1183⟩,⟨(R u103 Z2025 103),(R Z5547 u120 120),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u49 Z2895 49),Z6560,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z388 80),Z4007,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1382,Z4821,Z1382,Z1382⟩,⟨Z2241,Z5661,Z2241,Z2241⟩,⟨Z3033,(R (R Z6863 u44 44) u108 108),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4365,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u29 Z1555 29),Z5329,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2516 113),Z5846,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 Z3294 128),(R (R Z7313 u44 44) u108 108),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R Z7673 u24 24),(R u1 Z44 1)⟩,⟨(R Z1040 u92 92),Z4535,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1845,Z5468,Z1845,Z1845⟩,⟨(R u113 Z2714 113),(R Z6402 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u14 Z249 14),Z3823,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1230,Z4708,Z1230,Z1230⟩,⟨(R u103 Z2061 103),(R Z5582 u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2960,(R (R Z6638 u44 44) u108 108),Z2960,Z2960⟩⟩,⟨⟨(R u65 Z440 65),Z4041,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,Z4839,Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z5700,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,(R Z6977 u24 24),Z3052,Z3052⟩⟩,⟨⟨Z898,Z4403,Z898,Z898⟩,⟨Z1606,Z5358,Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R Z5865 u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3320,(R Z7489 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R (R (R Z7716 u44 44) u92 92) u108 108),(R u1 Z92 1)⟩,⟨Z1102,Z4568,Z1102,Z1102⟩,⟨(R u45 (R u38 Z1879 38) 45),Z5501,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨Z2778,(R (R Z6452 u24 24) u92 92),Z2778,Z2778⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3864,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1278,Z4731,Z1278,Z1278⟩,⟨Z2156,Z5605,Z2156,Z2156⟩,⟨Z2985,(R Z6752 u24 24),Z2985,Z2985⟩⟩,⟨⟨Z505,Z4296,Z505,Z505⟩,⟨(R u29 Z1469 29),Z4865,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2411 109),Z5735,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7056 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z934,Z4442,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5380,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z6003 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3359,(R (R Z7548 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R (R Z7780 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R Z1142 u94 94),(R Z4659 u120 120),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R (R u38 Z1948 38) u46 46),Z5526,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u103 Z2827 103),(R (R (R Z6507 u44 44) u92 92) u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z347 u79 79),Z3886,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1342,Z4801,Z1342,Z1342⟩,⟨Z2189,(R Z5643 u120 120),Z2189,Z2189⟩,⟨Z3002,(R Z6819 u24 24),Z3002,Z3002⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4326,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1496 93),(R Z4898 u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),Z5751,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u128 Z3198 128),(R (R Z7155 u44 44) u108 108),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z984,Z4469,Z984,Z984⟩,⟨(R Z1761 u102 102),Z5425,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2628,Z6080,Z2628,Z2628⟩,⟨Z3455,(R (R Z7598 u44 44) u108 108),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3463,(R (R Z7613 u44 44) u108 108),(R u1 Z7 1)⟩,⟨Z991,Z4487,Z991,Z991⟩,⟨(R Z1788 u39 39),Z5430,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2646,(R Z6124 u24 24),Z2646,Z2646⟩⟩,⟨⟨Z154,Z3733,(R (R Z7801 u44 44) u108 108),Z154⟩,⟨Z1148,Z4671,Z1148,Z1148⟩,⟨(R u103 Z2008 103),Z5531,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u103 Z2832 103),(R Z6524 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z366,Z3990,Z366,Z366⟩,⟨(R Z1358 u94 94),Z4808,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2211 u44 44),(R Z5648 u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3008,(R Z6825 u24 24),Z3008,Z3008⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4350,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),Z4903,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),Z5780,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3235 u64 64),(R (R (R Z7231 u24 24) u44 44) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3512,(R (R (R Z7660 u24 24) u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1021,Z4513,Z1021,Z1021⟩,⟨Z1824,Z5451,Z1824,Z1824⟩,⟨(R Z2676 u120 120),Z6288,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z190,Z3771,Z190,Z190⟩,⟨Z1191,(R Z4694 u120 120),Z1191,Z1191⟩,⟨Z2030,Z5571,Z2030,Z2030⟩,⟨(R u113 Z2928 113),Z6580,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 Z393 80),Z4027,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1400,Z4826,Z1400,Z1400⟩,⟨(R u109 Z2313 109),Z5670,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3041,Z6907,Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4373,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1566 29),Z5338,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2522,Z5851,Z2522,Z2522⟩,⟨(R u128 Z3303 128),(R (R Z7332 u24 24) u92 92),(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,(R Z7683 u24 24),(R u65 Z65 65)⟩,⟨(R u29 Z1057 29),Z4542,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1854,Z5489,Z1854,Z1854⟩,⟨Z2736,Z6416,Z2736,Z2736⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z3832,(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1239,(R Z4716 u120 120),Z1239,Z1239⟩,⟨(R u45 Z2089 45),Z5587,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2968,Z6656,Z2968,Z2968⟩⟩,⟨⟨(R u14 Z465 14),Z4046,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1420,Z4847,Z1420,Z1420⟩,⟨(R u109 Z2361 109),Z5707,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6987 u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z920,Z4412,Z920,Z920⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5366,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2554 113),Z5956,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3328,(R (R (R Z7505 u24 24) u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,Z7746,(R u1 Z103 1)⟩,⟨(R Z1118 u24 24),(R Z4576 u120 120),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u38 Z1927 38),Z5506,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R Z2785 u102 102),(R (R (R Z6466 u24 24) u44 44) u108 108),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u93 Z1293 93),Z4787,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2170,Z5614,Z2170,Z2170⟩,⟨Z2990,(R Z6794 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z529 15),Z4307,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u29 Z1476 29),Z4886,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5740,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7109 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z962,Z4451,Z962,Z962⟩,⟨(R u38 Z1725 38),(R Z5404 u120 120),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u113 Z2602 113),Z6016,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3395,(R (R (R Z7571 u24 24) u44 44) u108 108),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R (R Z7637 u24 24) u92 92),(R u1 Z18 1)⟩,⟨Z998,Z4493,Z998,Z998⟩,⟨(R u103 Z1797 103),Z5436,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2650,Z6180,Z2650,Z2650⟩⟩,⟨⟨(R Z165 u12 12),Z3741,(R (R Z7819 u44 44) u108 108),(R Z165 u12 12)⟩,⟨Z1167,(R Z4677 u120 120),Z1167,Z1167⟩,⟨(R u103 Z2013 103),Z5537,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2843,Z6540,Z2843,Z2843⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3996,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1368,Z4812,Z1368,Z1368⟩,⟨Z2232,Z5652,Z2232,Z2232⟩,⟨Z3018,Z6840,Z3018,Z3018⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z4356 u120 120),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5317,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2509 113),(R Z5784 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3244 128),(R (R (R Z7241 u44 44) u92 92) u108 108),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,(R Z7664 u24 24),(R u1 Z36 1)⟩,⟨Z1028,Z4525,Z1028,Z1028⟩,⟨Z1831,Z5457,Z1831,Z1831⟩,⟨(R Z2680 u120 120),(R Z6356 u24 24),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,Z4699,Z1196,Z1196⟩,⟨(R u38 Z2044 38),Z5575,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2942,(R (R Z6603 u44 44) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u80 Z397 80),(R Z4033 u120 120),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1404,Z4832,Z1404,Z1404⟩,⟨(R u109 Z2318 109),Z5691,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,(R (R Z6952 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4379,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5342,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z5856,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u128 (R Z3312 u120 120) 128),(R Z7347 u92 92),(R u128 (R Z3312 u120 120) 128),(R u128 (R Z3312 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R (R (R Z7698 u44 44) u92 92) u108 108),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),Z4547,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,Z5494,Z1863,Z1863⟩,⟨(R u38 Z2748 38),Z6428,(R u38 Z2748 38),(R u38 Z2748 38)⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3847,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R Z1251 u120 120),Z4722,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u109 Z2116 109),(R Z5594 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2975,Z6704,Z2975,Z2975⟩⟩,⟨⟨(R u14 Z478 14),Z4258,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1428,Z4853,Z1428,Z1428⟩,⟨(R u45 Z2385 45),(R Z5713 u120 120),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7009 u44 44) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z924,Z4419,Z924,Z924⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5370,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2558 113),Z5980,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3337,(R (R (R Z7515 u44 44) u92 92) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3671,(R (R Z7752 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1127,Z4588,Z1127,Z1127⟩,⟨(R u38 Z1934 38),Z5515,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2791,(R Z6476 u24 24),Z2791,Z2791⟩⟩,⟨⟨Z329,Z3879,Z329,Z329⟩,⟨Z1321,Z4794,Z1321,Z1321⟩,⟨Z2182,(R Z5634 u120 120),Z2182,Z2182⟩,⟨Z2994,(R Z6806 u24 24),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z541 76),Z4312,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1489 93),(R Z4890 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5744,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3176,(R Z7114 u24 24),Z3176,Z3176⟩⟩,⟨⟨Z970,(R Z4455 u120 120),Z970,Z970⟩,⟨Z1736,Z5410,Z1736,Z1736⟩,⟨(R u113 Z2612 113),Z6062,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3417,(R Z7580 u92 92),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R (R Z7641 u24 24) u92 92),(R u65 Z22 65)⟩,⟨Z1005,Z4502,Z1005,Z1005⟩,⟨(R u103 Z1808 103),Z5440,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2662,Z6228,Z2662,Z2662⟩⟩,⟨⟨(R u76 Z175 76),Z3760,(R (R Z7830 u44 44) u108 108),(R u76 Z175 76)⟩,⟨(R Z1173 u24 24),Z4683,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2021 103),Z5541,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6548,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z382,Z4003,Z382,Z382⟩,⟨Z1376,Z4816,Z1376,Z1376⟩,⟨(R Z2238 u108 108),Z5658,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3029,Z6857,Z3029,Z3029⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4362,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5325,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2513 113),(R Z5843 u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3263,Z7269,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,(R (R (R Z7669 u24 24) u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R Z1037 u92 92),Z4531,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1842 u44 44),Z5461,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2705,(R (R Z6376 u44 44) u108 108),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z233 65),Z3818,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,Z4704,Z1200,Z1200⟩,⟨Z2048,Z5579,Z2048,Z2048⟩,⟨Z2952,(R (R Z6632 u44 44) u108 108),Z2952,Z2952⟩⟩,⟨⟨Z406,Z4037,Z406,Z406⟩,⟨(R Z1409 u92 92),Z4836,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2322 109),Z5697,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,(R Z6974 u24 24),Z3049,Z3049⟩⟩,⟨⟨Z883,Z4400,Z883,Z883⟩,⟨(R u93 Z1592 93),Z5351,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2530 49),Z5862,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3317,(R (R Z7377 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R Z7709 u92 92),(R u1 Z89 1)⟩,⟨Z1091,Z4551,Z1091,Z1091⟩,⟨(R Z1869 u108 108),Z5498,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2752,Z6444,Z2752,Z2752⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3858,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u29 Z1255 29),Z4727,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z5602,Z2133,Z2133⟩,⟨Z2982,Z6729,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z499 76),Z4276,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1438 u12 12),Z4858,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z5732,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R u128 Z3089 128),(R (R Z7016 u44 44) u108 108),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z931,Z4426,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5376,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z5992,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3352,(R (R Z7539 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R (R Z7777 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1134,Z4656,Z1134,Z1134⟩,⟨(R u38 Z1943 38),Z5521,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2802,(R Z6499 u92 92),Z2802,Z2802⟩⟩,⟨⟨(R u103 Z336 103),Z3883,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1329,Z4798,Z1329,Z1329⟩,⟨(R Z2186 u108 108),Z5640,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2998,(R (R Z6811 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u76 Z548 76),Z4322,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1493 93),Z4895,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2476 80),(R Z5748 u120 120),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7145 u44 44) u108 108),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z980,Z4466,Z980,Z980⟩,⟨Z1758,(R Z5414 u120 120),Z1758,Z1758⟩,⟨(R u113 Z2616 113),Z6072,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3451,Z7589,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3503,(R Z7646 u24 24),(R u65 Z26 65)⟩,⟨(R Z1015 u24 24),Z4508,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1818,Z5447,Z1818,Z1818⟩,⟨Z2669,Z6260,Z2669,Z2669⟩⟩,⟨⟨(R u76 Z182 76),Z3764,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1184,Z4690,Z1184,Z1184⟩,⟨(R u103 Z2026 103),Z5566,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u49 Z2908 49),Z6564,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z389,Z4012,Z389,Z389⟩,⟨Z1383,(R Z4822 u120 120),Z1383,Z1383⟩,⟨(R u45 Z2302 45),Z5662,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3034,(R (R Z6864 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4366,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5333,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2517 113),(R Z5847 u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 Z3296 128),(R Z7320 u24 24),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R Z7674 u24 24),(R u1 Z45 1)⟩,⟨(R Z1041 u92 92),Z4536,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1847,(R Z5469 u120 120),Z1847,Z1847⟩,⟨(R u113 Z2719 113),(R Z6404 u24 24),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3826,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1232,(R Z4709 u120 120),Z1232,Z1232⟩,⟨(R u103 Z2063 103),(R Z5583 u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2961,(R (R Z6640 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z441 65),Z4042,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1414,Z4842,Z1414,Z1414⟩,⟨(R u109 Z2326 109),Z5701,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3054,(R Z6978 u24 24),Z3054,Z3054⟩⟩,⟨⟨Z904,Z4404,Z904,Z904⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5359 u120 120),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2550 113),Z5866,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3321,(R Z7490 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,(R Z7721 u92 92),(R u1 Z99 1)⟩,⟨Z1105,Z4571,Z1105,Z1105⟩,⟨(R u45 (R u38 Z1880 38) 45),Z5502,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R (R Z2781 u102 102) u120 120),(R Z6456 u24 24),(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3866,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u93 Z1281 93),Z4732,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5606,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2986,Z6766,Z2986,Z2986⟩⟩,⟨⟨(R Z510 u78 78),(R Z4297 u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1470 29),Z4866,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5736,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7083 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z936,Z4443,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5381,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z6004 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3382,(R (R Z7549 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R (R Z7797 u44 44) u108 108),Z139⟩,⟨(R Z1143 u94 94),(R Z4660 u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R (R u38 Z1950 38) u46 46),Z5527,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2828,(R (R (R Z6508 u44 44) u92 92) u108 108),Z2828,Z2828⟩⟩,⟨⟨Z353,(R Z3958 u120 120),Z353,Z353⟩,⟨Z1353,Z4802,Z1353,Z1353⟩,⟨Z2204,Z5644,Z2204,Z2204⟩,⟨Z3003,(R Z6820 u24 24),Z3003,Z3003⟩⟩,⟨⟨(R u76 Z593 76),Z4332,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1497 93),(R Z4899 u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2493 49),Z5752,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3209 u94 94),(R (R Z7208 u44 44) u108 108),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z985,Z4470,Z985,Z985⟩,⟨Z1762,Z5426,Z1762,Z1762⟩,⟨Z2633,Z6084,Z2633,Z2633⟩,⟨Z3456,(R (R Z7605 u44 44) u108 108),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3464,(R (R Z7634 u24 24) u92 92),(R u1 Z11 1)⟩,⟨Z992,Z4490,Z992,Z992⟩,⟨Z1789,Z5431,Z1789,Z1789⟩,⟨Z2647,Z6136,Z2647,Z2647⟩⟩,⟨⟨Z160,Z3735,Z7803,Z160⟩,⟨Z1160,Z4672,Z1160,Z1160⟩,⟨(R u103 Z2009 103),Z5532,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2833 103),(R Z6528 u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3992,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z4809 u120 120),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R Z2212 u44 44),(R Z5649 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3009,(R Z6826 u24 24),Z3009,Z3009⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4351,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5314,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2506 113),Z5781,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3237,(R Z7233 u24 24),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R Z7661 u24 24),(R u65 Z32 65)⟩,⟨Z1022,Z4514,Z1022,Z1022⟩,⟨Z1825,Z5452,Z1825,Z1825⟩,⟨(R Z2677 u120 120),Z6350,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z194,Z3773,Z194,Z194⟩,⟨Z1192,(R Z4695 u120 120),Z1192,Z1192⟩,⟨(R u38 Z2041 38),Z5572,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u113 Z2933 113),Z6588,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z394 80),Z4029,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1401,Z4827,Z1401,Z1401⟩,⟨(R u109 Z2314 109),Z5671,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3042,Z6909,Z3042,Z3042⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4375,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5339,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2523 49),(R Z5853 u120 120),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3306 128),(R (R (R Z7336 u24 24) u44 44) u108 108),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R Z7689 u92 92),(R u65 Z66 65)⟩,⟨Z1065,Z4543,Z1065,Z1065⟩,⟨Z1856,(R Z5490 u120 120),Z1856,Z1856⟩,⟨(R u38 Z2737 38),(R (R Z6422 u44 44) u108 108),(R u38 Z2737 38),(R u38 Z2737 38)⟩⟩,⟨⟨(R u38 Z263 38),Z3835,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1241,(R Z4718 u120 120),Z1241,Z1241⟩,⟨(R u45 Z2095 45),Z5588,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2969,Z6660,Z2969,Z2969⟩⟩,⟨⟨(R u14 Z466 14),Z4047,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1422,Z4848,Z1422,Z1422⟩,⟨(R (R Z2381 u78 78) u102 102),Z5710,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3074 u64 64),(R (R Z6994 u44 44) u108 108),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z921,Z4413,Z921,Z921⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5367,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2555 113),Z5968,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3331,(R Z7506 u24 24),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R (R Z7748 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R Z1119 u24 24),Z4583,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u38 Z1928 38),Z5507,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R Z2786 u102 102) u120 120),(R (R (R Z6468 u24 24) u44 44) u108 108),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z314 15),Z3876,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u93 Z1299 93),Z4788,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,Z5615,Z2171,Z2171⟩,⟨Z2991,(R Z6795 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z530 15),Z4308,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u29 Z1477 29),Z4887,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5741,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7110 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z967,Z4452,Z967,Z967⟩,⟨(R u38 Z1729 38),Z5406,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2603 113),Z6024,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3399,(R Z7572 u24 24),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R (R Z7638 u24 24) u92 92),(R u65 Z19 65)⟩,⟨Z999,Z4495,Z999,Z999⟩,⟨(R u103 Z1798 103),Z5437,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2651,(R Z6192 u92 92),Z2651,Z2651⟩⟩,⟨⟨(R Z166 u12 12),Z3756,(R (R Z7820 u44 44) u108 108),(R Z166 u12 12)⟩,⟨(R Z1169 u24 24),(R Z4679 u120 120),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2015 103),(R Z5538 u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2846,(R (R Z6542 u44 44) u108 108),Z2846,Z2846⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3997,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1369,Z4813,Z1369,Z1369⟩,⟨Z2235,Z5653,Z2235,Z2235⟩,⟨Z3021,(R (R Z6841 u44 44) u108 108),Z3021,Z3021⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4357,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1507 29),Z5322,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),(R Z5785 u120 120),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 Z3245 128),Z7249,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R Z7665 u24 24),(R u1 Z37 1)⟩,⟨Z1031,Z4527,Z1031,Z1031⟩,⟨Z1834,Z5458,Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R Z6358 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1197,Z4700,Z1197,Z1197⟩,⟨(R u38 Z2045 38),Z5576,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2946,(R (R Z6604 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z398,(R Z4034 u120 120),Z398,Z398⟩,⟨Z1406,Z4833,Z1406,Z1406⟩,⟨(R u109 Z2319 109),Z5693,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3046,(R Z6959 u24 24),Z3046,Z3046⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4381,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5347,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2527 49),(R Z5857 u120 120),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7354,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R (R (R Z7705 u44 44) u92 92) u108 108),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),Z4548,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1865 u108 108),(R Z5495 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2749,Z6432,Z2749,Z2749⟩⟩,⟨⟨Z276,Z3852,Z276,Z276⟩,⟨(R Z1252 u120 120),Z4723,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u109 Z2121 109),Z5597,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2976,(R Z6719 u24 24),Z2976,Z2976⟩⟩,⟨⟨(R Z483 u12 12),Z4262,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1431,(R Z4855 u120 120),Z1431,Z1431⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5714,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨(R u128 Z3079 128),Z7011,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z926,Z4420,Z926,Z926⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5371,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨Z2575,(R Z5982 u24 24),Z2575,Z2575⟩,⟨Z3339,(R Z7516 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3672,(R (R Z7769 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1128,Z4651,Z1128,Z1128⟩,⟨(R u38 Z1936 38),Z5516,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2792,(R Z6484 u24 24),Z2792,Z2792⟩⟩,⟨⟨(R u103 Z330 103),Z3880,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1322,(R Z4795 u120 120),Z1322,Z1322⟩,⟨(R Z2183 u108 108),Z5636,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2995,(R Z6807 u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z542 76),Z4314,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1490 93),Z4892,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u128 Z2469 128),Z5745,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7115 u24 24),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z971,Z4458,Z971,Z971⟩,⟨Z1752,Z5411,Z1752,Z1752⟩,⟨(R u113 Z2613 113),Z6064,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3424,(R (R (R Z7581 u44 44) u92 92) u108 108),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z7643 u24 24),(R u65 Z23 65)⟩,⟨Z1009,Z4504,Z1009,Z1009⟩,⟨(R u103 Z1809 103),Z5441,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2663,Z6244,Z2663,Z2663⟩⟩,⟨⟨(R u76 Z176 76),Z3761,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1180,Z4684,Z1180,Z1180⟩,⟨(R u103 Z2022 103),Z5545,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6552,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u80 Z384 80),Z4005,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1380,Z4819,Z1380,Z1380⟩,⟨(R Z2239 u108 108),(R Z5659 u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3031,Z6858,Z3031,Z3031⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4363,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1553,Z5326,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z5844,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u128 Z3291 128),(R (R Z7272 u44 44) u108 108),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R (R (R Z7670 u24 24) u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z1038,Z4533,Z1038,Z1038⟩,⟨(R Z1843 u44 44),Z5462,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2708 113),Z6378,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,Z3820,Z244,Z244⟩,⟨Z1228,Z4706,Z1228,Z1228⟩,⟨Z2049,Z5580,Z2049,Z2049⟩,⟨Z2958,(R (R Z6634 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u1 Z408 1),Z4038,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1410 u92 92),Z4837,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2323 109),(R Z5698 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3050,(R (R (R Z6975 u24 24) u44 44) u108 108),Z3050,Z3050⟩⟩,⟨⟨Z894,Z4401,Z894,Z894⟩,⟨(R u93 Z1594 93),Z5352,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),(R Z5863 u120 120),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3318,(R (R Z7378 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R (R (R Z7712 u44 44) u92 92) u108 108),(R u1 Z90 1)⟩,⟨Z1095,Z4552,Z1095,Z1095⟩,⟨(R Z1870 u108 108),(R Z5499 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u38 Z2754 38),(R (R Z6450 u24 24) u92 92),(R u38 Z2754 38),(R u38 Z2754 38)⟩⟩,⟨⟨(R Z296 u102 102),Z3860,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u29 Z1260 29),Z4728,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2136,Z5603,Z2136,Z2136⟩,⟨Z2983,(R Z6736 u24 24),Z2983,Z2983⟩⟩,⟨⟨(R u76 Z500 76),Z4286,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1439 u12 12),Z4863,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u109 Z2409 109),Z5733,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7017 u44 44) u108 108),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z932,Z4427,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5377,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),Z5996,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3355,(R (R Z7546 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R (R Z7778 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1137,(R Z4657 u120 120),Z1137,Z1137⟩,⟨(R (R u38 Z1945 38) u46 46),Z5522,(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2805,(R Z6500 u92 92),Z2805,Z2805⟩⟩,⟨⟨(R u103 Z342 103),Z3884,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1330,Z4799,Z1330,Z1330⟩,⟨Z2187,Z5641,Z2187,Z2187⟩,⟨Z2999,Z6812,Z2999,Z2999⟩⟩,⟨⟨Z554,Z4324,Z554,Z554⟩,⟨(R u93 Z1494 93),Z4896,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5749 u120 120),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3195 128),Z7150,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z981,Z4467,Z981,Z981⟩,⟨(R Z1759 u102 102),Z5419,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2617 113),(R (R Z6074 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3452,(R (R Z7590 u44 44) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R (R (R Z7653 u24 24) u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z1016,Z4510,Z1016,Z1016⟩,⟨Z1819,Z5448,Z1819,Z1819⟩,⟨Z2670,(R (R Z6268 u44 44) u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u76 Z184 76),Z3765,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1186,Z4691,Z1186,Z1186⟩,⟨(R u103 Z2027 103),Z5567,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2916,(R (R Z6574 u44 44) u108 108),Z2916,Z2916⟩⟩,⟨⟨(R u80 Z390 80),Z4023,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1384,Z4823,Z1384,Z1384⟩,⟨(R u45 Z2303 45),Z5667,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3035,(R (R Z6866 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨(R u80 Z823 80),Z4367,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u29 Z1557 29),Z5335,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2518 113),(R Z5848 u120 120),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u128 Z3297 128),Z7323,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3575,(R Z7676 u24 24),(R u65 Z62 65)⟩,⟨Z1042,(R Z4537 u120 120),Z1042,Z1042⟩,⟨Z1848,Z5470,Z1848,Z1848⟩,⟨(R u113 Z2720 113),(R Z6406 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z3827,(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨Z1233,(R Z4710 u120 120),Z1233,Z1233⟩,⟨(R (R Z2082 u102 102) u120 120),Z5584,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2962,(R (R Z6643 u44 44) u108 108),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z446 65),Z4043,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1415,Z4844,Z1415,Z1415⟩,⟨(R u109 Z2328 109),(R Z5702 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3056,(R Z6982 u92 92),Z3056,Z3056⟩⟩,⟨⟨Z906,(R Z4405 u120 120),Z906,Z906⟩,⟨(R (R Z1628 u24 24) u64 64),Z5361,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2551 113),Z5867,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3323,(R (R Z7494 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R (R Z7734 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z1114,Z4572,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5503 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2782 u120 120),(R Z6459 u24 24),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨(R u93 Z1286 93),Z4784,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2158 u44 44) u46 46),Z5607,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2987,(R Z6767 u24 24),Z2987,Z2987⟩⟩,⟨⟨Z512,(R Z4298 u120 120),Z512,Z512⟩,⟨(R u29 Z1472 29),Z4867,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2420 109),Z5737,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7088 u44 44) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z941,Z4446,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5398,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),Z6006,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3384,(R (R Z7550 u44 44) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3718,(R (R Z7798 u44 44) u108 108),Z141⟩,⟨(R Z1145 u94 94),Z4662,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u103 Z2004 103),(R Z5528 u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2829 103),(R Z6510 u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z354,Z3963,Z354,Z354⟩,⟨(R (R Z1354 u92 92) u94 94),Z4803,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2205,Z5645,Z2205,Z2205⟩,⟨Z3005,(R Z6821 u24 24),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4345,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1498 93),(R Z4900 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2497 49),Z5774,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3211,(R Z7216 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z986,Z4471,Z986,Z986⟩,⟨(R Z1763 u102 102),(R Z5427 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2639,Z6092,Z2639,Z2639⟩,⟨Z3458,Z7606,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38064 ok38064)
