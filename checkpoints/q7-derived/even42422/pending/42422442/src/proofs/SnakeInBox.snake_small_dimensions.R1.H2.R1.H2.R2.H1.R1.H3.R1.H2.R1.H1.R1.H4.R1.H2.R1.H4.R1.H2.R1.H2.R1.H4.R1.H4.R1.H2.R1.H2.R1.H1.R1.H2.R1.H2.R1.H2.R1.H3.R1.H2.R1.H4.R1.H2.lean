import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s28110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 846763051944411276) (lf 8265105198911463276568) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 43435608825863) (lf 1071975468972752984) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990887) (lf 7305658340891777351716) (lf 1990887) (lf 1990887))) (node (node (lf 13355901063) (lf 864780749122306076) (lf 13355901063) (lf 13355901063)) (node (lf 127554490237064) (lf 8265096195010743402526) (lf 127554490237064) (lf 127554490237064)) (node (lf 43435743043599) (lf 1153030365385375752) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960527) (lf 9076734940747651481668) (lf 7449960527) (lf 7449960527))) (node (node (lf 96216999387271) (lf 1008906378532118582) (lf 96216999387271) (lf 96216999387271)) (node (lf 1990835) (lf 7896161332227578953792) (lf 1990835) (lf 1990835)) (node (lf 103366625961301253300994070) (lf 7674593210272011567118) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17248813248)) (node (node (lf 30238650343447) (lf 7895981161854204739600) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564851) (lf 882790749182656534) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 135250937036836) (lf 1810635) (lf 1810635)) (lf 3350935))) (node (node (node (lf 1597575) (lf 878288798419763216) (lf 1597575) (lf 1597575)) (node (lf 999903581552459918) (lf 6715398554930970476572) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729796874311) (lf 7305577260705321746440) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 1153049058962374692) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268844169) (lf 774708756708950046) (lf 10268844169) (lf 10268844169)) (node (lf 3020251149) (lf 8265006130714777223212) (lf 3020251149) (lf 3020251149)) (node (lf 6510223377) (lf 9003083039456151584776) (lf 6510223377) (lf 6510223377)) (node (lf 16443662547) (lf 9076734941847163109446) (lf 16443662547) (lf 16443662547))) (node (node (lf 5435957263) (lf 116553870278723) (lf 5435957263) (lf 5435957263)) (node (lf 1098981675520901268) (lf 882790748243132424) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 135804116164759) (lf 7674521155976508391444) (lf 135804116164759) (lf 135804116164759)) (lf 3293449)) (node (node (lf 118209782161559) (lf 864770298527350800) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559197) (lf 14496235547) (lf 12953559197) (lf 12953559197)) (node (lf 1843421) (lf 127555697705016) (lf 1843421) (lf 1843421)) (lf 3293511))) (node (node (node (lf 4630683653) (lf 963849490866135056) (lf 4630683653) (lf 4630683653)) (node (lf 1417381) (lf 1008892084880998428) (lf 1417381) (lf 1417381)) (node (lf 99135164195684672269221896) (lf 6125057697579801018376) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 1153051258119880742) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957888517) (lf 1008913529518686238) (lf 24740957888517) (lf 24740957888517)) (node (lf 1062952877763625100) (lf 864786790799114286) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48933972254741) (lf 17181016076) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781975) (lf 8781623070961850581072) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 6346364587667236257808) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 882790748511567884) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 8707754996888236507156) (lf 6510288983) (lf 6510288983)) (lf 3440925)) (node (node (lf 31337759301641) (lf 702645109988229144) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564855) (lf 882796796832153638) (lf 1564855) (lf 1564855)) (node (lf 1826975) (lf 127556637229126) (lf 1826975) (lf 1826975)) (lf 3359063))) (node (node (node (lf 2617319431) (lf 954846689523949592) (lf 2617319431) (lf 2617319431)) (node (lf 15503581351) (lf 7895990176750040891422) (lf 15503581351) (lf 15503581351)) (node (lf 14832771213) (lf 1153022668803866632) (lf 14832771213) (lf 14832771213)) (node (lf 860233) (lf 9076770962947600744504) (lf 860233) (lf 860233))) (node (node (lf 11610988677) (lf 1008900880973791267) (lf 11610988677) (lf 11610988677)) (node (lf 4362461229) (lf 7822284278442500816950) (lf 4362461229) (lf 4362461229)) (node (lf 134705007206597) (lf 8781325797102559870990) (lf 134705007206597) (lf 134705007206597)) (node (lf 1693418338057388088) (lf 1153051262549065832) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 14295408787) (lf 8264843985735028801552) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 891797947900542990) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509721) (lf 9076626829067826954262) (lf 123709622509721) (lf 123709622509721)) (lf 3211559)) (node (node (lf 119309428007049) (lf 783709903281045528) (lf 119309428007049) (lf 119309428007049)) (node (lf 680003) (lf 1071964473856475204) (lf 680003) (lf 680003)) (node (lf 1013431976714764496) (lf 135254426697816) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473761)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 8117414155484147122316) (lf 711654508266242076) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 98531217821732469624815622) (lf 1099009161364930670) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925315) (lf 1153022670682914852) (lf 1925315) (lf 1925315))) (node (node (lf 40133852274697) (lf 107212853280796) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 783720898397323308) (lf 1400875) (lf 1400875)) (node (lf 100949364581849158054887438) (lf 8781587002582412951560) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040911023) (lf 8781623064364780814404) (lf 16040911023) (lf 16040911023))) (node (node (lf 6420178585566483398790) (lf 105557948653632) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16443187379) (lf 1008922871206674504) (lf 16443187379) (lf 16443187379)) (node (lf 103367511432038389123694614) (lf 7674728318260832927758) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3227907)) (node (node (lf 30238650327059) (lf 783705504831881232) (lf 30238650327059) (lf 30238650327059)) (node (lf 1466523) (lf 1044920335768289302) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 108862791794726) (lf 1826971) (lf 1826971)) (lf 3506497))) (node (node (node (lf 1335443) (lf 783715955024183312) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 7822203199355556839452) (lf 352291) (lf 352291)) (node (lf 57729259986953) (lf 8707538817509052563464) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 7305793449980110340134) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 819744752982736926) (lf 2885787659) (lf 2885787659)) (node (lf 7315234829) (lf 1008900880974020652) (lf 7315234829) (lf 7315234829)) (node (lf 5839167571) (lf 81373255860236) (lf 5839167571) (lf 5839167571)) (node (lf 1108019665060905138) (lf 8781623065464292442182) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 5435957257) (lf 123151745351747) (lf 5435957257) (lf 5435957257)) (node (lf 1499191) (lf 1044920334828765192) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 118757188632596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195149)) (node (node (lf 118208171532423) (lf 79170072281104) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 15973179502) (lf 1564735) (lf 1564735)) (node (lf 1810589) (lf 17181376568) (lf 1810589) (lf 1810589)) (lf 3424585))) (node (node (node (lf 11074084997) (lf 734172511369134104) (lf 11074084997) (lf 11074084997)) (node (lf 1876133) (lf 6715389548831227346974) (lf 1876133) (lf 1876133)) (node (lf 1925323) (lf 8781388844198808289288) (lf 1925323) (lf 1925323)) (node (lf 16040927463) (lf 8781532985775163473976) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731940491) (lf 864785697394393132) (lf 9731940491) (lf 9731940491)) (node (lf 7449468967) (lf 8265006131814288850990) (lf 7449468967) (lf 7449468967)) (node (lf 102762089264516544363790356) (lf 7969732107153134878732) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913385) (lf 8707908152260916215888) (lf 7986913385) (lf 7986913385))) (node (node (lf 7748434236364146507923) (lf 684626313029550096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 1044920335097200652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401625) (lf 108861718052886) (lf 5973401625) (lf 5973401625)) (lf 3359007)) (node (node (lf 48929945329673) (lf 711652308840333336) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 1071947981182058534) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 17181491270) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490135))) (node (node (node (lf 4764852231) (lf 734173611149213724) (lf 4764852231) (lf 4764852231)) (node (lf 12416508069) (lf 8264961087021922041886) (lf 12416508069) (lf 12416508069)) (node (lf 15906414733) (lf 8560172030501967134728) (lf 15906414733) (lf 15906414733)) (node (lf 16040943819) (lf 9076897063737167347768) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603766799) (lf 819750800632234030) (lf 25840603766799) (lf 25840603766799)) (node (lf 532527) (lf 1008906378532159542) (lf 532527) (lf 532527)) (node (lf 9003002018649834406084) (lf 108861181181966) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 208914457788476)) (node (node (lf 10268876933) (lf 7084261372214724771856) (lf 10268876933) (lf 10268876933)) (node (lf 12953526425) (lf 1071941932995690510) (lf 12953526425) (lf 12953526425)) (node (lf 119311374647448) (lf 8707800033984021921814) (lf 119311374647448) (lf 119311374647448)) (lf 3326247)) (node (node (lf 7969822186296669536392) (lf 819738699897421848) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1728707) (lf 936857584546742342) (lf 1728707) (lf 1728707)) (node (lf 1153045214430691536) (lf 134155988795496) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3309923)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 10551960982613777399830) (lf 6420241642551826022428) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 126457193447558) (lf 78074452492296) (lf 126457193447558) (lf 126457193447558)) (node (lf 8929278100447367282850) (lf 9002893903664964468772) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205143287027277830) (lf 954852741669879836) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745468587) (lf 7084369473998944649260) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 8560262102494514708488) (lf 1712209) (lf 1712209)) (node (lf 7449944145) (lf 1153051260133146692) (lf 7449944145) (lf 7449944145))) (node (node (lf 783713206245908614) (lf 954868679756505152) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16443220153) (lf 1008923970718318670) (lf 16443220153) (lf 16443220153)) (node (lf 122610110881991) (lf 9002947934765865107470) (lf 122610110881991) (lf 122610110881991)) (lf 3416479)) (node (node (lf 87421443301523) (lf 8264925050528321617936) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575917) (lf 11007123492) (lf 4362575917) (lf 4362575917)) (node (lf 999920077649821850) (lf 129753513033766) (lf 999920077649821850) (lf 999920077649821850)) (lf 3195205))) (node (node (node (lf 872488965) (lf 864780748316999696) (lf 872488965) (lf 872488965)) (node (lf 1400995) (lf 819740898920677404) (lf 1400995) (lf 1400995)) (node (lf 57730333745221) (lf 108860778528776) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547845) (lf 7674737338654227218470) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 107212987498526) (lf 9597722763) (lf 9597722763)) (node (lf 130304812884133) (lf 7896161321232462676012) (lf 130304812884133) (lf 130304812884133)) (node (lf 16309199059) (lf 107761535320076) (lf 16309199059) (lf 16309199059)) (node (lf 958549) (lf 8781695123058330501190) (lf 958549) (lf 958549))) (node (node (lf 114908697043081) (lf 123151745400899) (lf 114908697043081) (lf 114908697043081)) (node (lf 30239992635415) (lf 140747891343368) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 17181081620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211535)) (node (node (lf 7896026205551489900690) (lf 963849490866487312) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228309023) (lf 2097307) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 127556503011396) (lf 6376054863) (lf 6376054863)) (lf 3408207))) (node (node (node (lf 13221601413) (lf 774708756306296856) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199943) (lf 7822194193255813709854) (lf 30239724199943) (lf 30239724199943)) (node (lf 14027415693) (lf 7674593206973476683784) (lf 14027415693) (lf 14027415693)) (node (lf 16577847527) (lf 8707755016679445807160) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321394720901) (lf 107213927022636) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 1008901980485648430) (lf 131403384971407) (lf 131403384971407)) (node (lf 119311307530389) (lf 7969876222341210996748) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986815033) (lf 1153051260938453072) (lf 7986815033) (lf 7986815033))) (node (node (lf 15944596496389) (lf 8264825971336519286800) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953558553) (lf 140747891376140) (lf 35737953558553) (lf 35737953558553)) (node (lf 48933972287513) (lf 135249997512726) (lf 48933972287513) (lf 48933972287513)) (lf 3522847)) (node (node (lf 10330573028832560988168) (lf 7084324427007554584600) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1153027620231151800) (lf 882806692436803640) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123710025179345) (lf 130855843250256) (lf 123710025179345) (lf 123710025179345)) (lf 3440987))) (node (node (node (lf 9597689991) (lf 774704902311346204) (lf 9597689991) (lf 9597689991)) (node (lf 15637880999) (lf 7896071241543333707806) (lf 15637880999) (lf 15637880999)) (node (lf 1062963874826322060) (lf 9076680864566774104072) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 893035) (lf 9002902928456405270596) (lf 893035) (lf 893035))) (node (node (lf 43432789794827) (lf 95662344003630) (lf 43432789794827) (lf 43432789794827)) (node (lf 368657) (lf 8265105215404137693238) (lf 368657) (lf 368657)) (node (lf 9003002017000365523092) (lf 129751902421006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249001663)) (node (node (lf 117108525670533) (lf 7895918111459421437968) (lf 117108525670533) (lf 117108525670533)) (node (lf 499763) (lf 9932333076) (lf 499763) (lf 499763)) (node (lf 761939) (lf 91270471270436) (lf 761939) (lf 761939)) (lf 3162419)) (node (node (lf 253979) (lf 7896071238244798824472) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 1107994370387132486) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942147) (lf 134156257230956) (lf 942147) (lf 942147)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 684626312694005776) (lf 1597573) (lf 1597573)) (node (lf 122606218043535) (lf 774704903049543708) (lf 122606218043535) (lf 122606218043535)) (node (lf 48933166964805) (lf 8707502788712033533960) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 9002902910864219226148) (lf 7315693637) (lf 7315693637))) (node (node (lf 10268778631) (lf 963877533110681628) (lf 10268778631) (lf 10268778631)) (node (lf 15772016811) (lf 864785691287486508) (lf 15772016811) (lf 15772016811)) (node (lf 53331750412305) (lf 1153049057083326472) (lf 53331750412305) (lf 53331750412305)) (node (lf 893009) (lf 8560226107782356140102) (lf 893009) (lf 893009))) (node (node (lf 1140973581) (lf 1008913531800387648) (lf 1140973581) (lf 1140973581)) (node (lf 16443220117) (lf 10402988040) (lf 16443220117) (lf 16443220117)) (node (lf 119311441649815) (lf 9002983963562884136974) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 100615985504407) (lf 7822239221555506102288) (lf 100615985504407) (lf 100615985504407)) (node (lf 499757) (lf 13153894427) (lf 499757) (lf 499757)) (node (lf 761941) (lf 107764488110136) (lf 761941) (lf 761941)) (lf 3342661))) (node (node (node (lf 1409392645) (lf 107212047974416) (lf 1409392645) (lf 1409392645)) (node (lf 1315106069726666786) (lf 7822284264148849655836) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 48933703852041) (lf 129751499767816) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 8781587019075087368230) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 954870333990141982) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 819750794525327406) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309182611) (lf 127552744914956) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 1153051260267364422) (lf 2023543) (lf 2023543))) (node (node (lf 114358941237384) (lf 1008922877850550356) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407855638) (lf 10403020812) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 7674728321559367811092) (lf 48934106603593) (lf 48934106603593)) (lf 3162391)) (node (node (lf 1253401) (lf 8265105194513416765456) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 1044925283906158628) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 135253084520516) (lf 1843423) (lf 1843423)) (lf 3375445))) (node (node (node (lf 7231862348606289805445) (lf 819738699561877528) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144907794593103878) (lf 7084333437505344225310) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832771269) (lf 1153012773199069192) (lf 14832771269) (lf 14832771269)) (node (lf 16577781927) (lf 8707800052675719594040) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537279629) (lf 954857689941966892) (lf 10537279629) (lf 10537279629)) (node (lf 1071952929991475342) (lf 7896161322331974303790) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 121510599237781) (lf 1153051256375050252) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852466233) (lf 9003074076237361938520) (lf 7852466233) (lf 7852466233))) (node (node (lf 10268876947) (lf 7084252365015470014480) (lf 10268876947) (lf 10268876947)) (node (lf 1405158271937331224) (lf 738675560569667598) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510288921) (lf 8781397859094644441110) (lf 6510288921) (lf 6510288921)) (lf 3260709)) (node (node (lf 119307280507017) (lf 8264916047727113371672) (lf 119307280507017) (lf 119307280507017)) (node (lf 1597507) (lf 891820488761327684) (lf 1597507) (lf 1597507)) (node (lf 141302345474265) (lf 127557845188696) (lf 141302345474265) (lf 141302345474265)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 878297595318222876) (lf 10134610055) (lf 10134610055)) (node (lf 15637717129) (lf 954849988058923038) (lf 15637717129) (lf 15637717129)) (node (lf 52232238784583) (lf 8560181037701221892104) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906726061) (lf 8560226106682844512324) (lf 15906726061) (lf 15906726061))) (node (node (lf 81605370723237347941498886) (lf 864791188510081078) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3691405331) (lf 1008911876090298432) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 6125057700878335901710) (lf 48934106488855) (lf 48934106488855)) (lf 140753998954686)) (node (node (lf 1237015) (lf 7084324422609508073488) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 936833944576983060) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 114360215797796) (lf 680011) (lf 680011)) (lf 3359035)) (node (node (lf 1269899) (lf 963853888912949272) (lf 1269899) (lf 1269899)) (node (lf 15369543813) (lf 1071971070926241872) (lf 15369543813) (lf 15369543813)) (node (lf 1990885) (lf 17181818990) (lf 1990885) (lf 1990885)) (lf 3408249))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 990878240020267148) (lf 6346391615862070296604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687948871) (lf 1071984265065775208) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892547) (lf 7231952429390097743908) (lf 1892547) (lf 1892547))) (node (node (lf 13356032135) (lf 864776894858919964) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279761125512) (lf 8265105202209998159902) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 61028197523471) (lf 7969930263337716285448) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449927759) (lf 1153035866970128452) (lf 7449927759) (lf 7449927759))) (node (node (lf 96217938927759) (lf 1008913531129298998) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282388627) (lf 8265105220901695832128) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 7969741115451901263886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162371)) (node (node (lf 47830836387863) (lf 8264916043329066860560) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564843) (lf 891797948437413910) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 17181212708) (lf 1810587) (lf 1810587)) (lf 3375425))) (node (node (node (lf 1204363) (lf 774708755769425936) (lf 1204363) (lf 1204363)) (node (lf 8191210140077751713934) (lf 7084333436405832597532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453641) (lf 7674512142180183867400) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 1153051257985663012) (lf 15906709733) (lf 15906709733))) (node (node (lf 684626317392527492) (lf 774706001822973982) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4094009381) (lf 94563235069996) (lf 4094009381) (lf 4094009381)) (node (lf 15101206673) (lf 1153052355618258952) (lf 15101206673) (lf 15101206673)) (node (lf 16443662515) (lf 1153035867104346182) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957193) (lf 116561319460936) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476094877844) (lf 891797947497889800) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 135804653068487) (lf 8707538824106122330132) (lf 135804653068487) (lf 135804653068487)) (lf 3326217)) (node (node (lf 100615985488019) (lf 7822284257551779889168) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548461) (lf 14496784472) (lf 1548461) (lf 1548461)) (node (lf 15101304989) (lf 129754720993336) (lf 15101304989) (lf 15101304989)) (lf 3342663))) (node (node (node (lf 4630814725) (lf 963849490866397200) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 954848888547295260) (lf 11611185285) (lf 11611185285)) (node (lf 99135754527527676485861384) (lf 7305649318299359805448) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7986798663) (lf 7305793459875714990136) (lf 7986798663) (lf 7986798663))) (node (node (lf 9887652990688889487364) (lf 783720896249823267) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 864786791201767470) (lf 1433647) (lf 1433647)) (node (lf 64327403610133) (lf 6789140486433576091660) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577781943) (lf 9002983999846767853648) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 6420151563962208682000) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 891797947766325260) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 8707800032884510294036) (lf 53332287348761) (lf 53332287348761)) (lf 3473693)) (node (node (lf 48929945346057) (lf 8264843990133075312664) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819226783) (lf 891803996086911014) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 129755660517446) (lf 1843297) (lf 1843297)) (lf 3408215))) (node (node (node (lf 4764803079) (lf 963853888912908312) (lf 4764803079) (lf 4764803079)) (node (lf 12282290311) (lf 8264925058224903012382) (lf 12282290311) (lf 12282290311)) (node (lf 15906513037) (lf 7305793433487435923464) (lf 15906513037) (lf 15906513037)) (node (lf 15638249700) (lf 8707908139066776682552) (lf 15638249700) (lf 15638249700))) (node (node (lf 11611119757) (lf 1008900885470511148) (lf 11611119757) (lf 11611119757)) (node (lf 3154485265) (lf 7896071254737473241142) (lf 3154485265) (lf 3154485265)) (node (lf 121510330671253) (lf 90169483231246) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693417238545760312) (lf 1153052362329145452) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 86321931657349) (lf 6346391609265000529936) (lf 86321931657349) (lf 86321931657349)) (node (lf 106115288719513) (lf 936833944174329870) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622493337) (lf 7674728322658879438870) (lf 123709622493337) (lf 123709622493337)) (lf 3227943)) (node (node (lf 828746454143238280) (lf 7822203197156533583896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1614019) (lf 1098986071620747332) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942040) (lf 17181638744) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490145)))) (node (node (node (node (lf 548875) (lf 3416479) (lf 548875) (lf 548875)) (node (lf 1302559) (lf 7822131141761518780444) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1108016360619688046) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925283) (lf 7305793448880598712356) (lf 1925283) (lf 1925283))) (node (node (lf 9739988966106397196292) (lf 89620667285532) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154485291) (lf 7822203208151649861676) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465358) (lf 9002947931467330224136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131407344877742) (lf 1153040265016705092) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 711647915559436422) (lf 107215269199936) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12013838485) (lf 1008923970718318664) (lf 12013838485) (lf 12013838485)) (node (lf 119311441748167) (lf 7969930266636251168782) (lf 119311441748167) (lf 119311441748167)) (lf 3260675)) (node (node (lf 47832446984211) (lf 783705505234534416) (lf 47832446984211) (lf 47832446984211)) (node (lf 1400987) (lf 1071941933532561430) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 114360350015526) (lf 1728715) (lf 1728715)) (lf 3522881))) (node (node (node (lf 1597587) (lf 783705504496336912) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 7895990175650529263644) (lf 417827) (lf 417827)) (node (lf 48933703852101) (lf 90169080578056) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443613413) (lf 7674728331454972461094) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033271307) (lf 819741998096760862) (lf 5033271307) (lf 5033271307)) (node (lf 59926403915789) (lf 954857684640317484) (lf 59926403915789) (lf 59926403915789)) (node (lf 7718232147) (lf 90169349013516) (lf 7718232147) (lf 7718232147)) (node (lf 2007157) (lf 9076770970644182138950) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 123158389325896) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 1071941932593037320) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 127553281785876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3244301)) (node (node (lf 118209782210711) (lf 963849490866438160) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 16375832692) (lf 4362592311) (lf 4362592311)) (node (lf 6510338135) (lf 108864805060676) (lf 6510338135) (lf 6510338135)) (lf 3457353))) (node (node (node (lf 13221568645) (lf 702645109250031640) (lf 13221568645) (lf 13221568645)) (node (lf 11611185285) (lf 7084324430306089467934) (lf 11611185285) (lf 11611185285)) (node (lf 1663115) (lf 9002749773083725561864) (lf 1663115) (lf 1663115)) (node (lf 16577798375) (lf 1153029269094957112) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049483) (lf 94562832187427) (lf 95118293049483) (lf 95118293049483)) (node (lf 7449468943) (lf 95662746697774) (lf 7449468943) (lf 7449468943)) (node (lf 102762974726248130400632852) (lf 9002749775282748817420) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913369) (lf 8781695128555888640080) (lf 7986913369) (lf 7986913369))) (node (node (lf 1220629) (lf 684626313432203280) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1071941932861472780) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288981) (lf 114359276273686) (lf 6510288981) (lf 6510288981)) (lf 3408159)) (node (node (lf 48932092846101) (lf 711652309242986520) (lf 48932092846101) (lf 48932092846101)) (node (lf 1441187619047702584) (lf 1098969578946330662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1585320401457348688) (lf 118761215164496) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3539287))) (node (node (node (lf 2617434119) (lf 711654507528044572) (lf 2617434119) (lf 2617434119)) (node (lf 11208532105) (lf 864777994706092062) (lf 11208532105) (lf 11208532105)) (node (lf 15906611341) (lf 8707745983091911983112) (lf 15906611341) (lf 15906611341)) (node (lf 16040943787) (lf 7674737355146901635140) (lf 16040943787) (lf 16040943787))) (node (node (lf 43432789811215) (lf 864786796906020910) (lf 43432789811215) (lf 43432789811215)) (node (lf 385041) (lf 963870381587415094) (lf 385041) (lf 385041)) (node (lf 8117540287063797563540) (lf 114358739402766) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1711431637323710524)) (node (node (lf 117108257235077) (lf 711647910793822224) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515673) (lf 1098963530759962638) (lf 1515673) (lf 1515673)) (node (lf 123159866687640) (lf 9002947939163911618582) (lf 123159866687640) (lf 123159866687640)) (lf 3260715)) (node (node (lf 972878684850667656) (lf 8264961083723387158552) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1613893) (lf 972886381565771846) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 135255500439656) (lf 843877) (lf 843877)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777399822) (lf 6715389547731715719196) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1035945575395639430) (lf 6051171642093026263048) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 1153029267752779812) (lf 1876069) (lf 1876069))) (node (node (lf 9740205143287027277828) (lf 954848888547205148) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 11611234443) (lf 819749695013699628) (lf 11611234443) (lf 11611234443)) (node (lf 5436465225) (lf 8707836055084459556872) (lf 5436465225) (lf 5436465225)) (node (lf 909417) (lf 1153052359644790852) (lf 909417) (lf 909417))) (node (node (lf 783713206178758790) (lf 963875879145463872) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12416491669) (lf 698134917183275016) (lf 12416491669) (lf 12416491669)) (node (lf 135804653084887) (lf 8560262105793049591822) (lf 135804653084887) (lf 135804653084887)) (lf 3449251)) (node (node (lf 100615582834835) (lf 7084369458605781860368) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575901) (lf 11141341222) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 130853024677926) (lf 6510321749) (lf 6510321749)) (lf 3227973))) (node (node (node (lf 1409359877) (lf 864770297789153296) (lf 1409359877) (lf 1409359877)) (node (lf 1466531) (lf 8264961085922410414108) (lf 1466531) (lf 1466531)) (node (lf 48933166948361) (lf 114358336749576) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 7969885243834116915238) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 86866653634590) (lf 13624254603) (lf 13624254603)) (node (lf 130303739076749) (lf 8265096202707324796972) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 108861046964236) (lf 14295916691) (lf 14295916691)) (node (lf 16443662549) (lf 1153049061244076102) (lf 16443662549) (lf 16443662549))) (node (node (lf 79724123619464) (lf 123158389325902) (lf 79724123619464) (lf 79724123619464)) (node (lf 34638307581975) (lf 698136016963354636) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 7305649324896429572116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303)) (node (node (lf 7896026202252887867526) (lf 1008885487811280912) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228243487) (lf 747687708499165220) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 129755526299716) (lf 6376054815) (lf 6376054815)) (lf 3440975))) (node (node (node (lf 11074183301) (lf 878296495538143256) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 7895981169550786134046) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906463941) (lf 7969741112153366380552) (lf 15906463941) (lf 15906463941)) (node (lf 16040911047) (lf 9076689898154307928120) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743109) (lf 94568939372588) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 954858784151945262) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470319301) (lf 7969885229540465754124) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986683961) (lf 9076870055333542608976) (lf 7986683961) (lf 7986683961))) (node (node (lf 46731190542357) (lf 5829873768000938803216) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362543159) (lf 698139315632504846) (lf 4362543159) (lf 4362543159)) (node (lf 5973385241) (lf 17181098006) (lf 5973385241) (lf 5973385241)) (lf 3178789)) (node (node (lf 84122774184073) (lf 774702703623634968) (lf 84122774184073) (lf 84122774184073)) (node (lf 140750441922748) (lf 936849887965347896) (lf 140750441922748) (lf 140750441922748)) (node (lf 141302345490649) (lf 134154378182736) (lf 141302345490649) (lf 141302345490649)) (lf 3473755))) (node (node (node (lf 10134560903) (lf 878296495806578716) (lf 10134560903) (lf 10134560903)) (node (lf 15637733513) (lf 8265006123018195828766) (lf 15637733513) (lf 15637733513)) (node (lf 1062970472298791052) (lf 1153029265873731592) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7315742765) (lf 9076689904751377694788) (lf 7315742765) (lf 7315742765))) (node (node (lf 43432789794823) (lf 95668451000366) (lf 43432789794823) (lf 43432789794823)) (node (lf 532497) (lf 105558351347776) (lf 532497) (lf 532497)) (node (lf 9003002018649834291348) (lf 130851414065166) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17248936159)) (node (node (lf 14295474325) (lf 8264852992934283558928) (lf 14295474325) (lf 14295474325)) (node (lf 516139) (lf 747682760227078164) (lf 516139) (lf 516139)) (node (lf 778323) (lf 101166076067876) (lf 778323) (lf 778323)) (lf 3359031)) (node (node (lf 1286299) (lf 8265006119719660945432) (lf 1286299) (lf 1286299)) (node (lf 11953940565910645915652) (lf 140750777180230) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 106994141370981130044981282) (lf 135255768875116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457393)))) (node (node (node (node (lf 1138823) (lf 734172510832263184) (lf 1138823) (lf 1138823)) (node (lf 855771350710796430) (lf 7822194192156302082076) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259987013) (lf 9002650693891923230728) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 8560262117887677497380) (lf 7315693605) (lf 7315693605))) (node (node (lf 84122371432581) (lf 1008895937198424092) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633859947400709554314) (lf 864785691690139692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465169) (lf 8781713103371979554824) (lf 5436465169) (lf 5436465169)) (node (lf 860241) (lf 8707800060372300988486) (lf 860241) (lf 860241))) (node (node (lf 44531361898509) (lf 10939383880) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443023509) (lf 738675560167014408) (lf 16443023509) (lf 16443023509)) (node (lf 135804250415255) (lf 9076770939857856561166) (lf 135804250415255) (lf 135804250415255)) (lf 3383707)) (node (node (lf 118208171548823) (lf 7896026197850478526480) (lf 118208171548823) (lf 118208171548823)) (node (lf 499741) (lf 13154607172) (lf 499741) (lf 499741)) (node (lf 6241820701) (lf 108863999754296) (lf 6241820701) (lf 6241820701)) (lf 3162439))) (node (node (node (lf 2483134469) (lf 79170072240144) (lf 2483134469) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 7896071240443822080028) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 134149546344456) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1153035864956862502) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 963857187447791646) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 819750794927980590) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8929188018558074372242) (lf 129751768203276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986667575) (lf 1153052359779008582) (lf 7986667575) (lf 7986667575))) (node (node (lf 114358941221000) (lf 1008923970718318659) (lf 114358941221000) (lf 114358941221000)) (node (lf 101717107957911) (lf 738675560435449868) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401685) (lf 8707745989688981749780) (lf 5973401685) (lf 5973401685)) (lf 3424537)) (node (node (lf 13745439023113) (lf 6346382606463792283672) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581247) (lf 1071946881670430756) (lf 1581247) (lf 1581247)) (node (lf 15101321375) (lf 17181474884) (lf 15101321375) (lf 15101321375)) (lf 3391829))) (node (node (node (lf 1105927) (lf 864774695835664408) (lf 1105927) (lf 1105927)) (node (lf 10847144912192639614982) (lf 783713201413275678) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15906513093) (lf 7231952413996934955016) (lf 15906513093) (lf 15906513093)) (node (lf 15503777959) (lf 8781587028970692018232) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611021453) (lf 954857684640227372) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176664260750) (lf 8265105211006091182126) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704738771141) (lf 7674512145478718750734) (lf 134704738771141) (lf 134704738771141)) (node (lf 7047159865) (lf 1153051261475323992) (lf 7047159865) (lf 7047159865))) (node (node (lf 117108257235091) (lf 702640711539064848) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953526455) (lf 747682759824424974) (lf 12953526455) (lf 12953526455)) (node (lf 5973286937) (lf 7305739397988488773654) (lf 5973286937) (lf 5973286937)) (lf 3309861)) (node (node (lf 119309428007063) (lf 6715398552731947221016) (lf 119309428007063) (lf 119309428007063)) (node (lf 565315) (lf 936856485035114564) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 129756868477016) (lf 141302345474257) (lf 141302345474257)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 819744752848519196) (lf 11208351879) (lf 11208351879)) (node (lf 15637880969) (lf 963857187447881758) (lf 15637880969) (lf 15637880969)) (node (lf 61028331806791) (lf 8707754990291166740488) (lf 61028331806791) (lf 61028331806791)) (node (lf 15906676909) (lf 8707800059272789360708) (lf 15906676909) (lf 15906676909))) (node (node (lf 87420906365067) (lf 100060793167926) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920813158002606098) (lf 954868679756595264) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 65426915254295) (lf 7305649321597894688782) (lf 65426915254295) (lf 65426915254295)) (lf 140753462083774)) (node (node (lf 17044108140563) (lf 774698305577123856) (lf 17044108140563) (lf 17044108140563)) (node (lf 1548467) (lf 1044920335634071572) (lf 1548467) (lf 1548467)) (node (lf 12765570287955020955674) (lf 118758262374436) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3391803)) (node (node (lf 1286173) (lf 1008889885857742872) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 1107999867945271376) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876163) (lf 135256305746036) (lf 1876163) (lf 1876163)) (lf 3424633))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 990895282651873428) (lf 6420178592157042720796) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98530627489893313900199942) (lf 1108013062084804712) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892515) (lf 7305739405685070168100) (lf 1892515) (lf 1892515))) (node (node (lf 7305658333200028598407) (lf 89620667236380) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127555698213000) (lf 7084333445201925619756) (lf 127555698213000) (lf 127555698213000)) (node (lf 100949364644900102929465414) (lf 8560226073697495678984) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449731119) (lf 8560262135479863541828) (lf 7449731119) (lf 7449731119))) (node (node (lf 96217938911371) (lf 105557948629027) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 117653516173384) (lf 16308953267) (lf 16308953267)) (node (lf 103367511405016791359471638) (lf 7969822180245194080270) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3195139)) (node (node (lf 30238247673863) (lf 6715398548333900709904) (lf 30238247673863) (lf 30238247673863)) (node (lf 1564827) (lf 936833944711200790) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 101166210285606) (lf 1827027) (lf 1827027)) (lf 3408193))) (node (node (node (lf 1335435) (lf 774698305241579536) (lf 1335435) (lf 1335435)) (node (lf 303139) (lf 783712101901647900) (lf 303139) (lf 303139)) (node (lf 57730333745223) (lf 8707529810309797806088) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443580645) (lf 1153052357497307172) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 878296495940796446) (lf 1138699) (lf 1138699)) (node (lf 3020201997) (lf 954857684640268332) (lf 3020201997) (lf 3020201997)) (node (lf 15034097808) (lf 1153055654153191432) (lf 15034097808) (lf 15034097808)) (node (lf 16577880275) (lf 8560262136579375169606) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 117653516124227) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098981675118133396) (lf 936833943771676680) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 122609976533143) (lf 107762072190996) (lf 122609976533143) (lf 122609976533143)) (lf 3457291)) (node (node (lf 118208171532435) (lf 7896071233846752313360) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548445) (lf 15570526312) (lf 1548445) (lf 1548445)) (node (lf 1810645) (lf 134152767569976) (lf 1810645) (lf 1810645)) (lf 3375433))) (node (node (node (lf 9463472261) (lf 1008885487811190800) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 1008892084881047580) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 7969732104954111623176) (lf 1663051) (lf 1663051)) (node (lf 7986798631) (lf 7674728341350577111096) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720907) (lf 783720904101576748) (lf 86321394720907) (lf 86321394720907)) (node (lf 3154468879) (lf 7822284274044454305838) (lf 3154468879) (lf 3154468879)) (node (lf 64327135043605) (lf 7305649320498383061004) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 9076770976141740277840) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 6715299469142098378768) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 936833944040112140) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401673) (lf 9076734914359372414996) (lf 5973401673) (lf 5973401673)) (lf 3490077)) (node (node (lf 48932092846103) (lf 6420178589958019465240) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564847) (lf 936839992360697894) (lf 1564847) (lf 1564847)) (node (lf 53332555800657) (lf 134153707094086) (lf 53332555800657) (lf 53332555800657)) (lf 3424599))) (node (node (node (lf 1543626759) (lf 1008889885857701912) (lf 1543626759) (lf 1543626759)) (node (lf 100617059360903) (lf 7084369466302363254814) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611397) (lf 7674728314962298044424) (lf 15906611397) (lf 15906611397)) (node (lf 13355938164705535279146) (lf 1153049060304551992) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 6346382602072256233604) (lf 1008900880973979692) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 385069) (lf 8265006136212335362102) (lf 385069) (lf 385069)) (node (lf 134705007206549) (lf 91268994875406) (lf 134705007206549) (lf 134705007206549)) (node (lf 208914994790492) (lf 1153055660864077932) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10537345173) (lf 6420178585559972954128) (lf 10537345173) (lf 10537345173)) (node (lf 12416639129) (lf 972862741193359374) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905638552) (lf 8707745990788493377558) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3260711)) (node (node (lf 972861642219094152) (lf 7895990173451506008088) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630403) (lf 1107993270875504708) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942032) (lf 129757942218856) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3441021) (lf 548883) (lf 548883)) (node (lf 10551816850382935736334) (lf 7895918118056491204636) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 126458200121538) (lf 76974940848136) (lf 126458200121538) (lf 126458200121538)) (node (lf 1990851) (lf 7969876235535350530084) (lf 1990851) (lf 1990851))) (node (node (lf 9740205138888510980100) (lf 85767142006812) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468875) (lf 7895990184446622285868) (lf 3154468875) (lf 3154468875)) (node (lf 100949364644900102929432590) (lf 9076734907762302648328) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449976937) (lf 1153049061109858372) (lf 7449976937) (lf 7449976937))) (node (node (lf 783705509597364358) (lf 105558351282211) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16443138213) (lf 963886874261880910) (lf 16443138213) (lf 16443138213)) (node (lf 135804250415315) (lf 8707800029585975410702) (lf 135804250415315) (lf 135804250415315)) (lf 3293443)) (node (node (lf 47832447049751) (lf 7822203192758487072784) (lf 47832447049751) (lf 47832447049751)) (node (lf 855787295240175770) (lf 1098963531296833558) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728667) (lf 118758396592166) (lf 1728667) (lf 1728667)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 878297594512916496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351843) (lf 8264925057125391384604) (lf 1351843) (lf 1351843)) (node (lf 57729796874309) (lf 91268592222216) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 7969876236634862157862) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033287691) (lf 864777994370547742) (lf 5033287691) (lf 5033287691)) (node (lf 130303739125925) (lf 963864884029276204) (lf 130303739125925) (lf 130303739125925)) (node (lf 102158438002440724053245970) (lf 91268860657676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 958579) (lf 1153040265150922822) (lf 958579) (lf 958579))) (node (node (lf 114908697059469) (lf 116553870327875) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424767508519) (lf 1098963530357309448) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571222) (lf 134150351650836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3293453)) (node (node (lf 6715326495144419672198) (lf 1008885487811231760) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592303) (lf 16509747227) (lf 4362592303) (lf 4362592303)) (node (lf 6510338127) (lf 114362363281476) (lf 6510338127) (lf 6510338127)) (lf 3539273))) (node (node (node (lf 10000375941) (lf 878287699444989976) (lf 10000375941) (lf 10000375941)) (node (lf 15369347237) (lf 774706002158518302) (lf 15369347237) (lf 15369347237)) (node (lf 14027415749) (lf 1153011673687425032) (lf 14027415749) (lf 14027415749)) (node (lf 15638257863) (lf 7674737348549831868472) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246859) (lf 94568939323436) (lf 10537246859) (lf 10537246859)) (node (lf 61026049777679) (lf 954858784151896110) (lf 61026049777679) (lf 61026049777679)) (node (lf 119311307530437) (lf 7969741114352389636108) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913337) (lf 8781713142954398154832) (lf 7986913337) (lf 7986913337))) (node (node (lf 15944596496403) (lf 7822104113566684741648) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 1098963530625744908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 118757322850326) (lf 53332287332377) (lf 53332287332377)) (lf 3440927)) (node (node (lf 48932092846089) (lf 8264852997332330070040) (lf 48932092846089) (lf 48932092846089)) (node (lf 106115624304824) (lf 1107976778201088038) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457315920) (lf 127557308317776) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359067))) (node (node (node (lf 4764917767) (lf 878288799225069596) (lf 4764917767) (lf 4764917767)) (node (lf 15637733541) (lf 864777995108745246) (lf 15637733541) (lf 15637733541)) (node (lf 1062970472298791108) (lf 8781532959386884407304) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 1071986469458493610) (lf 7969885260326791331908) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 43433863553039) (lf 95662343831587) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362444817) (lf 1008906378532208694) (lf 4362444817) (lf 4362444817)) (node (lf 9003002018649834406036) (lf 118756785979406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17249001711)) (node (node (lf 14295441557) (lf 711647911196475408) (lf 14295441557) (lf 14295441557)) (node (lf 12953526425) (lf 1107970730014720014) (lf 12953526425) (lf 12953526425)) (node (lf 123159866671256) (lf 8707836062781040951318) (lf 123159866671256) (lf 123159866671256)) (lf 3309867)) (node (node (lf 972878684850651272) (lf 864774696171208728) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11953868501719538221060) (lf 1044943975603830854) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 843843) (lf 17181769832) (lf 843843) (lf 843843)) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 86441664369572064459407374) (lf 7084324429206577840156) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1035945575395639430) (lf 6124958618387998687240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258181) (lf 7969885242734605287460) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432583) (lf 963859940924637212) (lf 84122371432583) (lf 84122371432583)) (node (lf 15772000427) (lf 7822239236948668891180) (lf 15772000427) (lf 15772000427)) (node (lf 44535523123217) (lf 8781623031379431981064) (lf 44535523123217) (lf 44535523123217)) (node (lf 909393) (lf 1153055658179723332) (lf 909393) (lf 909393))) (node (node (lf 1187857) (lf 1008911880586788928) (lf 1187857) (lf 1187857)) (node (lf 16443187365) (lf 698136016694919176) (lf 16443187365) (lf 16443187365)) (node (lf 122610110881943) (lf 8707836058382994440206) (lf 122610110881943) (lf 122610110881943)) (lf 3482023)) (node (node (lf 118207768879251) (lf 819734301850910736) (lf 118207768879251) (lf 118207768879251)) (node (lf 532541) (lf 12348489755) (lf 532541) (lf 532541)) (node (lf 794717) (lf 135251071254566) (lf 794717) (lf 794717)) (lf 3260741))) (node (node (node (lf 2483101701) (lf 89619861930000) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 864776895194464284) (lf 1351717) (lf 1351717)) (node (lf 57729259970569) (lf 118756383326216) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 7969930279830390702118) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 107212987547678) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884109) (lf 8265105209906579554348) (lf 130304812884109) (lf 130304812884109)) (node (lf 16309215443) (lf 114358605185036) (lf 16309215443) (lf 16309215443)) (node (lf 16443547861) (lf 8781713137456840015942) (lf 16443547861) (lf 16443547861))) (node (node (lf 936828446616682632) (lf 963886874261880899) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 65424633159703) (lf 698139315498287116) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 8707601874500905631764) (lf 1777753) (lf 1777753)) (lf 3178773)) (node (node (lf 7896026205551489900678) (lf 7896161305839299887120) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953575607) (lf 882795697320525860) (lf 12953575607) (lf 12953575607)) (node (lf 6375989279) (lf 130855037943876) (lf 6375989279) (lf 6375989279)) (lf 3457359))) (node (node (node (lf 13221666949) (lf 783709901133471768) (lf 13221666949) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 8264916051025648255006) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713357) (lf 8707610875103090622472) (lf 13624713357) (lf 13624713357)) (node (lf 16040911015) (lf 1153030368606601272) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940485) (lf 107213927071788) (lf 9731940485) (lf 9731940485)) (node (lf 855780147877691534) (lf 963865983540903982) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 117112149942421) (lf 8707836057283482812428) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852597337) (lf 1153052360450097232) (lf 7852597337) (lf 7852597337))) (node (node (lf 46731190509573) (lf 6346382602065745772560) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825655833) (lf 698140415144149006) (lf 3825655833) (lf 3825655833)) (node (lf 6510288969) (lf 8560027923010472411158) (lf 6510288969) (lf 6510288969)) (lf 3195173)) (node (node (lf 119307280507029) (lf 774702704026288152) (lf 119307280507029) (lf 119307280507029)) (node (lf 140750441922744) (lf 1044936279022436408) (lf 140750441922744) (lf 140750441922744)) (node (lf 141302345490641) (lf 135253889826896) (lf 141302345490641) (lf 141302345490641)) (lf 3490139))) (node (node (node (lf 11208302727) (lf 783715955829489692) (lf 11208302727) (lf 11208302727)) (node (lf 12416491657) (lf 86866653675550) (lf 12416491657) (lf 12416491657)) (node (lf 1062970471896088716) (lf 7674737322161552801800) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 893029) (lf 1153030369411907652) (lf 893029) (lf 893029))) (node (node (lf 43433863667727) (lf 1008901980485607470) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369129474180087824) (lf 954868679756546112) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1761367) (lf 135249460641806) (lf 1761367) (lf 1761367)) (lf 17248936127)) (node (node (lf 14295408773) (lf 6420241635954756255760) (lf 14295408773) (lf 14295408773)) (node (lf 516123) (lf 882790749048438804) (lf 516123) (lf 516123)) (node (lf 778315) (lf 107763145932836) (lf 778315) (lf 778315)) (lf 3424567)) (node (node (lf 1302683) (lf 83568118792216) (lf 1302683) (lf 1302683)) (node (lf 15369674949) (lf 972891879123910736) (lf 15369674949) (lf 15369674949)) (node (lf 1892581) (lf 17181802604) (lf 1892581) (lf 1892581)) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 702640711203520528) (lf 1204359) (lf 1204359)) (node (lf 999886538786652302) (lf 7895981168451274506268) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 40136939708425) (lf 6051198663690790535176) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 8707836070477622345764) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731907717) (lf 1008892084880957468) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 7822284272944942678060) (lf 1417261) (lf 1417261)) (node (lf 6510223433) (lf 9003074032256896827400) (lf 6510223433) (lf 6510223433)) (node (lf 1657385143260479568) (lf 8781587036667273412678) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1140973577) (lf 5235081283) (lf 1140973577) (lf 1140973577)) (node (lf 846777896962130068) (lf 747682759421771784) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 135804116164807) (lf 1153051256509267982) (lf 135804116164807) (lf 135804116164807)) (lf 3178761)) (node (node (lf 100615582834823) (lf 8264961079325340647440) (lf 100615582834823) (lf 100615582834823)) (node (lf 1581245) (lf 13288824902) (lf 1581245) (lf 1581245)) (node (lf 761885) (lf 114361557975096) (lf 761885) (lf 761885)) (lf 3211591))) (node (node (node (lf 4630618117) (lf 107212048023568) (lf 4630618117) (lf 4630618117)) (node (lf 1315106069256880132) (lf 8265006121918684200988) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57730333745161) (lf 135249057988616) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986864231) (lf 8707836071577133973542) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957888523) (lf 1008893184392323102) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062952877763674252) (lf 7896026214343152943150) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1744981) (lf 134149814779916) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 8560262142076933308496) (lf 16577880279) (lf 16577880279))) (node (node (lf 1204243) (lf 5756068777307456864272) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 747682759690207244) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 7674737328758622568468) (lf 48934106603545) (lf 48934106603545)) (lf 3375389)) (node (node (lf 31337759301653) (lf 6420169582758764707864) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819292335) (lf 1098968479434702884) (lf 12819292335) (lf 12819292335)) (node (lf 1827031) (lf 114362497499206) (lf 1827031) (lf 1827031)) (lf 3424597))) (node (node (node (lf 1006706695) (lf 83567716098072) (lf 1006706695) (lf 1006706695)) (node (lf 12282355879) (lf 783713201815928862) (lf 12282355879) (lf 12282355879)) (node (lf 14027366541) (lf 7305739390291907379208) (lf 14027366541) (lf 14027366541)) (node (lf 1908841) (lf 8560262128882793775160) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 954870334929666092) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071961176664227982) (lf 864791188845625398) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311307415701) (lf 82472901722126) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693418338862825560) (lf 1153055659521900632) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10537312403) (lf 7822122127965194256400) (lf 10537312403) (lf 10537312403)) (node (lf 1515703) (lf 828747553117241358) (lf 1515703) (lf 1515703)) (node (lf 123709622509781) (lf 7969822184643240591382) (lf 123709622509781) (lf 123709622509781)) (lf 3326245)) (node (node (lf 119307280490633) (lf 7084333434206809341976) (lf 119307280490633) (lf 119307280490633)) (node (lf 581699) (lf 972885282054144068) (lf 581699) (lf 581699)) (node (lf 141302345441489) (lf 130856380121176) (lf 141302345441489) (lf 141302345441489)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 819740898585133084) (lf 13355835527) (lf 13355835527)) (node (lf 101166211170440) (lf 1008893184392675358) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535523106831) (lf 9002902895471056437256) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307833233580) (lf 8781587035567761784900) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 96216999387275) (lf 954863182198366262) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499315) (lf 963875879145553984) (lf 1499315) (lf 1499315)) (node (lf 65426780905495) (lf 8560027918612425900046) (lf 65426780905495) (lf 65426780905495)) (lf 135255903944894)) (node (node (lf 30238247673875) (lf 774698305979777040) (lf 30238247673875) (lf 30238247673875)) (node (lf 1548459) (lf 10403102742) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 127554355527716) (lf 1827037) (lf 1827037)) (lf 3473723)) (node (node (lf 10478164998020038606868) (lf 954846689524039704) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1630279) (lf 140751448268880) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 17181868148) (lf 1876131) (lf 1876131)) (lf 3449251))))) (node (node (node (node (node (lf 548871) (lf 3375485) (lf 548871) (lf 548871)) (node (lf 990895282651873420) (lf 7084261378811794538524) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 98531217785703672605851654) (lf 140753058881640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 8707691955289546227748) (lf 1990891) (lf 1990891))) (node (node (lf 1122313) (lf 85766739353628) (lf 1122313) (lf 1122313)) (node (lf 127555698196616) (lf 783720897994670124) (lf 127555698196616) (lf 127555698196616)) (node (lf 100948774286038799349235726) (lf 8707800026287440527368) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943791) (lf 8707836088069808390212) (lf 16040943791) (lf 16040943791))) (node (node (lf 96217938911367) (lf 105564055601216) (lf 96217938911367) (lf 96217938911367)) (node (lf 12416606373) (lf 123151745400904) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038939215052822) (lf 1153022669206519822) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3219847)) (node (node (lf 47832447000599) (lf 7084333429808762830864) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466539) (lf 972862741730230294) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 107763280150566) (lf 1827019) (lf 1827019)) (lf 3440961))) (node (node (node (lf 1597579) (lf 878296495001272336) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 783712102304301084) (lf 319523) (lf 319523)) (node (lf 48933166964745) (lf 8781316786604770230280) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638241477) (lf 1153022670817132582) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 878297595452440606) (lf 1006739467) (lf 1006739467)) (node (lf 7315234853) (lf 963864884029227052) (lf 7315234853) (lf 7315234853)) (node (lf 1728595) (lf 78074720927756) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 8707836089169320017990) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435957261) (lf 117660831105096) (lf 5435957261) (lf 5435957261)) (node (lf 1098981675520786580) (lf 972862740790706184) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 135804116066455) (lf 114359142055956) (lf 135804116066455) (lf 135804116066455)) (lf 3178765)) (node (node (lf 100615985488007) (lf 8265006115321614434320) (lf 100615985488007) (lf 100615985488007)) (node (lf 12684992669) (lf 15838961772) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 135252279214136) (lf 14832803997) (lf 14832803997)) (lf 3408201))) (node (node (node (lf 10000343173) (lf 1008913528579162128) (lf 10000343173) (lf 10000343173)) (node (lf 1351813) (lf 6420241643651337650206) (lf 1351813) (lf 1351813)) (node (lf 5302214667) (lf 8707601867903835865096) (lf 5302214667) (lf 5302214667)) (node (lf 6912794663) (lf 8707746009480191049784) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743115) (lf 819749701120606252) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154436111) (lf 7896071250339426730030) (lf 3154436111) (lf 3154436111)) (node (lf 102762974726248130400632900) (lf 7674584201973245181964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1112522164304265398) (lf 1153040265822011472) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161207443) (lf 7084234350616960499728) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 972862741059141644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 91269531746326) (lf 48934106505241) (lf 48934106505241)) (lf 3522845)) (node (node (lf 31337759285257) (lf 7084261376612771282968) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564831) (lf 1044926383417786406) (lf 1564831) (lf 1564831)) (node (lf 12986944728738600517712) (lf 135253218738246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473751))) (node (node (node (lf 2617368583) (lf 1008913529116033048) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 819741998834958366) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832672909) (lf 7969876220142187741192) (lf 14832672909) (lf 14832672909)) (node (lf 16040960235) (lf 1153051259327840312) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 1008913530458210348) (lf 1171471) (lf 1171471)) (node (lf 4362461201) (lf 100060793208886) (lf 4362461201) (lf 4362461201)) (node (lf 134704470204565) (lf 107761669537806) (lf 134704470204565) (lf 134704470204565)) (lf 208914994659388)) (node (node (lf 117108525703317) (lf 6715326490739862650896) (lf 117108525703317) (lf 117108525703317)) (node (lf 1581241) (lf 1044920335231418382) (lf 1581241) (lf 1581241)) (node (lf 1008925627905638552) (lf 8707754997987748134934) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3309863)) (node (node (lf 972878684850667668) (lf 8264925054926368129048) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1663171) (lf 140750642962500) (lf 1663171) (lf 1663171)) (node (lf 1153045214564909264) (lf 130857453863016) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3539297)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10551960965571011592206) (lf 8264852999531353325596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117661100425350) (lf 5460875831733246869512) (lf 117661100425350) (lf 117661100425350)) (node (lf 1990819) (lf 8560172045895129923620) (lf 1990819) (lf 1990819))) (node (node (lf 9740205143286557491204) (lf 107212853329948) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 8264925065921484406828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644899552838074382) (lf 1153035862943596552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 909421) (lf 9003074065242245660740) (lf 909421) (lf 909421))) (node (node (lf 783713206245908618) (lf 105558351306816) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12685090965) (lf 1008922871206674510) (lf 12685090965) (lf 12685090965)) (node (lf 119311441748119) (lf 8781587005880947834894) (lf 119311441748119) (lf 119311441748119)) (lf 3350935)) (node (node (lf 84023517546404981246148614) (lf 7895990169053459496976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548349) (lf 140747891458070) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 127554489745446) (lf 1663131) (lf 1663131)) (lf 3178821))) (node (node (node (lf 1089541) (lf 819744752043212816) (lf 1089541) (lf 1089541)) (node (lf 1368227) (lf 7084369465202851627036) (lf 1368227) (lf 1368227)) (node (lf 44535120437257) (lf 107761266884616) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 1153029267886997542) (lf 15906676901) (lf 15906676901))) (node (node (lf 80396297311661228071944203) (lf 86866250981406) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130303739125901) (lf 1008900880974069804) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430150867) (lf 101164465455116) (lf 14430150867) (lf 14430150867)) (node (lf 958565) (lf 8707908146763358076998) (lf 958565) (lf 958565))) (node (node (lf 114908697059465) (lf 117653516173379) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508503) (lf 1107970729612066824) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076770979996205891734) (lf 135249863294996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162383)) (node (node (lf 7895918115861830975622) (lf 954842291477528592) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592287) (lf 16510050422) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 118760409858116) (lf 6510338079) (lf 6510338079)) (lf 3359055))) (node (node (node (lf 11074117765) (lf 711652308504789016) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 774706002561171486) (lf 1368103) (lf 1368103)) (node (lf 15906513099) (lf 7231871349203642138632) (lf 15906513099) (lf 15906513099)) (node (lf 15638257831) (lf 7969885253729721565240) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988683) (lf 94562832375852) (lf 11610988683) (lf 11610988683)) (node (lf 131403384971431) (lf 963865983540854830) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704738771155) (lf 8707691942095406694412) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986815065) (lf 9003074071839315427408) (lf 7986815065) (lf 7986815065))) (node (node (lf 46731190509587) (lf 7895891089861657165840) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515577) (lf 1107970729880502284) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 127553416003606) (lf 5973385289) (lf 5973385289)) (lf 3473695)) (node (node (lf 10330573028832560988180) (lf 6420241640352802766872) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1153027620231151800) (lf 140748629696550) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401323098192) (lf 129756331606096) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 774708756574732316) (lf 4765048839) (lf 4765048839)) (node (lf 12416508041) (lf 7822284265248361283614) (lf 12416508041) (lf 12416508041)) (node (lf 990906280788394124) (lf 9002893888271801679880) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1941613) (lf 8560181070686570725444) (lf 1941613) (lf 1941613))) (node (node (lf 25840603750411) (lf 95668450951214) (lf 25840603750411) (lf 25840603750411)) (node (lf 532525) (lf 8265096208204882935862) (lf 532525) (lf 532525)) (node (lf 9002984002601856041108) (lf 127552879132686) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17249001695)) (node (node (lf 10537312389) (lf 7822131135164449013776) (lf 10537312389) (lf 10537312389)) (node (lf 516157) (lf 140747891392526) (lf 516157) (lf 516157)) (node (lf 778333) (lf 8781623039076013375510) (lf 778333) (lf 778333)) (lf 3244337)) (node (node (lf 237595) (lf 864774696573861912) (lf 237595) (lf 237595)) (node (lf 11953940559313576148996) (lf 1071965573368102982) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 876611) (lf 130857722298476) (lf 876611) (lf 876611)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 123158389325859) (lf 1335429) (lf 1335429)) (node (lf 105014031999119) (lf 774704902646890524) (lf 105014031999119) (lf 105014031999119)) (node (lf 44535120453701) (lf 7969633025762309292040) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 8560181053094384680996) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731907719) (lf 963856087936163868) (lf 9731907719) (lf 9731907719)) (node (lf 11745452171) (lf 8264961094718503436332) (lf 11745452171) (lf 11745452171)) (node (lf 6510223439) (lf 1153040260990173192) (lf 6510223439) (lf 6510223439)) (node (lf 893033) (lf 7969930297422576746566) (lf 893033) (lf 893033))) (node (node (lf 9346855575561) (lf 1008911876090257472) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443187349) (lf 698140414741495816) (lf 16443187349) (lf 16443187349)) (node (lf 135804250415303) (lf 8781623034677966864398) (lf 135804250415303) (lf 135804250415303)) (lf 3514795)) (node (node (lf 87421443301511) (lf 819734302253563920) (lf 87421443301511) (lf 87421443301511)) (node (lf 4094009373) (lf 12349300792) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 17181229094) (lf 6510321693) (lf 6510321693)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 79169669586960) (lf 4630585349) (lf 4630585349)) (node (lf 1315075282931302404) (lf 864776895597117468) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57730333810761) (lf 127552476479496) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892455) (lf 8707800042780114944038) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 954849988058832926) (lf 13624270987) (lf 13624270987)) (node (lf 846771849111306380) (lf 7084369475098456277038) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 118756651761676) (lf 14430134419) (lf 14430134419)) (node (lf 134706416615636) (lf 9003074066341757288518) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 114358941237388) (lf 1008922871206674499) (lf 114358941237388) (lf 114358941237388)) (node (lf 93694038668630720082395158) (lf 698140415009931276) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 7674593213570546450452) (lf 53332287348821) (lf 53332287348821)) (lf 3277077)) (node (node (lf 7896026205551422750854) (lf 8265096187314162008080) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 891802896575283236) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 134153572876356) (lf 15101321431) (lf 15101321431)) (lf 3277139))) (node (node (node (lf 13221798021) (lf 819744752580083736) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109418018) (lf 6715398556030482104350) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 15906463885) (lf 9002758780282980319240) (lf 15906463885) (lf 15906463885)) (node (lf 16577781959) (lf 8560226100085774745656) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293082253) (lf 954857684640038947) (lf 95118293082253) (lf 95118293082253)) (node (lf 1071961176664260774) (lf 1008901980485697582) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007239381) (lf 1153049057351761932) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852597305) (lf 1153049062452035672) (lf 7852597305) (lf 7852597305))) (node (node (lf 10182981044251920580612) (lf 6420169578360718196752) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4362543129) (lf 10403037198) (lf 4362543129) (lf 4362543129)) (node (lf 53332287234073) (lf 7674593214670058078230) (lf 53332287234073) (lf 53332287234073)) (lf 3227941)) (node (node (lf 101715094462601) (lf 7895981166252251250712) (lf 101715094462601) (lf 101715094462601)) (node (lf 140750441906360) (lf 1098979474550980664) (lf 140750441906360) (lf 140750441906360)) (node (lf 123709890961617) (lf 17181573200) (lf 123709890961617) (lf 123709890961617)) (lf 3539291))) (node (node (node (lf 13355786375) (lf 783712101566103580) (lf 13355786375) (lf 13355786375)) (node (lf 15637880997) (lf 1008893184392626206) (lf 15637880997) (lf 15637880997)) (node (lf 1062970472298741900) (lf 7969885227341442498568) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 892973) (lf 7969930296323065118788) (lf 892973) (lf 892973))) (node (node (lf 81604190059559036492267526) (lf 1008913530592428078) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466419) (lf 963875879145504832) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 17181032462) (lf 65426915254343) (lf 65426915254343)) (lf 140753999085790)) (node (node (lf 7822122132367603810436) (lf 6715389541134645952528) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11584834534455200006170) (lf 891797948303196180) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778267) (lf 108862657576996) (lf 778267) (lf 778267)) (lf 3277113)) (node (node (lf 1269907) (lf 954846689523990552) (lf 1269907) (lf 1269907)) (node (lf 14295801989) (lf 1044949473161969744) (lf 14295801989) (lf 14295801989)) (node (lf 1925349) (lf 135255903092846) (lf 1925349) (lf 1925349)) (lf 3252619)))) (node (node (node (node (lf 1335431) (lf 711647910458277904) (lf 1335431) (lf 1335431)) (node (lf 999903581552459926) (lf 8264916049926136627228) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 48933703852103) (lf 6124985639985762959368) (lf 48933703852103) (lf 48933703852103)) (node (lf 7852564517) (lf 1153040262869221412) (lf 7852564517) (lf 7852564517))) (node (node (lf 10268778629) (lf 1008913529384468508) (lf 10268778629) (lf 10268778629)) (node (lf 3020251173) (lf 7896071249239915102252) (lf 3020251173) (lf 3020251173)) (node (lf 5436416017) (lf 1153051256106614792) (lf 5436416017) (lf 5436416017)) (node (lf 16577896691) (lf 9002947965552190685254) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898505) (lf 13086867528) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098981675520901284) (lf 828747552714588168) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 118211661586583) (lf 9076870019049658892302) (lf 118211661586583) (lf 118211661586583)) (lf 3211529)) (node (node (lf 118207768879239) (lf 864770298124697616) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559213) (lf 13959913552) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 118759604551736) (lf 15101305045) (lf 15101305045)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 954842291477438480) (lf 2483200005) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 963856087936204828) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99135754527527676485877828) (lf 17180983304) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927751) (lf 8781623047872106397734) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957921293) (lf 1008893184392585246) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 8264961095818015064110) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 64327403610181) (lf 135249326424076) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880247) (lf 8707836094666878156880) (lf 16577880247) (lf 16577880247))) (node (node (lf 1543675923) (lf 5829855753602429288464) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 828747552983023628) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 7969885233938512265236) (lf 53332287348809) (lf 53332287348809)) (lf 3391773)) (node (node (lf 48929945346069) (lf 702645109585575960) (lf 48929945346069) (lf 48929945346069)) (node (lf 12819292319) (lf 1107975678689460260) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 118760544075846) (lf 14967038111) (lf 14967038111)) (lf 3473749))) (node (node (node (lf 1543577607) (lf 83568118751256) (lf 1543577607) (lf 1543577607)) (node (lf 11745419399) (lf 7822203200455068467230) (lf 11745419399) (lf 11745419399)) (node (lf 15906611409) (lf 7674674271766769500168) (lf 15906611409) (lf 15906611409)) (node (lf 860261) (lf 8707836081472738623544) (lf 860261) (lf 860261))) (node (node (lf 10537246853) (lf 963864889196724268) (lf 10537246853) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 864791189248278582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704738771093) (lf 6124994650483552600078) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693418338862694456) (lf 8781713156148537688168) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 117108525670547) (lf 7895909104260166680592) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639129) (lf 882790748645785614) (lf 12416639129) (lf 12416639129)) (node (lf 119311441764505) (lf 8560117995003019984918) (lf 119311441764505) (lf 119311441764505)) (lf 3162407)) (node (node (lf 119309428007061) (lf 783709902878392344) (lf 119309428007061) (lf 119309428007061)) (node (lf 614467) (lf 1044942876092203076) (lf 614467) (lf 614467)) (node (lf 9445746397716005191888) (lf 134154915053656) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 878301993364799516) (lf 11208417415) (lf 11208417415)) (node (lf 127555698213028) (lf 7896161313535881281566) (lf 127555698213028) (lf 127555698213028)) (node (lf 61028331806735) (lf 9076689871766028861448) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 9002947964452679057476) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 1008906378532012067) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466515) (lf 1008911876090347584) (lf 1466515) (lf 1466515)) (node (lf 103367511432038939215151174) (lf 8781388847497343172622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248821441)) (node (node (lf 17044108140551) (lf 7822194185559232315408) (lf 17044108140551) (lf 17044108140551)) (node (lf 1548443) (lf 747682760361295894) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 129753378816036) (lf 1810643) (lf 1810643)) (lf 3522875)) (node (node (lf 10478164998020038606860) (lf 7896161310237346398232) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 47834058006599) (lf 1044953871208480856) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925351) (lf 17181884534) (lf 1925351) (lf 1925351)) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p28110 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeb41e547f1869e14d477e835d0e0215743f84a2f8d761fee40686df0e271c4c3fd47f1945e1fc41748a248fe3198437187fb0e261fc434e82e90926289a517ca37147628d451783ff09261aec75043ef87b60fba7eec8030f353f6e2c1858f08dd0ac615a86f50c5619f41588baa9fb31a6c6bc4005800a030a7ebccb91b82363c6be8db11bd6089c322806f0076188411d8f1504b10c36112823a85630ac4186838c9fab01cc05142b58de60abc315845708d60ad42c88fc9099e1ada7e7c2d50d153f3612f868a856b0ad4184c6490cc50ad65cf869b17490abe37986f5055e160c2f08fd4855f1bd4379862b0cfa3f3423582af056a17841c6870106120f327e6c6f50de618ac33e8fcd0c021a8c7e785a11fab3bf43804fd387b6185421683ee9fa31cac3ab4fcf8dea1bcc2f08701073e1a2c148838c9f9b18ac35b85a50746178423787010b1613ac18b83cc8d4318ac22984650de6164435084d30d6d3f2e18a82b69f931a842c84fc78c2e00fc11e4fc59f8a049c08c8cea9f8b329c0908cb49f87066c2df82229f8317041e386fa9e3f0efc78f4fbf8b7a1b1437c4fbd83e20ec40c082109f7707c41d980f504253ee63f187e50f11087e0fa821e9f6f16e437f83bb0df51cee28187079ee61d321ebc1ef0b92130c0fe43d587ae0de41ea4705801e1c1c382441581021052293c7fd0e7510561f285270cae10527dac3c50df93ece30b823a9f430f947d044e189a613842c84fb18b4a11ca7d7c2fd06891dde3f68776881f0f942074fad87c608b402b802c9f5712bc2c84fa996d216423cbc7d90f2d3e9e40287549f4b1a7c363440f8a32103a7d1c64d1f353e8628c84128ebb145c363470f8e1e1d7205cc1f901713e7e05b810a9f3b0f942074f9b87ca10427cac3e51f291c663a885cb0e321f9a7c6c5af0b6a2aba3a4cf8d0e913e662438f978e2a1d3a133c2670caa196437e4f958cb610427c9c22f04cd3e460a081ac9deb168c77a4f8f8b5a165c24385cb0f5f1ebc7c6c8150fb53e2e0b8815f0059056e0ad816b00593e2614882da840b169c1024f878b4a13aa7c2c3e508293e0e7ba85ca9f030db47ab4f7f87ca196c20a4f7183e63dc2395c7f70e553dbe0f98f6e9efb20543d7479582ae1e5439bc7ed0e6d3dee34f86b69ef316842374f77900a1e423e0c8150f811ed639f87dc8e2b1c543da4f759e0a1f723e4c7e50f913dce38987c49ee316a47b7c3a1040d3db63cb87d90eb53bde2d48ef69ed707d40fc810a9e1f0bcc7874f698cce19f27b3cde50d1e379a7b2c29105ad3d8e32586629ec30a44122c67b048a0ae27afcf5f0daa1b5c6cf4f5f9b421b646ec4f5d9b4a377c36d8de89eb73bcc4084f59817619bc7a647f38e2a1fca79dc3971e753d5e1cf83cc9eab0db41e64f5386d23bea7a8c0df040d3d3e118823307193d3614882bc8ebf1d7c401878e9e8b1b343658d9e8e2f112c2c841118222128c2ee85d50b421bfc7888f450e2d1b2636586c91bb13cde1d58f369e973cbc1e54f4589463cfc7984f418f0a1cfe405873e9e7f0e8c14882411e52118c15c4f2984822eae1d182b6920f041c1104835828e087a3a2c3e707d2164238dc839106a00b238bcbab133e2bcc38b80e701d63c2c535471795ba3ca45358f4103ea0884082821f00f2242c4838ef7052228d40f7839b0b3a3cfc38d87c11e8a204438b874503fa07fc0a580bb1e962bd47a3802d028e164422684ea9e9705e40a989ed03362bdc35d853b0b623d2625485029e8f0e8c12582b69e8b0a4448589070dd219bc1d18f3505fe00b4070824b057d3cfe2ce839b03de242c483873d100e07f4373814b0d561ac457a84ed09e612cc79ec3f700593ca60f885b50762084c3a4871b100e1cf41788a991dee0a441d18a350736167437481ff0cde02ec7944bab9756267c79e8f451e7e3ce47a04f3f933e2bcc53580eb03f216345ab810b1e7e01f403c8af7173a13e45be4f4597463d1479c8a989e8b0bc44cf4f3d9e7a3d061788a989e7b07d479c4bab9e823cf45d18bab172e0d7c78ec2f312912eae36986db0db22ebc5d28f1d17553d0e373814b0d5613b27a0cf3d0b1a2e8c2a482f31e813cfe36285290dfa14b41f28f3e9e8320e44d586c50a521bf42968f3f8ca602042084f3d9e723cc279dc59d0cee1ba24adc2f312b53ce617e8f349e6f0f2c79786e69e6b0a441d1838c9e6707bc2ce81fc9e630bbc179897a9e5f3c143c24f2d874a05947754f2b935203d44b54f2984820afa793c3a5040d3c961d683ab15713c8e2ce86e69e430dac78dc16d03d93c467888f1b05e62b0278fc1f50332087a78ec6c31e313c6e1758f109e3318943314f178c620fea78ac7531e27200c3af4f11933e3c3e17489888223128c08889a9078e0f1437a896b021e262407a8f0e82230bcc0884f0f8d0a33ca088c6ff078e0f1437a8af314d62b04075868519e6043e087801b02211e2e38c878a9e1b05040164f0b83ea0882784c4af09d93c1e12382829e0b202c4044f0380e2042a780c7831dff20543a44efd86ce3bee1ce83cc9df30e8c15c4ef783e6038c77ac3a7040d3bce38b87449de3125c777c5ad0b9508160f9816704093bb630385ff03ea087c0cd81990d8d3bae0f982049dd307bc2cb839303f93b9e0f885af075e08422e7c44908d917362e7856f0b99) (ReplayFast.packedGroup 6 0x38323fec42b083e382a3fac69b1c2d1fb639b800e8fd710dc20f8e168fd319347c247e58c5640d21ebc59707ad1f8e0f98f26855b199c1564267845e099a3eccf5f1eb91f5e02e90668fab018481547d380de40ea390c3dd0e411f46037904e8f9f08947d941fd83de07f2106c1f10419084e0f882128f9b16a47a84239844a08e211bc225046d08f6112823c83ff07bc0ff43ed87b60fb21f9c3db07e508560f88214842307c4108420f83e2083a12ac22704a910261ee840884b3089c12c4257844e095a3dbc3c3120d10161ee840488170f74205478d886240523a8c78d0ea11d1e3c687468edb1f943b647818fca1f8a391c7810e451c363ec870c8f431f643d0472d8fb21cb2057c7f5015d1eae3fa87aa8f531ff43d4476b90161daa392c80b0e49199640a86648ee320543b84773902a1dca256c7ed09591ca6402872885f7200c17d470390061c0a332c7eb0cc917ce3f485f28af71f5c2bd477d8fa215ea3bdc7d30af51dc63e6857a8edb1f542bd476b8f9e15ea256c7b709590dde3be83768e4b1dec1bb42fb8ee20bea147c76d051d1c2e3b5828e815f1c94057400f8e16003a384c709001d1c0e381800e8e1b1c34007501b8c56406a842c6070cf9420e323806f08fa101a823c1f3208d4206329840ca0a701a482950098aba4022817c06f205d0d2e1f2834aa053109c814432787ca0c9a11dc61b04753fae0378fea9f8707d47e14fbb8b6a3eea7abc3b71ead103e040840e9f4302047d04ef583e63bd20a4c1f702910a6e118829a840307cc100420383e6080a104c1f3041112ee1f484ba843b07d410e422383ea088a10dc1f504353c8e1cd8f229f7f0f047df507f870e0e0c1a2507d895e14a2160c19100590aee15d837d058141ee32b8f9aa02b010480a50798046039283bc07720eb194c7cd507387ca145c1a550718b7615aa79cc3bd1e711da63c08768a0df004c08650018b524002802c65720091eee40587baa02b0f6c30a9014a0d30f7483444e381063dfa26ac4e309a90b3611382cd04b10fc61ed83f084b7089c12d506d822e0232835c62b1ef541a627c8408a03b089c80e47c58af61f143fe87d0a0cf18ec81545239fae022a28ec5230a394106040904089a313442c850658c9a198a831c5a509d94186326841187ca01dc208472f90061cba821c1db2085417e26d8568a063189c818505d8b721792818c4dd2061416e32786628ef320543bc8376a0b31934801502b844e40aa82bc0e302ed415634586070d8d414e31f8483080d4146303868aa09f0cac817504d83ba412e02380a2a0930eec77e44f389be15b2277c4ef0afe13ca1fdc3e307f51e7e07c87330f3d411e2d38202a08b17dc345473990061ce2821c51b068206c2049c227012541063268fa0a07f180c302802ca07b0b0c086503b87ba0cd4390902f204340843d0446788ce11542c8451d8a3a164281cc51b036540a603190289fdf089c03080938c8a3fba048c3c5071900060488001012540de333868aa06b406c1488f28a0630f8c8184f258e7e1d2a3c8cf250f21139627286b6a067089c322833504b540c602a83faa05f089c323825aa05b0f1c2e086f8a0570b1c12c502987ba190c27b8408a04f0f1c2e0821ea04b13740bb50239eee1e72810c7d90ecd407e2c3846c8a1f14542878590a03b0b2412c501b8cfa181c35b453187b6187425f83f08a5f14bc2c285309f2b020c7ca50198abe405e257852ca02b13041f850138c62136c18a4f1787c63c5a805c3352015331e01a8031198d1c8632184fd0811104e3ec87208697195c03b841286930d241c0834a9f8f08947e3500b844e402a808c3bb1ea51fde3b187338fee1cca807c015002206b2806c011035d402e31d806b04b510361f2840c864f01f42084323864e0dec19150098b3e16dc2f05007833616fc29650058a2e1032801c6270cc506d62be83c10df106c60da801d036140060668f2689ab13542c84fff81620392110c37f06f216ec1104ffd8b423fee2dc85e09ff30ef41a14ff78c1e00b2155c49b01da1a14687423b844a00ec155823a906b07d441a859082bf057c7fb45e9876e3e222f3c5e90afa179a3bfc3770f1a1dfa3bac7fd0ee93fde2d38eea840f07cc1034ff58b761782354c4b10d513fce058810a9fe308c4149802c9013018c4044fef865a096a7f6c01f0c213fae323840787ba101a7f4c3dd00de10227f3c06100de31f27f2c2fd07193f860ed81ae9fb708bc32a86109faf3c4c38e4fcb811a1d563aa8f25900a1c7a3b7c7f70edd28be266859090130f74203879b811a1e6c401871c8ff30074011810a8fe30a4416a47bd898e1c4640686a18ffa1ef218ac3e300960fea15ac5c30e010ab6315867d055a11a437986ed0dea1a8415a837f07162ebc36882b7062a1a6c5e942b588ca11a431582b50e02178426d86b70c02198c5d242b587460e2c7e58f5685630d541ab8adc855f0d546d342ad8c560ad47ed86f50dda0abc29a867d1dee0a74355866f0cfe0ac41be838705220ab434586010c92195432986b709be0c743f88f251dfa1c042ae82e90e2108fe1128f6d047d1c461a787110cc22bdc1ae8fe1145e2b72388c6e30ff21c444048fe09e4b3bf479286611fad3c961a78ac107363f8440487110f0a0d7479283ca9fc7202438887dd0b913f862ce86e49fbf)) (q (ReplayFast.packedGroup 6 0x9947fc51418e1a17ca7aec3b51eb944fe40990f6a27b0e7c89c513b84820bfc18e513987760f32899c3a3226544de25185a10bc1031e06980c6a26b0a441e282daa2670bf4120831c818f031c0165131848209f2897c6a1088a131c1f5846ea25b18b41fd512b8eda2042873c5990dbe439c37351298b1611ca893c0db027544960ef85e2a2470ec42d9818d0d76085419c91218eea1d3288dc3a72235447e2598148a23b099408082d490031e2c400511b8b463a3a88cc5b501ea085288bc39f07763d5288ac39b0b3a19bc374511384820c7a888c39f21dd443e257852aa21b1aac190510b8b6e15842f1510980e2044a7cbcf970915441e2dd8f1ea1d70f0c87551058a821732881c657081943ee1cf90faa2030c9487fc387057143f61c182b8a1f70eec37f83d2a1f3166435886e6a1ef1ac479150f582e63baa879c3bb07a143c635084c6a1df0edc1e950ed876e0b6a267c4cf0b2143a62db90e8a1d7040c40a50e98aba178a873c7131019439632b8410a1c7203438986e29d1f035c103470584ba0b52223c715090d0dde2d18f6e8667168c103433181023e72151c621213d0a7e31286271d1d062e02e811d011502be11283dd0e3e1c747d38f131fba0c34817840708120a8c14f83330662062c1bb8705088e02ba786c0791e1943863238258a1bf427c0918fcaa1bb00d40918fcb218d436e26c82d30356044a86cc1230001435e2dc86f8a1ab01f483a50d39eee00dc85f50518c02414231ac47d1011015e31a8056a1a3187c04590cf8eaa08f2866c62108ed432e2df8f0aa1931f0c27f50c78c2e427a14dc66b0535431601b808ea0db00c402e906c80af015c1fd50c38a22142c2c850c1889a16423acc759047942fe30a83ee89cf0154273501d8c82407285ec0831f4542ee32087d4a17302047d150b78c3e08f285ac62107dd049631f8031024a11ec40450b3889219b2858c2fd068d42be32683268eb31d640ab50ad811a3f5c12c50ab8e061c9e39380c2a15307647ea50a7876a3bf2852c4170ff9428e038812b01623f4a850c07102560764051509f80760a94186509d808208f284dc06b0656096a84cc6a10ef9425e2be852c9e9b0e8c7a65095832a0522849c5850bc142360218621211a42463cc870f0479423e03786472039423626083f0a11718841868f6d07e142260bd8702a10f26ac4a4818312d51c2639587088eb31cdc3ac506982ca40f61d285a91dd511de021823c88e311c42c084768e633c4c7e9902f00461cc2399c64700de0b2423d87329fa7191c0378f13207a096226cc2d30caa3e4a25cc4b90d4e0522268c4d909a13d7e03690689ebb0d8c1e64f518b921dac3ee479f80d2414c165879e9aab0bf418e4cfd8532184267dc649206d2c161e0838c95d729ec0c08aea93eb1cfc774433b867606ca483c7710e791ff603389068fd30f1c3d1c5c11e151da62d0846c8e630ca40d940f99af21da43d1876904e635e407c87310ffa1da44fa80751efe1fa46bb4ae782c2052253ac03d1fa527d634d8d548ed31da467147e99af211f453a89f48ed335e43fe87690fd23d743f48d7694eb2c140c3818315ce33ec53a47f5830e10223b4cce31ae21ff46bc876908fa1fd23fecd791ae21ff467e827b1ea2404c81883229e4f0bf418f47eb858e1faa67ecd791ae23c9a398c73119c51e8e1398cfc8e6335c43d187311ebe35e2398c7311af141c61d08eea9fd70ee410d47a39af21e8c7f54d338c4e0c223d1cd710f4607747938d788f4734cc6b880f91af2079c13d87a2a0cf16a41014feb9ae23d466bb84171ae9385e81184089c1f162c2374e0b8b820872702c5bb0439380609f8039014e1c12273c4e71e2d35c603b8f9c8fd301dc3f44d3383c2404c1914cfb877e086a3fecd790ffa01dc7a84cf9889602e2662cbb70b211ff66b88d788fef1c343b340f980e6383c00a8e0503660ca40d7820b1a661fa40228d7904e603e43fb847d19c51fde67d8cc51c0204843fb40f99a6609cc707809d00e6005470281b306521ff43f48047008a35e407c8feb1c2e33e207cccfb198a046c07c4e058ffa01cc69987e91c1e01147028d788ffb01cc69987e91c1e012c00a8d790ffa07640d781b3077e41c478547f7814e019c16387f69c0b026c70289a919c611f46bb4e0599c6046c6554d339af233f47058d7900e6383c0258045002a027c0d98d33013a011c702847d1c2f04844d44e05998a046c4a4835d05fa0c74702839d06ae267a705c0731f3934ce7ce8d331c2e10b4705504f9eee0fc24fcc5410ab227e281dc06720cd40d631d82589f67194c7c24e0f80e635e47ce87311f66076470780a29fd73fac810902e9c1f35e46718d77026e11f470784171aea11a434c8d7e9f673ecc6bc50158c46198a3fbc0f70fee09527d9c73100e63e746718f271ebf35dc7aec47d1c1f09cc3b44d719f3a3d42699c421082e383a3b4cce31aee35c40348647058e1cce3b48fea8e631a6c6be40f999f638046998cc5044e0b1c0338039014e03e439887330ec6095412c83290bda06cc09e87049ea335f42108d769e4f35ec20f8d7699fb1a6c67e4e1b818a00b2483d0830c8e0b1c3b448158b763c2a405c6ff07a920162d18202900711f423d8cfe8fd703e43fb82588f471fac70a84211c351da63d1876904b11ff63fe8e15082e) (ReplayFast.packedGroup 6 0x1b56031879b20510d1e3768c06867b46f419e83470daa116c83a8b2f086a10a45b64b2f9646106c59046d5868e0cf40fb81f90a623eb436a8b1316362c94152803b218e10843ab8b230e5643548ea8b148dab0dfc1c581f903ee0cf42988fad056e0d1c0fa843d087610a458f8bf5168a331c6bc8be9044a0a9486390d51f661d4c3ad813516c61464209882512c6029c02e8b852112062a298c531086a10ec5ed4531964a10b4590433fa3ae2de219ec1f703f214c419e8fad165e00c409186d5067e2cc4031808d0e3e3ddc34990bf17c10d1e3498ba8867f1b54298833f171e0e2c1c281f903ea0d1c7cd865b05ae044c0994b8f8d2630025c6c05d00be2d947d08b5496631a4c5f746d583f207dc19e8fad16622db42988b2f024600c48de90750daa18dc32a8bc300c246d40468b610e3a3c4c3eb46d58c2a199c018868b171a1b5438f4b8d806241b40468b6100c20b4c5e14b6da0ea2f62598c531067e0cf45978123006207e40fb8fad0c72018c046871d1fba2dcc27a8b3117ba07dc0fa8be70dda2f94368872117a23f845c04b318a620cf4597812300622db2597c1f903ee3eb45a08693169600dc83a8b3116da2d0a19ecb2f0a6246f4349833d16762d2c01a907516862cc45b6845b16812db6031808d0e3e2dae7bb90be867b1a4c2988b6b067a018c86e8b9096d741d45d44b31822a3dac3cf4b2f8d362e7a26cc2c323710cf632e858f0b12160c2c68cc521ba1a4c030805d00be2fbc5e18b611706136419e8286963f04a40918b44962f048c59c43479ed60e2c1bf838507120b6c3cf89892376196c7c98f7f1f42145c1a3826906c20adc4cf82e112f51e7e08e8123166514c6298869316551e36053811909061e7a298d1bd166214c4590833f164e2c4c32e81f903ea41d459186390dda2cbc3c68b1f022640dc58a865500d21c842048b1709ea476a58fcb1f00de01a458e82d316292c7e0fb81f50e42102458b84f5035e469c0db478d807a18543ce86d59eee0fba298d1bd071607dc1bf81f90da90cfe8de838b03ee0dfc0fc8531067e2c8436ac62d1f5a0adc3498f6916550cfe29a91bd071607dc1bf81f90db61b54367878d1f5a0adc5b68b1f169a2f5c5de90dd0d26018402e8c0917962dac19f84d896db2d3c5df90dd0d26018402e8c0b179a47145b64b1fa0d618b41f181f703f219f43058f3c8f1b160c2c68bd117c61e345f245318a6a46f41f586db0daa1b3c29885830b1a2c7c5968b2f0f1b41ac18b84ea8a631b3c36d8037171a14c43c78f131fba1a4c5cb8bf30f1a2e3c0318b730a92023a3c6c78d0ca6195c6054bf380c20964175808c972f2e3434986cf0c6e18e431d878d171f2fbc5f886ed17e52e36869871e96df2dbc3768b6c96e7018c204478d8a6a16242c681f91f0a1e345e6852d18162d3c86d906d16d91e3620a878d0dda2d2c8f18b8a8f1b2e3c8f18b508a6300dc1f5878d0a622e5c7c88123011a2e340308bcb062e2dca5c6cf910246023403190d9038606e40fb81f9045e09a45c68b7700b247925c6c1f517193e4659a831716992e367c88317171947961f2802c9fb7199c7ed51e3838643627fbc1f703f218347fb51e180c6477e0e6808ea07f07dc0fc903ea3bb0e2c1c281f903ea192432782d70225476e0fb8385071207d40d781b703b60d123aac755011547661a38f92a37b46f45d351d780be06ec04551d5814e046406143d38bba0f4a8e9cf15047547465ce841b1749473e32391b4a37b46f434b8ba4a39b10ec86a8beca3971ac41f951c9a3922fa421c8beaa393108c2138bf4a37b46f4324858f0b06400c23a51c787de1e4404651c583f207d41698112a38716bc8c151c1a37204ca8dfc14d0e1946f63478ba8a37746ec16582c7179146ee2c785890b0616345ad82c91f5146e60fc81f5022546de5e082c716bd3f3e1c583851f9d46d60fc81f502263dac1618115215946ce7eb808ca3630e4c8d7c3af079546b60978f6aa3570f8c23a51a98306083a8d3c25d06ca0a128d2c16d06d607a28d1c6690b214686118822f05a9467e2d380b70b2146760d281a90059466e1f183e708d946661df85bf0356087a8cbc59722fd086e1df81990435465624391938e2a1f1a8c8c5bf0336087a8c7c3bf034e086a8c6c59722fe1ed42e4518b8b2e45fc3da85caa31303ac24c8213230f1d242e6518581be08228c1c21323031d242e4516b8abe45aa8bfc397017e07fa73cce79190a107474c4c5d882e10bc62e517d84c60d228bdc097027114362868590a2f312a429e84caa2ef059419151758b7a43028b9c25f04f945c61b2826304f90b762de86f885b30b741c182d882cf059c8235157874a455a8b7c4a90ee145b612e8348a25744ac374515b8d8a456a8b5c16709d545a612e907fa0fe0b5a8b3c3c50df545962d18f2ca2c743e457a516181b2080a891c0eb2245457e2db85610bc145761dd86ff22b944961db8f549353125c4d443d18b460e8477583bb0dfe16e489283d0a2bb0e741b483d0a2b706841a351598b72178a8abc165040144360a5910ca2ab0edc7a9414382861a9635284ba9f230cf403f8f90a2a70e741e851518ff63c8a82ec6ff20b943a62cf90e8a29f097416b514d86fa0de41bd825d05ae1bb41a2514b81b23dc28a4c4a90a76140a8a3c5b90df9451635084caa287))) (q (q (ReplayFast.packedGroup 6 0x187c3ac4f7f9e26096279ec03120da029c663c0f70e390cae16381c10656062c7eb8254998b3c541864c0983ee07e4117808300591cbe31080430bdb3f2c18641898b1e07cc2c181f901ca014423640f7844e1cbc789825904aa03dc2f681890e0530062b0840c97e711f45ce4be3822a043a5ebc42323992f465fc901d17892f2e2ce839b0dd12ef67dd8bb79e020f2a23fcb9708fe11f45f74b978b1e16242c1858d16c63ea423d8b60970f151c0c18b869697054c5694b1783ee07cc81247ed8fda055a38dc653206d04960298b390232048c5ab80711631014e1c5837f00a6090415b4053a37a014c092845b03ee0e140fc8b17045a01241358279005a0f9438d8efd11e6242c17688d08e370f9422d81f703f22d2c479871a96970e2c1c2812f16ae0b5477e88f317260b1c3f54b17a37a049422d8b9b00a6049459c803d17220a9415187570e56475458b4b1f80862e5a58bd1ad16ad29d61e68b128f3729d43cd841b08622faa53acbd917be10945ee479b8f362fb2479d1d117351e6e20c8bfe8e5310842168bd8829f1a4c5a541258b1e014c0928583045e1f942374125824a0cf4092814f21aa2e7226cc58f0b12160c2c68b43054a3312092c14f07161ca45cf8053237a0e1416a879b024a46ec67d84d900760a9440190c70eae1d6c395879711e629d48db48f3a3aa2d84025870890072d9c1638bc689b32ecc1638b58824b1e6c1c2838b05aa053c1bf8729056e049430288c5054a3e6c5db4125829e014c0fb81f9024a136401647e583ee07e41f1804b00591e6e0a7805316861364384d03f1f3513662c78583009611ba0a7cb9f00a60e2c0fb838503f2053c26c82d50e122cf4599812108fa0b1c479898b013a00b2384c38b09b2163c0a7837f0e520adc5cf80530b0611bc1c2838b05aa1c240fb81f9009640fc016860b11de1a2c8dd470983ee07e420b8709009640fc016860b0d1646ec46288f3054a200a384cbb516be2f04152847d058e2a2226cc14f06fe0e2c39482b7173e014c8de858f0b062ce426c846f03ee07e4025802d0e1223341528b908e130dfc1c48421083e44b45ff84db09ba0c9226cd1bd0c464774331433d87160e1458b414f8b1e160c1f1846e824b0f945ce405387160e140fc81f500a6053c0928b2517d22c7c3cd8bf9067a0b5c5e28113059204d45b1848313150cf60298125164a053c5f480630e122c7c5a2833d09b207dc0fc822f179635e41528271177a2f4401683e317b610743f24bd180c62f4402a841d17b52ef65de8bd38eaa08da5e8c2a517a12f2e029833d029e09b426c4b1b8c8e2022552cbd900c611ec23e8be116be199c324868b05a6473c5e0470983ee07e459d8fad07a50496029858f03ee160c0fc81250e122f4c58d4709824a1c223c8c36b04f91c265e5837f071608d415b91bd067a014c0a784d90c463da2092d1bd067a014c0a784d90c460494211869506122fba092c053067a053c26c8125237a188c34a830916950496029858f0b0611bc384812507c60dfc1c58235056e014c58f81f703f21e44016813b10451e461bf838b046a0adc0188053163e053c0f9805507ee285c5528bd716ee054c3c8800097af00c40318bd1811a1e4638f8fa7046d0496029833d029e13648de858f0b12160c2c68bd1198a188c092879097a3014c3944709854a014c8de833d029e13643118709024a1ca43c8c30917751ca62c781f70b0607e45e94709854a163c0fb858303f22f4c5db44d98b1e07dc2c181f916921364152870889b32d245948bf717da2c7c2c781f70b0607e426c870997a62ee21f6c79107d913660318423006207e40fa8125011a437c601871f0bd61ca48ea8b67236a044c1698bc6829f014c19e8bd117ee053c34a8c02829f014c2c7858308de0cf45e88b4903f207dc1f284d9045e00b4029838b06fe3eb415b8bb9044a0a9402a8b7b16522c7c5a4802f03e60fdc86a813516ce25fc4aa882500ba029c8ea814f0e112f4e7d6846e97a3014c2c7858320b211ba5e5c69516552efe0468fd720392ef65bc81c717a5148e030852320392e5e1518f6d216913667d18053067a07dc0fc8b4916522fdc5e38b9700c2048c018842f011a1c7c38e8f771e260fbc2f587d504b213645b34053867a014c5d24b9797be3eb41404053a37a0e2c1bf862300a60adc3318243207d192e32586fc971f2cf45e48bc30f1a2d6a58bc2d723710f4e01880371681014e8de845b00a62c5c3cd91bd0c460e2c1c283d320b60b5a58acb9b083a2e721e9c79b237a116c0298623171e47048dc837f070a2c544c4906506fe0e145b683d309492e3e8dc813316272c4c17482e512f12c568dd827107992c4e4ba82ef130d1fae54382ef15811f9631090de80a71e6c5958b1307160e140298b1d05ae19048dc8b15014e046403387eb09063e8c59140538f3646f43118b130cfa07e40fb860b0c1200b40298b21171e07e40fb91bd0c4619f43058609005a09b402c81750fc92e3e01e91b904da2c5458d80a702320a943108b2da13e3f44061405380a60dfc1c4826d04e20c7a029cb21165a1874595838b06fe0e141c48b1d05ae46e458a8067171e014c13b8320971f2c7458d909f1e2a40723cdd1bd165e1e6a5b6cb6d084e10745ee4b6d97b210cc5f54b3b806a00c459d4b2f8c460c223cdc33d1749) (ReplayFast.packedGroup 6 0x1f560108fec8cb718fc3238bc88a632e9c0008b2f00c60494046871d1e26188c298905b07fa2e3c8dd90e08a63018c092808d0e3a3c4c029807b067b2ea480e8b92862708fc1f7402f80022e9c01780858c9e4052017c65b010a00440298ba70002188c189801100a601445e08bc3083a00bc5e4833d0c7e2d6c08e85308cb702140088053174e0004311865b0f9e0c4c127802f00220cf43e98b6116c61ccc5b447d380c2093c08e808d0e3a3c4c7ee901d17a2420c5f747cf8022118c029465b8022014c02884630c7718ec20e842f17d118ee5ec842317b50c4e33380e10cf9053e310909c8127193480a408580223e8c000cba7010a0004049843b086a0d1a049c001010a2e9c2348bdf085e118c5fb4083845a013c0164001974a02145d3869b000200dc1a340018d36053c0428ba70002020c02d807d08c6196c5e2408380021a6c0a78085174e020c0498bc500c20c4a049c38b070a1c6c04982d4862718ec189465b96c604748d987d686272e9c1c583850e3646d416a408380021a6c042808323760c4c02e865b0f430474046465b8e3a3c4c81a8b748107039c18940018d36053c04280010cb6020c08e83128cb7020c8e2865b0dab04745b1465b88c62e9a000c085029e0f94604804d0d362e9c000846316f100060a780850d362e9c3e7865b01060234000805d03922e348e283138d26163c2c485830b1a3ea40498bf8829f02145d3814f0626101e01b846917350c4e5d381f303f2101c34d86d5022a118c07287a1053a0acc3cc83131af11b5634d8ba70daa018c04687cf8e3e3ddc3d0d0bf068d1b565d3846317d1101e5d38011009a03542038f77217e1a6c1a34407880e07dc0fa871f0f3a0234047811d03722e7431c840909ea3dac0d78b5303762d52203c1f903ea018c030805d17862d84169810886271c3c3e7414f810a053c5d381290d26118c5fc414f810a0c4c5988ba700c6023438f8f770d2642fc0a7434788c611a45ed4313974e00dc349814f88d22f82049c12d1ed50216029808500f6024c5ba8053010a01ec0498ba70626331c1a384070062053a203c05300b60494046871d1e2640d4164805300b60494046871f07160e1403d82d7010e2e9c0fa810f0276116c8698be0868f014c02d812516922f1c6018031177d024e1898ba7198e02145d3866700a601e403d831300b60494203809316862f0c5c18031011a1c74789903520160b0c7c88bf081270494029805b0626021403d8079174e199c1a384070daa024c3768b508dab00c4046871f0e3a3c4c7ee8b7d174e199c39086d5206a0b0c7c890d308b62f9236acbcd0dda2f3a203cbed16922f1c5c480310c8e1f4c0468c050e3a3dfc7c84347974e199c029808500f201ec1898347080e1b545f68bc717121f4c7c88c048dab0c4c042834700a601e402d8011024a1b543b384130f42023400083d3006200cc0dc8b43166e2cd458b86391ebe2d1a36ac313010a0d1c2038ba70cce014c03c807b1f221b545e18b8320162fc236ac053010a01e403d869b178a2e143e98bfa880f014c03d805b0586101c5f68bc30daa40d2203c05300b604942038b49178e00c432390ac880f014c02d81250d36101a36ac05300b604943b38413011a00c459c4407968a2f1401891b320690d1e5eb8bf708522fa2049cb49166e2cf45a784290fa50216189808517da2d845a18ba7177641b438e8f1320762f0c02986d516610216189805300b604941a384290c7202140498031011a202438f871d1eee3f743ea84070d262da2203c07f16aa19fc34d84068fab014c03f8ba708fa120c2038b8b0dab199c32a8fcc880f016c39090bf080e2fe45fd86ed17f9101e5d3845b17c22f943768be6812718e42148ba71666409438f871d1eee3f74203847d168a116c1e990bf168102162148ba7010a0f4c0188b33167a1ff422d8b44810b021c02980850c7210a402d81250b1e16242c1858d03ea023438e8f131fba102427a87d516b640748178fa9065206c45b7808d0e3a3c4c36a809316ca076c5ae47d58852014c02d8125011a1c74789871f1eee18e4214880908fa2e9c81d8bc508b642fc5e0434780a6016c0928ba716922d9c0188b81011a1c747898347171201fc5e3878d8c8e1f521a3cba716ce2d240298b810f1a300c092805b0062023438e8fdd0e420d1c6024cc7998e10a45c0cb8108462fda663cbed177710ec21a8be908b62f625c0c429083a116c5ef4b7b96b2414c5dd453189062022189c053010e020c140838500a601f41c5808305aa020402d8125010e2e9c14285310e360c4c5bd8b690d262d9a5bdd0250e3a3c4c5ba87d72176300a5bacbc70d262f22189cba708b60f4c6638b7b086a2f045c083130fae2dd43b3841323ad2dee66383d316922e245e3880316f5331e5b3843516bd14c6043805301060a1403e808100b600440928cc70a622d9c21d8b628a63021c5d38f3d087614c421e8b85168a2f148968bf50062029c16384dd01ee2de438e91d69e7b2d245c48bc7100600c45bdc0a701ee1c7418991d716f5331e03e80810106016c6638b4917122d9c5e388031e79331e02d8083010201f434d8b63170a2d145e290250062029c1638cc6a04b41b459c4f839f061ba27f0cbc5058e2d8a7e8c6c506993f2e7b58fad8256014a7c8c6510d153dfe1618f7e8eb3)) (q (ReplayFast.packedGroup 6 0x2c96080917a964316cc8d44b1d8746444a58bc03f046d0cee021908a828b051419d49f98aaa27e258ac067205512b61f084ac85f708ac17d428f84520a3a385c2290e1511fe1cd847e954b01bc870429f8c460a7a53ac3a71d1d26262d390f48e430f94802406d80da1c8248dc3b910291f360f987cc8f6f07d43db420587420812477c3b9232120261e2868904c23d92401ceeb040e02c47c547ed8736167439f8f0503fa443479147d78b32054c1cd81fc8fa709747fc47cf81ae455a39dc0d902cd1cbe0f98f388e531c047e047098b56165c2e447058e76084236ac3a50409199e05380390fd9196e2d98183042118fe29b8f488c770ef4382462d83320efc1a14589870e0dec12082b88a630e8c87f831e89b30e5487c447f8b3a07fa232c3bb078a3c42229c5a9040d101e22984650b2110163158fda868f00dc30a8639068e023c38f871d1eee3f741f8853b16e50d1e31c80370c2a154c2a48e1707e10cfe8ca85008627018481a42b39f4e4332049c0430c420fc2042c0730282074c0d940838ab615642a48b0a805f07dc0fc80828003000458c8085005e01c47d6402f810a00bc5d38093012e101c029903f08c611a47cd82b317d62fa42158bd885670acc5ee841f17b50ace20c841717e903e65cd8ba308322e72049c085080e2e9c0fb81f9012e014c2318b57173e024c01683e517e614c2049cb57070a08bc8d088ef058e2e4a042c02f010a014c092838500ea0e2c03882d501f2024c03b85890b1a01cc2958ba703ea200c15983130132421a189cb7f058e2d52159c79b08b63f84210843717d503e603b85890b1a01cc29581f51312263c4b28099170e250a049c08500a601dc2c4858d005e01cc2958ba7165e09e4029807700e20e1403a838b05aa04948dd83471312263c4c583ff09b10216203802f174e07cc2c4858d03f2118c07282b308d20a74042903f00b601dc03a807100e614ac07c83130f361924049431383f207cc072829d06261012042cba7080e11a41598463010a11fc051833f07ca30241b5827e867f2e9c0fc81f301ca0a74159802f0f360cfc5dc8bdf06271884189447f880e2e9c0fc81f301ca19e414e846300b601dc03a80711f9e024a042cba7080e07e40f980e50cf6198a017c085005e01dc203870888f706045be43d38146078413f402f80022c6423d8ba7080e00bc1e9805308d211fc5ce8b9f0a6211f47e58b568a6307dc0fc891b123e00b223fc72917d2106c5ed43d3805e11ec1e9869b17d10f4e0388b5708f600bc1c28075071601c416a807300b6101c5d381f303f207d423f83d3012e0494090846901ca0acc5ed829d1af21854189447f87ba2e9c20d842117b62f145c2862d062a11a4113903b09ba2d143b08e0116f10f4e04b8f2b131100be0178ba707160e1422d846307a6014c03a807105aa11fc0388b5688ff01d44798b93058e025c4c4447b805e2e92203c011008a014a159c1f303f20acc072440597b22f6c5e087fd16bd0cfe0f981f901ca0a7419f861506263f6219fc69b17b50c4e0218312826b010c85a402f974e188c82d8ba70c460c241c5838505ae00bc0428071237604d419f8097068f04941c5837f12ea09e415b433f824a0dfc1c2829d012e09ec53a4135805e004404281f303f204d414e809701c904d65d3802f0022016c042846308d201c404b8093826a2e9c0f981f901ca0acc04941358b1e16242c1858d17922f845fc8bef214a3ea2049d1bb07160e1416b8407012604d401887531e2640745e8812116b504d65ed812116bd024e6bc812116b102160008b188063010c310830c805f00045d3805308d200c402287cf005d00c65d38623207e198a017cb23164a2cac5908b1d082e1cca000cba7000202145d38001165e2e9c0178093026a0cfc1a382c900610cfe5e1841d08462f0422d8bc4826b2db422d91c880632e9c0178093068e0e2c1c282d70002021c202863b08d240c4029812500b6101c09a807908f61d9c209833f006200cc59a447ba03a2f442118bc2867f0cfc2118b7723ae2e0a19fc33f1709101e0fa810f131611fc5cb848317d110165d3802f0126116c58a43d388c604921a3cbef083a108c5f0845b17f10cf603e8f6a81272e9c0498000805f2e9c000862320ca2e74000802f006200cc19e83d316762cd48188277168e2cfc18d86d916990cf65d38407005f2e9c2988463068e14c403183fd005e000419e826d080a1b54046871d1fba2dec23d8b9708fe414c5fc447b80c6023438f8f77174e202431f8469216a2f82202c26d045e018c0fb81f903ea01ec7fb8ff3005a044c08a83e3011a1c747ee866708f62024202863f09ea196a333c063011a1c7c7bb8bdb216a35e223dc47b1751196e0fb81f50cb6302c3908b8b04ba06da32dc64f04ba1b1a19ec06307160e140fa82d70cb6043c08a808d0e3a3c4c19e465b8cb60ff436a8809172e11fc3e98bc4868f14c45d380010c46199c324867d08c611a414e82b3154a2e9c23484630c92199c34582c3068e0b4c36a825f0fad1b5609486d4868f2e9c234846300c61cbc0948bc5068e43843af90b48e5f018c046872f0e3a2f0478990e0954b018c6bc8bb50252023438f871d1eee3c4c1f785eb101211f43458b5905860b4c8708bb28faf018c046871f1f4e0ff45d3830d0e5e17ac5ed8aa51011) (ReplayFast.packedGroup 6 0xb641c390cca27f0d841ea47f780de1fdc5525121a24218ea5e3c20f02f245b43e986ed178d448e1d887731dfe0cdc106824f01ce0b52890c3870fa5073e0e78740a23f191412c42d186061f4a05ac2d101693bb67e0902d1dda3e42132c26505a9444e31482baa21b19bc23850ff8e5a0a3a87ac3ab07953d661cd859d0e7e3c147ac4b5387622d4a7acc47f1eb21ba2873c18d0b660ce48908210879f0edc1e746eb8b3a0e6c375847e96c31a1c5b0509d8d764522700c36b1c01403e00881769df70fdc0ba8f8696eb169423a858b09e127ae4f590e6848b091477d8b749fc3403c0514efb86ce091477d8b7493d727ac7f04efba13a0f1477d50e793d62b92870c6b121c54376314862506452dd61798b749e070b5c16c82971e052a0e0c381811505436e315867ca19b1bb486650d98b7a1bf2869c10b234143460388ff2a19b0b3c1a250bb8bfe19f20d3c1a7034600b2700c2fd1c0142d61d88b6c809f013402783229d1f01347474fab8b4a3eaa14dc011021902d605a829aa1672dcc0514be98b520e945f450a5896e1642800c3a502de3a3a5c7c74d039f149c0e747cd874a07cc2d487cd20022e3a84ec2eb048a0bc45474b8f971e2d02845c1f30b521d12844c80721f1421e18e86330641420e1d2816f0646013c1004b5585fa2d52836c39921f1385e3178f6884a705a470b425184a609448a0506b80a23ffa832cf2f1e45414e1798ac905c62a82822c5a508d940a60a99004a0170bf45984be797ce2d1a7a9c3b91ea51bae3a386ea9fb305e40e74f7f86ae219a7a0c5c10e89192e324864a9e673d041e54be58d7612a4382c5b30e092e4e14882b896df166c5b74b798b360e4c5b7c15303f906760ce9142922b00640158176848b09141e282f3048a0eec5bc424d87363cca122d04516de09141799045122a2464805824d04ca3f62126d04505e6402c122824d14e62b941d88aff16da1d2c77b8c031479093648a891903ea3cd412f8be51efe28f2122d04516de0bcc822891920160a4408a8f6505aa0934539905300f240ac57283b120ca1d2c39f8ef7147a091423f8b9301760492126d00b05220b547b282f3208a245448c83a303ea041c0828b9317ea09345d482b9056e01343159028a0cb2db457f5057883631d2822c367208909161d18244a0a70a441d1810b1ed63fcc01382b7049a2e4a601c39b180541167ab900aa0570bf41a1500ba0562dbc8054b7380e62dca5f2c38705fe2f92602c39b0b3a3012375c8130dd540d610f80791e1540ae1b3900a9f5b0b246fb4f7f84820e8c1cd8f7f1f5a2c727bfc59d07360e1c2c48f7f1e5140a61d183230642092c5cb5025870e0ada805c2f32015405602280a2a0170e8c1e68b78969b169c5a6500587363ccc3a3913e9ff312ec2c84ff79bb637743468dd89fdb052c0f44fe186aa27ca7eccf3917ea07e409280e1005914c6126853097cb3ca40658be49f9f0ee477e4fcd808e0c8a5c9c3c517253f2e1e18f3496c7169c5b14fad863a1aac0a58be71e653ea61d5835107953dfe05d866f18093d7e3808da884cf17041e382669e930e543734f3d8d8a1bf2795c16d06453c463448fb497271a243438b929d1f091c18e4e17848e0c8a32cc3c50d120b5c32c8b6485bf0f142e087450c222ea434482de9c0309743164cfd80a213aa663c1db043d302e2bf858b08e92fee0b682ff17f530261198b96980b1ba47ad847e98073c1439f859d08fe1ba405d8bfd8cde3d32160c2950719065e0cb82c097f3038c100457997f20ffc2bc850897f7064488f4bf9892a0ffc2434bf781763ec25fac1f705fe3cd25f9c59d07362f9c0fe4ba9820e2ea25f8c70120592fbe358855321cd2fa60b7918497cf3d6c7914be581ba00b25f0c6ab0dcd2f7e78580b116f92f6e2e08f1e97b33c2c05a8b7c97af1adc1904bd182ba05bc0164bcf8d6e0c8a5e6c5b51f792f26780820c93d70d5c1a989ea978f0e1c16b4bc5875e0d5c5db865a8f470eb41d78a6284cf099c03d87a2978717d48224bc1830e073a5dfc04d20ad2eee1c682950d152ee61c3837d07162e325daca01031a27325d9c38706fa0c7a5d4c10500592bc64f58af1030629a2473c8e311ce18425cbc2ff00592e4e1d18f351e9e0c043084b5f8d862d7a5c7c15d00592e367a78cfd07192e2e0278ffe9713009c0864b8786020e325c2c5f90bea1b1a5a1cb4306492e0e1c68f4f052a18425c0c5b516ff2edc7de4b7d843e3c2c03c810c96f7008c0d94b6f85e62dbc5bac2f115412dbe1798b6f0e022dd45bcc2eb15912dde7c8902c96eb2ec448a8919069e0f1479c8f3515ca2bfc17b83010cf219ec308868922ce3f042de8a7322462c0a5b9c0711c152dbe179870117620bac56483c50b123cd25b6c0eb0b6a084a5b4d02d1f223f025b3c24b05752d962e083c70df92d8e0b9820896c31a243084307860e0afa5afc6bf0c21200e2d3880296bb0a548594b5b875e084a5acc68721652d561df838c93130e944c44b53831a2d462d98210969f162c2364b4d874605cc0718208969309241434b478b3a45fa5a2cf3b0b3a3d6c8bf4b43870e0afa5a0c3a51dd52cfe1208286967b00fc868434788360d1a195c06106552cee0f9919e966f16b48c44b3580c2477a599c42723c118fe2d5863e96630f048ad4b2f813245c2595c4af22d5)))) (q (q (q (ReplayFast.packedGroup 6 0x172423c891ea44b130449585830b3a0f8c9128daf24b61f742e685c90922495292dc73f1e0a09342628f22a44b13042a5892a8983160c91289230d62160c91289230bf618341f18f2310223bcc12686b70982377a912c3e307d2167c91284eb24b31aac0a58bf2a44b0f8c1f492248b0714d42c152578b721d1290dc3e307d21cfc782824d1e46052c35584f0916317745d8925a8b07160c92a9257116207d492d921aa4af16d448f5255a4aa168490dc92b221b16b448f45838b3a443424892570b06496c49585c9243649643ee85a50e7e248c262824ca4b717442eb87448b0712442c19259125617745d852598b3a0f8c1f485c924361f74355873f049a052c26284f11245495e92b910d8b3a0f8c92a85a1125644342e45257a4ae24ac2ee9044a4af12441f185cd24361f74355873f1e0a093423f8bcb029602ec3378b750d62248a92ac3e707c6466c23792538cde494605d8c04a08b0f8c6dd46eb87ce0f8c1f485a509d2411423786ab0cde02ec37544c39e0a1cfc1f18f23049a1aac0a584c309de248a196c4c507e5095e19682c904ad493e02f924e8feb3c4c7ee87f504b517b603180350bd9493e01a81c1011d49361cc86770b2a1ba2925c3a1100549269248dd91b9610846df4db79b6e352427d8dc69b6f13e427b8d509a5b130469284bf1a59130626184c11b6d48f630d923ca49349246e684251b79492621b841f1b81491e2cf85e0a48b16e425251798fba3bc2088c1110bc53d2e1cd8f4b179542b6091806121594266254909922f1021619484f50109490e0318033038e023a3fbc2270fed27a615889e906a627b20eac14103aa06ca862c435218949062b08d70a47f191c58a8f15006148f6153830c99930a9c664523b8bae430a707c5a51c1e13c291cc153039e2dba91bc4a101d248ca91ac3990cee3e0a919c5af0b2a4702918c35321e914de0a9824d0f6a14da917c5bb0772087a11fc621047d2eee1d18f35177548b601d82a523aa1d8c39685eb0eb6427a3b1cb1523aa1cac3b14005800a022a915c0d908e148a603880a28f8b00d404645098f8a14227f4c6471fd114de29b8708a44f16842f152258b3e13a2911c5a509d108fe11f83f2a01f0074807522181b60aea7b6cf6d07e5487e2ac85cca43b06041d891809e13167c2ae8f0896870e8c1208b42860f0e8c1c38306a43716742e38f751e4544363ee873f1e0a11fc5e580bb22193c961268f2504211fee3fd8f489ebb0e7c7ae47ff878617043f4821f03222ea23e4c7c90ffd4866326840ca42f16ac2a085c8868f018c1a34b33806a2cca0c9c3650325094e1b5825296b30a645ac5215807e42da909c38b000219bc1bf82bca42300d46bc40af80de02ba398c0790e6103de03280f6a2570e548954f838b2a3e0a799c3931e6538fe3ee87088a6318942984d039c7e340c1648d16a41f0e64373520d8a96282a799cf3303fd42560ac9094a40b189c902520b875e196a653c01b00220392608c5af0e7a1cfc77f87dd042604842e54c0d981a30440918ca6a3df47bc608812919d547f68fd8c6723fa32422c0c58b0b0213b2904c38106f20c7a903c16503d94806116920096c70e945b14ae789662b9a26bc30109ad2d560fa8b54a40b01441fd5203872607fa8fdd1fb1d0a1074752520184620ae28ffd1fb18ce47f620d8c76a3f710a421a8e6ca3f319bc0005095896e4252815c1a1205547de31383fa94ff15042a58a7e85ff0bfc1808ff8a3eb0e946048321063e08b45e851eb845a47aa38cc5af0e32083a02cc24700b147ce06a802ca3e30bf41e0834295cf0bfc573509585fe42528f7c11d024230ca6e9c6b5063d1aa66e68dd30dae367226bc6b30d51133e26b84cea3db2d941e38415043d2e0e1d18b82896b12d435e852ca3d708bc13e51e987821bf2880c3a32201479e1c0837906490c161e086bf0609303608e8119181927fe2ac89fea30316bc8c0821093ff15042a589fe960b0bf458251e5970a3dea8f1c51b043d478631886b6996b478465a81231865478609381291819477e1c3837d064947762a0854b1601052617f81590291476e03c807b2055475e1d281f3172f3d3c5cb838ca3a301dc09c4d9385960b1c6c94e3f85960b1c71f51cf8c0217d435b479184821e428e6c0d908a5472626c83951e9547162d783af2383172c3a48212a37b0d4c52451838b5e0ebc8c151bb86421a7c5ebd08717ad46e63c085cca36f0d4c4a251b58b5613fa8d9c35513252ed61cc8a8496f7006c5bd4af18766196a100c20115e12cae1dd915295071a24363429b8b4e2caa084d17102121842100ca831769058e06e81630401004e009829aa35b075c10f47d58026004408541098faa009c08451a98cc609fa8d3c5bd22cd46861b58247013e09f2873c3b121cd0b460f781f1141d080e2d481630405064e0c982d0a2a70d9c8a9519f900e3cea5fcc3a717f1448e0c09122a32b16fc80b420381be080a8c4c3950dd1461604c8282a1a7009400f90d2a2f716942528472a2e3009400f8108a2db008c00e810c88ab16942c8845509e12f062a48bc0a0331b1480c4305860a0d128b5c25d077a3d928adc4a51bad45362228590a29308b4117827e8487090c07082ba9eab0ee47aa47f787ba1fda8a1c0eb16413cf61e08f3ca2830edc1b0913f229a0f32866c25d0c76) (ReplayFast.packedGroup 6 0xf6222fc45f11a211b4178883888db452c444445fa3563d021f4c0191f6d0f9e210843b18c50f961f2882d01d6229a1f2c0f501da20821f1c1030c29006611283e5098200645b183e50982006424883d907ce0f8c23743e58032124423c866f0b42000492b401991620f9400c83e707c6009c22f83e90dde0394251876888bf0f9422f853509821fbc45883e707c616a423a846d2116036492247ef8b9a1f7478282250fdd22c61f286090bf619f2377c5a10c1217ec33e892287cb3bdc1f288b10dde3dfe3808dd68ddf1bbc746c3671ead1bbe30486030d150f9645886030bf6198c22f83e50e0224e444443e587ca0f8c1cf83bb079a22243308db11b821bbc74648b19162117a493c54b0b9911be2d4846e8de70e841e6445f88be1bcc84588888de703e4260845f0b7a1bcc49385411bc53d7608187e89e03482c78091ae9e8348941f283e31b5a36f420d8dcc909b08944264d778306352a5b1c497094220f249cc3e31aee36ea48cc7951f7621e61128878920710a463248f79f720f2a473cf1f1eb9227e0fa8f4090db089443647f187760e32237c0d908dd1306112889f0fe20e5448c914b09811fc6112889f0982452c48c84c1044a227c30683a511ce204c3c592310fe2240c1a78f7f05fa059436a8bd691cf43e449c88c181b22d8a423c3c90e011fc630486030bf618347ef9231079646bc47b89030752230417982ef108e239c081825d0fe134a66968d289f5316a406c82089f27438426c4dc5873a3712015c02b00420d0481c4f5d8c0618343638ebd878e4642759c5a922c13a3620e8c369d0b162458e4dc585fa0d6c1904d99872a3ea26c7c2fd06b60ed41a14d7787ca37248d5841b1bd933563da85cc9133213444c818310d92226112888890cf042c2f443e983e60fa2429cef70cf91e6e37f91588f2736dc6a647458b6e14aa22fc6030bf6198c22f83e30f26214c1f2879b0e8a3352429c45f10a615542ad886690a7214c0508d769afb0ee48654d77894a1e4a695cf5d1f2533561f18cd5083210947464cd587ca0f8c73a84311d652e6e2d185e288bf0f8c66a845f23562e6a22fd1ab08bd349615380308b070a9c91f445f87c6117c66a8dd908361a5c743445f88be46ac6ec445f88be335420d858307c61a4c74486f31d1533561f2866123563a9265cc3c121992ff61528cd497372e6c73b841b1d792e6e21084171d09214e1f183e510a646ac499d1fb084e10f42198e6e922b10642128c68847f010c11f485387c60f9430185fb10a647fc3318c9090a717ec30183e5122a106442949158bf6180c1f18c6707ca318c212866318d123ce2188c7890a710c43318c78902f36bc6df841d18691fbe92688728f2b0894447461587863c2a1ecc497111d03e62d0822501f20f6492b44798b42466a1f4c5a324ad0f660f9888881f30f941f180f8844b0f941f18479044a03e61ec83e901f22e7420b88b087d318541f383e90e8a1e4c2e985d90b211e4e1f291ab24911d161f383e90dd717542ed85908c2b0f641f28dc9243610644588de28b070f8c3a243d98dd60f941f18dbb1b562e6c20f85831b5d089623c83e507c648dc8d586151b5636b46d88429084a30bc6d78793102e17343ee873f1e0a09347918bcb0d5608940f086d71b3108963378039029602ec1f183e51b560f640108019014604bc67382a900d2029c3f782250e1a05345a18852844b089c1128794902f1e4c30a83e307ca36ac23c9237235636c42148c2f1b5a0f6440b84c1025e339c03480a70142219c3f788f31a4a00e48df48f388f20f8c30a83e51b5646ac6d88429185e10946d784c101421e4c05d81fb122a137c82247ef8ece1d6c81d90c70f2b361c1358d748f2718541f183e51b5611e491b91ab1b6210942148c2f1b5a11fc658873f02621fba30ac479246e46ac30a841d0832106c6e68c370f2602ec098847f0e7e1fba3c9c4790c2a106c91b91ab0832376420e8c370042006465c803d0f26413485480a31a56353c0dc813f0f2a1fbe3ee85cd09811e5692d879511e51e4e23c91ab0c2a106c65c86090bf61e4c14e82a90cfa37923c9c4790c2a106c91b91ab083a30dc6e6812f19de32e401e84190c12180c2fd860d23aa1cac3c988f30fba1fbc2e688e71266120c6f3869d17fa1a2a479cf0524b63c8c30e83f28ddf008400c81e1014604c4097827504de32e46778d7d1b1e0a9491f461588f248dc8d583e5004200646de8dc1086a18542188c311b7e1bbc6cd81e1014604c4097827504de32cc6748d771b1240ec78a909e8ddf11e41f291ab1b8237242188dbf07c623cc2fd83e70c1a371435b84cf0da21bbc6e34dc587ca46ac6e086d71b89495678a90b6a46f11e48d5922587ca0f8c9128dab084236c2912c417085a370290dc3e507c636ec20b8dc8a357180c2fd8662a0af10d482b504587ce0f8c1f485a509e211d40a5866f123f247c126502b86be40aa7adc22904561c925eec3b3246d2e7e3f9869c916322c45cf85831bad24ae12082ba8e8b2f743a2492387ce46aa375c6eb208a0f8c2ea85db17361d123a0c14b04991bae1f18dac8b0717642e9874489871d0435084c8898309144234479898224ac2c1859d244a248c23c84c30fba44342e584910dd5247e7ad8bca88f3160c1f28dbf08f21f742d2921a88f31304495859d0b9a)) (q (ReplayFast.packedGroup 6 0xe340fa88a1035a11ea58bc6050bfa22263319148902f0aa41538cca8eef040c16a476580020e747a746919c0e0a946674579846208cc1cf920123f20e3226fc691102d0d6633b886e868702848f543198c0a007c7cd4125822a182c2fe822f002e007c119822d004a04941ae83190d560d641e08343063e2224191839d01ca074c6558caf0cfa32ec1538f2e86b30d748f54319878215e41ae8125022a17f411780170c1e08cc116802506520d141a18cbd01ca32ac65686b70632137c26d8ca91962053c3a98f13205e10546594319824a045400b80250af232f40728b3904620ca41ae8233045e0d141a1838d195e32b41168cab196e0c6465481cb17ce06840f6834b196640bc3b087651f4e1ddc58b82ed06b12f9e4248be710a132f600b8231003e0094436457986ba049408a8017003e009465e888901c913962ca9216824b15e427280bf01760f040928f4f19c621d41d082ed11d5338e17184e48af30ef427285fd045e08c41168eef1ed20b5a272c4e506c20bcc46444e589ca0bac46244e5845a13946b9822f1b0a182c2fe823306520ef43e983450af21d847d3823b0cfa368a2bcd02f082a366a272c60b0bfa19f41a7822f046613941e0834489cb3c341a7822f09ca3d0446f8605003e23347c285791b120ffc4694579869e3c34272822f046618b4450857901d6234a2bcc34f04663c34194822f09ca18b400f86051e823e1467187d302f2233445088df0b661ae4107874f0e9a1c547b9857911a5338e4508115045a23148b880e919e233a467191d3205d3d061198b3089cb3c341a780bb0bfa183c119822d1e5e0e7418e831f09ca052c355820717e621ba797c85106ae2322786ce8d045a3bbe15482a51afd3a3e3c781349d1b182c2fe867c9c3720f43f449a9893a26a26cfc25d1f5d2086250849712950b6e16d882105a934ae12289ac97cb245463141cf839e09325dbc53b17c908765db82108037006c008821c998b05b47844c118b321daa604cda71b3e1b3c6d04bd18b7618f25dcc3c310292ea61e18018843b16ec0cb80ff04392e5e3128f7a971f0edc77e4b8d8a8617225b1c3a10b460ccc5b18eea90073c2c81a88029713008c00e888897071b0435e861096c748bc45a891a96c3154c1ab923896bf16e437f83bb0df127d60a5873f049924e62dd87b6924f3bfc77346f78b7a1bda00cc5bb102a006410f4923875e2e3c108491986ae0e54780490b8e7e3c147a1824c91cf3bfc7dd48dd8b46456246ac03500c2331412d48d1806e10bc03091c691730aa406148b58162013400c47a180ba1e82458c07d1f39229e919836f1f05164e2c985c88ccf0934333847e906b0f1c41a48a5872a43e47978d98913f16dc83e463d8b42128c2f242578c7a095a44ccb050d8d006600c8f0c911f006492547ff80321ffa444c01923e921fe00c8b8290f30064604487380322e5a436c01923ad219e00c8bd0834f00640d341978032065a426c01916c11f3600c87cc907b00645d4483980322e32416c0191771209e00c8b5e90070064401482180323f6a202c01908091f1600c919c82b700640ad479580323e2a063c019018d18d600c8ff08c230064308402d803200b208fc11f0c691bbe26e85688d231a446188419185d1a4621984271b551a3602290a08c7f4394295460380c21f122f6c4230bd917ee023807303a6028a2f4c4991ddd16261d783930b2e30440ff44e9895e1574274426580320ef414882fd1e722fd40fc92131d1e00b48ed826489830eec86c446f870e0df418e446b803203248f940d18032034470d402f803200bc02943ed806e0fb4046445f802a4032182c019060a2d821f4c3af072a0f2a1f2c3af23010f6627e8dbe879b0e4c91842258d7218fa07cc9f50fb900862dc86f68033006407c84c08033170c00c80210e0224e200cd10d0042242c2e186030bf6198c00c87011bf237b41ca86910d1a3e0a084c68f1b9d00ae1e086fa804f16f488740218056009c010402b87d21654260402787763e0422f402187d2130401380210b5e11ac4364021804e11ac436802107d213042e587db1dfe0eec0138019109a156490e810901ce00ac2de86fd0d8a089443f410988be00642f4891880571c641128898804300841f484c122960f62013c3b908be00841cf83cd07d2130400c8f5d16ca1704237821f005611ac00c879510f2213434285591bb900862c4810908be0fa426080190042009c4108b63107a042c2f4882d07ca0ecc919458988be008401387e91d1a0432084c10908d73bdc22f410982121fa408483bb03ea227c2358021171111ae22f839f05220e34794846b0b11042622f80190042009c43383e90212130443c884d10da1e542ac83b3166d18361da86ee8c130d6c7d741098212117c1cf912508be180c0108d2a821311bc00c845f104e21e400c845f104e182430185fb0c1a04244398019107233ca439c3e501d222d241cc6850f29209e1db8f648fdf0e7c892461581ae0ada22fc2250c2a21cc22f849107d2130444785ad24691bbe1ad90b08c2b452c30a85a9113d18564c483e90982165422f84910c2a1f6c3ee8eff1e0a1bbc41388a511ba43e41b78b6d11a91bbe1f484c108be12444c4859508f218562e589270b5e22e223cc7dd1e0a4932237c01916ca1704473446d83c2075c29743d9844a) (ReplayFast.packedGroup 6 0x3f5c30a46db8db6378243dc6db1b4d0a6e0f985bd095e119c14d486f88b211345174857802a00440d948518bba15aa424c1f7018e484a41ac2910c751ade2de86b6905f1d2c77f8f050fb6462434c85ca905b0e4c3c187851dfe1cfc77381bf03f920a62e0883490470ec45db481b83ea3f2a196c04106591fc621389148eef10b482b46b7834240622efc59f0bbd1856030901c8c1f157444f4609873e0f3a302c015171114c61da860889d3167c2744389870620b216fc67916b909460fa82de844f089c12842ff87120bfa1c7c35517810d6601d90de868717048f6431f8c4614c2188c5bd17061be2119c7011f7d06b65ef816682ef12cc275412591ee1722012c8e70fb5005e00b802502070e7c900866f000200a611882330fe1009600b8231045a3be401480170206009417481771051040e00b81250cde040a092c017046208b415b83a3002d040e05d80e3180a2202014c017046208b409280170622040c00b8231045a22041d380288207005c0818231045a0496092866f17962044779847f01762eaa092c231045a3be2081cef706b100a607182b6804b0e8c307401f874e185200bc6050bfa222400b835d118d005e1b58851024a11ec464822f003e00a4012832907560c7c4628017114206b40c08d47058e044c66e4017802e08c400f8025078e32b4436838f11a621bc1e581030f121674471878119c50c7e428812508f623241d580170462007c01283c5106221b43bb831f11422e04469412588f623241a783530d6e231c42881250686208a35bc35708f62322307c231045a036c15b457980762cb218fc391072621ba18ccd9319e60b246724311876e15e20bbc2f305d623aa081c3591036040c188855d0d6e05da188c81b02060d64188882f045e08cc307831f063208b442482ef118d21261c983ab21ea21246d1460f8c1e0d5c1a988568c1f08bc119831f06330de418c41778bfa005c014860f045a05dc5e7482f862221ec1ac43198d8a0d12188c10306221ae44178319113d20be40d810306b21ade2fe80170052183c119822d02ee1adc43f431186b2040c40d8885075220bc1888baf1e9d22161a78393046608b41e58da30f0a1aac39f824d029621fe188832490eb1aac65d482f9036040c1ac834f072608cc11686c5062232b445483cb1b461e14355873f0e820c92188c3a3061e0c4478482ef10a240a446c481b86d62c5a081c87506b20f2443f8103105e0ebc1d5888517962044779881b08fd221633b8f0d220e2282417c6050bfa007c17788df239223647c288d30ac6198c41788cc820721fc2ce8231045a040c7998f4b017619bc1d182be905f151433083ff1d49040e08188a90c0a17f4117822d06ca46a2081c3ad0756441c3f488e902060bcc417487f869e2c5a43dc3a3063d21d61ac8875195a0e8c1ac8875079220c48758b3890eb08c4116887f08fe02ec43a8bab10f521d61a7831f07460d5c43a487f8052007c0d783c9045e1d1c4098bcb10fe0d3c8f8831f07462f9a43fc74710262f2c3378231045a3be443dc87b075e21fa43dc39310ea0f2c3c28f0510f63c0443fc2ef114121ee79d88de90eb0bbc428486986ba367a424c6ab0f0a27d4191481b8c1617f4116867d10622ce48758eef11410c7e119822d063b0c7c92c831c900316ec10f462d894640221acc875112a18b46b9887b0756206c2dc835910920d5c1ca8605003e32dc2ae84af110a3e6c2ad86610a521ae4400462d90ea225440d85b906b221241ab839510d20ebc65b855d095e18b48d787831dfe0ebc10e8fbd02f221ec362852c90eb0d64424839510ea2f144344875878e07d430285fd0c1e08cc43f82ef10dd206e1ac884906ae0e5430285fd0c1e08cc44d8595111622545e2921710d21f9c0fa83c70f160f2c1d6887f10ea21bc3bb82ed1035222e1ac889b10920d5c1ca822f0466222c43d8d7307821b14434834d075e05e47a0488b86b2212444d85590b2a36643c487810b9216b4445462d8b6a222a1acc62d10f60eac1a98cb706b23af443483590abe0dac316887b045a05b419186ab1122226c2de835307560e54302801f17c215bc10e81791e5d22461ca88911c0d0d66316887b06d6181430786c7112a1aec11682331cd205b418e83a31d1a0d646f94f438b321ac429d87fa97c30d4c1d58395246232dc3c28f091e0a2f827a0c5af04393cbe7cd910e9123204c3c592308c5b0d943168f41112918b61178233112221a41af862c91230d942fe860f045a3cbc44886b70b3212a426c86b10a760c8c406814b22893cbe119822d02da0c741bc83a310de082c170834321a621d2734c87b112a224430285fd0c1e1adc36383530d761ac47344f0d8cee231a5f3c67717cd32ae15482a71955381e2ca8f489b4741941e546df8a921aec36f4cad83ea32b25dbc18d176d35ce1df822f046606ac7e84ce38ab216b42e44ccf8a96164a454c3af075622a22efc5b70aba177a665c5af0ab232f62ca85c89977052c7844cb7a3922242659c55324711dde117823107861dda658c54d0b2532b61e38f4e9953146c2b5480187962004370483190620bcc1778822906320c417888c897cf23244288351118d2ce659c88c505de23aa59cc2e505d2232223dc3bb08f51d96266846688f71d9433b8b170462007c014823306d2429c1ce8851118e))) (q (q (ReplayFast.packedGroup 6 0x37fc2ee86da810f00cc3fe40858066021201dc0331bd600146dc80931f8d00ce019811f187900ce0198d95046a00ec0198d9500c200146dc8037010e3604090808d0ec21d9c7bb8413011e071c697831b1bf618741f74121800a36e401b80331b2a10742198dc71bc24104857822f1aa102360198d9500c200146dc803702421e3c3cc8fdd0e462cd4047808d1bc206e40e08115026a35448208dc71fd213d439841218066365403080051b7200dc11b85eb0c3209640908df2846f00141f78db8845f0cac67a4135823a33d2090c2c30066365467d8fac810f00146dc8087006e00146dc8621047a024e3ad87970269021e0028db9006e10742198dc71bc219340434033800a36e4327827304da09c461e8d811b4e00dc019841d0866371c6f08087a08242bc6a88cf50382062c38f8fa7216e2212019c0051b7209cc61e803704da3604019871f1eee3e9c049923d006242dc25e8df3053a2242019c0331a5e00146dc8273187a00dc1388da704da360411787a1249e33d46a888b5163e32fa019c0051b7209cc61e803704e2369c1368d81038e053c3ad8413031633d401990af1b8d00ce20e9242800b001461e80331bd6021c1398d94810f00cc6f58005010e30f2002c005006637ac81881211b0209dc6f08da709ce1b646fd4121806637ac11b8dc7217a048211bc0091b2a00140198deb206237841388da71112187c01a90cf166508d60048d80824300246ca4005800a37ac019c03308b60c4a042c6971bd500ce34b8df2800b34bc0028cf5010a371c8308c3d006642f46ca80091b023e8c0408d51065600ea042c00519ea34bc0428dd508ba32fc01c81211b2a117465f80a70232116c6f988b90e5a1d6c136823b1b01048622e8cbf0c8e116c6f982a90ec50216042811f84e63654043c00904f23602042cd2f000a33d4090847d187a00cc2118b1b1b2a09c46d39243010a1c7c2f58fa704da08f46c040858846047a01dc2771b4d00163138d2f000a36041368d9504f209dc61e8da70066021401d8dd50252148c159403b810a117465f81230a4600ea002cd2f001236540028dd508ba42bc65f8dc7054a00fc1398c3d0246018c1388da7010a2f4a002cd2f0012365401f8627010e37841398c3d025209c46d38085046a136c1fd8051197e0a9411b87570eb61cac2098004846b08d419140879a5e00246ca82a3055e14d40438129087207244a4827103d90abe1398c3c854704542488273187a04ec23490bd1be6371c30d82a70bd9073609f8758810b07340e38de1206234ba004c085187a00246e390610545096e83b825a854741dc6f5825b8d2637da07bc0a70af102160048dc7006a096c6dc82a31bd6193415784331bc23e848578d5119ea03dc08e8085197d0abe1518deb04b636e4310803500c200246e38359197e03dc8578cf481ef047407b42a384b636e40048dc70d2e0a8c3498df305861c6c6fb425b80c200246e3825b1bd60abc80e903b1bee435467a43138d363752157c0350ec23e9c863923d197e11a46f9425b801241646e340f78012371c31080f7247a096c6f942a380c210d41898f131129096e23188d11ba903de1638061175e1d4c3ad8f13082609643d08637086610bc6f08dd508a21034057c4612185021602182c70546029c07b8752807734cc6fb4009815e02140048c3d084610746ea8db91a6637dc347845b1be5002604280af0c8e01bc0048db90086188420b84191baa378401d827b1b4e096c3b08fa7213e48f465f84631be5096e12c8b1521360b0c67a8d5100e241bc8544009810a02bc323806f0096189c1fd84bd07a6045401d8dd5083e378480990311bf634bc01f92150ea61d5c789872b162a096c67a812b197e0a9406180090eb209ec15743d3815e189c042804b07f612f41e98dd5083e3784854827b202640c46a88da71bf634bc01f813f037a1d621e9c0af0c4e01bc22d845d1be632fc11d87531e264074159c3091bed0216323806f046a0f4c61e82b31baa00ec0428db908b611746f982bb197e32ac11d897b0ea63c4c1758258810b02bc1e98c3d07fa02143e843d3815e191c03780350c0637541e98cbf06b2048c856861b10fe0b0c6f98cfb1bed180e01a80af0c8e01bc39981291bee180c324871f0e3a3e9c789923d04b237cc161903687a711746dc8e8f0c8e01bc7898259162a0b0c67a812d0162043c7e98079204d02be0378deb0c2e0f4c3c68c3d0d360d640578dd48f1b37ac1e982b31baa1e3434b8df308b62c7c6dc43d39bd6191c11a824f0852108420d8425187a37546dc8de100761e3402583d3218e01c43a98cf51e262c523c6cdeb197e02bc20d845d1b7102be65f86170c8e01bc5d6888b187a00d444a8f130f1a0c4c67a82c3025a02c408680791aa21fd4057808e912b00d430b871d0ea60234178830c9117185c44587530d2e37cc22d84771b71224680d8dfa91173c4c851903b19e91ff634d8dea85671ff467a82b3197e428c3a9878f026a36e42348df30c360a9c11c488989ce37ea159c733056637da442cf191bf50ace34d8deb0c922c7c8018db88077191c098812f197e33d4152803b0ec502160428d2f029e42343a9875b1bc23f743cb8fe9012613d425e81d90ad10216323806f05661d843ce825b010a3fa23e8cdc704f635446d387d10ec23ddc09a487f8c06) (ReplayFast.packedGroup 6 0x24d2162c11702ce20fc14dc8b70ec624b208bc8bb125e1d8c42140038b720e543bf81170e3e000c16241178efe0a6c2dc871f0006045a3bfc4c30cc216e41e383430efd1eb61ed83dd1d4a1cc473647a18c96198a3cac5b907b60f742ee8e6b0e623a623c6c3dd07be124c31c84891efa1e921a1c7e921aa0d0a3bfc3db07ba36ac6e087318c96400a14dc5ed072a130c2dc88b70536000c43582c503de16742ae88bb11660f841ef86390b621dc43d241178efe157426187310b3a18dc08b892e858b130c33085a107b60f742f08491094610fc3d6878b0e3646bc162835710bd1c6e40f871b109d000e3bf8395098619842d083db07ba158c2f08491094610fc3d3873f1e0a000c435859d17963c8c79d81ff0cde1aac45180bb02da2d0a001c4c3058a2234001883a8eff17b42618893116e167431b892c8efb41a44c488608e3f17b477b82ef1312236a14dc5ed131222da0b3c29b02cd1b6e07d81031d65130e26188871dee0bbc46744c38ef6130c3c283930e3e21741ab86db1fbe22bc17988f121d620da261c77d115e16ec088853503f607bc3bf84c30aba24942ce84610b6224723bfc5bb02221c7e29a871e8efb1dec29a86db10ba1c7e2b1871e8ef716e4088c5a102221782003cf050e7e093443a8f22800706e42f6859d125a001c49780030d56331231cc3db07ba1984249843e807b16dc01e42c58ec616d41d783db07ba0f7c3308493058a10fc31c80e70f4a3df424282ef0cfe44d441247358a9e1cd23b3c135005a0fdc275463783e20f841ef86370b6a44aa383c5b3088306345a987070a01045e42f86d71165001e0f7839507b60f841ee83df075e16cc003877b0ee21dac3d5873d0e96110423f811704251d8e24a87368987130c490473991561cdc47d471b83721c6a31cc83b0c7220aa38dc55b0e351cde1d78732856715142ad886281bb14ac32b832681970e9c77a80cb1dd60374159471b822a0f6c1ee8089186a36bc38d8dbe8987221c261885c8e6b156c430473381d60b12398c8970dae212a395c46121911c8e1ed83dd0112110238fc5ed12411c766d78dd920b236fa38dc04b0e1701dc05146db8a6a130c36b89210aba249236bc5b309f61c1c90546a38cc210fa00cc5a3074e3bd40658eeb01ba0f1c00c463981ea0b1231bc1f107c20f741ef85b509261dac3d8868f090918ae2d183a71dea187e1898eea8c2f06ac362919489870f6c1f0859b02a6130c5bc4611849a11fc7918bcb029602ec305c6ab0cde2d0a301c2fd06be2cc22f8c353239117be23087c30a0114f62d0905c85f716741ed83e121ee1ac43de42c587ba0f7c2da8f990425055e2d981f107c20f7c29e8c1102ad0a860f883e107be15ec3a88210841b0d5c1f4418f83e20f841ef85b30a921dac0abc7c309f5046e1ab91c8801b1dc4844400b872a07c41f083df0ee21e0c40391af0db23d22003c1f107c20f7c2bd87510e8e084c08d81fe80070ebc1ca81f10be200340058007000617bc7918bf31b46201c408881306a63bfc779815708fe1cd439b873905f6063c3bf820d05420b1438545fd8dfe43a2223c5b501d6111c3bd45238a4616d442f45ed87b60f8435885990f7a13622f5c395075e3d2436683ca8af316cc291c5990a4515363588599098d148e1ed83e107be1ac4878877c89f70f841ee81830a0113de2df910e89e70e747f244e7866a235223dc6ab241d088e117822288d703ac1078749220911861ef83e10ed510261de9168880b0e6c7c143ef872a3cda1e9c5bb034e087a1acc7d70a9a33521a3c4fb09ee356a195cb9f101d0c6e6ad8d6109ee357212ac2c700ce095200bc01710910c4600b83108627005c45a401b802e006a182c01717050ace00b8ba88033005c00c42af802e386a151c017100509b600b8b6284cb005c13240d1802e034212dc01708d5096600b830484a3005c447423b802e1ffa11bc01710cd069e00b81a6832f005c0cb4235802e2132118c0170f9908be00b883c845b005c41341cd802e09420e0c0170fc9056e00b87c4826b005c0ad4103802e1e52063c017018d024e00b8610805b005c016406b80d640ca047c57d043d00a601f81cc802f023c04980d9011e005c2d187e2802f023c118822d0126007c0148016812700a477b8830802f182c2fe867d0e0208b46fa8d83054e005a047c103011e024c440860b0bfa08b4464867d0cee3bbc60241218c8a0012081c10308f5047e2cf856881270a7400b408f85de005a046c3a52399021e2ca85e8810b128491a406d87462c12014c3a103e600a201ec4af0aba14b201dc24b10f100ce811806c801304fc0328702800b00cc6f580051b72002421a8c3d0836096c6e34009806637ac0028db9001230f401b8b6b0f3a1c7c0028db9001230f401b80331bd61a4c3d08df719ea43546e3834700c618e434d8de1081243146ea84f5037215ac2ee8dfe801300f40048d95010a07640198deb04d636041378da70dae37ec6ff869b1baa177401d84f31a5d02160198deb0d2e37cc1378da700ea1b5c6fd8dff0c561a6c3498dd51bee177432a84051ed21bd438086a31eae476201ec0331bd600246ca8de104de21ea004c0051b7200cc6f580851be6021c6ea800919ea00f42318cbe807b40ec3b08f77007a42fa004c0331bd600246c080871baa04bc13a84a51b4e)) (q (ReplayFast.packedGroup 6 0xc2ca889c86eb03fc07d802c854741a4047425183e2094214dc3e107ba1102128c3df07c216547a8408f811e000c4328595000621941ee83e104a21ae48da8f730fbe16ac2e3849710bd094627a837510b20a6c0bc81b1078e094214dc00310ca16ac1f083dd054614040c6829a86eb000c43285ab078209440d6815f109d0a8e1f083df0f861dac0f8829ba04e213a128c00310ca16ac1f083dd07be140408b87c703e21c5442785c116ca3c2c33f80e7091e217a0b8c0ff231d057e1f083df03e23d42047c4fb0306023c0d6886a82af0e540af408f89f6060c15185ab02ae13d4047817107b60f841ef8595072a3d440af843f17322e840de84dd16e105c60bc90271159057e1f083df024a0dd47a8408f8742060c0bc808f1dd6169c14d88b6811f05e40c1808f2296057a047c3a102e2013445b82070772023a0afc17903060e841e481870b5609447f588b71156169c0af8f6f019a00b422385670b99111e1f083dd0fb61f048da86b906c245f2128c3dd07be039c2bc8251107e24b424c84470b9915e60bc807d00f615e46c788fc8af30f6c1ee8dab09ba36fa2b3c8ad2296128440f44fb85460f741f085ab0a023dcc3ef8cbc899313fc3f442a382ae000c44e8937054622fc36b85b3030613ec48b87cb0ea2452c422820f01d624c2151c0030b820f1c15183a711ca132417789168acb040c82344ff81fe1b6a264c3a107720a8a24ac245108910fe001856517410a6e1dc808f20e1055e0ab800307c20f7421f889d053621aa223c7af090d10fe2cc84bd09ea000c1f083df0ace10fc5d085ab1ea110fe1d28003048a4734422433f800617b448b429b8b56164c3ed87c10a0206b60bc9026800710fc001844710b606b40f7833e835b0a6c2cc8003035a244c4848539092a22b4813817909fe045a24ac29b035a000c48989090a7215e2223c003035a244c223888303de0a6c2cd815307b6242429c83e109921ee41ef84ff0ee1111e24a829b035a000c48989090a720f6c1f083dd088e22b481381790b3213243dc87c10a0213fe2d8890e892b168c0a58b40888f0a6c0d6800302ae244a14dc003087e0a6c441898912210cfe8b288828537000c21f890f000610fc0d6891312120f841ee83df0b620a6c4198493092a216c2a38447115a409c3f4817901ce0cfa24ac43f000624442dc85630946491a14dc1ef000610fc484849509fe22b42ce829a89ff000c21f8909092a06b448985b107c20f741ef90270fd205e407384870f663dcc2a28500888f06b4001843f122616cc484854709f61f1c3d58639121d10fe21f84470b3e06b41f083dd07be16e47db8b5f0dfe19fc35c85e50bc6124429a85630bde07c431b860b0b6a13fc24288970f6216743b5463783e2218c42585b30b3a1532305c6ff0b3e16e42f285e30a6a17bc0d6892f111a16740c745ef9f6e19fc0d685ef124a22ec48d80e70f1a24ba2f7c49116be1ae47db867f0bde13fe1f083dd07be16c4242919309fd17be5af86b911660f841ee922f02f214143e387ab123a1244261454d87c20f743954447a2ba1bfc2dc81ad0ad2489a21fc1ad07a310fc37f83d10ad2237221fc6ff11ba168c82e85d10b4641c41bb81f308a2134217dc4a31fe906b60d6843f0a9a06b42ae82fb116e06b42ae856110c210fc1ee8b5f0dfe3efc28d851711fa06046a442fb888e06b429a82fa8a9b48bc28d8b5e888f111c248853d087d130e1ed83dd0d45111e26187bf0f56153421f8447035a14d41ed83dd22961a8c41b454d89861efc3d581ad0a6a0f6c1ee86a3110d130e0d6855d0a6a130c29188928987111c21f81ad0aba130c8a5883e898710fc2d19071029606b429a83db07c216642644447835a157422389210986125449644c3835a157422389210a6a158443087230f4e3c1439f84c311263bdc17888da89871674126847f22fe3c8c5e5814b0176182c46d4447835a14d417d8447035a158429a884b110e130c39187a70f76148e1ed83e10a99130e2238887092a2232223c43f0b4241c40a58ef704da06b42b0853507b60f842cc84c90f7e1a843d5880d088e17bc261872303e2148a2f7c599115e07c414d891c888f41b424f88ce887f10fc00189090926243a21fc003121e000c21f88ad035a24241e38343204e146c81686610f2910fe00181ad0a6a158442d89090b6e16d41ee83df0c721e9477f8f7d1f7a121447c867f1e790a6e1f083dd07be111a0d6c003087e06b414d88ac835b000c21f81ac8537168421f8003121216dc2f084910cc20a6c2ad854f10b6244435b88f90762128c48787331065130e427855b0e4510fe37f843e88b309342ce8906887f16dc1ed8dbb0bc611642f342b38cc20f6c1ee843f0c72127c41d429b87b60f7438e41ad921216dc33083c706863af43d6855b10b5045e1f083dd0bdd000e2dc84c30b42000c29a85450bc2124425181ad0566045c41d8843103a3af42ce8637103d045e00184c30a9e1dfc14d85b90b42000c29a85e1094606b43bf84c30a8a045c24882b3072a1adc38d87390e3f1e14918471b800e223439b886a8567130c2ad85350e6a0acc425885f10321cdc003871b0f0a4664162c3cd10b106b62dc85a1000614d42f084a30986156c0d682f3103106b62dc85a1000614d42f084a3098615142a78203058a0f1c8c8823b035a) (ReplayFast.packedGroup 6 0x8664c0821905430bbc4d242199302030410c429b8d56418a145c10f19ed08661ce82e5131e0d9c1e786ff1372085e91a8203893a26aa09ac0030736167412681ff027e00e485540c18b6a26c2052d165129e0ebc1ab91c9169a26d2047c08f05d2263a047c23b014a170478f899b0fd2023c81340a58b3a080c4af408f87560d4c0c88079011e02944c78105055e0a6c3c28f05072a47244da81351312257c79980bb07560d4c8e483ef0dd226d4355866f07ee2dd2052c08f0432066403c8217058604341338bdf014a0a2c060878285170f348ab895e8183000c1d583530f0a3c141ca91c907de1ba44da86ab0d5e1ab4337898902da2d0c1b5895f13022e546c28caf0ce60a2c060877905f2089a0afc65120a9023e0c8837506a60fbc35582528007000c15085410aaa2494150853502be0a8c30b80030ab20f1c19f808f0b2e0f741ef83690b5a0f5c7c785cb01ce1f9c7e1878b058a216a1ebc003092e0da600182a10ab2057c1e3919110bd0a8e00182a102be0f1c15143398cae0ce20afc15f00060f5c047815f0006165c0f783e107be123c7a8433f867e023c001859703de0f841ef83691ea216ac2d683db11de24ba1edc003011e165c1f083df03de0da426e8f5086d30cfc0af800306d223bc1ebc555115d0da61b480030aaa24921b4c54100050cfe04780030b2e07bc19f85ad08c245e219fc2a10006156442f42a18006023c2cb83e107be07bc7a882a10b9a1f843d584c3000616b448e42a1800616b424e891c82bf023c001859702be000c2d7808f0b2e07bc1f083df05420e6c2bd876d08c21d1c40887dd1e46172c1eb8003093a2482150c08f03de0f7c1f080030b2e16bc3b6881105420cfc3558f228543000c2d7814b05410cfe047839b011e07bc1ef83e10006165c2d7876d1022445404780030b2e16bc1ef83e103de15ec3a381ff017614d42c084610fba172c2488fb08547464415143399f0a105403ec07d1c150c1e14b81a68543023c0f783e107be11620c7c39321e9055e1c9818d0b66087208bc3c10d7e1bf2005c3af1e65000e047800307ba16740ab8917001607d42e083c7022e24ec21f818f0ee61c0417786f90df63efc47286b90d8224045dd83ab05ee3ccc7a58339017619bc0bc83071c16435472a41ad96ca12bc2e0833f1c15063e047839b0b3a000c39e8783100e480c1e586e901760eb4154866f031e23d208bc0031262045c005c003117e24c42da800a831f3d34472400b811e16741ef83e103de1dc440387830006055c48b839b001646bc2f5843f0a9a24ea0abc08f0b3a000c0ab893b054221940c788bf1262045e2d881ad022d0a86001815712760a841b489008543000c0ab893b17b622fc2d9808f0b3a07bc001811702f2183435c854d0a8a24a208bc08f0b3a0f7c1f081ef0ee2201c1cd82a1022e1b2c37343698d760da445f85b3031a0a821b4c003204e24c40bc85b10543023c2ce81ef07c20f741ef850882af000c0ab893707b6219435b890111de22fc1d8855f011e16740f783e107be24c42da877105421cf40bc824d02960da40f343db8006023c2ce81ef07c20f7c1228845090e201c7be8771126216f400183dd07be16d445f83e30fd20f6c47a44878006023c243847f01760e6c2ce86e90cde3cec49588e4890f000c3a187ab125224c42ad863887b7039c3428489092624a20abc6b1011e0e6c2ce800307b60f8487c880d0d421254263408f82ae000c2438937011e12562a78928890f000c0ab889d011e121c49d854910ca1cec24a4487890e055c001808f10ca156c49444878006055c44e808f0a6a110424a42b3877216fc1598d7c86c7027c0c980990059055e2ca8487111a125c24383631de219fc34287db0fba21dc7be8f05078a055c0738487249a3e244384363892e0d8a06fc0cd01be00b227bce0b09ee01f405b822f0219121e04784870ab2155442e42a38ab20a8a1b1cef10f5e0d8a243c487011d13762d7848f8b5a22ca243c1b90a961df2220c165212a455c068819f012a0792151c54b10c109463558dc4811f0a8c0478250887f000c1a7835306ae24048058864867f435429942b38626087a128c003056624ec19f89130776094445d85c108810cfe179843e85670acc128833e82df409c0d481a50fd203441ba816f20cd0cfe159833f131222dc29186a1101a493477b88a2890b46e4408433f878e16f422042b380060acc19f8937092a000c15989170b4e000c53a82ef11c9111e35c8bf085670eec2de800307ba0f7c22088bf088e15bc8a588451262126c07584870f661ea41598928888f000c2238989126d111e00185230d621a84406920f1dee2392220d035046110fe046884286c70f741ef85ad09090a8e21f8003113a0a8c435815f8b5e057a128c5af04a10a8e44682a30006125c44e42a3800622742e687db1efa1fa4073815711190a6e1ca923082af0f741ef85ad090d023e04782a302ae220c14d8f5310d50a6e151815711060eec0f88441000622742d5808f053605e40c6887d06c6123c2a6429b85461104001889d0b56045a0abc2a3000622742d58447053621f422083c1075e0f841ee91810b92055c0bc87db069e1f048da848f8d7242c2223c2a310d6000c151889d0b560f841ee83df204e1fa4446817901ce14043e38715092e121a220c2a3087f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x131e2d68216898715fc84b449d8cda024a24ac56d1bc5123e4b784d912d1122e33d867901250f7e1ef802c890f0a4415b44618d62132a22cce790eee240c73542238786088a21fce4b18c2107472a43df8c6a33e21e5cf9521aa3d9218ec36b048202648b94243833e090a162c383206a18d212cc5bf07863c2c10f81a5045d090e0ca802c82c70984140412389321732043c08f010e0b14091915d05e21182091c2c521f60c741628087011e0bcc0918a711dee28ec601874b15fa16d407590b5041e2b8c0bc916b04ba0d9412c87d306f63d82091c2f3177216ec1e1821f020a065c04f81631476202412183cb0cde19ec3308c050cc6048c61b43cb85e62bda18ec459011d0b1604783df058a2e3c17582f115190b161ef8087011e0b1417587ef15b50b161ef808722aa023c04383df1dee10fc2ca84a1063a0f2c2d785cb058a1f721efc08f05e6023c1ef845888c30bcc54f445985d60bcc563416382c608ea221c5f9210910fe1cf8f54874f158c923428d885210f46df4163874e058a113c28d044d0b9e2d782e687d71a942c843e385160a3a1efcb03011e1c041ef8b03011e12842ca83e314e216bc2e587dd1dee300c51d43e385220e8c1e181f5170e3f048168b0515050f862f4874921690f7e54f80850b5a2bf21ebc399042d0c765158bdd1419038e19a80048197168c0654087810e038a004c31d07f5000e001800886c3000c33342278006089a007c003001d0bfe0018702851f000c2f9428b80061c320e6c3af075a2982071c07f011e038c4f881cd05160bc44eb428b9f6e1bfc5af8689051d0736071808f05d62792071c0e300fe0a2c0e6428f876e0e7c304829106c22e1436386630d4e0e340008697180d0a2e1db86ff22a5073603f828f0dfe023c1e581cd05150a3e2d081f50b760ee448d922f17be2df405b8b7b0dfe178c2b485a11f6e2d7c361859109a2133c81b84cd16e9038e0718a3b051e0bfa185c3b10302054c79242ff811e2d1454f83e3052229c457b8089093e2bf40758f3f186633ac8688f28851f01fc04780e3147607d42dd83e307862d1454f893907c2087a071c07f07a2038a0e6c0e901d62b52071c08f1dee038a093cdbb0bba36ba052c3a50149038e1788a9e80ff0a3c03f808785e6023a03fc08707ae049c0478afd07c60f7c54f83c317ea0a441d381f5170e0e342e080e317f216a45a68be906160bfc11782bf08961124705867b10e601fc0e643e3811e0bac56343df8b5a0212043c3d7011e021c17989f0810f0f5c047812703ea17041e39027206a021c1ef82f3168a2a7c1f0cbf51e7206ca1efc2f314750f6e1168b6487af3f3c09343a187421fa48138f710b52187a150c3eb011219842214087811e0f5c04783df010e1f7439f8f0508fe1f5c1268f23179602ec0a586ab0cde0a841ed8ad88543023c04387dd1e0a3c8c5e5866f0d561cfc126814b08fe02ec5a182a087bf023c250921f20521f7458683dd8e7e3c1423f824d1e462f2c05d814b0d5619bc1edd17b05c715ac2c042a1811e0f6c2d6849905c603b404387db0d0a10147be866f0916111415043db968a2ab21ebc2eb14550f4e5c388988543023c55680870fba1cfc23f87d7017645ec5584127811e091404782f3024d09461a88b7e824f023c128812707a616bc2ca89f105422a7c25085cb0fb61f7477f873f1f7a2b8c57e80eb16da229c1b7866f1dee28ec0ff8b6f01762c0479c858f22f50a864f885af07320a8451d85af042e262458043d385e629c2173c5ad14f5049e173808f05e6049a173c08f14e20b9c530412797ba2b1a08cc5890232049c8e242a1817e46342c4855715ed0946128828f848a023a128cb8f011e0f2c1288ef70541094614785af0b2a2f7451584a10736172c3ed87dd1dfe1cfc7828fbd03fa3c8c55e814b04a10f2e1758a6086d3097465c80e7178d0a862d78bdd010a2a32147cbdd13c909b62a986b121c643da101c3c31772087c0c8822e814b168c1998eeb009a0efc1e980b11029023e052897104da2694047894f078e080c2bb856f03ea0e541b4895f05420a3c4c042a184da0a821b4c0a512e209b44d283cb06d10c7600a84ba85f30e8c12082fd063909b6052897106d209b44af86ff1f6e0f5c4c0867705f230121ebd0fb06d3080c4dc85ad1361080e0528971040626e41b4895f04da26941e5d0270fd218ac177898086d302944b881f503de16741cd8369134a0bbc4c083c7011e253c147c2e9131e0d5c79c8f3513360bdc1e683ab0f061e147a58f330ef21cfc33880a9051e0934396803901850da610189b921f6080c4dc89810cee301437f8fb705f337d470b82a51b0508661ab8124840726c410180c11dee260210bd0f91eea333a101c59512be085c4c089b11de2125c3ee84050e7e3c14337824d08fe3c8c0a580bb0d562d0a060c497246902960608219040626e417c80a521f6269217cc95f05f22694174898f04320cfe14883a304823ca49298b9285f3086437f82f92222263a17cc95f04320be43a582c58e7e3c1430842038432080c77b895e840708642ca829d1082080c4d283af105e3b9c10989b100ca165477880f1026a1f72101c2c5131e165410c839f1eb21f7410185ca85f33eec4d841358e7e04d2162c9b1055f0ecc24b80f524650a8e3c187db100e0f2c65e86d91c0d) (ReplayFast.packedGroup 6 0xc9606d892a84370f1c77e821a855b0ab4192415f82be0f1c77e87a482bf0f1c77e815f0b861c043e8415f9f9e46640b785c30af21c040af421b8b861c0410d415f8b820f1c0fa8fc1205a0b740af45798af218142d682e50bd62a72302d02915f515e61728a148aaf09246e943d3894215e21dacfcf04310ace1ce85c1078e07d43f481ad204e40d43a4916d076a06ca10cc60b0eb1081e1e381f51f8240b47c88651052a0f4a0d6c5a920e20acc103417186a61f92036c7ef05d21af403641258b861812036c08d00da26f42ac83c90b8606b451581251442289c0b88701144a15ac7ce83ff1d5906b61ca8595233228841d582190b5a289a036c1ad07260f240fa85c30e023f0481686510cd227fc8288f910aae1b1c33587dd0e7e3c1477487fd00da136438446699f8240b432885c10b2e07d42d2853f1f2240dc2ab866923461f7439f81ff017611d469984cd1dae1a5c76d41ada3320f1c2df83c903ea170c3808fc1205a086c16e86b90ffe40a42a586b1035a45423ffcad30e13030454545578b2e172438485ad15a914fe2ab89e50a7e277a2abc5430aae2b3a0a3cae702c2051c83147fd9696278235ec5c30792181210dc0db205a3f0432886bd091624aa0f1c09d0275066610d835f033205c40f142dd9f56112416e47f585de2aaa149c29319f11fbe30582f305d21f9e4ba80c113151f9635d8f428fc7150404347d789fa37223e8c5c313f21f362b58de2824b16ac1d583950b2a0d4409247cb876644623e3c38905ad1d9e2d287668f8b19bc5fb47c38b5229d23dfc21104261ef60788065026900362cc800c8f73005400881b6862f034c5b341eb83d60c5c0f247b783ee096a3d9c18106aa32ca128c3ab04a11ec6238847307ee1ebe225802c8f5316cc2da8b1086e30dc4873431d965e0a4c0b442db870e0c0416d41e381f602840b481e2836b0d7c0da415986d60c740ac84f28c0b1c043d440c5a2ae18149039083018a1eb604a802c8f5317041e38eec836b1b5417e8f2d02ca0e948dd81b4863b0a4418e416982b205a401646d782f23fb218ec31d0dad18ae11a91668acb09041b5862a84570d4c0ab4229845208ac3bc446189521182006c4a900190966125802c820712bc2ae859f0b761edc5dc810504b2040c67e85648f4f16c48b747a585d20b944e8415b8b7e056a276c59f09d9172e1cd890a88df090479485cb24b211ba3cac7d5245103461d28b4102ba0344103478d845a1bf2367c2ef05e62502364c0050d92377c3678de88eff1a546f3450d9f360c9c8e843d1a3fa24cc5f241ad835a27721bbc6ff16be16e40f985a306ee0f445cd905d08a214323bec35d0fd90d8609f83608ee70eac373446b893211aa382c3b10d761c12265c3510995004e0098e0a8edb2b7c1ff8adc8ed7061c0c18a648ec716ac5c647598d8a2c4a3a8c2ef148d19567c8868b0caa14c23a4c5c1078e2f621adc39f04820d6c6aa4743873e09041ad8f26879f0eec1b483ce84c71ca43808b76846f19441e941cb852e072a092c5430249035e06b835d04823ca42378293046e025c131913086fb0e1c1be8320860f0c1c5aa46e99e0a0e5470386e9024a1aac337834f1d091cee35c861c8e73061c35d8502838b16bc37b40f98726165c2d783af038a172409280f923011cde250918a8e3711e466541cb877a3f920e2c39303961c6c8d7873d038a249a0e5cee907261c6c0e591ae8e6b0a4c08944858942121492647338aaa15644e4472b8e560b2c1648d008e5b37441648d8a8e5738e41638d0e8e4715642aa854b13ed1c768f18de281f306f407c41578762055a38dc59710591b1617986c48bdb1a642f6470d894226a2267c519099d13ce1d1913a818316b406043b5876a13ca30ec3bd10d10cb630e832c843b0ebc10e46df86aa1b7a381c03f0eb109961d182648def0e542ca82198ab20862373c597072604920c7c351031d1b762d68a5c8db716b42d78a6c87230e44918415b82b6087a36bc0c71e511b1617582f1150906b61a989da835706ac36281ac8a53193429446a7873616bc10b46a380be06ec59e44e78c8a139a350d0211549191e323840a8cf73c5491e42dd9f220b7233cc623222519ce2be901e8ccf15fc2be852a8caf16f479e4639823a344231bcc0b2445182e15a839f0c1644e231ac6931ba118ae2378f288c2f12bc30f86170145187e025804709d5185e0398077221d159e142856704f90cee219833a8c1b117415d460b86ce0ad2304d0b90a51161e2be858708e917ce6948ddf098a36ba2f7c5ed1d921a4c76645ed8d1e1a5c76545cb84822ecc794454d857a18bc15b42b5856a15342e545778aee37b2111c5bf0336088a2f5ccb10f6a1f5a197c6dd065e1b8a012c0251de103b60878ceb01d303b40748a6c81db03ac0768a588bd315fc5a745cb8b8626a48ad45c7860a1bda2bdc6ed0af5169e25785290102405a2cdc4d914f1164e326852e8b13152c521457b85be0c122bcd0f70a96121206ec4af01b904662cb81188aef106c6e440e981d22b0a06ec55f0fd2066c2df80dd200d159e3148662899f145c267454d8942170c291c4a51efd07de0fb90a487bf0f7c067802c85470e54151409185220242284c35307dd14068db894689f70d5c8d944dd8b5e4702268c6450c42139a267cb6521aa382a265c1811245)) (q (ReplayFast.packedGroup 6 0x29e06082ef15bd01a6042853e80b316b4527403389421f442a1832501720ed401985350e461ccc2d284af0b5e1654034809700b22b9c0b0817909d6029c6eb810101ce083c3a58f050aaa125c1b041019bae04dc23486991be9029e5d8917480d3150c046803309421c8c2ca83b50e6616bc19280b9187e01a46eb8139164a10e4073805915ce05840bc8d31041e072477f89bf233e274a034c4bd0172124403480e702021c6402c817915cd01a661f811519ee04cc02e845d1b7610cc1f64033864a12843e884f51762150c05c85c31bc6125425e85a5095e00cc0538dd7164a016457381610a36145428c850f1a6200146e484490c8601a4346869b1bda09ec13c90dd064619f426d847080d3375c5d88cf7026e11f4034846708ae102c6dd8df50f3a186420b8041209d029e01984a10fa2170c2a18325092a12bc2d28de3176202e4161812f026233dc66080a7012e016409e8ae702c2103c28d850f1a62372426b8449089a00e43fb84f11b2e1ad41308092806712843e885c30a860c9424a84af097a378c5d88115187e00cc08082db1bae04ec12d8ae70a2a14642338dc91b76108c1c742db864a150c25087d11bc6170c24a8033020230fc2d284bd176202e408a805915ce103c2878dc9089a018c6dd841d07d900ce61f85a5097a2ec423d8139026637d4228845d1f56143c8618dbb0a26354c6e480370c32001420e803307e102e614b80fd0896032405c417582020b6a02cc25b005a0fdc0ba809d00b115960608a088ab31a2436084c08a871284291453f8182265a167c2cf04be21b215fc467057d0f468fe83d112661fc447945378afe44a2291c5c3094a1c346eb4389848e3f321c3c3870aae0e22284c4d701250ed625083b509ea1f42250c5c3080a1c02247c387060208d416b447b8272118c09943b5876a10165c7832487cb098478343dd873a43ba1edc2911e8d0f5e040833887a70a5c67c43b5876a3d7419243b5876a170c4108522876b0c9404385c30e020ed21dcc4af1df50ed62df83c3205a156438e43b396a6063477f87db220a485c2b885c50e090e3e03183ec824b16bc0924361895e418c23d8aa286b7026c3d6435994060f4c5284325a092009217fc36708dd0b762a58aaa85670e6c2d791c323021724157c7b501f10a861cd821684cf25e41eb89a284330f343018a66826b2bec1eb8a9a8247152c52840ef8f0a1e247828781091e048c2cd40d7826e442409d409587321b6c10b406d900e204477f8ef304221b5c1264025812a01b410c808d05d2025406b80ef0b2e00942aa8af281df0abc51b40d7812a0ecc2d7811501ae099c2cb91812386172403280ef0fba3c144868f3b0269099e51b80d79f76125c8c3406d80da025410c808d05d2281c36d80d705ca1014525866f0649035e24b8a6c812b035c8088094824b11e42e440f980ca0d840fe409580da035c092821901f216bc2ca82670a6a15042aa87eb07462b041d7882f0422084c0bc80e7054205b457382b306be35540f4824b012a0f7a159cacf095e05b48318ab90d561422133c1150b5e16542e487dd0e7e099c15983af0dd10ace2ca8a2307360aca133c5af0b2a17243ee8f05249a1cfc1338a1111860e548c183e503fe0194147c0a70269049610c80f90b5e1b543e78125072a085c1778a8a81f3296416e80f90aaa296a07cc2e3140a03e452383a3051e295c17e860306be29843f68e3e851f0d4c1d5828e85c70e940b28fa885bb2964179896483db05a40f642c1831a1c12159c1fd03fe052c05d8564854315542a58acc851f1b7437342678b2a3f8c9268a8481af412406b41cd85fe1c9a0e2c65f051d03e60608a5c81af01b410c85c30e02045407c829d01b6035c0e68b4d198207144e28855137a16bc1d78595105e3b9c1098065014e04d43c287dd079a32f44ed8fbf0a7d07160e283571b521b7437b83ab06ba295a0e6c1cd138a278c2d78207872a085a0e6c1c514be0e541ab88a5042e472452b8fbf0b56073206bc0f9074629644ee85590b2a332c90e87dd156e0bf406b8b4d0efa288a06bc9dd14b215642ca921d156e03e4562902901ae288a07cc2071182099c3a881ad01f21c6c508426794b2277438d8a84840f04943a881ad038b0ebc0e2412594b216bc09241ad85de273a0afc2ef142104965628bb5042d01fe074898680db01b47e7812480db057c036807f1f9e27740468a230b861c041cd9029158a07d41e385c11f820b74334407f840e057c03f8943056626f45a2860b139d01fe1ce85c3035a01fc2d585430566099c2ca87630fb61f743ef87c10e7e1eec78285270e2618442e0839d077207d41718a2905420b0451042e38952118439c814b06b62882160c2fd0e860b0435a865507b50a862d28739071e1b7c253814b0d560b8c2c842678b8601fc13389750b2a11e490b42678b8601fc2a185ab0b2a099c3b18537231a1f741ee8a8a835b182c0d685590fce12842e687dd0fc21cfc78287ab04ce465c1ac847f049a2f2c7918a8b0176052c33786ab16ea0a845434267890a2842103c15f00da27744c385590c161214542415f82be099c103433986723ecc5b2426783321fa4133902701f646840cb4207878e3bf41da815f1d7a081a1dac15f1ea61d6210dc7371535057e1e3806d076a3bf40af821b040f0e8c2e18701040d) (ReplayFast.packedGroup 6 0x3e61e2836881db045407640ef81de0aa466440ef97fa387206fc36504ba159c34486c3081103761798954814f07e405340c587820d32060cc0b1f0d029e2d2859108961d9a032c2e902bd016619280650066016406e86d5014e159450140a781820bbc05340c1814e00cc02c80c100ca05b406e80cd0b2e46f452480c507de157c257829a818b294c8de8a490a8216ac3b940c1814e0f2415a40a780ca00cc06e91550182292a049c80710223bfc779809280d31cfc0344093842201a677f81f1042608a407c40658066016403486d522aa04540b6836b0142024c06680c505de0ebc2d78595014e3b9c0bc81e90a6a019409140cd86d60bf412e8193033a468401680fd052e18ea062c5950b5e031423c85c90a6a07a40bc924d100e3bfc10883b1242e2b8a062ca9107662a7a053ceff0545024e019915500b2170c38084af0abe05b483186b50d6616f4315406980b201a404980cd0189024e3ed80931dfe00cc02c806901be0814066808716a6029a066c1670065024e77f803300b201a406f809302ce021c5a982f312ed024e019805900d2037c10289790b2a088a034c0930066016406e85c30a461c0403480c589ca021a049c5c301260f243808522812711e43ed8eff00660dac2d7809305fa04643e9808702f2031450a897908d6086a062c39d079d024e2ca805901ba00cc06283c50fba3c143ed8eff06d60e74034808716a6284c79187ed17961aac180866f1e562d64124809304c2123a034c16d0abe12bc2de80691f0e02563378001080d01a62af836b02da0e742ac8069012a3cac190858104920c0411a849c812b0f1435a86b3046a024c16b90ed0cda097c7cf4069870e1acc1be4059806601641718068810b1a5c6f6406981ba01a42ca808514fe021c2d585c90fba3c1404a924d0199021604a806901ba00cc08c8085019a03bc2428966810b00cc1b580590a6a0212077c0dd00d202541e480cd01de0e4206fc36b074a0bf40c98105033a400401640cd85e6258a04ac06901ba2e3c04a40c5844625e2042d09502ca0e945f485a90412033406f8243024901a601980590b860f140348535010a0f2438081011e5a11040da857d0df22e147bd836b0189040602c8069010a0f242e187010fc600cc1b583c502ca0e9484a85bd234e1be43438be90b520c14104824921ba033406f82cf2309021603485350b5e01640198101010a455422091dc810b2e3c0424101971e04f2034c06905de01a41e481350b5e016401985c30b2a1c042e487db0fba3bfc78281b502022d4c26c8ab08203136454a4069806601640b28eb3020200cc02c8165074a01a41b582fd23761872080c135006601640b28eb30b5e16542e487dd1e0a1f6c3e08eff0066021c0cb836b171e040454e413583920f242de8033078a16bc02c85c30b2a1c042e491a70df21f743438f05060a3d24355836b049245da034c5af171e099c09a8b37076201a20e4c0330c0616bc02c81650b2a17243ed87dd1dfe3c1475981978b5e2e3c0cb4125813207a2042c08504cd048e50e81cb142504661de822480b30374091811914a2037402c80dd0542280a08cc5af024600cc08c8a1b22aa081c50a4119824604642ca812500ca0ebc1cd85af006606e416e86a711ae20bc7788ee7055e084a032c3af073616bc0f885c9230646043ee80650e7e3d6c14781fe824b048c019812522aa04f2092c5af0246165401985c90fba3c148aa822e82470374091812514160e642638a08818303045364125806603740919155012a0e5c0e4803321f2085c40985ab05ce16b43c582188247048c2ca81248247048c06e854b0393030453c41238066455406085af026a152c3fa41198232048c08a8595006608ec2a08359010e0edc11281c8847708ec060858884770d84091c0dd0232048c5a2920c8233121408c422584ba40aa08cc595044a16bc2e487dd1e0a046450d90f906de2cdc50c41198066046411285950b5e17243ed8eff0fba3c141ce836b037208ec1d885af0b921f740f8839b042e3d6c159423b8b5e0f3c16d41198b2a0e3c2d785c90fba3c1408c82ed047504662ca85af0b921f74782822f072a046410b8a1a871f03741c785ad0db6293c50491970e8e204c2cd438f8b2a17243ee873f1e0a0e3c1da918d040e281a1dad0f71405040617e861d02021f4a1c7ca0b168e29421b0c5af0e6d0d6609e81190a96286a0e4c3590762072416e43598a962a5216dca9521ee284a11dc22f231a483c3588a38845f2a7487b8a14844b0374242835884472a441f08a9a83db133420341cb8762063416085712301072624c80eb09b9065e09a8267166e42d41b790f915c105d617e819d02d204160fc81ca81bb1fa401980dd020a027c0e4410581ba2dcc019810502d2170c5c78bf1020e17041e191ad1c02027c5c28197045e05d425c8f7b0d8e0df432c410783b2409a06ec03306d600cc06e87e9020a041c0f640dd80662f6c2e18b8f17e217041e18033198e037411d82530d3e1b1c32583e481bb03740e482531ef62e5c5a441c9a12a088a0bacbfb032e00b404c91a4827b152c54e4131800a352c27e8dbc81230f145fa83a301b604c4909809080670c942e184050e0200cc1e28bf507462ec4048852302630e8c14880db01720f6c15e854d02ea00b204aca4b012a29ba080c1790449))) (q (q (ReplayFast.packedGroup 6 0x26c0a280d1024a006a0adc14500360344092814501a205bc3f4815b031213fc51a84a3043627b407d85bb078e40d481380db0322078c0d3419195ee14d456e82b103aa1aec8a886ab0559056e0a284a30fd203ec2dd83c7206a409c0d2815b04b6078a0b7c14505d2006a0a2c1451eba0a4a0a2cfcf05d20dba092c2e905ca2a62068c6ff17a1006e5e886ff02de0344875902707ae006c0928ac515862b1c560866109260ffc2dd90270fd20f1c0fa84a30289006e0b7902707ae1fa41e380d1003643ac2dd81f513ca278c4f084a313be198424983ff028b3a6432590031e32198c31184710bd20c4c22a4125843643ac0a2819102de2b3c5e8854906ae16ec8138179078e40d42ee812516ca1ae44c48a2522a20bbc0e786ab150e052c156c1f501b6383c2668407168504962a48357204e05e437684c9144a0bbc0e78005150e052c35d83a301b62ae40d182fd04820ab4092414582de06441ab85bb0b3e409c1eb87e9078e43ac0fa81450df640b45b485e50bc6414432886c7234604bc1a084cd087d051625190eb02de051456a8493032219842ad83570b76409c0bc87e901f60f1c81a81f5099228ac17781cf1b9a2a340a5864b1e3209048ef803a828b05bc0c8866106ae16ec81383d7078e034417d84c9028a124c1ff8e4d1d32192c80182771cd635e4177823e828b43ac51385bb0cc2156c1ab902702f20f1c87582ef039e2a240a583a3028a192c78c86630482188c88041458b76491c1e39035204e0f5c00d81f51b9a37046d08417084605146d88c37071a136c13a91de85f719842ad85bb0fd20f1c2ee812f09be1cc46ec4191832205be06890eb0b7607d41e390270c5a2b4c2d084a30436143c28d8acd08922d9424986610d16192c6e640d18036034425e818881a3034400d90eb233205bc4ed89df0a9e0d4c26c86b10cc2438a0b7d19901a2409c0bc90eb05f605bc5128a210aa219841a88f9285f70e4c5b0419180360622068c0d1097a006c8cc81898ad2086a068cbd121d62adc00d89dd0b760f1c81a8355043617640688a2304da1984560401ba04e06443f480fb06b6006c251825b0275037635885990ff501960c48a0305f6019437f83c722a5019650a80dd0312280c17d8a1521d601920c4c2fb071606244aa86ff0a29062650b838b05f61bfc50a85b9031226ec33084c7074e286c2a784d90d62203438986e306a6284c0668064898f128c17d438b85f60e2c263895487170e2c28ac2f314290e2e0c489bb22ba0bea0c4c189142a0bec1bfc6ff16550ae637f84c68313246450e82fb0b720d5c1d791c907d2286c3c1855d1dfe491c17d84a312aa2db450c40538bea42ea017c053005e0e2c1bf80010cde0ae40c444a1a1c61b92069c37b011a034c1ba837b069e0d8423782ef092911be06d846e86f7034c1bd819d0942072428a8193020a0bbc1a6451585d2122a250c19d06a60724247437b83920b3a069c1b909420d5c3808fbf079e15247df81b90f9900ee1d1838d10e600ec069837a8a2717b42f786950d363b7a1bdc37b204913ce33b8304842316d410844f185523eec0c744eb9bb213e46e044e5878208d48a744dd889e143a26bc6b916bd131e2dc863c804b00943d144b9804a34aa100c02504010b4601282d0894300944f5449d804a23fa24cc0251399125e01288e0892b00944ec448f804a2672245c025132112160128a8e88f30094531446b804a279a230c025134d11060128abe881700945194409804a2ba2202c02515c90fc60128b0887db00944db43e5804a2a021f0c02515dd0f6e0128ab487b3009458543cf804a2c0a1dac02511790ece0128a76872f00945074391804a29a21c7c02514e50e1e012897286eb00944f9436f804a2be21b4c02514010d8601289c286b300944fd434d804a260a192c025152d0c760128a54862300945574305804a2a82180c02515650bee0128a1e85db009451e42e7804a2902171c02512c10b860128a4485bb009458742db804a2bb216bc02513650b3e0128950856b009451642b3804a2b6a157c02515ad0aa60128ac88547009453e42a1804a2c1a14dc02513590a4e0128ad0851f00945544267a39e3c6208fc5b90bce047c2f2425d9a96103c6de42598d823c42122c3c521ad08ee12083a31e520c746aa422f8d220a9c1548cc2844b168c5a042238f7a0842091c6490245086e2d082fa843336dc1ec80048137128c813819100361fa404d8374842f1ac429d8dfd0bba377a034c3af0b3a0e4c8d8821d00d21e0a104c4a3224d081e33b8a48840b08140129052840b00944d3898305c22642063c5bd018d080e2dd8202801b16cc0f8800c823314ec08c84d883d314ec08cc7110231072e0128989136d07260128244833b009412289a6831f009457f41698f0a063a02cc67702d100ce3af83f2804b016401980250c1504f65c383a3048220242458b92820b0e8c1af8105027a0bf46aa819d04b106d625d914c81e705fc079820e835f1b1c37e41978c9e0d220bac073035d05a677b897882cf008c0b34165a34e1a1c18840c78dda14b2034c0690f0900960b28059222e009204dc0c7013604ea0b3c36b02d213ca0b2c15900b1057e050836b167d029e0538766827b0d7c0ba4135878a123a092c5a50f61048e1de907e8233166423041018b5e1ea2067c0cf0525) (ReplayFast.packedGroup 6 0xdba01cd049002e026c01c82e313d900e682480170072267c0098af706de16e42b091368073412400b801315ee026c579803905fe02fc171860313d902fe00b904906de004c0d48af68073412400b809b01fa004c57b811508ca0e6c01c80bf232229ac85a874b1e0a458c824801700262bdc1b7809b000e03f205fc09b01fa412400b839b06de004c57b85b913da2dbc1a68af48073412400b811508ca004c57b836f0b72026c07e873d0e8e3bfc40990b514d607d48c889ed1e460b8c355855d1f560ee407c814709ed004e824801706de16e404d80fd15e616c4009803908fe1cf43a38eff0f82204c05f82ff16a629ac08890270ac605e484e8af4817f412400b836f013603f41e0910714d63eec5608f3b15322fd40824039802e41241b785b90222005c824836f002600e41e0856305fa412400b8af50d6214d405d8af306de168404d80fd0b3a0e6c2dc81ef21f2088425185dd042e267c37d8bb1239e02fc5dd8a988073004c00b904915e613d41b785b905fe1aec01c856315ea208c53583c7198e00140d98b851ec63dec24d82170d5100e600b90490ef60dba009c0130e96412400b809b01fa0e6c39f859d03fe02ec0fe814b1e0a2f2c3378f230d563cec5a18a988027005c82489ed06de004c0bc818703060bfc53583c11001004e00b904913da2bcc27a836f013603f401c8115228629ac5a28a9903460e8c070824b041a121c42b80128073412400b899f0a922bcc2d88905013603f40d98a6b15e2196c5908b5301e62b041b980f105fe024454c8f3b0cee201c4078c05123e1fcc01c814d05161cec3e085b10a0e140c241840308fa1204255869d0cca0712054c4cd0bd1026e04d83770136452c14d8ef705e20a3a04dc08d002e267c1788ef71531005e17481a5013602a452d8199019603f400b88ed022a2b2c06183e9069e11ba061c2ef0f061e1477f80c2835316e41a641a59e1e02a617780a881f307d42dc855d1f5606940d483b90f5d02a617980a9019707ec77b80f8815303f4054833f12f502a605480cb01222932065c0fd033202a40488016818716d41d7822316b502a6161819903ea43ac179897b019603f41ca81ef1e72206c17f82f707560f343c187850ef21cfc782847f049a2f2c01c80a90ce243fc061420d86ba0be20ccc4b905de0a3c106819902b20a4a0ccc20d05420e541d687cf0746066407e82ff0b3a0d4c79991c9177a3d2c05d83f1076619bc2e082bd17f60c5c1624199841a0a841af87cf0746066417e80fd0fda0ecc3a58fba841b0d641ca809b0766083417388471f7d0b9e1ac82ff072a026c1d982510b6a0a82106cbc507b106ce04d899e81fb03f451a837f05cd03f607e895a834716e41d183c700f2409c0d18b7b03662fd45be40fd85d203e40488a2481f30bbc50b808d1e61005e00b8f31022a0bbc46583af0f061e1477f8aa30b6a1efa00bc2ef05d22a1c1f4834f01fa1d2c1a982ff002e3efc07c85b5154503f61f4834f1e6216741ca83c90e7e3c140fe847f17963c8c0a580bb0cde1aac191824704921684251847308e20fec0038581002e158c4f44017802e3cc417782e9019a2a1a00bc20d002e0bcc4b5401785de29341748a5b077a0a4441a834101fa005a106c36507160efc10687831dfe482c51f911b05de2a9a1dfc9bf22360bbc4e9438b810e3c741ca8f01069e3cc41328f0e86cb0ebc1778365010e16cc78e920b03061d2c792873f1e0a052c23f8f2317960bcc05d86ab0cde2d0c4bd436585de0d944e980db24260ba479c89de86cb0bbc1b2874b0f0a482c1f48aa7069e0be21b2c2ef072a1cfc23f80bb06ae3c0455392131e720ba456742ff87162b7417f83648717102415c836586ca2b74204838b06ee28c21c5c36515ba26542048b4521f62a4a09ec291074604f21b2c2f313290d362ae811085ff0bbc1748a9301222ae2171ca3520522bd216bc3c5228d08862548807101a44bc3d341d19f760b6a034c22105fe07441c382e308c20dec034808f072636a4780822b059e0d94247406985fe3efc24782e308c20e4c0e88387075e0dec8e482d70b6a094403442ff84421c02146d1c907d908860e88387051a0884171828d08fe02ec17f82e506990a365c7848a83a33f3c0e8837b1ebd07467e7835d05c60dac167829b0ab60d0c230837b204e05e424783cd0f0e149c38981d1088e00143708ca90519088639e8eff071500ee2d188051dd640540388220802f005c01d438d872a0e641824079a04e01e43f4438b9f760b5a144c3b103e21de41449122846b0f1411a87c686b70eec37941a3877e2d5410f81a30589042634a810886a30a1c82d827c868f060c0c38a6686830ef488e42cd8d6620e2131c641059906767228e4d083a317a07fc19d01f73f3c7ae81251f9e1ca41e38fcf1eba1fa407f80fb04c607d4335803a86570ba415a42fb86ba44ca158c32b17950ab6116834484b70aa4157847908820e542da8250844b15fc849421ba0120fea0f1c3471ca507561e0878c839f128c7fe41a7834e11643bb83e6834f11640d3842f082e31e20d3cc69084639ba0c8c0f51f2e1f2a0c4c4c322bd040e25785b7078e040c40a9035167604320b7c6ff1f7d056e1d28333044a1fa41899026824b0494182814585d21212092c2e505de0aa2068ceb50d2e3ac204dc14502b6)) (q (ReplayFast.packedGroup 6 0x363c20a8530828b09ac0a28db104c637020a2c2ff053636aa066c2fd0aae08b204dc09b02fa03340be81bd037e051417781bf813605f4066817d055206f41728304837b036c111418583320b8c370417d81a605f20bfc31d12320f6a0bec70106ba36a207dd04905da05f4032817f072a0b8407d839701220ad40c28fbb1dfe1e0c06991ae830b06f40be8065030a088a0ded04905da0cac82482ed02fe0e5420582e101f60e5c2da825106c205f40ac8064830b05fc0be80db00c903ee07d817e819703e417380ca82ff01a482482f305d905f682482ef05d905ee1b3913c817b112c06b400f81f6003c1518391030a05f41da82970b3a06e41aa819900720cfc0bd831d0cee247c60284a10562054405e86af0d5a1a0434183e282f703ec048904903de0ba41c7400f830203ec14b81d102a60f840a881bf037a12740bf817b0b3a0b440dc820109ea16f4160844101220c9433b8f3b00023014403880d1f5602f4389819905b6111400786e30b6a1dc435684ac8583060482482e9080907460c080fb052e247c33b83250cde036c126873d1dfe3d340e88440852f102c0c0839680fb0f5c03e8338851b1334233813a84d736f46d6828d1b990986647828f1d45094e07d809a83531e940d489dc8483113426a4203862e0cfc4a541678d9e251c17889d0802f005c3a54163868230ba0aacc31051630ba0a4cf451b4a1b4c6ef4147800a302436986d11bb100be0e4915d005d04a6638826318fd042e7408ea1051e323206fcdcd069a36b203dcc7d04c6322a027c1290c7100be017836b009e037c36282410635013e0e485610216051c1b591650ac600bc08a81490bba32d48f78267009e02c47ff81670f2201ec0164149a1ae091401083810d8a192478c8b1c828f2e147b1410b86d607248b285610ac600bc07f8115167e1d640858115196a47bc0a38b8b02c5042e08a85dd048a2e14390814908ba042c1fd4149870e30fa0a3c115196a47bc653906b02a9042e3ea8c0c805f00bc0e440cf89521c1a017c10b005e177408a8561010e158c0f081d90a6a03fc9208dc919ee0bcc07c80e915f629b489084a905821db2017c115021600bc3ac80cf022a1d6404f809902ce00b2017c115013200bc7e291650ac2158c04f81e103b2077489083c501ca0b541358323028e162c05981490059039614b829101c9051e1e285b923ca09142ec85911f9212ec5fa9078821715842b1809901fe04545f18203005e042c7cf8ff30ff20a5c2dc8f290b42164425d85f90c02110c3318146840703fc04c85630ac22f8c08a85d70bba17441e290d71f3e3dac3fc83ea81ff03fc2dd8203022a094c3ac83c717be1d247944253a2ba03fa101c20301ff0bcc7a980fe8407094c8d0820284a70f0c8c882031772441c13082d316ca3e94129438b833203e46e04387870e36c41478dc0870f0b141a68daa86ff16dc7d5437b80220fea1a8cd71116204e218dc287063e0d42165c103000e01920f4c15303d1084e10982cb058e3562109ccdf059233820f1c31b03c6393c27e8e6083c713e40f142098b6242620aacf8501b902b60aa80ad05e625ba056c0ad02ab412453740ad87ca128c1778a510122036c1048f29026e025c39a40038b660ebc0f8839521ee07a400688071022055477f82291de62d44109847f015a000c39341e983d243e21b4c4f1071d055e182832507b60c740ab80648107020c171836886e70e6c1cc8064845b08b4284436f9a5a17ca11bc2370df50d961b28dc11bb20a2c6d8436586ca0ab41a08daa86cb36fc1468dae86b733b4674828b19cd08968e48a42831316dc112863f03110d662758d4e802710cc009434d886a004a1a0c43100250cfe24980128677153c0094317893e004a183c42f00250bfe216801285f310e400942e78a8e004a171c54500250b3e29c8012858b10a400942bd884e004a156c42500250a862118012853710840094293883e004a147c41d00250a3620d8012851710640094263882e004a12dc4010025096621e8012849710ec0094247886e004a053c55f014d06262b0818884770f0415641918b6a0642111c36b0475019e033826282cf00740b342218c4e0c5200dc01b01f508662de82588127167404942178b3a172a102c42b002507fe2468575091107f65e682ae83df096c23541cba02e12bc30441c58aa2004a053c4af0b4e405c0ca80a6838708643c941b380ae0aea044c089002506b62288faa83531e940d641a78a3e149420341a5813a025c01641a389be004a0ccc661002504160cc8104833b070c19d8d6281e303c400941998d3618d20b9c37d10e5051e0888dcf0d363792088c6970d323732082c77f1b9903f600985771b7503e61ff801281e720a401640f1833a317462d84231c85038627d850081bb069c00940bf87a2004a04dc1c900d30384034835d017d01a604d837b08c201a406e8387075e262414640dd80d20e9405f82fd01ba355404d8241048e03c43e9820481e302fc03483a501360c1c10240dd859e01a40b983ed0aa6052c05f83c101360dec23084d901ba203435c85271fb242c2070d06900d102fe03480bf0395032e28385730a0902fe04d8461091e0eac1bd91c881370d9c1ad80688073156c00940178b4a16741cd873f1e0a172c0ff8bcb0b161f12009d049002e004c57b80390352) (ReplayFast.packedGroup 6 0x305a02fc041215e189c673806100be09c431486270c4636cc6ba8d87006a48f434787531b6a3c4c090c6ed02422c5209fc0350eaa48f2030c27b0c4e30ba02fc6271b75010602f8627008236aa01ec03d05e9017e311862704f6010402f8c6b0c4a31bc09f801d0d1e31b43768c7100c21b2c633405f80be010431386231b65017e15e813f0c4e18a400e804100be06742ee8e0d006a1a3c91e818b1d1106761d9813f808209ec3138c731cea188c3138041027e3a420c5c7531e26059a09fc0410c52189c7098627003a010402f8035247a1d4c7898aa50c2a0b0c5e18e9280bf09c471782711c5209ec62782bd00c238b2020c04100be0a3c00e8dc900c317741d9405f80820a3c009827104f618a431182971c66385469280610ea63c4c30a8ea91d5a2f0c37682c3223e3aaa020c27b0c52188c312861300be310c63e8c7b008634943ad8797008231dc25f83f2808309ec314805f1886188c63d8d250eb61e5c0218041003a077c04585dd1901022e309813e80bf0104138827b0c52188c309828b0116017c6298c4118aa077c0218d250eb61e5c09f827b04e200742ee8c58827f15b425e83f281171d4c00e86290c2611dc13d8c4501160ecc626408b8bba313202fc62904f601bc14580411e262a9480e82c317863124027c043003a09ec31186131786325464d81df1a4a1d6c3cb83f3097a15b42ee8ca2808309c413d86290c46189402f8041009e080c63e8c57193a48f47f387531e262a9480e82c31786328202fcc21183e3074612806f008648f43a98f13154a40741618bc3184d013e02784c504f618a43118c4318f60a9c11f404f898a0104138827b0c52184c1f9878f0f323c4c3879215188201bc552901d05862f0c624402980de191a00ec27104f6003431486270c4635e41168029006648f43a98f13061a189c006827b04e218a46bc818b003a00a4312807b045a188c019923d0ea63c4c027875b0f2e0a3c1968d3c809f31947158e6b0c2a2a9401e8e7c8053062c00e8629001a35e4138827b0c4e188c3128613208200a473d8c651c5639fc69c8d63054e04fc27386a303761c0c740802f097a145c2b4402983160ff400e85350c5200346bc86230c4a17d40ce804f1d9e07440148d42809f0034138818b2082067402f801d0c5209ec313822d1af21894309923d054e1d6c2098797009e022c0dc83f3097a15a428b81c5098a0e620e2cd371a42139c6a2405f80c2017c6ab404f8bea184c08e83f3064e336c262804e833b062c00e8629001a09ec6bc86230c4a321c6458c23054e131411f418b8c52003413d8627045a35e413886230c4a184c0c58397033a321c64181bda47a12fc7b6419d831601340098e351d7e48f43a98f130c2a3b0486a8d0b162a191476286ed0379062e0268e771cf63194715923d054e1d4c3ad8f130826185473e90d51a122c540c58645038a3a0420a819c809b013473b8c65057a39aa026c04d00260a3c74b404d98ea0a2c6414033868239ea00ec01d03be18a4006827b0c4e08b46bc82710c46184c238804d006615b42b483b90ed2146c18981410166042c09c802d177e0d9c02d823d0eb21d4c1618f13061a447c1da40338c2612f401983b5077a1d8430a82c117860b0c5528e9b1cd63db491e43bd9eee3e9c1f9923d1cf500ce3098c6500660c321dcc271003a09ec31186270bd219cc0ef8629001a08b46bc85690a660ee4643867b06190ee66d68341051e1a3c74e86ed1d450ed6715828f1c610b061608e7c861b319463a8c51070e059e552803d85862f0a00ed04103be18a4006827b0c4e08b46bc82710c4617d4238832724323e6c390801d061a00f41da900f177e03641bb8166861b077c2fa86130ada12f418682f10a1a01a2186c30d0eb61e5c1f98c651c56358c2738e80876b00740ef8535029600f48078bbf01b238141ae83671b9e47bc153897d12c625e44bb85b5099500a626281bb00510e9e90c85110e420e9c1e286f907670d9c38043a78bba1c8412243a38a3a440a1ccc1bb1ad50e5e64580131d850e1e1c38c7518a2423c6444387851e0b0430a8e3086c317d428643419d360a3c643433998660a3c6de4297852e31ec1458c92865700841228bc2840738641478c4a820f30bc1508daa801b124431486270c460034238922b244202ec08380fb180a0cfc33b8310820f18a400686230c4e488408384912456080c34c849124a211c2101c33f146e0bbc03241078572003203cd2091df9003618b8069067e124431386230c4a17d433985e908e216843b484450b1e0cac4d08395001a080c1ab807912da0ebc48c91c9010e13a44d7407980f21fa41a19027202a0c4c03d84550d6226ba006c0690bc20e9c8af8c01135e021c358800d00f6041c4b6432b862e124429e806881af128c06b431b828a17741b242ff94e2060457142ed83323762173cc2f05fe30da170c3071b610b0614783071d3901ee03d8e9f19160a3c73f42b5a102440c37e42b1987236cc1478dc285530a3c6e4429780260a3c753426b81f23ae211bc61b0c4239ea116cd792422010c632407b80f639c41508c6e80f70c1c03d4223846e1be20f7c1991bd9037e06f8c3283a33afc74d8fa11ad106fe61a82ad186106f60de8e8b1d8e0c1c64b41bd837a3a0c17c8c72837b08140098c8e82c730dc0b18c3482fb)))) (q (q (q (ReplayFast.packedGroup 6 0x2a9471c403d97861bb41618d8b154a3a8472686cd1d3d00c6314800d006a35e400e86270c4618942fa803d04fa10447688e831c763a8c01887530d1e3c4c0b38ed480830b0c5e18ecc807b003401a862704e63e541308e828063010c01890b7054e3b3a01bce451c9a0a3c62f4035806e00d4139805d00d2010401e85f50822007431486270c4a16e4027832b00b602bc3f4808b0ac23efc070804480b7010401b805d00d216e49134041806e017403485a1006a09cc00e86290c4e188c312806108a2018c03c804100b61d6203cc01d063d01c61bc90fc80c71bfc0344061806e017403485dd007a007431486230c4a018411788170db203ba030c05d006e01a42d086270c4611d422585dd0c4a18dc01a86790baa00f4139801d12fe01840388f9f021a0f0c10f85fb06dd018633c862700d2177431286230c6e25fc19d85f5082218a4309868f00c601846bd40639a0a346468b86cd0dda346a030c0f719a2334c91f8ccc80bb0074314862500ba128c07f405d806a0284097803d0bea1044139801d0c52189c1ea84a301a601167258e551c4e38242c18d06807b17d401a8411006e007431486230c4a00f40228eb7053e0a2c76c85dd1dc9011631286230c52007401b8035007a202c31286230c4e18a400e8037006a17d4208803d008a3944723828b1cbe1774733404580c2189431186270c52007401b803504e617d4208803d00c6114402280791c820b0c1648bc31dc5011602285a10bba01040588759053a1b6402e40b1878a32e416a80e122ca0392020c045016201c402040638c4a188c3138629003a00dc01a803d00c216842c384750896018c0388f9f021a0f0c10f85fb064501e631186270c5200d413985f5082239047488eb91c4603a4552406380c2189431186270c52007401b803504e600f40318e411c4634749168cd880c7161c60585f5082217e42ee8323176648242fd82d50e8a47c45e181ae80c318943118629003a00dc01a84a3007901767438e1d1d4e345491f8e3c807b01a405080790e02034c73340358c4e188c0308f95056200dc02e80690c4618a491080611f2a0074313862501e600d40668e951ce231bc708870100c6452c09f80fb038e2fca01ace4b18b6380c3808035247a1a3c15383c90eae39243b7803c819b007431486250bee17d433b86b106023cac24a80d306aa0e74066832481e71894314801d00ba018407980ff80f21c0202ec0610c4e017429a85dd024e03ce7ca82a9187d01760308f9500b9018600e85f50acd017631380f2806f189c01b80ff023a04542528d971f2a0174030411d81fe00dc1398d9681ff00dc08a84a50c4e17d42ee80ff04e610446c68d890516361a07fc5dd01fe363461680131b0d03fe2ee8f9501e703cc61a8127051e36fa079c15500260af46d540b1816e02c423a40e980864952057c4a50b4249142f18071209a0c8a045c01d170a00ac5e1912100d7076422f90a880c330fc154812680bf010c1f9405d80ba0af40098e7480bb32041458c72809f00741ea4037849e00dc08a9245094a1894027801d0c5209f42d085e3005e33dc1c49228809f17d400e862904fa104408a84a50c4e17741ad8115003a18a413e80710c46189c25285a1009e03fc31283892165013e7f98f9f08e901060798ff2806f093c01b80e70bea0074314827d08221894020804f1786016e1e28bb305a9013e31486270d1e3aec74985831c490106127801d0c5209f408a84a50c4a17740a4800501ce045437886ff0fd21bb478182f301d100de2fa824f003a18a413e84110c4e188c1788db31b8648fc6bf401d8c4609ec027805b003a047461c401d809e00dc163801c806f188c02d82711b210076312862300b637c402f86130c4a188c314827b0082016c85c8271009e01740308037003a0fcc3c78f13162a1914057401d8c4a188c314827b04e20074020805f009e016c90c90b90bea3e6c02e8ba7097a13140358d6d1a46077c807856d061e48ec228833280d7017c26284bd0c261894311862904f6010402d90b904e2007402785f51f360174030806b0116387469a8721074e077c8078df306ba0c3c19a91cd130901ae3a98f1300d602be6f987211bb5022e01b8613047901866238c291926010c3908df300d61d847d3823c80bb184c0098c4718aa30a464e8043097e0fcc3c78f1300ce01ac64d8df30dda327a02dc04f00be0104138827b0c52016c02e8c2b185a349478a806080bb016c027801d008242bc13d8629023a01746c18b910bba01a4099921908a202ba02ec04f023a017402f803700b6349409f87530eb606e47898797009e017c020801d04e201846cb85dd011501862fa85f9162a095432283290eba001202dc04f00be09c4314805b00c2004c6bd8d8d1a4a1d4c3478f1302423772030c05f04f618a43128613185630d40308c3a80b7016c02f827b0c5218943098c4d194a325c030c0430379016e02f86290026387c02f80130c4a3b7401b86131a4a1d6c3cb91ca809f017c02090af009e004c676804100c242bc138805b19c90186857862319e1016e34780412172013c02f801d215e18a439083a7178633fc6708d1f054e1342027c05f003a0104857827104f618a431186250bea184c60a8c131832306c0218d250ea61d6c78987971f36016c1f9832d203a12fc607804f074e) (ReplayFast.packedGroup 6 0x1c040f74079839201a48a581c900d203640cc80790e020c1400f80250372034c02e80351dc2399466b82a51c4209a431780f280bb01e40e4806900ba452c279405d8cee0094129831d1f1a03ec01a81c900d201e41829141064a0c2c1808fbd0e963c1479186ab001e0ec4792814b0cde1cfc23f80bb16ea0fdc1fa83b7073a19d433880b9003e0d540cc836717aa05cc12f80e8806b0214012805d0cee020c07d8125033200e479d880f0fe6201c77f81b9003e0abc063833f019a1a7433f86570ad60acc01a8042810b0b9402e408381ca049202ec4850622125c03c830504a60c740e4802500d23eec07a86850e961d3c8a5873f1e0a1c5407d847f1e460934355814b029a05446e28325067e01740ff80ab04b6073203cc3c9004a094c177831d071a01e47c680ae80f30bbc1e48025037208cc05a402580f200940e487c300d100960418495004a0bbc1ba4083a0d201e2012c1c9004a01e6824825300f2126407d801f06ea034c38083af010a3d2a03cd011013603fc092808300f2007c0e4806901420dac5a44083816203ec0778f3b0106203420283cf0e261aec0c240b1839201a4380812501f6007c129834f01422d24142810309c602c407783531e7619dc1c7818f079e201c1d885b5031a3bfc10a80e708f609aa07fc1c900d2007c0af40f7818648c2058c0b10809007e00f864f0039020e12982ef02ad01e63808102803f00340e48069003e198c32485ff00ce028413d80ff04a604342b58083023a01e407b823a823b094c10081b11aba44f406940ff803e094c08e80ff001a198c03385ff0c92014c0868201036215ac0418d6d0d1e35ba086c5c709821c0207fc01f01fe01e6006827b00f103fe00f811d04a6043438083c1001a09ec1848067098203fa086c10d003e003413d866300ce048a08ec1c9014201a2086d13f024903fe1a280f7860605d205ac495016a0c12077c25302ae0c141a9832481d30ec41aa80fb0736094c1688fbd1e4a1d2c3a68151029a3c143f687751e460bdc09a86ad0e4a0cdc113848481cb0724012d14b00d1007e00f836701d1007e072812501d203941a7825301de19bc00f80fb1796201c77f836904a600947a5401f8c4609dc00f40ef839201a413b922081cb03a40e4806901de09dc07b82bb00e20a445c982d5073e04b407240f781d203dc07f8b8f0e0103fe07f836b0929040e1e2816481ff0f7418280b5078a16f403140f781de19dc6fa8677001a03a4077870106da198c8a082530ab215ac1008083036235b2077c62301e6202433140e981d2188c07780f701e7014c07940f781de20242b340f3888608d2077d131024a03a489e80530acd007e0e4806910a60a5400f40e984fa412438086290cc619246fa868f1bf103963808df50d32375a066c32505ca1102063c25303fa11e205ac25302fd02c60e4806905de056419240af84a60c741288324812747dc01ec09d0079022e02b828680f3019c0cb866280df0be4149820518c5019e0068f62807b014409d4007a01e4132001c0690006023c01e897900ce25048b28065072a001c4bf90f910261e2c30183cd12ed001e01e897900d2019c4a09165072a0194001808f00d21adc4bb80070e3d019e033803d12f2000c047835700de12bc034855d072a01e44b183e90f063bfc4be8bcd0b6a25dc10e865702f2031a03cc069020606ac165806502d225da037c39506ae25fc87c88130f1622948d789772332258a033c003011e01a403390e912fd019e01e8979072a000c047806921f2204c3c58067128245940328fbf12ee0d4c8d88ebd12c5019e1ab8bef0d7201a47df90d712ee0ea42f8403d8006023c01e897f00ce258c034806f02de25da037c06906ee01941b987b322ba2502033c06907424664477837312ee25041aa84d717dd00f603480030bfa023a001c00312f200f44bf806906ee4574032894106e607a201ec00312f20e7427a80690b720eec37f8fb7007a07d448d80b5044500f6001897900d245744a0859f073a258c0c1803c80c700343d0403d96be1bfc3cd803d2086354a001c06907920e5403389630b6624641d78063128225dc8b2835f00ca000c049897f1e46158c0b686ab09da3cac1be84b1049213943ac406780ce25042a484f5204e05e41a1897d01f20cfc6df8dc910a20972033c069220e25dc1a986bb00ce2034389818480cf01a4883897702e225fc2dc816d0ac6056c03283c71e461aac277873105c606641a1804312f9018e35d835300d208ac2d9806522ca25041b8825080c3039c05d8c0c806701cc019405d8302064202dc29107960b52021c0f91d4900f637f90f2806b138c0be40338b3e028c42b855d0c2d00c6324801d8cc6003600680350c4e00f47ca82730c4600cc018801d02161bb4347803680830ce46d640378582322200ec00d006a1894313803d1f2a09cc03d801d0d9a00da01ec0310c52003401a8d79003a189c31186250bea00f472c8e7b1d9e38dc02190b70ea63c4c0208411064e321c6868fef00b61bb46f94041801a00d4311803d0c4a3b3c3148d790c4e39ec02190b70ea63c4c71b8e9b00de2a9480e804080b7019c6448e5b1fde004c76987211d81013e7158e7d00ce3422022c3b518a100f63098625001a007401a86291af20a9c11c87531e2617d413e8411006200f4396868f1d3a)) (q (ReplayFast.packedGroup 6 0x2840778d71005602d407d814504e6019c018802f85b203bc0438131063200bc19f898a81f707840ee80f32026015c191402b819a00ac09a812f00aa03cc07d816d062a055c5c2416d826a019c6b880fc82af0d8c0c986a502e104be097802b814200ac09ac0ef005a04d41fe8666805700ac02ac069031500ae0ab808700aa0084079802b170a05b2015c0cd004203ec079802b01fa2f0c18a416d862a03f2010c06700620082066c09b00d203320b2c04102e6037a042cd710109058604d80b8829f03bc080816507ee051e0a780a6823f051c08f412d81e603a41b5812d00d2031a096c16102da03cc0748f1b03ce09e403983230382134c096810c82c305b40798f8709de05840b285850d6a06bc1b581e700e606cc018866300ce17fc5b281d5036d06ce0d7816d01e605946b880e91f0e16140ac80c6835f03cc790419d868e2baa046c08d010d011e4a5811b135d00ee01d80470bf648a47054045896e0112037c0f700dd062e04d80c682ef12bc0b78176812315a400f400b8ade002a042c091010a062a048c0911b7d0546080852b20f614b205fc1510025009e0b2801f004e17ec05f4169815a05a44b44107a3922572020c1070081015602a800481bf037c0ce82e6835709cc3ca82d880ab1f5c6a9405180a20154833417781ee004a0b0c0e902c205da0cac195186506a60cc8dcd1b820a8461b40dd881e03720cec0df04960b820cdc0f706a1041e0838263060e30c2069c0e501a5065e072803d07f5065669381c71b3902a602891f70152119a0c8c0ff051a024a0c7c09b089a0e8a094cf9d02521032090c0ef01e604847ce81298bea0dea069c0ff01a5042e0858129060e0a84739418b9bb20a6c6e5418987260872068c0d1055a3d9a02dcf9500b5058e5d182ad1739004e0b18013069a09646d741279bda30fc1a68dba823f30dc6ec82bd1b81034e06980f3024e047a0c1cde51b9e0a6c6e141818d32359c1318d64808b12cc2b44037808a00dc1c3861518c905fe4b28987131a0ebc08d417588be3f52009c01302c505462088364802737640098db0828f06fc12c82c51b7d01be08080e90c2d0136026806f009a051c633826318ed051e02682a1060e39b208ec02d07fa03bc04d80e7095e187c013814f0249039e0ba80e701de028408e827302b6007403981950336192404f81470432043a08ec0ef023a00b41fe8364828f0f7c16c8758823b00b41fe810101de0284025912d01360474063845d028e0544236826f0dda06cc3788ebd02fb3c0c3ac415181de012c78b82210fb1053e08082430a4205c20a3c09b01de0542016c10101de026c06380e7020203bc0508ebd013e02640a381c1022a088489683fb0bea104404d811d08ba11340fb802d021e031c02b80d10dda0b4c236827e805b00b41ef83d30eb104560818115095e04b6226812c81a30344349868f1d5d051e0a7817d21ca03bc1b5814682fb053c0778364829f09ec00680ef0cc6019c326814f1ce6390c3698e6c829f0034331864d00ce1924077815b03a609cc13d8279029e00143698d9a829f38cc7278e151a7e3aa4755814f1e2a095a0bac09b026905ce326801c827f189c09f4171813607e438b416f82020074033852882d3259c0b3c3ab0be105962578f8682bf040425a415b803a019c2c9401980d20ad2000c019000100ce019800081af035c0004159863600020abd241000105561bf800082a31e6c000414d831200020a4cf79000100ee01d8000814b0294000413f8436000209dcffd000104d688580008267056c000411f823e0002097c245000104b637580008043008400041278bbe0002092c60f0001048e274800082433004000411da2be000208ad0e9000104367fd80008207402400041018b6e000207fc5d3000103ee2e8800081ef157400040f38ac60002077c561000103a62cf800081cf1bfc00040e589460002069c5e7000103362f28000818f178c00040b98bc2000205ac5dd000102c62ed8000815f176400040ab8baa000204dc5a1000102466de82471b81021614982ad1b9900960cc800105720094251808513de0cfc6e6408585de000415c8085067e27bc4ea809105d22782042c199000200942518dcc80d316e4000405d85ae0002012c001004a073a01ac0010b720212012c0010062009401a86950d3237bc6fc86230ba63d8c7da4035800200c401284a31bae174c0338fb4804b000401286490946400c02e402580d200040d482df004a19e488d84a3022a16e40ea801d00ce193c5b2809b006a1cb204dc9e110aa27744e289bd13b60e5407b4085878a018a041c1ed225901e6033803116c901a615c800080bb00042d0864919f6173c345403585d20cfc4f7402581b606a200fc1cf0001003e1bb80018002072403480db1e520e0c77e80828003021401a808322820edc03c80fb00ba000401283731796247c814880702963bfc00782db05ba0e741aa82891f7a0d9c17b8101210e0c842ac82cc801f020c01a81c900d2450403c80fb00ba2f2c4038eff101e1fcc48f814b004a0214007801f0b6a083c073836703320cfc34e867f090643b416c829906fa3e5486d8eae810b01e401a81c900d2020c8a08025001e03ec02e80010372007c1298391054640a41aa80ad0b4a0d9c0cc8039067e357c7318e5d1cae13740d84083803e) (ReplayFast.packedGroup 6 0x13c4ab4043803600f4001801706ae40a400d859d041a26641d58d9907de3d2c79987850d5619bc05d873f0e822d0a01ec2ef002d00a600d8017005200ce17780028053006c00b83c900520f14021803d12da00cc056816920521cbc4a94033803600ca01ec043002e00a400d83af03e20d5c0068395023624641f480870f0603dc77f8229008e2f3401e89990e5e2572021c01b002e00a41e2800d127e252c1d78043129a00ce07b8033011d010e00d800d079247241a7826501c100a600d800d00520ba44a1402980360f240148919010e03dc174817e8053006c1748964802f006c00b90a70052268419f80690036180c4a380390782018c0cc8fbf1bb202d46e640298036023c00b90a700520f044d0803780d2066403182e3056a010a014c01b00d2023c00b90a70782026c00689470052268401989a30d621664028895905fa0d740f980a5074a25a45eb81f1029605740da8208806701a40cc8063056a03e419f80b117da21bc74c4029802e01a430386bf022e180430e868a802f412400d8029011e264c35d8017128e0d540c389a101961f240c240298036005c4a380e10052006c01c819901ee268c358859904da128402c89588053006c00b89470332038401481f5204e00cc4d1826d02662562014c0690036251c01c819900520f140318dd88053006c0cc89a1130e043c01486851a2e00c4689401780d2006c00b8969078e3af4785808f1162018c1c589a0802f006c4c983b1002e268401b90690332256402289a30d620cec7918807101a3bfc389832f042101160348199023a0034042815b008a2e941208012806f006c4d0808f20d203e44ac805f006e268a02fc2cf019d00de00683b1031a2d443a5805f094e0b8c38340178036264c1d8800d20d2256401b808f104606345a88017134500de00d906912b2264c1d8811d0206268c87b89a10b6a0dac01b403380d2006c01980f7022a05da036c06f02ed017e074821680a30e6c0f4404f878a04f2013c0f7004d00ae01581ea808b00ac0f24041801a417a01fc00d0ddd00f617980c2806f0034036402d83520104028813e8053006c4b4801b01ea01fa012c01b021d008e22d860c8043006c25780f70372022401c819900de05bc648400b8016062200fc6a10051006e01080ef003e02bc04b809d0036024407283510a1a142c81f85910046069405b80928047039400f802100360d4404b907520e6008c01280db099e017406b402581ca006c28685ff004a17d433e40258042025c00d907501ca3e8c28940218042039406f801b01ca42bc09c401b812a00c4033802101ca006c01a8b65013d006e00f80950062026c00e8021012200b407280c901aa059404b81a5207e01142c88457003604246e8401b803e025400e80d5004203940b28097207e024404d802d01920694022859108ae193c0958031063209ec01b8067004a00f40a0818100360cfc1a48533033900f601e82630d3234ea01ec6991a8100de00f80d50192026c04a801d006200b40488037007a025c0d2903f008a164422b86990d2a37ba01ec02101ca010201bc14b012a00b401280e5006e09e413b8194806f025400e864f006200b4012802101ca35e401f80a902a600f411b823d0ea61d6c7898797006e017c095804e807b0084072866f007a36b2054c0e51af2036c06c8095003a008403282a7007a014c73d403d81ca35e401f8621007a424402f403d807e025400f801d0c9e00c4016802101ca12f42b4823d0ea63c4c01b80ef012e04ac01e872b1d362a9471b4095804203940a24093816604da01ec01f015e024422b87b68043024400f802d01ca00f405480210b1a0114041853701920692010c091012a024c01080e5017902a60728093004206a2048c01f005a040406980908127007c072819b01ca0d840cb402181ca024c00f80d300420e140314021803e034c2668171012a03940548021003e00c403380e5032204dc04b8b65006a044a077c0ef0cba07ba077c0211bd9012e02590b28077003c00f8ef720d2068c01d80b1003e00c40d5875880133f24318859109c2002206ec0ef01ba0ab41628b2681df2ffc59482bd17d903765f58259164502f6088818281630d940a280b501f902ae8d783af1791028603491e8813f02f40a440998ed60bfa045c1a7066101ee0eb802a805f074c015402d803e003600680f301de00bc016809f0062019c8fb8b650f7100b6006802d016a02640ed80f30116019c0b98267021603c4366807a8117003401680b501320372017c02d016a03fc04c83c100c6037c079800d03b600b407f83c100c60264045402d805e0264010802c805f103c006c09f003a193c0b9800d00ce00c404c80f30142008401a9027016a043c01740a181ca065c0b2409f8132027c05a80a10242049a050c09f016a0264016c02d187d027e04c80f301de06a409480de8133076404c4085829e05ac0808146805b37b41628dc8805700ac1fe802d1ae100ae01580990142409c8088085015602c408e808701f60d640e181590dda116c22e8163013e079c13a826f05761bc40be40fb81420474043809900ce070a04fc44d0b2209040a140858132053404f80670109027e0508099029a070c04340998142409c01580ef01e602d407f80af1ae203ec0a2801d013e0264300903f025e3e7c3fc8ff8825f))) (q (q (ReplayFast.packedGroup 5 0x11458c4013813604340058017023e27f40cc8ba5031e004c01586c88017047403189fc800b4124105803100ce05cc00e80050c9e007c01c82e306761b4c02481250a5e2bec4fe8179033e068400a839300160184055401fa09236fc6c6820b00ba02840128ced1a06013c55d822b003d000e0108002801301a4004401b8036012a035c01b00d501b600d8174800f006c0034063803601ba030c0610005017e034806280b701a40d64059862e000a02bc0890005015600d870a80a3006c3ca404f803601fa026c0ed0005012600d8086808f303400140458f3e000a021c01b067901061558002807f03ac001403d85e2000a019c2f3000500a61758002804f01a42488160802701a404d80b9023e004c28f90c0804701a41e3800d0686018c08f4017807a068a008c01b00d9000e00d8017006601a40018027004605cc0148011082a0cc4040851f0dfa02845b2837907060e1400a801300ae022c15f40158036039c7f0401180d2006c0148023004e0054008841100ee439407391cf0dfa028c825804923cd00460088003004600f60b98012802b008c0b980428023008c0138129004e00a4001802300aa05cc32b815f23c200f400a801107f2054401f8040807b008c013801700063e540b98029225a0fec2fa84111fee00e402b828306d600f2014c0030046015401386f520ea004401483fb00b62f0a014c0230ca6000c0b980be804701a401380290046018c1338381163900a601380030052008e0588003004e04ec02b8022805301a4031827b04ee0de41c182b700e24814231804c804f01a400180270052072c90c806306f20e0c022827b04ee0adc038846308d20132022c0690052009c0188b650142000c0e59219025a006c0478003002e0f2407081b103c500a601380290081010e00d808f000606641718dd88083000c36440298036000c0138029011e01a4014809b017201046b880b1089a13840e0807303850106034809b0172010c1b280dd0081010e034809b01720ad400983850083134c860402980d2006c09280a70b4e01bc83a81770dfa0e1408a402780d2010401480670006026c063857b07ea18cc0138f9521ca0a02020c06900ce000c04d9103018e010405c40298086019c0144043a206048c07783f50af500a603480290006026c06380418dda000c058845b01a23fda01ec01b007900fe2bd86a4807b25340b38944805301a40b08003803600f4001804300d203dc01481f5078e01f403180b107ee00fc020876501062d0a021c01b002e00f40018ef7001a010c49e894d200a059c0a582fb1289010e00d801706ae00a401e80031dee07d40218107075a) (ReplayFast.packedGroup 4 0x40a402c8039001e00c4033801700062d940564017800a007432780670062015c01c81b901de004c01a8b650142009452c806d0132084a003c079001d00160778005067e001c0dc803f041600e402b80170055001e01980ef000e066404d800d000a0cfc105810d006e00941e2802f00be047410c8327023d00de0068005007e33bc0158b5702e60b8c1ad845d008e012408a8220800f00140779049007e082c0cc8007016a00dc01289dd19de1a140188cf2806f06641058005007e0f14017805f043233bc1938051023d001e002833f0416001c01a804c805f00dc024401980be0064058402b99da02d467540219a9a02d46a5401780a2004e61980b51869003e0cc8ded0332376405a8006800b004c0028015001e005a00fc05308c600740034017802600cc01e8a9a802b00f40324013800a3bdc00989c1202200cc51b4013800a3bdc0bd8a37075e0d5c48c822500060122005c0b501dd001e0cc80591b990016077904903f6001400680b50016012407b801300ae00cc57d805902a630cc0038d268027003401989ee801703bc00280b5209200cc27a800d041627bc02c80571aee01ac6194005800a002c17640118136043402d8155022a113c0608017005e0042005c09b021a00e4171833b0092002c00b811f08ba113400981550086)) (q (ReplayFast.packedGroup 3 0x1646488c85016a3262001c3c700be006c5b980b11f660d2c5b2400180060002003c0050066005c5038989000300140008017000e00cc50340079dee00140008017000e01941778a06800f0e945f48007000a026c00080ad0aa606e4229810d004e117402b801300aa00ea003c3a50016001c1188453002a01cc03a801d05fa47c4062827b0dda041200ec005000202b42a9801f00b2003c6e78d8b0042019c0718206802b40f40a5800b000a00040568553002a02340168173001d00560028001015a046401e8a4a800f002c06640018266000400b8014800300cc00b80011472154c0034013802630fa00bc033000a) (q (ReplayFast.packedGroup 2 0xf1c1a180ef00be056405a801b023d00160fa8001a0920004002803314da002c1e289c7001a066402f802f1bb22e9419d800680174124002803300522962003c0110159000e09d80030a6a003a001c001000a00340338031006a2d944e5802500822712000d049000e0f1c0dc803900ae017c00080030332) (ReplayFast.packedGroup 1 0x7000a000400183c71d7a006404d844d0012017c006802300f61f62003c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28110 : (runProg 6 (evenMask 217) (s28110,get4 s28110 0) p28110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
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
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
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
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h24 h56 h60 h62 h64 h80 h84 h90 h100 h102 h103 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u88 := (R u24 Z1201 24)
  have u26 := (R u90 Z1307 90)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have good : Claims4 f s28110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z718 u80 80),Z5042,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1772,Z6638,Z1772,Z1772⟩,⟨(R u113 Z2512 113),Z7492,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z129 65),Z4146,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5293,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1990,(R Z6855 u64 64),Z1990,Z1990⟩,⟨(R u56 Z2790 56),Z7746,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z332,Z4495,Z332,Z332⟩,⟨(R u93 (R u90 Z1287 90) 93),Z5732,(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z2211,Z7099,Z2211,Z2211⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z518,Z4807,Z518,Z518⟩,⟨(R u93 Z1489 93),Z6254,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z774 u80 80),Z5103,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1824,Z6755,Z1824,Z1824⟩,⟨(R u49 Z2532 49),(R Z7556 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4194,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u24 Z1098 24),Z5459,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u56 Z2050 56),Z6878,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2927 113),Z7774,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4563 u100 100),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u90 Z1356 90),Z5990,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2231,Z7180,Z2231,Z2231⟩,Z3357⟩,⟨⟨Z548,(R Z4851 u103 103),Z548,Z548⟩,⟨(R u93 Z1529 93),(R (R Z6321 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7438 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 (R u84 Z920 84) 90),(R Z5152 u100 100),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1840,Z6793,Z1840,Z1840⟩,⟨(R u49 Z2588 49),(R Z7626 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z264,Z4236,Z264,Z264⟩,⟨(R Z1147 u88 88),(R Z5532 u100 100),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2151,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2151,Z2151⟩,⟨(R u127 Z3042 127),Z7799,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4736,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z6062,Z1396,Z1396⟩,⟨(R u60 Z2248 60),Z7260,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3454⟩,⟨⟨Z573,(R Z4913 u103 103),Z573,Z573⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6410,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7455 u16 16) u80 80),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4095,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z969 84),Z5229,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u102 Z1965 102),(R Z6838 u64 64),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7716,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u102 Z292 102),Z4349,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 Z1203 24),Z5656,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2179,Z7064,Z2179,Z2179⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7836 u64 64),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u90 Z495 90),Z4763,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u84 Z1444 84),Z6134,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2275,Z7351,Z2275,Z2275⟩,Z3500⟩,⟨⟨Z611,(R Z4971 u103 103),Z611,Z611⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6554,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2483 u80 80),(R (R Z7472 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z722,(R Z5065 u103 103),Z722,Z722⟩,⟨Z1789,Z6690,Z1789,Z1789⟩,⟨(R u113 Z2516 113),(R Z7521 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z159,(R Z4152 u100 100),Z159,Z159⟩,⟨Z1042,(R Z5423 u103 103),Z1042,Z1042⟩,⟨Z2000,Z6859,Z2000,Z2000⟩,⟨(R u127 Z2831 127),Z7750,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z347,(R Z4515 u100 100),Z347,Z347⟩,⟨(R u90 Z1337 90),(R Z5769 u100 100),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2215,Z7129,Z2215,Z2215⟩,Z3321⟩,⟨⟨Z524,(R Z4816 u100 100),Z524,Z524⟩,⟨(R u93 Z1494 93),Z6270,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5108,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1828,Z6774,Z1828,Z1828⟩,⟨(R u113 Z2552 113),Z7588,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4206,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1111 24),(R Z5468 u100 100),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z2084 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2942 u125 125),Z7778,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4571 u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1360,Z6006,Z1360,Z1360⟩,⟨Z2236,(R (R Z7195 u16 16) u80 80),Z2236,Z2236⟩,Z3373⟩,⟨⟨Z556,(R (R Z4860 u100 100) u103 103),Z556,Z556⟩,⟨Z1553,(R (R Z6334 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4050,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 (R u84 Z924 84) 90),Z5210,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6802,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R u113 Z2602 113),Z7693,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4326,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1155 24),Z5537,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2158,Z6952,Z2158,Z2158⟩,⟨(R u60 Z3054 60),Z7803,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z455,(R Z4741 u100 100),Z455,Z455⟩,⟨Z1410,Z6078,Z1410,Z1410⟩,⟨(R u60 Z2252 60),(R (R Z7298 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3460⟩,⟨⟨Z580,(R Z4927 u100 100),Z580,Z580⟩,⟨Z1606,Z6434,Z1606,Z1606⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1017 84),Z5253,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1969 102),Z6842,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2719 113),Z7730,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z308,Z4374,Z308,Z308⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5667 u100 100),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2183,(R (R Z7073 u16 16) u80 80),Z2183,Z2183⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u90 Z499 90),Z4773,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1451 90),Z6154,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R (R Z2292 u100 100) u124 124),Z7372,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3506⟩,⟨⟨Z615,(R Z4992 u100 100),Z615,Z615⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6570,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2487 u80 80),(R (R Z7476 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z747 u16 16),Z5088,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z6733 u16 16) u80 80),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2521 113),Z7528,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z166 u20 20),Z4162,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1070 93),Z5443,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2030,Z6863,Z2030,Z2030⟩,⟨(R u56 Z2846 56),(R Z7762 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z351 u103 103),Z4527,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u90 Z1346 90),(R Z5823 u103 103),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2220,Z7149,Z2220,Z2220⟩,Z3331⟩,⟨⟨Z539,Z4821,Z539,Z539⟩,⟨(R u29 Z1502 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7418 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4006,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5128 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1832,(R (R Z6784 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u113 Z2556 113),Z7597,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4216 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1139,Z5488,Z1139,Z1139⟩,⟨(R u109 Z2115 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7783,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z392,(R Z4631 u103 103),Z392,Z392⟩,⟨Z1374,(R Z6026 u64 64),Z1374,Z1374⟩,⟨Z2240,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2240,Z2240⟩,Z3384⟩,⟨⟨Z561,(R Z4877 u103 103),Z561,Z561⟩,⟨(R u29 Z1565 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4062,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z953,Z5215,Z953,Z953⟩,⟨(R u102 Z1954 102),Z6810,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2612 113),Z7700,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z284,(R Z4332 u100 100),Z284,Z284⟩,⟨Z1190,(R Z5546 u100 100),Z1190,Z1190⟩,⟨Z2166,Z6994,Z2166,Z2166⟩,⟨(R u60 Z3061 60),(R Z7811 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z470,Z4746,Z470,Z470⟩,⟨Z1419,(R Z6098 u64 64),Z1419,Z1419⟩,⟨Z2257,(R (R Z7305 u16 16) u80 80),Z2257,Z2257⟩,Z3467⟩,⟨⟨(R Z590 u16 16),Z4955,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1655 u80 80),Z6494,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2466,(R (R Z7464 u16 16) u80 80),Z2466,Z2466⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4131,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1024 84),Z5262,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u102 Z1973 102),Z6846,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z7738,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z315,(R Z4383 u100 100),Z315,Z315⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5693,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2187,(R (R Z7077 u16 16) u80 80),Z2187,Z2187⟩,(R u127 Z3244 127)⟩,⟨⟨Z503,Z4778,Z503,Z503⟩,⟨(R u29 Z1469 29),(R (R Z6173 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3553⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5006,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,Z6594,Z1736,Z1736⟩,⟨(R u49 Z2502 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3975,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z768,(R Z5094 u103 103),Z768,Z768⟩,⟨Z1820,Z6743,Z1820,Z1820⟩,⟨(R u49 Z2528 49),Z7536,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u84 Z175 84),Z4168,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1083 93),(R Z5454 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2039,(R Z6873 u64 64),Z2039,Z2039⟩,⟨(R u56 (R u24 Z2856 24) 56),Z7770,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u24 Z356 24),Z4536,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1352 90),(R (R Z5970 u16 16) u80 80),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2224,Z7155,Z2224,Z2224⟩,Z3339⟩,⟨⟨Z544,Z4842,Z544,Z544⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z6309 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7434 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4012 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z905 u20 20) u26 26),Z5141,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1836,(R (R Z6788 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u49 Z2578 49),Z7608,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z244,Z4228,Z244,Z244⟩,⟨(R Z1143 u88 88),(R Z5522 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2128 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,(R Z7790 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4656,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1383,(R (R Z6042 u16 16) u80 80),Z1383,Z1383⟩,⟨Z2244,Z7249,Z2244,Z2244⟩,Z3422⟩,⟨⟨Z565,Z4889,Z565,Z565⟩,⟨(R u93 Z1582 93),Z6378,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z7451 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3707⟩⟩,⟨⟨⟨Z87,Z4075,Z87,Z87⟩,⟨(R Z959 u20 20),Z5224,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u102 Z1961 102),(R Z6817 u64 64),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u113 Z2616 113),Z7707,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u102 Z288 102),Z4342,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1197 u88 88),Z5566,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2175,(R Z7030 u64 64),Z2175,Z2175⟩,⟨(R u60 Z3068 60),Z7824,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u90 Z488 90),Z4757,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R Z1434 u20 20) u26 26),Z6114,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u60 Z2261 60),Z7328,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3493⟩,⟨⟨Z600,Z4961,Z600,Z600⟩,⟨Z1659,Z6534,Z1659,Z1659⟩,⟨Z2473,(R (R Z7468 u16 16) u80 80),Z2473,Z2473⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4136,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1031 84),(R Z5285 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1982,Z6850,Z1982,Z1982⟩,⟨(R u102 Z2770 102),Z7742,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z323,Z4471,Z323,Z323⟩,⟨(R u29 Z1266 29),(R Z5712 u100 100),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2198,Z7082,Z2198,Z2198⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨Z512,Z4802,Z512,Z512⟩,⟨(R u93 Z1484 93),Z6202,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3589⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5015 u100 100),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u102 Z1757 102),Z6614,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2508 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z719 u80 80),Z5058,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1782,Z6658,Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z7512,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z130 65),Z4147,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1039 84),Z5298,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1996,Z6856,Z1996,Z1996⟩,⟨(R u56 Z2793 56),(R Z7747 u64 64),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z334,Z4496,Z334,Z334⟩,⟨(R u93 Z1292 93),Z5738,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,Z7100,Z2212,Z2212⟩,Z3317⟩,⟨⟨Z519,Z4808,Z519,Z519⟩,⟨(R u93 Z1490 93),Z6258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3990,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z776,Z5104,Z776,Z776⟩,⟨Z1825,Z6756,Z1825,Z1825⟩,⟨(R u113 Z2549 113),(R Z7560 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z189 u100 100),Z4195,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u24 Z1106 24),(R (R Z5465 u100 100) u103 103),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u102 Z2071 102),(R Z6880 u64 64),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u113 Z2928 113),(R Z7775 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4564 u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1357 90),Z5994,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2232,Z7183,Z2232,Z2232⟩,Z3359⟩,⟨⟨Z550,Z4852,Z550,Z550⟩,⟨(R u93 (R u90 Z1531 90) 93),(R (R Z6322 u16 16) u80 80),(R u93 (R u90 Z1531 90) 93),(R u93 (R u90 Z1531 90) 93)⟩,⟨(R u109 Z2359 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z921 84),(R Z5165 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1844,Z6797,Z1844,Z1844⟩,⟨(R u49 Z2589 49),Z7688,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z270 u38 38),Z4313,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1148,(R Z5534 u103 103),Z1148,Z1148⟩,⟨Z2152,Z6948,Z2152,Z2152⟩,⟨(R u127 Z3043 127),Z7800,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4737,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,Z6066,Z1407,Z1407⟩,⟨Z2249,Z7267,Z2249,Z2249⟩,Z3455⟩,⟨⟨Z574,Z4916,Z574,Z574⟩,⟨(R u93 Z1593 93),Z6414,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,(R (R Z7456 u16 16) u80 80),Z2435,Z2435⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4099,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z970 84),Z5230,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u102 Z1966 102),Z6839,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),Z7718,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩⟩,⟨⟨(R u102 Z293 102),Z4350,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 Z1204 24),Z5657,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2180,(R (R Z7068 u16 16) u80 80),Z2180,Z2180⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7845 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z496,Z4769,Z496,Z496⟩,⟨Z1445,Z6138,Z1445,Z1445⟩,⟨Z2281,Z7354,Z2281,Z2281⟩,Z3501⟩,⟨⟨(R Z612 u80 80),Z4972,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6558,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2484 u80 80),(R (R (R Z7473 u16 16) u64 64) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z724,Z5066,Z724,Z724⟩,⟨Z1791,Z6694,Z1791,Z1791⟩,⟨(R u113 Z2517 113),Z7522,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4158 u103 103),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1044 29),Z5424,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2001,Z6860,Z2001,Z2001⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7753 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4516 u100 100),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u90 Z1341 90),(R Z5774 u100 100),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2217,Z7145,Z2217,Z2217⟩,Z3323⟩,⟨⟨Z528,(R Z4818 u103 103),Z528,Z528⟩,⟨(R u93 Z1496 93),Z6278,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3995,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5109,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1829,(R (R Z6779 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2553 113),Z7589,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4207,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1114,(R Z5481 u103 103),Z1114,Z1114⟩,⟨(R u45 Z2095 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2946,Z7780,Z2946,Z2946⟩⟩,⟨⟨Z380,(R Z4572 u100 100),Z380,Z380⟩,⟨Z1368,Z6014,Z1368,Z1368⟩,⟨Z2237,(R (R Z7196 u16 16) u80 80),Z2237,Z2237⟩,Z3375⟩,⟨⟨Z557,(R Z4862 u100 100),Z557,Z557⟩,⟨(R u29 Z1554 29),(R (R Z6338 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2383 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4051,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z926 90),Z5211,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6803,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R u113 Z2603 113),(R Z7696 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z281,(R Z4329 u100 100),Z281,Z281⟩,⟨(R u24 Z1158 24),(R (R Z5543 u100 100) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2159,Z6956,Z2159,Z2159⟩,⟨(R u60 Z3055 60),Z7804,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z459,(R Z4743 u103 103),Z459,Z459⟩,⟨Z1411,Z6086,Z1411,Z1411⟩,⟨(R u60 Z2254 60),(R (R Z7299 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3462⟩,⟨⟨Z581,(R Z4929 u103 103),Z581,Z581⟩,⟨(R (R Z1629 u16 16) u64 64),Z6438,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7461 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4123,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1018 84),(R Z5258 u100 100),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z1970 102),Z6843,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2720 113),Z7733,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z309,Z4378,Z309,Z309⟩,⟨(R u56 (R u24 Z1211 24) 56),(R Z5681 u103 103),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2184,(R (R Z7074 u16 16) u80 80),Z2184,Z2184⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z500,(R Z4774 u100 100),Z500,Z500⟩,⟨(R u90 (R u84 Z1453 84) 90),Z6158,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7374,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3522⟩,⟨⟨(R Z616 u80 80),Z4997,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1712,Z6574,Z1712,Z1712⟩,⟨(R u49 Z2490 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z748 u16 16),Z5090,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1815 u100 100),Z6734,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2522,(R Z7530 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R Z167 u20 20),Z4163,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1076 93),(R Z5444 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u56 Z2036 56),Z6864,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z7765 u64 64),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z352 u103 103),Z4531,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u90 Z1347 90),Z5954,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2221,Z7152,Z2221,Z2221⟩,Z3333⟩,⟨⟨Z541,Z4838,Z541,Z541⟩,⟨(R u29 Z1503 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),(R (R Z7419 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5133,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R (R Z6785 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2557 113),Z7598,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4223 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1140,Z5489,Z1140,Z1140⟩,⟨(R u109 Z2116 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u90 Z2982 90),(R Z7786 u64 64),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4632 u103 103),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1377,Z6030,Z1377,Z1377⟩,⟨Z2241,Z7206,Z2241,Z2241⟩,Z3385⟩,⟨⟨Z562,(R Z4878 u103 103),Z562,Z562⟩,⟨(R u29 Z1567 29),Z6350,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R (R Z7448 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,Z5216,Z954,Z954⟩,⟨(R u102 Z1956 102),Z6811,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2613 113),Z7703,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z285,(R Z4338 u103 103),Z285,Z285⟩,⟨Z1193,(R Z5559 u103 103),Z1193,Z1193⟩,⟨Z2170,Z7002,Z2170,Z2170⟩,⟨(R u60 Z3062 60),Z7813,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z472,Z4751,Z472,Z472⟩,⟨(R u60 Z1420 60),Z6102,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2258 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3488⟩,⟨⟨Z593,(R Z4956 u100 100),Z593,Z593⟩,⟨(R (R Z1656 u80 80) u88 88),Z6502,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2467,(R (R Z7465 u16 16) u80 80),Z2467,Z2467⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1025 84),Z5263,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u102 Z1974 102),(R Z6847 u64 64),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u62 Z2743 62),Z7739,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z318,(R Z4390 u103 103),Z318,Z318⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R Z5709 u100 100) u103 103),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2188,(R (R Z7078 u16 16) u80 80),Z2188,Z2188⟩,(R u127 Z3245 127)⟩,⟨⟨(R u90 Z504 90),Z4779,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u29 Z1474 29),Z6182,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3572⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5007,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1737 u38 38),(R Z6598 u64 64),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2505 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3978,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z771 u80 80),Z5095,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1821,Z6745,Z1821,Z1821⟩,⟨(R u49 Z2529 49),Z7546,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z178,Z4170,Z178,Z178⟩,⟨Z1091,(R Z5456 u103 103),Z1091,Z1091⟩,⟨(R u56 Z2040 56),Z6874,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z7771,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z357,(R (R Z4558 u100 100) u103 103),Z357,Z357⟩,⟨(R u90 Z1353 90),Z5974,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2225,Z7156,Z2225,Z2225⟩,Z3341⟩,⟨⟨Z545,Z4843,Z545,Z545⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z6310 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2336 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4019 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z906 u20 20),Z5142,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1837,(R (R Z6790 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2579 49),(R Z7611 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z4231,Z247,Z247⟩,⟨(R Z1144 u88 88),(R Z5524 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2133,(R (R Z6941 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u60 Z3009 60),(R Z7793 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4675,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1389,Z6046,Z1389,Z1389⟩,⟨(R u60 Z2245 60),Z7252,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3434⟩,⟨⟨Z567,Z4906,Z567,Z567⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6386,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2412 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3708⟩⟩,⟨⟨⟨Z88,Z4079,Z88,Z88⟩,⟨(R Z960 u20 20),(R Z5225 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u102 Z1962 102),Z6829,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u113 Z2617 113),Z7708,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u102 Z289 102),Z4343,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1198 u88 88),Z5572,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2176,Z7045,Z2176,Z2176⟩,⟨(R u60 Z3072 60),(R Z7826 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z489,(R Z4758 u100 100),Z489,Z489⟩,⟨(R u90 Z1440 90),Z6118,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u60 Z2262 60),Z7344,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3495⟩,⟨⟨Z601,Z4967,Z601,Z601⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6538,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2475,(R (R Z7469 u16 16) u80 80),Z2475,Z2475⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1035 84),(R Z5286 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1983,Z6851,Z1983,Z1983⟩,⟨(R u102 Z2779 102),Z7743,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z328,(R Z4483 u103 103),Z328,Z328⟩,⟨(R Z1278 u26 26),(R Z5725 u103 103),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2199,Z7086,Z2199,Z2199⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨Z513,(R Z4803 u100 100),Z513,Z513⟩,⟨(R u93 Z1485 93),Z6210,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7404 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3591⟩,⟨⟨Z671,(R Z5016 u100 100),Z671,Z671⟩,⟨(R Z1762 u100 100),Z6622,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2509 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z720 u80 80),Z5059,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1787,Z6666,Z1787,Z1787⟩,⟨(R u113 Z2514 113),Z7513,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z139,(R Z4150 u100 100),Z139,Z139⟩,⟨(R (R u84 Z1040 84) u88 88),Z5420,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1998,Z6857,Z1998,Z1998⟩,⟨(R u56 Z2797 56),Z7748,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z340,(R Z4513 u100 100),Z340,Z340⟩,⟨(R u93 Z1293 93),(R (R Z5762 u100 100) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2213,Z7121,Z2213,Z2213⟩,Z3319⟩,⟨⟨Z520,Z4814,Z520,Z520⟩,⟨(R u93 Z1491 93),Z6262,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3991,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5105 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1826,Z6759,Z1826,Z1826⟩,⟨(R u113 Z2550 113),(R Z7563 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z4196,Z194,Z194⟩,⟨(R u24 Z1107 24),(R Z5466 u100 100),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z6882 u64 64),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),Z7776,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z366,(R Z4567 u100 100),Z366,Z366⟩,⟨(R u90 Z1358 90),Z5998,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2233,(R (R Z7192 u16 16) u80 80),Z2233,Z2233⟩,Z3366⟩,⟨⟨Z551,Z4853,Z551,Z551⟩,⟨(R u93 (R u90 Z1532 90) 93),(R (R Z6326 u16 16) u80 80),(R u93 (R u90 Z1532 90) 93),(R u93 (R u90 Z1532 90) 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7441 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4031,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z922 84),(R Z5167 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1871,Z6799,Z1871,Z1871⟩,⟨(R u49 Z2590 49),Z7689,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z275,Z4314,Z275,Z275⟩,⟨(R u24 Z1151 24),Z5535,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2156,Z6950,Z2156,Z2156⟩,⟨(R u127 Z3044 127),Z7801,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4739,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z6070,Z1408,Z1408⟩,⟨(R u60 Z2250 60),Z7270,(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3456⟩,⟨⟨Z575,Z4923,Z575,Z575⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6418,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨Z2446,(R (R Z7458 u16 16) u80 80),Z2446,Z2446⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4103,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z979,Z5247,Z979,Z979⟩,⟨(R u102 Z1967 102),Z6840,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2705 u61 61),(R Z7722 u64 64),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z294,Z4351,Z294,Z294⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5658,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2181,(R (R Z7069 u16 16) u80 80),Z2181,Z2181⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7847 u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u90 Z497 90),Z4770,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u84 Z1447 84),Z6142,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2290 u100 100),Z7357,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3503⟩,⟨⟨(R Z613 u80 80),Z4973,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6562,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2485 u80 80),(R (R Z7474 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3876,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z745 u16 16),Z5067,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1812 u100 100) u103 103),(R (R Z6716 u16 16) u80 80),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2518 113),Z7524,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4159 u103 103),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u29 Z1056 29),Z5425,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z2002,Z6861,Z2002,Z2002⟩,⟨(R u56 Z2841 56),(R Z7758 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4521 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u90 Z1342 90),(R Z5817 u103 103),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2218,Z7147,Z2218,Z2218⟩,Z3325⟩,⟨⟨Z531,Z4819,Z531,Z531⟩,⟨(R (R u93 Z1499 93) u125 125),Z6282,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2324 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3996,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5110,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1830,(R (R Z6780 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2554 113),Z7590,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z207 1),Z4211,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1128,(R Z5482 u103 103),Z1128,Z1128⟩,⟨Z2107,(R (R Z6933 u16 16) u80 80),Z2107,Z2107⟩,⟨(R u62 (R u60 Z2947 60) 62),(R Z7781 u64 64),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z383,(R Z4623 u103 103),Z383,Z383⟩,⟨Z1369,Z6018,Z1369,Z1369⟩,⟨Z2238,(R (R Z7199 u16 16) u80 80),Z2238,Z2238⟩,Z3378⟩,⟨⟨Z559,(R Z4863 u100 100),Z559,Z559⟩,⟨(R u29 Z1555 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2384 45),(R (R Z7445 u16 16) u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4052,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z927 90),(R Z5212 u100 100),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u102 Z1951 102),(R Z6805 u64 64),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2604 113),Z7697,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4330 u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1167,(R Z5544 u100 100),Z1167,Z1167⟩,⟨Z2164,Z6964,Z2164,Z2164⟩,⟨(R u60 Z3056 60),Z7808,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z460,Z4744,Z460,Z460⟩,⟨Z1412,Z6090,Z1412,Z1412⟩,⟨Z2255,(R (R Z7300 u16 16) u80 80),Z2255,Z2255⟩,Z3463⟩,⟨⟨Z585,Z4932,Z585,Z585⟩,⟨(R (R Z1653 u80 80) u88 88),Z6442,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7462 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4124,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1019 84),(R Z5260 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1971 102),Z6844,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2731 u125 125),Z7734,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z310,(R Z4381 u100 100),Z310,Z310⟩,⟨(R u24 Z1215 24),(R Z5682 u103 103),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2185,(R (R Z7075 u16 16) u80 80),Z2185,Z2185⟩,(R u127 Z3242 127)⟩,⟨⟨(R u90 Z501 90),(R Z4776 u103 103),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u84 Z1456 84),Z6162,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7378,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3524⟩,⟨⟨(R Z617 u80 80),(R Z5002 u100 100),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1734 u38 38),Z6578,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2497 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z750,Z5091,Z750,Z750⟩,⟨(R Z1817 u103 103),Z6735,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2525 49),Z7532,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z172,Z4166,Z172,Z172⟩,⟨(R u93 Z1077 93),Z5447,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2037,Z6865,Z2037,Z2037⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7767 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z353,Z4534,Z353,Z353⟩,⟨(R u90 Z1348 90),Z5958,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2222,Z7153,Z2222,Z2222⟩,Z3335⟩,⟨⟨Z542,(R Z4839 u100 100),Z542,Z542⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z6305 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7421 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4010 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R Z5138 u100 100),Z883,Z883⟩,⟨Z1834,(R (R Z6786 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z7605,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4224 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1141,Z5494,Z1141,Z1141⟩,⟨(R u109 Z2121 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u90 Z2992 90),Z7787,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z402 u88 88),Z4651,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1380,Z6034,Z1380,Z1380⟩,⟨Z2242,Z7210,Z2242,Z2242⟩,Z3412⟩,⟨⟨Z563,Z4883,Z563,Z563⟩,⟨(R u93 Z1580 93),Z6362,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2397 45),(R (R Z7449 u16 16) u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z957 u20 20),Z5217,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u102 Z1957 102),Z6813,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2614 113),(R Z7704 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4340 u103 103),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1195 u88 88),(R Z5560 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2171,Z7017,Z2171,Z2171⟩,⟨(R u60 Z3066 60),(R Z7814 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z477,Z4753,Z477,Z477⟩,⟨(R u60 Z1423 60),Z6106,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2259 60),Z7314,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3489⟩,⟨⟨Z595,(R Z4958 u103 103),Z595,Z595⟩,⟨(R (R Z1657 u80 80) u88 88),Z6510,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2469,(R (R Z7466 u16 16) u80 80),Z2469,Z2469⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4134,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1029 84),(R (R Z5269 u100 100) u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u102 Z1975 102),Z6848,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7740 u64 64),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z320,Z4403,Z320,Z320⟩,⟨(R u24 (R Z1222 u20 20) 24),(R Z5710 u100 100),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2189,(R (R Z7080 u16 16) u80 80),Z2189,Z2189⟩,(R u127 Z3246 127)⟩,⟨⟨(R u90 Z505 90),Z4799,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u29 Z1475 29),Z6194,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2303 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3575⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5013 u100 100) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u102 Z1755 102),Z6602,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2506 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3979,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z772 u80 80),Z5096,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1822,Z6750,Z1822,Z1822⟩,⟨(R u49 Z2530 49),Z7547,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u84 Z179 84),Z4171,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1095,Z5457,Z1095,Z1095⟩,⟨(R u56 Z2047 56),Z6875,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u56 Z2861 56) u64 64),Z7772,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4559 u100 100) u103 103),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u90 Z1354 90),Z5978,(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2229,(R Z7166 u64 64),Z2229,Z2229⟩,Z3351⟩,⟨⟨Z546,Z4844,Z546,Z546⟩,⟨(R u93 (R u90 Z1527 90) 93),(R (R Z6314 u16 16) u80 80),(R u93 (R u90 Z1527 90) 93),(R u93 (R u90 Z1527 90) 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7436 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4020 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z907 u20 20) u26 26),Z5143,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1838,(R (R Z6791 u16 16) u80 80),Z1838,Z1838⟩,⟨(R u49 Z2586 49),Z7613,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z255,Z4233,Z255,Z255⟩,⟨(R Z1145 u88 88),Z5526,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2136,(R (R Z6943 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u127 Z3037 127),Z7797,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z406,Z4733,Z406,Z406⟩,⟨Z1394,Z6050,Z1394,Z1394⟩,⟨Z2246,Z7257,Z2246,Z2246⟩,Z3451⟩,⟨⟨Z568,Z4907,Z568,Z568⟩,⟨(R u93 Z1590 93),Z6390,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z7453 u16 16) u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4083 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z967 84),(R Z5227 u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u102 Z1963 102),Z6830,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2628,Z7712,Z2628,Z2628⟩⟩,⟨⟨Z290,Z4344,Z290,Z290⟩,⟨(R Z1199 u88 88),(R Z5653 u100 100),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2177,(R (R Z7053 u16 16) u80 80),Z2177,Z2177⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7831 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u90 Z491 90),Z4761,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6126,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2269,Z7346,Z2269,Z2269⟩,Z3496⟩,⟨⟨Z606,Z4968,Z606,Z606⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6542,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2478,(R (R Z7470 u16 16) u80 80),Z2478,Z2478⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4143,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5287 u103 103),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1984,Z6853,Z1984,Z1984⟩,⟨(R (R Z2782 u120 120) u126 126),Z7744,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z329,Z4487,Z329,Z329⟩,⟨(R u93 (R u90 Z1281 90) 93),(R Z5726 u103 103),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z2209,Z7089,Z2209,Z2209⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z515,(R Z4805 u103 103),Z515,Z515⟩,⟨(R u93 Z1486 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3594⟩,⟨⟨(R Z694 u16 16),(R Z5029 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1765,(R Z6626 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2510 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z721 u80 80),Z5062,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1788,(R Z6670 u64 64),Z1788,Z1788⟩,⟨(R u113 Z2515 113),Z7517,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z141,(R Z4151 u100 100),Z141,Z141⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5421 u100 100),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1999,Z6858,Z1999,Z1999⟩,⟨(R u127 Z2828 127),Z7749,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z343,(R Z4514 u100 100),Z343,Z343⟩,⟨(R u90 Z1335 90),(R (R Z5763 u100 100) u103 103),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2214,(R Z7127 u64 64),Z2214,Z2214⟩,Z3320⟩,⟨⟨Z522,Z4815,Z522,Z522⟩,⟨(R u93 Z1493 93),Z6266,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3992,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5107 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1827,Z6760,Z1827,Z1827⟩,⟨(R u113 Z2551 113),(R Z7587 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4200,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1108 24),(R Z5467 u100 100),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2083,(R (R Z6886 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u113 Z2934 113),Z7777,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4568 u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1359 90),Z6002,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2235,(R (R Z7194 u16 16) u80 80),Z2235,Z2235⟩,Z3372⟩,⟨⟨Z555,Z4854,Z555,Z555⟩,⟨(R u93 Z1534 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 (R u84 Z923 84) 90),Z5208,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨(R u45 Z1886 45),Z6801,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2591 49),Z7692,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z276,Z4322,Z276,Z276⟩,⟨(R u24 Z1154 24),Z5536,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2157,Z6951,Z2157,Z2157⟩,⟨(R Z3049 u124 124),(R Z7802 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4740,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,Z6074,Z1409,Z1409⟩,⟨Z2251,(R (R Z7294 u16 16) u80 80),Z2251,Z2251⟩,Z3458⟩,⟨⟨Z579,Z4926,Z579,Z579⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6426,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R Z2456 u64 64),(R (R Z7459 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4104,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z988,(R Z5250 u103 103),Z988,Z988⟩,⟨(R u102 Z1968 102),Z6841,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2708 113),(R Z7726 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z4352,Z300,Z300⟩,⟨(R u24 Z1209 24),(R (R Z5664 u100 100) u103 103),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2182,(R (R Z7072 u16 16) u80 80),Z2182,Z2182⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z498,Z4772,Z498,Z498⟩,⟨(R u90 (R u84 Z1450 84) 90),Z6146,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R Z2291 u124 124),Z7365,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3505⟩,⟨⟨(R Z614 u80 80),Z4974,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6566 u64 64),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2486 u80 80),(R (R Z7475 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z746 u16 16),Z5068,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6731,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2519 113),Z7525,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4160 u103 103),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1065,Z5426,Z1065,Z1065⟩,⟨Z2003,(R Z6862 u64 64),Z2003,Z2003⟩,⟨(R u56 (R u24 Z2844 24) 56),Z7760,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4523 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u90 Z1345 90),(R Z5818 u103 103),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2219,Z7148,Z2219,Z2219⟩,Z3328⟩,⟨⟨Z536,Z4820,Z536,Z536⟩,⟨Z1500,(R Z6290 u64 64),Z1500,Z1500⟩,⟨(R u109 Z2326 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3632⟩⟩,⟨⟨⟨Z35,Z4002,Z35,Z35⟩,⟨(R u113 (R u65 Z872 65) 113),Z5127,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1831,(R (R Z6783 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2555 113),(R Z7596 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z218,(R Z4215 u100 100),Z218,Z218⟩,⟨Z1131,(R Z5483 u103 103),Z1131,Z1131⟩,⟨(R u109 Z2110 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 (R u60 Z2957 60) 62),Z7782,(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩⟩,⟨⟨Z386,(R Z4627 u103 103),Z386,Z386⟩,⟨Z1370,Z6022,Z1370,Z1370⟩,⟨Z2239,(R (R Z7200 u16 16) u80 80),Z2239,Z2239⟩,Z3382⟩,⟨⟨Z560,(R Z4876 u103 103),Z560,Z560⟩,⟨(R u29 Z1556 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),(R (R Z7446 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4055,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,(R Z5214 u103 103),Z936,Z936⟩,⟨(R u102 Z1953 102),Z6808,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2605 113),Z7698,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4331 u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1187,(R Z5545 u100 100),Z1187,Z1187⟩,⟨Z2165,Z6987,Z2165,Z2165⟩,⟨(R u60 Z3060 60),Z7809,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z466,Z4745,Z466,Z466⟩,⟨Z1413,Z6094,Z1413,Z1413⟩,⟨(R u60 Z2256 60),(R (R Z7301 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3464⟩,⟨⟨(R Z588 u16 16),Z4952,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1654 u88 88),(R Z6446 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7463 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1023 84),Z5261,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u102 Z1972 102),Z6845,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2734,Z7735,Z2734,Z2734⟩⟩,⟨⟨Z314,(R Z4382 u100 100),Z314,Z314⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5688,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2186,(R (R Z7076 u16 16) u80 80),Z2186,Z2186⟩,(R u127 Z3243 127)⟩,⟨⟨(R u90 Z502 90),Z4777,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u29 Z1468 29),(R Z6166 u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2297 45),Z7379,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3547⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5004 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1735 u38 38),Z6586,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2500 49),(R (R Z7479 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3954,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z767,(R Z5092 u100 100),Z767,Z767⟩,⟨Z1819,Z6741,Z1819,Z1819⟩,⟨(R u49 Z2526 49),Z7533,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u84 Z173 84),Z4167,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u93 Z1082 93),Z5449,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u56 Z2038 56),(R Z6868 u64 64),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7769,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z354,Z4535,Z354,Z354⟩,⟨(R u90 Z1349 90),Z5966,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2223,Z7154,Z2223,Z2223⟩,Z3337⟩,⟨⟨Z543,(R Z4841 u103 103),Z543,Z543⟩,⟨(R u29 Z1508 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4011 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z904 u20 20) u26 26),(R Z5140 u103 103),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1835,(R (R Z6787 u16 16) u80 80),Z1835,Z1835⟩,⟨Z2575,Z7607,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z4227,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1142 u88 88),Z5521,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z6939 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7788,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4655,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1381,Z6038,Z1381,Z1381⟩,⟨Z2243,Z7219,Z2243,Z2243⟩,Z3417⟩,⟨⟨Z564,Z4884,Z564,Z564⟩,⟨(R u93 Z1581 93),Z6366,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),(R (R Z7450 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4074,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z958 u20 20),Z5223,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u102 Z1960 102),Z6815,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2615 113),Z7706,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z287,Z4341,Z287,Z287⟩,⟨(R Z1196 u88 88),(R Z5561 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2174,(R Z7026 u64 64),Z2174,Z2174⟩,⟨(R u60 Z3067 60),(R Z7822 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z483 u26 26),Z4754,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u60 Z1432 60),(R (R Z6110 u16 16) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2260,Z7324,Z2260,Z2260⟩,Z3491⟩,⟨⟨Z599,Z4960,Z599,Z599⟩,⟨(R (R Z1658 u80 80) u88 88),Z6522,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2472,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2472,Z2472⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4135,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1030 84),(R Z5272 u100 100),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u102 Z1976 102),Z6849,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u62 (R u56 Z2749 56) 62),Z7741,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z321,Z4404,Z321,Z321⟩,⟨Z1254,(R Z5711 u100 100),Z1254,Z1254⟩,⟨Z2197,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2197,Z2197⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z507,Z4801,Z507,Z507⟩,⟨(R (R u29 Z1483 29) u61 61),Z6198,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2305 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3585⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5014 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u102 Z1756 102),Z6606,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2507 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z773 u80 80),Z5097,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1823,Z6751,Z1823,Z1823⟩,⟨(R u49 Z2531 49),(R Z7551 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4172,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u24 Z1096 24),Z5458,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u56 Z2049 56),(R Z6877 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2921 113),Z7773,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z360,(R (R Z4560 u100 100) u103 103),Z360,Z360⟩,⟨(R u90 Z1355 90),Z5986,(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2230,Z7168,Z2230,Z2230⟩,Z3352⟩,⟨⟨Z547,(R Z4849 u100 100),Z547,Z547⟩,⟨(R u93 Z1528 93),(R (R Z6318 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4023,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z908 u26 26),(R Z5151 u100 100),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1839,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1839,Z1839⟩,⟨(R u49 Z2587 49),Z7614,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z261,Z4235,Z261,Z261⟩,⟨Z1146,Z5527,Z1146,Z1146⟩,⟨Z2150,(R (R Z6944 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u127 Z3038 127),Z7798,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4734,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1395,Z6058,Z1395,Z1395⟩,⟨Z2247,Z7258,Z2247,Z2247⟩,Z3452⟩,⟨⟨Z569,(R Z4911 u100 100),Z569,Z569⟩,⟨(R u93 Z1591 93),Z6394,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),(R (R Z7454 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4091 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z968 84),Z5228,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u102 Z1964 102),Z6831,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7713,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u102 Z291 102),Z4346,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1200,(R Z5655 u103 103),Z1200,Z1200⟩,⟨Z2178,Z7055,Z2178,Z2178⟩,⟨(R (R u60 Z3075 60) u64 64),Z7833,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z492,Z4762,Z492,Z492⟩,⟨(R u90 Z1442 90),Z6130,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2272,Z7347,Z2272,Z2272⟩,Z3498⟩,⟨⟨Z607,(R Z4969 u100 100),Z607,Z607⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6546,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2482,(R (R Z7471 u16 16) u80 80),Z2482,Z2482⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5292,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1987,Z6854,Z1987,Z1987⟩,⟨Z2787,Z7745,Z2787,Z2787⟩⟩,⟨⟨Z331,Z4493,Z331,Z331⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5727 u103 103),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2210,Z7091,Z2210,Z2210⟩,(R u127 Z3300 127)⟩,⟨⟨Z517,Z4806,Z517,Z517⟩,⟨(R u93 Z1487 93),Z6242,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3596⟩,⟨⟨(R Z695 u16 16),Z5036,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1770,Z6630,Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28110 ok28110)
