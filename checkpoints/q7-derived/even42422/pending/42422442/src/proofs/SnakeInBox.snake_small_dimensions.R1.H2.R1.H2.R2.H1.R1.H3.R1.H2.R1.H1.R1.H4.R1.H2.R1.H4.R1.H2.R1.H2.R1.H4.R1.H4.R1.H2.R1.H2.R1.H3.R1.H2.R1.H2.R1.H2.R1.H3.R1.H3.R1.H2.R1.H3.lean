import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s20345 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123158389325888) (lf 57349) (lf 57349)) (node (lf 171527639580724) (lf 963882476215304256) (lf 171527639580724) (lf 171527639580724)) (node (lf 2056413) (lf 6124994653782087483412) (lf 2056413) (lf 2056413)) (lf 14093884496544902398014)) (node (node (lf 1138699) (lf 1144037461594194016) (lf 1138699) (lf 1138699)) (node (lf 175926223028280) (lf 1130538755527983112) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876163) (lf 9076843001849941131286) (lf 1876163) (lf 1876163)) (lf 3391797)) (node (node (lf 118208171532435) (lf 918833285130780716) (lf 118208171532435) (lf 118208171532435)) (node (lf 110514274869385) (lf 107762542116932) (lf 110514274869385) (lf 110514274869385)) (node (lf 2040041) (lf 936857580050448454) (lf 2040041) (lf 2040041)) (lf 3195245)) (node (node (lf 15637717129) (lf 1135017065582231598) (lf 15637717129) (lf 15637717129)) (node (lf 5839167571) (lf 6789068428839538032652) (lf 5839167571) (lf 5839167571)) (lf 139104664330421) (lf 123156241842220))) (node (node (node (lf 1597579) (lf 1008916278633300040) (lf 1597579) (lf 1597579)) (node (lf 417835) (lf 1117004871196311624) (lf 417835) (lf 417835)) (node (lf 794717) (lf 6125057705276382412822) (lf 794717) (lf 794717)) (lf 3350935)) (node (node (lf 112159649513604) (lf 86865713938462) (lf 112159649513604) (lf 112159649513604)) (node (lf 117111747322053) (lf 747682759824424974) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 8781541981979301953572) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 1269899) (lf 918844280247222316) (lf 1269899) (lf 1269899)) (node (lf 1679437) (lf 1269848) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 9003056057440805912656) (lf 15906726093) (lf 15906726093)) (lf 3441021)) (node (node (lf 1466419) (lf 1144037459110920238) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 936825694213242892) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905775538359) (lf 116559171977262))) (node (node (node (lf 11074117765) (lf 1135019264605519939) (lf 11074117765) (lf 11074117765)) (node (lf 9224227824150015983770) (lf 9298122895628379537484) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 794719) (lf 8781397859094644441110) (lf 794719) (lf 794719)) (lf 3490065)) (node (node (lf 5435940877) (lf 900806791725056030) (lf 5435940877) (lf 5435940877)) (node (lf 98531217821732469624815622) (lf 1130504671606538262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 882806687940509752) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 1835166) (lf 1144031961552699436) (lf 1835166) (lf 1835166)) (node (lf 8707854109071898132676) (lf 6124994647185017716744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040927441) (lf 89620801388574)) (node (node (lf 64324987297813) (lf 8265060178308352278580) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 6125057700878335901710) (lf 48934106488855) (lf 48934106488855)) (lf 9372063017957968232630) (lf 1008905279020490804))) (node (node (node (lf 9597689991) (lf 1144030866671910996) (lf 9597689991) (lf 9597689991)) (node (lf 4362592303) (lf 9372081014206750490710) (lf 4362592303) (lf 4362592303)) (node (lf 53332690018385) (lf 7674737329858134196246) (lf 53332690018385) (lf 53332690018385)) (lf 3195173)) (node (node (lf 12147925125) (lf 9371909846634584522782) (lf 12147925125) (lf 12147925125)) (node (lf 57730333745223) (lf 137999850078246) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 134152767569976) (lf 16577781959) (lf 16577781959)) (lf 3408225)) (node (node (lf 1368103) (lf 918834384642424878) (lf 1368103) (lf 1368103)) (node (lf 12322920488879004368910) (lf 8560226073697495678984) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 68727329415221) (lf 1134996726899245086)) (node (node (lf 65424767508503) (lf 1117002670965063734) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553853078) (lf 882783598196326414) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2072827) (lf 1135007169977540662)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138546787147840) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515703) (lf 963886874261880896) (lf 1515703) (lf 1515703)) (node (lf 2056415) (lf 7305649324896429572116) (lf 2056415) (lf 2056415)) (lf 1148555360443678910)) (node (node (lf 9597722763) (lf 139654621061246) (lf 9597722763) (lf 9597722763)) (node (lf 614467) (lf 1130484879725854732) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 7231952429390097743908) (lf 1892547) (lf 1892547)) (lf 3211577)) (node (node (lf 1237141) (lf 1135006070465789996) (lf 1237141) (lf 1237141)) (node (lf 114912455598217) (lf 1130538759554515012) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 114362497499206) (lf 7449976939) (lf 7449976939)) (lf 3482023)) (node (node (lf 3154485291) (lf 136353132675118) (lf 3154485291) (lf 3154485291)) (node (lf 14295916691) (lf 8707529812508821061644) (lf 14295916691) (lf 14295916691)) (lf 9150688575524852891828) (lf 138549404860460))) (node (node (node (lf 1089541) (lf 1135017065582231619) (lf 1089541) (lf 1089541)) (node (lf 1548459) (lf 9371900862525073948744) (lf 1548459) (lf 1548459)) (node (lf 8389369933) (lf 7674584207470803320854) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 1171471) (lf 136350045421598) (lf 1171471) (lf 1171471)) (node (lf 117111478853765) (lf 1130538755930636302) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 1044925280483475492) (lf 7852564549) (lf 7852564549)) (lf 3162439)) (node (node (lf 1279072875734794252) (lf 1144024264971190316) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 100344237589254090412032012) (lf 16846225512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484301) (lf 1108013059601662040) (lf 16980484301) (lf 16980484301)) (lf 3359103)) (node (node (lf 12282405043) (lf 7527091336166825705524) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 1044912086343942156) (lf 121510330671253) (lf 121510330671253)) (lf 136905775440087) (lf 138549404860462))) (node (node (node (lf 13221798021) (lf 963886874261880899) (lf 13221798021) (lf 13221798021)) (node (lf 532541) (lf 9371954907919625748556) (lf 532541) (lf 532541)) (node (lf 8523604055) (lf 7305739397988488773654) (lf 8523604055) (lf 8523604055)) (lf 3391773)) (node (node (lf 149538950201356) (lf 1134993975837982750) (lf 149538950201356) (lf 149538950201356)) (node (lf 963880284776317062) (lf 1130517865746268182) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 891813887195267128) (lf 7047274535) (lf 7047274535)) (lf 3359063)) (node (node (lf 352291) (lf 139654620758060) (lf 352291) (lf 352291)) (node (lf 8707854107422429315212) (lf 7674674271766769500168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1941737) (lf 900806791725080606)) (node (node (lf 134702859460757) (lf 1117015864970575924) (lf 134702859460757) (lf 134702859460757)) (node (lf 103366625961301253300994070) (lf 738668410120208398) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 136905775554793) (lf 1144013272338382900))) (node (node (node (lf 13355835527) (lf 136353803845699) (lf 13355835527) (lf 13355835527)) (node (lf 4228309023) (lf 1130480481410842632) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 8781541974282720559126) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162407)) (node (node (lf 1237015) (lf 1144050655398182942) (lf 1237015) (lf 1237015)) (node (lf 57729796874309) (lf 1130537658029604902) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621353597059760200) (lf 108864805060676) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3539297)) (node (node (lf 15503646887) (lf 1144014369366392878) (lf 15503646887) (lf 15503646887)) (node (lf 663629) (lf 9127526408) (lf 663629) (lf 663629)) (lf 136905641320661) (lf 10939121708)) (node (node (lf 135802102669463) (lf 1117010367546572854) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287332425) (lf 891790797451083790) (lf 53332287332425) (lf 53332287332425)) (lf 2072701) (lf 112161125400640)))) (node (node (node (node (lf 1335429) (lf 139651063988288) (lf 1335429) (lf 1335429)) (node (lf 16711622837) (lf 1135024762163740736) (lf 16711622837) (lf 16711622837)) (node (lf 1728667) (lf 882786896731209748) (lf 1728667) (lf 1728667)) (lf 3162371)) (node (node (lf 1155085) (lf 1144052852273938499) (lf 1155085) (lf 1155085)) (node (lf 1663171) (lf 76974069055500) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 101166076067876) (lf 1925283) (lf 1925283)) (lf 3506491)) (node (node (lf 1515671) (lf 109955995140140) (lf 1515671) (lf 1515671)) (node (lf 1044945627757707400) (lf 138001997561926) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 9076843028238220197958) (lf 16040943819) (lf 16040943819)) (lf 3252619)) (node (node (lf 11068316684945203691532) (lf 1135023662652096558) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933972369429) (lf 101164465455116) (lf 48933972369429) (lf 48933972369429)) (lf 69826975260759) (lf 139651063988268))) (node (node (node (lf 4630585349) (lf 963882476215304259) (lf 4630585349) (lf 4630585349)) (node (lf 1564843) (lf 1117015866312753224) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 8781388851895389683734) (lf 15101305037) (lf 15101305037)) (lf 3211529)) (node (node (lf 3154370575) (lf 7379508364282998194206) (lf 3154370575) (lf 3154370575)) (node (lf 7822338331541218279556) (lf 1130504671472320532) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 107763280150566) (lf 16443580645) (lf 16443580645)) (lf 3342663)) (node (node (lf 1288081174635470870) (lf 136353132675116) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 130305886871749) (lf 1130538762775740532) (lf 130305886871749) (lf 130305886871749)) (lf 8523735147) (lf 3506559)) (node (node (lf 16308953267) (lf 1008905279020466228) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 6124985643284297842702) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204310421687) (lf 819754099167117364))) (node (node (node (lf 1543577607) (lf 1008922877850550356) (lf 1543577607) (lf 1543577607)) (node (lf 8389107765) (lf 9298167936022699835476) (lf 8389107765) (lf 8389107765)) (node (lf 8523603999) (lf 9076626829067826954262) (lf 8523603999) (lf 8523603999)) (lf 3522845)) (node (node (lf 12013723795) (lf 9371846796239801221150) (lf 12013723795) (lf 12013723795)) (node (lf 1646665) (lf 1130537656955863062) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 936849883469054008) (lf 6912794663) (lf 6912794663)) (lf 3277145)) (node (node (lf 1400995) (lf 900818886352863278) (lf 1400995) (lf 1400995)) (node (lf 5436399631) (lf 882780299661443080) (lf 5436399631) (lf 5436399631)) (lf 7986913395) (lf 918841536971112478)) (node (node (lf 9002857885867424759956) (lf 1144050656874577972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 7231871352502177021966) (lf 118211661586583) (lf 118211661586583)) (lf 136905708437688) (lf 918834384642531382))) (node (node (node (lf 1122313) (lf 1144031964036055126) (lf 1122313) (lf 1122313)) (node (lf 8523341855) (lf 1130494775062216712) (lf 8523341855) (lf 8523341855)) (node (lf 15101305041) (lf 8560226081394077073430) (lf 15101305041) (lf 15101305041)) (lf 3375405)) (node (node (lf 10256777044238822162438) (lf 117653515911212) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57729259970569) (lf 1130512370469748792) (lf 57729259970569) (lf 57729259970569)) (node (lf 197919140266056) (lf 114362363281476) (lf 197919140266056) (lf 197919140266056)) (lf 3309923)) (node (node (lf 1515687) (lf 123151745286190) (lf 1515687) (lf 1515687)) (node (lf 6510223437) (lf 6051171644292049518604) (lf 6510223437) (lf 6510223437)) (lf 139104933028069) (lf 10939269164)) (node (node (lf 7010591510958326464662) (lf 918844280247222336) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 9076689875064563744782) (lf 778333) (lf 778333)) (lf 139104664527037) (lf 116553870237760)))) (node (node (node (node (lf 1335431) (lf 954873077803057219) (lf 1335431) (lf 1335431)) (node (lf 499755) (lf 1144037459110920256) (lf 499755) (lf 499755)) (node (lf 1810525) (lf 891794095985967124) (lf 1810525) (lf 1810525)) (lf 3285391)) (node (node (lf 630797) (lf 963857187447603230) (lf 630797) (lf 630797)) (node (lf 97926681115943860034904130) (lf 1130538755796418572) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 7674737337554715590692) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440961)) (node (node (lf 1515657) (lf 123151745286188) (lf 1515657) (lf 1515657)) (node (lf 15772262603) (lf 16845946950) (lf 15772262603) (lf 15772262603)) (node (lf 68726792429613) (lf 1044949469739286608) (lf 68726792429613) (lf 68726792429613)) (lf 3219847)) (node (node (lf 61026049777679) (lf 1135024762163740718) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972254741) (lf 107761535320076) (lf 48933972254741) (lf 48933972254741)) (lf 69826975031351) (lf 4496818222))) (node (node (node (lf 4630683653) (lf 1008918479804039244) (lf 4630683653) (lf 4630683653)) (node (lf 1466523) (lf 1144050658216755272) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 7674593214670058078230) (lf 16980353229) (lf 16980353229)) (lf 3358987)) (node (node (lf 10604372106) (lf 1116991674238009374) (lf 10604372106) (lf 10604372106)) (node (lf 1630279) (lf 1130538756333289492) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 108862791794726) (lf 15906676901) (lf 15906676901)) (lf 3457357)) (node (node (lf 12819095695) (lf 1008922871206674476) (lf 12819095695) (lf 12819095695)) (node (lf 114912724033677) (lf 7674476113383164837896) (lf 114912724033677) (lf 114912724033677)) (lf 17114718443) (lf 89620801241118)) (node (node (lf 29140480991253) (lf 7896107282434980642868) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 7674521152677973508110) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140204310192311) (lf 954862082686738484))) (node (node (node (lf 4764852231) (lf 1135023665269669972) (lf 4764852231) (lf 4764852231)) (node (lf 16980091061) (lf 1117015867252277334) (lf 16980091061) (lf 16980091061)) (node (lf 17114587351) (lf 8560172038198548529174) (lf 17114587351) (lf 17114587351)) (lf 3473695)) (node (node (lf 3556941829) (lf 1117009266424315934) (lf 3556941829) (lf 3556941829)) (node (lf 40136939708425) (lf 1130504672680280102) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257831) (lf 1107986671322464312) (lf 15638257831) (lf 15638257831)) (lf 3473755)) (node (node (lf 10773348927598900822020) (lf 1135006070465789998) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449665551) (lf 891787498916200456) (lf 7449665551) (lf 7449665551)) (lf 16577880243) (lf 963857187447791646)) (node (node (lf 31339772796967) (lf 1008906378532094006) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 8560036925811680657422) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2056315) (lf 1008906383028650038))) (node (node (node (lf 13490004103) (lf 136354475016259) (lf 13490004103) (lf 13490004103)) (node (lf 1441187619047702584) (lf 137997836812296) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 9076734915458884042774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408175)) (node (node (lf 12282224791) (lf 139646432821292) (lf 12282224791) (lf 12282224791)) (node (lf 57730333745161) (lf 1130538758749208632) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016101) (lf 13154058308) (lf 16712016101) (lf 16712016101)) (lf 3260777)) (node (node (lf 15637733513) (lf 918844280247222318) (lf 15637733513) (lf 15637733513)) (node (lf 15101206733) (lf 639588118806249484) (lf 15101206733) (lf 15101206733)) (lf 136905641205941) (lf 116559171977260)) (node (node (lf 9076653869361651826838) (lf 136352864206912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765696389844770111562) (lf 114358739402766) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 1139548160517701820) (lf 117660831105088))))) (node (node (node (node (node (lf 155653) (lf 16644333632) (lf 155653) (lf 155653)) (node (lf 171528109367350) (lf 1008918473160097856) (lf 171528109367350) (lf 171528109367350)) (node (lf 1810587) (lf 7674521155976508391444) (lf 1810587) (lf 1810587)) (lf 14093884496544365527102)) (node (node (lf 1006739467) (lf 1144037459110920259) (lf 1006739467) (lf 1006739467)) (node (lf 175926223011896) (lf 10402988040) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876131) (lf 9076897045045469675542) (lf 1876131) (lf 1876131)) (lf 3424565)) (node (node (lf 118208171532423) (lf 963869282075574316) (lf 118208171532423) (lf 118208171532423)) (node (lf 128107132035271) (lf 138001863344196) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908937) (lf 8560226107782356140102) (lf 1908937) (lf 1908937)) (lf 3244397)) (node (node (lf 1908921) (lf 1144024264971190318) (lf 1908921) (lf 1908921)) (node (lf 7718232147) (lf 7231790286609372577804) (lf 7718232147) (lf 7718232147)) (lf 9298276040563618513108) (lf 123151745310764))) (node (node (node (lf 1335443) (lf 1008916280780783688) (lf 1335443) (lf 1335443)) (node (lf 11585104751533025017898) (lf 9298077857433082495048) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 6241820749) (lf 6789140491931134230550) (lf 6241820749) (lf 6241820749)) (lf 3416479)) (node (node (lf 112159649513604) (lf 900806791724908574) (lf 112159649513604) (lf 112159649513604)) (node (lf 125907840344261) (lf 1130494775464869902) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 9076689887159191650340) (lf 7047258149) (lf 7047258149)) (lf 3195205)) (node (node (lf 156134677839884) (lf 1008916274136809516) (lf 156134677839884) (lf 156134677839884)) (node (lf 59928820162629) (lf 2056280) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 127557308317776) (lf 139104127639757) (lf 139104127639757)) (lf 3473789)) (node (node (lf 3691421747) (lf 138555109113902) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 8560226075896518934540) (lf 134704470319301) (lf 134704470319301)) (lf 140204444672231) (lf 123156241842222))) (node (node (node (lf 13221601413) (lf 1144026466477916236) (lf 13221601413) (lf 13221601413)) (node (lf 1548349) (lf 9371909871923351961676) (lf 1548349) (lf 1548349)) (node (lf 8523620447) (lf 9002758787979561713686) (lf 8523620447) (lf 8523620447)) (lf 3522835)) (node (node (lf 5435924489) (lf 954849988058808350) (lf 5435924489) (lf 5435924489)) (node (lf 127008023060679) (lf 1130511268676403222) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 8560172056890246201400) (lf 7449944167) (lf 7449944167)) (lf 3539279)) (node (node (lf 1335331) (lf 136354475016236) (lf 1335331) (lf 1335331)) (node (lf 8117504253868195217548) (lf 7305586267904576503816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1958121) (lf 86865915412510)) (node (node (lf 93091568025198314593337380) (lf 1117004869854134324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426915254295) (lf 6789140487533087719438) (lf 65426915254295) (lf 65426915254295)) (lf 9150697582724241866934) (lf 1008913530995081268))) (node (node (node (lf 13355786375) (lf 1008923970718318659) (lf 13355786375) (lf 13355786375)) (node (lf 4362592287) (lf 1135043460572610656) (lf 4362592287) (lf 4362592287)) (node (lf 53332555800657) (lf 891795195497594902) (lf 53332555800657) (lf 53332555800657)) (lf 3260709)) (node (node (lf 14295408773) (lf 1117015863494180894) (lf 14295408773) (lf 14295408773)) (node (lf 48933166964745) (lf 1130531060959739942) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 7674737355146901635140) (lf 16577781927) (lf 16577781927)) (lf 3473761)) (node (node (lf 30239724199943) (lf 963870381587218478) (lf 30239724199943) (lf 30239724199943)) (node (lf 1712209) (lf 9076734907762302648328) (lf 1712209) (lf 1712209)) (lf 68727329169461) (lf 1134993975838007326)) (node (node (lf 65424633159703) (lf 7822338321638029361206) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 8560172033800502018062) (lf 53332287348821) (lf 53332287348821)) (lf 2089211) (lf 1144014371850010678)))) (node (node (node (node (lf 1106053) (lf 138551552344128) (lf 1106053) (lf 1106053)) (node (lf 16711622839) (lf 1008922871206674496) (lf 16711622839) (lf 16711622839)) (node (lf 1826971) (lf 7674593213570546450452) (lf 1826971) (lf 1826971)) (lf 1148555360443547838)) (node (node (lf 11476787339) (lf 139654620758083) (lf 11476787339) (lf 11476787339)) (node (lf 680003) (lf 1130494775330652172) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 7305739405685070168100) (lf 1892515) (lf 1892515)) (lf 3277113)) (node (node (lf 10134659209) (lf 1144013269854748716) (lf 10134659209) (lf 10134659209)) (node (lf 128106595131529) (lf 13154607172) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 1044943972181147718) (lf 7315742795) (lf 7315742795)) (lf 3424627)) (node (node (lf 15771984011) (lf 1135019264605519918) (lf 15771984011) (lf 15771984011)) (node (lf 16309215443) (lf 8781316788803793485836) (lf 16309215443) (lf 16309215443)) (lf 9298262528114529304756) (lf 139646432804899))) (node (node (node (lf 872488965) (lf 1135017070347386952) (lf 872488965) (lf 872488965)) (node (lf 1548443) (lf 1117010368754532424) (lf 1548443) (lf 1548443)) (node (lf 761933) (lf 738672808166719510) (lf 761933) (lf 761933)) (lf 3547567)) (node (node (lf 3154370575) (lf 1134993975837835294) (lf 3154370575) (lf 3154370575)) (node (lf 125908377247941) (lf 10403037198) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564517) (lf 1107975676206186532) (lf 7852564517) (lf 7852564517)) (lf 3211591)) (node (node (lf 1302559) (lf 954875276826345516) (lf 1302559) (lf 1302559)) (node (lf 100344827939109294114947084) (lf 1130537662727225452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 15570108504) (lf 139104127590605) (lf 139104127590605)) (lf 3383707)) (node (node (lf 12148170899) (lf 7822239241346715402292) (lf 12148170899) (lf 12148170899)) (node (lf 134705007206549) (lf 9395961868) (lf 134705007206549) (lf 134705007206549)) (lf 136905775440055) (lf 138546787147822))) (node (node (node (lf 7231862348606289805445) (lf 963886881576763476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8389140541) (lf 9372081008709192351820) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 7674674279463350894614) (lf 6376054815) (lf 6376054815)) (lf 3440925)) (node (node (lf 149538950184968) (lf 7527172388865490616350) (lf 149538950184968) (lf 149538950184968)) (node (lf 1035937878814244998) (lf 137998776336406) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 8560181064089500958776) (lf 7449927719) (lf 7449927719)) (lf 3408215)) (node (node (lf 417827) (lf 1144052852273938476) (lf 417827) (lf 417827)) (node (lf 8707854109071898083468) (lf 101164197019656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1941713) (lf 900827138461597726)) (node (node (lf 134702322458773) (lf 9298167918430513791028) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151126) (lf 8560027918612425900046) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 136905775554745) (lf 1144013269854871604))) (node (node (node (lf 11208417415) (lf 136353804738646) (lf 11208417415) (lf 11208417415)) (node (lf 8523341879) (lf 1130481580922486792) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 9002902903167637831702) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260711)) (node (node (lf 47830836371463) (lf 98959536537644) (lf 47830836371463) (lf 47830836371463)) (node (lf 44535120437257) (lf 1130538757541249062) (lf 44535120437257) (lf 44535120437257)) (node (lf 197919140266084) (lf 936856480538820676) (lf 197919140266084) (lf 197919140266084)) (lf 3162467)) (node (node (lf 1035927981061849222) (lf 109955995140142) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 663625) (lf 127552476479496) (lf 663625) (lf 663625)) (lf 136905641320629) (lf 13086605356)) (node (node (lf 135801968418983) (lf 1117015865104793654) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549287205854937160) (lf 8560181040999756775438) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 14020088513050675216444) (lf 112155286855744)))) (node (node (node (node (lf 1597573) (lf 918844286085726280) (lf 1597573) (lf 1597573)) (node (lf 2039993) (lf 1144031961552699456) (lf 2039993) (lf 2039993)) (node (lf 2056395) (lf 8560172037099036901396) (lf 2056395) (lf 2056395)) (lf 3187075)) (node (node (lf 106507) (lf 1144052856904466556) (lf 106507) (lf 106507)) (node (lf 1728707) (lf 137998105247756) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 7305793448880598712356) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 12416376969) (lf 112155286831148) (lf 12416376969) (lf 12416376969)) (node (lf 1044949476249747592) (lf 1130531063107223622) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943787) (lf 127556637229126) (lf 16040943787) (lf 16040943787)) (lf 3277175)) (node (node (lf 11068532857727317475340) (lf 1144030862041055278) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 46734814781461) (lf 7305793435686459179020) (lf 46734814781461) (lf 46734814781461)) (lf 69826975260727) (lf 100066497314862))) (node (node (node (lf 1409392645) (lf 963882483530252364) (lf 1409392645) (lf 1409392645)) (node (lf 1564827) (lf 9298167929425630068808) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 9076536757075279380502) (lf 16980386013) (lf 16980386013)) (lf 3260681)) (node (node (lf 86871016292486) (lf 7527082316872943042590) (lf 86871016292486) (lf 86871016292486)) (node (lf 8412634141899923931268) (lf 1130517865612050452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 7674737338654227218470) (lf 15638241477) (lf 15638241477)) (lf 3457353)) (node (node (lf 1288081174635470862) (lf 1135019264605519916) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 112713566560397) (lf 16846323828) (lf 112713566560397) (lf 112713566560397)) (lf 7449960495) (lf 3539327)) (node (node (lf 8929043885775664726162) (lf 136351521964084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364884) (lf 7305577264003856629774) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 135805995245751) (lf 98966985769012))) (node (node (node (lf 2617319431) (lf 136353670258772) (lf 2617319431) (lf 2617319431)) (node (lf 499757) (lf 9371954912317672259668) (lf 499757) (lf 499757)) (node (lf 15101321431) (lf 101165136543766) (lf 15101321431) (lf 15101321431)) (lf 3359007)) (node (node (lf 7748434236364146507923) (lf 7896125284738862252062) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 44535120453701) (lf 1130538756467507222) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 8560226100085774745656) (lf 16040927463) (lf 16040927463)) (lf 3359067)) (node (node (lf 1466531) (lf 954862082686615598) (lf 1466531) (lf 1466531)) (node (lf 7449747471) (lf 8560172030501967134728) (lf 7449747471) (lf 7449747471)) (lf 111830139851395719213236274) (lf 954852741804097566)) (node (node (lf 9002839869819446395028) (lf 900819985864589366) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 7305658328797149446158) (lf 135804653068487) (lf 135804653068487)) (lf 1121531563521933496) (lf 954863187500105782))) (node (node (node (lf 4899020807) (lf 1144031961552699459) (lf 4899020807) (lf 4899020807)) (node (lf 12819292319) (lf 1130504670667014152) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095056) (lf 8707800033984021921814) (lf 123709958095056) (lf 123709958095056)) (lf 3391789)) (node (node (lf 10671546515) (lf 123151745138732) (lf 10671546515) (lf 10671546515)) (node (lf 57730333810761) (lf 138001058037816) (lf 57730333810761) (lf 57730333810761)) (node (lf 197919140249672) (lf 1044942872669519940) (lf 197919140249672) (lf 197919140249672)) (lf 3342691)) (node (node (lf 1368201) (lf 16643522606) (lf 1368201) (lf 1368201)) (node (lf 6510223433) (lf 6789041407241773760524) (lf 6510223433) (lf 6510223433)) (lf 139104933028053) (lf 13086752812)) (node (node (lf 9076653869361651925158) (lf 954873077803057216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761931) (lf 936826793724870670) (lf 761931) (lf 761931)) (lf 1139548161054703836) (lf 116561319460928)))) (node (node (node (node (lf 1597575) (lf 954873085252239432) (lf 1597575) (lf 1597575)) (node (lf 1007677) (lf 138555109113920) (lf 1007677) (lf 1007677)) (node (lf 6510321749) (lf 8560181044298291658772) (lf 6510321749) (lf 6510321749)) (lf 3293443)) (node (node (lf 5167751181) (lf 1008893184392396830) (lf 5167751181) (lf 5167751181)) (node (lf 97926090784102505085681668) (lf 10403020812) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 891802892078989348) (lf 1876069) (lf 1876069)) (lf 3473729)) (node (node (lf 101165137297544) (lf 16643522604) (lf 101165137297544) (lf 101165137297544)) (node (lf 13758980235) (lf 16846028880) (lf 13758980235) (lf 13758980235)) (node (lf 68726792233005) (lf 1098992666073038928) (lf 68726792233005) (lf 68726792233005)) (lf 3375485)) (node (node (lf 11142112669538808283150) (lf 1144031961552699438) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327403610133) (lf 7674737324360576057356) (lf 64327403610133) (lf 64327403610133)) (lf 13798700558169410289718) (lf 13086752814))) (node (node (node (lf 4630814725) (lf 136353132675139) (lf 4630814725) (lf 4630814725)) (node (lf 2056371) (lf 9372081006510169096264) (lf 2056371) (lf 2056371)) (node (lf 1135030266232471756) (lf 747680007421476886) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3375377)) (node (node (lf 10604372102) (lf 7379517371482252951582) (lf 10604372102) (lf 10604372102)) (node (lf 5839069255) (lf 16845537300) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 936839987864404006) (lf 16443547845) (lf 16443547845)) (lf 3539277)) (node (node (lf 14966579343) (lf 1144030862041055276) (lf 14966579343) (lf 14966579343)) (node (lf 130306960629957) (lf 630578720528236552) (lf 130306960629957) (lf 130306960629957)) (lf 17114718439) (lf 86865915265054)) (node (node (lf 31339638464533) (lf 8265042163909842763828) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 8559964868217642598414) (lf 1761367) (lf 1761367)) (lf 135805189939383) (lf 963869287243235380))) (node (node (node (lf 2617434119) (lf 1135023662652096579) (lf 2617434119) (lf 2617434119)) (node (lf 16912982196) (lf 9298167937122211463254) (lf 16912982196) (lf 16912982196)) (node (lf 14967038111) (lf 8781532967083465801750) (lf 14967038111) (lf 14967038111)) (lf 3490079)) (node (node (lf 5704687637) (lf 8265105202209998159902) (lf 5704687637) (lf 5704687637)) (node (lf 48933703852103) (lf 1130511269750145062) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577847527) (lf 12348751928) (lf 16577847527) (lf 16577847527)) (lf 3539291)) (node (node (lf 12148056197) (lf 1144013269854748718) (lf 12148056197) (lf 12148056197)) (node (lf 12322848423588385046542) (lf 8560181037701221892104) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 9224480056519836713138) (lf 1008893184392585246)) (node (node (lf 34638441930775) (lf 1144014369366474806) (lf 34638441930775) (lf 34638441930775)) (node (lf 999917328870719638) (lf 8781397854696597929998) (lf 999917328870719638) (lf 999917328870719638)) (lf 1024123) (lf 1008906378532118582))) (node (node (node (lf 1122437) (lf 136354475827296) (lf 1122437) (lf 1122437)) (node (lf 1441187619047702584) (lf 1130531058946473992) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 114359276273686) (lf 1892581) (lf 1892581)) (lf 3457327)) (node (node (lf 14429708439) (lf 819754091852234796) (lf 14429708439) (lf 14429708439)) (node (lf 99135164195684672269221896) (lf 12349300792) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241481) (lf 9003056050843736145988) (lf 15638241481) (lf 15638241481)) (lf 3309929)) (node (node (lf 1515685) (lf 954873077803057198) (lf 1515685) (lf 1515685)) (node (lf 15101206729) (lf 8559928838321111941132) (lf 15101206729) (lf 15101206729)) (lf 136905641074869) (lf 116553870237740)) (node (node (lf 9076653868811560468630) (lf 1135017065582231616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827037) (lf 1044913185855569934) (lf 1827037) (lf 1827037)) (lf 9335178535360133824700) (lf 123151745286179))))) (node (node (node (node (node (lf 286727) (lf 16644595776) (lf 286727) (lf 286727)) (node (lf 12416639157) (lf 136353132675136) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 8559964871516177481748) (lf 1827027) (lf 1827027)) (lf 115457101795695841518534718)) (node (node (lf 5033271307) (lf 138555109433468) (lf 5033271307) (lf 5033271307)) (node (lf 565315) (lf 9127813128) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 7305658340891777351716) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 118209782210711) (lf 1008905279020367916) (lf 118209782210711) (lf 118209782210711)) (node (lf 128106595147913) (lf 1130531062973005892) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712016073) (lf 8781587036667273412678) (lf 16712016073) (lf 16712016073)) (lf 3260781)) (node (node (lf 1908873) (lf 963882476215304238) (lf 1908873) (lf 1908873)) (node (lf 14430150867) (lf 666609716570521612) (lf 14430150867) (lf 14430150867)) (lf 9298276040563618513076) (lf 123158389325868))) (node (node (node (lf 1597587) (lf 136352864952392) (lf 1597587) (lf 1597587)) (node (lf 1564861) (lf 7896161336625625464904) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 7231862349700968775702) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 13691363466) (lf 963857187447619614) (lf 13691363466) (lf 13691363466)) (node (lf 112713432342661) (lf 1130511268139532302) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 108862657576996) (lf 7852630117) (lf 7852630117)) (lf 3293509)) (node (node (lf 156136825651220) (lf 136352864206892) (lf 156136825651220) (lf 156136825651220)) (node (lf 44535388872717) (lf 1130537662458789992) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 135253889826896) (lf 16980484325) (lf 16980484325)) (lf 3506557)) (node (node (lf 3691405331) (lf 1144052852273938478) (lf 3691405331) (lf 3691405331)) (node (lf 117112149942421) (lf 9076734909961325903884) (lf 117112149942421) (lf 117112149942421)) (lf 140204444672215) (lf 123151745310766))) (node (node (node (lf 11074183301) (lf 1144026463994478659) (lf 11074183301) (lf 11074183301)) (node (lf 4362575925) (lf 1117015866581188684) (lf 4362575925) (lf 4362575925)) (node (lf 6510338079) (lf 91269531746326) (lf 6510338079) (lf 6510338079)) (lf 3277079)) (node (node (lf 149534520999944) (lf 963857187447767070) (lf 149534520999944) (lf 149534520999944)) (node (lf 118210990497927) (lf 1130512368188047382) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 107764488110136) (lf 7986815079) (lf 7986815079)) (lf 3424597)) (node (node (lf 303139) (lf 1135030259721961516) (lf 303139) (lf 303139)) (node (lf 8707800064226900869260) (lf 7674521149379438624776) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1958097) (lf 107212987432990)) (node (node (lf 93091568025198314593337364) (lf 8265096207105371308084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 7231862345302922264590) (lf 65426780905495) (lf 65426780905495)) (lf 9372063017957162926262) (lf 136351522775092))) (node (node (node (lf 10134610055) (lf 1008923977362178134) (lf 10134610055) (lf 10134610055)) (node (lf 8523358271) (lf 1144050659827368032) (lf 8523358271) (lf 8523358271)) (node (lf 12986944728738600517712) (lf 8560181045397803286550) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309861)) (node (node (lf 14295670933) (lf 9298167906335885885470) (lf 14295670933) (lf 14295670933)) (node (lf 57729259986953) (lf 1130533259983028262) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 891820484265033796) (lf 15503777959) (lf 15503777959)) (lf 3490145)) (node (node (lf 10847144907794593103878) (lf 1008906378532012078) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448841) (lf 114358336749576) (lf 5436448841) (lf 5436448841)) (lf 13724904574675183108148) (lf 1144003926154002462)) (node (node (lf 93696104730989123407855638) (lf 8265060179407863906358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 107761669537806) (lf 48934106603593) (lf 48934106603593)) (lf 2056435) (lf 109955995164736)))) (node (node (node (node (lf 1138821) (lf 139648916504640) (lf 1138821) (lf 1138821)) (node (lf 16711622839) (lf 136353669611584) (lf 16711622839) (lf 16711622839)) (node (lf 1728715) (lf 101165002326036) (lf 1728715) (lf 1728715)) (lf 1148555359906676926)) (node (node (lf 13624270987) (lf 139654621323390) (lf 13624270987) (lf 13624270987)) (node (lf 1614019) (lf 891797947766325260) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 828752497295687716) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 12416376981) (lf 918834384642424876) (lf 12416376981) (lf 12416376981)) (node (lf 1044949476249747652) (lf 13154345028) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040960235) (lf 1098987168514900038) (lf 16040960235) (lf 16040960235)) (lf 3277173)) (node (node (lf 128654337392778) (lf 1144026463994478638) (lf 128654337392778) (lf 128654337392778)) (node (lf 14430134419) (lf 7305649320498383061004) (lf 14430134419) (lf 14430134419)) (lf 9298276040562678857908) (lf 139648916504620))) (node (node (node (lf 1409359877) (lf 954875276826345539) (lf 1409359877) (lf 1409359877)) (node (lf 2056381) (lf 9298122893429356281928) (lf 2056381) (lf 2056381)) (node (lf 1024093) (lf 8560027923010472411158) (lf 1024093) (lf 1024093)) (lf 3383707)) (node (node (lf 253967) (lf 1144001175226794014) (lf 253967) (lf 253967)) (node (lf 117111747289221) (lf 16845488142) (lf 117111747289221) (lf 117111747289221)) (node (lf 6778560549) (lf 127554355527716) (lf 6778560549) (lf 6778560549)) (lf 3260743)) (node (node (lf 1288063580368977934) (lf 963882476215304236) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 100344827939107644646129676) (lf 16846258284) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413930598604) (lf 1108019656671527000) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3408255)) (node (node (lf 16308936883) (lf 8264961099116549947444) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 127552744914956) (lf 134704470204565) (lf 134704470204565)) (lf 136905775308983) (lf 139648916504622))) (node (node (node (lf 1105927) (lf 1008922875703066708) (lf 1105927) (lf 1105927)) (node (lf 4094074925) (lf 8265105231896812109908) (lf 4094074925) (lf 4094074925)) (node (lf 1040479) (lf 828744800714293270) (lf 1040479) (lf 1040479)) (lf 3473693)) (node (node (lf 1543675923) (lf 1117002669354450974) (lf 1543675923) (lf 1543675923)) (node (lf 8486466154191170060422) (lf 1130531059885998102) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 9076689898154307928120) (lf 7986798663) (lf 7986798663)) (lf 3424599)) (node (node (lf 1351843) (lf 819754091852234798) (lf 1351843) (lf 1351843)) (node (lf 7449747531) (lf 7305793433487435923464) (lf 7449747531) (lf 7449747531)) (lf 1908945) (lf 918823944785068062)) (node (node (lf 6936804533563976614036) (lf 9371954894725486215220) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 8781388847497343172622) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905775456441) (lf 100066497396790))) (node (node (node (lf 13355901063) (lf 1135024764781297750) (lf 13355901063) (lf 13355901063)) (node (lf 4228243487) (lf 1130484879457419272) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401323098192) (lf 108861718052886) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3309863)) (node (node (lf 47832447049751) (lf 4295344172) (lf 47832447049751) (lf 47832447049751)) (node (lf 57730333745221) (lf 16845684774) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621353597059760200) (lf 8560226106682844512324) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3195235)) (node (node (lf 1368229) (lf 112155286831150) (lf 1368229) (lf 1368229)) (node (lf 794705) (lf 5460875833932270125068) (lf 794705) (lf 794705)) (lf 139104664576213) (lf 98966985670700)) (node (node (lf 135801968418967) (lf 9298167919530025418806) (lf 135801968418967) (lf 135801968418967)) (node (lf 1549291054346977352) (lf 8707754993589701623822) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 14020088513050138345532) (lf 112163272884288)))) (node (node (node (node (lf 1138823) (lf 918844280247222339) (lf 1138823) (lf 1138823)) (node (lf 516157) (lf 136354475016256) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 107762072190996) (lf 1663131) (lf 1663131)) (lf 3195139)) (node (node (lf 106501) (lf 900806791724892190) (lf 106501) (lf 106501)) (node (lf 1613893) (lf 1044920335097200652) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 882795692824231972) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 1220745) (lf 116553870213164) (lf 1220745) (lf 1220745)) (node (lf 1044949476249731208) (lf 13288824902) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 9076897071433748742214) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251)) (node (node (lf 11068532865973856059404) (lf 1008923970718318638) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51133264076869) (lf 7674728317161321299980) (lf 51133264076869) (lf 51133264076869)) (lf 69826975162455) (lf 100060054863918))) (node (node (node (lf 4630618117) (lf 1008918477656555596) (lf 4630618117) (lf 4630618117)) (node (lf 2056383) (lf 9371954905720602493000) (lf 2056383) (lf 2056383)) (node (lf 14832804045) (lf 7231871356900223533078) (lf 14832804045) (lf 14832804045)) (lf 3293449)) (node (node (lf 86871016292486) (lf 7822230222052832739358) (lf 86871016292486) (lf 86871016292486)) (node (lf 8412670170696942895236) (lf 137998642118676) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 891803991590617126) (lf 16443613413) (lf 16443613413)) (lf 3375437)) (node (node (lf 10551960982613777367054) (lf 1144026463994478636) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 121510062301381) (lf 16846340214) (lf 121510062301381) (lf 121510062301381)) (lf 8523735143) (lf 16644333635)) (node (node (lf 1482805) (lf 1135006070465888308) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 6051207674188580175886) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204310323415) (lf 918833285130903604))) (node (node (node (lf 4764803079) (lf 136353669611587) (lf 4764803079) (lf 4764803079)) (node (lf 8389107757) (lf 1135043459767304276) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 7305793441184017317910) (lf 17114603743) (lf 17114603743)) (lf 3408159)) (node (node (lf 1220629) (lf 1117004868377739294) (lf 1220629) (lf 1220629)) (node (lf 48933166964805) (lf 16845553686) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 114361557975096) (lf 16577798375) (lf 16577798375)) (lf 3391835)) (node (node (lf 1351717) (lf 1008905279020367918) (lf 1351717) (lf 1351717)) (node (lf 7449698375) (lf 107761266884616) (lf 7449698375) (lf 7449698375)) (lf 16577896691) (lf 954849988058832926)) (node (node (lf 9002857885867424645268) (lf 918834384642506806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609976533143) (lf 7674593210272011567118) (lf 122609976533143) (lf 122609976533143)) (lf 136905708339384) (lf 954863182198366262))) (node (node (node (lf 1188989884648439812) (lf 1144031966183538774) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 17114325175) (lf 1130511267736879112) (lf 17114325175) (lf 17114325175)) (node (lf 843877) (lf 8781587010278994346006) (lf 843877) (lf 843877)) (lf 3457325)) (node (node (lf 12282159251) (lf 16643375148) (lf 12282159251) (lf 12282159251)) (node (lf 48933703852041) (lf 1130531062167699512) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712016103) (lf 1071964470836396100) (lf 16712016103) (lf 16712016103)) (lf 3178857)) (node (node (lf 1908903) (lf 138546787123246) (lf 1908903) (lf 1908903)) (node (lf 123709085556937) (lf 7231763265011608305676) (lf 123709085556937) (lf 123709085556937)) (lf 139104933028021) (lf 109964249595948)) (node (node (lf 9076653869361651925142) (lf 963880277192015936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007709) (lf 8560226076996030562318) (lf 1007709) (lf 1007709)) (lf 1139548161054703804) (lf 117658683621440)))) (node (node (node (node (lf 1204363) (lf 963880277192015907) (lf 1204363) (lf 1204363)) (node (lf 516139) (lf 139654620758080) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 108861583835156) (lf 6510321741) (lf 6510321741)) (lf 3318163)) (node (node (lf 5167751181) (lf 136350045405214) (lf 5167751181) (lf 5167751181)) (node (lf 97926681079912863791333380) (lf 1130484879860072462) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 8560181053094384680996) (lf 7315726437) (lf 7315726437)) (lf 3506497)) (node (node (lf 1302683) (lf 138546787123244) (lf 1302683) (lf 1302683)) (node (lf 15772246155) (lf 138004279394392) (lf 15772246155) (lf 15772246155)) (node (lf 13429720636300764741676) (lf 1107999865461997648) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3391869)) (node (node (lf 11142328850567594852366) (lf 136354475016238) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 891789697939456012) (lf 64327135043605) (lf 64327135043605)) (lf 140204444672243) (lf 112161125400622))) (node (node (node (lf 13221568645) (lf 136353133649996) (lf 13221568645) (lf 13221568645)) (node (lf 1400987) (lf 8265096220299510841420) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 8560036930209727168534) (lf 1826911) (lf 1826911)) (lf 3408145)) (node (node (lf 86871016292486) (lf 7822239229252087496734) (lf 86871016292486) (lf 86871016292486)) (node (lf 6912925767) (lf 747682760361295894) (lf 6912925767) (lf 6912925767)) (node (lf 16443547813) (lf 1044926379995103270) (lf 16443547813) (lf 16443547813)) (lf 3359055)) (node (node (lf 8191210140077751713934) (lf 1008923970718318636) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 121509793800333) (lf 7674485120582419595272) (lf 121509793800333) (lf 121509793800333)) (lf 139654017663206) (lf 810737553727979550)) (node (node (lf 64325255864357) (lf 1117002670830846004) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587159) (lf 8707538820807587446798) (lf 48934106587159) (lf 48934106587159)) (lf 9372063017957968363734) (lf 963869282075697204))) (node (node (node (lf 4764917767) (lf 1144030864524427348) (lf 4764917767) (lf 4764917767)) (node (lf 1564735) (lf 9371954913417183887446) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 9002893895968383074326) (lf 17114587295) (lf 17114587295)) (lf 3522847)) (node (node (lf 12147925139) (lf 1117010365935960094) (lf 12147925139) (lf 12147925139)) (node (lf 57729796874311) (lf 1130512369261789222) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 129754720993336) (lf 16040911047) (lf 16040911047)) (lf 3318163)) (node (node (lf 15369412773) (lf 100059853537326) (lf 15369412773) (lf 15369412773)) (node (lf 12322920488879407054862) (lf 108860778528776) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 2007157) (lf 136350381883422)) (node (node (lf 31339772698647) (lf 7896107283534492270646) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 7674674275065304383502) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1040507) (lf 136351656992822))) (node (node (node (lf 13490004101) (lf 1135030259721961539) (lf 13490004101) (lf 13490004101)) (node (lf 1441187619047702584) (lf 1130534357481406472) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 1044917583902081046) (lf 1925349) (lf 1925349)) (lf 3506479)) (node (node (lf 14429642887) (lf 98960341893164) (lf 14429642887) (lf 14429642887)) (node (lf 114912455614661) (lf 16845832248) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908965) (lf 127556503011396) (lf 1908965) (lf 1908965)) (lf 3342697)) (node (node (lf 1351817) (lf 1008916274136809518) (lf 1351817) (lf 1351817)) (node (lf 123159329734856) (lf 78074720927756) (lf 123159329734856) (lf 123159329734856)) (lf 139104664461525) (lf 116561319460908)) (node (node (lf 1515577) (lf 1144024264971190336) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 134149948997646) (lf 1810643) (lf 1810643)) (lf 2089087) (lf 123156241842240))))) (node (node (node (node (node (lf 548871) (lf 138549404860480) (lf 548871) (lf 548871)) (node (lf 136901614297269) (lf 1135019264605519936) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827019) (lf 6789140490831622602772) (lf 1827019) (lf 1827019)) (lf 1148555360443678942)) (node (node (lf 9814001136676590682123) (lf 138555109695612) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 581699) (lf 16845438984) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 91270471270436) (lf 1990887) (lf 1990887)) (lf 3178809)) (node (node (lf 7896026205551422750854) (lf 136351521865772) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 128107132035269) (lf 1130534361507938372) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 9076734941847163109446) (lf 1925227) (lf 1925227)) (lf 3285391)) (node (node (lf 1044936279761125512) (lf 1008918473160097838) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 16309199059) (lf 8559955859918876213260) (lf 16309199059) (lf 16309199059)) (lf 9298276040563618382004) (lf 16644333612))) (node (node (node (lf 7158066364012550996100) (lf 136352864206915) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1548467) (lf 1117009269242888264) (lf 1548467) (lf 1548467)) (node (lf 761941) (lf 7305649325995941199894) (lf 761941) (lf 761941)) (lf 3482023)) (node (node (lf 13691363460) (lf 1008893184392413214) (lf 13691363460) (lf 13691363460)) (node (lf 125908377215173) (lf 891790799799894030) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 114360215797796) (lf 7315693637) (lf 7315693637)) (lf 3342661)) (node (node (lf 156136825651212) (lf 1135017065582231596) (lf 156136825651212) (lf 156136825651212)) (node (lf 59928551661581) (lf 1130538761970434152) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 1099005860212703320) (lf 15906676941) (lf 15906676941)) (lf 3539325)) (node (node (lf 7717969971) (lf 819754092523339828) (lf 7717969971) (lf 7717969971)) (node (lf 134705007206597) (lf 114358605185036) (lf 134705007206597) (lf 134705007206597)) (lf 140204444672183) (lf 123158389325870))) (node (node (node (lf 13221666949) (lf 1144026468625399884) (lf 13221666949) (lf 13221666949)) (node (lf 4362575917) (lf 9298167931624653324364) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 7231952421693516349462) (lf 778327) (lf 778327)) (lf 3375389)) (node (node (lf 1225023080049508360) (lf 136350045569054) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1035945575462789314) (lf 936833944711200790) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 7674737348549831868472) (lf 7047274567) (lf 7047274567)) (lf 3539285)) (node (node (lf 319523) (lf 1144037459110920236) (lf 319523) (lf 319523)) (node (lf 8707854109071898132620) (lf 7305658325498614562824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906709713) (lf 900809546275553310)) (node (node (lf 134702859460773) (lf 8265105214304626065460) (lf 134702859460773) (lf 134702859460773)) (node (lf 103367511432038939215151174) (lf 7305649321597894688782) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9372058511608756486326) (lf 1135006073083625524))) (node (node (node (lf 11208351879) (lf 136353804476502) (lf 11208351879) (lf 11208351879)) (node (lf 4228309039) (lf 9372081019704308629600) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348696) (lf 8707754997987748134934) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326245)) (node (node (lf 954862087049461892) (lf 1135043456143425566) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 48933703852101) (lf 1130534359494672422) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 8560181070686570725444) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 10847144912192639614982) (lf 1135007169977434158) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 6510223437) (lf 1044909887320686600) (lf 6510223437) (lf 6510223437)) (lf 139104933028083) (lf 1144001175226966046)) (node (node (lf 135802102669479) (lf 8265096208204882935862) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 7674737325460087685134) (lf 53332287348809) (lf 53332287348809)) (lf 2056427) (lf 109964249595968)))) (node (node (node (node (lf 1204357) (lf 139646432993344) (lf 1204357) (lf 1204357)) (node (lf 1515701) (lf 1008923970718318656) (lf 1515701) (lf 1515701)) (node (lf 2056403) (lf 7305793440084505690132) (lf 2056403) (lf 2056403)) (lf 9408965512754617893054)) (node (node (lf 7453250302387237781643) (lf 1144052854756982908) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1630403) (lf 85221547114508) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 8560118002699601379364) (lf 1925315) (lf 1925315)) (lf 3391803)) (node (node (lf 1237129) (lf 1008906378532012076) (lf 1237129) (lf 1237129)) (node (lf 936859236700815496) (lf 16845930564) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906726091) (lf 13288276038) (lf 15906726091) (lf 15906726091)) (lf 3162487)) (node (node (lf 59926403915789) (lf 1008922871206674478) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 7674674273965792755724) (lf 1744981) (lf 1744981)) (lf 2023543) (lf 139646432993324))) (node (node (node (lf 2483101701) (lf 954875284275494988) (lf 2483101701) (lf 2483101701)) (node (lf 1564851) (lf 9371909869724328706120) (lf 1564851) (lf 1564851)) (node (lf 15101305045) (lf 8707601875600417259542) (lf 15101305045) (lf 15101305045)) (lf 3178761)) (node (node (lf 385039) (lf 810734798640676894) (lf 385039) (lf 385039)) (node (lf 8412670172896167502018) (lf 1130494775867523092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 101166210285606) (lf 15906709733) (lf 15906709733)) (lf 3293511)) (node (node (lf 1288081172555022350) (lf 1008918473160097836) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 114912724082885) (lf 16846274670) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 16375513176) (lf 1957999) (lf 1957999)) (lf 3473791)) (node (node (lf 12282388627) (lf 900818886352961588) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 6051198666989325418510) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310421719) (lf 139646432993326))) (node (node (node (lf 1006706695) (lf 1008922871206674499) (lf 1006706695) (lf 1006706695)) (node (lf 499765) (lf 1117015867118059604) (lf 499765) (lf 499765)) (node (lf 778271) (lf 8560117995003019984918) (lf 778271) (lf 778271)) (lf 3490077)) (node (node (lf 10109185075051545919507) (lf 9298059819944828796958) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1035945575395639430) (lf 1130534358420930582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 108863999754296) (lf 7986798631) (lf 7986798631)) (lf 3211609)) (node (node (lf 1368227) (lf 98960341893166) (lf 1368227) (lf 1368227)) (node (lf 7449747527) (lf 7674728314962298044424) (lf 7449747527) (lf 7449747527)) (lf 130857723298000) (lf 918821190502998046)) (node (node (lf 9002857885867424759972) (lf 1135043457619820596) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 9076536752677232869390) (lf 135804116164807) (lf 135804116164807)) (lf 136905708437736) (lf 900819991971561526))) (node (node (node (lf 13356032135) (lf 1135024762163740739) (lf 13356032135) (lf 13356032135)) (node (lf 8523341871) (lf 1130485978969063432) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 936831191771381782) (lf 15101321425) (lf 15101321425)) (lf 3326247)) (node (node (lf 10256777031044682629126) (lf 116553870065708) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 48933166948361) (lf 1130511270958104632) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621353597059760200) (lf 9002947964452679057476) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3228003)) (node (node (lf 11208532105) (lf 117653516058670) (lf 11208532105) (lf 11208532105)) (node (lf 5436448841) (lf 5534662810227242549260) (lf 5436448841) (lf 5436448841)) (lf 139104664576181) (lf 100066497314860)) (node (node (lf 135801968320663) (lf 9371954895824997842998) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549291054346960968) (lf 8781541969884674048014) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 114852565098911132447113276) (lf 116559171977280)))) (node (node (node (node (lf 1204359) (lf 918844288233209928) (lf 1204359) (lf 1204359)) (node (lf 499763) (lf 1135030259721961536) (lf 499763) (lf 499763)) (node (lf 9224371956932425629850) (lf 7674737328758622568468) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3219847)) (node (node (lf 368653) (lf 918821190502809630) (lf 368653) (lf 368653)) (node (lf 46734412161093) (lf 1130537656284774412) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 107763145932836) (lf 1597603) (lf 1597603)) (lf 3408193)) (node (node (lf 1515669) (lf 117653516058668) (lf 1515669) (lf 1515669)) (node (lf 630859) (lf 13288562758) (lf 630859) (lf 630859)) (node (lf 1941613) (lf 134153707094086) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 11068532865973856010252) (lf 136353803845678) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 64327403610181) (lf 882782498684698636) (lf 64327403610181) (lf 64327403610181)) (lf 69826975162423) (lf 10939269166))) (node (node (node (lf 2483200005) (lf 1008918473160097859) (lf 2483200005) (lf 2483200005)) (node (lf 1466539) (lf 1135043458961997896) (lf 1466539) (lf 1466539)) (node (lf 16980353237) (lf 7305658333195195957270) (lf 16980353237) (lf 16980353237)) (lf 3326217)) (node (node (lf 9597698182) (lf 8264952079822667284510) (lf 9597698182) (lf 9597698182)) (node (lf 8412670172895966150788) (lf 1130534358286712852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 8560181054193896308774) (lf 15906676933) (lf 15906676933)) (lf 3391821)) (node (node (lf 10671546511) (lf 963886874261880876) (lf 10671546511) (lf 10671546511)) (node (lf 130306155323589) (lf 7305541231908302716936) (lf 130306155323589) (lf 130306155323589)) (lf 8523735087) (lf 86865915248670)) (node (node (lf 31339638579237) (lf 7527172400960118521908) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002017000365523092) (lf 6124994650483552600078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310323383) (lf 954862087988478004))) (node (node (node (lf 2617368583) (lf 136353670520916) (lf 2617368583) (lf 2617368583)) (node (lf 1024061) (lf 1144050659022061652) (lf 1024061) (lf 1024061)) (node (lf 15101321375) (lf 7674728322658879438870) (lf 15101321375) (lf 15101321375)) (lf 3440927)) (node (node (lf 3556941843) (lf 9298077834343338311710) (lf 3556941843) (lf 3556941843)) (node (lf 57729259987013) (lf 16845668388) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257863) (lf 1044936275599753272) (lf 15638257863) (lf 15638257863)) (lf 3440987)) (node (node (lf 10773348923200854310916) (lf 136351521865774) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449698319) (lf 7674737322161552801800) (lf 7449698319) (lf 7449698319)) (lf 16577880275) (lf 963859941058854942)) (node (node (lf 1499191) (lf 954863182198341686) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 747675609374965774) (lf 135804116066455) (lf 135804116066455)) (lf 136905574121656) (lf 963870381587324982))) (node (node (node (lf 1122439) (lf 136354475565152) (lf 1122439) (lf 1122439)) (node (lf 17114325151) (lf 1130512367248523272) (lf 17114325151) (lf 17114325151)) (node (lf 942181) (lf 9002947939163911618582) (lf 942181) (lf 942181)) (lf 3359023)) (node (node (lf 14429642899) (lf 138546786975788) (lf 14429642899) (lf 14429642899)) (node (lf 57729796874249) (lf 1130537659237564472) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908967) (lf 1098986069003272260) (lf 1908967) (lf 1908967)) (lf 3211625)) (node (node (lf 12416508041) (lf 139646432968750) (lf 12416508041) (lf 12416508041)) (node (lf 14027432137) (lf 7305550241306580729868) (lf 14027432137) (lf 14027432137)) (lf 136905641205973) (lf 112161125400620)) (node (node (lf 9076626847213796245654) (lf 1008916274136809536) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 680011) (lf 9076734911060837531662) (lf 680011) (lf 680011)) (lf 1139548161054572732) (lf 117653516083264)))) (node (node (node (node (lf 1335435) (lf 963880284506996808) (lf 1335435) (lf 1335435)) (node (lf 1007679) (lf 7822338331533634011208) (lf 1007679) (lf 1007679)) (node (lf 8389402717) (lf 1044916484390453268) (lf 8389402717) (lf 8389402717)) (lf 3326211)) (node (node (lf 9463480452) (lf 810734797835321374) (lf 9463480452) (lf 9463480452)) (node (lf 97926681115941660810297348) (lf 738668412469018638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 8707755005684329529380) (lf 7852597349) (lf 7852597349)) (lf 3522881)) (node (node (lf 1269907) (lf 139646432968748) (lf 1269907) (lf 1269907)) (node (lf 1053954476615417994) (lf 138005219033176) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484331) (lf 13959364688) (lf 16980484331) (lf 16980484331)) (lf 3416479)) (node (node (lf 11142328850567594819598) (lf 1135030259721961518) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762089264516544363790356) (lf 8560181039900245147660) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905775538391) (lf 112155286855726))) (node (node (node (lf 10000375941) (lf 1135019267223158860) (lf 10000375941) (lf 10000375941)) (node (lf 2056347) (lf 8265105227498765598796) (lf 2056347) (lf 2056347)) (node (lf 6510338135) (lf 8707610882799672016918) (lf 6510338135) (lf 6510338135)) (lf 3457297)) (node (node (lf 1006739465) (lf 9371765731446508404766) (lf 1006739465) (lf 1006739465)) (node (lf 5839052807) (lf 1130494776001740822) (lf 5839052807) (lf 5839052807)) (node (lf 15369543845) (lf 7674728341350577111096) (lf 15369543845) (lf 15369543845)) (lf 3408207)) (node (node (lf 1843359) (lf 1135024762163740716) (lf 1843359) (lf 1843359)) (node (lf 130305886822541) (lf 78074452492296) (lf 130305886822541) (lf 130305886822541)) (lf 1958125) (lf 819744752982736926)) (node (node (lf 64325255864341) (lf 9371846808334429126708) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 8781325797102559870990) (lf 65426915254343) (lf 65426915254343)) (lf 9372063017957968363702) (lf 1008905283517022260))) (node (node (node (lf 4765048839) (lf 1144030862041055299) (lf 4765048839) (lf 4765048839)) (node (lf 4362592311) (lf 1144050659156279382) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 107762206408726) (lf 1843297) (lf 1843297)) (lf 3178789)) (node (node (lf 14295408787) (lf 9298122870339612098590) (lf 14295408787) (lf 14295408787)) (node (lf 44535120453641) (lf 1130517866820010022) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 130854232637496) (lf 16040911015) (lf 16040911015)) (lf 3375457)) (node (node (lf 1026919682161262724) (lf 900819985864507438) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12322920488879407022094) (lf 936823495189987336) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 68727329415253) (lf 136350045593630)) (node (node (lf 65424767508519) (lf 8265042165009354391606) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108003719927611542) (lf 7305793436785970806798) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1007731) (lf 1135007172595253302))) (node (node (node (lf 1646729) (lf 1135030264486920288) (lf 1646729) (lf 1646729)) (node (lf 175926223028284) (lf 1130537656016338952) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 1098960780235833366) (lf 1990885) (lf 1990885)) (lf 3522863)) (node (node (lf 14429905047) (lf 900818886352863276) (lf 14429905047) (lf 14429905047)) (node (lf 128106595147973) (lf 1130512371275055172) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016073) (lf 134153572876356) (lf 16712016073) (lf 16712016073)) (lf 3178861)) (node (node (lf 1908901) (lf 136352864206894) (lf 1908901) (lf 1908901)) (node (lf 1728595) (lf 6124985642184786214924) (lf 1728595) (lf 1728595)) (lf 139104664461493) (lf 117653516083244)) (node (node (lf 35737953558581) (lf 954875276826345536) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810635) (lf 6051207677487115059220) (lf 1810635) (lf 1810635)) (lf 14093884496544902529086) (lf 123151745310784))))))
set_option maxRecDepth 524288 in
private def p20345 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15145678c3103d6316a003c16d02ea0a6c0398051009e0014000800717762ed426184a309de1bdc30b866102ae063c2a58bbc800f0134272817102da05d414d807300a2367c17e8007188e313c3108c22800f013405b808d0116007400680bb027604e42728d9f05fa0a3c1678d7302e205b40ba8d8f05360b240398051075630b45668c7d18b2001c60281eb803a003402684e5051e0b3c0b8813f074e07ac1e78241082e0f44072843704b50f4600e800d01ce06d412c8d7b064210ea1d5c29b00e60144038811b074e0f3c1e88c251586105c5ed81b5037a039c1d58c5c87a3130c6bb8621064e152c61743a783ea0f740d4838501cd0a6e0618055009e013414d83a707a22f9a1d3c29b00a601543078cb887470e8c1d384168dfb117c0a0460f85360154027804d029e183c5508bef09be05d40b58beb03de2fc426286fc95430a6c02a804f0c1e05d45f584c30dfb0154027817517d601cc002800117d91b4627185d48c1f01341e8c13701750a6e30780c300a6013c14d8bd4860710d41a3429b8c1e013c02986fd17ae04245d8829b009e014c5508aa3051e01cc026830307a20b3c5ec8bd109ba369a14dc60f009e014c37e8bd702122ec45508aa300e601341dd829b07a22f42345c24b04fd1a2662186888c33186436883ea8c1f13940268d8f051e013407f82ce800f12b40038001073206ec14f8d8d040112e62f1860e866b1c1c34542c983ae030c039805100a601540268005000212e45e982c918c230dc0a7816b098213640b68c65184e128c27786f70c2e19840ab818f0a96319a164c1d700a2014c0268bb3051e075c0288053009e01346058c35157a2edc55f82fd05920cd46cf847b017602dc09d800d011a30fa605c04d1b1d2f4e0eb80c300e6014c02a804d18162f4c659814f02d6137c26c816d02e204246828d031932331c6108c1697a7302c0298055009e30ec37e8bd2987f0ad461ec385082d30ee60581d700e60154027804d000a00040a7816b0982136437e8beb17db05b45e384a309de1bdc30b866102ae063c2a58bec984306ec5edc0050002130c2518bda981712e40eb80c300a6013c0268d8f18162f5637e8bd49817075c6c786fd17a22a8c55083d185fa0a3c6cf82c908f612141ea83d1066a105c197831f001a0aca19ac471066a0df2600c4b706760ada5edc4ef02b2310c37b46a5897e0124159461d8dba1a9225cc1d7018601440298055009a12e430e8c611767363c61c461d818601cc0298055009a042430e8cb31a02053c0b584df09b205b46828c3f1a051876061807300a6013c0268d8f17aa32ec60581370166007408383bb053512e60eb807300a2014c02a804d176612e461b814f02d6137c26c816d18d231943108c268973075c5d9805100a601346c78303187a30ec30e84b90a8a310230ec04d03ae363c028805318760c0c61e84a100e601c400380050002046c6008399053e1a9430e8665012e055c0bd8c20976704245ed86fd1765310e38c8660987f3694310839918112ece039805300aa013c0268bd317d22ecc0a7816b0732137c26c8bef1b4a2faa5edc04d1b1e0a3c0398053009e0134003800106061bf45eb8bb117b20e642508da5053e2f6c35184dd0c2e0b3c36783bb07d51bf609b80b8897301cc02880531b4a36243108397064e30846218c3f029a011425c81cb02bd0c0e181866789ae367a310c4c3094200140008d8909de026c37e81570c42199a047c121011d369e5ed83991b4b001c00084a1098613bc6ba829e85370e6404c829a9b471c1c3684da1851e0b226cfc28f059536661478d989b3b0d6c397c6270cb11b0639786c09b37178c0b584df09c6183a6ccc4e50595365e0a7816a9b2b037c07180268d7b10d41d8462d888210841ad862d0d79364e14782ce9b230a3c27282ce9b1f053c272816a9b1b1a8c38c86889b1714a46bc4d89898635da388c72b0d791c0e38887029b0f15542c14d85886609646c1c5e10bf1360638c86a29aff1b7c364c72b0d9135f66b186e08c4f189c36046738e3e19ca316c62d0dbe11a2312c6250d9935ee0038005000212b414e81590d4a1b743324d7988720d2214dc00700020a6c1f586838d461c6436746498d061c5432546238c46192409246098bc618226bbc0070002128414e84ef1aeb1a8c38c86f69ae7047409080b49ae31a0c38a87209adf34e43924d6d89b616fa6b5c15102a609026b4c31b082d355e2ed8d5683cb097c0f24d678c4e18fc0644d658d2e358e38f86488c83356413d46298d3a032431486408d031a5c38f86809ac30a4414984169abf03542ae83b29abb02b42278d489ab710b40924d598e3a1a5a4afc26104be257a0f2c1a303c9355e21685ea9aab12ec15a4d538cbe1bae38b8668817302e400a80ba8d3f09ec315c62b0d3d19fe315867e8c27184c37584789a9f353c301472f8e121cba6a8c19d1a9f1cbc33dc7090cf519de39586769a9b0e141d94d4b82b6061a38ec71f0e393526131827f0266351e34a86538e56194a6a2c1331a871cc432dc6e70cb51ca639587289a8309fc69fc7290e561a5269ec2611a77092413f80970d3a049c69cc6290c9d34de04b81271a6b0324699c6490e3e18f2698c097013224c2141c44108d10a061418215050111b62108249024911ae23683f108d508f628a823d082d) (ReplayFast.packedGroup 6 0xb0614382c082cb051c0b245ff8bba17fa302c5dd0c0918062ee86008bd7176c2f545ed8bb617b2301c5dd0c051a861768c44819f1a84067465d8d421972328c6a10ca11a4e37386e48c3f1a4c30f46378d2618da30dc6dd0c351abe36e86ae8d731c2435c46b38e121aca31fc7090c7d154e38a85528c731c7c31c46118e3e184235bc71f0d6d190e3958642810f1cac04346d78e0e1c4a004c7170011154e385855288f31bcc23c46d58de211e2369c6ef08f10fe636d83f88d231b5c1fc468f8db20fe2321c6d307f118e636a83f884471a4411146118d1e088a067c643019d021e31c808680131844004461b8c36002230fc61f001136e626e82c698eb017c63a41f9851e07e265dc2e31975075614781d497e305345f84bbf8bca2efa60bc455182d198608e86608537178414d4c01889e18520c7c28d031d156e1468c0080e70a3403940d3823e034a0c6c5e50ab505460a8818c8c0f178c303460b8bc6182a306c5e30c190c7e148831e82bf05340af42b1851a0ac215bc28d056d14562f385148bef17842fb45f58bc217d22f9c5e10be50b3614782cc8367054c0d9413d823a04f22fdc5e10bf5355e12b8d5685670a3415942af851a0aba6ccc4e11b31185e13a8616814f178c0534d8f80de363a352c28d0d49324e6428c93099235d202cc05900be2f026dbc38507b135d61768d7482cf13240a38acf02cd30be1808d9e8c8b016c0a380f10c8a30ba6dac0631b3d311601c8c449b67007404f4db189ba367a367c4b70d9d193e32782230dce1a42337c6930cdd35d601c86871aea31126d7c4cf159f2b3c2774c45850a12846224dad806201d26d5c12b028136966b2827897df0a1c6d243a987522fba14fc285053d1c660a3816683df051c264871882d701ac0a781ef02d536a624f8c029b4f00b403a4da587820b02366c3f90d9a1c5436b4d9180de36421e7c3d3079d3666147806d07ae0b32616c05b1859363621a83b28273110c09c466983be19a426740bd803a02f2346c72b0d1a088a6c4c5550b7935ee12c81cc9aef077463a43b98b5a07da1dac3b507fa0ee2351c05f0d4535ce2d683de856b0a3415a4d55881a101c1ec4d05807e039a38cc1dd02cd1b3e14680431a091a8e2668c73099f051c26743ef8d460e6438c86cf07dd03c606680f098e731cc3574d4f80a601d2682c33f05650cf619e8333082d0f3e1e78416998f167424c4cbb80aa1332376c7190dda11e2387c7170e1d32ce04480b69777051c02984cf899e2eea64cc28500620a7a63bcd630ca90f8601883e098eb051c2688166899b0a1c26683bf0581319e023811a986b13240ee8c35159e319a639c6dd0cd931a6203834098cf12742774c5d89b6171c246853c98b72a8437a43e1850a12a41cb829e87bf0f7c20283e0989f01bc6cc4c4b870a0f72623c55509761262622c399053d31061468d5480070144078800300e930fe0f18c3498770b2c3564c399806015437d80750c6b1b7431a41f989c2018c16641f783ee08bc0fc4701828a1c0261ac147185d30c60a381df02ce2b3c2784c2f8992016c0b342c7851e0b1a616c147019a07740b380f10c8b19ac165c7070c89075603482ca83a7075411381d29853350c0984c2381f6116c1ee49b5984626d412a88fc9847092c12282471211308620083fb04ea182a2c6c5a7000d161e2c6847f0b0d305e11682250c19302e2ed84290136130c28d8195180b1c8c33ac7090ce9300e26384ee97e312fc0af4bef874a105a5f6c089013d2f6e2aa858497b3155425d858497af12540134bd5833a17746a740a38112028a2e2cd6b048215640d945c18b82121c2e2416b89c605aa5e9c28d085e10c415b46858e2a1a125e8c5bf0b7a07bc1ed4bbf870e156a5dec08901692eee0ef81669773006424c4bb7850e017c16046638cc61c36383870c9767053c26f8498976308ac20b4acf8dd61bd2354c6a90e2e18ba362c7150d892b2624c85e50aae105a563c26104f52af6124827c853b0a1414e4aa18e2e1aa2380c1bb094600dc0ac468789420bb42774669840219a438b86868d1716042fb466181f6116c09e40a788ba09dc30640a5814a003405343ab8756119a310c43505420d0a30bc5e308b216e4305461584da183e05881328bf3098434545078afa15b424c44c384aa146c2f643d18496107c21f83cb88d20eae13f86e50dce1a721d3c3cb059f189432b42c988ce0e6c092429b887217e20f5c5e10bee17e42aa84b50931063e02382b082af002430b8614817701b405d413b8bc6167430584050ab504e623486030e521b7a05dc28f07ae1384167407389660aba002c29b00a2001402a8c6c809b08342ea400784ea1822002c29b018601cc0288053009e01c4026828f000e2ee461c84e51b1e05d40b681711852001405d80b7059e367c006801d011a2ee409d813918ea31c418a84a315922b1c147811b074e16e41e7853d082e14fc23e8507075213cc63982b70dee063c19086170e021472002cc710986128c625828f000a000431084ef18ae1bdc30b866102b2055c0da81bb037a063c6018c7718e6011c1d684bb056e14a42c6858b0b421752003c053000e0a6c0288c44800f001c14d8051009e07ac2a28bbe83d70a6c003804d00a202dc046808b017604ec09c84e51b3e0bf46b9817102da363c03980710236)) (q (ReplayFast.packedGroup 6 0x1aa2616c4d11859379e05788a49793120c0134309896e00f41848de686030c045e44dcf8ace0632022c0451b9d37c6246852c9bdf01541604ded851a0a3c1884deb896e379a6f4c4c509dd2f5e08f812109262f5a6f3c3370565379602a80749bc712142964de1877e1aa26efc0991241377619382f10539376e131827c8d1710dc12c868a9bb3027409345278a42149c24c4dd785260a3c1ed4699896e12d41d7468584fa1a1434c4dd58bce0a96288841682070ddc15283148203040408180269ba7110c2ee84210c7137461c283b09b9f072c6d74dcd851a0a441a0457f8a4a147c24c456f8ade15fc24c4bd5831202bc5ea4dcb890e11ec2c44dc9862a0c3c26b8d9297ab09bc29b8bd49b8f10846df4dc5884236fc6be84669b870db42208dc1884236fc6be8468832f103420383dc8327065c10c81929b7f094c04b81269b7b0bac1748b6a9b7733c45aa82f719f91c8e2148723192532561238c949b5f12f40af4da98a0217526cdc5a508b2182a6bbc529068132b62dc8cac93c326f40ff89e09ae314dc0ce4d3f9a7e18026a8c5371aa2181269bc677033532261fe83dc8e4332243904cad81fe07d2301c27108a2180a33fc19d0cfe0d72618c0d5186132a6654819c9957169c3054a3b8bba176c51d4ca98cb619f2651c677033932560c481949927146c21485ee898710a42614c8f8ac62ffa646c3170655322e2ba85f699131b141d04c878c361b52642c55d1aad31ce1328600988f09442b185ea98770a541d74c39880e0d1a13dc27b1ab217b261bc3b3186b10341a34bff84a22ffc2f5438989760aca069c38901a51b1e32886c698670e141ed4c318aba0742615c0d503a5309e1388d450c01309627082c6981314dc3014135889e03b415d8d9d0269301e63b812497ff35c40e246c18c061b041ae4bef870a0eba5e8c5990c012f3e5a383288253036c094467f8cfe1b0a5a3c6b90c992d0e2708db48e471c8c35c832a968301b46d0405d979e2d0c02f805d16812d0e5e78b4700b62d0a5e7c05100a6015461b46a980a60b8c26880750d520b02182c30518612f3654f81bd0d110d460eb83bb017904de0338350817b04dc03280bd020d2f2e308867903392f260348db088c30e742304bc789921a1a5e2c69504fd2ed625f8bb49787010c15843d587aa364a5e0c4bf00920ada289c51302a12ed602482b4975f011c623471789661c5a54fc1bd153d2e360368666953f12ac0ac481d86321452344c68904011c5e17f82b28d6300e40dd81588cdf0fec1ee461988f6367a279c0f701a513c60f783c10c321ab21c8c0630ccd0d4e0ee84f28697128c2774345868a0ffc1a5435189be365a077c0ef07820e420f7c05d17dd03c623386390dc102160d88bbe806705cc0194059810a309a019c03305a203c4182830b03de2f045e48bc7178a0164268810f176a0f0416086ad1b4604541f58399175d07be0f78351194d07be01980f1060a3292078c0f109e22f22078c35300660b442788bc117962f1c0788059021e2ed41e082c10d6219bc0f7871689e30d4c65384f106a23212278c11909e11b3e21985f289e30d4c65384f106a23272278c35301e200cc1688ca7021e0d446458c2703ba13c21a9cc8700660c041a98bcb17922f14367871782322f0a385c4dd1b251b3e26486871aea1bd45d786eb02162ed4350c05b03dd1a0e321864687df0fbc35043538232015c019830105a20d4c6548c8d0d0607740878c2a86a700cc18082d1021e015c65684750dea1bac08a84c906a607bc6128d7517fd1aae21783b08d0713cc64a44f180ae1c6437584f086a7323c264835285331a0c14c44f38942059a231c49f09dd1186254829e83b712cc15940f18992134464e4033988a076c087803308c22ed45e48bc70782017408a8119175e05e45e18bc103ba13440788c3b058111865c6803382e600ca1c8c3c5195503be61583bf186500ce08c8c4503b600cc087811501de2ed45d78bc317962f045e48c73178d03be65380ef06a2322a077c0ef06a2327464d8c09190a30d43678c9286a732246038c8f1aea32320edcca703b630e4031870b1799076e6228ca706a61c4a0abc1af01a503be1a88c26810b0f041e18ca28067043c2798b7117a2329c5e48033179630c45e385430e2d00ce5da8a9f179e2f1c143805d0782131c40e82c10d561ab41658da307da1184231811502322ebc5e180cd006603c4077815703b60fac04281330722328632e83f8979f2ed403181f9059a2f3c5e081e3078627745158c9f841a07da5c6cc31194e0d4e2a1835289e73114653835101822e32278c6f508eb13cc23a84f098e707741e0864489d31bd42744c47875a3102622c0631b4130e65e382db179130c6031870a9817117409e435386a20d4c6504bd1830a329c5e880630e252f466538da10e251b3e3678c9e89db12842764bcd97920bcc5e5472b98e631d238fc5d70aaa175238bc351069e2f32389c71319360b746544715880a0eca389c2f305b63272166c4e505991c2e26b82cc85931084164470989c62f42383c4c918611bce1728c388de3094c69b46ef899236ba334c0530cd11b9e12a8c0a8dcb053c6cd423d8bce08f236ec2e11b511b6e1468c468db3017c6bb44c38bb6130a345c5e10d1517be2ed85ee82b305140ac4299850a0a620f2c1ff03c9) (q (ReplayFast.packedGroup 6 0x38844a14e378492383a604c44d181138d67078a44833f067c10881fd1ce138be1318e3e9a6f092c6ae4c318d2a194c71f489b87fa10341a445d38a02174a300c15503a517fe0878c0b028114662f68d6f1925132e1fd8c38833f067c265824b1c6e099413f86971ac61464132824b04fe1a54329860f0d2e358c44d824b04ca09fc34a8729035209cc70c80f902c2053c0fa858f09c618042ff843d089214bc09e80a91a6e24f42d98c30899739b4125827f0d2e358c28c8e6d049609fc34b8d630d2a194c0cf8e3b0996226c307c4510c1d132e736824b04fe1a5c6b184cb033e38ec71a824b04fe1a5c38e8c850d2a1ca45e88d6303a638e449e80fb0f0b05f408d44c39d22356a0cfce5f0bd206d42fe84c30a5e1e140a081a91c3203e40b08c0b0152390c130819f1c5e17e23c2c1411cda092c3c280af1c8223ca3c2c5e9036a17f42618e431cbe09dc736853b0a7214bc74a8e7f1d0a38f43c24e859d2a39d62bc84f90bad390e479897d085a359e1b586f09863092c1308d370bf21a5434b842d0cee358c38e8c311c9e066c09285eb0bda08a449780d50aba145c40e81d302ba3a62643c13306d622de6b38658913738e444d45199c7223ca265ce39121d0d3613c8d470261069e2168257116e04920b1c4c31cea390c0b18e9314290696055826d089606920b1c4c313b224640b18970834b3a1409941638ffe1fec043c0af04ce062412a85db085a025c3788e390c8e193433b868d0c7e19d40cd819d034a069c06281950322132c0b18533069a14640178087190d3a86055826d1ca539be70788b79ade355a261ce750986390c45b8e6f0281325664a8e9f8cea193274ec0a9181539be74e8e6d049639bc13f4e9d84ee13fc73f80a71c3a175c29c853b0b4a15e43588d930a8a3a6e03f83129d331e1424c81890f4d3a5e053853b0a7238343588e689a6f09842fc81891a6e1a5245bce93133a22dc4a14e95933a250c1308e3d831238f2749c4ff0b4e1752748cd6504fd3a3e21a8e54978b194c5e24e8d8d2e0a02745c2a106891b9605686f080cf05ac3728067181504de3298c0080d704dc372806b027938f60ce8e3d0cf13a261518e589d0f14142eb4e859c7a1952741c1ad03193a0612f827e8f0b1e043c284989cff06b42b5813a9cfb17b473dce4b0e4d39e622e8109027932a6600826d195137d612a842d1bea38e26ecc6b90ce110a612a84290a3617b43928d391bb10226046808906851b9e2db86e69cef3964005803d1b260c4a73ac20f098539ce18c831b02a139c61408e6f8d2e358c71c89429cdb098412f89649cd71ac424c8e69804202da733c28d051e0c32732ce0f1479398e23f847b0b85398603586e49cbf029c0a04e5d815e1e9a72dc317015e0da4223835c8aaf155c24c4e59862a0c340318d929cab0a841a04e498116054271fc0ad089e04ca6fbc52f191b117413b84b88987390c26189c8916f38fc2fc46e78b621262261c9cb0986255428b89b1049637dc2fc467186d23232261c9b104961efc3e184ff098625544828189116e19c471989c106ee153c2978539015e067433e865b0dce331c151807f062938ce28d8e32916f194c33b86e71c92169472a88b68c83097c3204e579aae03542ae83b49cab02ac4e38e53889604ca728c27d0d2e393e6b18e0e9a9302b46a44e499c92029a726c0ad026539262978e488dcf38744aa8c01116d130e1308954843b092c26186e70e4e0874725c62b04fd3926057819c9c8f03b4722c44b0261390e5338e371431390613f8e3f8d2e38f66b18e389c77251c71cc42d1b7d38de21689471a7a26826fbc6970e3a37da71ac0d51ab5064e0aa81928b5716842d584989c67026c0ca4e31833a38be33b8694826b09a409a41398bba04e219bc439066d37961718de487df0bb41f74e05893e37a2656c4ab1c09309e13a8cac97ab11345ea45df88a2309a2a9c5df0aa538ae1298dd89c2f11447154bd184d62f42709c2591c2d324e12b8e12988f109462343e185de0f82230c03908c10f5626e83d497e3095464942cd80de0b325d8c04917e10cde2f08337065e2ec46c14dd988563762716c42b04fa35946ec4e2b84e21802618c257085a358c38e81251862355a714c25901ca16040e84bd188922f42713c45504ea182a712c43106f211ca711c24704f138862138dbe9c1f10ac7074e1f8886119a549c43f0842119a547ca93151e105a1d3c3a70261387622e82770c15386e18b842307f1386607c827303e1385e2ba85f49c2710b40934e1184ee25ac4608e1313ee300432a8d631c2e106421884331c21385e13b88c112d6300432c863f1c2627dc22a8e17015611cc1b180c89c2f384c4fb845508e60de470ac09913e1384e13b86fc9c2327ec4f882571c1f02640934cc78b46331a706c27708ba029c305853b198d302e13b8c0a8447097c0c48279044607640cd433b86620cec20b4e0b80621284379412f889e36740974e09805e128c379439186160e42703c6350df611d2702c1c102b12b3e56781649c0702b43a54e0183ba059a6f5c5730bed2ee608783dc8d63006c5dc4307860e37aa205c40b04661832256c4ad0d610bf617e8dea9bff0bf419b86a49bfb0ae41884dfb88a204ca6fcc42d04ae17b26fbc42d0bd909ee216827a9beb194439385ec9be716941ec46a98782) (ReplayFast.packedGroup 6 0x3ba6046831e9dcf007400b80b69dcb16946254ea59d4a383a771cbd907650ede06a83b69dc312d41a445b98b72312a76acc3104f927ae50a8ed513d53a16124827e9adf03e421c811d08b60e1462585bb082e0c64283473384923a122c9c2490b25070e0d181ff03851cb67238d6f188d1a7e12b872d0e6606fc34f4edf849e09fa76ec5ad0ba937ae21b8dea9db70c5c1b4835c838b036c0e24ed9816e04f276bc5290be53b560ff89c89da7116c6254ed180fe046a767c0f91d393b367628cc69d970a341488eb11b153b1621c8ec49d9303e46054ec78aaa16fa338c42b0ce13b162958ec38ae217ca760c4d709313afe2b985d69b6715cc2f94d05801602da082c273020906e601f8db31a0906460dc81909d7b195471f4ebb8ca63a2a75cc6791809187e0ff89ee837f095c0df422184c2388a0dbc221036e064206cc0d701b2187a745c2711c7d356e1388e3c99230ddc74546859a8a103431041e58d0a07920e0cd5b192207046ab4eb78aee175a75ac543014d391e127842701b60492647c42d01b6323a6acc2691c8d1a0623d8584837f358c38e8d5b037e355a0e1c2790d02070a324cd5904f1071632481c497bb15dc24c45ef885a095c2f78c92971f0a4c14683ae96932e3c5a480bf17b93ace5f98ba1017e2d7a758c0210026027a757c45104e204c2755cc771c4137ee1388dfa9d3f10d41a4840d076d39ce6b28e229ccb0b0c1894e3b84be09e2615c55d1855123624684850b85351615086bc885310a45014bbd8c0609c42288d4480c301845de4dd9870a10d415083ae9acf09a471f4d51807e01040e94c3d84b2322a289c4351879021e045851280d7021c0358e3a9957091c13f459784e6165a41cc8351072009a604c27519552fc613780af0a6e11341b483170cfd1fee2268d50832b39cc120416383122fc2043c7fb010e09640b1868b0bea17dc28b84391ace094c04b81891cca3a7c0ca47fb82c6021c12c85f7083217d428b829b0d1623cc4c380971cca3764326408780d6021a346c26504fd06861378c08810f058c50b89711232176c12a8e39012e0624323864d0cea06440aa81d30342073c1128a151c72191c33b81890ffe1fec0848087180a276450c85a703e906860d081a90d1a099c4ec416382c6160412c829b1d5e359c1298097031239943268675032a145c03582591b06106414d8a03015e3aaa757c06b12e1359e03589189ab335646ab4163836a01ac50b8971123210b471c86470cee3abc0b189f7015e359a757c91912e238ce0c48c049ae314042a74c0584de02bc6b84bf184aa2fc46028e32820b116c082813c9d5b13842df4eab86d21bc209bc1370c8d39961298e211cc917be32885ee9853025c6144e499c920902754c4b50962153a753c53b0c113a961348e3c89a711746b044b989a612e2751c3691d310e9e1c0844b074d3a6605780c89d2f34cc06546c1889a1b0273cc5e11c3a029c22e84db1ce1397612b8e0e990b397432887271909397606a8e5184ae356a2b5c38b0b3e15ac7414e43835207c228cc257085a14622f7c7270bdd39062c181ce8973135425c4e3b84222852541caab150602fc54d4e3589aa16fa614cc931a6603125e8c44b04e22f440768c289c5314dc3024c378a0a061a5c2c5a71c39184e1cb8cc48b2f16b408281f48b2709fc34a8729181113a62c985970c2613a255ec10f07b51e9e06a87a68bf710d461b406788ba09dc033419d8d2e17e20b0c24b0bd501ae124816104ca01ac0fe8211157a1a5c6b18e35033a058403581fd042210e41328abd0d2e358c12c85290bf616045c2406b82c20674613824904ca09fc0358696984f096414d4b85970a36fc4a1406b9ac60924720806a970b109c5274ac78c461a5a3d3c091024518066b28ac687270924728419f87262e120cec161033e067413286008cf715ec07281d2835b136c2e3419d833e298a0c9c4ff0625058671d8211033e064c0d481610aea096471481d101aa066c4d08a53049209842138e910249066e2d38c210bed0586533899f04ea309c2d3826114b607d40f980f902c223940558ea10cb2194c33d86950336086413f41939cda38ec751857504b2064c4d089470312025c124827f1a7a1a5c20c86730bf6145c0ca41939d4638ec2ba82590bee100c7098e6d0422067c72185250326191c33b819d0282387413b8e790b3a35ac74b419d9c26147c292857504b217dc1fd81d303a2053411781ad0c1618342d18cc70a5e3a643d38e5d03393a8e7368e3b033e18064cf89450312025c124821104fe34f434b84271ac619cc5288e41032215ec3004e0d814e14e47064e959c7e02b445b4e9384920984742ce911c1d39fe63b8e0e9ce335840f54e3d98ee38fa035cd6303260924707867304b238f44978581012e01aa720c0d501ca04940918427012e24e20c9c439086e38f2035c5fb03a6145c0c9406780ce01ac6464e3b9c7608147204e5f826e1a52721c5e30bc2299a720ce3b035239042f082591c52390c0a08275023a03e40538241181614e47244e41833e38ec0d482491c81390e4d0894714a6109c69e4e4194ce267c4a28c2704c2062452d827f0d2a194c33b8ea111ca03e470c8c0b02c202a40cd4e2d849238b271ec2491cca383c710892e853714a414d4e3b9cda067c531824904fe1a2c34b8a4f1ac6)))) (q (q (ReplayFast.packedGroup 6 0x29e2014c28f0bce104c11f8409080205340148ae3157e2bac02884e115921a2425e8adb15d20b2c57081dd0c6100a60298029098213845938ad30d4219b437586350dea2b3c17c8b1e85970bc46d6402980a60a3c2f385e5029a1a2424c849b097a00a416584c900a638042778ac315a22b2c0ee86f6859700a45828b25006201d43188b1d03bb36041f0402980522c1402ec2ef163900a617c82f11605000e0bf823b046a07c40be80290d121ab402e81dd000629ec538835314e9000e0ee800308c507762f285e3159a2b4c5628ac30cc6171c1dd82c118b613c2001c1dd00061b643508b12800717942f1866b0cda0b2c31a800300ea0eec01885c71611118e5718add1c162b6a014c17d00ba05fc260802915c629c455f8add05ca118c57d862e88c70b9403a802d155e011457484630dea2bee55081ef15c12b3e03a8463005a2cc40228ab8805305f402e802903ba2b52014c029163118de24e84ea8053130438c86eb0dea19b431a866b066a11ec0bf817d005218dc53d82e1159d18de0be82e5040218dc0da8bb0805305f423a8a7b040201d40da802902bd2b3e58e82e514f11ab63568a7916220b6458146ad8d5a29d41718afe8d5b0b541778a768d4f13841eb85c68d13179c2f2814d051a12fc24c4663898e132456e463796262c1416c8a7a8c272ed41ba8bc08b9b12ec7a244f189420b5c60144a9872e12a42b244d1899213ba1f5c4c9159d0e9612c843319150e461c883a516b908e611c823303e10f4e1e983eb1a1e0b7c68f43eb85c60bd468443d396d22d9416d8b5c86670ccc6848ce905ce343a1d2cce905de343a1c8c39116d20b6467c439185aa0b8c5aa4333866633e41698d1e86670ae416d866286170c641a342ff83ba1a2214cc5cd19b60a6417f830b16960e4466782db19b90c2e17a8cdc85ff173417f8b4b1eb6173414c82ff16960e4466784f919b61724670830b0c6e05e465784d109e10bfe2e6829919b6184c62982ff199e0f042e48ce109f205d46578bb70d5a368c1f585050c6d0bfe2e68cdd09aa17242e684f90532184c17f807118ce1c5c1b186a7056a2bec57e83a506660f4c1d443a5853213e417f85c90b9a01c43098c67056a135438b86a7074a10d457d8afd181a0cec1e9c3d3058d303627c84d5068e309433383190b3e1ac2353c07118ce0ad421a8d4d058d18de1c7839b056a011c6064613853217343098ccf05fe3662309c5cd0a9a184c66a42998b9a331466d85c919c20a645a583e10d4e18dc0188f5119be314c028807499bf17342a68cd50532337c05d830e8d9b1b341e64cdf9b32333c309c543069e337a14ccf510b92173466d8613198a338414c8cdd8a9a335214ccf5d0952152466e832305312ede2688bb69ebb0eec1828ccf07823d6e0878c529ea317346628cdb09aa0b447a84f59999e0b54662466399e20b5468441598cc605627abc0d504ca092c2614f559d2211b27a9c3e3152534fe13284491a7e1a32309c61319c13c166b18e5098e7110c7828c729ea30b541778b4b1b6a333a7a7c225044e366416681f0997310bc1d74cb199720b546584f4d88a630ca7a5c40508e53d2608a83b485330a641f54f47886a0eba390c42d0702036c3904c07885a095c6034ca5886231a42394c97994a0b5464b4f45885e3532793c5291b653b366d98e1d0a463b32623c4d7058d1c8662385630e4137961098e86995b00bc6f2467d84923c9a01bc03719590f5603683d4844719f4111426b84d6257279cc2491e7125a6132826104be25a27a1cf1f1e1a2d441748b669e83094c0934d7381fe35ca5e4cded17920c52793c2531e4d3cfe79d881f07c6206a79ec4e10b8d19ee108867a9e770f9c1f4884a9e73369409341ab81ba06aa79bc4bb056d3cd600a800b013d3cce27284988317062c28a4f219e3e3c82798c44307953c865a88f2116cd3cbe20683ff07653c1678287309e5b08bc11281ce9e57110c13283ca9e53099409c4f2784ae2472378c4210de13c9602182b49e4709240934f1f9e3e33cc16c8d0a9e430b5c5ac4f1f85ca0bc4672468d84961a326a8cd51014506ae1c681aa9e3b03fc7214f1b89660ad26a3cd4719553c6613281609e2f10e41a04df188fe37c278ac5250a520ada3fac14d029e061a279cd590fe906ae0d584f29bc711ec6f14f1384c609fa788c22f177d3c3e41283e910a52f265e482b69e1b340468c82e516bd3c2e25b82ae8b0712ec2c14f0981f60f6a783c24704961e22782c69308d139060a681531c8139ee2ae8161849639ec0b04e41892a120c720472386e60dc44bc451b887e0f1a12ac51b04aa1c8a781c4930912170a63bce4717bb31dc6ac4017802e002c07345698ad22f726b2ce2b1aca32aa6d9c4371b653bfe08e8eff02793c0621b85070bed02ce77580b309313bfe06882408b8b021c2e241ed9dce06ca068c1ed01a1079612f81e49a0b00346824efd801a002c05a45579ac2155c20b40b38d62008405945598ae217d2068c0d1036715640d94ef3889a02bc7794129849e109c0944efb886e0eba77cc4b50b153bde0888c4a9deb15742f9460f84de183a0e2c1a3038908f66ea823c95931384564424d831209343084ef38a6e3b6a778c2491ab939fe73f8e3e9ddf351c71d4eed837e19520f2c1ff03c9071612781c51c8d3bae00f80190165) (q (ReplayFast.packedGroup 6 0xce614f81cb085a21ec19c829f039621ec19f809101320d0a1a7c1dd105d0d0e216828d107a0d0c1a2433f867e0a7c0e5887b085a0ce66498d6306710cfe04c833e8687145c6fc87250d260a0a19fc15b06ee20f219cc6e10505072e19c847103950ce61468cf083b30dd40ec429f853e056a192c44108cd0a7e1b1828f051a0c3427f829f064909f6132827c853f004c010836303b2028441e828d01320a7c5cc432586c60a34147830d09fe0db443d41d988620762191c06b0f8507766b1871d1cae39420bdc45b1e11056e0bd882306da05ec411842d051e056c235846903ba10f4222843f10361d2c40f80fb1865056e14686e11ac61c740ad8e511aae03542ae83b510360a740f042cb84f60eba14fc3250646146214ecd630e3a39441ce8d56847f0a34149842f047e09ee64283b082f70a34149827b102e10c40bd881b075e321435e417b886207640e581a716422c8c0bd427b84ae004c14680210642026470780a10ca21c9c6ab855d047e206c5cc81a7175508fe1468293197108062f184551ac107861468cf883bb0e3c20f815b1e7e1b84234843d088a375c07d874a83b30a441468dcd0686145c0488518834f0e5c1cc81a683970a345858b0f02f711bc6b0415b8e3a358c1468d571ca2157406a839b076a206a0acc28f051a0bd41718ce2828f0ddc733403b895600ec0ac84a881b301440178074819f0ec41c483b2817b138436d40a387822b52032c25704f501761ed85c080ab13fc186405389fe399a027c5e50bc6138c0f385be806b036423c40318bce17941478f32800305b40bd8000805b17942f18eac800300040bf8b28805727844fc40298e562eda001c5e70bca0a3c760400195fa000c0be8235047600ac0148a7114ea1324250802d14ee00c4000805714d602ec0f98a8103be13ac0be8a81094213242f285e10dee1bd46c0870f017a0eec2cd8a790aa20bb46ba8a7f053e29b425e81ca806305f40168a77099217942f180310dea1bac26787191502075c353403182fa00c2016c17d005a00c65e38a78805b128416b805f0dde2a0414284c9028e03a42ec85e30dee1bd437d8d810dd62a840b287190582075c0ec83bb088e317453e835906aa14cc53586ed00ca32cc05b838314d2020401a861b053e0a742118e1b0d22033c2308552805300ac57e80030052382c172805515b61c1c584847505ca015426385e30dea1bac55087190582075c1dd8c5d160e0d6405e8aa4805300ac57e8003029a00a456d8053005a1c1c17c8b02805b2bfc2f285e3161200b41eb84e11b32126c2e382d103ae059a014cafd000612841788029009e00c46c086f709de134433180bb15d500c657e802905e2128402e86350df61344018405d95fa00a40ee8030809f0bc425084c509de1bdc37a8d810dd62eec018cae907c22b82014c2f1094200c42f385e50bc212f402e84c509de1bdc37a86fb1b021bac31a8c99053a2eec1c783210b16056c2968ae5005201d4545804f01462a8a02ec4bd05e212842f384130bca08fc2048401029a017414784991592130427786fb0c6a07820e5c38f0396162a02ec2f1094200c456e84d10df618d402e8b1083c32bac0eec053059500b62f38413047e10242008b0915fe0a3c564402b95fa07740f0833f005a0b9410083390056381c6a7433f805a0eb41a8433986721a242f0849d093e2a5c595833f1bc50ce657e84e703ba0784016820105ca015434484c10006178c377816709a2075c37a86eb1542059416080af07760ce42eb85c086732a645548065196508063448ae1040200ac5458bb1008a2ba436e86f5154232ec57584db15ce0d641a78aa315be0ce46a842018de6127c0228ae8805b0b9402a802d155e381c6d3402d85ca0154344820106a60b940168ab515661a8c55c84db069e2ada100c2e50d120124231802d04022ad419c86a301462ae454e84db06b22ada231c2e500aa0d4e703807486a30ae425f804909ce05f415b8bb506ee0c4a100c02b005a2a220f0c1dd02fa2bf40018a7100be05f434484c114f20b843518a8109b629f41ac847514d61bd43758aa118ea0d4416041dd82fa2a1c58c8afd097e0a342f38413047e1024200814d15922ec40da8aed0cd22cd202ec2f91a9d000e0be817f000629cc56c8af51582014c264805d15f207740f08aef09da1bec31a82ca83c305f4539817f15ea077426485e7082608fc2048401029a0a3425f8ac915e2078437a8aa103de2bca0f0c409029a0a3420085e7082608fc25f8ac915e205f4539817f15ea08040f08af684031b7457941e18812053414684010bce104c11f84bf15922bc40228ab1005a1aa457941dd85e20b945778af109c21a2202ec17d000629cc56c8053158205fc57a8c3f0cda1bac31a86f500ba381457b80451b4e2ac202ec2f915e500a6015849d1bb9000e0bf8003005207845718053177619b431a81dd160a00c402e807483bb05fc0ee8ae283c3000c262802903c211d427582f705e20b9424e8201161e07760ee8bb084032b7c56d8add1bfe2b920f0c6f50df21bec37583350c6a2eec55f805103c2080416581b517622b6a0eec1b50cd100a60bf817d14f629c45378c3f0dd61bd433586d703be13240be84eb08ee166c1e18a78800705fc0be8003005229ec5388a6f1502132435084e10dd61a2437a8a750d0e) (ReplayFast.packedGroup 6 0x4e0488291051a004c1c88d8b07a10806009827a83b30764205820088f31154303427d849209f223bc2750c1911d6221818088cb13fc2ea446390ae0f8c4354461888610fc43a444584de14dc05786c087a3026442341d983b20d9e029827a83b314bc1b3836d08423ca429781d906ce0db421087ed088604e42348215067d0d9e00981d9108e0d9c220801303b2211c20e84690dc2358c4238e2b0f210766765801306da14bc210802503b108062198200875b36f46dd4391804a224a0ecc80b1e52224a0d3c8b7026500860ff82451dde356200dc25f07a1004e1d681d90026117c00d8021016e17fc1c88159004a20ac14f8ecb04923cfc210881f102e10fc1b384650dc2358c0d381268877098413f43ad88be050470e83ad01f603e478143e984ee366a147c0af0de1004e3cd877307d21d1408e8013051d0fa6600865507af358c6e343ad803600841d0c45d04ee3b621cec0af1db50a4e3298614851f178c269417b851e0a4c0bd427b84f621ea1aac43906a909ee0ac827b10450e5e72386c707410e4627f8dec870706240588ca886b30f1463f41e1851a0a4c0eec4370761069e40b809d0ee9067e2a280a680ab119c2348f3f051e0a341b1805483030dc4234414784f620aa009c053100205643f3828f00260a34010880509fe0c44186814706c61fb405083170132060421b81dd101506061fd80531002110420c828f05261fcc0cf83e30301067e146846515222e5c36f8115033e190a029c053034e13fc0f084330671078602981a709fe00944438053051e0a341bd830f034e13fc24084930a92360c2f9811504b207842c4435585220a346bb4339804a221a199c433064f115423941a7864e014e0ac833306720d540d385e100a50d5608e8e0286730ccc19c8aab06722ab40d3433382b20ccc23984570e961dd400d8021016a3ac4056834f812e2df2029c05310550cce219802510550c9e147828d06f60c3217fc58b0bad08fe22983da83032af43fc4179804a202a0acc23f02320c9c0ac8333064e08fc147828d069e33a4176810f022a344c6368c1d030205e464b8cb103760bfc256434f851e0a3416a82e119fa043c08a817918be30546168cb086670a3c1468f5883c30a3414986aa82b30c9c1f383bb02b2078443d829f004a21fa193c23f051a0ccc1a78185064d0d4e219835188a611ca1a7c23f030a34ac19982d7051a0ce45f0854506b233d219cc01b1cd10cce147823f066605cc65a4333851e08fc199811919910cce1478333193608fc0c28d0b021e04546318c190d42354c380433382fa08fa193c32719d60b5c68c432785ba0b4c67943239e3e0b8c17c82ef19cd0b4622c841685970b541708b52853f15cc14682931df5078679d886507ca21420ecc45903c1072e1768b5a834f0a4414981a6804b0764012815982b20a3c14f81cb16420b5458a429f82b20a3c59182d51631072e1478291051a0a4c19981a788e211bc20b4159851e0a340e5836306650096146828f004a0a7c0d381d905960b9c0ac82f3030a339a165c159051e0a3467182ed030a340a0d3c1d902b20a3416d82d505c20614676415982b20a3c14681a6853f0a7c0ec82cb05d20b4c175828f16b2061468542cb853e00940ec828f1a020b6416b8b5f030a346214fc28d004a33ac147828d19ca076416e82df051a2d440c28cf2834f056c5a682db169d056e17382d516ad05661778158804b0a7c0ad81a710a2095c012801b00260a340108115064e0ed441c855d1cdd0a7e0ec823f851e0a341c841a782b60d8c14681a7047e1b846b1871d1ca2324c6ab8df901aa02442ae85171d3e38e43be429d840a3c7211fc1d9085a11ac23483e7087a110c19388571096078443041a783b20b441be414b868639720a4c149029618420adc1d902b60fa422081a71b8a1daa0d3c1a7092e123c244848109260a3473580af17c9069e3968363053a069c370846b064507660ee823f00a621440adc72d0645014e0ad81d9047e014c14f80130042028419c834f034e0b2a1a7c4711a3d0ce6009802102b60764050805306720a740d38655175602645918b211ac2080422b88471d161d4219cc0130042056c0ec80a1047e0a7c165c82f01320dec5d3423f847e0b2c0ee815b051e009400d8013051a008421a883910f6397427f865106221c9c6ab855d1e910b2e146829305950c9e14682930d7a321419c41e1851e0a4c6f941dd853e10b414181e103ba056c14686e11ac61c746498df90122145c1bb834483c3014c0f086e11ac61c7464983271bf1078614f842d0505077614f842d03c220f4234843d03b90786029828d0dc20a741a741dd851e0a4c234843f088620cc6f9884680a70a7c0e58257085a009400d8013051a008402981e103ba1b841418839062e383c1a1c099179d078602981e1053e072c12b842d10a220bc2208469067f393c370405380a60ddc0ad4339886a2e3a13dc28f051a141403f831083c3014c0ad8377071e078414f81cb085a17a4146843b04f6110423486e11ac61c747288d5707362c0c5808d6083c30a7c21683fb087a09ec23486e11ac61c747288d5706720e6c0f0433985220a3421e829f085a0fec13d84690dc21c746fc85171ac6324c048834903ba0264417427b853e072c146829306461cb4428827b171d014e19c805302b5))) (q (ReplayFast.packedGroup 6 0x30c4711439188b23b921b3c48b029e12540a981f103ee09d42de435f829e0534281818686ab08940f8434b812e1e1a19cc5a30b3a042c6d942318a3e08c430683fb080e360c1148514846308941188d83066b0ffc28a400782ca001a184c5b503d107160ff81c482b70c8c7a1815b05fb0b2c5a642c181ca3d120e8c1a9040a074214fc5db084a18e214cc2611ac90a461318bc50c290a36223836b05760d7a141c2630492350213dc3e706e611aa11bc31706d218fc35c8627018e0ca41ad8071052a37f2096c0e90259080e2588d8682f310fc0bc42018b6a16bc02f41fb849639f20f7c249158e09f20f5c0d51e0907a622c860683cf10cc22984731b6615cc7a28bef1866011c17e41e39ac61c747288d5f0bd5018e22a84330c16018c306407d884e036c1cb407980fa01e401341df8bee0fec201860b1ad60562031c4db1b06143403141d98b4e389a0ebc0691b41071e28684dd00bd06660628d33024d04ee6f58db3044e089409d86090a76042a0c1c24b1e2505e620d8466825f02b418b8369025d010602081c71b5d004e0098ecc82ef004c7804175802615a20b8c0131add059e0098e0c82cb004c37341598026331a089c0130b5504060098100821b004c6ca410b802615fa06cc0130a4d028e009856e80eb004c2834063802607aa02fc0130931009e009802680bb367c242831e80af11642d2860680a3018c617403f807e2fb2027c03d056100ee0ff8e3a805b10242f1840f005a017201bc5e50802178420785850b0e12ec1d840318e520682017c19900ae0faa014c4d50b79000e0148b290306000a014c02f16320a1c001800115ae051420485e3081e128c59182e100762cbc0148b3507b20efc5178a2b041614c427489dc805300bc58c8b2305c2000c2f18037009e2bb401885c103ae07a40518028806300bc58c8b2305c2131c1dd8031176d00de17084c700022b5c25185cb09de2ccc37b86f518862a8401b81ef1576043456a403b805e2c6459182e1098e000c2f284090bc6103c01d8aed09be014438481e702ee172c2e38a8716660eec6f78c5b0db9014600985e50bce00bc58c8b2300762bb45d984df029e0b84273800303fa10242f0840f166a0f641df8a2d1456173c2bc855d0ad212ec4dc8a25161e0e541cc8bff0346082c4ee403b85c2000456b84a300be00ec59a8de918b6133201dc05f00022b5c17084c7094613440b386f503ae2a840ac403180022b5c35786fb069500be591803b166a102411a823b081e00bc587803115aa0f741e182cd15da07ec0f189dd05da0bbc5948305150d00c6017803b166a00c45c68b2880632c3c00184c51aea043455d402f8076014427284d7165200c401782f9021e2a1a017c03b00a2139426b803115da00bc06c8a8680632cd45948aed081208d411d840f15aa0f740fd83c303c627a432280310b9d014601d8b3500022b5c204840f00a22ca425180751bd21bd4375810b15aa0f7461f82cd15d9042e01d805100ea000c06c8a87005e05c4576402f80022b5c59a8b29094637a401786fb0c6a353a06cc113000501d601d8b3500a22ca4262800305f20bcc5438b1b00c636c418481d5165e2cb4556863702ee1bd457686eb0332015c0b240518bce179425986b11b3d00ee00181fd00762ca414c820902f100ee270803b1b6a2a1a01dcb231b322b540008ad7005e0be402880750c6a1bec25184d1189e2bb2018cbaf1575000e0018b2901b2042c543800115ae382458c8d8f0002061a001cafd00022b5c0858a87045a08ec5918175166a000c59981cf0ba206f42a889bd0f8a19a401d82e315da2c3c58c84b30061000e0098175166a042c5438b2300022b5c01785e70bca12c40ec84990006136458c8de115d907660ba8b3502162a1c57e8b2301b2000456b814f15da077c33487cf03760bbc55d8baf161d05d606c850102f103660858a8704022ca40ec814f02ea2c64018800115ae2bf401781d7179a2ccc25d8b0f05e20b341dd82350bc2178c11d80ff15aa07d406c85ad0c662c8c51c8a37066a368c10183ed083e3c62100c1d9029e05d458c803115fa000456b810b150e00bc25884b316662c3c54f86650c3a0f84591417583b208040ba8b288403000456b810b1c122a1a0ecc1d700022b5c0858a87046a08ec57681f303e2366458c8c750cda18d46568b2282f317942f18e3482b3136c2f285e31ada171c1dd82c105c21404594410b95fa000456b815902f205cc57681851652132459182ed161e0c24596810b0c6d05e60ec815902f21534594417982f22bf20f0c47b0b79056657e8159030a2ca40bc81d982e62bb20bcc00115ae128c26484ef02171bdc37a8c430dd61c043508abb02162b520accb1b030a2ca41798b22828f0db41414053846e08a40e640258342350c600401380a605041b38159004a004c0a38338802705e4009845f040200940ec82650492078406a8f5483b3224c14f888c82f70924210805586da0f2a009c179027e09ec21081d902f611840098265051a118c02a86e90c563a12146c13f03b205ec009827b084205e470f86e90c560994742401384f6108443a886107c609ec0098d7d1525004e13d81790492004c09341d9827e08020bcc1d9102205e4029827b0842110c14684690dc2358c6e38772851b0d8c1b883550fd9076610081d902f1) (q (ReplayFast.packedGroup 6 0x2861d280a083d708341ca41c184be0e4a098c14f02a6083470c4065991211ca01ac03509161254098806503fa070410281ef04a20b042ae82930b7e0924324846b03d50a4e2298ef684a300d40328131038208140f7825110b210b469d877884a304c401a80650382109c0fe820503de0d2c79c41ef827e100a0f5c2491b4a07ba0e0c483092a161423088850f8a1cb44294065826200d4032888503d610b424184950b0a092413f81610d2e07046b1840080cb04c4442814f006a04c412882251e3a04fc201814d085a092413f806502c104c609f814f006a02841088395029a19ec245801902a604c42d28d9b0baa089427f81cd1b3e04241ef41318262223c1498764826309240a685dd02621d8442c87df0f1238846b18d390f521a5c05582228533025c04c8776806b00d409f829906560d3471f8738869b30043ae432b84922f12183c79d01561d3214cc26304c204fc39c41eb84c604fc3ae4035806a11540f5813f0142008c00c8c09020e084420182490532046c06a84c2853310b40a681151cf6074a0f7ce37107d07ae3c481eb107e0a643d441eb806a1e2422a824903d604fc1f88d490ec107ae218813f08e61d841b186e4810714f42a740658aba1a5c0f581d2806b019401a8249010607bc438813f060e1d9419588431c1e191c3298ea10f590a4e28087f50f1a01c461480ab0f5907be01a8065010607f4050814d026303ac2ae8f5703a503ae2168f1881070534050867b03fa09240a7815310da223c42c844904ca109c1c0813f0ec203ac04181ef044a07c43c480e9026219546b18dbe83df09942ee80a10492054c0a681cd01aa049432386530e52190c09983570c09020e447886d17a21f7a032c035014208440a6813f060e07bc03288710eca112c041829301d204c432a8d631c721e32041c14d014208440f7806501050a4e0a680a1042201940a781531c8608943d681cd01aa394432386531d4107be09f830701420924436888f0ec211241a680e903de03b43ef41ef829a19ec42c84270422053c0a98e43044a1ea40e680d5024a050e149864681d711240a78153029a163c2cc87df03ee07cc07482250262073432a80d50c4501961328249085a0192041c88f0fc61e3412f8e731c7101963248c2b03dd00d624584950b7a1204444826510ce11242448449110a10b439a82650492050c09f875d1bb60d34032864903de3ce434a80e901d612943298729081604cc70b86030f8a020c2ca85910a1200d2244c885029e054c0fe81f703e603a4112827304a21d743e28eed026109460a9814d04a11206444888510ce1f742cc8d3e88d711547124463849619042f54461822e3d12205c14f02a605341028e43044a09421ebc11d07ad102621c8ed68807098c12f873e8803394406a8f4487d70914123876c87af178c13b8d6a87a30f5c34b43758d3a1a4c0a3425d86ee3952128c1cd01ca39020e0c8850f8a158c42940e788a6039a050c2130141039e21783851a9a172c1ee40a18142042409f80d506ea039c12e825101ce028406a813f02120dd412e814d07a2070472887651ac6076434b873f07c307fc14043d184c63b7c782869684bb053c0a988070e82394432386531c7e359c12e81f10f9902861ba80e70142201c09f82518ec2098c6188ede81430dd4128813f0e82028440682711c7e19546b18e390ee102863a08011029a007c22a8e250f2e3bac05087e9015602645b88b6d03762dca128c375029a0704128826307a109461f581d907c2097c13087928383094434686971ac61c740df81c087d704fc3b243e184a211540ec83e11ac61a5c13c81ff027e1cfa1f0ce5d1c4a04fc3a643d1865638f471c8e5d0eed0cae2188e2506f2101c1958347012238f4649432b885a0caa1bac0e70f8e04fc3d98d370e790cae28b81fa860f098c132876483cf068c64740ef86ea11ca073c1e7027e0c1c1cc80ef0e82093c073820d0e7e097c13c86971ac638dc19540e783ce04fc077874107320c1c073832b872e1d32073c0110046026471b842b062e0da432686b90656145c6d9875301ce036c5c043998022007c04f40ef827e079c18380ef04c6091476a4397886638941bc8529187103be09f824f01de08343e682691ace39fc32a87e91ac63c9c1cb40ef8032007c05a80ad0022007c04f8771012e2dca02cc0ef00b2326a183c1fd03ce10cc0a7814d060e0e641128deb0bee1d4c2ae874103fe1cfc1ca8757070201f41f28747077301fc61b439983fa1d040ff83d10e7d0c1e0f383b9060e07646cd83991c5e0f821ccc33303b207f432a8d63073236cc2a38ebe860f0ee40f383eb07da10043b8824f012e0c1c32386530c1e1e5a200c3ed048a07fc3b780971ab60c1e0fe80110732048c06a830687db20340ff87e287d707f41e8c14f02a607c4087814f029a14040c343b983ce08946f5825d077238f41cb43b983ce09141128deb04ba0ee474883d087c313cc3e643d187320764723885d0c1e1e821dcc6550ca6358c34a8edf072d0e661cb81ff1c8e1f4a1cbce470fdd0e5607f83b883cf079c3db813f0f661cf41318e3d1c421db20f3c39503fa053c00881531bd60c1c112824301aa1db409f81090e7a079c0f880970f761ec45ee8122872b1ecc1ca876c860f10cc6d98573076a175c1d983071e950e5609f873d04c6) (ReplayFast.packedGroup 6 0x12661638da108f6002c159449785660caa240c2c7184a120224acd25078631ea222c4450ec5075627081d489270ac4157800b0c311116056844489070984131873a890314ec23c440b8f7a30f4434419d81621112031c2330456018a077c37b033a03bc1458289027e1d8c21983330ece1774240874f08e61014203843d08a61cdc241840b0ea912061a1848085530aa46e8419d890203bc216819d04ca34ec2498733027e1d3a249c0ef1c4a115c39b419d89261204077813f0e9e38dc6b1819d0e750d0e1b48342892710c419380ef027e1d9a0d4c1a90b2d124635c832c890303bc1b3c13f0e8503be1bd80ef06ce1204199880e890303bc240833306c6123e056826308890d0e14282891c6e10ac1a14445850e0a2422784448903098c227848f06ce03bc0568e3f0caa19646b1862709022114712829b0a520e5c20382591d1e02443e5812910bd123e143828906c6113c05684459b3a38fa1b3c451050e0a241b383630889102e21386831c410d9e1b3845104e2177471f8655084e102a1b3c0ef06ce10cc2398453080e101413884830ef61fc4245cd471c7d120e1508d450c42045479a8dc886cf03bc2418433105a20ec2b983671d0d12262c78010890702b422885dd1bf61954215840a89030a1c144836906b51116056835b0d8619746fd429f9c561dfa077c4450306120421285db05160a2414f880f08aa113c32186471cba1fac21880ee853f0a2c144827108a20a7c75e44818fe210bc240837b08e61154407448184e211442ed828b051210b46508e3e888b113c22240c185160a241fc865d0ca204cc0608126830710b414582890bb6113c1fc862b030511d618d810c888b20241248d488433116c619419b84b215d40cd405189c201420a7c0af04c20db4220814f0796051c10c8ca30dbd04e609c83f3088911861f6841d9afa0b02205c289051618e2201c52300bd10067968e4287e32724527856314c504e6137836d0a6e04e21f6c41d08e90fae1238f2a87af06245f843d187860efc62443b780d626ea1afcc4918a20efc626401180220d7a09dc0110275079600881e48673004419c40078022001a03cc01100f1071e00881c68403004410040638022018a05ec0110179004e0088012875b00442ab4177802205da0bac01102e905c6008817082cf00440b3416580220592183c011060d0566008815882270044089410180220402086c0110219042e008810a81b3004406c40a38022028a03ac01100e9017e008805e804f004401343a181ca0e6612e840d1a890e5629b838287270914795437588a6364a1a7c2590b1102ce72f85f8813f027464a8e2a806b36ec1d68d2305e22d92018c4531c49008e1e88caa803f0984210837504fd00662fc80310d29004600c8023092a120c248848b0166004400f8141013e00d43a087710f2e02ac1a740198022006400f83930ee21e5c04f8097016e02bc5be439380460e641ca8421072634f43c44399872a008c1c987a8872b008c01a87a30f0201ac5ea888104b60f5a1c9c41f00463c1c220836d079609846e187688703107c0a341f58b4206c40fa4373880e101431087a71a890d9e23981170e290d7e21b85731b66149428f85f70b9e089c27a8bbf00bd0d7627c8eb686af12c425785f286a310d444d83b6869b11641a643398b1a08342d385390a7605d42e8413b867215cc09d41c3848a070a10bc3d7042d0a3e1b6828e84bb10d412e42cb85c60b2a1a6c0ff0b710d2e2178350865710bc5f743078bc239c2111c69d044505c62f081708387097c0e14217823a39e20dbc217036d0a6613787fa8527083476e41e588b20804305417b836206320a7c26107e20fcc1ae867f0d860864725414d88420924795413181b63d52050c1ff1c59008e008801f013e053c0a68023087202840bd806b0a5217cc0988f2710ed073e08b83b0826315743df8483092a21342c481c502621f620bdc36d029e370c0a682490842006400f8f2b0f1a0f5c70e82590b1e1db41d080e901f207943b7415b888609940bd414f8142053a0a9c24900a9053e3fe8dc30ee1008e00c801f029a008c13b845d029e044476c414f829a008c22e827702b61fd42a1860c829b02840a040238046056c0a9814d0532053c12c820f039e16043fa857505260d7c2a683711e1e2e820a7c293060e094c0a742938eee1fa43ce84211a79053e1b88307029e0a3c3cb414f883a053c0a982931e621f2471681fd1c320fb2183c77105261cca011c0a100220064011801f00d61e0441c87bf0ffa053c0a98141060e38b40fe81ff1c321f62183c2610f45056e08a811900e202840ad8299060e032c195883506e601fc409432b86e20dbc03f8820860f0a64050863d1ac60cac18387bf1b8e1db2195c8350eee10847a043078c7a358c160c24f1c1d056e0a9814d1af502860ad80a11005056e1cc82c105021a5c6b1813f02b60fac1cb8eeb0532383c1838b7c85830284195815b05810cae0fe814f02a60d2c11281f3065607c21a5c0a10866360c2a4854b06a20d9c08787f482b709640ad432b8142122c24a80ff0b7a1154306854506650b063ee81ff0f890a4e13282610f59056e2198d830a96152414d80a10916004400c8023003e1a2c78a829302322f246cf815b10490a4e0a9814d039a04543fa42518d2a3a120f7c2630e65))))) (q (q (q (ReplayFast.packedGroup 6 0x3be03e80c1050a0a1c0538e1d19d214ec196403b818201f413b80a108420a1c144803b08ce1b7c07783610fee015e33080a900ad03be01d80ee80fb127c009c48f0142108414582890026110403e80f11122176c32186df03020a9c42240f180fa004c2478f271b660944422407d8142004c247844110be03c403e889081e30284210828b0512176c0cd864301e21c6c1cd8d5680fb004c247880f10be0284124807d031a077c09887ca81df0924050842105160a2410f80f0802703041f4801280af0db43164013802602840a5827b0b1e0a7c02b87f101de1fda14fc0a10faa03bc3eb405784920a7c13d858f0026015c0508e3b03fe0b2407787b9013a216a077c3e301dd0b2614f886f013a1ef214fc27b0b1e052c00980570142095c14f843f0fee3a043eb429f84ae176c050842105160a1c144819b01e2190c31c80d506ce191c36f871b0d96355c16488490faa0f9c1e68e3b103203a40fe8ed084f73874060414b970a030201dc4410141004e0a5821b002620241248057018211746048e810fc1004e02b80c11bd62e14009868b04861f443f5803b0f69086e050844101421084145828904f6190c10d833f014210840c0427b8142108436f8180829709ec180814b053d0c060508441054f095c2ed80a108420a2c14486430336191c36f871b01aa324c2348d570bda02441b1855d0a2e17ea14fc5db01820284210828b051220c421f80f10c86066c1f3871b01aa20546ab855d076a0a9c0b3427b8722030202bc69d0d261a5c6b186950d9203040508421050a0a2c143828904f60dc402b80a71c3a0fa42c7829f087e2a4c1e6864308d20d9c0748b17161a3c8c0618c0b06022a1214fc0c107d22124723840b08720a7a02bc0a11012216c7a9805710dd0dc634a80a108420a2c144837084f71a5c6b1869501820284210828b05120e44248827b06e3176c220864284f71a7434986971ac60284210880910de0924791846d087e09ec04880d508d220a41b186851c1e21020a5c0a108420dc40a5421f843e0eaa115c459044a08ac3068dd503c90a9622c8385086e17842f98d830afa089411581e5054a1832251c4bb055d127e247888a892315cc21b80a1084237ac6d982250486049406a83b5076612dc202860b0c1a14340ac40c181820502232c58f08c9123e050842105160a246e984838dc2051a128c0a108420a14144851704a10f2621b80750be50a7e14f8830865b364c05d806918150c262d38c09080a06c4610858d0a7614e40858ec300bd06c60d88dce83bf09843d7825f04c21e545c28482831b15ac70985750422042c2d485d0813b178461e8e1304b215d41fe83fb0a4a147c0ef8159045e0634303853b021501f6050828b10be21cc1f1878f013a211421c8529187a17cc2ae807d0f9502760508421050a0a2404e8e2b0c9a192c35c86c5065a0c2428b80db1c261f2a128c78f013a094471543c7842215ec167c5010bad0946248864c838f0044292851f030716a42cf805e8143030443c8251106e0284213842d109e3c9c43e40a181821ffc0c180a111060a2414585dd038d094606087ff03060a2414580a11106177421581c78c860994128419b85160a242474183818202842268882814303043ff80c110f20304050875b078e213c0c1887d038e1f6c0cd87c11c8e191c3298c010f49071e16780c1030621f40e3886301421d6c1e3884f18ee1f042ba82110ba10b3e06081c710c602843ad844b05160a1c2c785a7059e1f6a050c0c1030621f443c8b851c3a1f6c2ce85a304be0f2441b810b1c261e0c05087c0879303040c1887d10f22e143ed80a71c3a0f1c42784391d8a30f40ac87c10a1a3bd40e243c78182060c43e813b10f10d86223828b050e0a2438886c9079203a460583c70152163c6fb8360838f127c22c80c10c1608943ff87a5038e03040c1887d0bee10e441b85f50182145c04f8782838f03040e3884f0ffe185c3ed818310fa15740e287c10aea21e20e3c0c1093e11643058233044a07a40c1887d0bc60e1421b85f71b06105c2be856d038e3552250c50f1b0508c629c8230893f030424f449d870a11741ee439181f60e420c1c0c1030609dc22e860b0c1a163c297849d10c6127e2d28878830703043ad80c103061ffa24ec42d0bb60a2c1438289088e1a3c24e862701d23a741b0449d885a176c145828705121b32080c45b020204f2167c0ed1ab20b3c1e6449b98160864034808d016d0e7e43483e310a90d9e3fb83e30fe10c26142828b08360e7a099c53b0611015e2d280c110fa0a1c14480571c3a1eac241852f0ec6110405883610e5e04ca0cec53b00ad05e613b866081df0a2c143851b1afe05e2060c0c106ce030407787e506d61e64136819c82970a14144814a892b0c6402f448f9ca210b434144459e6a36821d8c45318950d0e0868027055a0ec21a0c0431881030607784a10182209c09f849c818303bc1a1843106f211ac7128407087a115c06085291e4e3b141a08396818303bc24a8263088a126c4148a3b04960302222c263091e0dac222448f84c6092c24785db018310b4060449581de0a1c3a4875906d6342468f8c25168212521a1c0ef0686205409f849e894304fc229834301de389440a849f8e9e098c3cf836b033912761b5849c86833c941a0449d891e1d7a24dc48f0e91) (ReplayFast.packedGroup 6 0x8c40ac8ea700bd0af62d28d9b033a06e4117822503ca360a0d7c52904620a6c1e482250a76182426a854e81bf089c1aa40d3835e037c06942ad9d52001a154c2311c3a029c26d83c883cb147c292810b03060e2a03ac231057a01d20c8c345068e0ab418d80268267358c7a0812307ea0642086c027021a0aa2042c23109420e6c0f282010ada3c4203ac231079201d4292808502150386099849081bb0374070802689430e1425044238c3e27321b2c6011c8d02160b28084850b108c18b83650509132621783b283c7095c0f144c78a5e11da262c42d1a75130e0858d82826f04dc71544c188563c8a17ecf2106460bf21d3c3e5074d0afe2d28478857b11ec29d800684f70af415f827a895f025c48644ab8576274a103c5751c26081c292851f0226174a10ac2151c1d00466d980110a4a147c08944a98a6e22a2250c4370d320a92187c295061d0f2e12f83ca87170e2c6e7449f8c9e36fa0b5c16b07b10aa621b82a886cf098c1b341b18b4206c2101c5c90405088e1238222892308c412c849101460ff42fa852502160804741449184b2028c2fb448f931a087447c409b81363a8a245c28f1235071e0e38db28077107c01d431d8ad615e402f418b863a062a241c24f136911d633e81268817102c1ef40f7815e02b4454404b8212043c02580f685a3178c16841dd870a0772161c2c309aa0f7a236c3fb18d10cee1c5833a88cf16ec0fb440b871616fa1f6c5df14950fae2d9805e82f70e2c0bd416b82d60f6a1e9cc4f168607da1dac3fd07f606e45a183da82f716cc0bd4101815a02bc456401d803a003c77381008757175c1868313007a3cda1cfc2a306190d261fd840706910bfe38f82fe873708c4100805f0a7607a214bc9d713aa0a5c4e94399815a02bc4504391840207a21b3c26504be22fa183c4a1060d0d864618e47115d04a609488e6827304e4769414d867a0cbc0a641398b5204e21a8cd9f002e046a196c9f31c8e26ba0eac0fb08b6308c0ea83da8593026450241df8caa194c34a81de853f26fc06d8a28851704442ea4289974a2d8c05f8bf685071444774412982522362135c0ad115509764d98a1b0ac628320f5cd73189e07aa0d4c207035106e61fe866e8337145402f4197811e065c18e818282eb0994137826a829f0e2c1ee414d96ca2fe405f8ba682730e140ba818305563d1a07bc0fd01ed04a62b188b881ef03dc01340b3849e39fa020c025029a04e42948379053609640a7804101660e5c2358ca501220a840dc81290512297c14188dc8253066c48189370caa358c09441b9922e23145048a131d563a2a059c025029a04e41bc83971e6a3684712843d012211ac0a78041037202cc12e83d314550976048807106c20312059c0b30c7506e64628a1313ea02b41388c8680830a6c12c84330a5217cc1bc8ec51e4e0e5c65280410372010c15a84ff042601fc0c38391023504e60a7829f065a04e4144825d05161ccc24588d282732804462813914250a7e012814d066610cc2a2854b182e360a145c92d0272226212eca4311c2250404d83691d2909361268696829f04fc0a6c14d141e009403589c7029e097446d82631c7e19546b18a591e4e391c526425d932a01ac4e3824504c202bc49e8189012e097452e85dd0a6e30145e580a10cf219cc0db425d8812387405385550a7614e402f8ec514b1053e0a68a0f147e0da404c8e370c9a18fc74c8994829b05041b3814d029d07ee648825d07323cd423a414d88420db40a6414f86ce07ec053852f1b86053c478414d8bfa0fac0a64283859232aa126cd631c6d0646339824504c206240c8824c80470994011414d829a2502128c4e30b8d087e1418e1683bf092c0df8dda804b009449f825111be077c53083951331077e0128251043e077c2358a4084a304fc10fc02514b6370c49f41df804a237c50882491332098473f4181849e049a077c249052103066b184828167194c14f4025816600940ef80c101de1a543298729027e0d840c0828b034222920efc24b027e077c23582511d26087a128c25113090a1614b8328804b0a14509896f016604fc01288c4850b02cc235896f054e28020fdcdc3128102ce1b88285132a07ec05988da83f70a1403589c706e2265413081fb14ba1a7c0d041fb84c210b403589c70496058413f87330e5a07ec2ae869714b228fc52685171ac6059c6498e51055602441a840c184ca0302142c37104960e6c0ef828487370e6c132826104be266c4b18b85132d0e6e125828584fe0e6c34e427b84f60a121cdc69307010cfe19f83ec872305ac2ea4371941e0d9e4b7828f122d0d860568de6867f1b846b18e5c865b026404b892c82730da405681388603098c125827f05933aec34a42a7815e0da40a5c09902950a7e46e82631c7e23720cdc19b11310a2e71f88e08513099413188e0850f147438182868027197c004c01300110a1e00986d2850b004c36a427b8026186a128ce7f1149087e05988d284370dec19341df84c60984452419b9d1625020c0cdfb1802266a0a5cd35192504e645b8dfa82630c342708e5881df17e4346899a818309844cd40a184c206247188e2280fb0db409c405788420f2a01dc2571e55004e00980c100fa09dc05082870512015a009c03b002602841cf886907ce209c10d883b054203ba078c4e10659)) (q (ReplayFast.packedGroup 6 0x144914181842a38fa0bac2b1178600f459c4171886611ca0b5c5e50bce017a0b1cbdd1cb903d608980f482b714a4204846d0682132a0a9c005148e299c1eb899e82a3001448c8429142d05360028a30828f2e545d082ed174501464f980ad00a1051614b89d70956274c1f28ce480af286c48d8a0504ba015a09cc213059d04d60028a1480d70014035410d800a29240b18946820f112c14840fb83120a6207ac0f9193d03ce057826a81e3026448940e39a0a2fb418540d78346028a069c20d02261752068c1ed1dfd02de69a81808147062424f409d97ee2fcc1df8be6812b17542eb84bd02b1024e27d8377073d023623d83770139022e1228e3a807306746cd822f044a00e40f285590735022607683a6800f09d4118860d055a001c1fd85250be501f60788e1c80d305d44bb826713b5015615c830e80a327fc4eb8a09062e04d201dc435032100962038024803b098c00e40398b3e0e2a015c03b12a900961ff8306804712d42c240138072051400984ac803b09c41368976803703d406940058dfa001413b845d0bc6015408e81b5003605e407d834d070a0f6c00e849d00d2126c0d980b705a2022c21b84d280370db401180050082014421081b504b610fc00d8055004a3b9c01584690dc2358c1608dbf126100ae0468e1c804b00140208023014a01540da845f0bfe302c07c8111014602240cf802516923ad4189802a80a3008c002845d0bc6015408e843704620aa40538e1d042e17c4292853b075a0a0c7978109181500961f3818c80470154002802300fa05e2011c1b5004a096c00282770bc6015408e80951c3a008c6058ee71a0a2fb40494023836a0154002802504b6387404a843504ee11742f1811d08be03e407980d11cc212347318051004609042ff83ad02a2044425c800d02be061a04ac16704260d72049c051033e041a046c2770bc6047419c85c5014d02261ae816680a312340d98e48804b001402a80098a520aa2002c055000a010422d80fb18960094004805106da10842c7844308d231cc3708d631b820f1a028c055000a010401281b5038e014203ec38508b603ec1ed843503aa01a405b82a106ee0222004c02506da370c004405188b603ec625838507b604742f08437079e014408280d303aa01a4046810c80a3116c07d8c4b070a0f6c21b821907660ebc0718bb100a21c5c01fc16b022e061a004c4410011009602a8005004a10d40da804108b603ec1c283db189601f408280d303aa01a41508d451bb20d0c01f817117b60c6c770407d80aa0014020845b01f6312c1c283db004a10d408e8219005a37647a383cf03aa0db45a1814c804b010421a811d08b603ec1c281390a420c6411e400586da0094002843f036a002403e890708c224c203ec42100aa06d403e824f1e56051a03ec421120223f419f8c7309122422004c421036a24d4485841d08d100161b6842102a606d40028907049e2524795891a800b108421f84690dd218ac37186b30dc21c746b186df02a6015421a8321071e06d4793848308ea04940488093012a056c2ed8df90bd6078c28b84a506fe226c0fd8643052a142c28e86ff0e0a1c3412a80d7037e1584002807d04fa23b2002c78b1252002413d83e7000a0bea12ac90b11fa15942a88c7282b706d44a58909072624720a9c36d0049051e0da891308c223f2060cc791a3a0f046834057862e095202ac0c107c6006c02a842100ae051a02ac15307d2006c12280c1008210fc6e188ef0842098402a40c18836030400d4057848a1b843748d630c5610ec02b415382a60f2c0ad83e39b8624521e5cdc31275054e20d8153079603060608e46879706d46e188fc82a70f2c13284430836054a1e5c41b036a03047238e211215010e02184ca836b06d401d43c7923a397448943a18132025c44b43818ca63aba191c54b0be90bf663d8d250786347a165c099095d072e79082fd06460b2c0e543259a3e31ec1e08d08851f0b7c685428787fa30d2123cc6f078a3402108c40b07b5028e03680a28353207402f416b9b1e05aa01dc6fd003700ec00d8dc311d906562438680807700ec00d828f11f9063615d8d00814703c43858c8c8077006c01d84d90915027627d8e888077006c03e828f123d008e2098194803f1294143401b803e006c4ab801f013a00ec1b68022813b007c00d89a307021b846b180579b8e23d201dc2590462029c29d80a309a217d2012c43f1b81008e21082491e56370c47c401b8036007c01288eb003610846e38d630dc2008c4ad83e9027601044a983e3064900960c680410aea0844103809d068a3a1c3918969087e092402b401b803e00ec475801f0076256420f81a912b60fa45c28025129a0db400d41a984ca34ea01dc211092a091c0d48025087e00ec24788f91b8a37d41f383e30a2e260c1d089928353107c0d48969007634ec47c403b86da00ea123c8f7048e008c4d283e9078e2e14012899112ce10fc1b6841b0795136610884959cea059a00fc249003d0d1621c8c3c820f16dc2d880d9020d0d0e21a83428607083408d4107868a0c0c1558494801f003c005810689a7096c12044d18a7e029a267cb611e1a0b845ab44cd808e0aca248ce771e6d0fd63898ca6839f045c77181ce87930a145a384c08433170476384e104310d5621c85290be6159c14d82251d8a) (q (ReplayFast.packedGroup 6 0xa5a091c0fb0a8a01342f4800500220c2410585d70baa163c2d68c2500c608ac03d8c41022a09ba026c5451d3617a407d80050a8a137402685291d8a102421c856700be144410583470baa3cd42d6870a809b13742f480fb000a00442a28123009a16b42488130824717a407d80050416175a07dc53f0a861514219847306660d4c3678d830ace089c11280fb042601fc0c985d51b220f540f881ac81f710cc6c18243044a089c36785670a8615146d9847308ae10f41998353074a056c6dc852f0082084c2ea858f035a04b4074810f0456022c09b801d1c8a03ec32d86470e62048c302829e826f228c46588d107ae2252096c52f03e205cc115811b0116035409186470e2203ec451839d119503ee3948653003a394c302810081630734058409f929a23ec4d4809f134d02c66388c5705ae3182045c0971bbd018e0c8818d034602bc07d405184c6018c510403988d609240ec803912be014404588cb054e228a045c46b0bb61154045897901622482045c1d912be018e1248e7e80a3288c73f88ce80730e940ec813d027e00e44a888a312d60f8401086970082358c0318e4712f500e609f833306c60e940ec813d06aa00e409d8041011626bc4608c7700a1022e1aa813f074a022c45888ff026e26da045c1d9027a07fc04586970d2a194c133813f0266225401080ab008204b415e40b19802196c05882230706131c09ec9d3027a3bc445d413d827e0d0a071c2b30b9a0ac205bc0b704ba098c0718e3d1c8d038e1e380e304ba295405b81df1c5d02de1e380b701c704fc09440b7939e34dc12e4009849e09241414005865202dc0a0800500fa01ac0bb8009014e387414d8409026a372c2978555048615741d782790b861a5c0bc8d6301520f9c05082750532071411740058426140407183770812157414d8225068a0014005807b027a061c3688d96827b002c68286611b4205545d881cb03390016109850101c610242b3829b04523b141a285291b5e151440e805f000a1b440c34005853608a42948345042614040e080e30a8a20747628377056a0d8c1aa81c3048608940388077021e17542c78183008206fc0488bed019604f431d863d0c7e10f43948d630d360f9c002816503c5001613c8e29000906fe6bc8349037d038e14d822506aa3b1429484391ae2175462e866101c6060a05bc141016e0ca20e0c2130a023afa05bc0b70426140475f81c105520a941838099061a10ac32686b9050a0a841228236838302dc03582130a023afc0e0834d07960c3c12f8d630d2e388c12a41c1816e070410985011d7e0b046b18697049a0f84185424d813202dc0e082c11ac61a5c1e4824d07c20d0a126c2c10c8e1c441098e870aba15c40e2816706723bcc1c541c180d6084c2808ebf052e0a0c14a80991c6e0f2432383b70e223a1c2b8816704f63bcc01540b7838204d41c78099049a0e2c2158369015e02da126c24d07c1070603e806b06da0a5c0e08282865301ac13e833f055a0e6c1f08697012609aa122c0af0429090604c809704a9034606882408267091404b8132861b01ac1608282854b111c226837107d2078a147c31706d20ca211dc06b076508ae115828f04760a945ac41cd839a0ba416e8c5483c311fc0f04195832a36220bac37b09fe0c342ea871f1e79051e1b7809902ea051a201c3ff092d03c604b80f087ff0cac0238f4484df09bc6078c1b05da3062137c26f183e0b54609426f85c209ba1f8cba9172e0b5c5ce426f85ae30420e1c1c3042a09bc0f141c384ca09840da419d833a0a840e1834287df17742ed81c687cf00ac72382fa87c7109c50f430f81b6109c1874365849206d413d8365059d036e1248e37024a0a5c06d830e87a314ac20143cb85520a5c0ff834c87670a0c183872d05590c6e01e8c6685ef063c158803d02350ae615c8cbf19820bcc66142b9857233441748cd685730bb41738cd2854b0a3c16e8b66851f08ac11d82f305b62d6a11dc2f705ea0a3a115c4cf1e1a0be41718d0284030f4466641fb877e0f0464041cd98e231941698c58800308ec00081cc837f0c6c76c41658e221ca4224826f0a6e02bc146860508ca0a8203ec13503f6092421d807d0d29024e6b18249012e38e4099827c80fb05dc0df8617008204d40fd8e93071e194c3888ea105723b2470e80a700fa02a4297853902ca024c146814c837f01ac1d94177826a06fc0fd82610b25018e1c284330bc2114c03182a50942105c287822b040205dc23c84dd1b6d00160028422878f00141f843b7800a0eda1d9c00513d50ebe0028e6c875b00141f743a7800a23ca1cfc005114d0e6e002899e87270014523438f800a29121c5c00512c90db600289ac869b00144f24343800a277a1a0c00513b10cfe00289ec867300144f7430f800a28f2185c00513cd0c1e0028a0a85f700144c742d1800a2942167c00514a50ae600288e2855b001450b42a9800a280a150c00513ed0a660028904852f00144e04295800a2712141c005136109f600289ca84f700144e64275800a243a135c00512890956002892e847b001448c422f800a24e210cc0051285085e0028986842b00144b841fb800a26720f6c00511c907960028a3283c7001450c41c7800a299a0dfc00514c906d600289a0836700144a341a3800a28d20cec00513750646002897c831b) (ReplayFast.packedGroup 6 0x2d720dccb7516f205b45bd41b183622e5c09b8b9c836305340b68b92835f0a64117872104d506b6007823a83530db4396830a8347114c289419d803a08fa0bcc35f02f233241e28cd882f30f0410040b582f202d20cdc37b06a505e60bc83591a59064e01e80e2832311dc731418d87fa06e45a1823e818f02640568369018e18ec31e86531ac60602067c42f019d060e67d80fb1a4d05e61e083bf190500be177802e82eb0bc4017416d85da00ba0b4c36f005d05961b5802e82c70bac017415b85d200ba0acc2f5005d055e1f2802e82ab0b94017414f85c600ba0a6c2e1005d051e16f802e828b0b74017413d85b600ba09dc2d9005d04de16b802e82630b54017412d85a600ba091c2f9005d02f6179802e816302f4058408981320222089c2130771009620a802480d325a40344001845a000207ecc45188e00d207cc4b3099901b607c845900da11cc2a282be80db03e415f84590b4a0ff40dc83d900da36c427f828a81f70b9c01740f987d2050207ac2830682079c18340e99b060d3c2f940d38b3e053a05ec1fb18fa0f1469440b59a2a343463583df07860102058cc651a160f0c688409f851a00ba045c28709960d1c1ee831907d501be272806f06e9022604b8934806b00d418a802e80c710cc035405f857600ba028ca570ac62742026c5031d35010e19d80d880730c4c115802e8067072c017c039008627f401789f51c22366c019402f80720a8402189fd08aa00bc2638051007201344fd82571c1e191c3888e5b12d500be09e8051064200e402689fb00be00ba028c03913e20a84021846b13f9010e01c808900c6157402880390542022c712840508ae363402180d5180d022e226842d00c6157401c82a100a210bc2ee89f11c2a397418b864d0ca20fe435c837f18760a3a031c03900c6022602689fa80cb114c1c2834b066e0772031cd570e36194c02f804280a300e41508051027e230202fc039027e0a82028c12b00a219540214051807227cc2138d631b7e2442025c0990ce1010e01c8e8b118100e6019804b008604fc01c404b80a2012c77888d080a3012c0288265085a34ec180889480a3013402588cf124e0e544c0404b827e010e0258043031a0edc71c8d630d2e3b7a026c00f0065012e0f2800f0299010e1308190806727e41248043147200cc4668451052225fa021c0330086233402889f8808723344fc8e2f0cb218fc32a8d63015a010c51b8925012e38840648a2706c606ba021c8cd1a6e27e2019c13f029900be4f881631181008615782b50086389200ec3fd1e9500462298064801f084c00784f509f217a400e8005086600442a68473080e15243678d830ace08a40cd400f8bd200740028063086604fc1d280111d7e1c7c2eb85d50ae200841bc80a5055e013401980e90212366408781cb0116003c020818301fa147c0c58d83016a012c121816d025a00bc323813707020a7a007c3bb04a2003c05e40338bd2007400285d50bae15c402680631d7e00841bc82af08de02941b1858f0e3e04fc1d2809f0082309412880b1023601c42a585e9000a10cc6c1824301a609bc07a803307e2017c1658269011100ce1f2803301da05144d589e306ce02ca07ac3a1019618f431f8d630d360d841f883e5117a0f8445a40d381163a5c09640b1822a01140c3409f80c617a400e800508660e9400881830b52147c6c182290a2a10341ed8db506a101361188158806700cc62c82d518c900ce1d682e118a900862f4801d000a175c2b885d50e3e3afc031813f074a00441a9804d0a9e0ccc0208251184a0abc28b80d3004202e407a80b1006605f40e5403385720294020818700e20454019826f0376027c0768147116503d605c80a5011604dc05580fa81a7003c08780bd9b5e061a010c5d7004201143c240218022153c28b80630bd2007400285d70ae23afc02682af0baa0d4c612871f06660944020813f074a061c08a80b9006602f409e88a312d600844a840bd84de0ae405881bb013e03b444f40638bd20074002843300220dec27f821b06a601342a7851f04263afc2eb85d5075602f40ba405f8132025c495402f814a022c5c18b8b170e2dfc5b68b89094e00ba026c0110a5201342a7401d803a147c29280d300be10cc00e854709ea042c7a581b080bf050400e820d0a3e149413980f901ea07d40b4810a803b018c008801d1d8a0a6c113822504522074089805e803b007409185710a02034a089c113041a05a40f94123802214042a786cf041a3a1c1be401d802214042a7801d064617cc1148334803b004400e843307fa062c24285010a9e36cc1038122803b00440c584850a02153c6d982071b0608a428a840d003a048e1be81230282045407c815700f1048e1be81230262050407c83028263005c1498d9282470c4479b8141041a03e418d401d8022360c121847d0a02153c6d9820706120dec157820b1b5216b47a78041027e048c0e5808b026e0074225812d0c8e194c726412d865a049c26083e2824708941138173021e07c207dcb7716de0f045bc40638ace06c41fe85f2809b13d427c801108120a6c2b38229035100462a185e901f6001400885250a3e034a008c04d0bd203ec0028011040e0c242a28123052608342eb85d50ae2163c612811300c61444115807102fa01ec1fa8c411e2e0ae405281bb028e)))) (q (q (ReplayFast.packedGroup 6 0x7600e80048043008400240d781c60012068c3530009032620180048023004400240b7864e0012059c46b0009029e1a580048147039c002409f872e001204ac3330009024e7a28004810f3894002407d97a6001203ac453000901a6217800480cb1154002406388ae001202fc13f000901461bc8004806711cc002402b88660012004c4310009001e1888032800b01440038005001201f414086971ac600aa028c009026900ae71c8218801300ac09c857b0012084c2ae835d001e05040038167000a01a41f7842d02c2001421682830682085406b823c804b0e3411f40179a4233bc0b68d1a802b005c1c2807500c600940f580ff07623d341ff832b0b76313c0328d9f04720054028832f0006068a028c32b1e8a0ffc229800300bd005e30b802502f607ac07f8007027e114c00b8119010e04541e983df0b1e16ec71280710326024c0288d2f1a2e04c467f40518252097404a821f00a1025605680c707d9005e07f801704120254086813b06363c6a04acc4f08ce367a00bc063004a03fc04a8117002e1534017810d0c26313c200409581fe082408d409382161b3a017c093005e33e40ba8d2a805f048c0178cfc8127072c5b4406381fe001c229834b0022067423985bb168610c40318d9f0192002c00b80e3006902360ac813d01f62d32035c0b70251017e0c782b3020a0ea2012c00703d603fc229805f004a10bc1a58c4b186616cc2dd8c4f1b3e005400580650236039406f806b0b0a11f411c8003079e0de418f4065870a114c07f8c4b085e08140e7811700ca033a012c20900be114c0f580ff02362ebc0468033006a313c23881f70b76367c00a80170392390c1198235079e00946c3847d1c4a0c7a046c093011a151c0ce408d989e199c26b81f7002e16cc04682028127114c0498c4f0cce07dc00b8d850405024e25883df07b616cc10183fd01d1017e22981eb01fe0634239811907a60f7c7a685b3012a017c1ab854701d1017e04a80ff02320f4c1ef85bb0b66063402f83d11b06089c112817303e1017e04a80ff02320f4c7a682f7014a017c049409581fe114c08c83d307b61044207840d07be16cc7a6818d08e607ac10181df06f20294698809383622eb2046c25900d5021e102811503a2074c112816f0539017e0078d30803304ac6d580b901360d8c00c84810082112c056805f154e2fa40438317025e0d6c1de86bf085618e2043c087003201046d5837912da2814750800f0caa281c6b18e391225021e00c80410136017c056844b1b5611541bc83631c5e196432b86270c4a027c1ad852f07e60fdc18b860708ee163c1e680ed12c203ac48640199b5601b41bc844f0032021c0778988810f07bc00c406b8866130a00ccdab0c2e0de400c806b12da25744ba826901c202cc4a7406b815a113c6d5837906c609b407881a6803336ac30b837904ae00644b68ea512b900666d5806d06f209b473f8a04800f001c0bb806b0012003c1f7808d010e025c11e83a7003206ca046c06b001e071c13582ad073606240498eb8810f324c3238d630cee1a5c043868d042a38cc11e40879926358c34b864d0cea10b40e1827b03c606d40d98279036e028a033c2b7006900ae015813500ce01ac004802b00fa070c13c83650d2a1a5c3948d6303420f9a015c06b00ce003c046808704fa09ec14180190055023616782d1060e006417d408780ce070c03580091c8e358c34b827f0359019e0a0806b00ce001c03681430009019e035845d04ee178c00380050bd2050c0b380a71c3a019c23e84f9011a07f406880870bfe02540c3408d80d6001c00280f500d6010400380050286059c21685e900120ebc13c86971ac6036c71c808d035e055c1174143885a17a403e83c7026a118c0d4413b827607340a7802f19d104ee5b48cf90276343a099c13319d62d3c0a78ce2826704cc017813b1a0104ce5ab813116bd047626683a908f6041400a8d9e820b11f4155831e819303241fe842f00eb01d40a040c980e602be0578cf91a3e058c5b440af815e33c40ac8b54815f03ec0178b6480eb0754082406387fa03fc1fd806b07ba10c4102842f05ee0f6c031847100ea00d410180ff040a313c0bf840080eb01ac07f818c800f047403e81431d1a050c035811d00fa03241b180070432358c0358143026638e41f380750735001e14c802b015e088405086970a5e001c04940c9828601ac08e807d01920a640158097015e18a411040c9823a01f40a182810286047434a86970d36194c31f8e2f0432050c04b813301923b3c1cf4143826a04765c28140821b06ec086814f02aa34aa00fcd571bf238e400f410d96ba344c0918d0e81a3047412d80d081d7050c6df409b86f60ddc04d85e9000a003c03e8241014a08245c8409b86f6026c0a080eb0aba3792075c37b06ee054404d837b06ee04ac0a9819f01d604340da409b86f60ddc0a8807d0432026c10b821d0735026e110869b0c7e026c10e838e8137026c1c94153801e001413581ed170a054a0efc3a30b050306060824707860efc63041dd97422ce40918ba283b32e6c0a68ba2839b2d540988b5c83972dac0b68b54838b02b446341c1838207145fa813d17d5071605e814d17cd07065f98be9028a2fea0dfc1bf17c22fa409b8bfa837f06fc5ef816d17d506fe098814d17c506ee5b48b6b029a) (q (ReplayFast.packedGroup 6 0x43400480010006014401e86a5056612ec0f08071021e045408c8059016a074c0bc81bd1172031c4e1400b80be002c00480b901d9002e0018065021a00240288001007a0acc2a2819101b50026000800904261754612810c8013046400180510bae002401e8388801300046228007822a005a001c001000e000c0078119001200940fc85d48013000c0008305021e01040b28324800700040018c4700f5000e0008041000600e46128b4103ae05940ee82891d6603bc1e180bf1689001e000800702220024612804102ca0bf2004c007023201ea003c009000e00041668da1058e311c6228b41001611ec0c3811b056a03945d8400780020104003800d0072043c05880c1028a02f4687400d8012001c01c803d001a02cc00081e1056a001c01c817d001a0024003803900ee000c05980010b82006c01d8331007a009c02f801301ca014c05c808e802700340038039000602cc000809f032a007408a80de801b34c4009400780120004020800309661524010805f00d202e40198065099603e40b2800d000d004e0018013030a01b40ec813d017a2e7a009c013002a2e6c0a78b38802b056409e8b3680272e845ce81471675002600080fd004a0614035400781ee0272001c0130006002402f8061000e017c07b81c080270614004400d812e00a2004c00300f5001e001807b001e14040124003888a000603a8087000634c401880a706c6017c00180a50a8a004c01b868b0002006407b88e702962352000c00700122ebc1c28003002a01d40068043005a0444000400d870a00240038baf019e002c0068075189636dc088805d00022a6c1d14037800e00245d783850006005403a8037007e010c6db8a9b0111010e5d780cf001a01a4763848509c2135418f83a3151e2a340a68a94807f001c001808517b207a2009c013070a001c00486a5002a01d406f80f9007d00c60048007009e01cc08680090062124c003c009000e004c01740078a9a002400980ae8007002400180130a0204442ea80bb0219000e00980030236002400a81390a022ebc00380450125000e02f8501001200c400140119192031c5034003805e000c08b810d0146035c0408bc31dfa2a0a004c0090426002404d8075010e029c071801105922814107836900ad007e12b80ad084a176c1388e8b177a39fc32a85350a62358c38e81490bd6157c00f4011802600240fe805f0172026c02d841905021a5c6b180f717f22cfc0618f228013140c009809b007200d4004811b01fe010c00880490125010e04d8039006a12fc049401180ea026c03e400981360074009809b006a011c0848039058a3994008807500c60024151816b0086009c06e811f067a022c02540638026026c01a80a7008e399415b847d00c6185c008808280c7004c04d8035014e2f0406c400f8232023403c80310082021c031800f001202dc28085d50172163c0e080f3020234fc1cc4097870e155406f408d807a013c0ed82b30aee04642eb4081893201d404080d7001a002c6cf805d08f60abc1d180c8811312ec25182b3001a002c24c805d01d1020608e818e80db01b45d0407b80f6347c5b481471a1d01ee03d8159029e342203dcb5d027a2d9203cc013188901b65ce81451751009601280e680d704cc046813300d62d440968b5880d704cc0a3816319c9016e03a8032804b009405e806a804b009409e80fb19cd00960368cec802f025c0548c1d1a260eb46874013806201fc03b807b021e046408a80d700f2009404485d70baa16a400b802700260c742a585450315004e2ea8b43001e02042eb80e107760bfc25e81730025005e08780168027025c062813102da332c6328c1b196e3274066805b002503160628cd718fa307c6858c2d1979031609b8d0e81131404012c07900fe005403b807b021e01d404484fd09ee151c2a08d9f004a0844013818b0721022608a807f00f6035c02f8088802f0e3400b8024815304dc0988d2a812f33a467c814d19f902260528d31017203dc0dc407980fe01d4019810f076901b60988d0280d7039c0a6816d19c5019e0358d4b00cd01ae0ae84fd030d012e0af8092808700240908d688047145c02586b50d76194c3288180802f01d45a18bb88023010c08a817d0046152400885d701d60384068810f00ea034c77c8053035612d42ae8033010e029420c807100be145c035806d0132005c31e8d6308e901b646b8a071266092404b80ad033101ae03685ef01123c64078401780e2026406580c502d202a40cb807880230344021811502fa008c07580e1021e004407a81d30a92017c03f806b002d03d625a8d8681c30e140704017802e060c05e815b19ed03b607b81be81d7010c03a803d096e01f603e803280871524021802300ea029c019808701d62f0408d80ff01b300e4049cd8f030d010e2a480348047152408c811101ea03b403a8035007212dc162816b0046040c06c8bd70085008e10781190426045c02f8035096e03446f8802301260adc77e80f700d62ff207ac1190a92029c01a8075010e3c2a077cbf502462cf2076c2c31cc903ae023855a81d301d41d140e781ce33ac672814519e5039e0738d01026e3462073c12d02b6342a002c17100090096012800481c7066c00240cf819e0012070c6ab000901be0378004806300c400240df8992001206dc4790009) (ReplayFast.packedGroup 3 0xda418b828f00e201541ad400b9c1e090c01580231b050016005805f0006026c4638a1d04e2001450d8257085a00340928e5d024e035450280910d0a007c506400d80be231c00486470ca6071472940058006002402f88c70136001448d81c504a6394c73f8655140a358c1b98e211419002e001809b0016001403f8503000e00d4037800d030e2ec4613868b00cd0036004824900be07f4104836704f203dc34a86531ca6227447488a909520282005c2491aba017c474826511ce131444e400980020102003c00301360132001c0070a9a000a003c001000601440038c45093200ba003c00100820434003800b00be))) (q (ReplayFast.packedGroup 2 0x41a005c009089600340018005013602540598975140e02ac0058614801b0014059800f00220b244b98c9304da0032008c24b0012003c00280b3002226240d289308023098c73f400f800a02cc02f800f11aa3a4c454400f80be231a005c6550cb2358c35b86270856002404c844b00be000c04d800b0022) (q (ReplayFast.packedGroup 1 0x46c0228112800b017c001809b000a02cc04a800d001222ac46b8e93119100260058263001a0014001809b012a02cc0048249001e39fc4c5400f8492) (ReplayFast.packedGroup 0 0x1800509fe000403f80070272084c2ea80bb1b22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20345 : (runProg 6 (evenMask 217) (s20345,get4 s20345 0) p20345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6135 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h39 h60 h64 h72 h76 h80 h84 h88 h103 h108 h120 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u87 := (R u120 (R u88 (R u84 Z1234 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1240 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1245 84) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s20345 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4536 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5719 u96 96),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z7175,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z194,Z4706,Z194,Z194⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6024,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),Z7386,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3564⟩,⟨⟨Z551,(R Z5434 u86 86),Z551,Z551⟩,⟨Z1848,(R Z6542 u108 108),Z1848,Z1848⟩,⟨(R u120 (R u84 Z2672 84) 120),(R Z7769 u108 108),(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩,Z3811⟩,⟨⟨(R u84 Z1031 84),(R Z5549 u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 Z2084 45),Z6906,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2991,(R Z4350 u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4570,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1477 29),(R Z5758 u60 60),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7307,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3328⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z5224 u87 87) u96 96),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1749,Z6118,Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z7535,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3620⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5464 u86 86),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1924,(R (R (R Z6650 u64 64) u108 108) u128 128),Z1924,Z1924⟩,⟨(R u120 Z2763 120),Z7805,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3876⟩,⟨⟨Z1254,(R Z5580 u87 87),Z1254,Z1254⟩,⟨Z2159,(R Z7009 u108 108),Z2159,Z2159⟩,Z3029,(R Z4394 u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1499 93),Z5805,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7328,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3397⟩,⟨⟨(R u8 Z357 8),(R Z5258 u96 96),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1789,Z6252,Z1789,Z1789⟩,⟨Z2575,(R Z7690 u108 108),Z2575,Z2575⟩,Z3684⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R Z5498 u86 86),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨Z1971,Z6766,Z1971,Z1971⟩,(R u120 Z2872 120),(R Z4210 u96 96)⟩,⟨⟨Z1327,Z5620,Z1327,Z1327⟩,⟨Z2198,Z7082,Z2198,Z2198⟩,Z3048,Z4451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1555 29),Z5862,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2440,Z7362,Z2440,Z2440⟩,Z3489⟩,⟨⟨(R u76 Z499 76),Z5302,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1826,(R Z6424 u108 108),Z1826,Z1826⟩,⟨(R u113 Z2615 113),(R (R Z7731 u64 64) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3759⟩,⟨⟨Z936,(R Z5523 u87 87),Z936,Z936⟩,⟨(R u39 Z2003 39),Z6857,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2953,Z4246⟩,⟨⟨Z1370,(R Z5669 u60 60),Z1370,Z1370⟩,⟨(R Z2240 u108 108),(R Z7130 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u109 (R u93 Z3141 93) 109),Z4507⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4547 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R u76 Z1447 76) 84),(R Z5732 u96 96),(R u84 (R u76 Z1447 76) 84),(R u84 (R u76 Z1447 76) 84)⟩,⟨(R u109 Z2320 109),Z7206,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u65 Z221 65),(R Z4726 u60 60),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6036,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z7512,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3582⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5441 u86 86),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1857,Z6564,Z1857,Z1857⟩,⟨(R u49 Z2682 49),(R (R Z7775 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3830⟩,⟨⟨(R u29 Z1044 29),(R (R Z5556 u60 60) u87 87),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z2116 109),Z6912,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2996,(R Z4362 u86 86)⟩⟩,⟨⟨⟨Z35,Z4583,Z35,Z35⟩,⟨(R u93 Z1486 93),Z5773,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2337 45),Z7312,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3337⟩,⟨⟨Z300,(R (R Z5232 u60 60) u87 87),Z300,Z300⟩,⟨Z1753,Z6164,Z1753,Z1753⟩,⟨(R u49 Z2530 49),(R Z7546 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3642⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z5472 u86 86),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1946,(R (R Z6672 u64 64) u128 128),Z1946,Z1946⟩,⟨(R u120 Z2774 120),(R Z7821 u108 108),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3880⟩,⟨⟨(R u93 Z1281 93),Z5589,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2180,(R Z7016 u108 108),Z2180,Z2180⟩,Z3033,(R Z4414 u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4651,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5810,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2394 45),Z7344,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3452⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z5266 u96 96),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R Z1813 u103 103),Z6264,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),(R Z7698 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5507 u60 60) u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1975,Z6831,Z1975,Z1975⟩,(R u120 (R u88 Z2879 88) 120),Z4215⟩,⟨⟨Z1352,(R Z5644 u60 60),Z1352,Z1352⟩,⟨Z2211,(R Z7088 u108 108),Z2211,Z2211⟩,Z3080,Z4466⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4683 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1565 29),Z5956,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7366,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3498⟩,⟨⟨Z512,(R Z5311 u60 60),Z512,Z512⟩,⟨Z1830,Z6440,Z1830,Z1830⟩,⟨(R (R Z2649 u56 56) u60 60),(R (R Z7740 u64 64) u128 128),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3764⟩,⟨⟨(R u84 Z971 84),(R Z5531 u87 87),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u39 (R u8 Z2034 8) 39),(R (R (R Z6868 u64 64) u108 108) u128 128),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,Z2975,(R (R Z4314 u86 86) u87 87)⟩,⟨⟨Z1396,(R Z5695 u60 60),Z1396,Z1396⟩,⟨Z2253,(R Z7138 u108 108),Z2253,Z2253⟩,Z3158,(R Z4518 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4552 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z1455 76),(R Z5741 u96 96),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2324 109),(R Z7250 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3317⟩,⟨⟨Z247,Z4731,Z247,Z247⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6075 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3595⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z5454 u86 86) u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R Z1868 u108 108),(R Z6576 u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2719 113),Z7785,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3854⟩,⟨⟨(R Z1116 u24 24),(R Z5570 u87 87),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2140,(R (R Z6991 u64 64) u128 128),Z2140,Z2140⟩,Z3011,(R Z4368 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4599,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1490 93),(R Z5780 u60 60),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),Z7316,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3352⟩,⟨⟨(R u39 Z320 39),Z5237,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1760,Z6192,Z1760,Z1760⟩,⟨(R u113 Z2550 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3651⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5478 u60 60) u86 86),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1956,Z6704,Z1956,Z1956⟩,(R u39 Z2801 39),Z3885⟩,⟨⟨(R u93 Z1293 93),(R Z5603 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),Z7040,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3038,Z4422⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4656,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1507 29),Z5845,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2398 45),Z7351,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3458⟩,⟨⟨(R u65 Z446 65),Z5276,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1818,Z6284,Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R Z7705 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3729⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5511 u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u39 Z1984 39),(R Z6841 u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u49 Z2895 49),Z4220⟩,⟨⟨Z1356,(R Z5651 u60 60),Z1356,Z1356⟩,⟨Z2230,Z7097,Z2230,Z2230⟩,(R (R Z3101 u108 108) u128 128),Z4479⟩⟩,⟨⟨⟨Z141,Z4690,Z141,Z141⟩,⟨(R u29 Z1569 29),Z5980,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2476 80),Z7371,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3527⟩,⟨⟨(R Z536 u12 12),(R (R Z5425 u86 86) u87 87),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1834,Z6500,Z1834,Z1834⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7747 u64 64) u128 128),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3773⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R (R Z5537 u87 87) u96 96),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u8 Z2045 8),Z6887,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z2983,(R (R Z4326 u86 86) u96 96)⟩,⟨⟨Z1407,(R Z5708 u96 96),Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z7143,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3202,(R Z4527 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4563,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1470 29),(R Z5746 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2329,(R Z7258 u108 108),Z2329,Z2329⟩,Z3324⟩,⟨⟨(R u14 (R u8 Z262 8) 14),(R Z5216 u86 86),(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨Z1733,Z6096,Z1733,Z1733⟩,⟨(R u113 Z2521 113),Z7531,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3616⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z5459 u86 86) u96 96),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u109 Z1905 109),(R (R Z6600 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2752,(R Z7797 u108 108),Z2752,Z2752⟩,Z3868⟩,⟨⟨Z1167,(R Z5575 u87 87),Z1167,Z1167⟩,⟨Z2151,(R (R Z7000 u64 64) u128 128),Z2151,Z2151⟩,Z3018,(R (R Z4379 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4604,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1494 93),(R Z5787 u60 60),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),Z7324,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3361⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),(R Z5244 u60 60),(R (R (R Z350 u72 72) u87 87) u103 103),(R (R (R Z350 u72 72) u87 87) u103 103)⟩,⟨Z1765,Z6228,Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3675⟩,⟨⟨(R u80 Z758 80),(R Z5489 u86 86),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1963,Z6723,Z1963,Z1963⟩,(R u120 Z2815 120),(R Z4198 u87 87)⟩,⟨⟨Z1315,Z5611,Z1315,Z1315⟩,⟨(R Z2188 u108 108),Z7060,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3044,Z4443⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4666,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1533 93),(R Z5854 u60 60),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2420 109),Z7356,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3464⟩,⟨⟨(R u14 Z476 14),(R Z5295 u60 60),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1822,Z6408,Z1822,Z1822⟩,⟨(R u113 Z2605 113),(R Z7716 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3738⟩,⟨⟨(R Z907 u20 20),(R Z5519 u87 87),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u39 Z1996 39),(R Z6849 u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u113 Z2934 113),Z4231⟩,⟨⟨Z1362,(R Z5658 u96 96),Z1362,Z1362⟩,⟨(R Z2236 u108 108),Z7101,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3105,Z4494⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4699 u60 60),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6004 u108 108),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2505 49),Z7375,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3538⟩,⟨⟨(R u76 Z544 76),(R (R Z5430 u86 86) u87 87),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1838,Z6528,Z1838,Z1838⟩,⟨(R u120 Z2665 120),(R (R (R Z7753 u64 64) u108 108) u128 128),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3797⟩,⟨⟨(R u84 Z1025 84),(R Z5542 u87 87),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u120 Z2070 120),(R Z6894 u108 108),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z2987,(R Z4342 u86 86)⟩,⟨⟨Z1411,(R (R Z5714 u60 60) u96 96),Z1411,Z1411⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7151 u64 64) u128 128),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R Z3208 u128 128),(R Z4532 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4542 u60 60) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z5720 u96 96),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2317 109),Z7180,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u1 Z195 1),Z4707,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z6026 u64 64) u128 128),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),Z7395,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3566⟩,⟨⟨Z556,(R Z5437 u86 86),Z556,Z556⟩,⟨Z1850,(R Z6544 u108 108),Z1850,Z1850⟩,⟨(R u120 (R u84 Z2673 84) 120),Z7770,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩,Z3813⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),(R Z5550 u87 87),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u45 Z2095 45),Z6907,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z2993,(R Z4351 u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5759,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2334 45),Z7309,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3331⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5225 u87 87),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1750,Z6120,Z1750,Z1750⟩,⟨(R u49 Z2526 49),Z7537,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3633⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5468 u86 86),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1936,(R (R (R Z6652 u64 64) u108 108) u128 128),Z1936,Z1936⟩,⟨Z2768,(R (R Z7807 u64 64) u128 128),Z2768,Z2768⟩,Z3877⟩,⟨⟨(R u29 Z1255 29),(R (R Z5584 u60 60) u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z7010,Z2170,Z2170⟩,Z3030,(R Z4402 u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1500,Z5806,Z1500,Z1500⟩,⟨(R u45 Z2385 45),Z7329,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3410⟩,⟨⟨(R u8 Z366 8),(R Z5261 u96 96),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1799,Z6256,Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z7691,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3688⟩,⟨⟨Z830,(R (R Z5500 u60 60) u86 86),Z830,Z830⟩,⟨Z1972,Z6770,Z1972,Z1972⟩,(R u120 (R u88 Z2873 88) 120),(R Z4211 u96 96)⟩,⟨⟨Z1329,(R Z5622 u60 60),Z1329,Z1329⟩,⟨Z2199,Z7084,Z2199,Z2199⟩,Z3049,Z4452⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4675,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1556 29),(R Z5866 u60 60),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2446,(R Z7363 u108 108),Z2446,Z2446⟩,Z3493⟩,⟨⟨(R u76 Z500 76),(R Z5304 u60 60),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1827,Z6428,Z1827,Z1827⟩,⟨(R u113 Z2616 113),Z7733,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3761⟩,⟨⟨Z953,(R Z5526 u87 87),Z953,Z953⟩,⟨Z2030,Z6861,Z2030,Z2030⟩,Z2965,Z4247⟩,⟨⟨Z1380,Z5673,Z1380,Z1380⟩,⟨Z2243,Z7131,Z2243,Z2243⟩,(R u109 (R u93 Z3147 93) 109),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4548 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1448 84),(R Z5733 u96 96),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2321 109),Z7219,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u65 Z232 65),(R Z4727 u60 60),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6052,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z7513,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3585⟩,⟨⟨(R u76 Z593 76),(R Z5442 u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1860,(R (R Z6566 u64 64) u128 128),Z1860,Z1860⟩,⟨(R u49 Z2687 49),(R Z7776 u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3837⟩,⟨⟨(R u93 Z1088 93),(R Z5557 u87 87),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2121 109),Z6913,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2997,(R Z4365 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4584,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1487 93),(R Z5776 u60 60),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7313 u108 108),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3339⟩,⟨⟨(R u8 Z308 8),(R Z5233 u87 87),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1755,(R (R Z6166 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u49 Z2531 49),(R Z7550 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3644⟩,⟨⟨Z724,(R Z5474 u86 86),Z724,Z724⟩,⟨Z1948,Z6680,Z1948,Z1948⟩,⟨Z2777,(R (R (R Z7822 u64 64) u108 108) u128 128),Z2777,Z2777⟩,Z3881⟩,⟨⟨(R u93 Z1286 93),Z5591,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2181,(R (R (R Z7021 u64 64) u108 108) u128 128),Z2181,Z2181⟩,Z3034,(R Z4415 u87 87)⟩⟩,⟨⟨⟨Z87,Z4652,Z87,Z87⟩,⟨(R u29 Z1504 29),Z5816,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z7345,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3454⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z5268,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R Z1814 u103 103),(R Z6268 u108 108),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),Z7699,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5508 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1976,(R (R Z6838 u64 64) u128 128),Z1976,Z1976⟩,(R u120 (R u88 Z2882 88) 120),Z4216⟩,⟨⟨Z1353,Z5645,Z1353,Z1353⟩,⟨Z2212,Z7089,Z2212,Z2212⟩,Z3082,Z4467⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4684 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1566 29),Z5960,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7367,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3503⟩,⟨⟨Z530,(R (R Z5418 u86 86) u87 87),Z530,Z530⟩,⟨Z1831,Z6444,Z1831,Z1831⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z7741 u108 108),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3765⟩,⟨⟨(R Z988 u87 87),(R (R Z5532 u87 87) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R Z6873 u64 64) u128 128),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,Z2976,(R (R Z4316 u86 86) u87 87)⟩,⟨⟨Z1401,(R Z5699 u60 60),Z1401,Z1401⟩,⟨(R (R Z2266 u12 12) u60 60),Z7139,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R Z3181 u64 64),(R Z4519 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4554,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R u76 Z1459 76) 84),(R Z5742 u96 96),(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨(R u109 Z2325 109),Z7251,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3318⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z4732,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6076 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z7522,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩,⟨⟨(R u76 Z599 76),(R (R Z5455 u86 86) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1869 u108 108),Z6580,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3855⟩,⟨⟨(R Z1118 u24 24),(R Z5571 u87 87),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2145,Z6992,Z2145,Z2145⟩,Z3012,(R Z4374 u87 87)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4600,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1491 93),Z5781,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),Z7318,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3355⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z5238,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1761,Z6204,Z1761,Z1761⟩,⟨(R u113 Z2551 113),Z7597,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3656⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z5479 u86 86),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1957,(R (R Z6708 u64 64) u128 128),Z1957,Z1957⟩,(R u39 Z2803 39),Z3886⟩,⟨⟨Z1304,(R (R Z5605 u60 60) u96 96),Z1304,Z1304⟩,⟨(R Z2185 u108 108),Z7044,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3041,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4662 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5846,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2409 109),(R (R Z7352 u64 64) u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3460⟩,⟨⟨Z455,Z5279,Z455,Z455⟩,⟨Z1819,Z6288,Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z7706,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5514 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u39 Z1987 39),Z6842,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2916,Z4226⟩,⟨⟨Z1357,(R Z5653 u96 96),Z1357,Z1357⟩,⟨Z2232,Z7098,Z2232,Z2232⟩,(R Z3102 u108 108),Z4486⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4691,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u93 Z1591 93),Z5988,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z7372,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3528⟩,⟨⟨(R u76 Z539 76),(R (R Z5426 u86 86) u87 87),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1835,(R Z6508 u108 108),Z1835,Z1835⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z7748 u108 108),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3774⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R (R Z5539 u60 60) u87 87) u96 96),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u8 Z2048 8),Z6890,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z2984,(R (R Z4328 u86 86) u96 96)⟩,⟨⟨Z1408,(R Z5710 u96 96),Z1408,Z1408⟩,⟨(R u45 Z2299 45),(R Z7145 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3205 u128 128),(R Z4528 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4564,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1472 29),(R (R Z5750 u60 60) u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2330 45),Z7259,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3325⟩,⟨⟨(R u8 Z263 8),(R Z5217 u86 86),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1734,(R (R Z6098 u64 64) u128 128),Z1734,Z1734⟩,⟨Z2522,(R Z7532 u108 108),Z2522,Z2522⟩,Z3617⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z5461 u60 60) u86 86) u96 96),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u109 Z1906 109),(R (R Z6628 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2754,(R Z7800 u108 108),Z2754,Z2754⟩,Z3873⟩,⟨⟨(R Z1169 u24 24),(R Z5576 u87 87),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2152,Z7001,Z2152,Z2152⟩,(R Z3023 u60 60),(R (R Z4380 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4611 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1495 93),Z5788,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2381 u78 78),(R Z7325 u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3392⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),Z5248,(R (R (R Z351 u72 72) u87 87) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103)⟩,⟨(R u39 Z1770 39),(R (R Z6232 u64 64) u128 128),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2556 113),(R Z7605 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3679⟩,⟨⟨(R u80 Z759 80),(R Z5493 u86 86),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1967,(R Z6724 u108 108),Z1967,Z1967⟩,(R u120 Z2818 120),(R Z4199 u87 87)⟩,⟨⟨Z1321,Z5612,Z1321,Z1321⟩,⟨Z2189,Z7062,Z2189,Z2189⟩,Z3045,Z4446⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4667,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),Z5855,(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u109 Z2421 109),Z7358,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3465⟩,⟨⟨(R u14 Z478 14),Z5298,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1823,Z6412,Z1823,Z1823⟩,⟨(R u113 Z2612 113),(R (R (R Z7717 u64 64) u108 108) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3741⟩,⟨⟨(R u84 Z923 84),(R Z5520 u87 87),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u39 Z1999 39),Z6850,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2942,Z4235⟩,⟨⟨Z1366,(R Z5662 u96 96),Z1366,Z1366⟩,⟨(R Z2237 u108 108),Z7103,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u45 (R u29 Z3115 29) 45),Z4495⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4700 u60 60),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6008,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3540⟩,⟨⟨(R u76 Z545 76),(R Z5431 u86 86),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1840,(R (R Z6530 u64 64) u128 128),Z1840,Z1840⟩,⟨(R u120 Z2666 120),Z7756,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3799⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z5544 u87 87),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u120 Z2073 120),Z6895,(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z2988,(R Z4343 u86 86)⟩,⟨⟨Z1412,(R Z5715 u96 96),Z1412,Z1412⟩,⟨(R u109 Z2313 109),(R Z7152 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3209,(R Z4533 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4544 u60 60) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u76 Z1442 76),(R (R Z5722 u60 60) u96 96),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2318 109),Z7182,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3237⟩,⟨⟨(R u1 Z201 1),(R Z4722 u60 60),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6027 u64 64) u128 128),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z7492,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩,⟨⟨Z557,(R Z5438 u86 86),Z557,Z557⟩,⟨Z1854,Z6548,Z1854,Z1854⟩,⟨(R u84 Z2674 84),Z7772,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3814⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R Z5553 u87 87),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u109 Z2110 109),(R Z6910 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2994,(R Z4352 u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4578 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1484 93),Z5768,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2335 45),Z7310,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3333⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z5229 u87 87),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1751,Z6132,Z1751,Z1751⟩,⟨(R u49 Z2527 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3639⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5470 u60 60) u86 86),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1937,Z6664,Z1937,Z1937⟩,⟨(R u120 Z2771 120),(R (R Z7817 u64 64) u128 128),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3878⟩,⟨⟨(R u29 Z1266 29),(R Z5586 u87 87),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2171,Z7014,Z2171,Z2171⟩,Z3031,(R Z4403 u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1501 29),(R Z5808 u60 60),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2386 45),(R (R Z7331 u64 64) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3427⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R Z5262 u96 96),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1800,Z6260,Z1800,Z1800⟩,⟨(R u49 Z2577 49),(R (R Z7696 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3710⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5501 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1973,Z6771,Z1973,Z1973⟩,(R u120 (R u88 Z2876 88) 120),(R Z4212 u96 96)⟩,⟨⟨Z1330,Z5633,Z1330,Z1330⟩,⟨Z2209,Z7085,Z2209,Z2209⟩,Z3050,(R Z4458 u60 60)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4676,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1557 29),(R Z5867 u60 60),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2457 u16 16),Z7364,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3495⟩,⟨⟨(R u76 Z501 76),Z5305,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1828,Z6432,Z1828,Z1828⟩,⟨(R u113 Z2617 113),(R Z7734 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩,⟨⟨(R Z959 u20 20),(R Z5527 u87 87),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 Z2031 39),(R (R Z6862 u64 64) u128 128),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R Z2970 u60 60),Z4250⟩,⟨⟨Z1383,Z5675,Z1383,Z1383⟩,⟨Z2244,(R (R Z7136 u64 64) u128 128),Z2244,Z2244⟩,(R u109 (R u93 Z3150 93) 109),(R Z4515 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4550 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z1449 76),(R (R Z5735 u60 60) u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2322 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u65 Z233 65),(R Z4728 u60 60),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6066,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R Z7515 u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩,⟨⟨(R u76 Z594 76),(R Z5445 u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1865 u108 108),(R (R Z6567 u64 64) u128 128),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2708 113),(R Z7779 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3847⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z5558 u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u109 Z2122 109),Z6950,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2998,(R Z4366 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4595,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1488 93),Z5777,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7314,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3341⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R Z5234 u87 87),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1756,(R (R Z6168 u64 64) u128 128),Z1756,Z1756⟩,⟨(R u49 Z2532 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3647⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5475 u86 86),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1949,(R (R Z6688 u64 64) u128 128),Z1949,Z1949⟩,⟨(R Z2785 u86 86),(R Z7830 u108 108),(R Z2785 u86 86),(R Z2785 u86 86)⟩,Z3882⟩,⟨⟨(R u93 Z1287 93),Z5593,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R (R Z7026 u64 64) u128 128),Z2182,Z2182⟩,Z3035,(R Z4418 u87 87)⟩⟩,⟨⟨⟨Z88,Z4654,Z88,Z88⟩,⟨(R u29 Z1505 29),Z5838,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z7346 u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3455⟩,⟨⟨(R u1 Z408 1),(R Z5274 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1815,Z6272,Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z7703,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5509 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1980 39),Z6839,(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u120 (R u88 Z2885 88) 120),Z4218⟩,⟨⟨Z1354,Z5646,Z1354,Z1354⟩,⟨Z2215,Z7091,Z2215,Z2215⟩,Z3087,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4686,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1567 29),Z5964,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7369 u64 64) u128 128),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3505⟩,⟨⟨Z531,(R (R (R Z5420 u86 86) u87 87) u96 96),Z531,Z531⟩,⟨Z1832,(R (R Z6448 u64 64) u128 128),Z1832,Z1832⟩,⟨(R (R Z2651 u20 20) u56 56),Z7742,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3767⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5533 u87 87) u96 96),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6884,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,Z2978,(R Z4318 u86 86)⟩,⟨⟨Z1402,Z5700,Z1402,Z1402⟩,⟨(R (R Z2267 u12 12) u60 60),Z7140,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R Z3182 u64 64),(R Z4520 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4555,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1468 29),(R (R Z5744 u60 60) u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),(R (R Z7256 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3319⟩,⟨⟨(R u14 (R u8 Z258 8) 14),(R Z5212 u86 86),(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨Z1712,Z6078,Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R Z7524 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z5457 u86 86) u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R Z1870 u108 108),(R (R Z6598 u64 64) u128 128),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2731,Z7794,Z2731,Z2731⟩,Z3861⟩,⟨⟨(R Z1119 u24 24),(R Z5572 u87 87),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2147,Z6993,Z2147,Z2147⟩,Z3016,(R Z4375 u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4602,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1492 93),Z5782,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2360 109),Z7322,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3357⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5240,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1762,(R Z6208 u108 108),Z1762,Z1762⟩,⟨(R u113 Z2553 113),(R Z7598 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3671⟩,⟨⟨(R Z750 u13 13),(R Z5480 u86 86),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1961,(R (R Z6712 u64 64) u128 128),Z1961,Z1961⟩,(R u39 Z2804 39),(R Z3963 u60 60)⟩,⟨⟨Z1307,(R Z5606 u96 96),Z1307,Z1307⟩,⟨(R Z2186 u108 108),Z7054,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3042,Z4435⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4663 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1509 29),(R Z5850 u60 60),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2411 109),Z7353,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3462⟩,⟨⟨Z459,(R Z5282 u60 60),Z459,Z459⟩,⟨Z1820,(R (R Z6292 u64 64) u128 128),Z1820,Z1820⟩,⟨(R u113 Z2603 113),(R (R Z7711 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3735⟩,⟨⟨Z883,(R Z5516 u87 87),Z883,Z883⟩,⟨(R u39 Z1989 39),(R (R Z6847 u64 64) u128 128),(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u113 Z2921 113),Z4227⟩,⟨⟨Z1359,(R Z5654 u96 96),Z1359,Z1359⟩,⟨Z2233,Z7099,Z2233,Z2233⟩,(R (R Z3103 u108 108) u128 128),Z4487⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4692,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1592 93),Z5992,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2490 49),Z7373,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3531⟩,⟨⟨(R u76 Z541 76),(R (R (R Z5428 u60 60) u86 86) u87 87),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1836,Z6512,Z1836,Z1836⟩,⟨(R u120 Z2659 120),(R Z7750 u108 108),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3793⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5540 u87 87) u96 96),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z2067,Z6891,Z2067,Z2067⟩,Z2985,(R Z4332 u86 86)⟩,⟨⟨Z1409,(R Z5711 u96 96),Z1409,Z1409⟩,⟨(R u45 Z2300 45),Z7146,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3206 u128 128),(R Z4530 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4565,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1474 29),(R (R Z5751 u60 60) u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),(R (R Z7264 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3326⟩,⟨⟨(R u14 Z267 14),(R (R Z5219 u60 60) u86 86),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1735,Z6104,Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z7533,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3618⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5462 u86 86) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u109 Z1917 109),(R Z6632 u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2757 u56 56),(R Z7801 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3874⟩,⟨⟨(R Z1172 u24 24),(R (R Z5578 u60 60) u87 87),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2156,(R Z7002 u108 108),Z2156,Z2156⟩,Z3026,(R Z4386 u87 87)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4612 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1496 93),Z5797,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,Z7326,Z2382,Z2382⟩,Z3393⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z5251,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u39 Z1782 39),Z6242,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2557 113),(R Z7612 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3680⟩,⟨⟨Z776,(R Z5494 u86 86),Z776,Z776⟩,⟨Z1968,Z6740,Z1968,Z1968⟩,(R (R Z2839 u87 87) u103 103),Z4202⟩,⟨⟨Z1322,(R Z5614 u60 60),Z1322,Z1322⟩,⟨Z2193,Z7063,Z2193,Z2193⟩,Z3046,Z4447⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4670,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1553,Z5856,Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z7359,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3467⟩,⟨⟨(R u76 Z488 76),(R Z5300 u60 60),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1824,Z6416,Z1824,Z1824⟩,⟨(R u113 Z2613 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3756⟩,⟨⟨(R u84 Z924 84),(R (R Z5521 u87 87) u96 96),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u39 Z2001 39),(R (R Z6855 u64 64) u128 128),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2946,(R Z4242 u60 60)⟩,⟨⟨Z1368,Z5666,Z1368,Z1368⟩,⟨(R Z2238 u108 108),Z7120,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4502 u60 60)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4703,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6016,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z7377 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3542⟩,⟨⟨(R u76 Z547 76),(R (R Z5432 u86 86) u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1845,(R (R Z6532 u64 64) u128 128),Z1845,Z1845⟩,⟨(R u120 (R u84 Z2667 84) 120),(R (R Z7758 u64 64) u128 128),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩,Z3800⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z5546 u87 87),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6900 u64 64) u128 128),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,Z2989,(R Z4344 u86 86)⟩,⟨⟨Z1413,(R Z5716 u96 96),Z1413,Z1413⟩,⟨(R u109 Z2314 109),(R (R Z7171 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3211,(R Z4534 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4546 u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1443,(R Z5723 u96 96),Z1443,Z1443⟩,⟨(R u109 Z2319 109),Z7204,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z218 u13 13),(R Z4724 u60 60),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6028 u64 64) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3581⟩,⟨⟨Z564,(R (R Z5440 u60 60) u86 86),Z564,Z564⟩,⟨Z1856,Z6556,Z1856,Z1856⟩,⟨Z2681,Z7774,Z2681,Z2681⟩,Z3823⟩,⟨⟨(R u84 Z1039 84),(R Z5554 u87 87),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u109 Z2115 109),Z6911,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2995,(R (R Z4358 u60 60) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4579 u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1485 93),(R Z5771 u60 60),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7311,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3335⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z5230 u87 87),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1752,Z6135,Z1752,Z1752⟩,⟨(R u49 Z2528 49),(R (R Z7545 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3641⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5471 u86 86),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1943,Z6668,Z1943,Z1943⟩,⟨(R u120 Z2772 120),(R Z7820 u108 108),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3879⟩,⟨⟨(R u29 Z1267 29),(R Z5587 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2179,(R (R Z7015 u64 64) u128 128),Z2179,Z2179⟩,Z3032,(R Z4404 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1502 29),Z5809,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7343,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3451⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5265 u60 60) u96 96),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1812 u103 103),Z6262,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z7697,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3715⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5502 u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1974,Z6809,Z1974,Z1974⟩,(R u120 Z2878 120),Z4214⟩,⟨⟨Z1351,Z5638,Z1351,Z1351⟩,⟨Z2210,Z7086,Z2210,Z2210⟩,Z3051,Z4462⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4682 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1564 29),Z5868,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7365,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3496⟩,⟨⟨(R Z510 u78 78),(R Z5310 u60 60),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1829,Z6436,Z1829,Z1829⟩,⟨Z2628,Z7735,Z2628,Z2628⟩,Z3763⟩,⟨⟨(R Z960 u20 20),(R Z5530 u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u39 Z2032 39),(R Z6863 u108 108),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2973,Z4251⟩,⟨⟨Z1395,Z5688,Z1395,Z1395⟩,⟨Z2247,Z7137,Z2247,Z2247⟩,(R u109 (R u93 Z3151 93) 109),(R Z4516 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4551 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R u76 Z1453 76) 84),(R Z5738 u96 96),(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2323 109),Z7248,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3263⟩,⟨⟨Z244,Z4730,Z244,Z244⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6074 u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z7516,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5449 u86 86),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1866 u108 108),(R (R Z6568 u64 64) u128 128),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2713 113),(R (R (R Z7781 u64 64) u108 108) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3850⟩,⟨⟨Z1114,(R Z5567 u87 87),Z1114,Z1114⟩,⟨Z2136,Z6984,Z2136,Z2136⟩,Z2999,(R Z4367 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4596,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1489 93),Z5778,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2356 109),Z7315,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3351⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R Z5236 u96 96),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1759,Z6184,Z1759,Z1759⟩,⟨(R u113 Z2549 113),(R (R Z7587 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3649⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5476 u86 86),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1951,(R (R Z6700 u64 64) u128 128),Z1951,Z1951⟩,⟨Z2787,(R (R (R Z7831 u64 64) u108 108) u128 128),Z2787,Z2787⟩,Z3884⟩,⟨⟨(R u93 Z1292 93),(R Z5598 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),Z7039,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3037,(R Z4419 u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4655,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5844 u60 60),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z7347,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3456⟩,⟨⟨(R Z429 u13 13),Z5275,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R Z1817 u103 103),Z6280,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z7704 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3726⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5510 u87 87) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u39 Z1983 39),Z6840,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R (R u120 Z2887 120) u128 128),Z4219⟩,⟨⟨Z1355,(R Z5650 u60 60),Z1355,Z1355⟩,⟨Z2229,Z7093,Z2229,Z2229⟩,(R (R Z3099 u108 108) u128 128),Z4474⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4687,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1568 29),Z5968,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2470 80),(R Z7370 u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3506⟩,⟨⟨(R Z534 u12 12),(R (R Z5424 u86 86) u87 87),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1833,Z6496,Z1833,Z1833⟩,⟨(R (R Z2652 u20 20) u60 60),Z7745,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3769⟩,⟨⟨(R u84 Z1018 84),(R (R Z5536 u87 87) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u8 Z2043 8),Z6885,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2979,(R Z4322 u86 86)⟩,⟨⟨Z1406,Z5701,Z1406,Z1406⟩,⟨(R (R Z2268 u12 12) u60 60),Z7141,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3183,(R Z4526 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4556,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1469 29),(R Z5745 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2328 109),Z7257,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3320⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R Z5213 u86 86),(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1723,Z6092,Z1723,Z1723⟩,⟨(R u113 Z2520 113),(R (R Z7530 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3615⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R Z5458 u86 86) u96 96),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6599 u64 64) u128 128),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2734,(R (R Z7795 u64 64) u128 128),Z2734,Z2734⟩,Z3866⟩,⟨⟨(R Z1121 u24 24),(R (R Z5574 u60 60) u87 87),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2150,(R Z6994 u108 108),Z2150,Z2150⟩,Z3017,(R (R Z4378 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4603,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1493 93),(R Z5786 u60 60),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2361 109),Z7323,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3359⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),Z5242,(R (R (R Z349 u72 72) u87 87) u103 103),(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨Z1763,Z6220,Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z7599,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3672⟩,⟨⟨(R u80 Z755 80),(R Z5488 u86 86),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1962,Z6722,Z1962,Z1962⟩,(R u39 Z2807 39),(R Z4195 u86 86)⟩,⟨⟨Z1309,Z5608,Z1309,Z1309⟩,⟨Z2187,Z7055,Z2187,Z2187⟩,Z3043,Z4442⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4664 u60 60),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5851 u60 60),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2412 109),Z7354,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3463⟩,⟨⟨(R u14 Z465 14),Z5283,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1821,(R (R Z6400 u64 64) u128 128),Z1821,Z1821⟩,⟨(R u113 Z2604 113),(R Z7712 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3737⟩,⟨⟨(R Z906 u20 20),(R (R Z5518 u60 60) u87 87),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u39 Z1993 39),Z6848,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R u113 Z2933 113),Z4230⟩,⟨⟨Z1360,(R Z5656 u96 96),Z1360,Z1360⟩,⟨Z2235,(R Z7100 u108 108),Z2235,Z2235⟩,(R (R Z3104 u108 108) u128 128),Z4491⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),(R Z4698 u60 60),(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R u93 Z1595 93),Z5996,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2492 49),Z7374,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3536⟩,⟨⟨(R u76 Z542 76),(R (R Z5429 u86 86) u87 87),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1837,Z6524,Z1837,Z1837⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z7751 u108 108),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩,Z3794⟩,⟨⟨(R u84 Z1023 84),(R (R Z5541 u87 87) u96 96),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u120 Z2068 120),Z6892,(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z2986,(R Z4334 u86 86)⟩,⟨⟨Z1410,(R Z5712 u96 96),Z1410,Z1410⟩,⟨(R u45 Z2306 45),Z7150,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3207 u128 128),(R Z4531 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4568,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1476 29),Z5754,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2332 45),(R Z7272 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3327⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z5222 u87 87),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1736,Z6115,Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z7534,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3619⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5463 u86 86) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1920 u103 103),(R Z6648 u108 108),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2762 120),(R (R (R Z7802 u64 64) u108 108) u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3875⟩,⟨⟨(R Z1173 u24 24),(R Z5579 u87 87),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2158,Z7003,Z2158,Z2158⟩,Z3028,(R Z4387 u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1498 93),Z5802,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2383 45),Z7327,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3395⟩,⟨⟨(R u8 Z354 8),Z5257,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u39 Z1783 39),Z6244,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2558 113),Z7689,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3682⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5497 u86 86),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1969,(R (R Z6747 u64 64) u128 128),Z1969,Z1969⟩,(R u120 (R u88 Z2870 88) 120),Z4206⟩,⟨⟨Z1323,Z5616,Z1323,Z1323⟩,⟨Z2197,Z7064,Z2197,Z2197⟩,Z3047,Z4450⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4671,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1554 29),(R Z5861 u60 60),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R (R Z7361 u64 64) u128 128),Z2435,Z2435⟩,Z3488⟩,⟨⟨(R u76 Z489 76),Z5301,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1825,Z6420,Z1825,Z1825⟩,⟨(R u113 Z2614 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3758⟩,⟨⟨(R Z934 u86 86),(R Z5522 u87 87),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u39 Z2002 39),(R Z6856 u108 108),(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2952,(R Z4243 u60 60)⟩,⟨⟨Z1369,Z5667,Z1369,Z1369⟩,⟨(R Z2239 u108 108),Z7128,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u45 (R u29 Z3124 29) 45),Z4506⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z4704,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6020,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7380 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3543⟩,⟨⟨(R u76 Z548 76),(R Z5433 u86 86),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1847,Z6536,Z1847,Z1847⟩,⟨(R u120 Z2671 120),(R (R Z7767 u64 64) u128 128),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3810⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5548 u60 60) u87 87),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z2083,Z6904,Z2083,Z2083⟩,Z2990,(R Z4347 u86 86)⟩,⟨⟨Z1414,(R Z5718 u96 96),Z1414,Z1414⟩,⟨(R u109 Z2315 109),Z7174,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3233 u64 64),(R Z4535 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20345 ok20345)
