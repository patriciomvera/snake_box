import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s23827 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966247473176) (lf 57349) (lf 57349)) (node (lf 990895282651873428) (lf 1153056753664835592) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1613893) (lf 8560118002699601379364) (lf 1613893) (lf 1613893)) (lf 16040911015)) (node (node (lf 10268778631) (lf 7896071241543333707806) (lf 10268778631) (lf 10268778631)) (node (lf 1400875) (lf 1044931880103510030) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 140750777352262) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7986815065)) (node (node (lf 96217938911371) (lf 109964048269376) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308953267) (lf 17181098006) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 9002983993249698086980) (lf 14430134419) (lf 14430134419)) (lf 3326247)) (node (node (lf 84023517546404981246148614) (lf 107761266884616) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 864792845495992472) (lf 134152767569976) (lf 864792845495992472) (lf 864792845495992472)) (lf 6510338135) (lf 3473789))) (node (node (node (lf 4630618117) (lf 7526983236581629083676) (lf 4630618117) (lf 4630618117)) (node (lf 1315106070263537668) (lf 6125057699778824273932) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12027736550504451858438) (lf 9076770951952484466724) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 7315693613)) (node (node (lf 11476770955) (lf 98967589650476) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292621) (lf 101165002326036) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 140753327489132) (lf 114912724082885) (lf 114912724082885)) (lf 17248936127)) (node (node (lf 79724190736521) (lf 10402988040) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460757) (lf 7674674279463350894614) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116164807) (lf 8560262136579375169606) (lf 135804116164807) (lf 135804116164807)) (lf 3440961)) (node (node (lf 118209782145159) (lf 1153012773199069192) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362575917) (lf 130855172161606) (lf 4362575917) (lf 4362575917)) (lf 123709823844560) (lf 6641539514444890226704))) (node (node (node (lf 1006706695) (lf 98966515908636) (lf 1006706695) (lf 1006706695)) (node (lf 1324114369164140550) (lf 7674737324360576057356) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 57730333745223) (lf 1107982276497424422) (lf 57730333745223) (lf 57730333745223)) (lf 1958119)) (node (node (lf 112710479093899) (lf 100067235512366) (lf 112710479093899) (lf 112710479093899)) (node (lf 11142112669538808283150) (lf 891809493175287828) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16040730827) (lf 9002947957855609290808) (lf 16040730827) (lf 16040730827)) (lf 3514795)) (node (node (lf 12013707411) (lf 16510050422) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 118758262374436) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288921) (lf 1153049061915164752) (lf 6510288921) (lf 6510288921)) (lf 3457357)) (node (node (lf 48932092846101) (lf 7305793433487435923464) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362592311) (lf 129757942218856) (lf 4362592311) (lf 4362592311)) (lf 7852597349) (lf 7084369458605781860368))) (node (node (node (lf 13355835527) (lf 94568603549726) (lf 13355835527) (lf 13355835527)) (node (lf 12416589989) (lf 108861181181966) (lf 12416589989) (lf 12416589989)) (node (lf 110514274869385) (lf 140749837828152) (lf 110514274869385) (lf 110514274869385)) (lf 16443654372)) (node (node (lf 7527046286980775231620) (lf 112162266251316) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 1153035863748902932) (lf 106114751783085) (lf 106114751783085)) (node (lf 44535388905489) (lf 1153056756886061112) (lf 44535388905489) (lf 44535388905489)) (lf 3490077)) (node (node (lf 99516339658901) (lf 1152999579059339272) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543159) (lf 13288996934) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 1153055660864077932) (lf 1810587) (lf 1810587)) (lf 3342697)) (node (node (lf 972878684850667668) (lf 8560226073697495678984) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1581121) (lf 8560036937906308562980) (lf 1581121) (lf 1581121)) (lf 15369543845) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 100065759117336) (lf 1204357) (lf 1204357)) (node (lf 10551816850382935736334) (lf 7674521151578461880332) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125907840344261) (lf 9076626836764408348708) (lf 125907840344261) (lf 125907840344261)) (lf 1908841)) (node (node (lf 9731907717) (lf 112160789856286) (lf 9731907717) (lf 9731907717)) (node (lf 15772000427) (lf 9002893891570336563214) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443769480) (lf 1098992670099800144) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7852597305)) (node (node (lf 10671480967) (lf 8265105220901695832128) (lf 10671480967) (lf 10671480967)) (node (lf 29140480991253) (lf 7231862349700968775702) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 1153049061109858372) (lf 65426915254343) (lf 65426915254343)) (lf 3391797)) (node (node (lf 87421443301511) (lf 127552476479496) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564861) (lf 114362363281476) (lf 1564861) (lf 1564861)) (lf 53332555800657) (lf 6641512492847125954576))) (node (node (node (lf 9463472261) (lf 6641602571436743295004) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 8560027917512914272268) (lf 15369347237) (lf 15369347237)) (node (lf 118210990497927) (lf 9003056033251550101540) (lf 118210990497927) (lf 118210990497927)) (lf 130307833233612)) (node (node (lf 1155085) (lf 105564659515436) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 127553281785876) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 7305793459875714990136) (lf 130306155323589) (lf 130306155323589)) (lf 16510730430)) (node (node (lf 114908697043081) (lf 936833944576983060) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759956) (lf 8707800033984021921814) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108004270019068102) (lf 8707908146763358076998) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3547567)) (node (node (lf 7896026202252887867526) (lf 972874285662797832) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 118761215164496) (lf 4094074909) (lf 4094074909)) (lf 843877) (lf 6641602564839673528336))) (node (node (node (lf 1543626759) (lf 105563585773596) (lf 1543626759) (lf 1543626759)) (node (lf 15503515783) (lf 8707836057283482812428) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874309) (lf 7674728331454972461094) (lf 57729796874309) (lf 57729796874309)) (lf 16577896691)) (node (node (lf 112709673787525) (lf 112161863598126) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524477583) (lf 7674674278363839266836) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730767) (lf 9002983986652628320312) (lf 16040730767) (lf 16040730767)) (lf 3293449)) (node (node (lf 14161436819) (lf 972891879123910736) (lf 14161436819) (lf 14161436819)) (node (lf 135802505322663) (lf 11812519974) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441666201) (lf 9076843038133824847960) (lf 119311441666201) (lf 119311441666201)) (lf 3318163)) (node (node (lf 84122774184073) (lf 8707745983091911983112) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228309023) (lf 135255768875116) (lf 4228309023) (lf 4228309023)) (lf 7852564549) (lf 7527136352371890192400))) (node (node (node (lf 7305658333200028598407) (lf 95668115193886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637880997) (lf 135249460641806) (lf 15637880997) (lf 15637880997)) (node (lf 128107668906183) (lf 1062957276011003972) (lf 128107668906183) (lf 128107668906183)) (lf 2023543)) (node (node (lf 25840603766799) (lf 117659824472116) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751783057) (lf 9003056024455457079316) (lf 106114751783057) (lf 106114751783057)) (node (lf 14027432137) (lf 8707755023276515573828) (lf 14027432137) (lf 14027432137)) (lf 3440927)) (node (node (lf 702645114753925252) (lf 8559955857719852957704) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825639449) (lf 15839133804) (lf 3825639449) (lf 3825639449)) (lf 120960373571738) (lf 3482023)) (node (node (lf 237595) (lf 1153035862943596552) (lf 237595) (lf 237595)) (node (lf 175926223028284) (lf 828759099465728036) (lf 175926223028284) (lf 175926223028284)) (lf 7047274535) (lf 86871619387416)))) (node (node (node (node (lf 80273610948740) (lf 109961363914776) (lf 80273610948740) (lf 80273610948740)) (node (lf 855771350710796430) (lf 101164465455116) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 125358017413317) (lf 8560172045895129923620) (lf 125358017413317) (lf 125358017413317)) (lf 128108541542600)) (node (node (lf 13490004101) (lf 117658348077086) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 1153051256509267982) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 1062968271127281752) (lf 1925323) (lf 1925323)) (lf 1693418338862694456)) (node (node (lf 1187857) (lf 117661166649416) (lf 1187857) (lf 1187857)) (node (lf 64325255864341) (lf 8781388851895389683734) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 1153055658179723332) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424567)) (node (node (lf 118207768879239) (lf 135249057988616) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564851) (lf 130855037943876) (lf 1564851) (lf 1564851)) (lf 1585320401457348688) (lf 83572547584016))) (node (node (node (lf 10000375941) (lf 94568469331996) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 891809492638416908) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1153051257985663012) (lf 1646665) (lf 1646665)) (lf 130307430383788)) (node (node (lf 42333143965709) (lf 112161729380396) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 135249863294996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 1153029269094957112) (lf 121509793800333) (lf 121509793800333)) (lf 3187075)) (node (node (lf 936828446616682632) (lf 1044920335768289302) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1499191) (lf 8707908120375079010326) (lf 1499191) (lf 1499191)) (node (lf 1108003719927611542) (lf 1153056757825585222) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260741)) (node (node (lf 13745439023113) (lf 1098975075229401096) (lf 13745439023113) (lf 13745439023113)) (node (lf 499741) (lf 135253889826896) (lf 499741) (lf 499741)) (lf 1925349) (lf 6715398548333900709904))) (node (node (node (lf 4764917767) (lf 109961632350236) (lf 4764917767) (lf 4764917767)) (node (lf 12416508069) (lf 82472901722126) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 9002947947960004640806) (lf 57729259970569) (lf 57729259970569)) (lf 16577880243)) (node (node (lf 95118293049477) (lf 7084369478396991160372) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384938639) (lf 7674728321559367811092) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 9003056044246666379320) (lf 16040648847) (lf 16040648847)) (lf 3457297)) (node (node (lf 29139004465171) (lf 792710509358055432) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925142) (lf 118758396592166) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311374549144) (lf 1153055659521900632) (lf 119311374549144) (lf 119311374549144)) (lf 3490145)) (node (node (lf 119307280507017) (lf 7674737322161552801800) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575583) (lf 135256305746036) (lf 12953575583) (lf 12953575583)) (lf 16443580645) (lf 109960827043856))) (node (node (node (lf 9739988966106397196292) (lf 7084360459103108497438) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637815433) (lf 7305649321597894688782) (lf 15637815433) (lf 15637815433)) (node (lf 128107132035269) (lf 140750643134532) (lf 128107132035269) (lf 128107132035269)) (lf 16577880247)) (node (node (lf 87420906365067) (lf 105565330604086) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953460881) (lf 11812388886) (lf 12953460881) (lf 12953460881)) (node (lf 14027399313) (lf 7969930296323065118788) (lf 14027399313) (lf 14027399313)) (lf 3195173)) (node (node (lf 810733705035423876) (lf 6124994647185017716744) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101717107974297) (lf 2097328) (lf 101717107974297) (lf 101717107974297)) (lf 6510321693) (lf 3449251)) (node (node (lf 1269907) (lf 1153040260990173192) (lf 1269907) (lf 1269907)) (node (lf 141300197744825) (lf 1044931881579905060) (lf 141300197744825) (lf 141300197744825)) (lf 7986798631) (lf 94568200896536)))) (node (node (node (node (lf 2483101701) (lf 1245208) (lf 2483101701) (lf 2483101701)) (node (lf 1351717) (lf 127552744914956) (lf 1351717) (lf 1351717)) (node (lf 125358017388676) (lf 7969885242734605287460) (lf 125358017388676) (lf 125358017388676)) (lf 16040943787)) (node (node (lf 13490135177) (lf 7084360466799689891884) (lf 13490135177) (lf 13490135177)) (node (lf 59926403915789) (lf 8559964871516177481748) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 140751985311832) (lf 44535388872717) (lf 44535388872717)) (lf 208914994659388)) (node (node (lf 44531361882121) (lf 1671244) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 7305658333195195957270) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 8707800060372300988486) (lf 119311441748119) (lf 119311441748119)) (lf 3473723)) (node (node (lf 118209782145171) (lf 792724803009429512) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466523) (lf 114362497499206) (lf 1466523) (lf 1466523)) (lf 141302345474265) (lf 7084252365015470014480))) (node (node (node (lf 13221666949) (lf 95667980976156) (lf 13221666949) (lf 13221666949)) (node (lf 56628540203047) (lf 7674674273965792755724) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 936845490657034278) (lf 40136939708425) (lf 40136939708425)) (lf 201218077802542)) (node (node (lf 86321394720907) (lf 7084360467899201519662) (lf 86321394720907) (lf 86321394720907)) (node (lf 8707709974640019669132) (lf 7969732111551181389844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 1153030368606601272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3260675)) (node (node (lf 936845489248239752) (lf 14496784472) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 65424633159703) (lf 101166076067876) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348761) (lf 9076770976141740277840) (lf 53332287348761) (lf 53332287348761)) (lf 3211591)) (node (node (lf 48929945346057) (lf 7674674271766769500168) (lf 48929945346057) (lf 48929945346057)) (node (lf 12685058221) (lf 130856380121176) (lf 12685058221) (lf 12685058221)) (lf 1990891) (lf 7084360451406527102992))) (node (node (node (lf 11208302727) (lf 1277980) (lf 11208302727) (lf 11208302727)) (node (lf 15637815463) (lf 91268994875406) (lf 15637815463) (lf 15637815463)) (node (lf 57730333745161) (lf 1153051258119880742) (lf 57730333745161) (lf 57730333745161)) (lf 958579)) (node (node (lf 6346382602072256233604) (lf 105565196386356) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651726) (lf 1153030366190682132) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130855843971214) (lf 1153051259327840312) (lf 130855843971214) (lf 130855843971214)) (lf 3424537)) (node (node (lf 86321931657363) (lf 8707493781512778776584) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558581) (lf 135251071254566) (lf 35737953558581) (lf 35737953558581)) (node (lf 761883) (lf 9076897090125446414440) (lf 761883) (lf 761883)) (lf 3342691)) (node (node (lf 119309428007061) (lf 9002902895471056437256) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564855) (lf 6789149506826970382372) (lf 1564855) (lf 1564855)) (lf 15906676933) (lf 112159850332176))) (node (node (node (lf 9740205143287027277830) (lf 100066161770526) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1044931881714614408) (lf 9076536752677232869390) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128106595131529) (lf 1062958375522631750) (lf 128106595131529) (lf 128106595131529)) (lf 1112522164304265398)) (node (node (lf 9731956871) (lf 117659958689846) (lf 9731956871) (lf 9731956871)) (node (lf 12282405043) (lf 118757322850326) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556881) (lf 9076734940747651481668) (lf 123709085556881) (lf 123709085556881)) (lf 3211559)) (node (node (lf 47832447000599) (lf 90169080578056) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 118759604551736) (lf 12953526453) (lf 12953526453)) (lf 15101305037) (lf 3375485)) (node (node (lf 10478164998020038606860) (lf 1153051256106614792) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1153027620231151800) (lf 140749300858916) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 15638257863) (lf 95667712540696))))) (node (node (node (node (node (lf 1161938600137375748) (lf 98966247473176) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 990895282651873420) (lf 78074720927756) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11953940561512800755716) (lf 8707691955289546227748) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16577781959)) (node (node (lf 110511187370119) (lf 105563719991326) (lf 110511187370119) (lf 110511187370119)) (node (lf 3154485291) (lf 1098975075632054286) (lf 3154485291) (lf 3154485291)) (node (lf 7969930299079227113608) (lf 972891880533196880) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7986815033)) (node (node (lf 10671480971) (lf 112163071557696) (lf 10671480971) (lf 10671480971)) (node (lf 16308920467) (lf 6125057705276382412822) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 1153040265016705092) (lf 16309182611) (lf 16309182611)) (lf 3457325)) (node (node (lf 87421443301523) (lf 108860778528776) (lf 87421443301523) (lf 87421443301523)) (node (lf 516157) (lf 135252279214136) (lf 516157) (lf 516157)) (lf 6510338079) (lf 3506557))) (node (node (node (lf 2483200005) (lf 86871887822876) (lf 2483200005) (lf 2483200005)) (node (lf 10773348927599370608644) (lf 6789140486433576091660) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1468229559387742214) (lf 1153040262869221412) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 7315497005)) (node (node (lf 13624254603) (lf 7084369473998944649260) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 108861583835156) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 140753461706862) (lf 130305886871749) (lf 130305886871749)) (lf 17181884654)) (node (node (lf 97316511015053) (lf 140747891343368) (lf 97316511015053) (lf 97316511015053)) (node (lf 134702322458773) (lf 7674728322658879438870) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 8707836089169320017990) (lf 118211661586583) (lf 118211661586583)) (lf 3473729)) (node (node (lf 6715326495144419672198) (lf 882802293115224072) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575901) (lf 134153707094086) (lf 4362575901) (lf 4362575901)) (lf 140752589652184) (lf 6715326490739862650896))) (node (node (node (lf 1543577607) (lf 98966515908636) (lf 1543577607) (lf 1543577607)) (node (lf 12282355879) (lf 7969930265536739541004) (lf 12282355879) (lf 12282355879)) (node (lf 48933166964745) (lf 140749300875302) (lf 48933166964745) (lf 48933166964745)) (lf 16040911023)) (node (node (lf 112711552835723) (lf 105564793733166) (lf 112711552835723) (lf 112711552835723)) (node (lf 11142328850567594852390) (lf 936845489449074708) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 14027415695) (lf 1153035866164822072) (lf 14027415695) (lf 14027415695)) (lf 3547567)) (node (node (lf 14161191059) (lf 1044925283906158628) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 127554355527716) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973286937) (lf 9003074071839315427408) (lf 5973286937) (lf 5973286937)) (lf 3244369)) (node (node (lf 48932092846089) (lf 7674728314962298044424) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362592303) (lf 134155988795496) (lf 4362592303) (lf 4362592303)) (lf 7047258181) (lf 7379517363785671557136))) (node (node (node (lf 11208417415) (lf 94568603549726) (lf 11208417415) (lf 11208417415)) (node (lf 11879620745) (lf 114358739402766) (lf 11879620745) (lf 11879620745)) (node (lf 119311039013063) (lf 891820490170613828) (lf 119311039013063) (lf 119311039013063)) (lf 134706416615604)) (node (node (lf 7527046286980976582788) (lf 117659824472116) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 97318524526737) (lf 8560262109091584475156) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750395921) (lf 7674737355146901635140) (lf 53331750395921) (lf 53331750395921)) (lf 3522845)) (node (node (lf 99516071190661) (lf 81372987424776) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655833) (lf 13960085584) (lf 3825655833) (lf 3825655833)) (node (lf 1728715) (lf 1153056760912593012) (lf 1728715) (lf 1728715)) (lf 3244399)) (node (node (lf 7969822186296669536392) (lf 8707800026287440527368) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047702584) (lf 9002758795676143108132) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 9003074085041038983332) (lf 6420178589958019465240)))) (node (node (node (node (lf 1138823) (lf 105563317338136) (lf 1138823) (lf 1138823)) (node (lf 10551960965571011592206) (lf 8707538819708075819020) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 1153022670682914852) (lf 112713432342661) (lf 112713432342661)) (lf 1621353597059760200)) (node (node (lf 110510650499205) (lf 112160789856286) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745452171) (lf 8707836058382994440206) (lf 11745452171) (lf 11745452171)) (node (lf 8560262142083443753096) (lf 1107999869354557520) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7852466233)) (node (node (lf 11745222791) (lf 117660629778496) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412501) (lf 7305649325995941199894) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 9003074065242245660740) (lf 48934106488855) (lf 48934106488855)) (lf 3424565)) (node (node (lf 100615985504407) (lf 129751499767816) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548467) (lf 118760409858116) (lf 1548467) (lf 1548467)) (lf 12986944728738600517712) (lf 6715299469142098378768))) (node (node (node (lf 10000343173) (lf 6715389547731715719196) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 8781388846397831544844) (lf 12148056197) (lf 12148056197)) (node (lf 15503909063) (lf 9076843009546522525732) (lf 15503909063) (lf 15503909063)) (lf 130307833233580)) (node (node (lf 24740957888523) (lf 7896071249239915102252) (lf 24740957888523) (lf 24740957888523)) (node (lf 130304007577741) (lf 129752305074196) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 7674728341350577111096) (lf 114912724033677) (lf 114912724033677)) (lf 17248821441)) (node (node (lf 114910844559501) (lf 1044920335634071572) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002839869819446395028) (lf 9002947939163911618582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 972895731106496662) (lf 1153049061244076102) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178821)) (node (node (lf 7896026205551489900678) (lf 1044931879700856840) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499765) (lf 127557308317776) (lf 499765) (lf 499765)) (lf 876645) (lf 7084324422609508073488))) (node (node (node (lf 2617368583) (lf 7896071240443822080028) (lf 2617368583) (lf 2617368583)) (node (lf 100617059360903) (lf 1153040261258608652) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120437257) (lf 1153029267886997542) (lf 44535120437257) (lf 44535120437257)) (lf 16443662547)) (node (node (lf 95118293082253) (lf 112161863598126) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403519221927) (lf 8560117993903508357140) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040681671) (lf 9076770962947600744504) (lf 16040681671) (lf 16040681671)) (lf 3326217)) (node (node (lf 7748434236364146507923) (lf 140751448268880) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 107763280150566) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622395033) (lf 1153049062452035672) (lf 123709622395033) (lf 123709622395033)) (lf 3375457)) (node (node (lf 101715094462613) (lf 9002893888271801679880) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228243487) (lf 134156391448686) (lf 4228243487) (lf 4228243487)) (lf 7852564517) (lf 105562780467216))) (node (node (node (lf 1122313) (lf 7895990176750040891422) (lf 1122313) (lf 1122313)) (node (lf 15637717129) (lf 6125057700878335901710) (lf 15637717129) (lf 15637717129)) (node (lf 119310502125705) (lf 1071964475265761348) (lf 119310502125705) (lf 119310502125705)) (lf 7986896951)) (node (node (lf 25840603750411) (lf 7527136373262611120182) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953460909) (lf 1153049057888632852) (lf 12953460909) (lf 12953460909)) (node (lf 15101206733) (lf 9002902928456405270596) (lf 15101206733) (lf 15101206733)) (lf 3473695)) (node (node (lf 810733705035423890) (lf 9002677715489687502856) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362543129) (lf 15973351534) (lf 4362543129) (lf 4362543129)) (lf 1810525) (lf 3252619)) (node (node (lf 253979) (lf 8560262102494514708488) (lf 253979) (lf 253979)) (node (lf 175926223028280) (lf 882802294994272292) (lf 175926223028280) (lf 175926223028280)) (lf 7449927751) (lf 6420241640352802766872)))) (node (node (node (node (lf 1089541) (lf 109961363914776) (lf 1089541) (lf 1089541)) (node (lf 87421510402190) (lf 107761535320076) (lf 87421510402190) (lf 87421510402190)) (node (lf 112163609419908) (lf 9002893903664964468772) (lf 112163609419908) (lf 112163609419908)) (lf 7449976939)) (node (node (lf 10268844169) (lf 123155906297886) (lf 10268844169) (lf 10268844169)) (node (lf 59926403964965) (lf 1153056754067488782) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663115) (lf 1071975470382039128) (lf 1663115) (lf 1663115)) (lf 1693417238545760312)) (node (node (lf 9346855575561) (lf 1638472) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 9076536757075279380502) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 1153056757691367492) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3359035)) (node (node (lf 118209782161559) (lf 17180983304) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564843) (lf 134153572876356) (lf 1564843) (lf 1564843)) (lf 1585320401457315920) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 94568469331996) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682631049348) (lf 936845488912203788) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535120453701) (lf 828759099599945766) (lf 44535120453701) (lf 44535120453701)) (lf 1957999)) (node (node (lf 42334217707533) (lf 117659287601196) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709976289488486564) (lf 17181081620) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 7674737348549831868472) (lf 130305886822541) (lf 130305886822541)) (lf 3195139)) (node (node (lf 7674638247921714299016) (lf 1441947) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339772698647) (lf 1153049058022850582) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 8560262142076933308496) (lf 1777753) (lf 1777753)) (lf 3293509)) (node (node (lf 31337759301653) (lf 1107982274484158472) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953559221) (lf 17181573200) (lf 12953559221) (lf 12953559221)) (lf 1990885) (lf 95667175669776))) (node (node (node (lf 4765048839) (lf 112160655638556) (lf 4765048839) (lf 4765048839)) (node (lf 11208532105) (lf 6051207674188580175886) (lf 11208532105) (lf 11208532105)) (node (lf 57730333810761) (lf 1153035864956862502) (lf 57730333810761) (lf 57730333810761)) (lf 16309182643)) (node (node (lf 112710479093893) (lf 100067638165556) (lf 112710479093893) (lf 112710479093893)) (node (lf 7010555477762724118670) (lf 8560172037099036901396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130855844004038) (lf 9076843020541638803512) (lf 130855844004038) (lf 130855844004038)) (lf 3277077)) (node (node (lf 29139004497941) (lf 6789032397843495747592) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 127554489745446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866572952) (lf 1153056759033544792) (lf 123159866572952) (lf 123159866572952)) (lf 3514795)) (node (node (lf 119309428007063) (lf 7969885227341442498568) (lf 119309428007063) (lf 119309428007063)) (node (lf 1581247) (lf 17181868148) (lf 1581247) (lf 1581247)) (lf 15638241477) (lf 7896107262643771342864))) (node (node (node (lf 79791760533807327459983364) (lf 98966650126366) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637880969) (lf 7969732108252646506510) (lf 15637880969) (lf 15637880969)) (node (lf 114912455598217) (lf 936857585956028486) (lf 114912455598217) (lf 114912455598217)) (lf 16577781975)) (node (node (lf 96216999387275) (lf 109963377180726) (lf 96216999387275) (lf 96216999387275)) (node (lf 864788446912544912) (lf 101165136543766) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206673) (lf 8560226106682844512324) (lf 15101206673) (lf 15101206673)) (lf 3309861)) (node (node (lf 1237015) (lf 7305586267904576503816) (lf 1237015) (lf 1237015)) (node (lf 12953526455) (lf 107764488110136) (lf 12953526455) (lf 12953526455)) (lf 761933) (lf 3539321)) (node (node (lf 1269899) (lf 8707908112678497615880) (lf 1269899) (lf 1269899)) (node (lf 141300197695665) (lf 1071953479344177188) (lf 141300197695665) (lf 141300197695665)) (lf 6912794663) (lf 6641611576436974796824)))) (node (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (node (lf 1315079681447600132) (lf 129751768203276) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1630279) (lf 8560181053094384680996) (lf 1630279) (lf 1630279)) (lf 1071986469458493610)) (node (node (lf 7379382255801213173892) (lf 7527082324569524437036) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068316684945203691532) (lf 90169885884436) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162573) (lf 1062977067220303976) (lf 59928820162573) (lf 59928820162573)) (lf 208914457788476)) (node (node (lf 1224988445433233416) (lf 117661435084876) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101716973740181) (lf 828759098526203926) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 9002947965552190685254) (lf 135804250415303) (lf 135804250415303)) (lf 3350935)) (node (node (lf 100615985488007) (lf 7305658325498614562824) (lf 100615985488007) (lf 100615985488007)) (node (lf 855787295240175770) (lf 118760544075846) (lf 855787295240175770) (lf 855787295240175770)) (lf 141302345474257) (lf 85771570872336))) (node (node (node (lf 13221798021) (lf 95667980976156) (lf 13221798021) (lf 13221798021)) (node (lf 1324087980348203014) (lf 8560117989505461846028) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 48933703852103) (lf 972874287676063782) (lf 48933703852103) (lf 48933703852103)) (lf 1648378493627318318)) (node (node (lf 95117487743115) (lf 98967723868206) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488437388) (lf 8560027921910960783380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 7969930289725995352120) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3350935)) (node (node (lf 1204243) (lf 15570526312) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 107763145932836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401673) (lf 1153040265822011472) (lf 5973401673) (lf 5973401673)) (lf 3227975)) (node (node (lf 48932092846103) (lf 8560117987306438590472) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685058205) (lf 134154915053656) (lf 12685058205) (lf 12685058205)) (lf 133056612319460) (lf 7527082309176361648144))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (node (lf 12416508041) (lf 11812323342) (lf 12416508041) (lf 12416508041)) (node (lf 114912455614661) (lf 936849889374634040) (lf 114912455614661) (lf 114912455614661)) (lf 7852679221)) (node (node (lf 7526974222789667537028) (lf 109963242962996) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959783715618958) (lf 7969930269934786052116) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130855441318030) (lf 1153052358839484472) (lf 130855441318030) (lf 130855441318030)) (lf 3375389)) (node (node (lf 99516071190675) (lf 78074452492296) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772813337) (lf 17181229094) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 1153055660595642472) (lf 778315) (lf 778315)) (lf 3178857)) (node (node (lf 119309428007049) (lf 9076689871766028861448) (lf 119309428007049) (lf 119309428007049)) (node (lf 12819226783) (lf 7231871364596804927524) (lf 12819226783) (lf 12819226783)) (lf 15906676901) (lf 117657408552976))) (node (node (node (lf 9740205143287027277828) (lf 100066161770526) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1044936279761125512) (lf 1153011674090078222) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107668971721) (lf 1071965574777389126) (lf 128107668971721) (lf 128107668971721)) (lf 7986913385)) (node (node (lf 96217938927759) (lf 7527172407557188288576) (lf 96217938927759) (lf 96217938927759)) (node (lf 12148170899) (lf 127553416003606) (lf 12148170899) (lf 12148170899)) (node (lf 123709085524113) (lf 1153035866970128452) (lf 123709085524113) (lf 123709085524113)) (lf 3227943)) (node (node (lf 47832447049751) (lf 91268592222216) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703129) (lf 127555697705016) (lf 106115288703129) (lf 106115288703129)) (lf 15101304989) (lf 3391869)) (node (node (lf 103914386137229) (lf 9003083039456151584776) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151792) (lf 7231952429390097743908) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15638257831) (lf 95667712540696))))) (node (node (node (node (node (lf 1106053) (lf 7084369463003828371480) (lf 1106053) (lf 1106053)) (node (lf 8117414155484147122316) (lf 81373255860236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1459221259681832964) (lf 8781478931584518651940) (lf 1459221259681832964) (lf 1459221259681832964)) (lf 16577781927)) (node (node (lf 13490004103) (lf 109961766567966) (lf 13490004103) (lf 13490004103)) (node (lf 11745468587) (lf 140749300678670) (lf 11745468587) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 1044949474571255888) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 7986683961)) (node (node (lf 11745222795) (lf 117660629778496) (lf 11745222795) (lf 11745222795)) (node (lf 1089971177462849682) (lf 792723704437309462) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 133055269986450) (lf 8707908145663846449220) (lf 133055269986450) (lf 133055269986450)) (lf 3359023)) (node (node (lf 100615582834835) (lf 114358336749576) (lf 100615582834835) (lf 100615582834835)) (node (lf 516139) (lf 17181376568) (lf 516139) (lf 516139)) (lf 6376054815) (lf 3539325))) (node (node (node (lf 4630683653) (lf 7895918118056491204636) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 7305649320498383061004) (lf 12148121765) (lf 12148121765)) (node (lf 14430052551) (lf 8707908128071660404772) (lf 14430052551) (lf 14430052551)) (lf 130307900154029)) (node (node (lf 11476787339) (lf 100067101294636) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 114359142055956) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 140753864360052) (lf 112713566560397) (lf 112713566560397)) (lf 17181884606)) (node (node (lf 114908697059465) (lf 10403020812) (lf 114908697059465) (lf 114908697059465)) (node (lf 6936804533563976614036) (lf 1153030366324899862) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 9002983994349209714758) (lf 135804116164759) (lf 135804116164759)) (lf 3506497)) (node (node (lf 7895918115861830975622) (lf 891809492369981448) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 532541) (lf 135253218738246) (lf 532541) (lf 532541)) (lf 140752589652176) (lf 86871082516496))) (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (node (lf 15503581351) (lf 8560226075896518934540) (lf 15503581351) (lf 15503581351)) (node (lf 57729259986953) (lf 7674674288259443916838) (lf 57729259986953) (lf 57729259986953)) (lf 1958063)) (node (node (lf 86321394720901) (lf 105564793733166) (lf 86321394720901) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 972874286468104212) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16040730823) (lf 8560262128882793775160) (lf 16040730823) (lf 16040730823)) (lf 3178761)) (node (node (lf 12013723795) (lf 17181311131) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 135250937036836) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509769) (lf 8707908156658962727000) (lf 123709622509769) (lf 123709622509769)) (lf 3359063)) (node (node (lf 10330573028832560988180) (lf 7969876220142187741192) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592287) (lf 135255500439656) (lf 4362592287) (lf 4362592287)) (lf 7047258149) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 6715398556030482104350) (lf 13355901063) (lf 13355901063)) (node (lf 15637815461) (lf 118756785979406) (lf 15637815461) (lf 15637815461)) (node (lf 128107132035271) (lf 936856486444400708) (lf 128107132035271) (lf 128107132035271)) (lf 16443654324)) (node (node (lf 1171471) (lf 123157382692916) (lf 1171471) (lf 1171471)) (node (lf 12953460911) (lf 8707836061681529323540) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 7969885260326791331908) (lf 53331750363153) (lf 53331750363153)) (lf 3359007)) (node (node (lf 99516339626117) (lf 7305577260705321746440) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542169) (lf 14496956504) (lf 35737953542169) (lf 35737953542169)) (lf 1728667) (lf 3285391)) (node (node (lf 972878684850667656) (lf 9002947931467330224136) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1441187619047702584) (lf 9076545771971115532324) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449944167) (lf 6641539518842936737816)))) (node (node (node (node (lf 1204359) (lf 8265006119719660945432) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399830) (lf 90169349013516) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907571875973) (lf 7305793448880598712356) (lf 125907571875973) (lf 125907571875973)) (lf 15638257865)) (node (node (lf 10268778629) (lf 117658348077086) (lf 10268778629) (lf 10268778629)) (node (lf 15772016811) (lf 9002983963562884136974) (lf 15772016811) (lf 15772016811)) (node (lf 1679563) (lf 140751448440912) (lf 1679563) (lf 1679563)) (lf 7047159865)) (node (node (lf 11745353871) (lf 112163608428616) (lf 11745353871) (lf 11745353871)) (node (lf 31339638464533) (lf 7969732112650693017622) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 1153051260133146692) (lf 65426915254295) (lf 65426915254295)) (lf 3359031)) (node (node (lf 118208171548823) (lf 130851011411976) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548459) (lf 127556503011396) (lf 1548459) (lf 1548459)) (lf 12986944728738600517712) (lf 7084234350616960499728))) (node (node (node (lf 11074084997) (lf 7084324429206577840156) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 9076536751577721241612) (lf 15369412773) (lf 15369412773)) (node (lf 14430036103) (lf 1153049058962374692) (lf 14430036103) (lf 14430036103)) (lf 1067481769849749676)) (node (node (lf 42333143932939) (lf 105564659515436) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915460010125) (lf 130851816718356) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 7969876246530466807864) (lf 130306155323533) (lf 130306155323533)) (lf 17248813248)) (node (node (lf 114910844559497) (lf 10403102742) (lf 114910844559497) (lf 114910844559497)) (node (lf 9002857884217955877012) (lf 1153035863883120662) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108004270019068054) (lf 1153051260267364422) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3195205)) (node (node (lf 7896026205551422750854) (lf 1062946278210371592) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 129756331606096) (lf 4094009373) (lf 4094009373)) (lf 1594336947366314084) (lf 94567664025616))) (node (node (node (lf 4764852231) (lf 105563585773596) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981531652230) (lf 9003074034455920082956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745221) (lf 7674737338654227218470) (lf 57730333745221) (lf 57730333745221)) (lf 16443662515)) (node (node (lf 112710479126669) (lf 1425454) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403384971431) (lf 8707691946493453205524) (lf 131403384971431) (lf 131403384971431)) (node (lf 13624729743) (lf 1153040264211398712) (lf 13624729743) (lf 13624729743)) (lf 3244303)) (node (node (lf 1220629) (lf 140753058881640) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 108862791794726) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687688) (lf 9003074076237361938520) (lf 123159866687688) (lf 123159866687688)) (lf 3408225)) (node (node (lf 119307280507029) (lf 9076680864566774104072) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953575607) (lf 135255903092846) (lf 12953575607) (lf 12953575607)) (lf 6778560549) (lf 105562780467216))) (node (node (node (lf 40133852209159) (lf 95668115193886) (lf 40133852209159) (lf 40133852209159)) (node (lf 12416589961) (lf 792723703900438542) (lf 12416589961) (lf 12416589961)) (node (lf 128106595147913) (lf 1098986073030033476) (lf 128106595147913) (lf 128106595147913)) (lf 7986667575)) (node (node (lf 9961376916589078724614) (lf 105565330604086) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11879686289) (lf 9003074038853966594068) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 9076689904751377694788) (lf 14027432081) (lf 14027432081)) (lf 3522847)) (node (node (lf 810731505810817156) (lf 1153002877594271752) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288719541) (lf 16376004724) (lf 106115288719541) (lf 106115288719541)) (lf 6510321741) (lf 3408249)) (node (node (lf 1286299) (lf 8707836055084459556872) (lf 1286299) (lf 1286299)) (node (lf 175926223011896) (lf 891809494249029668) (lf 175926223011896) (lf 175926223011896)) (lf 7449927719) (lf 6641602569237720039448)))) (node (node (node (node (lf 872488965) (lf 112160387203096) (lf 872488965) (lf 872488965)) (node (lf 104464276209814) (lf 108861046964236) (lf 104464276209814) (lf 104464276209814)) (node (lf 1026932878649892996) (lf 9076680879959936892964) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16040960235)) (node (node (lf 110511187435657) (lf 95669054717996) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964941) (lf 82473304375316) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 1098997068146311256) (lf 1679437) (lf 1679437)) (lf 208914994790492)) (node (node (lf 44531361898509) (lf 117661166649416) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025198314593337380) (lf 1153011674626949142) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748167) (lf 7969930297422576746566) (lf 119311441748167) (lf 119311441748167)) (lf 3391803)) (node (node (lf 100615985488019) (lf 7305649318299359805448) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564827) (lf 135253084520516) (lf 1564827) (lf 1564827)) (lf 1585320401323098192) (lf 5829873768000938803216))) (node (node (node (lf 13221601413) (lf 6641611578635998052380) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 140749300662284) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 882802295128490022) (lf 48933166964805) (lf 48933166964805)) (lf 201218077835366)) (node (node (lf 24740957888517) (lf 1409068) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707655931444491223180) (lf 792723704303091732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 7969885253729721565240) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3219847)) (node (node (lf 936845489248256140) (lf 13154607172) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 65424767508519) (lf 91270471270436) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 8707836094666878156880) (lf 53332287348809) (lf 53332287348809)) (lf 3342661)) (node (node (lf 48929945346069) (lf 140749300629512) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953559213) (lf 127557845188696) (lf 12953559213) (lf 12953559213)) (lf 1925351) (lf 7895990169053459496976))) (node (node (node (lf 9597689991) (lf 112160655638556) (lf 9597689991) (lf 9597689991)) (node (lf 12416589991) (lf 1153003977508569102) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852041) (lf 1153049059096592422) (lf 48933703852041) (lf 48933703852041)) (lf 1108019665060905138)) (node (node (lf 112711552835717) (lf 105565196386356) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 7674737328758622568468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114362766901390) (lf 1153049060304551992) (lf 114362766901390) (lf 114362766901390)) (lf 3162391)) (node (node (lf 29139004465157) (lf 7305541231908302716936) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651826838) (lf 130853024677926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 9003074085033454960744) (lf 778333) (lf 778333)) (lf 3539297)) (node (node (lf 101715094446217) (lf 8560181037701221892104) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292335) (lf 17181884534) (lf 12819292335) (lf 12819292335)) (lf 15638241445) (lf 109960827043856))) (node (node (node (lf 9740205138888510980100) (lf 7896017198347805163550) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 828759099600830600) (lf 8560027918612425900046) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128107668906181) (lf 972886382975057990) (lf 128107668906181) (lf 128107668906181)) (lf 16577781943)) (node (node (lf 9731956875) (lf 112162400469046) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 108861718052886) (lf 1466419) (lf 1466419)) (node (lf 123709085556937) (lf 8707800059272789360708) (lf 123709085556937) (lf 123709085556937)) (lf 3326245)) (node (node (lf 30238650343447) (lf 7674521149379438624776) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719513) (lf 108863999754296) (lf 106115288719513) (lf 106115288719513)) (lf 6241755165) (lf 3187075)) (node (node (lf 1286173) (lf 1153049057083326472) (lf 1286173) (lf 1286173)) (node (lf 869299194305118384) (lf 1098975077108449316) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040927463) (lf 6715398552731947221016)))) (node (node (node (node (lf 1409392645) (lf 6346391615862070296604) (lf 1409392645) (lf 1409392645)) (node (lf 1315106070263595045) (lf 135249326424076) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1468229559387750471) (lf 8560262117887677497380) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 1941613)) (node (node (lf 1006739467) (lf 98967589650476) (lf 1006739467) (lf 1006739467)) (node (lf 11068532865973856059404) (lf 91269397528596) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 140753059053672) (lf 59928551661581) (lf 59928551661581)) (lf 17249001711)) (node (node (lf 1225023080250851340) (lf 1753174) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 103916265447589) (lf 936845489583292438) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 9076734941847163109446) (lf 119311441649815) (lf 119311441649815)) (lf 3375425)) (node (node (lf 118208171532423) (lf 7674593206973476683784) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 127556637229126) (lf 1548349) (lf 1548349)) (lf 141302345441489) (lf 85771570872336))) (node (node (node (lf 7231862348606289805445) (lf 7084360458003596869660) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324114369164197927) (lf 8707691942095406694412) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57729796874311) (lf 1062946280223637542) (lf 57729796874311) (lf 57729796874311)) (lf 1958123)) (node (node (lf 112709673787531) (lf 98967723868206) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 8560036929110215540756) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 8560226100085774745656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3449251)) (node (node (lf 1543675923) (lf 15838961772) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 108862657576996) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401625) (lf 8707908152260916215888) (lf 5973401625) (lf 5973401625)) (lf 3293511)) (node (node (lf 31337759285257) (lf 8707691939896383438856) (lf 31337759285257) (lf 31337759285257)) (node (lf 12684992669) (lf 135254426697816) (lf 12684992669) (lf 12684992669)) (lf 1876069) (lf 98965710602256))) (node (node (node (lf 10134610055) (lf 7084324430306089467934) (lf 10134610055) (lf 10134610055)) (node (lf 15637880999) (lf 101164599672846) (lf 15637880999) (lf 15637880999)) (node (lf 119310502125765) (lf 1098979475960266808) (lf 119310502125765) (lf 119310502125765)) (lf 958517)) (node (node (lf 7527046280383705464964) (lf 109963242962996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 8560226080294565445652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 9076897063737167347768) (lf 1712209) (lf 1712209)) (lf 3391773)) (node (node (lf 99516339626131) (lf 792711608869699592) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825655861) (lf 12349472824) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 1153056760107286632) (lf 1810643) (lf 1810643)) (lf 3211625)) (node (node (lf 828746454143238280) (lf 1153030365385375752) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564847) (lf 7305658340891777351716) (lf 1564847) (lf 1564847)) (lf 16443547845) (lf 1179664))) (node (node (node (lf 84122371432583) (lf 7527136360068471586846) (lf 84122371432583) (lf 84122371432583)) (node (lf 1044936280432230536) (lf 882802293517877262) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 119311039013001) (lf 1098987172541661254) (lf 119311039013001) (lf 119311039013001)) (lf 7986913369)) (node (node (lf 10671497359) (lf 109964048269376) (lf 10671497359) (lf 10671497359)) (node (lf 16308936883) (lf 129752439291926) (lf 16308936883) (lf 16308936883)) (node (lf 1008921229187940496) (lf 8560262135479863541828) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3260711)) (node (node (lf 84022336846697872777953286) (lf 11812274184) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12416622745) (lf 129754720993336) (lf 12416622745) (lf 12416622745)) (lf 14832738461) (lf 3416479)) (node (node (lf 846763051944411276) (lf 1153052355618258952) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231119024) (lf 7305739405685070168100) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16577847527) (lf 6715425574329711493144))))) (node (node (node (node (node (lf 1138821) (lf 100065759117336) (lf 1138821) (lf 1138821)) (node (lf 1302559) (lf 8559955859918876213260) (lf 1302559) (lf 1302559)) (node (lf 1459221259950268420) (lf 9002839860469435924516) (lf 1459221259950268420) (lf 1459221259950268420)) (lf 15503777959)) (node (node (lf 84122371432581) (lf 109961766567966) (lf 84122371432581) (lf 84122371432581)) (node (lf 11611234443) (lf 1153022669206519822) (lf 11611234443) (lf 11611234443)) (node (lf 8560262138234951729288) (lf 1062963873080770640) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7852597337)) (node (node (lf 96217938911367) (lf 1572928) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 6789140491931134230550) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 9003056050843736145988) (lf 1761367) (lf 1761367)) (lf 3457327)) (node (node (lf 118207768879251) (lf 118756383326216) (lf 118207768879251) (lf 118207768879251)) (node (lf 11584834534455200006170) (lf 108864805060676) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1843297) (lf 3383707))) (node (node (node (lf 4630814725) (lf 86871887822876) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 7969732107153134878732) (lf 11611185285) (lf 11611185285)) (node (lf 13490512007) (lf 8781695104366632828964) (lf 13490512007) (lf 13490512007)) (lf 130307497500845)) (node (node (lf 7453250302387237781643) (lf 7527136367765052981292) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 118757188632596) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 140753998577782) (lf 121510062301381) (lf 121510062301381)) (lf 17181819070)) (node (node (lf 97316510998665) (lf 10403086356) (lf 97316510998665) (lf 97316510998665)) (node (lf 9002857885867424759972) (lf 7969930271034297679894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1153040265150922822) (lf 135804116066455) (lf 135804116066455)) (lf 3522881)) (node (node (lf 7896026205551489900690) (lf 936845488643768328) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074925) (lf 17181491270) (lf 4094074925) (lf 4094074925)) (lf 140752589619408) (lf 86871082516496))) (node (node (node (lf 4764803079) (lf 7527136358968959959068) (lf 4764803079) (lf 4764803079)) (node (lf 12282290311) (lf 9002947933666353479692) (lf 12282290311) (lf 12282290311)) (node (lf 48933703852101) (lf 1153022670817132582) (lf 48933703852101) (lf 48933703852101)) (lf 1990771)) (node (node (lf 95117487743109) (lf 109962840309806) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524510351) (lf 1044931880506163220) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027382927) (lf 8707836081472738623544) (lf 14027382927) (lf 14027382927)) (lf 3211529)) (node (node (lf 14161207443) (lf 1098986071620747332) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418967) (lf 17181212708) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509721) (lf 9003056061838852423768) (lf 123709622509721) (lf 123709622509721)) (lf 3424599)) (node (node (lf 10330573028832560988168) (lf 8560172030501967134728) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228309039) (lf 17181769832) (lf 4228309039) (lf 4228309039)) (lf 7315693605) (lf 100065222246416))) (node (node (node (lf 13356032135) (lf 7527055295275178770462) (lf 13356032135) (lf 13356032135)) (node (lf 12416491657) (lf 127552879132686) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 972885283463430212) (lf 114912455614601) (lf 114912455614601)) (lf 16443539636)) (node (node (lf 25839664226315) (lf 1474612) (lf 25839664226315) (lf 25839664226315)) (node (lf 11879702673) (lf 8707908119275567382548) (lf 11879702673) (lf 11879702673)) (node (lf 1513254010118275088) (lf 8560181070686570725444) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3408159)) (node (node (lf 6641530511650192507012) (lf 7674512142180183867400) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 15570698344) (lf 4362543157) (lf 4362543157)) (lf 1663131) (lf 3342703)) (node (node (lf 972878684850651272) (lf 9076734907762302648328) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1441187619047702584) (lf 1153012775078117412) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047274567) (lf 86871619387416)))) (node (node (node (node (lf 1204363) (lf 105563317338136) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777399822) (lf 11812306956) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840311429) (lf 7969876235535350530084) (lf 125907840311429) (lf 125907840311429)) (lf 15638241481)) (node (node (lf 110511187370117) (lf 1294366) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053937981860438154) (lf 1153040261392826382) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15772262603) (lf 1044953872617767000) (lf 15772262603) (lf 15772262603)) (lf 1693418338862825528)) (node (node (lf 6420178585566483398790) (lf 112163608428616) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 64325255864357) (lf 8560027923010472411158) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 1153052359644790852) (lf 65426780905495) (lf 65426780905495)) (lf 3408183)) (node (node (lf 100615582834823) (lf 134149546344456) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548443) (lf 129755526299716) (lf 1548443) (lf 1548443)) (lf 1585320401457348696) (lf 7379382255796850196496))) (node (node (node (lf 13221568645) (lf 7527046286976412385308) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 1153011673955860492) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035945575462789254) (lf 9003074047650059616292) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 130307833036972)) (node (node (lf 24740957921293) (lf 109962706092076) (lf 24740957921293) (lf 24740957921293)) (node (lf 130303739076749) (lf 134150351650836) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 8707746009480191049784) (lf 130306960629957) (lf 130306960629957)) (lf 3162371)) (node (node (lf 792713258540826760) (lf 936833944711200790) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 9002857885867424645268) (lf 1153040261929697302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270018969750) (lf 1153055658313941062) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3227973)) (node (node (lf 1253401) (lf 1071953477465128968) (lf 1253401) (lf 1253401)) (node (lf 499757) (lf 134154378182736) (lf 499757) (lf 499757)) (lf 1892581) (lf 94567664025616))) (node (node (node (lf 2617434119) (lf 109961632350236) (lf 2617434119) (lf 2617434119)) (node (lf 11879637157) (lf 1153051256375050252) (lf 11879637157) (lf 11879637157)) (node (lf 48933166948361) (lf 1153030367398641702) (lf 48933166948361) (lf 48933166948361)) (lf 16577880275)) (node (node (lf 112711552868493) (lf 123156980039726) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384971407) (lf 7305793440084505690132) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040681615) (lf 8707908139066776682552) (lf 16040681615) (lf 16040681615)) (lf 3408145)) (node (node (lf 15944596496403) (lf 76974940848136) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 114360350015526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687640) (lf 9076897081329353392216) (lf 123159866687640) (lf 123159866687640)) (lf 3440993)) (node (node (lf 101715094462601) (lf 1153029265873731592) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575599) (lf 17181818990) (lf 12953575599) (lf 12953575599)) (lf 15906709733) (lf 7527172381168909221904))) (node (node (node (lf 40133852274697) (lf 6715425577628246376478) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637881009) (lf 6789140487533087719438) (lf 15637881009) (lf 15637881009)) (node (lf 119311039013061) (lf 1107993272284790852) (lf 119311039013061) (lf 119311039013061)) (lf 16577880279)) (node (node (lf 9961448974183116652550) (lf 7896071254737473241142) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 106114751766673) (lf 90170020102166) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101206729) (lf 1153030369411907652) (lf 15101206729) (lf 15101206729)) (lf 3178789)) (node (node (lf 810733704834072708) (lf 82472499068936) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416639157) (lf 16510222454) (lf 12416639157) (lf 12416639157)) (lf 794717) (lf 3424633)) (node (node (lf 1302683) (lf 9002983960264349253640) (lf 1302683) (lf 1302683)) (node (lf 106115691389105) (lf 972874287541846052) (lf 106115691389105) (lf 106115691389105)) (lf 7986798663) (lf 94568200896536)))) (node (node (node (node (lf 1409359877) (lf 112160387203096) (lf 1409359877) (lf 1409359877)) (node (lf 104464276209806) (lf 114358605185036) (lf 104464276209806) (lf 104464276209806)) (node (lf 125357748953220) (lf 1153029267752779812) (lf 125357748953220) (lf 125357748953220)) (lf 15906726059)) (node (node (lf 13490069641) (lf 95669054717996) (lf 13490069641) (lf 13490069641)) (node (lf 59927477723173) (lf 7674521155976508391444) (lf 59927477723173) (lf 59927477723173)) (node (lf 59928820162629) (lf 1108004267401068632) (lf 59928820162629) (lf 59928820162629)) (lf 208914994790460)) (node (node (lf 44531361898505) (lf 117661435084876) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337364) (lf 792724803948953622) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415315) (lf 8560226107782356140102) (lf 135804250415315) (lf 135804250415315)) (lf 3440955)) (node (node (lf 118208171532435) (lf 1153011673687425032) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466539) (lf 17181474884) (lf 1466539) (lf 1466539)) (lf 123709890961617) (lf 6641530507245635469328))) (node (node (node (lf 11074183301) (lf 7527055294175667142684) (lf 11074183301) (lf 11074183301)) (node (lf 30239724199943) (lf 7231952416195958210572) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259987013) (lf 891809494383247398) (lf 57729259987013) (lf 57729259987013)) (lf 1648378493627318318)) (node (node (lf 42334217805837) (lf 117659287601196) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 6789140490831622602772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 8560181064089500958776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3227907)) (node (node (lf 936845489248256136) (lf 13959913552) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 65424767508503) (lf 11812503588) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288983) (lf 9002983999846767853648) (lf 6510288983) (lf 6510288983)) (lf 3162439)) (node (node (lf 31337759301641) (lf 7305739390291907379208) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559197) (lf 129756868477016) (lf 12953559197) (lf 12953559197)) (lf 1990887) (lf 95667175669776))) (node (node (node (lf 10134560903) (lf 117658213859356) (lf 10134560903) (lf 10134560903)) (node (lf 11879637129) (lf 90169483231246) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874249) (lf 9003074048749571244070) (lf 57729796874249) (lf 57729796874249)) (lf 2007157)) (node (node (lf 112711552966797) (lf 7896071253637961613364) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 8560181044298291658772) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130855844003982) (lf 9003074058645175894072) (lf 130855844003982) (lf 130855844003982)) (lf 3277079)) (node (node (lf 10182836929063844724740) (lf 8559919828922833928200) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 134151559610406) (lf 1515577) (lf 1515577)) (node (lf 761939) (lf 1153051262549065832) (lf 761939) (lf 761939)) (lf 3162467)) (node (node (lf 119307280490633) (lf 8707754990291166740488) (lf 119307280490633) (lf 119307280490633)) (node (lf 12819292319) (lf 792724804888477732) (lf 12819292319) (lf 12819292319)) (lf 16443613413) (lf 112159850332176))) (node (node (node (lf 9740205143286557491204) (lf 98966650126366) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936280432230564) (lf 9002749776382260445198) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 119310502109321) (lf 1044943977013116998) (lf 119310502109321) (lf 119310502109321)) (lf 16577650871)) (node (node (lf 87420906365063) (lf 1490998) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691421747) (lf 114359276273686) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 9002947964452679057476) (lf 114912724066449) (lf 114912724066449)) (lf 3162407)) (node (node (lf 47830836387863) (lf 8707538817509052563464) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 114361557975096) (lf 12416639129) (lf 12416639129)) (lf 761885) (lf 3219847)) (node (node (lf 10478164998020038606868) (lf 9003074032256896827400) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9445602264933595545776) (lf 1107982276363206692) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16577798375) (lf 7527055291976643887128)))) (node (node (node (node (lf 2483134469) (lf 6641539521041959993372) (lf 2483134469) (lf 2483134469)) (node (lf 1315106069726666756) (lf 17181016076) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1468229558448218118) (lf 8707836070477622345764) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 7315742765)) (node (node (lf 9597722763) (lf 7896017206044386557996) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 11812372500) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 1099008063262589036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17249001663)) (node (node (lf 1225023080250851336) (lf 1835104) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 103916265447573) (lf 1107982275423682582) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 1153035867104346182) (lf 135804250415255) (lf 135804250415255)) (lf 3408193)) (node (node (lf 118209782210711) (lf 9002758780282980319240) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 129755660517446) (lf 4362575925) (lf 4362575925)) (lf 1153045214430691536) (lf 6420178585559972954128))) (node (node (node (lf 1105927) (lf 7527082315773431414812) (lf 1105927) (lf 1105927)) (node (lf 1324114368627269638) (lf 7969876222341210996748) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 44535120453641) (lf 1098975077242667046) (lf 44535120453641) (lf 44535120453641)) (lf 16040943791)) (node (node (lf 95118293049483) (lf 100067235512366) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049777679) (lf 882802293920530452) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027415751) (lf 8707800052675719594040) (lf 14027415751) (lf 14027415751)) (lf 3482023)) (node (node (lf 10134659219) (lf 16509747227) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 114360215797796) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 9003056057440805912656) (lf 6510288969) (lf 6510288969)) (lf 3342663)) (node (node (lf 48929945329673) (lf 1153022668803866632) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564735) (lf 17181638744) (lf 1564735) (lf 1564735)) (lf 7315726437) (lf 98965710602256))) (node (node (node (lf 11208351879) (lf 7527046288075924013086) (lf 11208351879) (lf 11208351879)) (node (lf 15637733513) (lf 107761669537806) (lf 15637733513) (lf 15637733513)) (node (lf 128106595147973) (lf 1107986675215024184) (lf 128106595147973) (lf 128106595147973)) (lf 7852564533)) (node (node (lf 7527046286980976582794) (lf 112162266251316) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 9002947938064399990804) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 1153055657374416952) (lf 53331750395977) (lf 53331750395977)) (lf 3473693)) (node (node (lf 86321931657349) (lf 9002650693891923230728) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558553) (lf 13154779204) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 1153052362329145452) (lf 1810635) (lf 1810635)) (lf 3309929)) (node (node (lf 972861642219094152) (lf 7969930263337716285448) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564831) (lf 7969741127546529169444) (lf 1564831) (lf 1564831)) (lf 16443547813) (lf 85772107743256))) (node (node (node (lf 9731907719) (lf 105563719991326) (lf 9731907719) (lf 9731907719)) (node (lf 1044936280432214152) (lf 972874286065451022) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107668906121) (lf 1107994371796418630) (lf 128107668906121) (lf 128107668906121)) (lf 7986913337)) (node (node (lf 11745239183) (lf 7896107289032050409536) (lf 11745239183) (lf 11745239183)) (node (lf 12282388627) (lf 135249997512726) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 8707836088069808390212) (lf 16309215443) (lf 16309215443)) (lf 3309863)) (node (node (lf 84023517438318590189256710) (lf 101164197019656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526425) (lf 130854232637496) (lf 12953526425) (lf 12953526425)) (lf 123160135041180) (lf 3441021)) (node (node (lf 990878240020267148) (lf 1153055654153191432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620096901296) (lf 7969822192339821985828) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 16040911047) (lf 7084360455804573614104))))))
set_option maxRecDepth 524288 in
private def p23827 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4da3bbc6dd0dcd1cb63bb872c9d8700e475f4ec18be6090275fc475082d3af62f9824108423aee19885070cf13ae639e8eab047d3ade3658eb58e361cfc66e4eb38bde14242104eb187be3832757c7750d8a01da154c2a905420e6a756cdcd0e713aae3a486fe8d631ac43954ea9855612cc06e45198a3215a2753ce2d0eb53a963158ea38b721982750c5c908093a7e2a984250a9d3a762ee8e3a9d3717bc28784209d3301dc364c7490d913a5e301835580b610ba1a9c35307220d5274ac029024239aa366c76b0d993a4e2db8e918a3a10ba747c009000a068a746c00503491d962f4804f04811bf609e81b3066609040c086fd0daf1d9436b432f89e61682195c32f07160caa745c4250a51375e1ee8dd69d1311c42e986109d0f0e941d788989d0b0f6435241ab83562a840df8b78835706f40e18aa6834f06ac00681a692f3258c4c7831312f13a0e1e285831c21199e24684d48ccb199c2d986648c63003c0608d888c5f18c42d8862e9d03168c23e85a49cff15cc0598e150c460a743c087038ed21c0a73ec283058939ee04f80d8842f0e3c1c482169cf3040c0084e7787ae0f6c1264e7587aa0d32739c13f03491d8638d87609b7f17646df4e71803e0a6410f4e6f827e05b2736c09f021d39ae04f80dc9b3707bc6cd85689cd318141264e678af21682705c3cf1c1539962af84d29cc715e420c4e61871a0e4c17583fa8e231dc43884e5f8bba106272ec2b305760a1c06d4dd987b63762101c1ed0405396e04f80da9cb307cc0f680da9caf0a1c0084e41808e39020b3cd6906fe059a72ac3350481394e1e783f49a9f1b14358c6b10e6e107a66ec5f3083d332e66e86890d0e332a66eccdd0d1a353a728c02f0831393e17c839a998b19fc33e8cc49c9b00e40b44e4b8c0216ea724c1470a321412723c0551c3d391632e87bc8de31bc43bbc7770d8d390e6bd875a9c83107c03a8e3f8e6e1dd43624e3d850a0b4a71dc477005e105a71cc5bb0c9e15a271bc5870d5938d623a86108c9b19343304e3387860f92718c3a307cd38be3bf876f8d221af635e876e9c5b1dd439b4e2b80ae026a714c5310aa1389e2e18449080538965b28b670d022dba711c48d096d192e32585689c430c342e280230441387e14280a5021d387609f816881c70f7c35340df81be001c0714d8187ae3602708ce110b1d386e33b86a49c3307ac1e481750419385e1e18e009c2b0ebc311869a9c271644708c3e91c1f1d443a987249c1b07bc10a4e0b850a0b8416c47478d5614461e986a687ff14443a386e882e3175c2dd416b82d600240b843fd87fe0e241fe46b58072104a359c0030d6a1aca5a6c5250ad129761708dac8db31dc436c4a5187ba1aa2164c5d3082100fe0218045008e010401f8a5114c22bd45b08b4d059209645ce8a5d0c0a2e94341825516e9297612c8b9d04aa09345ba834b0d062e9252cc5c5043d294608c80430082296457b84c714a1296608c8045008200fc52c8b6314c62d3c16482591baa09545d5834b16ee1a0c5d84a59823201140238041007e376c52c86070dea0954263825914ce29943468a5c9c13146c2174e078c0619241a186789c0b0c041cd4e0385f20d3a700c3a507d137fe01c816c9bfb04fc0d44a59898e29626fdc4a70ad137e62ec84af083137de25f85230ad137d62f0803b082937ce3bb86f09be3192433c46f58a3a118c21746bb8d761bd2053c1f3014d37be2bc848d09d612da376c22700211b0e37685910d861d526f0c00f03591b966f086e49bdb093430086050d5137ae0a281a29bd304fc0d14de789ea1682367c57b0d9d379614282df05b1378e322810d05b137863c3874a9bbf13242688b989bbb0dfc1da82eb07e9376e5b18a5b098e2d826ecc1ef021a085a6e3c1ed1b8d375e32286a69bab181c1264dc583da37126e9c7310da71d943694dd18c9219826e7c579096d37363bb872c8e8b1e1c3a24dcb8dba1d326e4c77b0e991d1e35e87469b8f15f46e2c3b70405370e17283f68e671ccc3a486f281af15f406b4dc18cba0eac34c4dbf8c2a18aa6d5c2e51b5536f614282d49b7717dc3084db9850a189c11482b28cc7174433185b70c2136de6db86870d122de26dbcb7b0d162ed26dacb8117761a345e14db38d821e0a6d8c0a90c3a368a6d7c77b1b0d36b61da83f49b0f0ea46c34dab86fe0fd26d4c37b0dc1369e1cb82dc9b4b034c1014da3850a0ada6d0c67d0cf62ed26c3c5770cba1a6235fc3c11b0d047635f86d10239367e38f86dd8efa1b726cecd8d07c9366e0a382149b331c7c384c77d0e11365e06a822f0571365617c828507720e6a6c9c1e90aee07da6c8c14d0389363e1b3865d07ca1a5c6c6c77b0e3d362e1dd81610401362610181ff077605b26c3c2f7067536161bb81e49b0715dc34c4d8183de062c10a4d7f8bba105a6bec6ef1af71dd437b47278d861c9a3abc6b10eae16b26bcc3770102063c0f247078ed21c1a382c7870e0935de09f80109aeb07bc10b4d73845609ea3bdc77d0ef535c60f583c507d2083c6b7c71d1adb1e1c3724d6b81520ada6b4c3790dc30ecc1fa40d783da035c367c3bd04051b0636086e087db047436e877d0d9d08060f6820087d70fb41c183ea9acf07a42b883a303ed35960f58583078a08322cac09903cd164e2ca85550b250d7e1af83c107d5) (q (ReplayFast.packedGroup 6 0x1df61368087010a026404b8b3f08d61df231bc6370e5635ec357824102760cc40d4477d8efa369454d8b3903822d023becd890f21021e75680868c6f00847134087966e09c459b86370efa021c1368f2e8c6f18dc1368b368c6f3a5c57745ab961e2c0c588804b057e08fc37d8d7b0ec61d6c2d586369e131adc0774ed7805e1f0e2e984148efb1df42a887c29b7317a42f98c1a8fa70be419347c3967e3b5c02d8cc51e291df63e987c30efa021c6dc8ead84ae2cda6dcc1db1e5d30461db82008fa7021c3be87c30fa52cd63468a7296270ccc75a47c380b63a5c66287c303b62bbe7848b38941b0bec0a547c380b6331474b8f168efb2cfc3be8b1318222cfa3bec7c30efa00a43338412921b0bfc0a547c38efa00a4788477d941a2cfc0438f2d0efa076c6dc8d890f862cec24c8f011c4624323e1c05b1d2e3314303835315de2ce43e18b349b732c4c608cb3d08662cea589c05b198a2cec2248b428d6f1b3435b477d8efa295a488cead08411df659f877d1e4e3cb460880870fa72cf479889108d63179c02680210d62389a3becb3f1b121df47968c11010e024c3e9477d9e5a021c74b877c8f870ccc04987c295df2c3c583868316251df657781d50ef92bbe5778b4100922d0c54d8b3b141a1ca409e801d013a3c8a608cdb900b633146088c0f089230723e9c7d3167a3cc65a0850b15dd3cb678c8f2c9e5f2cd459c8f2f06662bba797ceb516793cb60178f01082e104c795c5d91dfd3ca65a1868d16713c660178f1180b63c62615cc2b1e213c9e02d8cc49e4b174c20b4edf87ae0842359c333066a2c4a0e7c4990805021e76f81cf0d6600a40438b3e839f015c0e78cc50d6600bc0048b3f1b7207446da4f238d5e1caa0e7c1cf1dbf015c35980091b69073e59f86b3001200bc01481cf010f021c3e88d8994ae0454506477d9dbe3c4a0e7c0571822362477086071b6a073c0e8877d17fd36266c48c1b08923032608c453088e3042790cdcd08093c7e19881ca9e3b170c3054f1b8bfe10ba78cc42f0b5e105a359cb370d6609b459c4f1796862d043408b449e2b2d0c2298b409e272ffc788cc090d023002713c4991c4d362621e843318211ace3598271166d1ace6c480571dbe074404d8f11166e015c12b812714ae36d459e8b35141a013409d813f19ba027454d8739003a1aca788cee11e132d0c3418b4498571a143468c2a9dbf2d043468b429b1336240e885509d7b158c26a4d8986ae015c59f8ebd1b12331476bcb4108762cf26c4c2770c0e362275ec27104ae3624770877d08a62d0a74dc0b90021369609f8da51ce539fe2bd81fe9b13362460c843d183938d678485a09b7336e460c8433181d36e6223843b181936de1ef8d7498431b4c001477d94e630745ef8c2100961df403d4db5834a36960d483d71ae91df62f4804b0dfe1cf43be8c19087a107a6c4c4530876306a303c607085d33162fc842e81d703ac35947879e0216823becee10d0630823bac0531d791dc60258ede8ed707b46c443498bd60d223b4c3af1cfd1d666db8db48ea7014c74d475180a63b5a3a4c67b198908262e98e3483ef07a40fb41eb83d60822107c1eb041d1d0e2be8da483f307a40fc46bf86b21afa106c1eb0419082e0f5820a8e830b7c6dc4729889a3be2371c7290dc51c6e3a987508d971c6c365473d8e921cf238cc7690e811b463b486d08e171dc438546b98efa1ae2386c7870e191c5e3b587428d5f1dd435745ad8eb216b21c3c717070d1c5638c83868d731c541c340038d72000a35bc6b700051abe35780029d4b175c7524f0f8b7218aa786c57b0b413a4e0328e929d83014c7604e718b8e39c266ec05319b929761e78a5c8deb019437a46cf83da1b3a0a5c1f1029507f60f681fc83ff07b40ff420583da0812109c1ef042508460f782109b070ec46c14ee18c063b8270dc3d91c3537560338dd49e1712ac20a42bb83060042078c0f100210ad615a838d05753c262af84d69df3009477c4f07801e0362782c46b0a363a5a781c6150c513c062af84d49d9317647644d9587aa3652380c71b0e013bfe24684ba9c87390c3054ea79d4e182a77ec5630a613bee24684d28c6315f43184ef98b86101277bcd9f07c53bd60a185689de70afc11f4eb98bd23b321a4c349057e3ae26a7c5e71a9d3bc608980749ddf018c1a58e689ddb175c6e84eeb8bce107a2d5c5ab0c153ba600b81bf00ed041608280109dcf028c2b446f78eea1bdc3b247618d961d843054ee58c8a2942771c72d00ed3b762bc8edc88d301942344ee180ca149c21746fd809e1bf276fc5ed057e184c12087670c753b7624685688ec71dac3b147678e021c6c3b34ec38ba63b0a76dc035082d1c4e3c38713070d3b1e2fc8ec69db30c440ab4ed786663b0276ac1d71da700ac04d4ed187a635a2767c67906623ad60298eb51d813aae0298eaa9d6b3ad438046d58eea1b52766c33304813b2e2b185289d9300d47644eab9d663aac03d4eb7808e3adc03b4e91891a135a10ac2151cd911a62fc84691d213a6e19c8e9b1d823aae755873c9d9312cc20a4ec78ba63b1a757c5210ad11cde75787369c1317dc2348e08869317ac20f4345868a0d241cd4e55808a01ee2f88e5480f31854316400180f2000403d4ec788be18426fec01b0809072e0e58dfc9d473a8c3144ec581fe) (ReplayFast.packedGroup 6 0xf3c1fd4b418af6304259ec17906752cee07d8d748e330dfc17883fc893f1e0438c849e9673032c1014b358bb22c661588b15851218a2589c5b90c511b861e6836d0dc12c4643180b7104d2c3e12182d2961b15ec6e24b0b8af6080a4cdc3cd06ea0fe24b8c6d10dd50146585899b00a601444b8499b9616266c02789729617010c02280471631108602284430be601dc71f842088db11b47934b098ba2174c6854b0780ba35da582c14106090b4602f82d08c6f171400c86c70d8a37cc6bd8a59044218dc1d382830e2900fe03b803f00011c562f480450c6e090417b83c7058a1c1c38a4b039dc63a820bec0311d3605ba075c6c50daa35ec3638333027a08ec075817c95df12c455cc03508252ade22e84128bc3178401d84188c3318641474ab5803601da54dc01500823bc253cc46f082d29de28e845d0c0d29d600a85e502321d863b0807494e7178401d841694e312fc537c5150ad11c3e01a870e94db070c0004a6b898615a231cc5e50c71294e2e9847114a5295e01c8d7e94a700d47854a2f88be105a516c4cd0ad128a61878a28945717443084a298b9608820e7c5cd039d289e2f5801502323902247c48f0c35289617c8350944707447154a21804a0c341104943809e3b323bec18702951cd601385cd080a0c3435dc7350d7608823b8c0e70ddd1d9e2fa8610805b00b415a47338b9a087c39984048ecb0ed41fa8393056d1cf601784128e5f37cc1ae82208e5737cc110472982c20eec2be82008e1f12ac20946378bd208fa184c6c70d8a37cc6bd8221043e08fc12083a706120a0c1e386b90e1e0cea30bc0451dd112f635683f10d5112e625c855f09790b461688601049911fe0088195021d05f609e81b302f90cf61ba83f48043008452b40ed854a185c366408785f20c92010c02104b618dc026841b010e2ce4076847f16821a1419e40ed88622d0c79485e71682107c23b8e2d01da2cea38bc5b50c511bde30c86cd81420a3a31bc0870c6e008412f825b04ae2fc43468be88d67150429b881a8d630f446ba433d867a2d1a31bcb4108d62cf219ec33d09b116ae1ec839a88073c042cf43498dba359a19ec69d168905c619e81a8812f013c75c4021810e10c4010847f08da09c43068273012e2f645ef868517ca18dc5f34097812e29bc5398a710d161a1453b8a790c923b3a04bcbef17da2fa4755840280432d0c0108a6d010e008404b85ab17ae021c024843117da1d4c1a481708c6f1a7426c45ab886211ac2308bd717de1a0434385e917d62fdc5fa8f1d0c0637c43ad83310ded025e0108a6d010e008413b8097160a2f5c21885ab010a18dc19881cb17da2fbc55a8cdd08ee1ce45f58dcd1df118de2188eb517d916ae340840397ee012c5f68bf906921a745f94097810a10c423584610806025c5298a730d021a1c53c8e0714ed100e5818bdf0d021a1c5f28e0717c5025e5f785e900961a0434380970b86182c3ae875b1b9a35ec3948241156a3c7c582417197e62fdc34e8bf8812f2c2460a8e0718250086043843104da008404b8a7517c230041998b13183611ac60e8c2b0d16180c6148c2d0c921a74613877109ae30942488170812f008413680870862100c5358a6f06663ad404b8a708807008413680870b562f6431b85e717ba11ac201463784da2f6431b8bdb0b860124218868d17be11ac5ee86399d4e107a31bc477080516ae024826d086216ac31b863917fa1d4c1a48c09180a1a7460546398bd211ac5ff8c2b0d0e180c6038c0b0c9219e434e8331180a1d9415f87670c7118de2f4804908623ae419986ff1af61cf43ad8cdd0d1a18dc23587168c6f18dc60745ab809209b4218846108ee16ac5fe8bff0ea60d2475a8c09180a0cc42fe86871be2301a2d5c0491d721bfc39e8cdd0d1a3062010c26d010e0264218802114a629ac53a8a6f012e29c43978eb481cf38b466e409788d62cd2010c26d010e10c40108b0f16062c1c2f4809716163ad42d586b30d3a2c5204bcb0f04da2c1c235868d1619008604380850132025c04884310042039c35886cd0e562f745ed804d0bce1df420f472b9b721caa3bece2d01d91cae025872b04821cbe1988db7034d1cae37f8d7b0e7a1d6c66e87179e3a3032358c0e70042021c0428099012e024421886b10d9b250c60d8be11d6a0cc40d481a7001e051433380dd07be0aa2358c26d010a026404b809108621ac45fe8bd90bce337475a8e2d06621d6c0d4800f1d52139c60146b188ee100c23b80850132025c04884311b721a3460c8cdd1d6a38b4198875b0352003c7548c1f09cf16fc30540e7804209b404380850132025c048843108d611840738bd90096369460085e917fe2fec55b8f130e52180c39586871af6301c1208649066219e2073cb3f1686039c201c68d17bd039e02585e90d1a303c2e18637066206a4007813b027e2ae401286b108061cac3978d7b0d5e1c5c27380e7047d1ac624a849701ba0aac60f46378bd209046bd80ed8eb63c72010c26d010e021404c8431167e1df43668a23144e03b40108bdd0d622f6a076ca25144201341a48a2b0d0628b434e8a2e804302740258db901da30340108636944f10c404c86cd08ee1a345134a2397fa2f640768a22944f30645ef80ed144d1b3660d8be1145203b6025809d022a337475a873b06621b340d3820701d9))) (q (ReplayFast.packedGroup 6 0x1c9c70b50018cc20ca27ffc15d02ca00427fecd6f03d50b561cb82d49ff7367c1f44ff9878a0dac7b88fa49fef35bc1074ff59e8638327f9cded00be35d27f8c17903893fbe0548f8c9fdb0e5c1c6832682030404008410d87ba04346f2461b8922186a7f5c2fb00213fa63bc8d6d041d3f1e32b832c8ceb19d47e34fe782ba00427bcc56309a5294652885690c06193c29086788acf15842b38f7909753f8e1008fe304053f960198e7a9fc700c406e4fe1840608040188e6a96af367c1f54b5396a62d6433d8b569fbf283c5b1811514b53f763c2872707d53f6e08c8a0e9fb30bf41cd4fd78b6616bc33c4f9d9f3a0cb27eac39b051216ea7e9c0631bd93f4611882b49f9f003c0d44fcd85e62dc27e5c0a5051d0c6618c839a9f930f7c35446438c8616ea7e3c6710b75123e144848e9f8b0f046ce4fc38b0a083a7e0c3c5041d3efe0ba81ea9f7b0f5c1cd4fbb82f616141064fb98aee3cb2161c63305853ede17c8bf69f3b0e5c15c4f9b87760802075c22504fd013e02780ea880b10dc2024f87887a3e1a7bfc44f1efd139e2f484e69e930e947a44f5d808a3d7201fc01f007d18e621e86388c63001c3184f2b891a3caa7c4c5cb1f11107e023841e9d4f0f647534f4d8b0a3d327aac0171ea92fe61dd8bf897c30ea45f04bf787722fda30bc4590c2d073e00f81ce8e67009c3994171828a05c2754c0351d513d2e1d68f4a9f1b0ec47ce4f618af23e6a750c0651ec12c262e78b089b1f00947504b39877a2ce253bc06514ed332e1d28d8e9993332c33d86830d0233223a1c1ed0e8508ce2ed82329daf17747c6460788f23b5a033c0670c0d3ed61e88f3a9e9715d47a54fb38aea0f9c6cf8f4a97e70ec42bb86dd0ef607dc5f98d829f63090c73a4faf891a13ac26b4f918aea3e427d6c6030a4210ba795cf2b096d2ffe1de8bfe9f57032c7034fa98d5a375a7d3c5810ae2163a76fc19f1dbd0ffe1ff820c9843027400e8c209f4b16140bb820c9f4703f46ba4b0f87aa2c3a7d0c3df0d493e7e1cb838b044a0aca5edc3b917b60c9a7cec57703f13e6e24684eb09753e6602f8e689e433c8426b4f978072301a7cac57d04053e4e361820e9f2302c40fc4f219cda0184269423380660abc1194911891a15a425384d6895f128c2578568880b006c2e1840500ee3c8436344058bce006c2e1853d122210127c7ce771c193e3601c84189f17009c2e684049d47175c7514f5780ca3b847ab4f89862608827b4c5d91ed13e1e02986389eaf14747ab4e439c8608fa7c2c4e90ccd3e0e02e81ac8d77173401386ba9d33026c0ed82768d773a8418986ba944328840de8e990de53e0631480d50c553dfe0df88109443173451046d58dde1b540c04f5f8bb200d4259841888b7116c7af4f6580723d927bec5d908213dee3788e208f771ea405b87ba9edb17747b6421f9afa087a20fc439083d3de62b381ed0ac207cc06f80d9006a12d2000c1b700013dde01c816e924b04644924f75874615c47414f738aee0ec434d4f719ade0f9a53ac4570b8a29d2513c43f144d30866108156884306e428584209edf17cc37e4f6d88de1042316c5cf0c5a3dae2da86109e2b00dc78a4f638bb23d8a03cc5d900f13da62378f6280f312a403c4e4b864605ba30ac6151c953d9e27881389ecb07c40f681689ebf17647af4f63895210427b0c1f103de14740d24f5f895210527aec1c300ed3d6e0f881f300213d662fa84d29eaf07c41ca839903de06940d681d3069d00fe01f8e709eab010c0d88070807f1bcc364803e9ea717d47444f318b063cc27a8c3c507cd3d3e2f38e409e9b05dc1054f4b816e07e27a4c56f18053d1e1f387110e413d162b88be09e87065c0ce80109e83154c2974f1586463c5279fc28b05b13cf61eb819f1c19062e1eb818b04213cee0c68e0c9e730f5c0cd82109e6f15c47964f358ae23cb46e5858e9e6715c47968dcb0b213cc61078f2f8dca163a77ecefd09b53cb61d680af03f13ca667989e10872345a793ca6f09a93c8e28b85689e3f05841954f1789da388a78ac5df04653c4e21684da85b7191416bc2db07260b5a703c3bb1c0d3c4612183529d4f19dc7534f0b8baa08ca77cc57b1b153bc606681fe85bb0b6412a82dc9dd3188c6c74ee38ade37023b4c2830ed13b3e280814a9b570f3c6d54ecd885a199a75cc4eb0b413ab62ae852c9d573b84303834e9d4f064c1a84e278926029a70ac3cf05d20fd2703c16103f92fce0a68bf29be305040b64dc58af60cba6dcc1431b13193c2824b058ca22c126bbc3b307f130b635585a4985715ec5f74c298ae63852613c48d09693096049837d03cd30765ef871e981b124c6064c1b849639d219ec3cd067930661b983f4981f13e473340c7818e303a60ac28505c603fc32283dd05b1304e1128324981f02ec0084c0d81ea029a604c22504e9301e2ec8416980b367434c4247848e0d32601c3e51803363434d4bff8af61b3c1008031017e05640084bfd877a15ec59c4bfb876215dc30e869a97f305841944bf7844a0c9a5a1c3b505c22d0a5fac42b0b752fce32b832897e313cc2d34bef89e616925f5c5470b452fa62a385a097cf151c21681910a5d2f9632e88da96770f6c59d4be38a6e164a5f0c15303ed2f7e3bd8dc097bb0cb45edc39705652f661c982b297af0f4c35583fa9687) (q (ReplayFast.packedGroup 6 0x2096058881c81930324008434d85f20f641a6477d85f61df23dac5371049082e2c18f2f04151ec63d88fbb0f69427e84f80da821f001c002810e91f7138c47d51239f920f7c7708e0ca10f15bc843512187121aa2814d029197d447e29f884ea23b3454699844513bd2f761dc8bdc869f0f64338834ea13b427488d8a170226261288dc115022e253a88cc6e5041942765318a030232256a52dca5b213a2d8a88bc5831e5e0832410c0b3015e20823b7c3c51fed0c7632b876e86330c7418c45ab85f216aa7edcb631fb625f288ac5371209444e21785b70a0920b6058882c980330041f451118ade41123b7c76f07d5405e1be9016a21f160c1e283a51c251f4629f87d0a21b0afc649510b8b6e16bc3304f498c3a3d22884c5410fcd441e32b9087874a421c82250fb878a0f0c87d4f95819a3e52700cd6d0e3a3802882c77b1851440e1dd81ed0b723f2c7ec51018a82202a87fcf71041d43f61e58f308dfb17b437e50fb8782219287cc56309b50ca6194864907ad40062c08e108f170d843c543d787ae40023e0c3630f813f3e0058fce9b3f3d2c6cf908ca1ef03f46db50f580c614aa879c3d11f4543c61b181c6a1df0f4c6bb48e58cba2392510c01b1441414e1db9052896b123427484b4860b0dcc1bc8304a0bb015482e809aa1db018c1264f83a1c63e0a845d0e3211543ae2e78276a1d30344873c15f03f905161a381449e8f0f047a350e5941e25f40898a5aa1530f4c85450e3801e003408750e1898a14420a2c14521b9437e1be822b011a09d286ec651060907fe2be815f03fd0b3e0c282ce9be337c41004d7786f235da86dc19100aa079286cc3d11c19435e15f8c42a1ab0e7c18b46bf82e61afa869c71d211907fe06981fea1a306742168068a19f26a44d584411349433684a905ea10339e48408010a197180c71c50c985060e9c35c49718b5e176c4b845df8bbe25c284dd09b09ad431e2be8743091a366c81150bd8c8a42f2861c2272185431620784b89e8f0d647a3435b8aaa07da0c0c6d703010cee1ad833a9fe314f47f846758b7619d432086a8a187035415846538ca6140418250c186b242421a7c301069d42fe17b8314a17b0b7c12183d51b79119e233809a8a07140c32a50bb86060e6a85cc00f01b542be05190aea16f0e8c1f44c19879a306285ac425091140f61d1903ca167132410850b1844e035415a50af844e036a856c02901b542a61da83fa9b2715dc6c950438cee3b927d8c17703890a5614a87128cbf0f64821465b879a0dcc1fb45ad8cb6197c2d642cd84862c3c16b839705993c468548b0e85ab082c0b98f111f621a7416a50ab878a4232854c3971f61429e1b383e686230ec418842cf85fe3ec2052c2cf014942963c28dc0a147175415a50a18dc61e146c34d93a142361a188c6dd0ef6364c1888d829e8f3d1c35f4db1876215dc36e877b1b613eee1e48fba9b633e346d8869aa1431e0c3608be0a13f00cc0188324a13b045c4be4de387b6378a84dc4db084a13f214ec3a1053942660028168a12f0ca401b8326a12b002c00280dca06708ac8194e2b9d1e38aa849c265065542461e083e28d2f0a4c34b504b8baa1744195502d884a412a713c5b90b6a19e2321c6050cf10b3634e82cd069d066e31f8642832b066c0ca80109213037c713461985e640b2052c0a50c312036406853d12112cf63368b3ca11f14042b4508d87420fa2374c6e90db207122d8c5b10cc12fd626b84d909222fd21ebc3250bbe0ca2123c3d7048d3ef617c8fbc92e309dc13f80590499046e4b8811aa00f401c14e503982c640e2845c05d034542262fd824c9cf700d473d50879b1a0fa2804ce6d000a39ea0cfc2f9033d3ee68048fb8a0c717d4831476f8ede1c821ffc58507fd421614282df0565420e73680051cb542060c48212a0ff10942954c1b831e306a83ec3d107f141ee35386a50c7a19d283cc39107f141de05f80a6a0eb0ec47c850738762364a838c43713a13f1e1d88fc6a0df383402e8d74a0db0ee40b280d103f9088e39c8df3044541ae5a48a5b057e2daa834ce790421419e2af84daa0cb123426d50638bee1aa2830c42509a5417e014809aa0bb001c087505b8a0a15a282cc2fb0735186e706861b1ae9415e1dc822f02ca0c9282ac0290561414e1e983f8a0a3017470f4bdb84622f6a7b5c2eb1ad1091e0cd824686a3173c7b58628833f067c1a8504f8ae6126c34d504d8afa3bfa825cebd0a553f1e6c98d83029a3f1a824d04903513fce1ef8ff2a0930bec09f8324a08f03941625045874a1a62821c6770d51186e0c18e78851b0a3430d4f79884a3de4295504181c60f7c6ba84c9176540fe2128482a07b3fec7c8503b8b0a35c281cc22b065540de3348ee487db02c41f6503581d235c2819c163064940c61d18f90a05f074c706502d8d5a2dc2815c42509b140a624e8caaa04f36cc7c6410d8c8a0432812c28907350aee0c482baa04739e46ba502182b6058c008501f844a3c7a80ec0d10021406e7fd8d92a033056c0b18e78823b04743754e79821239e280bc22504ed40561e5820ea0271dec34d410582160412808c577076240240fb500f8a920792083c6ad1f4104060838100a01b08bc0b1832aa017153c5bc4fc381d20f2c7e150099b66360a803c7030dbd401673680051cd5304e0b08c12a007) (ReplayFast.packedGroup 6 0x138c2b68e12a42705cc0f54e0b8c8a382a908c56d0a8244142c7520f879e0b946b45105a20a1d32906c5390b1d482e27585a4a40f0edc2bd8b0b240e0802904c6730cde16ea903d0d923fa1ac28eec5832029401e05790071e6d30061d28c009b470f4486342d3850a0b4a2edc28523ba0b8c169c2d31b46176c15852058d560f4c35252039ada3592900cd75160e3832374c3c50dd208326b7c36b074a35ba8ffc09303cd459e32e836722cd3106320863d0b752c5e22581ce843f0064022821f04810cde19b83331881023e58f8335162d020e0478083002147f604f8031160d29b62278a6c9e5b35d41c4820296af2d5c79651fb836223828fcc041002a4662839cbb114d2045c4c84c21a0e630847c651f78db61de48fa44b78816034c25b51f59f1a3dcc054861d1ec147ce2bc84f90b4947c6248863d09ad1cbe2d586788dff17a402280190dfe0904397836300ed1cbe2e2872f0d8d1bfe02285c500321be437f8df30d9208841b48076a3df011431b917e9edb045c720451983a611bc7b68551094e128428c518da31a1b128f6d1ed130610d44c051ed889e110c5c348e18032010c03b472d9142188c47041cf839e1cb48c5517f808a45fa864d0c90e3d47ae2f39194a3d3096c1695179a2f21bba892c12920bd366e0a18d9b071208027fdc10b085d3e5e0f7857b1e1a14647064e9b878a0e8c2b88ffb03f10d961b28d6e8ddb12ec7cb8e22856f0adc159809f0dd903261cb838d064902f605e80c895e7031474d480d95e625fc0d88aa08c2b449440645db8bb61852746c0091d19479e65f867f1a8528fe8f391e91486125c51f51e98936127467851e79a6a292424c8cfea3cb13c424551e38ae20e8c70851e18a1e2e6a8efc3a3230545b61b5914322d90d261a4874ca3bb0a1417182d8a3b70f643534a25879a2892701c36d1c0547662a091b6a3af0f4c35450d7950a435c6514dbd879e0b846de51d596b22f3415f8a68a3a7032c1584a2586da289278fc37b1e3d47462a0858e867b0edc19e4c878532321a6e1c3cf1b85473e21e8457138146de8db863ea39b126424b8a1a99c347346708d5d0cfe3352670c67b0d1233828e6ccdf1ac61a0c6ad51cb85e20dfc85b51c985d642da099c0e5015204ca8e0c3a3238103ae17580ea97af0ed45eb513f971244fc5d651c7812a04da71ec2e11c7942de1db83f49f4b0f1485b4d6f9f4a35bc7a851c58ae24712887c56f221d47161d18e12a38711144e14e0f9c1e0f9a8e0c3c307d146fe2b79038a37b153c5df4bdf97be1d32372c6e50b191a4e30486929da30bc47684d8d9b1a3d428ddc37907f946e61ef8f3a9de315f47784c05874a30127cfcf9f17ed46de6e585929d7315e475c51b595ea2be25f6cc7917da0a645184e3d879e38f28d9c57b0b450b361ec82cca363319c21c8c74a25b44b42218459089e339a8d7c4350882271a8d6c44d13a946ae5c58b9b0872261a88cc583079244628d4c59b0ad1469e6be8a28a0e311448385155a2aa3d2a8d2c14d20e5468e24d8b8ea3430ec48cfc6dd0ef6413c7c6519d8cae0534808519b8c3a02a4813d0271ee546660898070a32f010408b845700e9464e0219192a32b17143055193803206dc03b4af5a3262bd42868ba4a327142c2848afe9b3b0ec46ce8f729c8701147214eeb809a3baa8c8c047002e06f403b518f8cfa2f228c6ce2d083d2ad602181b7156937f62e184511bf9392e01982a7024639aa01dc03b1c95462e00a811900e92ad62288ab4a313165c53747d98c461f628c3c3b703f946162fa860104f1390e2f48e429c270f142c18e12a3070d84848518180aa026a8bfc01900e945f60138a28a2f717ac3ab51799c5a108a8bbc313159145d67fd8d66a2e7268c21a89a4a2e322d4487c62312311f5648787d509be1f62487c4e509c6243a1fbc3b322920fda84cc00d213145be1d9914907f145b62a085929feb0f447fa516b82ea0f2488b42058af608127cec3b9044a3e728b4c4ef0b41459e7179044a2cb0f9c7078592a2c7450c5f150a7873e429a81cc5810a6e163a202c047080918c60f68630859f0ddc1674f8986fa40e27a2c0231f1118fe1d48f448a070c0c281428d8c7e0a32774c019167d0c260118308875f0ebc774447f80ba11fa755c0651d553bde1d18ef6a17707c485d4bdb8ba22f6a8b0c51d22a1457e00780e0938b271422489eaa2bb0c9c52b8324a21b29fc8868c3a801f003c0b4515b89ae124c0705159801600140704ef79dee07e23bec15b0ef9455e07490fca2ab36cc6144fa5878a3e926b5cbf31f1a0e5c6b54e31878a38c23d8cc290f551e7e3d8879ea02b03a480a51539dae3fb28a8c065085d453e005800501b1446688c8590a25f44b44e2912f13d545362d7842ea2970eb40fb514987220e2419351479d96136a8a2c5932287383c1f55141801e002406e513f893a285a89ec14302d144ee24284090b75394e1d98e52a27314fc2a0878ea26f01bc0e3513588a233c27dec1ef1f7944ce7ff8200a2630e8c0fc512da25a33f421c8d20a25f10dc4e9512d888a1144672512b8ada23225b3c68716cd1df6280877ca25337d420886b50bba0caa893c22b00720caa892c80b0a72241282dc53711193ece1d68fb29f1f15c43cd42fb85f60bf482d4f2f874a3d42777c173222d18163028eef1f1d)))) (q (q (ReplayFast.packedGroup 6 0x29dc0338aff0a2a464c7aa8073022241cc26284bf2312244427e404380462e0c00b8b6f003a2f1455885e70bd217945d28b59179a11741278a7700ce095c1658b4515fe141c4c88dd51c42010c0d8813d06621b52011cb6f003a2f142d48b6f052e2ac410d8b4504c20c344c88045057a00d450e802317a23d1437786f30d92462c54d8bb114d2039c9194023857a00d450e821b168a09841868991008a005c55889410046462c8fd8bb10a322bfa011c01d178a2ac401186c71be6296473882911d4a2f2215ec21b168a00745e28261061a26440228ab10046005c49f83ef143a0af45e885dd082e11742378ba51762289c03c863723150af60228ab1002e3d1437786f30d92462c5d8846f06120af21f7c21b168a00745e28261061a26442e28ab107de2f447a28df30eba182a1f7c01d178a2ac401180170bba106420b84ab08ba2ec45d2829300f229a2186c26d16dd098610d8b4516de08fc1368990847f10c400e8bc5046a01142228457174a2ec41848035098a287418686ef1af6098411f430d802e39c47b4430988b62f2418482990e1e2872184c01d178a2ac4011823514b21bbc6bd823f098a098626391d4843709845b7401796de0fbc5c1830d003a2f145b783ef170616a45de821b13222ac400b893f0b8a1c445ac80450c2e0c2436386c502e637cc6bd81df04420904183833107020fcc5ea471196de0fbc37ec255170516a62f4829687df00747178bc4870f353c8c8430d84c22d1214bc25516b1086e5de8b6f003a28845e241bd8d0e2f42039c457098e2ec2027c44523d501061f78a1c803b2dbc10d8ab1037a01cc00e8bb114d2045c00b804104de099412c8b83168a2d6414b830d00e21b1c0278df315fe088423485a9174a01e621f8f6c803b294c1378a1d170600741388991052e099412c8b45061a01e2039c073043709c44c84073977a06f45348ab100d6010400b81bf04de099412c8b8303ce2d141868079176241cc22a8073070e1b1c5d28df308be08843c785c7246204c203ccb5914d201045298a1d23321b1c3628df31af6086c1108e71052216a45e4823f00f247521c3c04100e61b147168cdd04b22d620dec1bd00be2d641c386b8837b06f435ccb450c8f09945b741bd956206f45ac84e784b22dba1f7cf5f179106f60de8ba5098e0b645d841bd96de09c44c880230ba625042f982d91762294c2388a1d09922f340de8eb708862ef41378b8307de2f242e382991ce2184c10f86ef0eae0ccc3238aff098610447248dfa87df11c425482c8837b06f41378b82870f2dbc13889910032174c002805d00c22bfc5d284211d7e2ef216ccb6f05262f14138899104de2e0c16c8431087e11545d28bbd198a1344761851d0a0e2f3455886fd15fd0b661498bc516de09bc5c1827113220064022829700ee1b1476382bd81ce2e9214bc1c3037a2ef47618ab085272dbc53a8a1d0526264414b8453177a09b474e923717050a5e02a8b6f024600d42f485c50c161d743ad8df31af6039c5d28461013609b45c18e21128648d2149ca75143a2dbc091809f1d522f2401a85e90b8a039449f8941008a006422b86ff09ce390c5c1875d0eb61d7c15e8df31af61b2452c8221048201dc148829705260bdc1e38e6b070e1ae438a84a509621c4438f8f8705b20f8c5d28173037205e40308215177a0fbc22e8a6f11fd29d6072893f247626440228457023229d48f7523b96de09b45c1868d177a48e674e92378d122f4291acab103922bfa919c4c7174948c67648bc8a45f13145d8522d898a2f327b4cf69179146be1318b6e9c5f1a345de4a2184da1a345c141cf839e288450e91fd156138162b7865d1c5e3702581c01b089e2c0a0d4c009000a06a22edce050bb5321e1d1871d0e3e35b436e8d65036a07da519cc87146512de2be84b686cb0e7c1b24407804a101a899c443235d41c622490709c070f347014eeb887a3baa247c625091d18de022863687330eec89942fb87320bea7a3c39f1e8d19d61ec867492e3173c4b84b3d86c62cf27f8c3631fe12f6e2e78bdaa1a30424868503386fa40ca83dc3d920f548ae24684ed09ad383e707858ea3a70ef48e952298aea3bda86ac54b0b4d3fde1ac82f721a904561d183c50b0647141f481151fed489e1ee839aa2eb0e8c8ba5225874240d2911c3a91f210fb61f69030a41739242b451ed873e384a08ed1dd01d2047229ac5351f4d407680e871e9c6b13cc71a519d864e46741924dc9a28640e26c6c56f18bf0e941b38d8d1b8130ce2b79111163f372481c453d8a7a19b43484b1b8ef63b8a3c0c5830a821ba62b7858e866f14f4374408f8f020cdc0478b1a866f0ce419b8c328f03317c19b8b1e870b15e4905429d8f021e143818727053a0e141f251aba3da46aa8a3cdf7228d47d6731832ea03b1b743bd91f49ae3131429746e98b0a05dc374476f89ea169a19dc76f07d50c061d08d7085b30bdc19d42d387aa0a1416c81ed077a0e6c17f830105a602fc80e4cc7a446331c33e8cd6a44719fc3428d4c8fb31f643d74a97a44625d459081bd152d488e9118967036e2b22911c1b3036226e24e0d1af13814886005800501b5487e2128f849ee33dc41064b7b97062de43408b7aa43b05dc29c9116a43703f4109521987b603ec10852178ada0f143118c00a42b1d54393908c9c27) (q (ReplayFast.packedGroup 6 0x36e42b442bba0da362c70381610aba02fc15d8e0d0722052c8404a0d879a0dcc85b49918e3e477a4a0c3b9044a0be48ce493f8e3a1d2c3bc83e70dd21a2c88849118d56375a47fcaf321cd238636d874b0ef23e34827859091b70f64427c6770d491e3e33b8a248ee317742084761874605ec2c28f708ce30f6433886a88ebf0f0c81e46fd884a123427484d289ef15f427b81ed091a487c25b856901ea03e4280801086771bf419d475b8bba121a38ac08d059e020400842119e860842069cd991fed030606080d3002114ae216852a8e232f7c2c746ff8cee197c2658530833f0f7c33b819e8d4b1ab435240798ade0d9c03c46fd81ca487a378c501032e0574506418f830a063c57940f7842603c607b80f08dab0f4430d46c781ee3ce235cc56f163e3702346c2ef0dc1199e35585a68c8f418c30846399b6e134489146379e86084a30bcf1b052d182e0ff83df0c35081635a8ab9040917a62098411000a45322f2c02f00b6026a2e2c57b077a1b3c05f820101a20f7c90045c19b0e0d9c7ee45bf84de09b424545a985f20dc475345198aba14aa273c6dd20e9129e2bc8de688f3418434e8e8a88b719dc29744218d56168a1f7c3b31c9d0e1e19c821e8667372c911431f86c20d8c1ae87fe861b0e947e2904482d3018466240e781ce05a200ec053086a00747594309805e11e479242ff8be6463447042d9860e19743328b80859712342be8e79057b07b46cd8568854f0edc6d1429789d6199a149c3bd040509861c88da684ab13ac77d424f91b620440a9884e825304a401480551cb62ffc892423f8de23d1211dc3a30ae214dc800421b8a8238420e7c3bb1f2906f61ca86a682d34734509412d89da033482640e7a27e47348d140978b0640d203ccc1d07d501d61dc85aa80e7152c8b440638ade3002021c3a50ade15047414041837606dc4c3403b8a8a1682011ce090cfe000200bc049013a3c22000c017178a00045ca802308a2264401d80431706008c0008b95002e2f142248bb1086e2e94020844d177a11444c8806303a2075c57f8ab11c421bbc6bd894316b2095c5b7406380862e0c011843100022e5400b8bc508922ec421b8ba5008211444c8805b089a2ef45b78257025a2d6476a809b1562002471086ef1af6250c57f851d098e36d2021c017178a00045ca802308a20c344c84041802e2f142f2922c8047008c4c88017178a00045ca80411b9a37f2020c75d0d8e00045ca8017178a170c30585e70bca2e945e68001172a008c4c8801b002e2f142688a69232e48ba011cb6f0046095c5ac403f85fe3b3a011c023007746bc5a24023802e2f142f48001172a00ec3ae8f1c803b1ce46e68f8a802f007400b8b8304de2dba00bc6b9002e008c363803b9b9a00047c58b948047139c5ac804500022e5400b801b00d63d748c98075177a2bfc2348ba500462ec40e790728047139c5ac8001172a173423d8771044228a4183866317a1005e2738b59008a00045ca801b086210e4227844b174a2ef45d885f908d2131c57f8a2b06662f4451486ef1af608ec26291d48003005c5e28001003b26441388b6e802f000491d89908003005c5a280010c8e2f1200bc01700022f142e98039003a28bc5d2401d803a2d6400084e71789007600b8001178a174c01c801d176211c420b401d8032005c0008bc51d862ef421085f315fe01e4534805d05b1000600b801d00023b5c5e8802308de039a011c0011762010c2f08b44800300ec5ac8023174a0074218806b007e2ec40218b450082094402f8063170629a48398aff1dd638fc000404380762d640118ba50bce006403c8a6900be010201fc01d0862005c23784ab09522ef450e8bc900862d1401f81af037206f457f4043894e12ac00e846f00762d64035801700720104128800d00c607943b58168807700ec021821b1689010e02186c90ebe17a400e84312329010e022801d086201ac00b8073168a00648bf8077035e025c2378bbd03722bfc02181bd827e00e425584a70ed6387204bcbb1052641ca039c21b00770074218801717061bfc5b78b45007601cc50e82a71e2a48da01dc0170d8a35ec04b868915fe2f4409f8ed71e2a035c01d4073802a0114218918b1eba2ec42378bbc80832dbc0118ba50bce00742188017128201045e68601059609541278b83168a1a3400c8bbd08de2ec403c8a6900e6044408c8a1d23fa085473b8e6c80e700647a7404180462e940208bbd0d1a1bf2021ced703790106023801d08de2ec431c8a270b7e0102011c04300462e0a021c01d08ba38ba00ec01714ae2f443448073170600745ac802384aa2dba00ecb83002e295c5e880e716de09b400e80171282076401186b4803b005c4a08b6f04da264422c8457177a2ec40ec801d00861ad2073c6871779008e011801d008712842538ef48047264402285e90032005c52b8bd10b822ec414990730ec1007601c8dff0d6a05a418f84ab094e080a00bc023170600745e2923701ce010c5d280231706005c00e8bc515623a744c88a73088a46447bd8b4481cf010c5d280231706005c00e8bc5156210c423b8991008e0e1a021c01708ba010c039ca731689010e00b8023170600745e2804324722642021c04300462e0c00e8bc500e62d6411f86fe80e7008c5c18ab100d600745e28e210de61b2400b845d1282) (ReplayFast.packedGroup 6 0x11bc5c48aa51efe26127aad0bb0b7506ae0d5896312fe07044c34f4f8d623b0a206c035081a2c6238bc5af0e2d3d262b28652917f21a488c88be9e730e5c143909e96332c6415a4f299baa39a42974f1d9fbe3c56910905e8dcb160c37291dc9e1f301c7114db99cda01746dc4f09a1c6043c0b646538ca60e6a783c4ff0ca63f5277dc459089a270a611cc23178d3bae0718fa10cde3102761c097120d3afe3a58d6d118a47744414eb78d3a43e2754c481005e12226cbc3b91b2d3a9e40281049c3b3a3c70e4097812e1f72735c69d1cd539ee2c38fa8812f39ec04b8115111d3a7e3208c410c4a3f4273dcdd91cf6161c6db81031d3e03547a18eb09d3f36dc75881031e860f7c35686a501c619cc3378c41099218948624e9b8bf214ba73dcf3d012e0e8c73d83e907820f0c45f4e7b812e1c7c36e9031123139de8018754812f025c42c4e6b891e48226e3c67706a533362b88848984710dc5d34c1394e60ad255ac5d50c211e2e2c3878a92073cf41c080bf170923c627186c291a32e645d58437088a2e240178984919705ac5538ba909ca093a265c4cb14dd11be2c3846e901f09b45b8480583e2423a3e0c02f0072077a3c6c48d09a63cac620445b8326116a3c5c55302d61f44553875b8f361e440a987bc8e7f122424185d308311cd614292268d970f148534097812e1f7235dc78b0f191a461b587c088df13f423745c3857e2d42237c7d517510c7e2c18f9286070c0c767419d833a41a205fc31f1009025e05f85870d5a386c2e191b91f52035c2b785e7012e43ec3459086857309ec2f08486812f0ae433280bf0b0e1ab42e18fa901ae46e42b785e7012e11bc5b8826f17a61a1c5e3446f835e330c66f84fd084a026465c89bf008e2c0c65884710d0e335215cc0bf0b0e1ab42e18fa901ae46e42b785e7012e0ef40b0869106ae0ae4237816115c20d5c112901f18262cfc32685d10bba350467d844d0e6911be1ab85870a6613f4262846e85731a8c15c86a68d23170c0b080bf0b0e1ab47d480d7237215bc2f38097077a1a4435d837d19851aee2c3853309fa13141be846e8d23161c35686a30d4e0e441be83288bcf21fc34885830b221d2c6b691dd1185170e05f831d8a82206215cc391065107166e08870817f071405f85870d5a0ae406b8fa9063a025e27180968573161c0e286ad01ae1a4415c446fa03e304c04c864d0ba21d6a15cc587063907160e280d705710c7e18f86ba883b06840cc80108573161c3568e1b177e107415c8690883b154c21886ad0a0e2ecc74f847b08de11f45d38bc7172e264c2f3841d0e7e1b2c3418ab50002147c58041c5817e071406b85c2838b0714404c6650b0e08443fec6ad17a5071605f80d7038a170e2c38fa9012e138c8a240979196025c44541c5838a035c2c386ad0d220c765df8dc71765071606b81c5228a088e2718918838b0c1c2c382910d5a1a445df8bb30aa63a7c23e847b08de08945d38993178e2e5c5a385e7083e00642e18222817f161c1ef91b9038a02fc18e831f0d4a19dc35dc36b06ce1ff218ec0bf23720f7c2c386a50cee0e040f686ad01c6333428b851f042642cc2678cc30ad2138c2be8918817f07148dc8247017e0ae61b58361101102fe1ef85870d4a19bc35680e3188208c437880bf038a091c47b83c10cd204347f98f49063a0ae2123c3bd048d07168dc83df0b0e071410886a50cee1aec402c31f10091aee33286ad0d752016402836911a11aee70d838119bd084632e88d4838b46e41ef85870de21a9433b80bf038a23c41b1880e817f02fc0688e790421071606b83df0d22161c35686a523720714405469189c6240a0e2c66f01c63104118810d0cee3fcc33483df2372161c2c9874f0db21af43488657057217643788e6b02e6147c89b81c51a061aec6114e6ba0d242cc0b2803d1a7602442a942b9877a0ae415a8f9d050e3fb413690d11ffd393e2d785f70832121a721c5410f21189631386250b7538fe14282df056138be79490712386338a704c0bf1c11388623d82789c1303447a148fb89ca23ea053c55f014d195627f86549bff28b42984dfd89fe3a2a6fdc39f21812c560c88b1485270ef42ae850105260804068816c88cf016c2334de7872641bc72b4dc78a9213f26dcc42d0a5d2c560c3801095370ac415a85cf1629067673c819d1e86395c54d4c13877a304a6dac2eb2375369e006800502d9046e8ee80e90235366e73d8c269b3300342174d6b8d6646f236bc6d70005353e359854f1931091e0f7836f044a0be42d580c9048e415c1438fe68ca33f5c71390ca8c870ed46d54345868a19443214c1d875207e2600c5b31e1d2f7e8aa88b697ab0f7c30d8bd1877a43a25e6c0c11b8d2f161bf91c8977b160c4484bb18ade44142c84ba58dba35aa5cad0150eef1ddc79b46c38b061b0c8ee4b8382c207820d2cf0703492dbe7b08c071bdd039e073913e968b3d845a28dee96b30bac5064b45821e301a58fcab90d6a39fa57fcb97156316745c54a9b892641da53bc3c3211929d63328bba81d70de40754a698a820da4702472f9fb21cba474c8e90c7e216a04bc3a5012d045608a8e9a94b303947054a218d662882517c5411e6928862a78b6485ab0ca451242cd84860b3407282d4943b03a41e585411e61284e5a0857b03da1d1c9028c2d0982))) (q (q (ReplayFast.packedGroup 6 0x3c2421283f105d60ed4329860f0c1a2d8c7b48531081a1a74841875b155a258c5518a271409005600a830501223b0c1bc837f07e20bac02b83b50b0e10946f8842908f601a412886011b4e092406d8517049e05163ad8a9e81b7015c76183b50a6215941498f071cba1d6c2eb8e45155d01a66f8842908f610940348279126608a446585310d3a426c2489208802b3b0c1f88fd31d860ed402b828906fe0de40488305002a109426e817308623b0c17580571c862d9423d851f0ade199472287a516a62e8c88c8eb4802b1094218902b1d7a1a7400081451cde036c3ad8963154628142f7801511a10c16761837f0e65024676182eb0b0e0c140488f7e860b3b0c1bf82891d1e089c087800505d60c142128df10852180471043059d860dfc1448e8f044e043c17580570522161c89c84fd0faa11bc4c28af7167e12f46ea842b0a3609e45a78611000217c42de838685133cf476183d105d60ed414483f4856f089c7f986c304e90a267a78ec307a20c7476183b51e9e0f44706819705d641bc14482b7044e20d41e881ef1fe63e1c1cd82790c1e2c4c18248d182d61d6c4b18e4115451cce02b8587227211ae2a9846e85133b0c1e88e0d032e379c113839705120de414885871fe611ac0488273005e13f43ea863911a22cfc3998b8888d7089c76183d105d609e48318f870c1e48242354deb94fe045c4d44de393d22cb40d88ae080af3b0c1758056960b175c19647419c3e39b41584653890a178413c405780ae42a2211c5f3084518961da8e6105650b4e1879176848b0a143a090c3048a3d5408240579d86015c321862484970b8471e824b05a518967618057054b0f3c1708285076a410c7058ee51bc61914072810b0cde19cc6de8a5d241e094412d90851c7e187431289330736194c1828deb160a002472d82010ade3d7c2af8e6b20fe418429984dd0b261d343bd82a5063e0e0c34d4e6b8b0e13f43ea85531eb9396632e887286330c641584e4f83261952593c1b7164d391e2e790a29c730e5c0a58e569c1313fc3c64df1884a12f26b8c5e122a52d363328758956b1a0c00046019cd209343008efc94b73b0c372c2eb076a1b9245fc09b00b612f47a084fd0d3a419241ac22720a9015e76182eb076a015c372c3d307e91b0e0148005044e37b415a90eb1631195632f86771ae1189e6e08834885310942978eb720fd01a62148068897b136475e811c895b1094780403f833200fa231c4d909aa1a74765419d92e23c0a068c27d156a09d202bc057033a3b0c1bf85870aa611ec231847d07e20de41b982eb076a13a406884c9098612b410a8933097a15fc79142159e12438c84581ed052607f410a853100be4374339866f04f2409411485ba895b0fc4706851f1f910346761837f0b0e015c2a9819d09d211ec231847d0a660fc41bc837305d60ed435890e501a2488406d84ad1dfa14c42b28653054609e48c2824c895b4884734869d04f242bc84d40d1a1ca07b414980d1049e0a8c1cd84ad20ce37c2256c1ed09ba130434e85690a6215ac0b985930e9a1dec45f86e5054b3704439424f84f2093c83382011b4e39bc7348530849f1a748c290ed0a6106761278ec306fe161c02b855307e20bac1da819d041302140488267063a39b472382b0833b3b0c1bf858700ae154c212824f033a0fc41bc837305d60ed47ed84ad2116420c73686fd00be1a74298855d0aca194c15282a3184e46141048278895b0bac7ed837f0b0e154c21283f1076a07bc7068197063a147c1138035090a183430784ad05660e6c18285b91f0112b61bc8397051211ae2dd86650ca906761bc837f05260fc41b982eb084a1034706819d1c1202447ed440da1163c242988c110d3a3992127cec306fe161c02b855306f20bac1da8fdf14b60244235824f243e135424990ac849f0a4c0a2c4d91e020804737811d8d3a14c206dce8f24423db202bcec307e20de41b9837f05d60ed406d8057023a0514263908b1d16043c297855d0ac6159432984e91f320a247238e4f1c72183c1148278828b047402b80db028a3b0c1f88e0d0b0e13a426484c303de3f242bf8b4c823b3b0c35880db09ba0dfc1758b650ade442436188cc80af036c761837f06f205140b583f105d6161c27e80570992131c08e831d20ba2a7c12791ab1ec629cc25582b4863b38340cb8e78823b42c43138e6b0979015e2c380db09fa1374761837906fe0bac358811d04e6099c332831d095a12ac89285e300ae10b4735852e863b0ed415a82b10c4e0e5c73586551882475a08ecb6521ca150488480a9023a1fe206dcec306fe0de40a2831d07e20dcc20680db211610947bc869d0a5d036e761837906e60bac1da8a5b010a024406d85651197140472b865281b73b0c1758a5b01223f7c2c3921f0afe036c72c8ee6881b0bac1da86b11c1a065c206809104ce379c7a1809f0561103635882eb076a3f6c04f8ff5207e089c06a840c863b0c74465419d9c1a065c0ce4e8ba11641fa0a2cec305d60dfc1b9837907e23e2c0f683b50cca0a4c7e28f9320fe3a2c0a2902507364824307822904f202442398e6f0bc60a940fe4f939d86035c1118f929f8b37b46ea90f49f270bac5b14f8b81ae3e1e2c38f7f89fa1f545b14f7b8736194c86e852c9edb42e40d14f5988563d627b4c5651e0d397e0178e5e9ebb) (ReplayFast.packedGroup 6 0x138c1338097002a088c43042898446025c3d342238446022c2b6858309c6164482186e48447025c2c180150ada47440b6c74d0ef6189a04bc08b0a7a025c1118288812f1d54393809702da0d7c47b4097812e21fc29ec56d0b0647440b685830dc90a966b682a486330f540f683bd050a032c2ed41c18746070429e8f510db606ec90141c19ace0e8c29e81c11ea10a2607f86450b260a24361428d8c8a1bc212dd0ab105109462b691d0812f025c04582e9079e42dc1bc808b012e0f3c17481410c5e42dc33280ff1dca191416d828d24121bc4128825d04b6178c55c812e82db410c0454141876e07b4174828501960c6439a91d3230e0504113816c8e670ba450646f181fe0a2218cc0cb06311b963a58d6d1c3223da2f2cc1501150a4e1d8856d11c1093e1b6847c812f022c60a854105d2025c2c987810447137426f80ff0c8a40ac44340978e961d346b686dd0ef630a47718097103a20a42c18e190dc220aa04bcf8d1ee62c4439685831c321b8447b408b9232022c27187dd0446025c12787fb185243cc3c1886d0e361e02127c2230116025c61487830e361de46b690f309be13742b68293049e223a149c8870f02204a127c5830796083c106858f01ca05cc37242238116138c378856d012e093c44b87fb05de43cc43685410f02088c3a6877b1dc61b8445e424f8116025c87984df0526179445787f110c615041e5824e8bcb43cc26e856d05de2ce406591870aba04d409c80e501ea00ac58385e521fa223a2f2c53320fe1792149c88f07960a4c40c8541049f13742b6824f22d6386c47b429389be204c149885081171d040458267816615b4133408b8e82022c39947418e82022c00a88948e83022c3a08769002a22d23a9c5410fdd1d06378873398521e0c38d8e430b251bc600a87ac8c4f30a43d746019cde07f2105c0b31049022e0458097041643cc88482ef0b261d343bd84d59852218a105c60109e22d8a0d0c87723b2209a0ccc8bd0c7e20ea045c6f1011615043fc408b812e0bc4378808b023b15b410382230ff5022e378856d0b0616443a6877b0c02025c21284f1023a05cc0d081990416039426a84930022022c09b411d9c3619dc32f8a25023a189c2ae8501076e080c6088da715e51bc630086f10ada160c2c8874b1ada0f2c18f80e5041a05cc29986ff89e240b2378c56d07961804278824f17651b96299902c8d8714fc442460182ca1802329c07f026d190e5bb86831755170e53285c3177118de61487f08c4f15b43fd8627236e22f2300c0970b0e154c1788b648bdf0bc46b445e589be1504409446b8b0e11aa1fac79d1e961eba111c86d22d623020b2c5410a7e2042078c4e30f25025e48380f1012e0fd42f2856f0a820dac1d28e0f0b06222204bc90721ee025c0b28e370c5e0bcc65082230fb117960788814869306cc1a445c987921d822adc00911fd04a60948e948a7b15c46434531804a3b62078c49501e1145e2b186fe87df0dec5c143cd879a0fba25ec5cf1b7501ce2bd8072895b005448e449f88c23c62248c4610bc911f61708e52880f1724203431994ba0a141e782e112660ed418c429d87420a72214c3c51ee110361b1853c875b0eb480343f587860f1443340f181e220642c388db0a8215b447b916b111d0c161e183c510d903c60b284e309be241c26e85870d5a103407e80f11dbe0fd4428830511e50fd677583f51f41103600a87b700c61eba1fac42501fa135410984930a3e3d0c3078ea8860b46844c8421b8ade086a0cbc56f032d086e1d2821a85271e041d8919f0e99093e88b8f3102e603946f841658526093c18283f5078a05921fac583225616443aa87270e9a1dec3fb83a517621a643f586571e5e0d5c1d28d8d23061fcc7db87f4860b15bc149824f0b0639dc2c8424f8526093c182916d0fc50c16149824f0fce0f0c0b240638786018a149c58711b60c1414943879852228a182c56f0b0616443a58d6d10160a9670c88ec8527093c43f428989e240aa133cbb11852188c2ad849e849f43dc12740b7816e1eaa031c62300c5015e1dc805682cb0e942a0836b22c903c6078890281ef0e8471940f18de203dc06280b901e218da07bc6f102ca03dc7a180f1014d05961dd816503f9093e00a824985e638dc5b840a79aea0e4c0538f2c842b0eac743420984ce178a0cbc3a51c1d005676180150c863b0c152801480af1dec02b41679dc61e820a2c5f90a51036e6648d46812319947228bba80d31e4c3e3916b0f4d015e5fd8ba4807b11d425c4015802a3b0c6da82eb00ae19947228ca4802b3b0c17583b51832024406d8ec305d60ed437283f10412005476180db0122035c21882eb00ae0fc41bf8379007a043c871908b0dfa10940b382d10d3a01a201ecec306f20dfc06b8e0d032e39e406a8227081605ac01e40db802a487c048ca5b002a3b0c02b837f06f2035c3c540159d860bac1da8c19002901a63ad800115462a543a98a9c802b296c1448ec305d60ed400a826700d201543a04069802a0244761837906fe0a242c3806901b637c423e842881b7021476182eb00ae37a406d847d1c862d9206dc2eb095a30440a240699c5622fa00acec306fe0a241758057076a00543998e4300d2017c128874080d30dfc1bc8f09084a0fc417583b500d22d9423d8215028901a61bf83792116)) (q (ReplayFast.packedGroup 6 0x1ce46e68b5903523f5c5838419154e2e2c6c78dd1177502462b68069022212b429c84e30b0216343a786d9023a066404881411fe623dc0bc8363038e01ac1758379181105061da856d022212b429c84e30b0216343a6877b044a3ef41b681411e72195c34a861d05d60ad2048c56d022212b429c84e30b021634048874c833315b40348111095a14e427185810b1a139c3a6416d86da021a0a0c3b5044a0db43e9411d80d204740b385871f5215b429c84e30b023afc2c6411d812e247408e814109c616045d88860828315b429c84e30b0216343a6877b0dba1d2c3a28d6d02223f0c90e81771e9a0e0c0728f910a7a191477286690a26106c26d9067092605041db8fe28283138c5d88832823b0f4c7b5814103da0ed404b811d050a1cd43228ee5068a36f208ec56d022212b429c84e30b0216343a6877b023a3b8c43b411d8ada0444256853909c616042c6874b1ada3f0c5ac811c82830f4c7b581110ada12b429c84e30b0216343a686dd0e9635b40d08fc31e9a29640cc406980d2025c0a0824f028201a404b816d0a7215b42c0858f0e9a1dec61488ac828301a40a0828d0a72025c2c3862f0a9e2edc87987d8832b02940ca428d812e43cc3ed4141828201a40b3856d0a7216042c7874d0ef613542b685390b02163c3a6877b243a0e0c76887d90d3509461e982e5059a370a0e2c5871ad5059e04b891c828301a404b814102ce0714127c24f0ada160429c858f0e9a1dec87b87b0849f43dc3ed41c5849e01a40a081670b0e3ea40e2424f80d205040b3809702db220445585832421059e04b858702ce18bc359854f176e43dc3ec4167812e059c3ed856d0b0214e40b6858e82cf0edc2b681670b0214e42c7874d0ef6093c1748e150c8a03fc77282d706821b9426a424f8ada160429c858f0e9a1dec26a81c10d7222f20b3c097177a15042b6858f0e9a1dec146414180d215b404b83490a7216042c7874d0ef61b740488be10e5a3dca048c77b1dc6210a034c167012201a40a087ca81930a7c064414185da05020cec3df03de0ee47d080e31c4e3f5c2fe85bb0e5e192414f8fec8283050404b85410ada161c3568fa101c6389c7eb85fd0b7618a407e8649042605cc48585810b1e1d3c36c82251f3e2f741ab8d908283025c60a856d04a2242a034c3b9012e161c1e9806903da05040ce8db720da3ac48378fcf160e3fac0fe82a9144106762b687db0a7216042c7874b1ada06743cf824b86f211f20cec5390b02163c3a786bd0db21d2c38683b903821e8c1e38ff1081a2cf40a6865705ea08941964141812e1d02034c097028201a40868097028201a417583d307720de411282b71cba25c4314819d032b389c7e440698ada1f6c29c8068828343cc60a8141049621ec0bc809705de069c5784141a1e6025c0ca88908123059c04b80910282093c3e58293182a0712127c1410fb6093c149c0cb077a3ac40d48600849f23bc2b68587110218548b541418ada1bc42c085390b1e1d3436e878a8123059c0488293049e050408685390ada01a2127c2930f262cec2b68539049e0c668b588f68527025c3f1409182ce025c1498761063214e42c3854f01210c662b685390b02163c3a786d9076a0f4c38885db01960d5c0fe814d0bca223a149c09702ce1d843c980970ec2092c879824f8ada14e42c0858f0e9a1b743ad424b8ada14e40e0811c832b160c149416782ce065412787cb1b2a0b8c499419582ce025c0ca824b120a1f2c2b686c304a1092e0ca8167012e092c485425190fe0704461424b8ada14e42c0858f0e9a0be41dc822510921dec36e8fc6832b059c17c83b907b20db4125831903da1c4482b839b050e065412887a68633059c125868d07720db42b685390b02163c3a682f917e61e72128c56d03821eda125c167012e1a343ed41678ada025c128833f02ce092c2c085390b1e1d2c6b687cb0632039407d8f4d10fd092e04b890482cf1ccc12587db01ca160429c858f0e961d346b6877b1e9a04340b3433f84a215b404b833f0fc6160429c858f0e9a1b743e3856d0a7216042c7874d0dba0a4431f835f10790cfe12883b505c224cc39a8a5d067e3b923f1cc150fb51ee61b487b88e230bbc85b4195832a3ac2128c09704a22d6438885390b0e08442a78a74838b15b42c085390b1e1d343bd81c503821ae445c47118fb6235c38890f711011c462a0856d0b061c423a0c5870e811d862c387db0e830bbc5104251812e09443a087610f251f1e3cc8be10f711e4e35c87be8f1718fc46c476184a243cc46a856d0b0214e42c7874d0dba18fe31f88488e831f6c87986f19096364c46b425184a21bc43a0475b904e2f8443b47418d7221ca378c56d0b0214e42c7874d0dba07040cc42518de22ef412846f18e9a1b7447446c78bfa1cba361c0cb077a41b40fe86c702ba395c7de45e58a723ec22edc3d101960bbc8c390b720de072c706453d9852225a26fc2f114190d7e46c88ad07720b8c6d8429391f238646b6829310b50d265ef885a851b30a4771889e83830f2c90e40f1874615c42c183c50382163c7078349222d025e48c808b8116376407880970fcd03c604b828d01e2160c5d880150fdd0a3604b828d0b0617941af428d8116137c146881286bf15b42c8874d0ef618da144c3a11c25099e1bc8dc28447188c43140978512) (ReplayFast.packedGroup 6 0x18f47ec85bb209608b413d8f1f00d6026472f811b09fa1f3c3ec8614810b063c04280f1119a025c1e58583031214cc0b2921f0dfa0394319820f0dd61c1c73e875305de033c74f866f1bf906262b7911702e61e3c18c8818810b03c4466803d079615bc04280970ade0f4c6bb83cb031205948ab87dc810b025c24683d31aee161c0f6857d0c6215a41cc84ff085a02140b291171e6205cc0728f410d3a3c4a0c4c48d002a487c274818901ca11e42998f30810b10b437e84e9010a190431e8c410c1e44ea0e7d1fd03c90626274855d0aca06220e3c3b10b063cc488b858f1b96040a0cfcfab095904b62be812d019a3c3a0cbc09f0021062e2b8882282e3442c51540f1923a23340c7803d02e2062c483819710b20e8c07883cb0b0614fc4898819127e35b41078d6501ca05cc1c141978796160c8f1819704360d843f085a911ed063e01e888e8317063c0c581cf1f5601a440d419589da3b320c7c195031e24140cf8729116e018c48d419f8796160c10d881a832b063c446418b9f56062a0c7c18b0efa058470380c501722bcc58a807d0a25062e0e780968313123490f84250ad2402470441718b0e247400a86188233137409a410982c2381c0c785c8820701240e381f681c70ed4084403d807a2332064d08904e9021e05880af113500f647383df1f46021c1ef8587237200f41dc80e306f636046d48db705761b5480c822f201a0324192864d1fae175c7e48d97099e0bea071c03d0232021c8dc891d057633342c390390e961c141dc83df03de1ab435280e30c821cbc1cb810303160dc480c832882070f7c0f783b90d4a038c320872f050218cc47683c7208e36da01ec087007a0ecc1bd8d811b6e3fcc36a9019045602348198f8904f60bf48258660807b021c08c8d810b0e46e408182f3222a0f7c0f785870d4a1ab47138fd701c632643158dd1188236dc2a6902f194a193c80c84c9099e318419585690d123f942bf803d1939040e1ef83bb1b020862043d0f7062a021c1ef8f6a814b1604359856f0b1e1d345f987de810f1f7440c81ef062a36dc7588103014a021c1d98189123a14e40b840a587660be41b683cd08fe425c0528fcb0ce216c20b8cdb702060f7c8378eb10b0e05c447b8363201506266db80e507be067c18e801310b20ec445a8283032a3cdc0578fb90c42187c36d86df0e0a1c0c14d82210dde196447b8757078e08e416040879b6e040c1ef906f076606248638fff010e0db412442fb8afe0bea18ac119070e00542c38314870f0e1c179858714410e1e75882f307be161c8808b650a3e1a9218bc38711d5021e1e890b707661ac4706906f02063ffc8c38e4b010e41220c4cda3012d046687b8118814f03f47d1921b0712060c0c48af30ab6029c840424987be41bc75881a91fd636dc1dd910302e20f5a0e2c53710ad067e1b7819e82330c5c45d83170f660c5c12481c5057604620e2c83b049212b429b83b903de0f7c1f085870d5a038c32086a5002a1cbc7d3874d0eaa1c9c8ef81c5075a0dc446043ad872e0ee45f94317833a0922150c5370dd1091e29b891c84331a943568e2708f9067625683c30ade160410c4119895a00541dd83e103de161c2a786b307be1a9435680e31a9e1904397824705420674525835704da458c08c89f084330e9410c43158d5a0712124c3e10491086629b8e10832b0a0c1d6417183de05c40ca839a84070c5418b8219029a09fc10181e68d2f0bdc1d3871f0d2e1c2485f42958aee434c6ce82951ded1a5e38e871f0e261dec34b446f89da3034237813089ef15f427b463f8d2618fa34dc05f09b11a56004800503591a4e3498efb051d1a4e223845308aa271a346cbb7131606fc555465b954e2a540dc89628ca7278488e844113a118fe4e289de8c6b00e420a4615975a2f042248b8e8c0b0bb43174601827e39322fec5f909b117ae0f081dd012a15322f2c1850ae9176e04a8f668b93024c0ee458d900a02f22bac0931b09152604981308a7b0bc460c451386fa0772273c0ff09cd0cde1b5833689ef033424684ed09ee1bb2273c6452455130604a900e88fb07bc6db83df1f42038c7e586c6875f0b9c1d7446f81f20042235c0ff086313c48e3440d81fe103207dd21901f6060c0c480c7081910661d285731805103604982e7025d0ffe072921303bd0ebe1bb8f10850f0a1c60643838a921bfa1afc3610b910d26063802d02710d0601d85450aba157c23c85a6867f0384098432d878a0eba17ac0f90ca50b360b484d6840714cc349415d87763e6c0ae8af304050ade1e1835905ee432407b417f8dae05fa154c2e7161d0a7e2ba9130852713bc2a2903e851f33cc699844f13c10a36897912d1381094635592050e8e07b42bd8a13236630b42608f22849f2c641cb8b04838f04f46104195832a0a3a0d0c66d1c0901a6034891883330dcc128414190a6054c46f411d879219b41ff410d8062457a084c2eb0cb502462c0920c80d301a42b6816706d63722034c091023a01a42718111012e161c0b385391b6e3764317810908d6153c2188ba9176e13242638fc917722e6c30286130bd62d4466e873b0ec618d2048c09100d2138c08e85870d5a4102048c11d021a01a408884ad0a72047427180970b0e02446db810902063ac42a78ba908de132426384311f922e6c3028b5119ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2d605580a7016a2184053817b03020d9c38f80f710d106061d181e90dba0c446b388690786092c84340b581fe000a055c00301ca042405a8583078a083c6b6871d015502d6053810900f2207a055d0a704b5000e053810903f2000c05585710302068442e87ab114e22642c184e30169068605381f9000602ac0c080df0342160c14080af1e66280c47d809922350a068aa87c88343455443e4181800622a4055800303f206042c187cb1e6a3ccc2728901243e091a0c0c003049102ae42480038342000c08a80a70212218400bc1150ae22d5c1b38876800707e43d7800303f20a040d083c51b3e1f5a001c1f90f5a06bc0fc81a105020a0c1e28583074615c40f491c51d0645d41f484dd02aa054438e871f1d2235b436e86451aca083c8988fcd009202ac34e8001002e000c28682b703010a0e08487bc850307e414041a1814e04240d08283104e0a2c1d08e131b1a20fa145c82923da20ba141c0a703f204243ca8d8d0f2d068614181a11062160c1d090ab206a1c9438d828b0a6e247490f911e8517164c26e883b0c8a3a42141c1f90f390a0605387a484970c2c14a4185830a0042124c0a710fd07e60fc89068473042447341f9916a08bc42c83a30ae242ac38f91c50dba13740fc80a90a9108de29b88e2846b0f1490a422f814e223a0d0c0a7104505ee053810910e504760b781f11de902d61998590814f02d48dc8d810c1615bc053891d0b0204740bd8ee30f061c6c3ee84e3048e162a0bdc17b11e9029e05380b5821243dc6ec803d016a08bc0d08fb5109222a48508f3683433764115803c816b376401e90f7035e068405a82350b8220c211ac03d046a15c41b38b56846b00f441c8a7702ff2c6c38f40b59b6e0394283803d040e3e3c3d6879b0f660d9c1e18a7705063bdc8ba871d016a02ac0a88705058a0b043198fc90cbe19a43e28f47046e05fa0d0cdd9123a160401e81a1054108be3de87cb1f6a08ae35c891c83430d9c8a1417b8a6e0d740d041618d2a45646f080e0823b376401e4109860e08e401e8165010a1604115810910461ca42b7850720b6163c3a6877b049504261838239010a15bc29b811d045e0c1c11c88cd079608ac042858102ca163c88b874d0eaa05ec3bd8727046a05847788109062e29dc4524235906229dc424411d860e08e404285070ade091c183816504722334042822f023a0dc417c822b22ae1e6c3e58bf90cae30ca117c3070472021429b822f060e05942b78239119a0f2c11580850a0e161c88b817302f60a340b08845076614f2117c3070ade08e4042822f0a0e091a117c30702ca0dec11c88cd079608ac04285070b0e455c88b879b02e605841f782490132153208ec581045e04743e2922511d908be08e88a484570c1c11c803d111e0c1c11c80850a6e08ac1838239119a0a0c1e582810ae2021428381650b0e3e9c88b874b0e9a1d540b9817b0e0a1b74393914b14ee053414688ed06e20f641a682350d5a0b0c353422b860e08e4466808504560f2c145422b83ea0c1c11c80850a0e08bc115874d0dba23341e58571222e05cc14081650b0e4694146c37b0bd50a2e283822f0b02478c4544281860e08e404285810a0e00f4140905b05163cd43d2428b860e08e401e8860850315c41838239010a141c466816507960a0417c837105160a341238fa7222e1d343aa81730dba1c9c8a58a77029a1f2c1d982d4851b1ddc7e1428b8ae2141c11791570f590a061e585710a0e0a04123911702f61f120e3c537038d0a062b882678a6e455a121c7790f0635b4360824282071b740814243841a040e6b68103041d03ce173837d05f2090c1678c1b21be0044079828b0551092e26a888a8493079c0ee85331ddd08e69078e7a82130dc4084422f8a6e22ca116c8a9022a20c2115cfa71061082e105882110bd086e0238737083d067e2038dd30a61059e0008af70a1e2e620b2c3070122161c7d48165060e092c048416582ca01a42b7816720721d343bd819e82cb0c1c0488dd70b0e0594183809105ca1ab20b2c307012208ac359821b02c908ae18380910c8a161c5108b650dfa154a10cc219243d086e32286fc8433123475341c1a25e0a3489691332359063e21f8d20818b37ac64140b9965a330c0d98ae0814b0ecc1334091919a021404880b9031e00f4062836d05f20ecc28380a4818b137c062419f8c6e205a062c0c50e9635b43f38fc30f21063e05c8085119a00f43f383cb031d04767dd817b1ada1d2c5f190390aae162408e418f8a0e1acc2b7911702f6201a062c5810a0e1acc37440b9810a233401e80b9111d024604288cd007a024440c80b98ade0702048c7e90ade02443aa87271c2e220a045c53f1229021648e807d919a02142b6808b11e203c41e9807d0bde00543138db307e9022e0788085119a00f476880150f4e1da4431407d81e2021424a808b033e381c6c5855f007a0dec03e90050b0e426c37b909502c207b41d983d30b52414c6f6869d00023f64620822d209609ec04c87d509fa190a042c0f11da2021203ec77d02c2381c05c80c515e62c5403e81dc8237040c106408581e2063c042803d119a046c00a8583119a21643ee8b95116906261e581c6823700542c38d8b0e52157c70390052136005470386f70e524254054862f02c207b41bd83b30b0e0f4c2d48ded0c82) (q (ReplayFast.packedGroup 6 0x54426805701ae0602034c01500ae00f42b7806880f313dc77840698bce1f3202bc057002a161c5348669020e062c02bc05700f2005440540578092059400180150b0e0c1c35c891d11b60e0405f82d8802b015c04e806900ae005417083b51dca19146de893301f61cd2034c09500d205541db81810ade042402b88770a82160c3c0916b0e96234c6b6819882ab01a40c08283021221dc42181551141060600181091005025e6d08000812b376402b406980d2015c2a08369012901a60348181012e08aa0c0c165000501a640c805700060ed41e98e0b0c8a36f4247818080af015c0d7809111ce01a487981c680d3015c03481f9007a0a9c6c9885883f3071c4668057035e02442b787bf143a21ca0e3c05703173b8c3c1871b0f02223a0aac583145d015e02b90f300ae00f40b2815480af20640aa805703130f4c5e2405780ae23320b2c0150455015e0aa816500ae012400a891d0312208a02bc1650092055400a891d031215bc35c903910ee1d341bd8056831315bc133416582ca01243cd41658092055400a891d02ca1ae43d0837b0ade40e43a6805785d6015a0b2c04902aa005448e80bb87961ae405d4155800620620a8c0fb04c104ce2fd8352825f20b44534119a29e417a07bc48d032a1632077c1cd2095034e40588d502a62122065c6950f810276273804900d2025c40d804902ca01a435c8800812b40dc702407d812200f43f240498006034c02482e308d50126069809500fa000c466809d07960124177843101ca032a024c049119a02741e5807d0ae206bc07781c7010903be04e8049119a23541e5858300fa034c1d191e307d21c746b68d65041e05cc0728383046d032e2c18571041e0c7c37384dd0dba3fbc09c40bb8ae2071a04ec00301760124466800301ee01f42b8809d10e2021481c87550e4e04ba04ec8cd000603dc04e808510e502761e1823b00f9012608c80d300920f2c00182ed01a613c403e8583012a15c40998d86809313c4001807d012a15c402488c305de04e405490a1183901262c1807d075215c408883c506ce032c2148ef7013a01248ba80ef02aa054435b41338ef21e0c6b686c1041e04cc60e4119800602ec87b80d300fa15c4001886910fe0d9c1e18ef701520bb42ed40d38006305406940f18d3a14b2065c583078a032a069c0f100fa034c001818905de0f4c6d488dd00060bbc2c1807d0ae2231c1e58d870ef21e0c6b686c10e36083c60e859101ca02a408c4189831224047ba8537010a2372081c1030e3d06266c688fc81e3034c87b888481a7000c60a8003017601f42b881af0a7e034c18380f1119a14d43aa8727031204be001830701ee21fc8e0807c81a714fc03e90f7025e3dd446c807d0ae214fc069412f91060c14097887682ff1d543938e171199034e2c180d2825f05fc85340cb86ce43fa03ec00300fa02ee1e98ddc80fb000c03e809301960ef40fe8bd102b2000c05d801101f20bb4097407d909201f46c690f7104501f6420807d0b0e07e404286ad0ade000c1dc83c503160be41b8907b0462441c193418b878a38047dd884480fb000c07b881f03f20214466807d0b020f0c0c583a50f6a38420fccc15000507a62998692839f13bc1a041c5876e385203ec50700f9065607c8194834306bc0b24091860e0242042c307010902ee05d828680d306bc034418185be09120bdc43905fd03ee1cb834481ef03ec01e40a794662cfa045ccc71791000e45a808b000603dc1db80a70212223c473856f1b821de46b691dd1b56233207bc1090116239c2b780f710b1022e04587dc81ef03dc79b412d8d2a077208ac1cf03cd022e001812d022a000c11c808b02f614cc32e9011029a0dfc8ff417b874e447c771865d012a1dfc38586bd05e20dfc0bd84c103262112045c239022a14cc0018537038a022c32e901106fe05342ca417b86ba0bdc101411580060454096c3d323950456084856f014e239c447858310b2034e2c78daf0e9902ae1748ec4810704fc0d640038006042440440038106000c6c6817a8107029c43180038212020c001822f05120cb43de406383263612001c083242e000c04180ab014e04240698c2900c61e143938dfb022a21a443c80ff075d04560c3819303222194579840c81a730a43c287270b0e42341df83c1109e21ba041c109014e020c4448d8d11bd033606990c08157042405580cd1b1a238a066c56f01560e8429b8e82816b1f7481a88cc8157020c05381090ade416c44480ab10ea018c05a91668157029c041905b0ade16042c7874d0ef602aa05ac6691dca21aa055cc291111020e48388b5045e160c1e2808321561c746b6820f01ca1c9438d81090dd2421c887853709ca247490f8be4810708bc0418109046a02d405587d10b061ef41b3833a816b091c055c5830dd1020e00180179f2a0e34778815903fe03342768c0d08de020c09640038156005c053800310fe04243e582111f7208b2001c0ab002e000c05a858301fe15c40728109042a0844461869907963fa205ac017049102ae4248017830202ac00b8583000603941e2820f1ada1c7408a80b50212429c3d44181802e160c00180e50601005e053801710c103de37190a4802f029c05a80ab0212005c3d240b5800602d42c180e5078a083c6b6871d01fe03dc853817b8212227207bca771199) (ReplayFast.packedGroup 6 0xfec1c683fd01fe47a405542898cca025a143c5ed1de504be059812f015e211a0a9c8e702a62162016d05f005902ce05880b31061093e1dc82b5049e0ac2142c2ed1b590a0e6678cbd093628ea140cb3313ea06c457541b9964226e40dc8cba84cf096c21e89ea84b709340c78453087627520c7c45708aa063a126c653223a11642218d1684972ee45bf81c3131909262ae85a0848f00ec20b4245869e19d2115c22b1c5e41c48e7423b95fa08ec4c54243885a109c2a8418b9d42062a11dc1b1155508e657d81b1155108de6578cbf093228f2117ca6f222506fe1e2822e836b196c0da81b1037e2be20dac987036a25ba11ac0b5120d08c6001891c845f0e9480d422d878a44c40fb80a9029a0ffc098422b9c5e08ac225843313a908ae4e3843f19cd088e05a82108437157c2d0420f9d5a2fa2079c0670699000e0218003035e084c10782050746141c05a83070b0a0f142bb808504860d7c1ab8d831ee623dc32b82f901e62fdc46688b522e2407453b40038426083c0888003042f0e8c7fc88188007000c3f0420f841e084e87b888e841f04440fa8003040b216400bc04300fa20645fe88e7002e0f148b88cca80fb3be440c4003840a01f46b7800280fb08143ee820f06d62ff42bd82131f2a0804585814d01520cdc43181c700fa222a109c3bb11ce0d94447420f9ade209a102d0f70fb9046e2c2811a818f031c7234203840645cc4d44203a362113c2218c6283ff433c0ff8c7508b231da0ffc443088a323a0fecf7d182504060f782c720b204020fdc4eb0af2366c7b041f9a29e185a0f4c579184d071e111888a834320cc3118854833b05dc0bc887a833324a40d8892e8317249c49081b1125906261728932830f481c02141818a023b3c71c838b056505fe73185a08007000c44941658006233a050c7c10825025e04b80a082bf264c0d88ab2813f027c09090ac80e715ec6c5807282ab1ad401c8b6e82a3151425341099e1a182c2a8860b091a15ec25b82cb0426085c7c280651b4a0802083c2bd1e4e0e243a18e788207019c07dc4cd14dd03b62bd8f9a819b2bd48f08000816b239c05a836710b6361c3c287271c6222446c08dfb11f102d647388591b0e1de438680b51b0223dc758866d0d7d02d61b388591b0e1e143938e31111d02161e28577074638c421481030e3901ce00a891d016a151c75c80b5002a24742a38073010a09c413980cd16ca1a2c5ae40cd80d218bc3328c9f18ba0334076409587ba19140828f3e810b1994042875904da035a042c6650eb209b45b64073802a247405a85471d72005448e80b50a8e0254039857b0cca02145f4806903da3f8458f83890992130c26386a90ad214940ef815f020a0bcc5b691ab17c903b6034862f0cca08448b88c9e81af2d9c5b24095802a247405a85471d7202d400a891d0a8e15ec2d18be900d20254039866301ae09bc5b680dd8cba239a06bc015123a018c0f681e503ce06446fb815f162a124c26d86a10ece19142ea82f31bda09d2066c3670e59025605a8073002a247458f86650a8e15ec2d18be900d207b47278759019a035c04a8df703822f944c78ba317862eec2028b92812b005448e854700d2077c0af809481af2c2c06b838d0c8a0b7204ac1ed03f60252066c3dd0d3e0bcc71240bb8176033206dcbc90d02353206bc2f321ca19943178e450fb2327a066c0db199233443428d588177195c3a48cc91a921a2c66940a1977602845e1407380e602d600188e50cca1ff2050c6810001027631f81e9013a0a3c2258cfc813b115c89a4095a28203740508f7a8123375434d824c810b05640c381de80d30624006c085050a010c00a891d0af6151c5ff8be9077a005448e8191001a07b41ee80691ef50216021857b002a24742a38bff17d22f54034857b0a8e168c1de8665040205343678bff0322035c0398be70a560814334869f0ce61a742b18f491ed23c4c07682a321b6178c1ab8609120e239c32e839f0d1e1db43b987090e4e3fdc71986cb10c901a60c8865480930e7c06640158006005477c891e802b239c0488069012a241c02483670cba005447b88b50782021204ac90706ce0ddc16c40158a0e07b41de8bff17a21cd4006801480d301a4048c049076e36aa042c3ab07ca30142ac869680fb0a7461440699f520126034804300923be445d40498086094402180690092360477c81af1d6236dc1ef8ff317aa060c17990230c1601cc009815f0c5e1cb431c8e7f187a31e474a80350be626b403e8c688093010c034808501220e9477c804910e5024602180691df22352042c0431df21ef4034c0690086481c6c08307035e36dc1ef8ff317aa0bcc30580730c3618e4009815f1cfe3a5401a86650cba26c461f8c7d18da17cc03ec439043501a644780570b0a0eac05a40578086094448340498b0a40d2021c003123d00f626486a6802b041401e40038006005473d403d9dca19140a8400380ae00f40018049012221cc02b80690006012404880430092200a001c057007a000c0d088770006010c034400380ae2334034808500fa0674001408580ae01a44668085095a05fc8df40858b06042400187ed244a1e22034c0690092024402b801511a901a602b801500d2068446c406980ae233401e8015010a01a405d887e810b015c00a8085095a000c3ff406980d2))) (q (ReplayFast.packedGroup 6 0x1c7438f8d6d0dba0d6c10644498892275c4f682f7139111262248cff062a33a2224c33705fa348a223c1ab0d6a0272222cdc50085110e05a82f105da18bc111866506363552220cd0b13ee0c946a1443f82620e7c8ad411d80c203d426690210022056408e412d88261ad4096443d8b8e173467a4071967e3ba401389c280a3014411086ef0de635ec364807112ea26744e88751137110ee59589e51a3631440bd8cf6875f0ebc675830b13950ebe19283ae887307940d5809d058f04fc7bb423583ea08d2159c317130908de11b82c705650eee279804286370bc41768123921e22b2076c37d008613cc17681ed077615ec0768b0b02ba30ac6e2831b0246090c8f884d90d9a1a841cd44378756261221acd351a324584594438d871a27ca219cd4b05ca34ea218c4311a0634ec19289f0886310c467d831d139d10c616e833713d10f864c483e1130d10a61938bbe883f2ecc1928992883b2e5c5d982ef174d10365cb8bc7063e2eca202cab90e7a04e210fc21f18ce320c19289a886cf0d742cd836586ce0d921fdc3fb080a2e341778b9c880b0c7c1808b8687ff31c464082fd13690fee5cc8b8905f62eaa1fbc06105290fd678b8f2b1c7604e21f7c9a905fa319a1f3c9f5065a273a1f0c32d13010f4e4f889f5062227721e7c98305ee26021e5cda902e245221e3c00116f61a143418bb4802b005448e43c3939a0bbc4ed43b799f2347417e89e687572eac1998b8885af0b5c1d543af93b20bbc4f2427f9fae36ea0ddc27d04fe019c0dd43ad94c20c5c53343ab9302262417d898285af0b5c5c682fd17390b5e18b8333170d0afe50a83171431090616b90d702c9087e10f831d05ba268a10fc9a7066e319200ecb37057e09cc12e83ad075e007418a833718fe0eac61b8c630ba217c45298f53146231ec51585b5076e31e45f685c71ce2184c10f86ef0cd61d5a00ec3ad133226944d9801d0cfa268c4d885d314a63d4c5158951135e16d412089ad076f12a431442418be6014c2e38e710c261bbc6bd917b0cd609021d7c3ad06322cdc25e83af133226944d680530be60bdc4d18a5312a245e473843af8bee0c5419b8e8918c50eb61d689a7062a31ca1d6c2ff063a26921d5cc7d0cfa31fa15fc5f9166e09cc12e82bf13323b1c4d182dd004e17344d384c712ba18442e785d1135a26c41d484c5135d0ea62f6804b0c261be438085ad0e550afe12e8337057e3b1c61a42bf87520cdc18e8ec718ca17e45158c6d0cfa31bc30885cf18d2131c12e8327103229f41be869d18d60b5c2f6804b057e184c38085ad11750ea619b8ec718e10e9e033835286cb2e341b28bb4874313ec2a58f0c873f17fc268842f0733456409843978af207ec25a845d052d0e364f0849b12ad0696746914f03490e1e8048b44870716ac1b78fec837f0cac0a681be86f716e47e5416183ba079c11581611c923d5c516813086e313bc86a40d781ae2db21a7c34f173a2ed417b8b8c86cf0d9c18f832d17510d9e5c582a917110d9616e8baa86bb2efc5cb832d178d0d3e1a78311065a2e1a1a7cb9b05f62e2a1a2c345069e33dc17b8d36869f0bfc1778d00868b349467582dd1a350cee78d833a8683341c16e8d46867703d471a4337889e244a199c45112250cb622689128653138448943278a86244a192c44b12250c7e224891280db01b4489431d88aa244a18cc53b12250c5e2228912862b110c48943118882244a185c43f12250c0621e891285ff10ec48942fd8872244a17dc43712250bde21a891285df10cc48942e988b2244a172c45712250aa62298912841f151c107428788ea0b220fec3790551031e17680c6812b2ae40fe4007800e0252025c04b050d0b8e17689328497012c14386fb0ec60afc2f686130c7501de1d28d9d07ce20dc38f85732025011e023898d0886113c5d08ec71721011e4c6891308f61194238860d1772092c5d08b91008e2c0c00d8bcb00ee1b146bd8e2d1d660004324877516aa09645b542038ba618d20ffc91304060b240ff42dd888e244a0ddca73045506e60dd81b8819b03348da406f80de244a123ce63048d078e0f1881885b32a044d5811719090a562fc80fb81f610ba043c08705290b561b587b88113022403f80108387079484c41ab83ce06ac40c41b583be06d20ddc1bb03862c9a167c1dd103202fc406409d813a122c48942cb81f6444a118c231120d0b1e24d9028858b039c48c42c381f61542160c7670bfa18420ddc9df037625d215ec91318462e5a15dc5d91c750ade34886ba831f12240c78912856708dc51b8497147108ae242822b122507060e0891285530bac11283f6854f1c64150c6ab00850a7624684eb0c8a3b9412a84d702163eb208dc3e90e3a15dc2e0871f0dba35b46b7811b20750a6e1b7894083f313ac0fd8eff03f23eba083c4eb020d042614d8d5b0212358a14dc29b0cf61a1c6a9429b9aba19f46a541098d023542083cf0d0af607b414d848d020e042214dc48d09d63e5c08442958f2e02cc41f4087810e1eea057c0b310a602bc45841b5836a2062080c101058e3ef40d4428f94e645720c9c6770cbe151c0c9845b098a083a006cbfd1df20032146cd6d0e3a3e92145c667008505b61d9816c84cf151c0ef425b9d6201746db424d8926107428b418f849a096c0c7826713a502ae27983cf05d2) (q (ReplayFast.packedGroup 6 0x2ae439e82c900160bb40ad80db167e057403681b104421bbc6f9875d029e013c52280ad1a79053e2998435015a282428e8a40815b0a6441880ad029e1aba0aec73d1309036e02185450016036c172830102ba14744a7849b047505764aa849b13ad036e02185450016036c1c6415b80861514096415592d20c044b2412d954a2aa417289628257010c2a28b1f0822177435a8a730e7a0b2400588e702a604ac55482e512f104ae0a986b515490476021854500160474164873d0d6a3df455c8919050604b44dc8a97062e04aa096c2e512a6126c4de411d9232010c2a2812d12fe04745bb412d824e2ddc5b98499142104ae28e8cb2823b0c945b940ef82aa010a06dcbab04720c2c28e8b9c8197010c27982ed0af212340ca80cb0a8a201405e8def1dfe2dbc75291268197399c02140b5971a0c941d5408b8af60572042c00b06d601f617889068017002c001c2f10006241a005c043001613e440c857917d22472031c06305de0c2c4e7406393ba0c946774049875e346c4f282fd19ed011674b83a6802f0f540338eab1ce9002e00580431032024c1bb801700fa01142a5912900920eec11582590a960d341ec80ef0c8d0126021854b012601241bb806700c635cc279806705da0214217843f0c0603d40c28352810b01841cc406385da010c66284f302b501160058017008601f440c809306ee35e46128575204205340b18173008a13ec302820d0e7e018c8f280f504b2183c8f8824480c720641bb8ed705720d2c04540458086024c0248d79184a408419d82ed008a1ad40e0862d07d10116612857502e6053410640178086005c5f8800b0086005c40c80930092011461580b4808b010c27980431032152c00580171d0a0ddc049816100c60a1c2f081dd069609ea00bc04300162064049804905e2181400b831b008a152c2ce8665042205846a189f7050e0b946aa40458086206400580930092005c1bb8d790bca06ac02284f300c7024c35a8160808b024c02181ab0c0a0c6c17884fb1e1a1994108817d087205bc6a189f7149a0964132803918ae30bc6858045162d01262a38062802f010c40c80b50742010c00588190cca18141ec8093002e191c024859d010a2eb406e8b09064a27da042c819023a02d2024c0431032371405a40178086206405a8dc50086206405a8b1f03ea1814049859d002e036c6828d3d064a27ca00bc043103202d458f81f50c0a024c87b82ed0196199400b80dd1a15005e18f833313c5002e00b881900160124021854705da04ac18d80850c4620c445990f705da223c1af88a4810b206402180490a8e002c00b812b063643dc05a830706ae245c4478585010a214a095c0430a8e0bc4109812b10920bc41be823482570d5c1e28d9d078a106442940179032002c02481d903b6010c2a590f700fa39fc095866504de181409680171cb2350c6aa82e513ed005e02488190086152c00581d900fa076c73f812b163e005c0b0412d80922064021854b0016076403e81db1cfe04ac58f8161023b07d406dd0f705da032e10281c68093010c6e28049039e01240058357103243dc17882ed0776032c317809304de0df4041809d042a199435a8ab903be04c40b98ee101ca134435483bf01b639641088ffd07c9036e6a18d5505523532065c04317d215ac1ab90f705da0c6c0e381a1074a0fac38e871f1ada1b74049822c8107032c0418311062e27b2041c9d705d2348a024c00b0086206402484f30105032e4f98d45062a34a2041c09304de019604e85e9031d014619780428093010c27d800b103243dc2df805101960122028c81900160df405a804309f609bc2df82f10bba17647eb822308860c6c06d4049a3ea010a005c043103243dc176809302fe012427d854b0b2a079409f8695035a002c02e8dc5067d01260bf88190126010c0288065023a01f461580930086019487b811d01060534096859d0092058633282ed0c5e0bc418d82110881012647b80dd0092239a041c57b03ba08047709151071217fc3544065a1ee07940d5806501050476049804305da0474279815b073e10bc30186a2823b43dc0218093025a019c176859d0b32056c662842f04f616dc0b08037023a10fa0adc00501f210fa028c05121ee2064021817f01260d6c09682ed077608ac132827f05a616640b8815b0636071c0d081bf0169056e049822b02e20bc413282ed0c5e056c354914906b1056e176862f127a024c115817104ca1d9c2d9843b1f120cac0ad85050ad2124c267833e88770bb431782f106b3088c2258d4285a7264c5cb81cd85fa2e9a0bdc9f91a5a0bf46864051808613cc021807d21ee20640bf809306b604b417681110456099412c827f0c5a05c416981cd08962cfc038843b087a01441878b21137232cc655817b18890b4e115817105da18b42258b3f076e479c47b831b0e5a0b4c1ac8cc0889703741d7435b82fe2064049804321ee07940d5813f035a01741dd878682ff2064176862f05ce024c1ad80430a8e07940c881ab02fe073c35a844b089a27b44e4832d13e511362268cff05d23412226c333066e3512225c1710115073e0e780428573178422f827a82ff06ac734852707d213ec15c84830c1e00e40bf43e98d6a11221adc0430a8e37140218547035605340f28173041b43dc176831b038e06841d283c507d2) (ReplayFast.packedGroup 6 0x13141258b6a80e31a2c64f40478ba2173c2e985d5003a003400b803f04be09c42de8b37192232546338c3b004e28a43778d7b1c5a011c63a84c701b5011e2d785b300a63b0408e807b0662141c33c8c96808305fc354403f84e22d7200bc60f003a174c0958043001a13cc2cd86ab0c1e00742e985cf0b5e005c49e8449098a00fc0f28819008225dc03782b705aa197c079403f9bee454200bc60f0ba2173c2e985d5003a010c00680170b36058426384c5097e029c023803f00fe092c03840a784b2019c0bf89331d5e1aa203fca5f066e256a038c17d12f500fe5b28a6504b2092c5a8401789e6166c355803f02c2131c26284bf16ca09641798ee504c224e4757801714a100fe01f83370d16049c5b684c7098a09640ad89fb0496267a01fc59b064e0c643458819123a049c4a38df703c9003602185d10b9e007401185d50ba6183c59f81e9001a00fc03f81cd00e2032c51486f30d92029c3ec8003043d029e67a8d3514da278a03fc1e900fe024c40c8327175101fe3ec8212807f183c2e885cf0ba61754011801d00860034059827117b600fc7228c88807f0074059827117b6029c30785d10b9e174c2ea8023008600343558dc500fe024c40c816b007e0c9c65d40b38c1e17442e980230196175400e81cd00861aac34580b2807f206405f82d5007e031a053c60f0ba6008c00e80430b5e029c088810322a206e40f141118ba2173c021860f0ba61754011801d001a029c195811108da1e1a088c0230ba61744307816902060d141388e450242391a053c5cf0ba607a4011860f014e05a408185a104e215ec04f8e46814f007430785af0b421e1c2bd846d198a45440e1400d8d56029c00680b39a6e32ec4a480dd07720e0c483836111ed003605386ab03d20c9c40c800d1232241c42c83a30ebe40c446686dd217a1c7c8c188f6814f07a43558111167e029c039881900de0c9c10a40a78222037c05988b1014e09c40e680af041a290a059ca3f0166083411b42159a6a33c44ef8205219a290a109ccbf1a861a2c69a420d8d16291a102c49d053222c20e6ccab19760cdc4dc40cb819633da03ec07d1711061662d8cab196609c40c240ed81da26720dfc10300a61d44760807b06620edc7eb851f12ea0bf459141a398b6319461c8c7305ee014c3a88ec1190601ec58e83311916147c7eb40b5816a31920ccc02718b628a46444195967e01c40248a29195632cc0c2c2fd137105fe1c48bd8825b04b40e68afe829f053c4ff417d866e2d2a0b2cc4f05fa26820b1cc9518fa0bdc636416182ba261c57f82fd173505761e78337062a2e1a0adca83151a2a24138833712bd04ae5bc897f066e2dca023c0471771049e0958126829f344417e8d2e826326fc4fe89ff139e265c0258027234d04b60968315066e33ba096c9dd05ee273a095c12b13960bdc4ec412b862a0cdc67541279a02349417e89ee823b014c2114103820633c44e1831519c5040e081833705fa3452081c9d105ee277a056c0ad19e903b662482fd18990076137802316c6175413782730ba6183c07684c7003a040c1ff86ad06fe154a081c60f0ba61754139826f01da131c00e859d07fd007600e83ef18e903b62ea826f166e097413985d30b9e174430785bd02060dfc08e80ed09d6206427985970b3a18940938c69135a0bf449e80d118f1049e3ec806f12f90476081837f0baa09bc12e82730ba6183c16d81650aa6007488689a918ce131417e8c74820709bc12e82730ba6183c08186ad07fe13141204103820609bc0118b628207040c137859d16e1040e2ea826f166e097413985d30b9e174430785bd043e03b600e8c95187632444d48c6700360bf463a80db94fe0ea42628c9281a329c42a840cb93ca0cdc69b40b5934e0bf463940ad9a320bf44f1407d930a0bf45cc406d81ba0122011c5cf0ba2183c2d784dd008601b448c83290fba000c03e82dd092e0c94177893d173e008c13989ed13f2166409b82f50529008e02183290fba0b7424b82ef173e02b4049825f1032008c66b8d4d06c611a4782835311ed02b649e832505ba000c26e89ed13f203442cc8103026d008e03f8bb700462df2042c09300f101f6307806d12320ca42e987dd00062d7a03cc98106162e1a036c5d30086173c26e81e88027004c177830b1391004e674832513ad002e1fd859d069d000e00580031239002e00580130889002e17882ed0016246403688ad22aa2132036c00b21ee02141768859123201b41e2888e80db3ecc45a400b808605440098043181e0bc448389190016004c19382e721ee02140218305074a0f8c279871f1752468442c4013808613cc04280790086004c036854505e215e400581af21ee0bb4173836f04de09b44838305074a0f9438e8705032a123440280bd034637bc09880ef01ca01f453782550c6622d473e88cc80fb24840cc82e5125606c449840798026032c036c01300f2010c2a2800b035e05ac0a98aa104de09b40964013810a0bb43178012809f10dc03e8981063e2622009c11d00da004c17380ec8027010c036857b03da013c009811d001606bc178838104de197c265822a80fb0b9405a406d9232004c07380a905da01f41f5871f0dba1dec14f8c291061013e48c8013024e039a009c919008615142088f7d025629cc35a8307163e16bc2de84130026)))) (q (q (ReplayFast.packedGroup 6 0x3430885f9015a084c139827118ea00043428b74831b02640c68213037e0264176418d8426063217bc3210cc90b7616e82a9048d0b7617b82ff05ba339a17bccf305ee345a123c10706220cb467142398bf2049a107c4830249077e2e98246831b051409385631eb1051609380ad0289036e06d834105520c7c6804165824e02b474d40f3842608e40be8165066203cc18d832e82cb08e4079831b042602740ea81c9041e3bb4109875881e708e40be818d066203cc109818d03be3bb41e340f3831a077c10981e1047205f40798331049e12041a281650d16041a198c7170132049a127c5270175077e11c817d01e6084c04c827305d90636109823902fa0cc47be90b5066208e46fc807f1ebe05f47be85e10426079c1ab81df031a0924304845f0a5218bc334826f049e0dfc7ed8a9b0f9639141ce868f0ee61c9c7a887a48663084c11c817d013a0cbe2e78717207e184218dc0391bf1059618d832f05fe0592197ccab05ee32ca194cb8b17360bbc5d4431b996a32ec1778cac820f041c6788ce5060233f2083c1071a2a0bec699410785de0c7c6904043820e010a17ac5c5008507a60f48042809b013402142f1a352010a045c08b0085099e13380428017002c02142ed86ce010a173c40300850b6e1c3804285ab0e5c02142b986e2010a15bc42100850a7614e804280e701cc021415182a2010a0fcc1f900850a7e76e8042815702ac02141fb83f6010a107c20f0085091e123804284930924021421b8436010a14ccbeb00850a5e607804285270a4c021429595fe010a141c911008509f65b78042825304a4021425584aa010a13dc29700850996902804284c31dbc021425fa3ee010a12ec385008509668f9804284a32f5c021424ba2d2010a122cb41008509067d78042847b3be4021423997d2010a11bcc2d008508d65868042845b2fbc021422397fa010a110ce810085087e3a38042842b37bc02142138a8e010a106c545008508262a58042840b13d402141e389de010a0e6c4eb0085070e2d380428383168c02141bf8b42010a0dcc59f0085068e2ce80428333166c02141958b32010a0c9c597008506162bd804282fb15e4021416585ba32a20b0c16117320bdc5c4416185fe0b745c3415d863a35120adceb9008503de0ad805b02b900ee021848d01ee00ea0adc0431d72056c6f7815d02423c6c7d7403b808613e42bc803b1b9e12ec03f8c0682bb010c2bc8f1702420a5a0adc04309f215e4001849f052e04841fa41419ec2010a073c4b901ce05020a7cacd046e0502099c5a5008504c624381c0825b1b3c021412b9562010a093c00d0c2104960ae898717360bf45c5411d80062dc208bcf2500ff000c017807e82232a0c08b8c8882070944021403784ea09f401b8f0a81ef15e407b40f38bb23942076c0170fb9036e69f8cf7065a34da065c1930085031e42c89070ebe2332059c377001a02ca05fc2e9066e342205ac3e713e102ce05681330c2102b60068dba814f2c942868d3080ff00d409c407b801a191a038c3c91f7d01a60ba832721e1014e39e8208809b3be4034404b80c208aa023c00d0ecd004e00980ac804f0494011c121003b12e4162401b8962163200cc0030271005e1948918801b008c3078017001a17542e985cf0ba200646868d611862009c51486ef1af6006c54884c702f609c4650401b994209c412c817b18b213140258d5e8033008c00b800d0baa174c2e8860f003200740298071003632041ff86ef009a097c6bd8e2d188601ec0238ca680e3014c00b800d0046010c275860f0ba2174c2ea8019003a17542e98b37150a0ffc0948e47040a28d2029c00d002e008c02185d10ba634443458afe803b131c262801d04be019c63884bf128a26d419b8c99007f4624021401da1ae31c4621801d194617b4025803f047a3b8419a8a92803b1be46f9801b966e45f465240198046005c006801d0baa174c2e8860f04e2096400d89cf1a22312c60b801914521bbc6bd8e2d1caa344c0238cef098e1314770803f1a1d011e2d785b31d823aec08e401b8ba217542e9801b02ca053c038899713ba009c5148053008d01c60968042808f1bbc6bd8e2d00f63b0408e8a010662141c7eb401b8ba217542e984c7098a01fc00d8337179e131c2e885d50b5e01c40238b5a80e32a3c53d86f500e1011e0258047168d01fe4b08131134101c6023803f16b5011e37c8df314522f4a01fc5ed0096250c52a40238c1e005c006801d0baa174c2e785d10b7a337c6058cb119b2009c630827104b226fc62382fd1972131c2628a870752336a00bc00d00462eca006c023008600342ce801700062d8a00bc5d50046010c006859d0c1e00742e985d1002e106c01f8047032a1bbc6bd81bf01da096405a4047802e106c30785d10ba6008c00e8043001a16742ea8b3f04e2097c02386ef1af6068a023c19918c900fe00b841b0c1e174c011801d008600342ce8184802f008c00e8043001a16745bb85cf0ba6010c006859d03d217540118b3f0b321aac307801d0ba22e245d789371732009c23483f714522bdc53186f30d9200fc40c81b7130a097c00b403f835e151c039846d198a261491091f9142d005e234846d00b6151c6e38ed5065602fa006c5d10b9e183c00e80230ba6003400b827104be00fc023807116be2d2417b8b611bb6) (q (ReplayFast.packedGroup 6 0x3c603f82391a0903865c780e10bd1039e6be8f4481c3025c03f842b01c2458435a809105922b9c0d88b3081c30b2406dc15d1a79025e03f89c913e6023e2e984110ba63b6c0a0407f80fe272404789ed0552278c04b89f7017f07343b840b5839a3b8435a81b4812f023c34389ec811f025c28e808f0d6a08ec048408f812e145449e829e80ff01fc05a808f012f17a449e8094811f025c172851d017e023c5d640bf8d6a08ea05ac07f012e0b941748d35039a1ad4346409785d20b9404b8d3514e6307c3878a49098e07340778a8b0ee22b948fc823f1a99025e49e8091012e028e28a829e812f24f4048809582820a7c01a84170b6616bc6cc85048123206410985e8811f068c12e407f8c1211341728cf50346343203dc1931d2612fc905401f88ee1cf2006c41b003e2b0c56382ff00f6003471d8ac4803f106c138825704c609b455d8add157a2b2c17f807f0be62b8c74e802f14462ba48c08a990b960c3c4a186f91be628a410e801f0522281c13d90cc81170c4417d830115a22b6c5618e9d04da2b7c3448ac880ff01fc180831f159d01fe56b82ef15a501ee55f82ef158101de0aa896680db0f0c192830b19d901ae18b830112cd014e69582e513b9014602883bb00060a5c202405180a20eec11c8160808302d405f8d4b0666340a019cba700660bec18b89ce806727d417e8d08805301ac6f182e50501007624b831f193500460d18003003a04dc09a84d900522adc0088027801a0b02008c1a3003a000c09b84d7026a028c0148007004e03840088093103100460d184d9000604dc02d84d7026a028c01480111e0a06bc01980410452154428e830317e900ce0d18003026e13647828041035e08940b540278346001c001801d09b204dc02d84d7026a028c01480111e0a022c03b866503ae04fc281855117ea178c029825306a6023c47b401d8346009c00e83fb0346008e03f8412803b068c00e807f0f85007601180ad00ee049c2fd80f501fe007401381a301fa000c003806d03420b14054812101c20254019891904ea0d5c1bc8123060a48a2036c023015a01dc07a801d004e068c0368819000e004c5e4812104d609cc0b8832b01ce053c33f8aec80db024c00181a3080a006411580ad012a05c403b8f8901c1009e0ca8003004e24cc516406183162062013c023003a03d407c81950346000c00385651f5a01842d7806d0012105403b80e1004e04e203bc19522420802036c1950aca03e4165402381f206540d180230ac615940a1822f09a5008e35a801d032a068c00380230d6a03d407c801923fa00c400880e103e205645168551045602b46ff401d81ea03e40ca81a3000e0b8c048801100ee007403d86b5028628b41158127012e4084885806c812f068c35a8143045602b4714407b800e068c07c801d012201dc07a801105c60654001807b012e178416184d30456158c486814b044a09a41c88285059d025e0c0855080f7001c0d1801d01220b8c0ca800304260774209809702fe01ec1158a2d1f5a1aa204bc2690346006415682a3032a08ac516814907360fc4118401d8006048415a85e1003902460018009069101de07c82e301ea06540d18003000e00440a38a2d00ee024405687c3012a089402040958cc601b2048c1a30006025411540778006048415a826b0bc20fea003cf7d00ee001c0d18717024e0fea03bc7170c5e049c00381a300ee03b4048821306aa025a048c07701da049c00381950346024409683bd04023b2415782ab01b6019c1aa827881b710b47698436812301dc0768127000e06540d1893700c247c404886290bb2175c21b8baf1e0a09b4000867f16ed018603080fa812303b48f886290bb210dc78e87dc80ef0a840938007032a068c30e8003044624cc06d8c15026a04dc01482af06aa3c1428a856909961aa412683bf0122072483580771189036e07c80fa812f3df421b400786a23df40838007098e0d92003cea3020e001c10180ed1efa025c124821b013a016c06d8e970a4e03c426b4097800e20647be83270256025c5da8333130d025e08384bf1efa07541788ea300b63eb404b41d5926a24e4196893a820f3df41a740079efa0d3c0038f7d03aa041a003cf7d0836001c0408276820f027408380f300b609de38b842e84073df41a8805185da01420eac20303aa0f82101c1a307c20ba4199812a83ab2ed419b8b8c83930d5c13b40db8136036c0468819064e34e433d8d32820f0b740834169800611b40b48136831b3c94184803903cd05860b08328824b09c42fa8255031a04920d5c1ab04e204920d5c5f50b5e09bc13881e704aa18d20c6c607040609bc0d540d784260a2a065c00701320234109815b0825001e18d818d000e0cbc13682130132020404680cb03320d72065c4bf100a00440f98eaf078d02ee109815a800f0c6c0c68213065e001c05d852703c20df433280d68177084c00380bb06fa0a2205dc213013202340f08b1503e6148c25f8330809b06646fb4007866a13fc290800703aa032c215804d05ee19846d585de809b084c0ea80ba800f0cd429085010426024c039808d0102072426280cb02b6131c0088213000e1aa4794804c866b07540408213066a40845a643358132084c25f81f306630bc41ae404d87262424026901702dd0cbe18d80990643084c1a7431b8132) (ReplayFast.packedGroup 6 0x13420d80cb0632247202ec37706a5013602680ad003e14bc066891c809b009400f815b0142002a00fc093002a01cc0128195034608241098eb100ba013400f802f093e0aec539827b04fa07e412a806300aa39b416f82d11d3101760d182090426011c23680ad019e03b4061404d8412009400582090426024c758802500b63c6c0468f5b00ba03b4026405d841206540d182411c460a7c14e8e6c809b00940ed82090426017a022c0a71a4d0096012821301960a6420d8518804b02640268377008a013404c80b3004a0ddc0f0834f14ae1d62026c025123a02640e0817d0e7a013413f8e97069d01360e186a3098a0332012c099004a01342628e970d45013604c8025009a024415e40258132009402e841c809b02b402386a2804b020404c8cc501e10056026802504120dfc15083fd002a01ec00e827101e20fea03dc01506fe0a841fe8025041201ec13880ef057901ee03d80250412005407782d680f7009400a82a1041200de09385f905a500560128209002a0a1c7638094802b00941048037002a07bc86c86b1039a021200ac025041200dc7b1837f054202740888665054e02ec3878a73002a02ac1c783b5012e077403d80d703f60212055c025041200dc1bf82a1013a044433282a701761c3c53980ab009a0fe44cd8395012e07747c1807b01ad04461d9828e81af264c06b916f057e0eb40898e448177009401b8091839a007a01bc02504120a840d7825d006d017e0d18b7708da3a5c55a8baa803b007411c804e806f0a1c00f809100110056012804d030a005411e8245046a2ce40ac80030776075c0ec8af3026e017c01b40ab804a01340558015048a07640e240ab8156073405d40d797862e8c18b8992817702ac057c17d046d02ae05782a1015502be05782e104a102be012820901da18bc06f80bb175a285c05787d8817700940d18dd6804b0094145409d871641e2012c025013a087c15b84c504e205f404c873d069d00961bf8024813b027406b80bb06ea1b8419e81e7058e079205dc26502b602740268fd705420ae4208409d854202ec04e90e10261035e0268003002a02ec0ad80d70496078c15c8561013a063c1f9842703ce079409f80390daa05bc0d68d710799035e06b804d02b602ec2f4809d01df131410f40d7809a056c05d818f02620adc0cc8aef0ee2104407781e706ea3f5c08440bb84ca0a2c0f180ac809b084c0268111028a0594093852303560dfc05d83cb04d6056c0ff40bb809a04441bf8213028a09242b2855d02ca02b4023815b228e02ec09481148177084c0268111028a0dfc0c681650a46049c0d5910b02c6084c0268111028a0dfc0ad835102ca148c09381ab0eca08d40288e45015e283a026c111009a02ec065841b064102ee05d873d08e6035a026c37f0099045e32e8840809b046c026817d022e0a62026c21303ce07940c8811b204207cc0889129009a010208dc21303ca079c05d866502221ad41278130822f084c0ad821303ce07940c8902103e60444026d129088e0134098411183c6035a083c5010aa1006e1dd85510a3a08ac00d8ab8816f02dc3cc40ff8412056a07ec3c5023503ee08889b08013002407d407d812a09ec12a800917560acc6ef401d803a01f2061c213123a07440b34095808e0952031c055091a05f425d81f901861c54736405d84ba007a004c06306160b945ce400582fa02542578c0700ba0024002822e81f72e641598baa81f30c9418f89f481ef273c1728d0881e32ecc5e3831f05ca2e5c24f899281b73d9404b40cf891a0b3412a40bd833a23e40ba8890810b130c06d4079a30209ea03bcea100f50126024807719660b9465b4077862e0c2c65e406b80ee01ac56b830b15b901b60be813280d701dc03582e515a901762518f7c80371294001813700ba006a031c9890602260a029c06d00a6018c18589f480db350468f831713d1018e1808052809326e44db83011375007603c82ef01e1006610483bb042600740b481170032021200ec0930412084c00e83bb000606ea012c2a107f900761bf82130461006610482ef0032084c00e809301e1007620083bb000605a40f4801d12310066104831f064a0eec109800301ee00640b489aa80330eec07b801900c61254104832505de10040d780cf009201b44b28025080e1cc436980bd03a625cc09e8157060e0c4c1198994817b259400183bb026e006424a81af03ba26dc02e819f027602f2036c3bb041203dc20080cf00920c9417781d9136e10041dd822b0b9e36ec33f806c819f03dc1dd80630032033c75240f780c60824200821301ed018e1048007063e0c9420082130776024c4fa816900c503c61928982811f00ec2a8408380b6132c78d403f8cca03744b54013810603c401f808f002503c6041803f01e2275c4f1830113e503c607882e5061634a2078cd3d062e3462041c03f131603c404181a31aae0c5c696409783261ad401c84ab094229e42b485b3012e050c109850481e303c401f8449034605ea078c0f1007e049c0928b6881e3073414340db832615a472485b30821025e01c81430ed644f201fc03f0472262c1998bc080ff05f40e68c26807f24f403f8097007e07340a081e9006a038479280da81c307340f4848d02fa29bc04a403f80fe24f407084bf01e21dc42f4803f0592351405a918f1aa9))) (q (q (ReplayFast.packedGroup 6 0x3e9438f87230dba1b440fb809b029a01bc0268818809f00ac00b804f012e03b448c404f878a031c464402b81de073c48e400f84ba020c01581cd040e013c0ad805100ee011c040827b001e028e13d815b039a007405884b301820382040c0b309a2002203bc15b091a073412a8241014602ec04040518c8a3b9412a82410c06146c7fd402b891a07340be82070056001406a80bf01e6014490f807700761a7406640bf923a02fc077c3a301f9035606a840b042902fe2c2825f1ada02fc7dd88c3217a23b2015c1f5039e24742c282170056202c12f829b0549032e1028132809712340be820d000a085402580d9045629bc060c92100de2062025c215091a05f440281ed0182012c793402d800a123403f803b04f63c9c01a82431eb5003e065800e803f07b40a8801e801f00b410a40038006003a044c0fb011103b61f6808881d3000c78a4017802e0222073c00305b5037e00182d481b7000c0d240d98006046206bc2d9011101be0378088810f000c04340d38006119a068c00303f503160628088819f082c04440cd800636e2065c0030921031e81e8088818741d404440bfa02a022205ecb57011102ee001810e8173439404440b79fb6022205ac003211502ce001905c8163427404440ab80064142054c0030acd029e7e180888147000c79040a1924a022204ec0031cb5026e08f8088812f03a4044409581620222049c00301bd024600182f2811f02240be8919030a031a00fc01f02b5022e1868d9d1dee1c7c32b861d01521b748d28f9c8113000c3ee401f800602340e6848d000a05f414f8a6f1e4e0a7482e801e81070a8412e401b8006020c246817d100a00140828189053e29bc27f82550336010420780d50232006a041c48d02fa20140e681ed179a042c79340218a0e008203ec1cd00f901ee23182e680f31824123400b80160af203bc17d043101ce0e6878c80db00142ca4061800a01ea02cc00500ed0136026826680ab083483f4053854243ba028c1e320c101060e68f2a8077073477f403780060054039402f87b60402016c00300b6417a015c16b01a619941088aae8053000c09780b70fad00660018018804b364c18381170cca0a845e94021817a2c0200fc1cd041a01f200dc20d04aa073411585f5039a049c1154019805a026a008c035032d000e08e8003054208c2001c0030776083400f40038006047400d808903e200640288107053e065401080830021006e001811d00a2065401083bb03e603d4249808309ad000e010805100320eec001801b03da061416181368037008400183bb026e014400c801b02fa24cc161401b8042000c1dd813709a2014400d80110459006e00183bb005204e40288019032a006c01240298042000c1dd813700a200ac1fb8195005100ae1dd802102d2000c01d805102720064171810d00c100a61dd802100a211a4012402381f203da010c02300a2008402383bb1cca00440994023812a00861dd83fb00420eec011402180a20064047400d806e00a440781af005e009408e800d005200840158467057900860108b00806f00a40268818805f00a41388b70804b00a40268819023a00a40068b0103861074206805b04e63b54010cb8503662aca006c029001a096439e400d805200940148037092200341368273190232741808c8c801b00a4017809b00b2124401b8b0100a6008428383091afe010402a800d18aa3dbc66a405580522c04180808b19863dbc6294041997234bc3448d2a8043014c014802f013601648c08491008200dc580802100aa3a7448e8819017205e40368ad906020032036c1b31972337c0488c4680ab00dc0e140538d6a00a40178052808300a46fa802f0082014e2488078808300940144037805200bc0e6841280530104002802900a6015401b8bc680ab01040148193000a14cc30480550066248c068405586660a52029c0db103201160af8b0080530104022860900a6264c002860906660b9467d894b00aa0014014405581461542022c04513ea01b4164841f139d01165d9804500aa0c945cb405580da0b22022c3250082001407b80450053206435a8028808b01040028551129a028c0294041808210c402280550126350418e89f481270ba415489e880ab10c4022843313e101160dc817d0591010602280410126352c02a89f1062e02d46934093808a024c04b83d305d20c546954097816a0102049c0450082015605f8108808b011402a8165123a024c0568d5280ab0114580850b02ca2472022c23902ca247405680448063005440c400f8062003c06c404b80aa012a049c50f0a122cba048c0e71d8102360028550810b00140df4081842a117413e4049831e0834024407b8a3a069a033c4c90515018e59a82b480bf0ed454d405d85d60942027c00502b5006600c800500a20eec00fc21b049211e40e14019802a08c2002c209000a011c11c82550592007c00e81a305a500160028019042613140d1805c803300140d1801f0412017c4c940058032082400f82130012013c2f48005126e0b9449040198412007c1098bab003203b449d8009000a013a00fc1d1003d01768ed81a3032612fc262805c80bf2f1c18b8ba680bb1a8c0de8650809b0264026841b0196019c74b805d0126007c0ad80ed00b63c6c0008ee500be2ea457c8b51098e0ce42e188c080bf) (ReplayFast.packedGroup 5 0xa41918019076641f400681af213239cc0158003004e0034007802280570064052802501d6038c17580c8805300641d9907d001a008c0d781fd2132000c739800f004f001c01280cf038e18bc5058959036e28f2011c08d08510036014802714ae10a403780252216049c01189e9006601640064029804e10a400c83b3035e00a483e802b015a049c2fd8e031c3a0032015cce10a3e0032014c3790031009e01281af004e18041494027804a009c01c8292804f06bc89e8054804b001c447801921b21ac40c382a104ca006c28f808d044205f404f801f804a017402982a1030e020c317872d010e293a00dc019043e019c3584019800e223c00c8043003618bc6ec809122e22da200cc01910b1006e00c82f510b1002e00589928033241c1b58019116a15dc05e40198032364c473401986d60ec42bb829b11ee0f040459090801f05f4065400b930a068c4c34007800e002c40c803710b1002e0038859040e015c1b58d6f1e5e247439187210da21b64005806f00d223dc00f9043002e233404b809a80170dac797871f0ef61c746b68d6f123a07b410381e3084a083400f89190ae630a462f88b511ce002c47b807101ca01ea005c1e300ea109410686770a523af4055852e800f001c0fa800b001e0064046815b001d00660ad848d02fa20140e680050032007403e842d14de028c49089370022028200cc17d01b200ec15d8214802b07340be8015048200b40138dbf0095005600d80e6801f003c0fa80930542246404a8a1e801f003c1e280c71231003e31781f50052024c0918a1a8017001c0f181f50016003c049817d091a005406880df015201fc13d82410812118476386451882024432580c501ae1a1c0444015a336003e0078141123202548b88a1a801f3004317817d042a01cc22e815a8017002c0be801503ea081c1508511039e098431e891d0062037c31581770082036c580400b923202548b89026800f081c0078007001600541da88190032364c14182a104ca073c48e88c911be05dc0538b010dce069c1a3834317e5006606186db050635b40e7891d014e2332005c00f0015001e0078007001700ac483400785d600640038015103201bc4be4007802a0ed40fa80e905d6013c0288007044e034c0054007802a07d407482eb076a0ad415880071cc101466fa80628033005440c83b503ea00646fa804d01d20bac031404d80de005c4c24019803a005440c8327002e07d407482eb009e0fec02d8019000e038c0268c82809f0bac135805e809b081c030800c805700ac077891c805700ac146804f0c8a0f7402680e51bc901361e28fc103d615540b980170746)) (q (ReplayFast.packedGroup 4 0x63c107873f002200e405b826f00d9001e00380ad008e3f240064007800e223c0058003002e20640be80848017002c00183df000a206479d808502fa18e4032873d00f1002e00180051a660c6448e91b9103100160018005103100260188003801e00640018245035e006c00486b121b2004c10681a900160054057809c802b00640048003048a007a009c01b011a01bc00c800921b2006c00180250a3a004c4b6803f0346005403540138032002486c801b0a3a147c1e88003048a00940a980150002004c3418d7706f2068c0244015803200241e88003024e0de46b4910b2125004e037802513110026009801b004a002c00a820d00de0074490803503be3d7c02680e1001100560078003004a00640d781a705420112005c1e309ba006c299802500de002a009c0190542004c00180250089004e009801b004a005405b81a30032003c0d78b43016a02e200ac01905d6004e00d8019001e06bc0d3820d000609140128015000e18bc0e380128037001c00d888e801f003c010802306d2239a011c66501ba2e02010c3730031003e00c800d1e7a436435881ef000606bc1d9836d02da0be437083cd005e08941bd83d6801b001c447400380320a840d7800302d6040c00c40038032040c0068003123a00641b681af2132072c86c80208007) (ReplayFast.packedGroup 2 0x1001a46e40014001801a001400183df1b6e000433486a90992001a000c00d000a36dc1ef8001007a070a000c00b001a000c75881831b6e00046c48009033229aa004c003010a00340048dd9011d000e0018818801707bc0064007800e026407f8db71d62096c7e484d10306))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23827 : (runProg 6 (evenMask 217) (s23827,get4 s23827 0) p23827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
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
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h84 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u17 := (R (R (R (R Z4657 u42 42) u56 56) u106 106) u120 120)
  have u81 := (R (R (R (R Z4658 u42 42) u56 56) u106 106) u120 120)
  have u33 := (R (R (R (R Z4659 u42 42) u56 56) u106 106) u120 120)
  have u97 := (R (R (R (R Z4660 u42 42) u56 56) u106 106) u120 120)
  have good : Claims4 f s23827 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4984 u42 42) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z720 u80 80),(R Z6883 u64 64),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1712,Z7516,Z1712,Z1712⟩,(R u113 Z2614 113)⟩,⟨⟨(R u84 Z175 84),Z5262,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1042,(R Z7112 u24 24),Z1042,Z1042⟩,⟨Z1865,(R (R Z7659 u24 24) u64 64),Z1865,Z1865⟩,(R u60 Z3060 60)⟩,⟨⟨Z340,(R (R Z5713 u56 56) u120 120),Z340,Z340⟩,⟨(R u93 Z1293 93),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z7751,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3506⟩,⟨⟨Z536,(R (R Z6783 u16 16) u80 80),Z536,Z536⟩,⟨(R Z1462 u124 124),(R (R Z7441 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2383 45),Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5064,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z6946,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1789 u33 33),Z7550,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u62 Z2752 62)⟩,⟨⟨(R u65 Z226 65),(R (R Z5439 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1124,(R (R Z7191 u16 16) u80 80),Z1124,Z1124⟩,⟨Z1951,(R (R Z7681 u24 24) u64 64),Z1951,Z1951⟩,(R u127 Z3246 127)⟩,⟨⟨Z380,(R (R Z5970 u16 16) u80 80),Z380,Z380⟩,⟨Z1352,Z7345,Z1352,Z1352⟩,⟨Z2229,Z7776,Z2229,Z2229⟩,Z3616⟩,⟨⟨Z558,(R Z6817 u64 64),Z558,Z558⟩,⟨(R u29 Z1502 29),(R (R Z7457 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2483 u80 80) u111 111),Z4771⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5120 u42 42) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z7001,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1826,(R Z7576 u24 24),Z1826,Z1826⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z282,(R (R Z5528 u56 56) u120 120),Z282,Z282⟩,⟨(R Z1169 u24 24),(R Z7229 u24 24),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2006 103),Z7709,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z3337⟩,⟨⟨(R u65 Z440 65),(R (R Z6342 u16 16) u80 80),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1395,(R (R Z7404 u16 16) u80 80),Z1395,Z1395⟩,⟨(R u60 Z2261 60),(R Z7807 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3675⟩,⟨⟨Z581,Z6839,Z581,Z581⟩,⟨(R u29 Z1554 29),(R (R Z7474 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2524 49),Z4838⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5215 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1026 84),(R (R Z7073 u16 16) u80 80),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1848,(R (R Z7642 u24 24) u64 64),Z1848,Z1848⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z298,(R (R Z5621 u56 56) u120 120),Z298,Z298⟩,⟨Z1229,(R Z7271 u64 64),Z1229,Z1229⟩,⟨Z2043,(R Z7732 u64 64),Z2043,Z2043⟩,Z3456⟩,⟨⟨Z497,(R Z6747 u64 64),Z497,Z497⟩,⟨(R u60 Z1420 60),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2317 109),(R Z7847 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3800⟩,⟨⟨(R Z614 u80 80),Z6857,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1606,Z7495,Z1606,Z1606⟩,(R u113 Z2558 113),(R (R Z4917 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4998 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z745 u16 16),Z6924,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1750,Z7520,Z1750,Z1750⟩,Z2628⟩,⟨⟨(R u84 Z179 84),(R (R Z5278 u42 42) u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u93 Z1077 93),Z7134,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1869,(R Z7664 u24 24),Z1869,Z1869⟩,(R u60 Z3067 60)⟩,⟨⟨(R u103 Z344 103),Z5738,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1315,Z7310,Z1315,Z1315⟩,⟨Z2197,(R Z7758 u64 64),Z2197,Z2197⟩,Z3564⟩,⟨⟨Z543,(R (R Z6787 u16 16) u80 80),Z543,Z543⟩,⟨(R u93 Z1484 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2446,Z4738⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5089,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z922 84),Z6953,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1800,Z7554,Z1800,Z1800⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨Z247,(R (R Z5457 u42 42) u106 106),Z247,Z247⟩,⟨Z1135,(R (R Z7196 u16 16) u80 80),Z1135,Z1135⟩,⟨Z1962,Z7688,Z1962,Z1962⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z392,Z6202,Z392,Z392⟩,⟨Z1356,Z7372,Z1356,Z1356⟩,⟨(R Z2236 u111 111),Z7782,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3620⟩,⟨⟨Z562,(R Z6822 u24 24),Z562,Z562⟩,⟨(R u29 Z1506 29),(R (R Z7461 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2490 49),Z4800⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5141 u42 42) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z972 84),Z7017,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1830,Z7589,Z1830,Z1830⟩,(R u113 Z2921 113)⟩,⟨⟨Z286,(R (R Z5552 u42 42) u106 106),Z286,Z286⟩,⟨Z1180,Z7240,Z1180,Z1180⟩,⟨(R u103 Z2013 103),Z7715,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z3357⟩,⟨⟨(R u65 Z452 65),Z6602,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1404,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1404,Z1404⟩,⟨Z2277,Z7821,Z2277,Z2277⟩,Z3756⟩,⟨⟨Z593,Z6843,Z593,Z593⟩,⟨(R u29 Z1565 29),(R (R Z7481 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2530 49),Z4850⟩⟩,⟨⟨⟨Z139,(R (R Z5228 u42 42) u106 106),Z139,Z139⟩,⟨(R u84 Z1030 84),(R (R Z7080 u16 16) u80 80),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1852,(R Z7647 u24 24),Z1852,Z1852⟩,Z2999⟩,⟨⟨Z308,(R (R Z5639 u56 56) u120 120),Z308,Z308⟩,⟨Z1235,Z7280,Z1235,Z1235⟩,⟨(R u103 Z2057 103),Z7736,(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z3463⟩,⟨⟨(R Z507 u106 106),Z6758,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1429 60),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3830⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6862 u64 64),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z7501 u24 24),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2579 49),(R (R Z4933 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5014 u42 42) u106 106),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z771 u80 80),(R (R Z6935 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1759 u97 97) u106 106),Z7525,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨(R u84 Z183 84),(R (R Z5299 u56 56) u120 120),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1095,(R Z7166 u64 64),Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7668 u24 24),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z353,(R (R Z5768 u42 42) u106 106),Z353,Z353⟩,⟨Z1323,Z7316,Z1323,Z1323⟩,⟨Z2212,(R Z7767 u64 64),Z2212,Z2212⟩,Z3575⟩,⟨⟨Z547,(R (R Z6791 u16 16) u80 80),Z547,Z547⟩,⟨(R u93 Z1489 93),(R (R Z7449 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R (R Z2459 u16 16) u64 64),(R (R Z4744 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5095 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,(R Z6973 u24 24),Z927,Z927⟩,⟨Z1818,(R Z7560 u64 64),Z1818,Z1818⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z262,(R (R Z5474 u42 42) u106 106),Z262,Z262⟩,⟨Z1142,(R (R Z7200 u16 16) u80 80),Z1142,Z1142⟩,⟨Z1968,(R Z7696 u64 64),Z1968,Z1968⟩,Z3318⟩,⟨⟨(R Z401 u80 80),Z6270,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1360,Z7383,Z1360,Z1360⟩,⟨(R Z2241 u111 111),(R Z7796 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3637⟩,⟨⟨Z567,(R Z6826 u24 24),Z567,Z567⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7466 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2507 113),Z4814⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5153 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1017 84),(R (R Z7053 u16 16) u80 80),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1834,Z7609,Z1834,Z1834⟩,(R u113 Z2934 113)⟩,⟨⟨Z290,Z5587,Z290,Z290⟩,⟨Z1193,Z7249,Z1193,Z1193⟩,⟨(R u103 Z2022 103),Z7720,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3395⟩,⟨⟨Z465,(R Z6719 u24 24),Z465,Z465⟩,⟨Z1409,(R (R Z7416 u16 16) u80 80),Z1409,Z1409⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7831 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3762⟩,⟨⟨Z600,Z6848,Z600,Z600⟩,⟨(R u93 Z1582 93),(R (R Z7486 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2550 113),(R (R Z4861 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5236,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1034 84),Z7086,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1856,(R (R Z7651 u24 24) u64 64),Z1856,Z1856⟩,(R u127 Z3038 127)⟩,⟨⟨Z328,(R (R Z5659 u56 56) u120 120),Z328,Z328⟩,⟨(R u84 Z1244 84),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u103 Z2063 103),Z7741,(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3489⟩,⟨⟨(R Z511 u106 106),Z6766,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1442,(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),Z1442,Z1442⟩,(R u45 Z2333 45),Z3861⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6868 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1639,(R Z7506 u24 24),Z1639,Z1639⟩,(R u49 Z2590 49),(R (R Z4962 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5038 u42 42) u56 56) u106 106) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z883,(R (R Z6940 u16 16) u80 80),Z883,Z883⟩,⟨(R (R Z1763 u97 97) u106 106),Z7532,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,(R u113 Z2720 113)⟩,⟨⟨(R u84 Z187 84),Z5432,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1114,Z7182,Z1114,Z1114⟩,⟨Z1937,(R (R Z7672 u24 24) u64 64),Z1937,Z1937⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z366,(R (R (R (R Z5798 u42 42) u56 56) u106 106) u120 120),Z366,Z366⟩,⟨Z1335,Z7323,Z1335,Z1335⟩,⟨Z2219,Z7771,Z2219,Z2219⟩,Z3594⟩,⟨⟨Z554,(R Z6806 u24 24),Z554,Z554⟩,⟨(R u93 Z1494 93),(R (R Z7453 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2473,Z4757⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5108 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z954,Z6984,Z954,Z954⟩,⟨Z1822,(R Z7570 u24 24),Z1822,Z1822⟩,(R (R (R Z2812 u39 39) u56 56) u63 63)⟩,⟨⟨Z275,Z5510,Z275,Z275⟩,⟨Z1146,Z7208,Z1146,Z1146⟩,⟨Z1973,(R Z7704 u64 64),Z1973,Z1973⟩,Z3323⟩,⟨⟨(R Z405 u80 80),(R (R Z6322 u16 16) u80 80),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1380,(R (R Z7400 u16 16) u80 80),Z1380,Z1380⟩,⟨Z2249,Z7801,Z2249,Z2249⟩,Z3644⟩,⟨⟨Z574,Z6831,Z574,Z574⟩,⟨(R u93 Z1531 93),(R (R Z7470 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2515 113),Z4827⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5174 u42 42) u56 56) u106 106) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z1022 84),(R (R Z7069 u16 16) u80 80),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1838,(R Z7626 u64 64),Z1838,Z1838⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z294,(R (R Z5604 u56 56) u120 120),Z294,Z294⟩,⟨Z1198,(R Z7264 u64 64),Z1198,Z1198⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z7726 u64 64),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z3434⟩,⟨⟨Z486,Z6726,Z486,Z486⟩,⟨Z1414,(R (R Z7421 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u45 Z2301 45),Z7840,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3774⟩,⟨⟨Z607,Z6853,Z607,Z607⟩,⟨(R u127 (R u93 Z1592 93) 127),Z7490,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2554 113),(R (R Z4872 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5251 u42 42) u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1038 84),Z7093,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1860,(R Z7655 u24 24),Z1860,Z1860⟩,(R Z3049 u124 124)⟩,⟨⟨(R u103 Z333 103),(R (R Z5694 u56 56) u120 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1281 93),(R (R Z7300 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2071,Z7746,Z2071,Z2071⟩,Z3500⟩,⟨⟨Z522,(R (R Z6779 u16 16) u80 80),Z522,Z522⟩,⟨(R u84 Z1450 84),(R (R Z7437 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u109 Z2357 109),Z3873⟩,⟨⟨(R Z695 u16 16),(R Z6877 u64 64),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1655 u80 80),(R (R Z7511 u24 24) u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2604 113),(R (R Z4972 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4987 u56 56) u120 120),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z721 u80 80),(R (R Z6886 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1735 u33 33),Z7517,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2615 113)⟩,⟨⟨Z176,(R (R Z5264 u56 56) u120 120),Z176,Z176⟩,⟨(R u29 Z1044 29),(R Z7115 u24 24),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1866,(R Z7660 u24 24),Z1866,Z1866⟩,(R u60 Z3061 60)⟩,⟨⟨(R u103 Z341 103),(R (R Z5721 u56 56) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1299 93),Z7307,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R Z7753 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3531⟩,⟨⟨Z539,(R (R Z6784 u16 16) u80 80),Z539,Z539⟩,⟨(R u29 Z1468 29),(R (R Z7442 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2386 45),Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5066 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z908 u17 17),Z6948,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z7551 u64 64),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u62 Z2754 62)⟩,⟨⟨(R u65 Z227 65),Z5443,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,(R (R Z7193 u16 16) u80 80),Z1127,Z1127⟩,⟨Z1956,(R (R Z7684 u24 24) u64 64),Z1956,Z1956⟩,(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩,⟨⟨Z382,(R Z6026 u64 64),Z382,Z382⟩,⟨Z1353,Z7354,Z1353,Z1353⟩,⟨Z2230,Z7777,Z2230,Z2230⟩,Z3617⟩,⟨⟨Z559,(R Z6819 u24 24),Z559,Z559⟩,⟨(R u29 Z1503 29),(R (R Z7458 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2484 u80 80) u111 111),Z4772⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5123 u56 56) u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z967 84),Z7009,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1827,(R (R Z7577 u24 24) u64 64),Z1827,Z1827⟩,(R u127 Z2831 127)⟩,⟨⟨Z283,(R (R Z5535 u42 42) u106 106),Z283,Z283⟩,⟨(R Z1170 u24 24),(R Z7230 u24 24),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2007 103),(R Z7711 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z3339⟩,⟨⟨(R u65 Z441 65),Z6378,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1396,(R (R Z7405 u16 16) u80 80),Z1396,Z1396⟩,⟨(R u60 Z2262 60),Z7809,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3691⟩,⟨⟨Z585,Z6840,Z585,Z585⟩,⟨(R u29 Z1555 29),(R (R Z7476 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2525 49),Z4839⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5218 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1027 84),(R (R Z7074 u16 16) u80 80),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1849,(R Z7643 u24 24),Z1849,Z1849⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z299,(R (R Z5632 u42 42) u106 106),Z299,Z299⟩,⟨Z1230,Z7272,Z1230,Z1230⟩,⟨Z2045,Z7733,Z2045,Z2045⟩,Z3458⟩,⟨⟨Z499,(R (R Z6749 u16 16) u80 80),Z499,Z499⟩,⟨(R u60 Z1423 60),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2322 109),(R Z7852 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3821⟩,⟨⟨Z615,Z6858,Z615,Z615⟩,⟨(R (R Z1627 u16 16) u24 24),Z7498,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,Z2574,Z4923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5005 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),Z6927,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1751,(R Z7521 u64 64),Z1751,Z1751⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z180,(R (R Z5281 u56 56) u120 120),Z180,Z180⟩,⟨(R u93 Z1082 93),Z7153,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1870,(R Z7665 u24 24),Z1870,Z1870⟩,(R u60 Z3068 60)⟩,⟨⟨(R u103 Z345 103),(R (R Z5739 u56 56) u120 120),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1317,Z7311,Z1317,Z1317⟩,⟨Z2198,Z7760,Z2198,Z2198⟩,Z3566⟩,⟨⟨Z544,(R (R Z6788 u16 16) u80 80),Z544,Z544⟩,⟨(R u93 Z1485 93),(R (R Z7446 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2456 u64 64),Z4739⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5090,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z923 84),Z6955,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u103 Z1808 103),Z7555,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z255,Z5458,Z255,Z255⟩,⟨Z1137,(R (R Z7197 u16 16) u80 80),Z1137,Z1137⟩,⟨Z1963,Z7689,Z1963,Z1963⟩,(R u127 Z3300 127)⟩,⟨⟨Z395,Z6210,Z395,Z395⟩,⟨Z1357,Z7374,Z1357,Z1357⟩,⟨(R Z2237 u111 111),(R Z7786 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3632⟩,⟨⟨Z563,(R Z6823 u24 24),Z563,Z563⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7462 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2491 49),Z4802⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5142,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z979,(R Z7021 u64 64),Z979,Z979⟩,⟨Z1831,(R Z7596 u64 64),Z1831,Z1831⟩,(R u113 Z2927 113)⟩,⟨⟨Z287,(R (R Z5555 u56 56) u120 120),Z287,Z287⟩,⟨Z1181,Z7242,Z1181,Z1181⟩,⟨(R u103 Z2015 103),Z7716,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z3359⟩,⟨⟨Z455,(R Z6626 u64 64),Z455,Z455⟩,⟨Z1406,(R (R Z7413 u16 16) u80 80),Z1406,Z1406⟩,⟨Z2286,(R Z7822 u64 64),Z2286,Z2286⟩,Z3758⟩,⟨⟨Z594,Z6845,Z594,Z594⟩,⟨(R u29 Z1567 29),(R (R Z7483 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2531 49),(R (R Z4852 u42 42) u106 106)⟩⟩,⟨⟨⟨Z141,Z5229,Z141,Z141⟩,⟨(R u84 Z1031 84),Z7082,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1853,(R Z7648 u24 24),Z1853,Z1853⟩,(R u60 Z3003 60)⟩,⟨⟨Z314,Z5654,Z314,Z314⟩,⟨(R u84 Z1238 84),(R Z7282 u64 64),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u103 Z2058 103),Z7738,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z3464⟩,⟨⟨(R Z508 u106 106),Z6761,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 Z1432 60),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2329,Z3854⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6863,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z7502 u24 24),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2587 49),Z4952⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5017 u56 56) u120 120),Z35,Z35⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z6936 u16 16) u80 80),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R (R Z1760 u97 97) u106 106),Z7528,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u84 Z184 84),(R (R Z5303 u56 56) u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1102,(R Z7172 u64 64),Z1102,Z1102⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7669 u24 24),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z354,(R (R (R (R Z5770 u42 42) u56 56) u106 106) u120 120),Z354,Z354⟩,⟨Z1327,Z7318,Z1327,Z1327⟩,⟨Z2214,(R Z7768 u64 64),Z2214,Z2214⟩,Z3589⟩,⟨⟨Z548,(R (R (R Z6792 u16 16) u64 64) u80 80),Z548,Z548⟩,⟨(R u93 Z1490 93),(R (R Z7450 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R Z2460 u16 16) u64 64),(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5098 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z934 u81 81),(R Z6974 u24 24),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1819,(R Z7567 u24 24),Z1819,Z1819⟩,Z2787⟩,⟨⟨Z263,(R (R Z5488 u42 42) u106 106),Z263,Z263⟩,⟨Z1143,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1143,Z1143⟩,⟨Z1969,Z7697,Z1969,Z1969⟩,Z3319⟩,⟨⟨Z402,(R (R (R Z6302 u16 16) u24 24) u80 80),Z402,Z402⟩,⟨Z1368,(R Z7387 u64 64),Z1368,Z1368⟩,⟨Z2242,Z7797,Z2242,Z2242⟩,Z3639⟩,⟨⟨Z568,(R Z6827 u24 24),Z568,Z568⟩,⟨(R u93 Z1527 93),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2508 113),(R (R Z4819 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5158 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1018 84),Z7054,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1835,(R Z7611 u64 64),Z1835,Z1835⟩,(R u113 Z2939 113)⟩,⟨⟨Z291,(R (R Z5594 u56 56) u120 120),Z291,Z291⟩,⟨Z1195,Z7251,Z1195,Z1195⟩,⟨(R (R u103 Z2024 103) u111 111),Z7721,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z3417⟩,⟨⟨Z471,Z6720,Z471,Z471⟩,⟨Z1410,(R (R Z7417 u16 16) u80 80),Z1410,Z1410⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7832 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3763⟩,⟨⟨Z601,Z6849,Z601,Z601⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2551 113),Z4862⟩⟩,⟨⟨⟨Z163,(R (R Z5240 u42 42) u106 106),Z163,Z163⟩,⟨(R u84 Z1035 84),Z7088,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1857,(R Z7652 u24 24),Z1857,Z1857⟩,(R u127 Z3042 127)⟩,⟨⟨Z329,(R (R Z5668 u56 56) u120 120),Z329,Z329⟩,⟨(R Z1251 u120 120),(R (R Z7296 u16 16) u80 80),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u103 Z2065 103),Z7742,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3495⟩,⟨⟨Z512,Z6770,Z512,Z512⟩,⟨(R u84 Z1444 84),(R (R Z7434 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u62 (R u45 Z2337 45) 62),Z3864⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6869,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1650,(R Z7508 u24 24),Z1650,Z1650⟩,(R u49 Z2591 49),Z4966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5043 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z6941 u16 16) u80 80),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1765,Z7533,Z1765,Z1765⟩,(R Z2731 u125 125)⟩,⟨⟨Z189,Z5434,Z189,Z189⟩,⟨(R Z1116 u24 24),(R (R Z7188 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1940,(R Z7673 u24 24),Z1940,Z1940⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5803 u56 56) u120 120),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1336,(R Z7332 u24 24),Z1336,Z1336⟩,⟨Z2223,Z7773,Z2223,Z2223⟩,Z3613⟩,⟨⟨Z555,Z6809,Z555,Z555⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z7454 u16 16) u80 80),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2475,(R (R Z4761 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5111 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z957 u17 17) u20 20),Z6986,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1823,(R Z7571 u24 24),Z1823,Z1823⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨Z276,(R (R Z5514 u42 42) u106 106),Z276,Z276⟩,⟨Z1147,Z7209,Z1147,Z1147⟩,⟨Z1974,Z7705,Z1974,Z1974⟩,Z3328⟩,⟨⟨Z406,(R (R Z6326 u16 16) u80 80),Z406,Z406⟩,⟨Z1383,(R (R Z7401 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u60 Z2250 60),(R Z7802 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3645⟩,⟨⟨Z575,Z6833,Z575,Z575⟩,⟨(R u93 Z1532 93),(R (R Z7471 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z4829⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5179 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z1023 84),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1845,(R Z7635 u24 24),Z1845,Z1845⟩,(R u60 Z2950 60)⟩,⟨⟨Z295,(R (R Z5610 u42 42) u106 106),Z295,Z295⟩,⟨Z1199,Z7265,Z1199,Z1199⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z7729 u64 64),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z3451⟩,⟨⟨Z488,(R (R Z6733 u16 16) u80 80),Z488,Z488⟩,⟨Z1416,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1416,Z1416⟩,⟨(R u45 Z2303 45),(R Z7841 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3793⟩,⟨⟨Z611,Z6854,Z611,Z611⟩,⟨(R u93 Z1593 93),Z7491,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2555 113),(R (R Z4883 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5254 u56 56) u120 120),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1039 84),(R Z7094 u64 64),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1861,(R Z7656 u24 24),Z1861,Z1861⟩,(R u60 Z3054 60)⟩,⟨⟨Z334,Z5708,Z334,Z334⟩,⟨(R u93 Z1286 93),(R (R Z7301 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2074,(R Z7747 u64 64),Z2074,Z2074⟩,Z3501⟩,⟨⟨Z531,(R (R Z6780 u16 16) u80 80),Z531,Z531⟩,⟨Z1451,(R (R Z7438 u16 16) u80 80),Z1451,Z1451⟩,(R u109 Z2359 109),Z3874⟩,⟨⟨Z714,Z6878,Z714,Z714⟩,⟨(R Z1656 u80 80),Z7512,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u113 Z2605 113),(R (R Z4975 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4991,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z722,(R (R Z6902 u16 16) u80 80),Z722,Z722⟩,⟨(R (R Z1736 u33 33) u42 42),Z7518,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u84 Z177 84),(R (R Z5270 u42 42) u106 106),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1070 93),(R (R Z7117 u24 24) u64 64),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1867,(R Z7661 u24 24),Z1867,Z1867⟩,(R u60 Z3062 60)⟩,⟨⟨(R u103 Z342 103),(R (R Z5732 u42 42) u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1304 u81 81),(R Z7308 u24 24),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2133 u97 97) u106 106),Z7754,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,Z3536⟩,⟨⟨Z541,(R (R Z6785 u16 16) u80 80),Z541,Z541⟩,⟨(R u29 Z1474 29),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2395 45),Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5067,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z920 84),Z6950,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u103 Z1796 103),Z7552,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2770⟩,⟨⟨(R u65 Z232 65),(R (R Z5447 u42 42) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R (R Z7194 u16 16) u80 80),Z1131,Z1131⟩,⟨Z1957,(R (R Z7686 u24 24) u64 64),Z1957,Z1957⟩,(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩,⟨⟨Z386,(R (R Z6042 u16 16) u80 80),Z386,Z386⟩,⟨Z1354,(R Z7369 u64 64),Z1354,Z1354⟩,⟨Z2231,Z7779,Z2231,Z2231⟩,Z3618⟩,⟨⟨Z560,(R Z6820 u24 24),Z560,Z560⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z7459 u16 16) u80 80),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R (R Z2485 u80 80) u111 111),(R (R Z4777 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5131 u42 42) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z969 84),Z7010,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1828,Z7580,Z1828,Z1828⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z284,(R (R Z5538 u56 56) u120 120),Z284,Z284⟩,⟨(R Z1172 u24 24),(R Z7231 u24 24),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2009 103),Z7712,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3351⟩,⟨⟨(R u65 Z446 65),(R (R Z6490 u24 24) u64 64),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R (R Z7409 u16 16) u80 80),Z1401,Z1401⟩,⟨Z2273,Z7818,Z2273,Z2273⟩,Z3716⟩,⟨⟨(R Z588 u16 16),Z6841,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z7477 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2526 49),(R (R Z4842 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5223,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1028 84),(R (R Z7075 u16 16) u80 80),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1850,(R Z7644 u24 24),Z1850,Z1850⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z300,(R (R Z5633 u42 42) u106 106),Z300,Z300⟩,⟨(R u84 Z1232 84),Z7273,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2048,Z7734,Z2048,Z2048⟩,Z3460⟩,⟨⟨Z502,Z6755,Z502,Z502⟩,⟨Z1425,(R (R (R Z7427 u16 16) u24 24) u80 80),Z1425,Z1425⟩,(R u109 Z2324 109),Z3823⟩,⟨⟨(R Z616 u80 80),Z6860,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z7499,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2576 49),Z4924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5007,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),(R (R Z6932 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,Z7522,Z1754,Z1754⟩,(R u84 Z2664 84)⟩,⟨⟨(R u84 Z181 84),(R (R Z5292 u42 42) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1083 93),Z7155,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z7666 u24 24) u64 64),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u103 Z346 103),(R (R Z5754 u42 42) u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1321,Z7313,Z1321,Z1321⟩,⟨Z2199,(R Z7762 u64 64),Z2199,Z2199⟩,Z3572⟩,⟨⟨Z545,(R (R Z6789 u16 16) u80 80),Z545,Z545⟩,⟨(R u93 Z1486 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R Z2457 u16 16),Z4740⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5091,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z924 84),Z6957,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u103 Z1809 103),(R Z7556 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2783 u120 120)⟩,⟨⟨Z256,(R (R Z5460 u56 56) u120 120),Z256,Z256⟩,⟨Z1138,(R (R Z7198 u16 16) u80 80),Z1138,Z1138⟩,⟨Z1966,Z7690,Z1966,Z1966⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨Z398,(R (R Z6234 u16 16) u80 80),Z398,Z398⟩,⟨Z1358,(R Z7376 u64 64),Z1358,Z1358⟩,⟨(R Z2238 u111 111),(R Z7790 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3633⟩,⟨⟨Z564,(R Z6824 u24 24),Z564,Z564⟩,⟨(R u29 Z1508 29),(R (R Z7463 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4806 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5144 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z988 u81 81),Z7028,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1832,Z7597,Z1832,Z1832⟩,(R u113 Z2928 113)⟩,⟨⟨Z288,(R (R (R (R Z5568 u42 42) u56 56) u106 106) u120 120),Z288,Z288⟩,⟨Z1187,Z7243,Z1187,Z1187⟩,⟨(R u103 Z2016 103),(R Z7717 u64 64),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3385⟩,⟨⟨Z459,(R Z6670 u64 64),Z459,Z459⟩,⟨Z1407,(R (R Z7414 u16 16) u80 80),Z1407,Z1407⟩,⟨(R (R Z2289 u106 106) u124 124),Z7824,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3759⟩,⟨⟨Z595,Z6846,Z595,Z595⟩,⟨(R u93 Z1580 93),(R (R Z7484 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2532 49),(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨Z150,(R (R Z5231 u56 56) u120 120),Z150,Z150⟩,⟨(R u84 Z1032 84),(R Z7083 u24 24),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1854,(R Z7649 u24 24),Z1854,Z1854⟩,(R u60 Z3009 60)⟩,⟨⟨(R Z322 u39 39),(R (R Z5656 u42 42) u106 106),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u84 Z1239 84),Z7284,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u103 Z2060 103),Z7739,(R u103 Z2060 103),(R u103 Z2060 103)⟩,Z3467⟩,⟨⟨(R Z509 u106 106),(R Z6763 u64 64),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1440,(R (R (R Z7431 u16 16) u24 24) u80 80),Z1440,Z1440⟩,(R u45 Z2331 45),Z3859⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6864,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z7503 u24 24),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u49 Z2588 49),Z4953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5022 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z6937 u16 16) u80 80),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1761 u97 97),Z7529,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2708 113)⟩,⟨⟨Z185,(R (R Z5424 u42 42) u106 106),Z185,Z185⟩,⟨Z1105,(R (R Z7173 u16 16) u80 80),Z1105,Z1105⟩,⟨Z1924,(R Z7670 u24 24),Z1924,Z1924⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z357,(R (R Z5775 u56 56) u120 120),Z357,Z357⟩,⟨Z1329,(R Z7319 u64 64),Z1329,Z1329⟩,⟨Z2217,Z7769,Z2217,Z2217⟩,Z3591⟩,⟨⟨Z550,Z6797,Z550,Z550⟩,⟨(R u93 Z1491 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R (R Z2461 u16 16) u64 64),Z4751⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5102,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R (R Z6981 u24 24) u64 64),Z936,Z936⟩,⟨Z1820,(R Z7568 u24 24),Z1820,Z1820⟩,(R (R (R Z2808 u39 39) u56 56) u63 63)⟩,⟨⟨Z264,(R (R (R (R Z5490 u42 42) u56 56) u106 106) u120 120),Z264,Z264⟩,⟨Z1144,(R Z7203 u24 24),Z1144,Z1144⟩,⟨Z1971,Z7698,Z1971,Z1971⟩,Z3320⟩,⟨⟨(R Z403 u80 80),(R (R Z6310 u16 16) u80 80),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1369,(R (R Z7398 u16 16) u80 80),Z1369,Z1369⟩,⟨Z2247,Z7798,Z2247,Z2247⟩,Z3641⟩,⟨⟨Z569,(R (R Z6828 u24 24) u64 64),Z569,Z569⟩,⟨(R u93 Z1528 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2511 113),Z4820⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5161 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1020 84),(R Z7067 u64 64),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1836,(R Z7622 u64 64),Z1836,Z1836⟩,(R Z2942 u125 125)⟩,⟨⟨Z292,(R (R Z5601 u42 42) u106 106),Z292,Z292⟩,⟨Z1196,Z7257,Z1196,Z1196⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z7722 u64 64),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z3422⟩,⟨⟨Z476,Z6722,Z476,Z476⟩,⟨Z1411,(R (R Z7419 u16 16) u80 80),Z1411,Z1411⟩,⟨(R u45 Z2297 45),Z7834,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3764⟩,⟨⟨Z605,Z6850,Z605,Z605⟩,⟨(R u93 Z1590 93),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2552 113),(R (R Z4864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5241,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1036 84),Z7089,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1858,(R Z7653 u24 24),Z1858,Z1858⟩,(R u127 Z3043 127)⟩,⟨⟨(R u103 Z330 103),(R (R Z5673 u42 42) u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1254,(R (R Z7298 u16 16) u80 80),Z1254,Z1254⟩,⟨Z2067,Z7743,Z2067,Z2067⟩,Z3496⟩,⟨⟨Z518,Z6771,Z518,Z518⟩,⟨Z1445,(R (R Z7435 u16 16) u80 80),Z1445,Z1445⟩,(R u45 Z2338 45),Z3866⟩,⟨⟨Z671,(R Z6873 u64 64),Z671,Z671⟩,⟨(R Z1653 u80 80),(R Z7509 u24 24),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2602 113),Z4967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5058,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z6944 u16 16) u80 80),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1786 u33 33) u39 39),Z7546,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,Z2734⟩,⟨⟨(R u1 Z195 1),(R (R Z5436 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1119 u24 24),(R (R Z7189 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,(R (R Z7677 u24 24) u64 64),Z1943,Z1943⟩,(R u127 Z3242 127)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R (R Z5839 u42 42) u56 56) u106 106) u120 120),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1344,(R Z7335 u24 24),Z1344,Z1344⟩,⟨Z2224,Z7774,Z2224,Z2224⟩,Z3614⟩,⟨⟨Z556,Z6810,Z556,Z556⟩,⟨Z1500,(R (R Z7455 u16 16) u80 80),Z1500,Z1500⟩,Z2478,(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,Z5116,Z87,Z87⟩,⟨(R (R Z958 u17 17) u20 20),Z6987,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1824,(R Z7573 u24 24),Z1824,Z1824⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z277,(R (R Z5517 u56 56) u120 120),Z277,Z277⟩,⟨Z1148,Z7221,Z1148,Z1148⟩,⟨Z1976,Z7706,Z1976,Z1976⟩,Z3333⟩,⟨⟨(R u1 Z408 1),(R (R Z6330 u16 16) u80 80),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,(R (R Z7402 u16 16) u80 80),Z1389,Z1389⟩,⟨(R u60 Z2252 60),Z7803,(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3649⟩,⟨⟨Z579,Z6834,Z579,Z579⟩,⟨(R u93 Z1534 93),(R (R Z7472 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2522,(R (R Z4831 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5211,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z1024 84),(R (R Z7071 u16 16) u80 80),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1846,(R Z7640 u24 24),Z1846,Z1846⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z296,(R (R Z5613 u56 56) u120 120),Z296,Z296⟩,⟨Z1200,Z7266,Z1200,Z1200⟩,⟨Z2030,Z7730,Z2030,Z2030⟩,Z3452⟩,⟨⟨Z491,(R Z6736 u24 24),Z491,Z491⟩,⟨(R u60 Z1417 60),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),(R Z7842 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3794⟩,⟨⟨(R Z612 u80 80),(R Z6855 u64 64),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7492,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2556 113),(R (R (R (R Z4885 u42 42) u56 56) u106 106) u120 120)⟩⟩,⟨⟨⟨Z172,Z5259,Z172,Z172⟩,⟨(R u84 Z1040 84),(R Z7108 u24 24),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1862,(R Z7657 u24 24),Z1862,Z1862⟩,(R u60 Z3055 60)⟩,⟨⟨(R u103 Z335 103),(R (R Z5710 u42 42) u106 106),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1287 93),(R (R Z7302 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2082 u120 120),Z7748,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3503⟩,⟨⟨Z533,(R (R (R Z6781 u16 16) u24 24) u80 80),Z533,Z533⟩,⟨(R u84 Z1453 84),(R (R Z7439 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u109 Z2364 109),Z3875⟩,⟨⟨(R Z718 u80 80),(R Z6880 u64 64),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1657 u80 80),Z7513,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2612 113),Z4979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4995 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z724,Z6911,Z724,Z724⟩,⟨(R (R Z1737 u33 33) u42 42),Z7519,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,(R u113 Z2617 113)⟩,⟨⟨Z178,(R (R Z5273 u56 56) u120 120),Z178,Z178⟩,⟨(R u93 Z1076 93),(R Z7127 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1868,(R Z7662 u24 24),Z1868,Z1868⟩,(R u60 Z3066 60)⟩,⟨⟨Z343,(R (R (R (R Z5734 u42 42) u56 56) u106 106) u120 120),Z343,Z343⟩,⟨Z1307,Z7309,Z1307,Z1307⟩,⟨Z2189,Z7756,Z2189,Z2189⟩,Z3540⟩,⟨⟨Z542,(R (R Z6786 u16 16) u80 80),Z542,Z542⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z7444 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,Z2435,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5069 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z921 84),Z6952,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 Z1798 103),Z7553,(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2779⟩,⟨⟨Z244,Z5455,Z244,Z244⟩,⟨Z1133,(R (R Z7195 u16 16) u80 80),Z1133,Z1133⟩,⟨Z1961,(R (R Z7687 u24 24) u64 64),Z1961,Z1961⟩,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨Z391,(R (R Z6174 u16 16) u80 80),Z391,Z391⟩,⟨Z1355,Z7370,Z1355,Z1355⟩,⟨Z2235,(R Z7781 u64 64),Z2235,Z2235⟩,Z3619⟩,⟨⟨Z561,(R Z6821 u24 24),Z561,Z561⟩,⟨(R u29 Z1505 29),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2486 u80 80) u111 111),(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5139,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z970 84),Z7013,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1829,(R Z7587 u64 64),Z1829,Z1829⟩,Z2893⟩,⟨⟨Z285,(R (R Z5544 u42 42) u106 106),Z285,Z285⟩,⟨Z1177,(R Z7232 u24 24),Z1177,Z1177⟩,⟨(R u103 Z2010 103),Z7713,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z3352⟩,⟨⟨(R u65 Z447 65),Z6558,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1402,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1402,Z1402⟩,⟨Z2275,Z7820,Z2275,Z2275⟩,Z3719⟩,⟨⟨(R Z590 u16 16),Z6842,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2529 49),(R (R Z4845 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5226,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1029 84),(R (R Z7076 u16 16) u80 80),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1851,(R Z7645 u24 24),Z1851,Z1851⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z303,(R (R (R (R Z5634 u42 42) u56 56) u106 106) u120 120),Z303,Z303⟩,⟨(R u84 Z1233 84),Z7278,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R Z2053 u39 39) u56 56),Z7735,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3462⟩,⟨⟨Z506,Z6756,Z506,Z506⟩,⟨(R u60 Z1426 60),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2326 109),Z3825⟩,⟨⟨(R Z617 u80 80),Z6861,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z7500 u64 64),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2578 49),(R (R Z4930 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5008 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z748 u16 16),(R (R (R Z6934 u16 16) u24 24) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1757,Z7524,Z1757,Z1757⟩,(R u84 Z2670 84)⟩,⟨⟨Z182,(R (R (R (R Z5294 u42 42) u56 56) u106 106) u120 120),Z182,Z182⟩,⟨(R Z1091 u81 81),(R Z7157 u64 64),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u109 Z1905 109),(R Z7667 u24 24),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z347,(R (R Z5757 u56 56) u120 120),Z347,Z347⟩,⟨Z1322,Z7314,Z1322,Z1322⟩,⟨Z2209,(R Z7765 u64 64),Z2209,Z2209⟩,Z3574⟩,⟨⟨Z546,(R (R Z6790 u16 16) u80 80),Z546,Z546⟩,⟨(R u93 Z1487 93),(R (R Z7448 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R Z2458 u16 16) u64 64),Z4741⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5093,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z6958 u64 64),Z926,Z926⟩,⟨(R Z1815 u97 97),Z7558,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z261,(R (R Z5469 u56 56) u120 120),Z261,Z261⟩,⟨Z1140,(R (R Z7199 u16 16) u80 80),Z1140,Z1140⟩,⟨Z1967,Z7692,Z1967,Z1967⟩,Z3317⟩,⟨⟨(R Z400 u80 80),Z6262,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1359,(R Z7382 u64 64),Z1359,Z1359⟩,⟨(R Z2240 u111 111),(R Z7795 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3635⟩,⟨⟨Z565,(R Z6825 u24 24),Z565,Z565⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z7465 u16 16) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2506 113),(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5150 u42 42) u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1016 84),(R Z7030 u64 64),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1833,(R Z7604 u64 64),Z1833,Z1833⟩,(R u113 Z2933 113)⟩,⟨⟨Z289,(R (R Z5577 u56 56) u120 120),Z289,Z289⟩,⟨Z1190,Z7248,Z1190,Z1190⟩,⟨(R u103 Z2019 103),Z7718,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3393⟩,⟨⟨Z460,(R (R Z6716 u16 16) u80 80),Z460,Z460⟩,⟨Z1408,(R (R Z7415 u16 16) u80 80),Z1408,Z1408⟩,⟨(R (R Z2291 u106 106) u124 124),Z7830,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3760⟩,⟨⟨Z599,(R Z6847 u64 64),Z599,Z599⟩,⟨(R u93 Z1581 93),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2549 113),Z4859⟩⟩,⟨⟨⟨Z159,Z5235,Z159,Z159⟩,⟨(R u84 Z1033 84),Z7084,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1855,(R Z7650 u24 24),Z1855,Z1855⟩,(R u127 Z3037 127)⟩,⟨⟨(R Z323 u39 39),Z5657,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1241,(R (R Z7293 u16 16) u80 80),Z1241,Z1241⟩,⟨(R u103 Z2061 103),(R Z7740 u64 64),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3488⟩,⟨⟨(R Z510 u106 106),(R (R Z6764 u16 16) u80 80),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u84 Z1441 84),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u62 (R u45 Z2332 45) 62),Z3860⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6866,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1637,(R Z7505 u24 24),Z1637,Z1637⟩,(R u49 Z2589 49),(R (R Z4959 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5025 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z6938 u16 16) u80 80),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z7530 u64 64),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u84 Z186 84),(R (R Z5427 u56 56) u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1113,Z7180,Z1113,Z1113⟩,⟨Z1936,(R Z7671 u24 24),Z1936,Z1936⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z360,(R (R Z5796 u42 42) u106 106),Z360,Z360⟩,⟨Z1330,(R Z7320 u24 24),Z1330,Z1330⟩,⟨Z2218,Z7770,Z2218,Z2218⟩,Z3593⟩,⟨⟨Z551,(R Z6805 u64 64),Z551,Z551⟩,⟨(R u93 Z1493 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,Z2472,Z4755⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5106,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z953,Z6982,Z953,Z953⟩,⟨Z1821,(R Z7569 u24 24),Z1821,Z1821⟩,(R (R Z2810 u39 39) u56 56)⟩,⟨⟨Z267,(R (R Z5495 u56 56) u120 120),Z267,Z267⟩,⟨Z1145,Z7204,Z1145,Z1145⟩,⟨Z1972,Z7699,Z1972,Z1972⟩,Z3321⟩,⟨⟨(R Z404 u80 80),(R (R Z6318 u16 16) u80 80),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1370,(R (R (R Z7399 u16 16) u24 24) u80 80),Z1370,Z1370⟩,⟨(R u60 Z2248 60),Z7800,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3642⟩,⟨⟨Z573,Z6830,Z573,Z573⟩,⟨(R u93 Z1529 93),(R (R Z7469 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2512 113),(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5172 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1021 84),(R (R Z7068 u16 16) u80 80),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1837,Z7624,Z1837,Z1837⟩,Z2946⟩,⟨⟨Z293,Z5602,Z293,Z293⟩,⟨Z1197,Z7259,Z1197,Z1197⟩,⟨(R (R u103 Z2027 103) u111 111),Z7724,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z3427⟩,⟨⟨(R Z483 u42 42),Z6725,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1413,(R (R Z7420 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u45 Z2298 45),(R Z7836 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3765⟩,⟨⟨Z606,Z6851,Z606,Z606⟩,⟨(R u93 Z1591 93),(R Z7489 u24 24),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2553 113),(R (R Z4869 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5243 u56 56) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1037 84),Z7092,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1859,(R Z7654 u24 24),Z1859,Z1859⟩,(R u127 Z3044 127)⟩,⟨⟨Z331,(R (R (R (R Z5689 u42 42) u56 56) u106 106) u120 120),Z331,Z331⟩,⟨(R u29 Z1255 29),(R (R Z7299 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2069,Z7745,Z2069,Z2069⟩,Z3498⟩,⟨⟨Z519,Z6774,Z519,Z519⟩,⟨(R u84 Z1447 84),(R (R Z7436 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u62 (R u45 Z2339 45) 62),Z3868⟩,⟨⟨(R Z694 u16 16),Z6875,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1654,(R Z7510 u24 24),Z1654,Z1654⟩,(R u113 Z2603 113),Z4970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5060,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1788 u33 33) u39 39),Z7547,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u62 Z2743 62)⟩,⟨⟨(R u65 Z221 65),Z5437,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,(R (R (R Z7190 u16 16) u24 24) u80 80),Z1122,Z1122⟩,⟨Z1948,(R Z7679 u24 24),Z1948,Z1948⟩,(R u127 Z3244 127)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R (R Z5843 u42 42) u56 56) u106 106) u120 120),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1345,(R Z7341 u24 24),Z1345,Z1345⟩,⟨Z2225,(R Z7775 u64 64),Z2225,Z2225⟩,Z3615⟩,⟨⟨Z557,Z6815,Z557,Z557⟩,⟨(R u29 Z1501 29),(R (R Z7456 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R Z2482 u111 111),Z4770⟩⟩,⟨⟨⟨Z88,Z5118,Z88,Z88⟩,⟨(R (R Z959 u17 17) u20 20),Z6994,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1825,(R Z7575 u24 24),Z1825,Z1825⟩,(R u103 Z2829 103)⟩,⟨⟨Z281,(R (R Z5525 u42 42) u106 106),Z281,Z281⟩,⟨Z1167,(R Z7228 u24 24),Z1167,Z1167⟩,⟨(R u103 Z2004 103),Z7707,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z3335⟩,⟨⟨(R u65 Z434 65),(R (R Z6341 u16 16) u80 80),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R (R Z7403 u16 16) u80 80),Z1390,Z1390⟩,⟨(R u60 Z2259 60),Z7805,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3651⟩,⟨⟨Z580,(R Z6838 u64 64),Z580,Z580⟩,⟨Z1553,(R (R (R Z7473 u16 16) u64 64) u80 80),Z1553,Z1553⟩,(R u49 Z2523 49),(R (R Z4834 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5213,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z1025 84),(R (R Z7072 u16 16) u80 80),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1847,(R Z7641 u24 24),Z1847,Z1847⟩,(R u60 Z2961 60)⟩,⟨⟨Z297,(R (R Z5618 u42 42) u106 106),Z297,Z297⟩,⟨(R u84 Z1228 84),Z7269,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2041,(R Z7731 u64 64),Z2041,Z2041⟩,Z3455⟩,⟨⟨Z496,Z6745,Z496,Z496⟩,⟨Z1419,(R (R (R Z7424 u16 16) u24 24) u80 80),Z1419,Z1419⟩,⟨(R u109 Z2315 109),(R Z7845 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3799⟩,⟨⟨(R Z613 u80 80),Z6856,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z7494,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2557 113),(R (R Z4914 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5261 u42 42) u106 106),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1041 84),(R Z7111 u24 24),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1864,(R Z7658 u24 24),Z1864,Z1864⟩,(R u60 Z3056 60)⟩,⟨⟨(R u103 Z336 103),Z5711,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1292 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z7749,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3505⟩,⟨⟨Z534,(R (R Z6782 u16 16) u80 80),Z534,Z534⟩,⟨(R u84 Z1456 84),(R (R Z7440 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R (R Z2381 u106 106) u126 126),Z3876⟩,⟨⟨(R Z719 u80 80),(R Z6882 u64 64),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1658 u80 80),Z7515,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2613 113),Z4980⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23827 ok23827)
