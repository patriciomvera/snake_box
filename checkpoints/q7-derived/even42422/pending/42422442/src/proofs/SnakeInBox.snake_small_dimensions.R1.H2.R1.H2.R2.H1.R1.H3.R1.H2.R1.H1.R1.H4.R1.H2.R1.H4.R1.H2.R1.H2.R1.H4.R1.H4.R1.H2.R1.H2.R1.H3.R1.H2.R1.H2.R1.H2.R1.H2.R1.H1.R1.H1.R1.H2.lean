import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s32523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 17181868148) (lf 57349)) (node (lf 8486322024707362447522) (lf 1116987273641295888) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127007083520135) (lf 8265096208204882935862) (lf 127007083520135) (lf 127007083520135)) (node (lf 15369543845) (lf 1153012773467504652) (lf 15369543845) (lf 15369543845))) (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 94568603549726) (lf 12819226791) (lf 12819226791)) (node (lf 121509793800333) (lf 1130533257969762312) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590605) (lf 134149948997646) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95668115988614) (lf 138549404860432) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015642742935) (lf 9297978760649094119464) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470204565) (lf 1044925283906158628) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 1153012775078117412) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269907) (lf 864791194952532022) (lf 1269907) (lf 1269907)) (node (lf 1135012671898681516) (lf 7822239238048180518958) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 794719) (lf 16846274670) (lf 794719) (lf 794719)) (node (lf 139104664527069) (lf 15838576696) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1335435) (lf 3457327) (lf 1335435) (lf 1335435)) (node (lf 10920940896786378424328) (lf 864791188308672528) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259970569) (lf 8265096213702441074752) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 17181016076) (lf 16040911047) (lf 16040911047))) (node (node (lf 900812293645844612) (lf 3178857) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12886311080) (lf 9150404802561591132190) (lf 12886311080) (lf 12886311080)) (node (lf 12322920488879407022094) (lf 1130534357749841932) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 131407344877742) (lf 7674737328758622568468) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14161436819) (lf 1134996726899245086) (lf 14161436819) (lf 14161436819)) (node (lf 35737953542185) (lf 9298122875837170237480) (lf 35737953542185) (lf 35737953542185)) (node (lf 122609976533143) (lf 1071947981182058534) (lf 122609976533143) (lf 122609976533143)) (node (lf 66528440377431) (lf 135250937036836) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 8191210140077751713934) (lf 918844288233209928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047702584) (lf 116559910174766) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 1130538762775740532) (lf 15101321425) (lf 15101321425)) (node (lf 3162371) (lf 114362363281476) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 1117004865827602448) (lf 11745468587) (lf 11745468587)) (node (lf 8560226109437932765320) (lf 117661435084876) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899593) (lf 90169483231246) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3020038157) (lf 3277173) (lf 3020038157) (lf 3020038157)) (node (lf 64324987412501) (lf 9298113863140357341214) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510223433) (lf 1130538755930636302) (lf 6510223433) (lf 6510223433)) (node (lf 111830139851395719213236274) (lf 7674593214670058078230) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1237015) (lf 13087604776) (lf 1237015) (lf 1237015)) (node (lf 1548467) (lf 98967589650476) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 138004682096696) (lf 2056413) (lf 2056413)) (node (lf 1112522164304265398) (lf 8707755006783841157158) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 29140078338053) (lf 14362894422) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728707) (lf 7822284277342989189172) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 936823494652919816) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 8707800060372300988486) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3457353) (lf 1543626759) (lf 1543626759)) (node (lf 15906218155) (lf 7084306415907579953182) (lf 15906218155) (lf 15906218155)) (node (lf 59928551661581) (lf 138553498501216) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 7674737325460087685134) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973579) (lf 3539325) (lf 1140973579) (lf 1140973579)) (node (lf 1098981675319574692) (lf 6715398561528040243240) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14295916691) (lf 1130534358420930582) (lf 14295916691) (lf 14295916691)) (node (lf 66528306044981) (lf 8560181045397803286550) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12282159239) (lf 1116999921649516590) (lf 12282159239) (lf 12282159239)) (node (lf 4362575925) (lf 8265060173910305767468) (lf 4362575925) (lf 4362575925)) (node (lf 794717) (lf 13288824902) (lf 794717) (lf 794717)) (node (lf 136905708437736) (lf 1153056755678101542) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 8412526040113556504708) (lf 954849988058529808) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 117659824472116) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 129751499767816) (lf 7047258181) (lf 7047258181)) (node (lf 3162391) (lf 8707908152260916215888) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 548871) (lf 3326245) (lf 1153056760912593012) (lf 548871)) (node (lf 1384489) (lf 819750793317302288) (lf 1384489) (lf 1384489)) (node (lf 1035937878814244998) (lf 123157516910646) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274567) (lf 1062926485121597452) (lf 7047274567) (lf 7047274567))) (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040583343) (lf 9150368773764572102686) (lf 16040583343) (lf 16040583343)) (node (lf 8707800064226900869260) (lf 140754333794312) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135037413930598604) (lf 1153051256509267982) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 44531361898505) (lf 548880) (lf 44531361898505) (lf 44531361898505)) (node (lf 855784546461073558) (lf 8265006128515753967656) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1098995421161226388) (lf 140748495216676) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641074869) (lf 140748494667812) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 156136825651220) (lf 12215148598) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362592287) (lf 100067235512366) (lf 4362592287) (lf 4362592287)) (node (lf 778271) (lf 2097307) (lf 778271) (lf 778271)) (node (lf 9445872513900345000124) (lf 2097208) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766217) (lf 12214255632) (lf 11342766217) (lf 11342766217)) (node (lf 114912455614661) (lf 117660629778496) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 1153055654421626892) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3342697) (lf 9597722763) (lf 9597722763)) (node (lf 7717937171) (lf 7822284265248361283614) (lf 7717937171) (lf 7717937171)) (node (lf 5436448785) (lf 140754333827084) (lf 5436448785) (lf 5436448785)) (node (lf 7449976937) (lf 1153035863748902932) (lf 7449976937) (lf 7449976937))) (node (node (lf 5704425491) (lf 13087522846) (lf 5704425491) (lf 5704425491)) (node (lf 94300641436780481776877608) (lf 6641611587432091074604) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1108007568553951382) (lf 140748629696550) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113038991888536552793096246) (lf 936839987327336486) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1843393) (lf 954875284275494988) (lf 1843393) (lf 1843393)) (node (lf 175926223011896) (lf 9298167915131978907694) (lf 175926223011896) (lf 175926223011896)) (node (lf 17248821457) (lf 639585917635510280) (lf 17248821457) (lf 17248821457)) (node (lf 3260675) (lf 1153035866970128452) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 10000375941) (lf 10000375941)) (node (lf 15772016811) (lf 1135023662652096528) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 8265105231896812109908) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 7674593210272011567118) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5167751181) (lf 3342711) (lf 5167751181) (lf 5167751181)) (node (lf 64324987297813) (lf 9298167906335885885470) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 137998641856532) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880275) (lf 8781397859094644441110) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 864785697394393132) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564851) (lf 9297978762848117375020) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 17181925432) (lf 2056415) (lf 2056415)) (node (lf 66528440295481) (lf 8560226090190170095654) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88255274414894044026257412) (lf 15033720928) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412128261) (lf 9298023803242437673012) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892547) (lf 107761266884616) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 129755660517446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3490125) (lf 4765048839) (lf 4765048839)) (node (lf 12684992653) (lf 9150341752166807830558) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082885) (lf 1130485978969063432) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501035) (lf 9076689875064563744782) (lf 8389501035) (lf 8389501035))) (node (node (lf 2080514063) (lf 94560953065488) (lf 2080514063) (lf 2080514063)) (node (lf 1098981675319459988) (lf 9297942731852075089960) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8929188018558074372242) (lf 140747891458070) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 114359276273686) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532435) (lf 864790088797028387) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 116559775957036) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 1130534361642156102) (lf 8389369933) (lf 8389369933)) (node (lf 1024123) (lf 140750642249784) (lf 1024123) (lf 1024123))) (node (node (lf 88858040197222780681601030) (lf 810740295393411088) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670170696942895236) (lf 9298276004821570879540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 1153049057083326472) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 1153052360450097232) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 1135002771930857488) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 7822320312737077985344) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 114358605185036) (lf 7986798663) (lf 7986798663))) (node (node (lf 9740205152083120300038) (lf 3473761) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745468585) (lf 7527082316872943042590) (lf 11745468585) (lf 11745468585)) (node (lf 7449747527) (lf 738675560435449868) (lf 7449747527) (lf 7449747527)) (node (lf 9298226494919463764140) (lf 90169885884436) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1225023080250851336) (lf 783715955963707422) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1107989974220062870) (lf 9298059825442386935848) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426780905495) (lf 1130511269750145062) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 108862657576996) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1288063580368977934) (lf 954868685058244672) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575607) (lf 105564793733166) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 1130537662458789992) (lf 1843297) (lf 1843297)) (node (lf 141304224751809) (lf 1071986461069115448) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483101701) (lf 3211577) (lf 2483101701) (lf 2483101701)) (node (lf 15637749925) (lf 1116998268757737488) (lf 15637749925) (lf 15637749925)) (node (lf 114912455614601) (lf 136352327729216) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032777) (lf 7231799294908138962958) (lf 8121032777) (lf 8121032777))) (node (node (lf 13624270987) (lf 3408241) (lf 13624270987) (lf 13624270987)) (node (lf 12282388627) (lf 109961766567966) (lf 12282388627) (lf 12282388627)) (node (lf 794705) (lf 85221681070094) (lf 794705) (lf 794705)) (node (lf 202317522370664) (lf 134150351650836) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 10182981059645083369476) (lf 810740302842593320) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516157) (lf 9150368781461153497132) (lf 516157) (lf 516157)) (node (lf 761931) (lf 108862053597240) (lf 761931) (lf 761931)) (node (lf 136905775440055) (lf 107763280150566) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 352291) (lf 1135019269370642508) (lf 352291) (lf 352291)) (node (lf 1597507) (lf 138550143057966) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 6124994647185017716744) (lf 827427) (lf 827427)) (node (lf 3326211) (lf 135253084520516) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 15033171984) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 123159530176596) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129196200) (lf 8781397854696597929998) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 94567463469188) (lf 3187075) (lf 94567463469188) (lf 94567463469188)) (node (lf 99517816152213) (lf 138549069316126) (lf 99517816152213) (lf 99517816152213)) (node (lf 15034097868) (lf 140747891441684) (lf 15034097868) (lf 15034097868)) (node (lf 2007157) (lf 140747555143702) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044238822162438) (lf 1008900885470511148) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1466539) (lf 7896071249239915102252) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 13154607172) (lf 1728667) (lf 1728667)) (node (lf 1693419988264484920) (lf 129753513033766) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 99517145063557) (lf 16644333688) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115943859833552900) (lf 109963242962996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925283) (lf 1153030365385375752) (lf 1925283) (lf 1925283)) (node (lf 3375377) (lf 1153052359779008582) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 13355786375) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 7084324430306089467934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 85221278416904) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 8707800029585975410702) (lf 8389501005) (lf 8389501005))) (node (node (lf 2080497671) (lf 105564055535632) (lf 2080497671) (lf 2080497671)) (node (lf 31339772698647) (lf 7379508369780556333096) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 90170355810340) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 130851950936086) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 118209782145159) (lf 954870335466537012) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107757) (lf 123156845821996) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 16846028880) (lf 15101305037) (lf 15101305037)) (node (lf 2056427) (lf 13959299128) (lf 2056427) (lf 2056427))) (node (node (lf 100617059377319) (lf 1134999473395925008) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630687899719) (lf 8265006136212335362102) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443580645) (lf 1153055654153191432) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 134155988795496) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3375405) (lf 1204359) (lf 1204359)) (node (lf 57728185999397) (lf 954862082686615568) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 7896125303430559924288) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577798375) (lf 1153035863212032012) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261111943) (lf 3162467) (lf 110512261111943) (lf 110512261111943)) (node (lf 105564794618024) (lf 9297969747952281223198) (lf 105564794618024) (lf 105564794618024)) (node (lf 7449665551) (lf 10403020812) (lf 7449665551) (lf 7449665551)) (node (lf 909415) (lf 882786895388934164) (lf 909415) (lf 909415))) (node (node (lf 12013707411) (lf 918841536971112478) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 9298077839840896450600) (lf 66524279136309) (lf 66524279136309)) (node (lf 135804116164807) (lf 16845684774) (lf 135804116164807) (lf 135804116164807)) (node (lf 9150688575524852891828) (lf 127554355527716) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671546511) (lf 12885426211) (lf 10671546511) (lf 10671546511)) (node (lf 12819226783) (lf 112161863598126) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 1130534364192292972) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157563659344150720) (lf 140753863868472) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4630618117) (lf 3473723) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 954873077803057168) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 138551887888456) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751456828358694338600) (lf 8559964868217642598414) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1140957195) (lf 3539313) (lf 1140957195) (lf 1140957195)) (node (lf 1482805) (lf 9150503881753393463326) (lf 1482805) (lf 1482805)) (node (lf 44535388905489) (lf 10403037198) (lf 44535388905489) (lf 44535388905489)) (node (lf 1990771) (lf 90170020102166) (lf 1990771) (lf 1990771))) (node (node (lf 12147925125) (lf 918841537642201128) (lf 12147925125) (lf 12147925125)) (node (lf 1007679) (lf 7379508371979579588652) (lf 1007679) (lf 1007679)) (node (lf 12765696389844770111562) (lf 127553751547960) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 1117028513516142806) (lf 1153029267886997542) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1400995) (lf 1117009266760155220) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 9297978767246163886132) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 7305658325498614562824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3482023) (lf 1153051260133146692) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 6346436652957855711262) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 42336231399437) (lf 136353804124246) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 140747018272782) (lf 16040960235) (lf 16040960235))) (node (node (lf 918828891447050372) (lf 3416479) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702859460773) (lf 8264916056523206393896) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839167571) (lf 1130512368188047382) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415253) (lf 8707745990788493377558) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14429642899) (lf 11544059948) (lf 14429642899) (lf 14429642899)) (node (lf 2056363) (lf 105564659515436) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 1130534361507938372) (lf 1810525) (lf 1810525)) (node (lf 141303956300009) (lf 1153049059096592422) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6641602578041397330052) (lf 783713199668314128) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377215173) (lf 112162266251316) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 8781587002582412951560) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3358995) (lf 130855843250256) (lf 3358995) (lf 3358995)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 11208417415) (lf 11208417415)) (node (lf 11142328842320922066958) (lf 7895981169550786134046) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 114912724033677) (lf 10402988040) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016824868412175078228012) (lf 1153035863346249742) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 783713206178758790) (lf 123156241842192) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407855638) (lf 98967321215016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 117112149942421) (lf 891802896575283236) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641320629) (lf 1153055655092715542) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237129) (lf 1135006073083625524) (lf 1237129) (lf 1237129)) (node (lf 16980123837) (lf 9297969756748374245422) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 16846225512) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 1098992666072973368) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005875314855) (lf 819749693805658128) (lf 127005875314855) (lf 127005875314855)) (node (lf 6912794631) (lf 7822338321638029361206) (lf 6912794631) (lf 6912794631)) (node (lf 15906676933) (lf 82472767504396) (lf 15906676933) (lf 15906676933)) (node (lf 3440927) (lf 135255768875116) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 17181884534) (lf 155653)) (node (lf 8486285992611741450374) (lf 1135001672419213328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044231) (lf 116560447045686) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892455) (lf 882782497342423052) (lf 1892455) (lf 1892455))) (node (node (lf 22541129293831) (lf 3440987) (lf 22541129293831) (lf 22541129293831)) (node (lf 11745419407) (lf 6715398556030482104350) (lf 11745419407) (lf 11745419407)) (node (lf 130305886822541) (lf 1130534357481406472) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 135249460641806) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 783713206178758790) (lf 138551552344080) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135802505322663) (lf 100066832859176) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098999269653364932) (lf 1071946881670430756) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028021) (lf 882795691481956388) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269899) (lf 954870335600754742) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 8264961095818015064110) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 16846323828) (lf 6510338079) (lf 6510338079)) (node (lf 139104664527037) (lf 15972810808) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597579) (lf 3506479) (lf 1597579) (lf 1597579)) (node (lf 11342766245) (lf 954863182198259728) (lf 11342766245) (lf 11342766245)) (node (lf 57729796874249) (lf 9150539929242110165056) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1153049057351761932) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3211625) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 9297978755151535980574) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1130537656284774412) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 108861583835156) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7748434236364146507923) (lf 10603487262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 9298167911833444024360) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804116066455) (lf 1130534359494672422) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440377399) (lf 17181212708) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1581215) (lf 954873085252239432) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702584) (lf 8265105211006091182126) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821471) (lf 140753864188020) (lf 17248821471) (lf 17248821471)) (node (lf 3187075) (lf 8560226106682844512324) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 11611234443) (lf 1135019264605519888) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 123158993305676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899561) (lf 747675607227482126) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5167521805) (lf 3309941) (lf 5167521805) (lf 5167521805)) (node (lf 31339638464533) (lf 116558836432926) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750363153) (lf 140747891392526) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 91269531746326) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 783720896249823267) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548459) (lf 7084369473998944649260) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 138005084799032) (lf 1810587) (lf 1810587)) (node (lf 2039929) (lf 8781541983078813581350) (lf 2039929) (lf 2039929))) (node (node (lf 55528894341157) (lf 1117015865977405536) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 7896071253637961613364) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 9127264264) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 9002947965552190685254) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3375437) (lf 2617368583) (lf 2617368583)) (node (lf 12684992677) (lf 7379454321087469649950) (lf 12684992677) (lf 12684992677)) (node (lf 100344827939109294114947140) (lf 698134917183275016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 108861181181966) (lf 15772246187) (lf 15772246187))) (node (node (lf 17043571204103) (lf 3383707) (lf 17043571204103) (lf 17043571204103)) (node (lf 1098981675319574676) (lf 7379481348182792060968) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16309215443) (lf 1130537656955863062) (lf 16309215443) (lf 16309215443)) (node (lf 66528305913909) (lf 8707754997987748134934) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642887) (lf 11678277678) (lf 14429642887) (lf 14429642887)) (node (lf 4362575917) (lf 9150503889449974857772) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 16845946950) (lf 6241820749) (lf 6241820749)) (node (lf 140754200477928) (lf 936856480001851448) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1368103) (lf 1116979577059786768) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 9150593965840568942644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258149) (lf 135249057988616) (lf 7047258149) (lf 7047258149)) (node (lf 3211543) (lf 1153049061915164752) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 918829986595848208) (lf 31338833174565) (lf 31338833174565)) (node (lf 8486466154191170060422) (lf 136351656640566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274535) (lf 140746884055052) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740061023700435124228) (lf 3375457) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452239) (lf 9297942726354516951070) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898132620) (lf 698136016963354636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135037413930598572) (lf 1153052356020912142) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44531361882121) (lf 1597456) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220161190) (lf 105564391079976) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9003002017000365523092) (lf 140754334023716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664461525) (lf 107763145932836) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 156136825651212) (lf 13087719478) (lf 156136825651212) (lf 156136825651212)) (node (lf 4228309039) (lf 7527136368864564609070) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 2097403) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513899808129212) (lf 1062977062656868408) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 900825483422728208) (lf 15637749927) (lf 15637749927)) (node (lf 128106595147973) (lf 9298167925027583557696) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 81373390077966) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3195245) (lf 11476770955) (lf 11476770955)) (node (lf 12282405043) (lf 9150449838557864919070) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 738675560569667598) (lf 6510223433) (lf 6510223433)) (node (lf 7449976913) (lf 127553281785876) (lf 7449976913) (lf 7449976913))) (node (node (lf 3556941829) (lf 774711505823563816) (lf 3556941829) (lf 3556941829)) (node (lf 11511308765289750364200) (lf 6715398563727063498796) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1108003719927611542) (lf 140754334040102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775538391) (lf 11140530214) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 15033958558) (lf 1008918477656555596) (lf 15033958558) (lf 15033958558)) (node (lf 1581247) (lf 123156980039726) (lf 1581247) (lf 1581247)) (node (lf 1153045214564942032) (lf 8707502788712033533960) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3285391) (lf 127556503011396) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 15771984011) (lf 14227767312) (lf 15771984011) (lf 15771984011)) (node (lf 630859) (lf 117661971955796) (lf 630859) (lf 630859)) (node (lf 1117020816129425576) (lf 91268994875406) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 93089501971846011145191444) (lf 123155906297886) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 123159329734856) (lf 16845537300) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880243) (lf 1153012774138593302) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832446984199) (lf 900827139401121836) (lf 47832446984199) (lf 47832446984199)) (node (lf 1564843) (lf 100067101294636) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1130512371275055172) (lf 1826971) (lf 1826971)) (node (lf 66528306077753) (lf 8707800042780114944038) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99517413531813) (lf 15033172035) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 105565196386356) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892515) (lf 8707745983091911983112) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 130855172161606) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3539277) (lf 9597689991) (lf 9597689991)) (node (lf 15906349229) (lf 92369580261406) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323595) (lf 738675560167014408) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742765) (lf 1153030365788028942) (lf 7315742765) (lf 7315742765))) (node (node (lf 3154255887) (lf 107213926793232) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 95668786282536) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 140754333909014) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389300) (lf 1153035863883120662) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 118209782145171) (lf 864790095440904244) (lf 118209782145171) (lf 118209782145171)) (node (lf 499765) (lf 117659287601196) (lf 499765) (lf 499765)) (node (lf 761933) (lf 1130538759688732742) (lf 761933) (lf 761933)) (node (lf 1007731) (lf 13288128568) (lf 1007731) (lf 1007731))) (node (node (lf 88859811084653856798556166) (lf 819747494782369808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172895966150788) (lf 136351522422836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 8781713103371979554824) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 1153056758496673872) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 11677319184) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 9298059838636526469184) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 8707800028486463782924) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205152083120300036) (lf 3490145) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12953444525) (lf 7822230222052832739358) (lf 12953444525) (lf 12953444525)) (node (lf 5436399631) (lf 137998104985612) (lf 5436399631) (lf 5436399631)) (node (lf 1135037413527748780) (lf 8707601874500905631764) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1225023080250834952) (lf 810737553727979550) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653868811560468630) (lf 109962437656616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104422856248672326) (lf 891803996086911014) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298276040563618513108) (lf 8781541981979301953572) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1288081172555022350) (lf 954870336271843392) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 12953575599) (lf 9150485876150976970798) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 1130538761970434152) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224555201) (lf 140753326932024) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630585349) (lf 3277113) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 1135012667535654928) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 138551351017536) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032745) (lf 7305586271203111387150) (lf 8121032745) (lf 8121032745))) (node (node (lf 13624500363) (lf 3457393) (lf 13624500363) (lf 13624500363)) (node (lf 16308953267) (lf 7822338308443889827870) (lf 16308953267) (lf 16308953267)) (node (lf 6510223377) (lf 882790748645785614) (lf 6510223377) (lf 6510223377)) (node (lf 202317522370640) (lf 17181081620) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 12147925139) (lf 819747502097350696) (lf 12147925139) (lf 12147925139)) (node (lf 499755) (lf 9297942734051098345516) (lf 499755) (lf 499755)) (node (lf 1007709) (lf 138001997414456) (lf 1007709) (lf 1007709)) (node (lf 136905775308983) (lf 8560172046994641551398) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 417827) (lf 13691543628) (lf 417827) (lf 417827)) (node (lf 565315) (lf 7379517383576880857140) (lf 565315) (lf 565315)) (node (lf 942183) (lf 7305586267904576503816) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 17181474884) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 13221798021) (lf 13221798021)) (node (lf 11068316684945203691532) (lf 1135043453861691408) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772246155) (lf 136353669906516) (lf 15772246155) (lf 15772246155)) (node (lf 1117020815994978472) (lf 891790796243009550) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 112159649513604) (lf 3219847) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702322573477) (lf 6641602578033813061672) (lf 134702322573477) (lf 134702322573477)) (node (lf 15034097864) (lf 140754333892628) (lf 15034097864) (lf 15034097864)) (node (lf 68727597867123) (lf 7305793441184017317910) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10256777044239291965446) (lf 1116999921515298860) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1466523) (lf 8265006130714777223212) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 16845930564) (lf 2056395) (lf 2056395)) (node (lf 1693419988130267192) (lf 130853024677926) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 125906229469349) (lf 16912769148) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747322053) (lf 8265060178308352278580) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 114358336749576) (lf 1990851) (lf 1990851)) (node (lf 3408145) (lf 1153055658313941062) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 7379472335485979164702) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 1130511267736879112) (lf 130305886871693) (lf 130305886871693)) (node (lf 8389500973) (lf 8781587005880947834894) (lf 8389500973) (lf 8389500973))) (node (node (lf 3154370575) (lf 109964249595920) (lf 3154370575) (lf 3154370575)) (node (lf 65424767508519) (lf 7527082322370501181480) (lf 65424767508519) (lf 65424767508519)) (node (lf 12544308438262509879364) (lf 137999715598372) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 112434676557187076642734132) (lf 134150485868566) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7896026205551422750854) (lf 963869287243235380) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1024061) (lf 136350985551916) (lf 1024061) (lf 1024061)) (node (lf 16980386013) (lf 1130533262801600592) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1044949469739221048) (lf 2072701) (lf 2072701))) (node (node (lf 96218610196615) (lf 11274616848) (lf 96218610196615) (lf 96218610196615)) (node (lf 47833655336967) (lf 9150449851752004452406) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638241477) (lf 639588116658765836) (lf 15638241477) (lf 15638241477)) (node (lf 3522845) (lf 135255500439656) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 1116991671687872528) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 8265060184905422045248) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 127552744914956) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342520453) (lf 3195235) (lf 11342520453) (lf 11342520453)) (node (lf 11678351528) (lf 98966650126366) (lf 11678351528) (lf 11678351528)) (node (lf 12322920488879407054918) (lf 16845471756) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 7449927727) (lf 936830091722686484) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161191059) (lf 954852741804097566) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558569) (lf 112161460944936) (lf 35737953558569) (lf 35737953558569)) (node (lf 118211661586583) (lf 1044926383417786406) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298262528114529304756) (lf 129753378816036) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14966579351) (lf 12886237248) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 8265096203806836424750) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 193520556818512) (lf 1130537662727225452) (lf 193520556818512) (lf 193520556818512)) (node (lf 141304157438144) (lf 140753998102584) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 2483200005) (lf 2483200005)) (node (lf 3154485291) (lf 1135017065582231568) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035209) (lf 8265096220299510841420) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 8781325797102559870990) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3020005387) (lf 3391859) (lf 3020005387) (lf 3020005387)) (node (lf 31339638579237) (lf 9298077834343338311710) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510223437) (lf 16845488142) (lf 6510223437) (lf 6510223437)) (node (lf 7986913395) (lf 8781388851895389683734) (lf 7986913395) (lf 7986913395))) (node (node (lf 14295408773) (lf 954870334661230632) (lf 14295408773) (lf 14295408773)) (node (lf 417835) (lf 7527082324569524437036) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 138004279394360) (lf 1827037) (lf 1827037)) (node (lf 1117028513516142774) (lf 7674737338654227218470) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1466531) (lf 1135023665269669972) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 100067638165556) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 7674593206973476683784) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 1153055658179723332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 1543577607) (lf 1543577607)) (node (lf 11068532865973856010252) (lf 6420223629252828135454) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 59928820162629) (lf 138552827412566) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 7305793436785970806798) (lf 15906726091) (lf 15906726091))) (node (node (lf 112161729912964) (lf 3441021) (lf 112161729912964) (lf 112161729912964)) (node (lf 134702859460757) (lf 9150359772062875484200) (lf 134702859460757) (lf 134702859460757)) (node (lf 7718215763) (lf 10403102742) (lf 7718215763) (lf 7718215763)) (node (lf 68727329415221) (lf 8781532967083465801750) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10671546503) (lf 13087637548) (lf 10671546503) (lf 10671546503)) (node (lf 2056347) (lf 109962706092076) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 1130538759554515012) (lf 6510321749) (lf 6510321749)) (node (lf 141303956283625) (lf 1153051258119880742) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8412526040113757855906) (lf 819741997224149008) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111478853765) (lf 8265096207105371308084) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 9076734907762302648328) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 134154378182736) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 8264916051025648255006) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960662733) (lf 16845438984) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104127639757) (lf 127552879132686) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 86871016292486) (lf 123158389325840) (lf 86871016292486) (lf 86871016292486)) (node (lf 100617327796375) (lf 7527091329569755938856) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319253) (lf 1130512369127571492) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 7231871364596804927524) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1220745) (lf 12080021539) (lf 1220745) (lf 1220745)) (node (lf 12685058221) (lf 98967723868206) (lf 12685058221) (lf 12685058221)) (node (lf 1135030266232471756) (lf 15838961772) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 141304224719085) (lf 1107999865461932088) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 100617059360903) (lf 864785690750451728) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 8265060179407863906358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 1153003977374351372) (lf 15906676901) (lf 15906676901)) (node (lf 3473695) (lf 17181802604) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155655) (lf 3260709) (lf 1153055660864077932) (lf 155655)) (node (lf 8486322021408760414342) (lf 11543085072) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575462789314) (lf 117659958689846) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449944167) (lf 936825693676175372) (lf 7449944167) (lf 7449944167))) (node (node (lf 40133315338247) (lf 3473755) (lf 40133315338247) (lf 40133315338247)) (node (lf 16040452263) (lf 7895990176750040891422) (lf 16040452263) (lf 16040452263)) (node (lf 8707854109071898132676) (lf 1130538755527983112) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 17181032462) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9346855575561) (lf 286736) (lf 9346855575561) (lf 9346855575561)) (node (lf 135802505322647) (lf 7379562412976084877352) (lf 135802505322647) (lf 135802505322647)) (node (lf 990909030104334484) (lf 1130537657895387172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641205973) (lf 11006312484) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 156134677839884) (lf 1008913531129298998) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592311) (lf 9150404811357684154414) (lf 4362592311) (lf 4362592311)) (node (lf 778327) (lf 16510050422) (lf 778327) (lf 778327)) (node (lf 9445872513900345131228) (lf 16375513144) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3522863) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 1116992771199516688) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101532530700077023300) (lf 9298113881832055013440) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577781959) (lf 1153051256375050252) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 3260777) (lf 1006739467) (lf 1006739467)) (node (lf 3691421747) (lf 100066161770526) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 1130538755796418572) (lf 6510223437) (lf 6510223437)) (node (lf 16040935598) (lf 114359142055956) (lf 16040935598) (lf 16040935598))) (node (node (lf 1220629) (lf 10940039198) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 123156577386536) (lf 66524279119913) (lf 66524279119913)) (node (lf 1108007568553951430) (lf 1130537658029604902) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 66528440148023) (lf 1153049058962374692) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1843359) (lf 1008916280780783688) (lf 1843359) (lf 1843359)) (node (lf 175926223028284) (lf 117659421818926) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305041) (lf 630578718380752904) (lf 15101305041) (lf 15101305041)) (node (lf 3195139) (lf 8707800059272789360708) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 11074084997) (lf 11074084997)) (node (lf 15772000427) (lf 13690830864) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747592) (lf 136353133035596) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 128108474212521) (lf 7231871352502177021966) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42334217707533) (lf 3342709) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864357) (lf 117658348077086) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436416017) (lf 140754333843470) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 8560036930209727168534) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238650327047) (lf 783720904101576748) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548443) (lf 8264961094718503436332) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 138005219033144) (lf 1827027) (lf 1827027)) (node (lf 66528440393833) (lf 1153030367398641702) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274378863047984037892) (lf 1135030262339436640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 8265006135112823734324) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 140746615619592) (lf 1925351) (lf 1925351)) (node (lf 3260681) (lf 1153035867104346182) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617434119) (lf 3391821) (lf 2617434119) (lf 2617434119)) (node (lf 11611185293) (lf 7527028273677414498334) (lf 11611185293) (lf 11611185293)) (node (lf 100344237589254090412032012) (lf 1130480481410842632) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 8560181040999756775438) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973575) (lf 116561319460899) (lf 1140973575) (lf 1140973575)) (node (lf 1098977826827436180) (lf 8264925063722461151272) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430134419) (lf 1107970730551590934) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300565) (lf 8781541974282720559126) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 14429905047) (lf 13087653934) (lf 14429905047) (lf 14429905047)) (node (lf 532541) (lf 112161729380396) (lf 532541) (lf 532541)) (node (lf 8389369941) (lf 1130531063107223622) (lf 8389369941) (lf 8389369941)) (node (lf 140754200461544) (lf 13153894456) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 30239724216359) (lf 1134993975837704208) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 9298167918430513791028) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 17180983304) (lf 7315693637) (lf 7315693637)) (node (lf 3277079) (lf 9003074071839315427408) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 954858784151683088) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575395639430) (lf 138550679928886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 107761535320076) (lf 7449927751) (lf 7449927751))) (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403384938639) (lf 95668115193886) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 698139315498287116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1067481769849749676) (lf 82473304375316) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10035389073414974177288) (lf 756694358199435294) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1107989974220161174) (lf 7527172394363048755240) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1098999269653250196) (lf 91269867438118) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664461493) (lf 8707745998485074772004) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1279072875734794252) (lf 900825489529700416) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4228309023) (lf 7822284274044454305838) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 1130533264412213352) (lf 15101321375) (lf 15101321375)) (node (lf 9335178535360133824700) (lf 1071984262045827128) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3424567) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 918839882200645648) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 123158187999296) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 6051207674188580175886) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3285391) (lf 13624254603) (lf 13624254603)) (node (lf 12148170899) (lf 9298023791147809767454) (lf 12148170899) (lf 12148170899)) (node (lf 663625) (lf 747682759824424974) (lf 663625) (lf 663625)) (node (lf 7449944145) (lf 129752305074196) (lf 7449944145) (lf 7449944145))) (node (node (lf 5704425477) (lf 783718705078321192) (lf 5704425477) (lf 5704425477)) (node (lf 11511308769138242404392) (lf 7822203208151649861676) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1108007568553853078) (lf 107762541953080) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775538359) (lf 140748628885542) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 303139) (lf 1008918479804039244) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 9298276001523035996206) (lf 1581245) (lf 1581245)) (node (lf 843877) (lf 9076437670186895654920) (lf 843877) (lf 843877)) (node (lf 3293443) (lf 129755526299716) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 14362001424) (lf 1417261) (lf 1417261)) (node (lf 876619) (lf 9150593983432754987092) (lf 876619) (lf 876619)) (node (lf 1049465172316979368) (lf 8560036925811680657422) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835723) (lf 3449251) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 9298275992726942973982) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159329734856) (lf 1130537656821645332) (lf 123159329734856) (lf 123159329734856)) (node (lf 16309182643) (lf 891795194289520662) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256632915856606773254) (lf 918841537910636588) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564827) (lf 7379562415175108132908) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 936856485035114564) (lf 1728715) (lf 1728715)) (node (lf 13872496543863466164280) (lf 1153035864956862502) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 95119098552453) (lf 15033983072) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681079912863791333380) (lf 7527172400960118521908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 1153029265873731592) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 134153707094086) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 6420241643651337650206) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082829) (lf 747682759421771784) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 114358739402766) (lf 8389501029) (lf 8389501029))) (node (node (lf 2080497675) (lf 98966985670672) (lf 2080497675) (lf 2080497675)) (node (lf 31339772796967) (lf 6715425583125804515368) (lf 31339772796967) (lf 31339772796967)) (node (lf 46734814781461) (lf 747687708499165220) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582258228) (lf 127553416003606) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 100615985488007) (lf 918833290969448500) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107765) (lf 9150593961442522431532) (lf 8389107765) (lf 8389107765)) (node (lf 1024093) (lf 140750777180230) (lf 1024093) (lf 1024093)) (node (lf 2072827) (lf 1107994367903711288) (lf 2072827) (lf 2072827))) (node (node (lf 88859811120682653817520134) (lf 864783491727163408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630279) (lf 138550545711156) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 1153051256106614792) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 129757942218856) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 819754091852234768) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 109964048269376) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 9002947933666353479692) (lf 6912794663) (lf 6912794663))) (node (node (lf 11342520455) (lf 3514795) (lf 11342520455) (lf 11342520455)) (node (lf 12953444521) (lf 8264952079822667284510) (lf 12953444521) (lf 12953444521)) (node (lf 7449747471) (lf 1130512367516958732) (lf 7449747471) (lf 7449747471)) (node (lf 1957999) (lf 1153011674492731412) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 819744752982736926) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558581) (lf 7822338313941447966760) (lf 35737953558581) (lf 35737953558581)) (node (lf 12617996332616565440534) (lf 1130512369261789222) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298276040563618513076) (lf 1153030367264423972) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1288081174635470870) (lf 1116998271643877440) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12819292335) (lf 109962840309806) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457348688) (lf 140753058881640) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304157634784) (lf 1108016358136594488) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 15637749897) (lf 12885426192) (lf 15637749897) (lf 15637749897)) (node (lf 128107132035269) (lf 112163608428616) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 7674521152677973508110) (lf 7047028777) (lf 7047028777))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 7896125284738862252062) (lf 16308920467) (lf 16308920467)) (node (lf 663569) (lf 1130512367651176462) (lf 663569) (lf 663569)) (node (lf 202317522337872) (lf 1153055654958497812) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 14295408787) (lf 864783498371137576) (lf 14295408787) (lf 14295408787)) (node (lf 1007677) (lf 95669054717996) (lf 1007677) (lf 1007677)) (node (lf 778315) (lf 1269816) (lf 778315) (lf 778315)) (node (lf 135805995245751) (lf 8707745999584586399782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351843) (lf 13691805772) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 7527091336166825705524) (lf 581699) (lf 581699)) (node (lf 843811) (lf 90169080578056) (lf 843811) (lf 843811)) (node (lf 3416479) (lf 8707908145663846449220) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11068532865973856059428) (lf 16643981328) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1053954476615417994) (lf 138552693194836) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925227) (lf 936826793187803150) (lf 1925227) (lf 1925227))) (node (node (lf 918828891447050372) (lf 3375485) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573461) (lf 7379472340983537303592) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159329734856) (lf 1130494776001740822) (lf 123159329734856) (lf 123159329734856)) (node (lf 66528306159701) (lf 107762206408726) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671546515) (lf 1135014320024813612) (lf 10671546515) (lf 10671546515)) (node (lf 2056371) (lf 9150449846254446313516) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 1130531062973005892) (lf 1663131) (lf 1663131)) (node (lf 141303956300021) (lf 135251071254566) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 99517413499013) (lf 16913031292) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840344261) (lf 9150503893848021368884) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 8560226073697495678984) (lf 1990819) (lf 1990819)) (node (lf 3457297) (lf 127557308317776) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 7527046288075924013086) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301381) (lf 1130512367248523272) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 9002947934765865107470) (lf 7315497005) (lf 7315497005))) (node (node (lf 96217938911371) (lf 112163272884240) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 8264952085320225423400) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879316) (lf 882795697320525860) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 139104933028083) (lf 135249997512726) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237141) (lf 1008913530995081268) (lf 1237141) (lf 1237141)) (node (lf 12953559221) (lf 138550008840236) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 140754334384208) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675216444) (lf 1062963868517138488) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 127005338443943) (lf 783720896249823248) (lf 127005338443943) (lf 127005338443943)) (node (lf 6912925767) (lf 105565330604086) (lf 6912925767) (lf 6912925767)) (node (lf 15638241445) (lf 7674485122781442850828) (lf 15638241445) (lf 15638241445)) (node (lf 3359007) (lf 17181769832) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3457325) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 1135006070465789968) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 112163071557696) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 129751768203276) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490004101) (lf 3309923) (lf 13490004101) (lf 13490004101)) (node (lf 12886327468) (lf 7084369466302363254814) (lf 12886327468) (lf 12886327468)) (node (lf 12322848423588385046542) (lf 1130531059214909452) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 909359) (lf 9932570644) (lf 909359) (lf 909359))) (node (node (lf 12013723795) (lf 963859941058854942) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 9298113868637915480104) (lf 66524816023607) (lf 66524816023607)) (node (lf 135804116164759) (lf 1130531060959739942) (lf 135804116164759) (lf 135804116164759)) (node (lf 9298276040562678857908) (lf 130852890460196) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12819095695) (lf 12885450816) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 9150539919346505515054) (lf 1581121) (lf 1581121)) (node (lf 193520556802128) (lf 140754334613612) (lf 193520556802128) (lf 193520556802128)) (node (lf 141303889002688) (lf 108864805060676) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 3020251147) (lf 13422362640) (lf 3020251147) (lf 3020251147)) (node (lf 1044949476249747652) (lf 116561923440716) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915945) (lf 1153003977508569102) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5167489035) (lf 3506547) (lf 5167489035) (lf 5167489035)) (node (lf 31339638579221) (lf 112160789856286) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395921) (lf 1130531059349127182) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679251) (lf 7231871356900223533078) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295670933) (lf 1008913530189774888) (lf 14295670933) (lf 14295670933)) (node (lf 11585104751533025017898) (lf 8264952087519248678956) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810643) (lf 138004547862584) (lf 1810643) (lf 1810643)) (node (lf 1117028513516011702) (lf 108862791794726) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1351717) (lf 14228414548) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 7379562419573154644020) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 1153056757691367492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 2617319431) (lf 2617319431)) (node (lf 11611234469) (lf 6641584558137745408030) (lf 11611234469) (lf 11611234469)) (node (lf 44535388872717) (lf 9298276029010826690656) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 107761669537806) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3473789) (lf 1171471) (lf 1171471)) (node (lf 134702322458773) (lf 9297933724652820332584) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 16845553686) (lf 14430150867) (lf 14430150867)) (node (lf 68727597867093) (lf 7674737329858134196246) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282224791) (lf 864786796906020910) (lf 12282224791) (lf 12282224791)) (node (lf 9224227824150015983770) (lf 7822338316140471222316) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 140750642962500) (lf 6510321741) (lf 6510321741)) (node (lf 1153058410315284712) (lf 1153052357631524902) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8412490009117514285188) (lf 864777994168942608) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907571875973) (lf 116560312827956) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726437) (lf 1153035862943596552) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 135253889826896) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 9150359766565317345310) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323533) (lf 1044920334828765192) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 129751902421006) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95667109314694) (lf 136352529055760) (lf 95667109314694) (lf 95667109314694)) (node (lf 135801968418983) (lf 8264961092519480180776) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 11007123492) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664576181) (lf 7305658340891777351716) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10067542152) (lf 12080930868) (lf 10067542152) (lf 10067542152)) (node (lf 16980091061) (lf 7379517380278345973806) (lf 16980091061) (lf 16980091061)) (node (lf 1826911) (lf 16846258284) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 140751447654456) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 127005875364007) (lf 900814488306286608) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 9150503894947532996662) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 8707601870102859120652) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 17181818990) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286727) (lf 3309861) (lf 1153056760509939822) (lf 286727)) (node (lf 8486322024707295297670) (lf 810743593928343568) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 9298167919530025418806) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986815079) (lf 9395699724) (lf 7986815079) (lf 7986815079))) (node (node (lf 40133315338245) (lf 3539291) (lf 40133315338245) (lf 40133315338245)) (node (lf 12819226767) (lf 8264925058224903012382) (lf 12819226767) (lf 12819226767)) (node (lf 8117504253868195217548) (lf 140747891343368) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 1153049057485979662) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898509) (lf 1335312) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968320663) (lf 7527136365566029725736) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653364884) (lf 140748495478820) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641205941) (lf 1044925280483213348) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 156136825323532) (lf 12214255651) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362592303) (lf 9297978763947629002798) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 16846340214) (lf 6376054815) (lf 6376054815)) (node (lf 9445872513900345131196) (lf 16509747256) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3391797) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 1135007169977434128) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101532530700077006856) (lf 116561118134336) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16577781927) (lf 1153052355886694412) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3309929) (lf 2885787659) (lf 2885787659)) (node (lf 7717969971) (lf 7527136360068471586846) (lf 7717969971) (lf 7717969971)) (node (lf 663629) (lf 140747891376140) (lf 663629) (lf 663629)) (node (lf 16040902830) (lf 9002947938064399990804) (lf 16040902830) (lf 16040902830))) (node (node (lf 3556941843) (lf 10603749406) (lf 3556941843) (lf 3556941843)) (node (lf 66524816023593) (lf 138549740404776) (lf 66524816023593) (lf 66524816023593)) (node (lf 999917328870719638) (lf 1130538757541249062) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 65427854778423) (lf 1153051257985663012) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 15101075615) (lf 13423370312) (lf 15101075615) (lf 15101075615)) (node (lf 175926223028280) (lf 9150593962542034059310) (lf 175926223028280) (lf 175926223028280)) (node (lf 17248821469) (lf 76974940848136) (lf 17248821469) (lf 17248821469)) (node (lf 3219847) (lf 8781587035567761784900) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 13221568645) (lf 13221568645)) (node (lf 11745452171) (lf 1117009263874179088) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249731208) (lf 138552156323916) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835670185) (lf 7305658328797149446158) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3020005381) (lf 3252619) (lf 3020005381) (lf 3020005381)) (node (lf 64325255864341) (lf 9150593953745941037086) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223377) (lf 1130493676355878932) (lf 6510223377) (lf 6510223377)) (node (lf 16443662515) (lf 8707610882799672016918) (lf 16443662515) (lf 16443662515))) (node (node (lf 47830836371463) (lf 810742501865848876) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056381) (lf 9150404810258172526636) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 17181139000) (lf 1827019) (lf 1827019)) (node (lf 66528440393785) (lf 114360350015526) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88255274414891845003001860) (lf 15033172003) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 9150449850652492824628) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990887) (lf 7674728314962298044424) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3457357) (lf 4764917767) (lf 4764917767)) (node (lf 15906218149) (lf 8264898036627138740254) (lf 15906218149) (lf 15906218149)) (node (lf 100344827939109294114947084) (lf 698136016694919176) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 8707754993589701623822) (lf 1941613) (lf 1941613))) (node (node (lf 25840603766799) (lf 107213658325008) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857884217955877012) (lf 9150368779262130241576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 1130538756467507222) (lf 16309182611) (lf 16309182611)) (node (lf 68727329300533) (lf 9076689879462610255894) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 100615985488019) (lf 819754099167117364) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 8265096202707324796972) (lf 8389140541) (lf 8389140541)) (node (lf 761941) (lf 1130533262130511942) (lf 761941) (lf 761941)) (node (lf 2056315) (lf 1062957271447273528) (lf 2056315) (lf 2056315))) (node (node (lf 56628003266567) (lf 10603446288) (lf 56628003266567) (lf 56628003266567)) (node (lf 8412634141899923931268) (lf 123157382692916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 8707908112678497615880) (lf 7315693605) (lf 7315693605)) (node (lf 3293463) (lf 1153051260938453072) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 1116988373152940048) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 7527172407557188288576) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 108861046964236) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205152082650513412) (lf 3440993) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781505959233624260750) (lf 7084360459103108497438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 1130484879725854732) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135037413930401964) (lf 7231862348601457147924) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1225023080250851340) (lf 878294296917508126) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1107986125593821334) (lf 7822320299542938452008) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1761367) (lf 137999849816102) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 1153029267752779812) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 918839888039215168) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 8265006131814288850990) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 1130534363923857512) (lf 14967038111) (lf 14967038111)) (node (lf 141304224751841) (lf 140753058463800) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1409359877) (lf 3178809) (lf 1409359877) (lf 1409359877)) (node (lf 11342749833) (lf 954868679756480528) (lf 11342749833) (lf 11342749833)) (node (lf 128107132035271) (lf 9298276011418640646208) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032807) (lf 675618013189423118) (lf 8121032807) (lf 8121032807))) (node (node (lf 11476787339) (lf 3375473) (lf 11476787339) (lf 11476787339)) (node (lf 16308936883) (lf 105563719991326) (lf 16308936883) (lf 16308936883)) (node (lf 5436416017) (lf 1130494775464869902) (lf 5436416017) (lf 5436416017)) (node (lf 7315726417) (lf 130851816718356) (lf 7315726417) (lf 7315726417))) (node (node (lf 5704687637) (lf 878297596123529256) (lf 5704687637) (lf 5704687637)) (node (lf 11511308769138242388008) (lf 8264925065921484406828) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 778333) (lf 138001863180344) (lf 778333) (lf 778333)) (node (lf 136905775440087) (lf 7305793449980110340134) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 319523) (lf 1117004870861127756) (lf 319523) (lf 319523)) (node (lf 2105537) (lf 136351119769646) (lf 2105537) (lf 2105537)) (node (lf 942181) (lf 1152999579059339272) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 130855037943876) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964941) (lf 1135030259721961488) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 9298167936022699835476) (lf 15772262603) (lf 15772262603)) (node (lf 9150634525732254580904) (lf 8707610878401625505806) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 112711552835717) (lf 3539321) (lf 112711552835717) (lf 112711552835717)) (node (lf 93091568025198314593337364) (lf 136350046027806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027423944) (lf 1130538756333289492) (lf 14027423944) (lf 14027423944)) (node (lf 9224480056519836713138) (lf 10066788374) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256777044239291965458) (lf 954870334929666092) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 2056383) (lf 7527136367765052981292) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 1130517868833275972) (lf 2056403) (lf 2056403)) (node (lf 1693419988264583224) (lf 127554489745446) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 125905692598437) (lf 1135043456478969976) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 9298059832039456702516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925315) (lf 108860778528776) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 17181491270) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 6641602572536254922782) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 1130494775062216712) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693613) (lf 8560226076996030562318) (lf 7315693613) (lf 7315693613))) (node (node (lf 25840603750407) (lf 107214463729680) (lf 25840603750407) (lf 25840603750407)) (node (lf 34638441930791) (lf 7084360464600666636328) (lf 34638441930791) (lf 34638441930791)) (node (lf 64327135158293) (lf 1130494776941264932) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434528969722038816768052) (lf 129752439291926) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118209782210711) (lf 954862087988478004) (lf 118209782210711) (lf 118209782210711)) (node (lf 499757) (lf 9298167914032467279916) (lf 499757) (lf 499757)) (node (lf 15101305045) (lf 13959913552) (lf 15101305045) (lf 15101305045)) (node (lf 2056435) (lf 140750776483896) (lf 2056435) (lf 2056435))) (node (node (lf 88859811120685952352403462) (lf 1116985074618007568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5839069255) (lf 7527136373262611120182) (lf 5839069255) (lf 5839069255)) (node (lf 15906709733) (lf 1153052355618258952) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 130857453863016) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 1138823) (lf 1138823)) (node (lf 31338833158153) (lf 864790088797028368) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 7822338327135587500096) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 9076734909961325903884) (lf 16040927463) (lf 16040927463))) (node (node (lf 13490004103) (lf 3539297) (lf 13490004103) (lf 13490004103)) (node (lf 12953428137) (lf 9150395795362336374814) (lf 12953428137) (lf 12953428137)) (node (lf 7449698375) (lf 936833944040112140) (lf 7449698375) (lf 7449698375)) (node (lf 909419) (lf 91269397528596) (lf 909419) (lf 909419))) (node (node (lf 10109185075051545919507) (lf 864780749256523806) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 31339772813353) (lf 8265060171711282511912) (lf 31339772813353) (lf 31339772813353)) (node (lf 12618104422856248672278) (lf 11141341222) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618382004) (lf 114360215797796) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1288081174635470862) (lf 1135012670153392192) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12819292319) (lf 9150503890549486485550) (lf 12819292319) (lf 12819292319)) (node (lf 193520556818524) (lf 140754334580840) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304157634752) (lf 140753461166136) (lf 141304157634752) (lf 141304157634752)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (node (lf 1044928033423917192) (lf 918844280247222288) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912455598217) (lf 123158724870216) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 82472901722126) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 3506545) (lf 1155085) (lf 1155085)) (node (lf 8929043885775664726162) (lf 8265060166213724373022) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 936833944174329870) (lf 5436448841) (lf 5436448841)) (node (lf 202317388120144) (lf 7305649325995941199894) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 117110136283283) (lf 918826693899681832) (lf 117110136283283) (lf 117110136283283)) (node (lf 516139) (lf 7084360466799689891884) (lf 516139) (lf 516139)) (node (lf 680011) (lf 2056248) (lf 680011) (lf 680011)) (node (lf 135805189939383) (lf 8781532975879558823974) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 8264961099116549947444) (lf 614467) (lf 614467)) (node (lf 942147) (lf 1153011673687425032) (lf 942147) (lf 942147)) (node (lf 3449251) (lf 9003074065242245660740) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 16912449552) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1679437) (lf 123159664394326) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 9529917454) (lf 7449976939) (lf 7449976939))) (node (node (lf 112161729912970) (lf 3391869) (lf 112161729912970) (lf 112161729912970)) (node (lf 103915996881045) (lf 7822194198753371848744) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 1130511268676403222) (lf 1728595) (lf 1728595)) (node (lf 66528306159669) (lf 8560172038198548529174) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12282159251) (lf 11543085091) (lf 12282159251) (lf 12282159251)) (node (lf 1400987) (lf 9298023798844391161900) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 1130533261996294212) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775554793) (lf 17181229094) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125906229502117) (lf 774706000279355408) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 9298077846437966217268) (lf 112713432342661) (lf 112713432342661)) (node (lf 1597603) (lf 8707800026287440527368) (lf 1597603) (lf 1597603)) (node (lf 3522833) (lf 129756331606096) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3539285) (lf 13355835527) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 7822194193255813709854) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130306155323589) (lf 936833943771676680) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 9076734911060837531662) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938911367) (lf 116561319460880) (lf 96217938911367) (lf 96217938911367)) (node (lf 93694038668630720082395158) (lf 9150395800859894513704) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 1130511269615927332) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641320661) (lf 17181098006) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10134659209) (lf 1116991674574110772) (lf 10134659209) (lf 10134659209)) (node (lf 12953559213) (lf 8264952088618760306734) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 15570526312) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050138345532) (lf 1071971067906097208) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100616656707719) (lf 810742494416699408) (lf 100616656707719) (lf 100616656707719)) (node (lf 5839052807) (lf 109963377180726) (lf 5839052807) (lf 5839052807)) (node (lf 16443613413) (lf 8559928838321111941132) (lf 16443613413) (lf 16443613413)) (node (lf 3408159) (lf 130857722298476) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 1204363) (lf 1204363)) (node (lf 10920724715757726105608) (lf 12080021520) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120437257) (lf 7896161332227578953792) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 135249326424076) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490266249) (lf 3342691) (lf 13490266249) (lf 13490266249)) (node (lf 12886327464) (lf 8264961087021922041886) (lf 12886327464) (lf 12886327464)) (node (lf 12322920488879407054862) (lf 1130533258238197772) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16040935654) (lf 107762072190996) (lf 16040935654) (lf 16040935654))) (node (node (lf 14161207443) (lf 1116982328389730334) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136297) (lf 116559507521576) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804653068487) (lf 1130533259983028262) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023543) (lf 134151425392676) (lf 2023543) (lf 2023543))) (node (node (lf 14966579343) (lf 13087801408) (lf 14966579343) (lf 14966579343)) (node (lf 1441187619047702584) (lf 9298113871936450363438) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345490641) (lf 140754334629998) (lf 141302345490641) (lf 141302345490641)) (node (lf 1157563659344150720) (lf 1153030369411907652) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4630814725) (lf 3375425) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 954875276826345488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 8265105227498765598796) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108608430249) (lf 7305649321597894688782) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1140957189) (lf 3195253) (lf 1140957189) (lf 1140957189)) (node (lf 29140480991253) (lf 9150539910550412492830) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436448785) (lf 1130533258372415502) (lf 5436448785) (lf 5436448785)) (node (lf 7852679219) (lf 7305658333195195957270) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087049461892) (lf 11275624488) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564861) (lf 9297969755648862617644) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 130852286480440) (lf 1810635) (lf 1810635)) (node (lf 1117028512710705334) (lf 8560181054193896308774) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 29140078370853) (lf 14228676692) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663171) (lf 7527136372163099492404) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 1153012773199069192) (lf 1990885) (lf 1990885)) (node (lf 3383707) (lf 114362497499206) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 4764803079) (lf 4764803079)) (node (lf 11611234445) (lf 6715371534432717832222) (lf 11611234445) (lf 11611234445)) (node (lf 59928820162573) (lf 136354475212896) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943819) (lf 8781532962685419290638) (lf 16040943819) (lf 16040943819))) (node (node (lf 17043571204107) (lf 3506557) (lf 17043571204107) (lf 17043571204107)) (node (lf 846776247694688404) (lf 94569274638376) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16309199059) (lf 1130531059885998102) (lf 16309199059) (lf 16309199059)) (node (lf 68727597867061) (lf 108861718052886) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429708439) (lf 954870335063883822) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 7896125292435443646508) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 140754334285892) (lf 8389402717) (lf 8389402717)) (node (lf 140754200477940) (lf 1153055656166457382) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 8412526037914533249156) (lf 918821190502694928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377247941) (lf 8265105214304626065460) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 127552476479496) (lf 7852597349) (lf 7852597349)) (node (lf 3277077) (lf 17181573200) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 9297933719155262193694) (lf 11745452199) (lf 11745452199)) (node (lf 130306960629957) (lf 1130531058946473992) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 130851414065166) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95668115988618) (lf 138546786885648) (lf 95668115988618) (lf 95668115988618)) (node (lf 135801968418967) (lf 9150404808059149271080) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510330671253) (lf 16845668388) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028069) (lf 91270471270436) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1302683) (lf 13087703092) (lf 1302683) (lf 1302683)) (node (lf 16980091053) (lf 7527091332868290822190) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 15973179502) (lf 6510338135) (lf 6510338135)) (node (lf 141304224653501) (lf 15570108472) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6715398561535624495238) (lf 954857684640038928) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118210990497927) (lf 112162400469046) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 1153011673955860492) (lf 16443547813) (lf 16443547813)) (node (lf 3522847) (lf 135256305746036) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p32523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42a41458f43077634546898e4f1e7e391426e86a91ca23d02727c3bb086a17cc72783e91ca713742ab4e3f88f627f41758083010a017c02c8057000e00040db90c1040e07fc2dd85c50c06189c30e90811cb639a473282231c7e394c2f187490c72228c3d38803038a09341288e67218b11dc34650c188f60a0c8584f3788ee1342722ce450aad39462fc847707d539162d2847509a111ee4fe82eb0216017402c805708f6423472290811c913916175908d210239146578cad08520ef452c84070b761714290851b1c9e155c2348455001e0f9a727c5a508ea133223dd0c113fa042c02e847b1e8d39362158e3c88f7017402c847b1c8a10a402e805900ae40dc52c8e4d0c4239443548e4f1e6711dc267447b877a0bac02b8199051603ec854903720de003c00f81730a42146c23d842914b216ec1f3847708ea155c6918d1d0d52347a23dcf371a223ccc2ab86a90b4a11ec79a50c18216016486090c3850639b23eec8d30fb9230e1ba81aa8f5f1ebc46150c18c5227f414190bf80b2015c52c84291cb942f685c88a2a16f10a452c50a58c02014c1f3447b88f61342772c88910a527f64fe82eb0106021402d805d00be015c85290bd1d7e06dc10381ff0c4e188c30e82231dce3b947708eb7216e3b3285ec2eb13fa429402d805d00ae423476150bb810205f2852d0a5210242c285cc8d3100542de3a48808a163017c02c8e62a14b015c846805d00b2392c840c19901fd40de2178e3d8c362962454c11906b9202630285e1000e00048408639018a22a40e287b38f66202205ac18301690a06140827f06b927f617589fd206e38f40d284d0a06f042c02e805f00b240dc8528e6105063cea852c05714b218a47a350378786042c02e808100ae111c81b8f469c7b27f4852805900b613442d48e3d00b601741418ecaa14b27f40ba84d10b5216942d084cf07860bac02e805f00b2020402b90a5088642c481b8e46a163017402f82831e89429602b805d05d642c402c8e4b07860bac041808500b2020402b90a5215f030c1118e571c5642bc72050b1a0de0a0c07d90a9003e05cc28d8d2b0aad42a605880fa93fb0f0c175810b00b6017402f80590102015c4fe90b1216606640af90a91cc242d61de8406a16738d41418ec0a15306640af90a91c9142c60d284d30786016c02e808100ae42c4761839902fe0a0c0d0858f215142c61e1805d00b2020402b819902be392c854d0a503ea08ac849844293fb03044fe4a59877a10224feca5905d6042c05b89fd215140de11590a493fb15c41e18083010a017402f80590102015c4fe8487077e114407d8e611c9206dc3148205081208ac22349fd899227f41488b0514c60d9481b49fd969a0d944fe50a994b206aa852c1b7215142661de90a494b3068c041810b2132030452c50af85860022856c2d30bfe1b1c38d4a5980b2016c0d48a58a157188434f50a9840a18743148442a143007c0b947f5a1421fd252cc29314b20a5456c81910ac2160c3df50a7893a1ee43fd47bf8f7e1fd284fc6590d3d4266041909907160e1484f4e31850638c284fc0c1213e2e42852c6290811428e3138204a1330e341c581a3151a03040d19098a143238c445509f96b242761488b0aa13704d409d8028a1330e3452c50978aea141284ac62521270ef42065091a0fe166252cc293052a2962847c3bd0c521032846c1b70c52081a463c5710992121a3e6c8c70f9921b6471886c8fbf22b43ef508b8d861c4a844c571090d421e2b9837d210b1db43c5484f91a6213a841c6290409420634c907090f3238c43c486f902e22323dcc7b910dd206e46c881a8f7f1efc4458598a0ff235c446507d8f6e21ea004c009000e00042f683cd038e41ee4298889100d41e62bc848ca0ef199c35b5075905223343f647eb911a1ed63da87eb031141ce3238762a0e3002400085e1079a18e442788d3114541be0bf818301f541b636f836d0ee941ae41488cd11b541a630c86488ca716ec39d46518ca216ec32950678b8e173434f50658b7616f434f50638f76237a830c61f0e7522ce3dc88b2a07b0dbc81e505186d64142189c31320bf0d44147505d837206ec1ae505b88a2155a82cc76d06fe1a1c3c650578c661ad2816c7692059415603580a1001e03ea829c07301f541463b4856d0dbe1dd2827c38505f141363dc87d5021d412e420881791b21faa3d1d031074108fe3d18817047d4126420882791b2209a823c3bf0782155a822c4d90a2d410606781d504e127f64fe8a73208240da821c1250da2141a820c0e914e540fe3398258a07b15b43398776a0770aac81a503981d240de2c4901ea06b09041bd835ca06715b40c4503191ae2102817c1cb053d0be615282f8a05b15b43ba502b8bfa0fa2814c8010d4f234440546a58d4a171435340ff81fe005c080484987421ef63de8848904b1ef441248998f4622642dc4821916a2082813c3930f2d207e471881ea04b1374283502383a208da46bc8d911ad408603580faa03f0e241d2901d832e406e41f901991c61fd23fec8950ff9405e1c387f186ca0e94060884703161eee3dd87f0a02b03040c59013821e40463f588d90fa52d8e8088b6301862802808c0c101922902807c4b1075316042cc43a787520cc41d3500d8ac20d940c4500b8d3a1ad22cec44f0909166e2ce852f0b35) (ReplayFast.packedGroup 6 0xef42168f328a5714ac2a2852ca13301f484c50f789ba14a287ac6c30bfa1762879d0f302a140ae1dd902a8007016c0a88003011d43ce3f2885a8c23184428883faa1e3438c02f88a70f8f023c188c8890f8d0c3e187834906213b4e0d68ed2a1df1c4c1578692a1d706bc87550ed835e08440f58f3f011d43ae305806503d910161de8404a1d306bc08a82f103da0544456c80f0fcb22b43f242e980ee1022172c2e906820b92841c07d2105439e0af858f0a511c7638e8bc906e22cda38ec36706c20d8c59f471781d203ac52d46938e3a16fc38b468f8d2616f434750e5899215c4247481d916a2072612c6df0dc63092871c6090c71438630081e0a1bf13e42ab50dd8152034286dc6c30e29436636185fd0e29435e0628e12a1ab0e5418450d38baa00a2867d0cf1fa9434625a90d09eef3dcc7bb86a91ee94346075869d1ce507167ec8fd50d523f5a01bc1ad006e09440e250cf9fb61d2c7b850cd8152035239fc76d0f311cf639e85c70e7d432e0db82078c4e081a864c0fd048602a413850c7877615bc2b883ea90770cf4425883a905b233441650c58e761ce41838526a18702a406950c18306034a85fc4df0d9d22fe46988bea16f02a407d50b38372090c01450b185e607b2857c01b0bb13ffe7ff874b1f0d1bc62f581c90de2420640288c1915a2302838c2ab06b93d0e3a38f7e9e8306dc31185d89e7f1a9c3e04a199e7e287436e8a189e7f1b7c3718a489007200c46987c29e771a9c4504f37803238fa666cd430586333243ac8cd10e93cce02383e89197185c32547b78f6e232a1e6c3b30799215e46888569e5f150c2aa84869dc706b40e24ee18c2e192276dc76f1db53b761d985e1083a0f32130c26106b93b6e36285569da70b0c2f1803b038d3b36195880b901623444174ec98e1e1e22763c44b0aba119206dc15f0b1e068206bc0d7001e036a716ce2d0b2d3aee2ba83d3090d399e1c780f3032d39861c38e669c771c2c37d85d89c730dc433b87769c5f1664716c3a513fb224c44a88468f4f1db42bb87010f191e9628b878ba0fa1fe2302c5790f1511ee3b687890f161b0c2fb85d8881b01441f244078f860cb600587a70f49040632f8454815f01ec1de85230c4a1032042c5f307c5001e203805b000e017c76f4083875e0a7a003c4070216016c0038ee880130a2c3524007880e001c02d805d1d85001e003840700b6016419680090d4a38ea004c407000e015c02c805b065a03f405880af0202067c0ce862914b210a483781b70406088c8468083010a02040be86a519c23aec0048eda865b0a0c1428e3a800f101c02d80070e863bdc1d785a90f39001e02b81b70c52398410182231d7a101c23d8083010a016c02c8007000227f471c8e2d1c5e181419649fd80ae3984080862914b210a475e840700b627f47764009803e003c02b8629077a10340d28eb705fa14641ae8557001215d42684009803e003c09f82b906fa002422b857a93fb101c041808500b6069476a860513f93ade18685290556137409f4e69885e1942730c283080e016c02c8e369c8f0b7409f44078216017402f805900ae101c7238e611cd23cea723c40700ba017c02c8eb71c8e06647a283af0b5206aa419c4f709fa155a3d5c59103550cb62f18639114622943d387ab100620cc0e2832d049a3b161ce829c9d6f101c75b90b09d7b06dc30e822b04050a66111826305313ade02b8e6983320a0c0804e3f803e03ea203ce3f021601742038f4695ff15d424544079c7e017402c84071c9520263848760880f38fc1de847b0216020c02d805d00b2020402b8199210203ec854903720de0a1c007801f0042101c4048aff081a18947958f4f0e923d5257fc1651d6e297c2ac85a50b122bf43df8192901340dc1de8237052a0a447348eb7081a3b140b9440780ae066407d8021003e003c840828b050e40dc71f83bd08f6020c042805d1d8e2bfc206840702e616ec312842906160aac0ef8f531e9e3cc44048efe95ff015c81b81990a46059457f8763075e39a475e4ec780ae066407d8021001e420414390371c7e0ef402e8081046e0a541488e691d7a05942068ec58b7618940f08ec185560c2a75ec057033203ec00f906f215205cc75bc5210a3634642ab4e698b4a06aa733c367074939162fe805304c60b640f04e3f9c7e18a47224e659ee23f543a48fdc9cb742e44184e3f9c7e042c02c805721864232728c37d06fe0782722c3bd00ae05942064e3f8c52391471f90be9c8b18a41de8057081a38fc3148083010a01640b281b700ae08140ba90ae9c7f0a0c8404e33873a06aa718c8ad106527f6838845709a111ee175810b0106021402d805d00be016402b8007000227f423d8e311dba38cc7698ebf050606dc10381ff0b76171430186270c3a088c7738ee11d6e3b342f187490c72228c3d38803038a093412890c51dc538c6175805b00ba016402b8e311d8242cc8464e3185d6016c02e80571c623af42148a590c423b247998ec700ba016c02b90370d523b12718c05b00b2015c314908d216e38c223dc10b00be11ec7df847b00ba017c02c8e3f1c8e420402e805f08f638fc4fe8e451e5d393e1dd81b500a600a2722c05d00be0164723828b1e8639142d08f371e821aa479f843509a53916175805700ba017c02c8e47033203ec00f8173001e)) (q (ReplayFast.packedGroup 6 0x1c2438383eaa37b14041f551bb8b8a1a228dcd065119546de30b91b58bde192a8cec45b1db93c767208f1d09263c5a8cdc5f10c321d5c3254f1da33a3c742198f109e3b390478e919aa367419c3a051998ae61e1278eceff1e3a39028b7c621212544ce03291329e3b4664031919d085a103c78b8f191e0a3c7417881791d713c862b785049e3b3c747854f1f8ae2121278ec5e11c723c840f687430e963c7c361916f0d5a3c7209bc137024546c62ef874b0c71450601c9140a35f17a41e751ad808e46ae2f983e6a353144479051a7845a01bc05051458c321d5c8a251a58562048a8d1c575234314142a68486a33f08a403790f0a33b39048c9919b9e2e124c78851999e0a3c648cbc2131dfd4656280902aa32701c485a519180e2413a8c7c6170c9946360bd85069e27124c24a8f12a317114405a4cfb99f233ec2ab4313872a0c4a8c4c7ad102145b62f7864ca2bf188420551478bde19228a0c45d1db9445e3b286c30ec544362fc83e6a1eb419477050f1850a43b63118202a18b1f7c005506d8c52102a827c61b081509862fb8260a07f15842cb503da08e457a80ac62721893d0e02e90ec9d93106c87846f1835a1bc2763c36f202938e6305916c91c701748a348d986e240fa469c3bb2311234630b914a90a70bcc42948cd80ba234a2d8c0650b6122f62f7910c91770eec87a4611876a184245ac0692281227e3a28f42913b1da471c48958eda3b22449c4a51d8d1de63b48778839306b40e441c7835a071a1e5c3b307950f461d983d091130c5482741ef835e07ba0f4c1af03d10fee1da83fa83d706bc0f548878ed240f2442c76920d91dd63b487748eef1da43bb484b8eaa445a3ffc84b0ffd1fce42587f28faf212c3eb4869912a224a41ec89510d11ec641e87b08f9320f43e447ad91121eb23f3c8890fcd1f3e44487ce90cf22d44334861916a218240ac8b510291f5645a87d490532334414488191b222023ecc8d90fb11ea646c87a890cb2364432483791c620da08bc8e3022d20ae471882a8f4323443d046c1917a1b02440c8bb0d8116e644f85b890ff22742dc4539910e14e241cc8850a7120de43f85388fb3220429c433d90720cf23d4c8370679045e3ec811680171ea400547a18f42002a3d6c7ad00151ec63d8800aa1f31dec2fb90f8a217188420250e180d2442a174c3bd05d142fe0da90e08bcf1dbc85f40378bce00da06dc17f01b504061df81008c0b1db43024e678b12399a769c2191da510361dd840c9c8b06d47224e51836a3942042c3bb0109048e0c081228d9f1dbc3674203836e080a100c1b7040111561df845483c306d40f041df836a077a0edc1b503b507760da81dc83ff06dc0ff43e587760f921f5c3bb07d519963b886648f131db43c447878eda1e1a3c2c76d0f09102e1de840a856f06ec15b44e9878213a20ecc1b503b106860bf81a08f1b1db43c6502d86e640b21f3c3bb07cd0f8e1dd83e2a14701e4851514f8c4a453a893c075224d423603e908ca14b0eec85250598af241628c4c47907cd461e26e8524a30b05540145183845202828c0c79d0e021e6a8b5c6c30e8107b630581af22d607b28bfc2d506b945f603781b704520a0c101517b885a29628bcc62514b145de0388a58a2eb188452c51258bf244928b9c29f206a0a8281dc3952075204e41e8812a267084c899517188a2122a8b7c61f0e7144161ce832e90f7084c88245178a7221ec28b516d84261d24048916b9e7618e2851c1b7060e428a8b4c4f322cf2234439c8d910e54596019808ea2c7063c0d55161a0960e7a8afcedb0aae047c274515d84da0a8286fc01f027d13fe27f90dea2b706bc13a81ea879f0ecc1e75159835e07b2899c1af0c1644ca8abc37d06b9081e1428079036e0c1c10351178bee445a441c02f011d21ee43d88cd1105455603b9092a2a7196c2ab515180fa423a891c51f2245453e1de807b0a46102a874c06521d145362ba850690a7084402e86130e8e214a8a5c2350c99234e1638747228d22ae46988aaa29317a427886eea28f0844766c2f31d9a024241ac8e3106a0cf288dc61b223545163618738a2870b1c2788130a2830bc4885513f80ca184c8744409877a186c2198408a10706dc841485381221aec394c72910a6204a286c733061d1426284853d0a1944f6399852a87d30eec1f4513b8a9a151c29251398b7e1ce289bc151109a1f8646887e0a143428407c5135809204fa2d8c5b10b5a44ce17881eca24b0eec0269124a26318743254091835e0242897d103054144b6287873ca25704540a85129833203ea893c2831d7944062e485cb00512176880885ca24b120c1f34481890211c42ab511b8be6446a891c5190aad44863bd879691930bf4181835c913710ac3264853907a23223c1c8d3113616e2130c6890d1a1e0c1304205836e08123d7c7af10a5447e05480fc81570124055825f01a144762df864aa163007c06c4093835e0174048c6132161000604880010125446e2158648a2330ecc01983ce9e673ccc34451178d861dec3895115902e1fda889c24906b944460d7861305ea07b2887c61d221b08ac325510b835e18540f65109850a3af2883c05102f94416178874b058e3b34875510384d2097c1ae51019112204287fc547090943f62ee8638a1f7215c45050f98d163cce2e687128a5b) (ReplayFast.packedGroup 6 0x31aa98dc21d0422346a98bc219043a31aa989cc7d042e340268bc61d22d9344e13680d09a0717ec13781dc99f34c5c69a8cf90866340c6b0919f224e35fc24c8cb89a07082468b820b262633f267cc209263634d42f791a7014201ac0388cf9195a344c46884991a4133e6104820b0bde4c4c4688cf919561264681531b84124c7498d8d34a63b17bc30e809d0c994c6e0228cfd0416345a98bd3171aed4c6621e80a0a62f08249898cfd043234d298ac69f051d4c4e0229298a62317bc8fe530f8302060c2e785d100514a6613392989c8f140472347df8bd60b243ef489b8c36226a986c5f504621932985c28f05354c2602080a0a60f06040c181b700fa00a2770c42b1dc147e614580fe996f01dc22241038506040a64bc18302fe4082081c18302fe01d40814c8b8ada0dcc3bb4c7780fa47e2633c56d0eed0e862b683a098c7319c6318105020e31da631cc630212325a633cc671916042c65b51b782fe06aa862d0c502613d0632c834d06a617bc8db8f410e5a0c32982c61521d12a160758a84a60735446bb84131ac14bc62fc8047086e4bc2980c0e919154bfe0b2873306194bf60c081830776011c01452e582ca05f291cc34506a61874113864b24724b94381804f05c54bee6b084151aa14aae02792aaa5f3185c34f52f78f86022a90cc02d24314bd602f83faa5e717e497850d38302060c2e990d2a5e311dc1f352ef8422023a976c40f0c9944060c0818322011a462e28690a5d70bcc57652e980b6022a95ac58325694b9e02d912aa5cb06040c181dd036a170401452e387120e8a44ac57706fa2252970c62900fa489a96fc0c903154b7609e817ca5b717e42fb8502905b163c399816f0a510bde1c282f7074620b442152d98ee2197c2ab52d789ba1412955c2dd25554b561dd83bf09094b4e2ae928c8e1b1bf438685d8a5a315fc61452cf8b8e16ec38c52cd888e10fc30d9092a597158495952c98ac24acc4378596a58f12cc2c092c58ac24b0e95992c190de166295fc0e90966065c95ec7f50b354aee3eb8896a5730ff421e52b78a9a151c29452b5832e096e3fa859684af096c1998256a5670dbc060818aa563134c24441f783ee0c3a957c65b08a943be87782dea55b173438d52ab8bfe0782954c1f1061d4a9e0de8252a54b189c10052a389ca048a950c1bf064a18cc783529f86f2421294ec53d0a514a6e03a81fea50f4a1c46d482990520b3294cc5fb03b9209613d8825093d495e0929256a52f15a43bb52958d9213a23fec7fd04f5208e2fd81da8ffb1ff44115293903e09ea948c1db0bfe17ec3c6528f8476096244ec569113941ae374906aa51b112c233528b8f1e4a263818788a50f21d427a528583f64352941c6d120594a06470924aa4ff0db43748774a4fb072c16f527b85560b8a93cc70124d949de2a3848aa4eb0f0c24352738bf20fa21d0c3a124e340c43bb526f8a9a122a936c37f0f1e49ae2b98788a48b49142315269827a141a835c36d20d61dd2933c5fd07cd4996270812290ef1fcc43b48cf8f7a233a931c5fb03bd498631986b6a4bf199c3bb525d83960b8292dc8b30d69496626e8526a4af1b4417152558896127a8d9c61f2365494e3128404a0d741ac167525189ba140a0c6c0b70319493e2b286dd0ee9493629a8466a4971b748164465a49211928c7d065231d20964128870a493219c3f752478c4a45da922c83d11bd490e2ff81daa483219c233523f8a0648f6028910ca4771ee424e52398bea076a75fc07b216936e63ea87fa9b673afc6d9806900ce36c26d9cebf1b7201946d94ebf80b6017402f8ebea46f17d491ac04503b946462199190913717cc44d4e5ba41a0b1472d52338be217cc7db52318c2a07aa8abc7190e260aac8ab522f82320ada850c19900e6428290cd219011d0cf6410833ca35f13c48d7428d80ea0a32916c04b03b9485e3009216a4570c4404652298d8e0ada913c60100a64772912c20320760812911c04f0bfe0b740ef5221809a0f9290fc60100a60faa90ec11b09d1486e2e685bd0e3148660038000a42f014c1f447df8fbe071a894c073225148562f9843511a54656028919491a7013446951fb8be647ea726c07d1c994836162920ca42717c43ad8648a42301ec71e520f8bda0f328ffc61b23fd48362f581c6a4171a740f55209827a0b8a903c44f0cc94816155830c9cb7396c19547df8fbe04c2901c40f23c148061398f42a3ff10bc17451fd8c3619328efc07923bd47ee21583e6a3f318a410151f78f421f2c06551f5807a0b0c0e351f380ca0bc48ac51f18bfe077a85ec03f0826071c85e90e2a3df0aac1ca830ca3db14ec29451eb8b7629628f4c13d2049479e0ac8122a3cb17d40ee51e39cb60cba8f0c5ed1dc641ec1e751df8c3a17d48eec2050406077c81d81dca3b718040ef51d9808e10dc05051d78c0207728eac26503b910260388408a3a701c471e51d1a172071a8e7c071086602823efc7df1009447e0238439014143b62d484d2891f0a2c88f4489891214fc247428d851a43b28d4d1a91d71473627386cb02453b76451884f09523b720a6c11502993c4e1d781aa9c833c4c72051cb8dea17628e4c81d0679471e2cb87d91119471615582dea387189c10151c18566179a847c2490bb13c762fb87649e273c740378f17045243c48478f12a37f))) (q (q (ReplayFast.packedGroup 6 0x4f4e1c78196a76f0aac9db53d183020ab481a53cf8ada0dcc9e3818881eb03dc07a53cd83aa04e417253cb9e9a3bac1788f7ca72303a42c49390a793039c1c79360a78f418c81653c5903a1fba9e1d23917f54f0692b87f6a77f1c4c17153bda0960e929b7c57526dd4eee42083a6a7730b948eb8508a76f0dec92b53b58aea411a9d9d339165d4ec61559256a75f40bc172508f86a20d0c1ab908e813307cc04c8236a75b12d408853ab86a20d0c17040f581ea00a29d4c44508ee110a9d3c0f703e60a3a9d2c6470ec94e8e15786ce8f5f1ebc7c253a185c20b8c02781dca73f0e141d2539d8eee4e6e9ab88e0a73340c49905397855a00a292dd25b10894e562ba83d3269a140a3fece67071e1ff29c8d341071a4e443f4539390ce4da29c8d019032d19de1b885690cee1ddc46f87bb25bd4e3e36882e6a71b0d7411c8258a11f4174847835ca7170e24074931ea713012c8f24b83870e2e0a9c3c07708854e1682583a697070e145c153839a26176401180fca7030abc1ae537f829206429bed23918752e9e5d380e7158d4dee98b82e6a6f32b947338a66950f03ac0748a86996f432465b806b21914dde36485d8a6eb111c21e807121254dce03781fea6e31f5440a8113044202dc0de8270a6df0f4c242536d81d216240cb536b8d2a1ad29b4c4a925194d9e26f8502a6cb09149035363a05a04943688508a6c3161c0cb535f8712065a9aec3a326b7210440b9238a6b303a480f4c6798ce2f9a9abc7bd07494d461cb835ca2e709143324c6798c230b48b9879918be4d44633884126ad319e3338c2d06ce319a8eac04b23a94d5e1b383a71cc20e94193831d17560e245928c0903e22b2c155931aa6ab05249a9c58703294d4662f93510da21b74628813d0a120f4c7fd867118854d466169339205a2dc447087bd074e39841938bab269f0a44592534d8a9a12129a5c3d30ada06249a4c1250a114a5e3389296a68f0f4c9a2c13d0a114d0e5b893418ada4aca99fc2ab02ba0c3299ec3d30a1145ce630879b22e54cee5b89339910e15b483192b298cf235c63353378bb24bbc0fe830aa62f0d4413852d385a209c28b9d2d3185a1d943238641164a4c5c99b8341067e0d141a39172a62f30b41c1838707120e1498b8baaa66f0d9c1d2884124ae0aac604831b1f114b4e61683670e0e4b4c47087bd1cc20e945d5838307120e1498bcacb181205fc0ae82ab139a2724996830d25de1dc48b9530b84e2090414f52d38da21c249698774a60f06f412b52ef8e5a1cc42ec52d38aca31428fac22523e94afe2c092bea3bf017497750bd8bda42f2113c22723bd41162bf90449dc317cc770525d894a4b4a8f0c37b24b91dae01f91e08d831dac36048818ed6220211fc1b1047d49fe1b792dea4670df498b523186e64c2a907c03f241d345e1158d16a44f01a491851af8bde48ca7ffc56524fd3e1601e91ae917b187445e461180ce18423a2cfff0e8a1d247c2426f8bf609ba16ac2d5244d46f62fe91bca46f0ef498351d780a6475a8d6c233246d41b621c91ac80fb01f483650bf80a642fa99ac55d266712ec2cc52df8ad64b7a998c56b0746412c96f525786e615b440b88d70312495c816532f86fa04f438782e2a65b07c486a532b86c60e7a994c567256548e62b59238a64f189428c840aa64b1c2428353238afe40fa64ccc9b1932155a3d2c7a503294c8618d83a6a63f065c6dc8110a18b029401a90c48a73112c2b18538a63b14ec2a292698e1249a298dc15d072e0c2298bc7030f0d4c4e1b3924ea61715b40c5524d8ad6030c08787d10fa64064432924d032d4bce3438604a473030c0c5473f8e7e35d28c1c06f230544d6022822f253109be025826f03c111fe237847f0aad42c602490b12269489e08c9228a37b01448de51f580de189c91351498df20b8a857c65921553cce2fb8f32a123003452c4f418b221e6a6b0c3d3088d34fe17881ec9a731c043c44d0d9af601246864d319ac235442088d6e9a0717b46814d2182f214a2681c03f1a0524be01f85ed1dc524b60c08183125a24bc0144d13803a42ba681c3cd20f63b8a67ec43525e51f1e67d87c7100d33ee2f691f48c47188c34f4cf188524bca676d0910eed32e623b90a49963012c68141039af633c40818cb119f231aa658ccb10d2a040c1048267253200341ab834d20de4c2a658c10319f208246588c6b0c2e19642f7834506a606d494c8267009e00540ed868b0e1a0b8a658c1031a2634841088d3e8207040c1048d7f0c3a43c4142801d00f23d0410041038412345c0818cb12532012c68d800d19da3cbc2178cb909323582658c5ef0412187432581031a2632c467d807d21061ccc8494cfb8aaa152c2a1855119f532c667e854b041218742a88cb100fa420c84981650a5132c66898217020632c267dccb1042e32ac24c8cfa996334c424c8cb09a37014c94c4d1399f231e2678ccf11af531f6136847d01ad31c66388d1b1a7131c6638931718f933c667c8c791aee087469a4c6d99e231f4636821318e133b613385fb24721a3a635cced18d631b41058c709a1b060c6894d019a024c7463e47af8f5e4522678d31b263d33b66788217042233b2678cd0d041a33c269ccd39043633c268dc21d262534069908d1b041a3402990c215043633b298fcd39042a343298ecc6d041e) (ReplayFast.packedGroup 6 0xeac5d5838f01ce272460489cd18860aac25f80c3249a043c33387d10f0e4a7c80c854303224f249f9814118ae1c3439b830c930b51440dd82ab130a512a6cace231b2a440a6fbcacb075e2c94175944d036e080494d81ff0b92187400b800d04060dec979944b01a62eac6218c5f0186039c3198df6a89b2eac10189cd13920baca25944ca8a30dec381923304ce0b82a25c37b0e0648cc341867d04ce0b8415787650bb218643af511d8c32447439d54498186061aa22c373247150fe16f943da8721fcc4709282a8730494a16c3732065080ea16820318594e8e271872b0df24e8aa01c1790a55080e1d5942d040630b29d6c0e92759080e1498202a7cb0aac18453e3878a3e829c7c373271d3af605b943e9b5f0dcc2b693e2995f4f1c9184c8991c21de2638c37b1911299e38982e08e2f500c6df4203a872511438b81b7195e0aac5929449075e36bc18686270406007403a806f05560dec5338c710c9632260eb85f105c131c653382ab06f64f943ab93f305c209945d3cebd1985299e155837b18e24fcc9f28c8914ce0d745d3825d0c6637a47c782171e494f96155943c98e331c41328a671d7b321c0828ca69b5f51141d794390e2e32bc59282ab00f23af410181791b5d4f066a48d970432342a6d7c37b02ea0b7c0ea825d22020d74644cd491b2e08746444cafa8721c5c100937325361874a248b2528a22b965438a679b5e3a1c10e8e588e2f5114657871714ce0ebc5724b6796ce382a572c2ab06120c2c1bd816102ae05940bc817505c60b7c36181d50e72172488093e528963522533c2ab06164fc4184837b02f205d417182df0eae06d463693f3139a4bba38bccaf05560c240a09449287231841bd8ae50e2e299c1c793c10321514e30c873aa89b5134796831f18bd4a061b990330fe64a02a28c3af2889513e2748556995f51141d7944f175651347ab4cad995e32b41ae544fa8722c92a26c1e51811512e1bd944b06ba09741709441228a084c1088de8a89732241088d2aa893068ca22544785a20d72a22d439053d510e092817ca8833cb46df82171e0150fe3dd9230a87b4fc4977543b8c8e08daa1cc297286f50b461653e586f60d749f28139216550d603791c2a86701bc1024b6196c23712a18c817030d50be2078638a85b0e7410f5415873240d2a03c73302de0c322b4c56908be1dda952d2a5211a07fc03c852aa80736dc1078de8895f03ac257531785564fc481d876f262d4e3e819902d024a4e3a9cfc125273d4c7e0748589263d4f0e1b38774a73f02dc0c2534386ca4f0a98bc2ab20760e543b89336a60f1c249dc50178e1235d609e82e497070dec98b82de96cf04146e24b61a6e63cb210fd403282a087c5b8836306fa1c0c0608b6110822e0c60482ab05c60b845b381bd0fde2074129833707492e0e3818b7116c221041b1939e96c303041b1837d102e206c5b08b67260d087ea018b83282a087ca038d75268630226bac70320b2310c1b28d7524712e0ea01821f17060aac630870306fa4cbc1718125175631441b283870ace4ef40c44b839706500ca0a870306fa2eaca168b71047603041b283a5202e21042ac881b0f1a199c12c542d86ca1c0c82c9423188550a638381d305c9509e25a942696db0e94a14836316d950ae25f8c3ea8530e9c1d2831d06c62d12a13d36d01d24132a07c54d0a4d500e10f9407281e0aaca01839518c20df4997879d26862dc4628836501824ca48db87ef06ba207411c82590cce19d43028c42a807503c1559415265e500ca0a879d06fa4bcc5d58c43284b0d941c39423a77a48e2a10d1152471505e2c3901e88f7411c23d540fa82e503aa0ed11526d9503e10f940f0f3a318444a8c0916e231441c283652839507e25a8ec6a83b0e7c8259328a837074417254198d021e325b3c125027a06240c2856701822d9aa0bcc09063a317aa0ac21f18c1504e05b827096c315e42bb8b60a60f1e341728667260d5046387933ca81f087c1bd8c611812317c3ce92f3063a0d949adcc4326b60e9aa06c0c32025502e25a810ea8130d2c13854078eda3182a02c1f12635500e5d58b7118a2159c80b540186ca4cc29bec13905bd2d861b2937d24724ca45b053ff86ca48e29fec56703154fee38f875ea7f30e249b64a7ba67229ea9fbc3672071087e99c821f16e14fd60b183ff0a554fa641f901926d94dc629e854d0919055609e82ad02a9497e0de82e49aeb0e149de44af895e0442633c1bb272d087e10f87730572319c61b84c50f3609041bd856d1aea30241488b250c6a022492f4d75a36e40ec2698d74a4bf0d9c990831b108221149b888d724bd3d8e2308f62a7c71ddc8319230a4ef14ec93b5343a36e40ea10fc21f2766398442088172686087e5d58e611082235c40b837b06ce4f8c2b69257206648c43bb8351024a02dc33393e9043d4fce3b8824506b94fc61bd81d70e0e0b829f1c38706f60aac9f1518582b6461210fce61108a205442088d70ee60ae4633821f205a06f49f7c6d105c94fb603580a0843f302461b8b2506360794044821ea7c70d9c9f183a4a7d74ef481953e9839609c29f3c17b05c94f961bd835d05be075485953e3a4ae2102826d04d0ff54f869a08b2ea7bf4d045a2415582aa49929eec4af07de12729edc1490b0e4f661cf93d7a03606529eac0b715fd)) (q (ReplayFast.packedGroup 6 0x1140be4caf8be21c6a615c3ad03fd301e1cf903120a12d868198f0916a70b248164ae586d6159c097818883ff2b943cd81fe968b15b4097906a967b18743b04ae5875e07fa53dd44520c64a5a100c38d26a907fe5928c61018a080419e81ff181203145f3836d1f321ba456c944514f52b6640b8841074e30b253dcc51185a310c25a8385073e3df442084d3102e4d2a100c201052629eca2881a32722301a54ac6190e8129ee1008293034629ec0628bb7168a4f7c33981bf27f90806100829e9053086c7c747ed80a6476a100c20118111b1e40b88d720660b1c816420183461b1c5d581e516c23cb4040820125362b92363c317195907fe36881ff15b207fc36886c7168a4f1c60346c7818a07fc92186d110520cf43638be516de30ac15281bf06d20e14166c39f20920b32363c0c5067a1b443f6836d054a1b1c5a99399205920a636887ed062e2a544148b6e952b068c53d4829837e3c22363c1bf0d8e4d023f6c0c517ca4f1c59e46c790521fb20ffc6d1018a07fc0d58a950d8e2bd45848b2315fa0db418a83850ef11b1e062833d073209040bf8d4906ba1b1c914811d00223b448f88f091c863cb46578c089c87420c14182851ede396424c8f96995f0bd41078f9b1f1e1d5c5bbc5f10e292a560ff829e930b0d9c3bcd461073d0cf619e8bb706422fc219ec31706362f120ffc293034607fa13bd075059d07fe0ff8b25047231846048bab28aa0794565876901ce32b413b836d054a0cf20ffc3ab0da20314a408caf04e2199c0ff8af516460db42b68779130a23520ffc667020603146048b7703fe2eac0f28a9501ce32b418b8d0f1c860d7407c801f245132b60628be696ef3024062801924520d745bb8cad03ca01ac94d944096ef2ddc18b8d488e0b1c142ec4caf816e1b446578c60995b30240628019245232b49b9820115cb18745725481818a09948f88045001e004400681ff01f248a459280c518125204656c1e5152a039c6564a95952a0c5c796548196ee0c5c6a48ba706b9322605b856d06e63224918547d8042004c069544d8a8e121aa1bc3c10776140a379c04b00920b7a376cc5f0e4a315a2d7c6f30b5e1bb29c6ce051b82041472a425586c60952062c0c5286d110685b807700d61102597c37d165e1e329bece6d1c2204146e9532f85c6013c170522d89a2206625a8e1884af005c00680d4818b206414a80c48407008c00a80d082db07449be40c590320e4c0b6837d0eda080ca3e82ab265e48b45b88b25289a31441b793290fde2074062866702064e32062c203164a05b41be80c5075e1812062cb7118a24ca43f7881d289a031462186751c12085c12b522d855648b409c817501a243541868183048e2322a3ec203034651f2a3fc37d0e1e15dc3c6547d95963024a2693e0a8f70844a2050118082460a062cb7118a2310c9949011018951e625a8112a8ef15d4246854d0a1551d6a34804505bd4e4e825932aa54f171c325416da8ea4e4c0d19475272651d4564947502da0dd41018b6f055651441b780e9096a3b1c08785670fa21f4c6279019103604f49b682df066e4a9a6dfc2131b7d51d6101933a818b12fc0628112a8e70ff4222421f870a0e7a0b6c16d043d51c62fa85f105c94e469f08ac894f729ec9c88b70a8df1374a36c3d3212d51ae2fb868aa8d30b7c9a881dca8cf01ac85b5465a0ca0772a31c5fb0d15087e10f820316a64ce4615533785561c1c37c9336a2271dc4889416d834605b2a2cc4dd0aea0f4c281416d840629ec0b68c0728a24f8607484b5209a515a0b6c20327c251649c88a7a82cf05b40b38028a8af0e349b653818ede4e02a0fc04900960b9256ccad9278e2c8a729c5751ca5506e40b92b2a80f1b0c3298712a76713942ab53a186c60e929c9c21f185526b61cb9406935726ac4d68028a45b4d4491682dea6a30b7c2ff82e28337066c81e525f85564d425d4c23b0ff92cbe17085fb274123660408110903323641be8b2f175651641b780c1047620645d482a305560e2c41a853325661fbc40e928f0cce19d43c68579188509669e2825898434e4c3f74b9b8272506a40cc36f0fd220640c28b9b04a52ea61b782e105c606f4092945703092e6e092925e971f163c0d048d9840623649d98ba8965f2e6c5979463043e2e3c3878c210ace03aca0f54638406087c5a95461a06240b2a2fc575090951762c7816f03412e6e0d18b9a87170e2c6044b9b97362cba3fec69d0ff9516e3338604973751645cd870f28aa2b2c073823b06de0304628856726523b1c3f487ef103e207413d86ab04b12e6ea2c870f1736030499487ef0faa2a1ca05545984062dc23edc6270e7504c63ed8130965f080c36888d9165d101e203808e91b3080c6308b71047603049a087ef103a23629e3d3c72681515e9e28252a7c34ce45a24b2f97522cbc9f0856d06e619cc644c7f3191129ee53d8ac8a8ab0e3c565545181822dbaa26c0c116e1512e2a785410a094ff606087ef103a095a6d4c10b1b514de62548df6a49b1c943d2c4d90b0e1e926fbc0eb021d3656808811298e30d949fe4ac782c24a12101d437052e080a55bc5c90b9e1a7a101c2930346080a4c2d01926f1080e1d78b251bee0eac101837b25e61db44c2924d158e2a7c55b80c30c660aac6ca8c710c9644c430c830aa49b080c1bd92f31bee) (q (ReplayFast.packedGroup 6 0x3a541ae8049023204fa15dc14f037e03141bc882305363c2406082ba9047490c411878685770de41c8876d1a0e37fc82e80d704064a3c15d817903fa51ec6db528f86f24a3c15d81fd061d4f261528276a78f0de424d53c58412053a167c361059d4e66136829ca7230d9c3bb53698e56138c292535d89ca048c1aa855698130e34604436984760da43d45355824a0b3a9a7c36520714bce1bf92f2a69750849b6534386fe1bd43c4533ba036087a998c37f06b94cae33386d1229a153469c4b5396a640ca69cc575091a34e424552df8bfa1c622fdc5fb0d1109de1b58276a2af17f48ab427784ee2b92916c0cd04e1476e010801b01f1462634d862f8c5e1ad28b5c01f003203f2768c15d061d34e61e984d2989f1b8c6274c5f8bee123253dc37314f530861c4823da7d20e8a0a7c14f269e08f2366c6cd09ca0ada273c4e70d9d306e3b1916b0ec9301e18a93ba95fb007c00880d28717137c283414f829e2c920a9c3650749053e0a78e33047a0a5c616414f964a0e2c0d1879d15f900160a98005029d2fc60ae857902fe163c26e90f70e6e155c2278e3a95fb2eac11e8afd06fe4bcc1c581a3018a2fc45f38c2d1da2310c1b5935c96df0d94a114afd8716068c5d580c517e22f9c62f8c2d1da231841b28c06895f1c0482c439fa06640b40928afc871712bc1c581a3047a03146048be7185a0d9418a839f1082205c91c8c4316de31843cd836507160e7c42088172066235c81686d105921d941188f08859b0a9418a82cc97f7205c5724b6d95ca418c7ff44af834608f406284af17562f9c6168bf116de2db46214b6f86ca0dfc34387a718a20e948258ae496db509461644af834603146308bab17ce30b41b9815d1cc22104422881711ae1f54a22903315ca40b4621812518a21b4499e8c3702fa020425748498d8e2122584c36b0749219e39987628ddb1b1c420449b8aee34e213bc12f04ed0cee02080d285ef0ac418642bd86460e8a11ecb71164a476c11e81aa84df163c87b423d818a2f9c15e826f0dda03041b7881d074a210440b8185024a4acc2978531108a1f5441f886d073209cc5b78127025606c411c833b047a302418a886702fa05040cc82f703c60a3c34a89cb161212d424d4867810251e240ec385181109be8ed81ab057a476c137886710392b6604f817c938f026c0be486781820dbc43389c71885219e2bc879d03e227344e4815d26364aa41a087550f1a19ec34092ee8ddb476c616426f964a476c13786ed15b2219c1c2836f018a2db45e993bd25bd2db6433838506de0c549988c4290cf03049a18bfb0fde19d4433918895b303041b78c1b138f308496f46eda3b606ac137922d057a0e64060836f23b603146048be7138e30b44e58ed1054a0e1456c8b6d096a4acc0c2883f108a14cc093812b106a1f5411e810f0226037402c80db0f421cf437687c11fd6023c94dc40f09a548b68ed881d04de48b406080c518122f9c6168315070a12d49958e051082134c40b93a526521c0462850498af24122916d1db103a15e413780c106de03146048be7185a0c541c2932b1082205c994818518a20494380850909061e12129c0c104a509be13780d7018248b2768cc2d0646317a705c7010ebd09be8ed81ab057a0e540f880c123b609cc40e80c5185a2f9c7058c5f064609ba705c9cd139207c494d426f82fe15e422b82eb0eda382c796815d26363b441a0835105660194302878903d21a041378483101a455c7848f69109e13ac0e181c107a14a6e0ae931b25520d04947c7310575476e59282950579472e39e862aa3931b0c39d518997f641d62b59368a0d7199c94f4c218ad619d461042bd857a2dc2824c6810dfe1e1215dc5790c0a1e2433d86812395094e15d8252857b031415e8be69f2f0304a1342bd857a2eaa370c6d70dc216e2543c61b0bb10af615e8a8728aa3e5a15ec2bd16e13e6e38087849f2f08ec0608b6f0fa6502a5b7c0c1102e2dbc29992b2995b003407e425381820dbc95981850a66094a15ec0c517ce068c15e4c2b872e517215ecbab01820da411d8bf118564acc2998b6f057930ae5f88817057b21041d28c2c84a70b0c15e91c904a50aee1b482ba97e30e1c6164bb7a51e4f1496f438b87162eaa5b7c36f102e206c3d48185057f0afc1294b0980d246249134afd8da2409240ed33b18c11b1e1b986c68fd30ac499642bb8fd21fbc41a881d06760aec1294ac9824e04ac3d84191964a068c0c845e78bea077a1c0c2b30dee179a19ec0e9281509f60bd844683230644062827d17ca2b241b5829316de51440df80e9096a043c3e887d32032206c9b6833704a509f60c88293267509e619e8be68323068c0c88c6083ff09f419b827883230ebc0c88bab1596039c07f8e58832307fc6568bab03220e0257ac73302ca143463b852a83235154565837301ce2bf48198ae5058e40b446a90192792065c57a819095fb039c3f487f3203223849e4819703223ffc57acc570afa0504628873321ed0e06656833d864a317a0ffc0c503fe0cf457a8b2315fa30ac58483151f2d0cf663081ff018a30ac1c0833d06be3e6c5db8bf104c60e9c420881711ae40cc81682c90f363c227cdc1ff1856031419e8cad1f2f1e6c7cb4f9989a63c5a7cbc0c50702098c1af8f0915b240cc164902d11c21ef410f8c2c9c87) (ReplayFast.packedGroup 6 0x140a0c3c18723c61d643ab86410bde2c5c80294f70352293c260907a830f478c3ac87570c8217d42f78187162e4014a7b81a9149e13047cc82171bca4f9c80082c51439478e0d491e29b77082c6dd528789a63f7a8f1c7590c8217d42f785f3162e1d5c0c39005098a046483d84c5011253dc6f293e717da0c5c606873318b615fc2b08595111a205c57294e52692315283dc4d31ef94016a7b8c389f27153429f85029f03162c92c4f5b8a8a16aa793c17b0a112d7ea65930896bb15d42814a378982131c51b4b239f263c9c1058f5a96433e245918f22962f2c5c0c385f50eb23e247918217041637947ab85f30bde190480884890352134a58bc1870eb217d458b86710ce63e24791820b1eae2c84591c2171bc92c8632185f30c821d5c30c806f234e08148e180430e660a4ca38850916be2d7459d856d09b204bc9434b17830e190c2f785f50c321d640818d7d1e363e0458b820b1bca3d44037820523860eb46844b179e36085c7c041878eb21d5c32085f50bde17cc3218187162e176c3a184571f6640045908fb30dd23e24791839d007e478c0e34b219e4640047c4803f241a41ec1e84b1783522c5c338839d0e8640147c98f271f720b1401f91e324192c5e5868b17098213547ef41878eae17bc3ac86430be617d43208187035253dc58c8b110e86132c25b8f171fae3f6c7d08f710cea0b141e2892f210216ba0c3c6430c821d5c2f7875929ee2c442f981a916461304a188b1d0aea142428181250a9a13742468b21016e15fc2b092c1030d50c6a7b8b230ab62c4426084d30b0212247ed8fa10b2a02dc2789431111943fe2b890ff0b5553de1bc8786a6f715bc81252db86f6072c9bd45938ada164c83f902ca2a74b6c344877122a54456a169115032953d6319831f0ea553ce1559208a4e30d9c3399271274153c63c8929ea9df1c0ca5f53c78f224f1aa76c323297553ae30d8404a9d319ec903470b8d021c2c3c642bd86c20af2a73c57f0b2d4a1e7ff86e9250d53961b58188a8931ef41d354118ad651229d3c399274d4dfe09e941090470dfc41144e7871a4dfa15ac2b509cd538e0188f1699db157c676516186ca4582a70c38d1711537e1c38385171153766e4841d1bbd536e1b88774a9b30dbc0c554d782ca44f2983c13d260d53562c18a6aa9a70cfc1865161a2c2062a8f3c13323cd52c62f994b0a9a3160c2bf8ac4a99f17f41f54a9d81ce2a729e9c0e727a553364468598a997005c00680d0a8f751ec2cc54c98c521762a63c04d07cd53168518524a95b092c33254aba9563724a568ddea987153429f8506a9830dbc0c454bf86fa1e32a5ec349067e0b82a5dc59b283f27f41d350c3a83e430a09bc4e1026d52e62708172a96f10847d0525f82fe497aa5ac5611d8d52ce90b8265091152c602683e8a95f0d940c554aba9563eac20a8fc6a95b104c6e754ab883610847ce51e789ca479aa54c16527c9529e85283e3081a17f417254a58be217d417054a38be60fa280dd01b2741528660e80c31469527e83f8774a93b3b3c7c382f51e55526e1be870d0f1952662bc8484a89f0ab41aa82af289d525e1b292e2a92b06d40db8236a9271d2c764549183a20152a47c3e70026176209bc2ad026d479e15691e68d2316ec348425b8b06096c0c9548d87120e92a45d1d70a0a0b7428140f9801e003407c548986f60b8aa43c2e505c60dec0ee4f639ec63dd2a42c81724fd520e7df8fd50836374a550c5f907c529865308aa114d20c7452f548180e20114050547b8fea0652a3cc58304b60652a30c3892039517602293eca8ab06640be5451a8a25154107821b1b7951566da82151dfd514678c8ddf041a3d3aa11c5fd0e25508615681330245502e0af8526a7fb01cc03a93e4a72f41749cb835ca7bf40c41d353c58b8e16ec3894a67836a06ec53353bf80e601ac0be539b86ce4e6c9e14a678baa170c53347a3a6260d9c3d153778b321fd40cb4aa1864e0c6c5504a9d871e4ad2530ca6115560c7c54e535b8c1e43a29aac2e30d864a3e9a893bea3b721a42cd506b8afe144a819d11504013e6e00c800d027d1c1637b87049e0f49fc82593a09d2b15dc7cd4bb7819219d45db4e598a8641ac08142778dc609da71fc6d126a907ee0b081fb061d342617e8280989f13943654be58bfe1c520a7c14f189e2f920a7c6df029d1f1e01987c6915b476c45685d8995b38940828e8896cf2d9c72c4c6180e638fc0b94c098082430a600c00f19592f6e007800d01f52b2e82393770aad2a7e1058f16915b344c01180f890471a0c37f8786902b03041c494268fd30c9478346cb8d960ada13cc5f70e3508860ab87e883231c249044119818a4f145f38b2504422b2c08c8c2d06c20e24190823c8233088456580c517ce0dac0c8811925e6310c25f923901861fbc3ea80e9021d04660c88379278a2c940628be716e2208c0df8d091e12046413c4191a78a0642110c0c517ce4f1459281a3185a0c841b088ad04424bcc9ad4221818a2f9c616832106c231841d38b6d14f621044228c511886205c46b881520662d4c81681250da24cf461b863501120882456d3c50577068c1504253915a07ba11cc0c31b2a48e20a7c6dd17b504669e2814f018a06fc0c8876d06f2126c4118d0705760eac78481a3062e2a7c6008c090182094c0978dff0472))))) (q (q (q (ReplayFast.packedGroup 6 0x17843a181ec8007333c0018c68999f1dbc66f8ce719b2335c6fd87410e76143c3a183fb21f62512001c2f1000622d48998d6480071dbc40788110fca0c44001808f0a1e00cc3a08d5a98d31dbc68e8d151a4e344439d85e100661d0c764432b9a32180c1178db304620824195861f1b2632146738d6b083644cc40886a70622228490c808f236232940178da104ca4aac667432b8c0608bc6d9823106aa0d3c18482090c560cac1788cd919c2338c39e8c69114233ae353869d244d338e2a4854f0a4d0cae2a4854f0a4e082430191590d4e22844078e310b7608c411787710eda1cf43a18d63200a09cc148868b065633ac63f8c830d523202195c603045e08241958c7f21fa3202195c5bb0c063d0c671832a99d708bc104841b0656367c15c90be99c70ae401581e098d331a466f841b236233ac3aa8ce2a00b2e2434e8d809d2735e420d8c7a9c5331ec6b184151aa538066b184131aa537fe3a48d369bfb1dc43b781b5077618042ec4dfb8c12182c68a4da39afa4bc46b84d9f9aca355420a8c7e9b3b485c264921e9a1740a44974ce980de011411280a097ef17f49bd4ba9897619c467649458bc2104c87142d185a248ba462c60b0c71076e2fa823104ce076a417c75721b509ee1c383a5066609ea377c4c701ce16c235ec3890b0638ba2dbc0f3175116ce1b8867319d916c62c1855f26ed16be2c18cec8b5b0df42b9928a8a3f211c434903e85df0c7410f42ed845a3d5a07cc75901f23a4c0f4c22b1ead03e63a187590eae3e6474980f90412103c30c8fb3200208d46fe8de51f9e00cc8a78ef705e2396c0c3d30d1e4503e6749875901f2061c7ab822d1c9a3de20c3c75901f2061c7bc82351d25061e3ac8d890eb21d5c0f4900105da103c8a78ef71d2608247cc80430c321d0c79181b5242e42942758187058e3acc20283bb0e56147c17785d8830f0bc4195882f030e1a9c2d842ed9f321d64207914f1dee0bc4749820900861d0c16285eb05da0fa4275832b030f20c441788bf0d4e061a23ac353069a0c22177c44f09fd0bb60158e5a83d31d646c540f98776103c02186190eb2485407c91ff05da07a41a783470ede0d643b88cc50d3e1764a478d9f036a06dc23b82711a1634ac1478d9d04a209d44a241e985da03e4207914f1d2608247cc87570c321d643a181e91b4633a47268d2905de08d464342ef85e200b472d930d1a0d07a620780f903d203e4207861921210bb607c92150eb20bb47268e0085db48543ac8f99081e03e48a78dfb194e1d5c7148ca91d2608243a182f103d200ac0298e5b1bfd07a608b80430eae18641f483e708ea11a427f8bf6822f147c92940f99d2608d43ac87571f323a4c90a820920024014710802d01f242c440640f9a00a1d6490a8e210e861d5c0218f991d2608241158f5700ba03e408b82eb21c245640f4860f04e61a947e840f9805a3d5c02e9001081e0fa490b8f23241a396c40382f10622022c08280f904e6489c7e740f99dee3a140cc80f8822f40143ac92151c421d0c3ab8f991d2608241158f5720f611d4800861909d616b4092802d00ba06bc207930d1e460b142f5920d1cb6200440282ed05de0bc471888c1065e16bc377876906ce16dc35e83a5107e045c3d080a7106916b6275802d0eb21d5c8008e9304123e643a190251d660b1c85085ad0b661bbc46287b32101428602e820923e607ac139802d04123bdc8a5808b020a4284742514b805a08243e190b1a172420690682311e4541ee20784cea00b1d646f24f799bca3f3c20c8fde9d6b5104108820b1b6d304e6098fce9d370b0c1628eb49d27010c30c92ec9bfb379420a8fb298273ecc2088fde9823113c2454933926624d418a8930981f39e424c8fe897ef40942024bd184622ef25e7c26523ad2ef6132938895ab10ec8a541878dde16cc8f9404387662ef402187591f9d010e3ac8f890eb21d5c80087590bea190c0c38043076618642f98fb315aa200435387431e4600fc14f82731cb6489c175907a95ab1d642fa85f30c86061c0218fb3054209344978f22876717cc3ac8fb30eb237943ac864115aa3e2402186430bea1d5c01984150e863c8c8008e5b05d64012021c5f50eb22c843ac87570bde17cc0218fb307663e6432185f50bb6186479190011ff606b4105803f058a19c433486731eae07248cf94331002201c7fe87331dca46441e88fcf0db2183444c4bcd9e2e3de4586c2c91d35010e3ac86410bea2c345908f891e46082c5e68043234e3d5a5e6c5f30eae1d647d99001167313c47594b0d8eb21d5c58687430be617d42ed8b38977b19048e94b4d807e072259ccf231f6640047c4803f058a16bc84081c8961b061c3218b05849a0a8256ac1870c8617bc2fa86410eb22f4456a8c13160a48cc74a882320922ef46088b4d181e04bc0df80c90cea3a4c8588dfc95ab2f4432185ef0c821d6459c8b111046412456a93eb16192ce63ac86410bde2f449f38bf7179e208c8248b39179a4fae33a8ffa97ef48cc61c4bd18eb218643ab86410bea17bc321818717ee30545e88b1327cf0c847c44bf7982a0b940928bf7070a0d9c9f55349a77a4032984c81723c722348074bf7a3c61ccc5fb51e38b7e1d0415593f116b619cc7fd507ba8663d5a802cfcf229e420c77b82f11ead3e663ac8f88962f205ca164a4f8ade) (ReplayFast.packedGroup 6 0x181e30386a10ece1dc48558d988ecf07842518cd5078d1a8635681e08c0f180c0f084a319aa0f1c6c646039af217ee35781e08ac705e409141e18bc21f0402d860703c2352c6398d5883c3181c6b881e10ac6178602d8d628ac71dc42b190ab19050786303805b0bc235a401981e10bba016c3e28771198234546fd805d1a6638e46b5861f24021a822f0c60718e636022b1c00103d9140697c8d6883db10c4a40405b8ac61dc428b92f90a2e016c00484931979016e28b8cc100b633541e381ed07da00043578d1f042a32042808493197d145e2488d808a030114035931883db016c0f68cd50ee21db428085fb1aad140602d81ed1a9e14043578d548a0317d402d81ed1a9e1dc43b781b50d56356430b8ab70bb107b602d8cd5000207b42b1845b163507b602d8cd50ee21db40f685fb1ae507b602d8cd503da17fc3b8876d0d1235f20f6c1ed024a512c02d83ed0f8a0004280862d087a2c3c2788d828a0307b4092944b00b633541f687c5000214042f084f1161e10f41e385168a03000422e8b1509e214046c841ed800215042a78ccb2446140c0f645e18002366c6588ca283db07b42b1c05b1ae10f2601c88e2878f1dc43b685fa83db332c0f6845b08ba0f241e345178bea00048ea8c9e8793013c00085f523aa000494c8c9e878f117422d800124461f1428b8b0f078e0f240bd85631926328c64e8c650e96017c4a288a71dba48aa2b1c001244632c469e8d8d1b36524c640451780b60fb421e45019a86000449c87710ede0d3c1aa81b50bea176430e8619061634946d082f315f507b6000805b19aa2c6a02dc7c50bc2180c0f68d531a6e361c02d821d042631ec68c8627233e45f46c084991975016e69b85df0c121d9c8d888a31142229c42788570622140402d8ccb02f631ea02dc6090066446402d92f5079a13642c2844b0ac6145a311c05f1105180e2f08d871b0617fc63787551b1517866a981ed0c0636042f087c50ee234dc66f86231a31337e0348e3899831dc431141ed83da35e25dec3af0f35180e0f686071af107b60f68bbd1afa17d46378cc10002232c6c08d530cae17d4000864b0c32180c89883b50bca360c6c38d190d7606bc3c1880d1a6e024e108809298df00043b7876d2446512c3894bbd977a07b463785f50ee21dbc0da863b0bb21db44da89d50ce235f2660cc7b087631be2678bbd8002154c2a081ed177a12323e2cc6f0f8a103c66092171c51335600085530a82121c6588484998333546608001009e04f42f34cd799ae358a66accc1081e000466a865099af31ec20c8d7099ab31bc3e2800119aa1fb47144cd58a82153c9924cc1998231bc3e28e931ac9330663787c518f6106c6b14c6f8f8a103c6378a87194b23148524ca193d603a452f4c6f98de0d3c036806f00020d546508d370612346466e82f104262c0a650cd7918de01bc035840f00020d641a785f511a20a3c26981a9053d31be0008045081e0282634cd631af2105c6d14a879aa6358c2088d70918b00042a985411a362f3c24547c58f821f146a98dfd0c42360400086a9114b346c6be47c58f8210842078c7b000252023e0cd79065706d42fa804a80b7016c19546918ee21dbc1de94c88003088c00043078c4e0c1c3a046118ede189c39c450188263e12000c0010c21123e3ca81a90f2d07ae2d48d7080971dc43b783bd150d00060008c688007012c13290cc800300046a9820903d610842f080030622229c4628d18800708240018d1883d7000469b876f0eda1d0c3a58d830bfe1c4c5f282dd2895000e02e832a800334dc6378c6900060004039c74b1b05000669b8c6f18d2000c1048001005e17742ef81ed1b3500be0168ec8800700bc28087c4800300046fe876d0bba177c6518d9b04ca120c3484001841234dc3168c6f18d2346420d805f07da37f430180031c72231445088a70d4e0c440f5800104e603ac039861f091e099c1328c9f0d523282247c209118a229471890bf0572335a039c62b194a3304039848e805f346420d805f1bfa180c1048cd50e861d246658d87005e023c3e086a710ae43841fd82eb2259335620d8dfd0c06082466a802f199533567648f430bba1a7413986a503da36623e2c41b00be0fb46fe86030c02014c316822f04121dbc3b683eb242e1c4c38d84450e860ae40e582dd08f211dc6478cd5011e3d0c3e282731c62335e882829c99ab347c667c5dd1d91323e016802f191d32160298e4698df07b41e18c6f0d5235f2001c0031a6d31fe3548d4091c711841e64003800618461188d788007000c303c6a903c307b46be4003800631a410487490c0e07b40f08d1f19aa348c2ee8c7f0c72228442b861111c531fe20d88e398e634520f6c7710eda07b20f0c05d01221a9c450881106221d2430388e3057231fc71c808f243243f42ed802b03c2099c1328c9e98ff0174048881106220cac20d8c6e98e71dc48554c6f9ac6354c6c086211bf931a61178c7a83db099ca31400384620d541a78309045e08240018c7b1a3207b43128d86865710848b241ed80ba0ef43b8876f036a37f42ec85db0bfe07b46bc8c6906561d02634cce71b421d2c69f432b80ba1dbc2a4854f0a521cec3a18d3f19b907b66bc84211aa5000e1188355069e0c241178209065637f47148db30ede333c0018c7f18de321463982f10e76)) (q (ReplayFast.packedGroup 6 0x119435083b1077e0eec445888d1122225c40f886d102e235c44187d5116650b4918902d1916049405b83c90da217a4333884d10aa51dc24688e50a82150c47b93390cd202e42c0894f0a16039436d86bf12e24b6c49d83f901d61a740ff8111042a1ad21fcc94f06e61da44af823f052640ec41d8993070a260a072c5e90f5e2264564869901ca0fe4250450b91ca0ec436988990d3218ba24bc465092e2234277c81711ae48c42308c8a892f1a842b683a8804f009c00e80150046293c4d544658d421f041b9856d004e007400a83bb004613bc24b88d1111a0ea44d588fb089648e40618464892f13bc24b86a10f8214d44db44ef892e1a843e087670ada0f04277902d11be1eec434942d024a51b41d489b689df175c3b384970a161a843e083730ada17242e0801d077e0eec3688961136e23dc2c0900f267233b4446894f102e48c405b8667091a15042a184ef10ae24ec7b487650d8e2b544b88dcd244a084479c44ef8d421f0424b86d112c226dc1b987670a1613bc2c08ced0cce15b4807888d102e48c405b88970f7a23dc99c894f12a61a8c4b849618aea50da4a9c2b90b82005442b81df0572009c00a83bb12a6270c1628cf71d1e33d44b049c3804e00541dd8e991a5e34b44b0d3b5027d254e16382c91e05215e1de83bb0c8e027c22146a3902e50b409292db06f6495c49d83af0556264c9908982892f1a843e0856d0ed22db44ba85810b32222c446881711ae50b424b902c89df1a842b687690a7615f435185991116223440b88d7285a40b442b849789de20dc2e785c9077a0eec7ce84970d3e3eba42bc3bf077615f4350856d0a761a8c2cc888d11ae322c3338817246202dc24688d10a6b14d44d446a38d421f041dd83c112ea2db44db8857286d175e35083bb1f41142e28586a10f82270c2b69231102e2ada285c6a10f82270c1b9856d0776142c47e85810b32223440b88d7285a40b492781250da2142447b453586e615b45d492970ce214d4922457b8dba164a285c0b70d421f044e1857b01860304285457b8d4215b43338c8b11be21a41d4450b961e1a843e089c30ee6175c2e785c90b82174c1dd850b0af615d4389879f18de254c149938312c21a8c075869d1cbd31be2b683a906e615b44468891102e235c459942d249e2214092894f12e20a4c96d895f12761a7482b457b8d421f044e1850b0ee60eec2bd859b11a22232285c3bf077612344d7850b024a4a04a1689a90fe6238481686d1286d142e2858c65a3b6237a285c37307760f04816924f0da2142c4d44b0f87763eca55bc88d07511f0655b85a90b4a1f0255bc3bb1f52353c6a689a29387270c2b687730b82174c1dd88fb12ea03145b688850e2a26dc46f85090f7650e23e6c4c90f99251604f864a8f9b15c43e646a1894625144d287cd0ae225d45b686a1136d269625389a4949f29ec47d497591f603144ba49a5896a23d24d1c5a30b4e411a4a2c4a3077616044d1888d102e235c2b49231191602dc33384891289268e2b68596928b131c47a456986e6205c46b85692461238e25984a511e9234640b88d726c650b2462c58f28151d9e3b389a511e612cc3b389a50b361d9c1dd888d102e235ca16902d024a1b4428489a31106134c7d048a790ae140a452d0631915220e40b88d7285a13c4816485187760f042b7885110af50f4282476790ae26842b887cd0b5215c43e68d891b161d9a42bca7b11e521461dd83c1149d1f361df83bb25aa121c33387c5816e36ba3e0c3bb1aba357c3b3c5a1208d1a861df83bb078215d4281945f090e1b443338c8887a313c41e8460788761942301c5bb0b8a1a32045c105011517ee38794f28bc30dc4339855f0eed0f262f283c88a031414933850689fb1d2c57b44cb8e96396a1e3c4390be623421d0c4770bee0f8c27e84f70ef6454c2cf84ca865700fc1e7405b8c4a22ea000c00100b635c2039c72f0a490006000802f8b52362a000c02f0002000c3f680730e12362c3b6879480e7000400187ed005e34dc911876f068e1db41aa9217243e4a3c21b8435085211e423b874318f635e46b18d7d191e0874667402f80060cac90b84351af2000c1959217086e31ec001832b243e11e423b9217085210d46ce8dfd074201cc10e8d831ac6326c2ef802e87431db469e83a10ec21e546a443a18c3e31fa195c00100061fb41a383552411095e6ff8d8683c30dcc1d0405b8002000c452805b0946000c6fe8ca503c210e4195861718ea124464141e18006128c462921f00021fb41a385490a821db41aa81e10b560ebc0c8879683c3000400187ed0946231490f876d03c21c245de876483c31db43ca81e080b7020425180031bfa32943558257088a188402d42578c2e36020f0c6af1b2d016e35786ab1b1d000e2f080030656016c04081e10946111c84c400384ae1784195805b03c21f141e38d551a3a00cc2f2845b00ba0f3442a87c9000602341088d3a80071784195805b03c2128c66a8109021632f40018c9c878f17ec12bc5e10656181a02dc25700b60cac0f084a319aa1dc41e38d670d56140212bc1e10946016c000860318ea35940228257192a4c6402d87671ace011403586a11969095e02281e109463354000826504ae4c62350c1e100b6352c22d80010072450408380a510a21f340658495049a51946b446038c06) (ReplayFast.packedGroup 6 0x2bbc18e8af6875312cc1d447bb87120d942b085d3a77a062a230c35106860b7a1d9c6510c320ecc326421f843e1184708845b1c19118622f84611f41087e7eb8e1d08ba3eb2013c5610a69005619383a68007242c00a802712520e2400189cd0ba623ca013c955004e275400a8561043e403c4468817201a04943dd48f3802a17261b28561078312cc717421f834a0f0410f45358b2e225c3de8152843f27342b089c1004e275429a8939111a225c40b87bd043d14d64e6853510de4c8a29ac90b139a00541b2818b2596172210fc561002a14d41b2900d06fa1c0c09282e305ca0aac4c5821f070a0c6c4a081cb2742256a00ac015133d238e26394ba8f8f1c7c82247a98abe240a2e7c79d1129172600a893b12be256c2e0c79d25e515a6263859a877b12c42cc43bb842e1f1a00ac1a3035227342e98561096216644459019002a0a4c4b28e671251080e3c8923283d71c5c106821b1eb10366a0d888c802b06a44e680150946068c485856112b624a42c192c281ab087410c8db6804715842cc4015840606a44e680d912a603642e485c1004619340118235077607ac06a8fa5077a3f0406c8dd7082a005206ac5cf0b821a32011c5cf0b821a340f580d9077a0eec7e08fa51fc2104c00ac9a11296005401180d521ae23ca0f5c0d903d6252c33a89a081b30eec1de843d0b9e170434688e301b215a47eb40d991c624641dd83bd087e46b478b85cf0b821a343c880150776008c7f380d90f52253470c4975981e3f124b8cddd041a3d32471c1a911c627324b0c00119fd2536128894c92bf26d4061890a92ab000c4e64953894a12ac4d045358a6a26fa2b4c56912aa19d44d8494f86fa4a224a2d2c124fd24f61b78bb69277009c4ea49398ac2403a48cc3bd077624621dfd04d032d080e2e785c1077e0eec1018487091215e43454919887e17242e083bd0776251421e490f8712054a481c3671c5923f618a83612676080235ec5610d7923ee9608ae491ef13447ef46bd86ca1af225dc4bb146d23d64fe83a291df521444648eb870e0e92473c37f2109239618e83a691a303aca5a48c180024772453c397267d0f061de83c1118921de572887709e92296253928c91070c8c1d34857a0624b8a428c8cf0ea5202e1ba927a900b1c0c3e6c37d05c51f063ce81188f770eec1e087af8aee14123d4cfa908c238623b3c39106111c4e0e582e48d7f223446b8ffe8baf0c841d345d38b0624a210fc21f131513be384934483bf03cc745402f8466077a00ec365203d000e485802f0ba61afc21d8003005e1afc26485a9003a175c277906f174d13be3b684ee8baf1db400a90c109dd00be1df80030ae60eec2eb848700460054017868701a1175e2e480030ba617041de83bb0bae1e3c324864b046a10fa2ebc1eb134e000c2b985ab077a0eec21f8081035226942c6857d0bad000e0f5800313a9174e1dd83bd0d7e10f42d285a9088613240f585cf0b82008c19d87130eda13bc0bf8345192e4214346913519f2093404f88e7121e4c040bf83bb0186174c6598d0319551c4e1dd83bd0d7e10f4264844300460cec01389b11206030c2d48ca7195213ba377c58b0a491afe0f589a68baf267c485938b1251174e07489188ad319c4339894c8a87162c29341eb83d60eec2b485d30bae08d42a1462f8b1616aa194c80b0651175e2b481eb046a18bc1dd83bd2606103c2eb46a38a2237e2317c3bd077638046bc45d3877a07ac2b485d304523cf22e9c3bd1ed60ef42e98f110ad218bc0f546a18c1e47ca317c2351f8e05e40bd8edf1d4644cc8148ed28baf13bc26945d38ad208bc0f54569802a007420780a103d5150e2a18fa108263f522a1c41708223eaa285c031241a17ac162880511821baa0f5c40f03d6142a29ac97f025e53920f5c4d307760ef471481eb0a1613be1df83c109dd142e1de83bb0a1637246e784111ba5142e1de83bb0a160ef41dd8fa1082a3efa0f5c3bd07764bec63c40e58b060e34a3d402f8ae24b52013c02701ca0ef41dd802f0a6a07ac698402f877a0eec0178a868a6b0ef41df83bb0782268c60984ef8b4a16842ab4497a0524832072c4ef004e039420e8411083e125c1de8dcf046a3f1a072c4ef092e039401383bd1f7e10542098dd3046a3f52277c3bb01ca3e841de83bb1f3a125c013841708320eec6e482351f55125e013840f003a005405080e5004e125c6e983bd09de10446e744ef8776372224bc0e5004e0ef41dd84ef092e22342cd850b883e10647ce4497804e0eec40b88d7092e48c464580b70cce122449c808911e913be013893d011223ea24bc3bb0ad213bc7d04465914a50b222cc2ab06f649f21fcc1b103661ea21e4c38f0ddd039694d802781ca009c00189b716da25d21d8c4ed106d000e35080030b4a169c7ef4003802a008c3b387cd01a61a841d883f90792000c4da41eb8b523622081c1eb1b15000e5b684650ece15b43b483bb01861184064845911de322c47588d511be0dec3dd942d024a13b441b88570afa239c081904706aa000c16f43b18ece1f3401383b113510fe62e98773004e1704389801500461d9c3e680d30d420f241fc86dd135e030c47e43f9a00216a47ed43c9877e0f0464c8e110b3e38821d8ca7b11ed009e42883b101ca15d401343b187760f0445340e58d4215b41d48497136a))) (q (q (ReplayFast.packedGroup 6 0x1d8248dc4c90b5500960d28925004a241a11ec01300420344979947c804b06944a3802512360e241b0823c923706a40d2878f11e2004c00d802101f603a448d92f301a6263c0618df2923723c4009802101a225240608df2922b46a47884025928e1e3c2b981b7004a25b419f849b0f12246c36881a9122e0c5448a850d123a269e26c887692e7027ca1d496d8352245c18a8321122a24340dd81b706160c240bc81b7036a08dc4b9875724d900964b689470f1e1db40098025036a008448389a724da4bcc1bf870101a6417409f8bb3018626ca5d9cc8d0586324259dc99b062a26224c0c317064226024d3c1a912e7006c01080fb0ba2172c0db81b9262a0a724b6c9470f1e0cfc24d8383035225cc478941d12d925ce4a383610f1e0cfc24d8383277a25ca4c8d36d120d25ce57289bc92db2b944c8450d82ca14324a3c78f128e25bc0d481a512d6244c4768389283a23b499493ff12d9251e3c781b7002606ec24d8b3b067e0d7c1bf8125128e06940ba891311da269c18480c112e6259c8198184967f1c04812496d928e4bcc4b64b3b8f1e15cc74a87010a121d942838cfd1eb52c5e3ce908496271d643254b0fa8c20e9a57bc33f06112bc6060892a95df14fc3324aed862a4f22569c4a724a92ade38791e8950f07c47604a4f89a2134c21a848c804716040114a3782224aec2cc402382221f54448802293fb005c00680d285f3052418c8725071a0be24eac4ef214a405a4e6c2ab2509270e09e937a93831da42b287d8937f0fbc25049b7849253a24dac5f1211526c695d811082d313940b48528935f160c9e949ab81820964965459586ce4e7227ac4d90b2a459c27a439f902e235c1cf49a9824a2c5a4d3c5730b1616ac74a870126f6494492c805119e1269640b88d7285a410c3ba48778ace04bc43b49a3823223e24d0c09d012e00a24cfc53b2899264e17291d728ed262e9c292b293070dfc9a18823210a19f4195497f80ee42d232cc6590c420caa4b2cedb10661c6a045c059005a022a4b0c3672919257e2ad859692b750b4862923092ab0d543b6834700020b7c38d49538b16461a4a6c58328f5252e2fe878c9283196c05684548007000ca4d493b8006319a497c003272d1c16001870482cf000c0b3490b80062fc2469c0032309228e001933681eb000c07a48a18006423a386c003262d178e00192ee8bb3000c84d455380061c322a0c00321650e860018e3a8657000c2ec4029800600a212bca590b8a1152128c2511cfe124c7e5425189221254731422380e245ea0f6c22325c105de11781ec805f0114017410380924372049c04707c9023614a879a8063095c0818093011a00041a3835519fe34dc2f1821902ee358c12890e3114642e47698ccb232a0b846c18941241a2bc4018822918f5095e0818093011a354c84c800119fe34dc10c85e30ede1db46b18251217a438c15c89411146213c85c832b241e24bc275871b0bee19d46be42518ede15242a78743202a095a0bbd0990125040e049808d0206023404990990c5a358c7498c690d5233046c04103a1323802049c08d0c5a362c0008177020608dc450893b1a3234dc0498c7b00020d642a9835b068e15242a083550a9e108467f8d831aa617f48ca83a111a60b7c6658d7d04e23264161825115a5024e000862d046e31ec0008355068e1b441708177083633fc6b18031128248340498801229e1a9c8998cdc914302343168001020608dc5898177800222840bb8cf29143000410c821319dd145e30590e8820702346c5810302f2145a31cc7550d264364282451792c205dc3b8876d1a6e346466e9133101a213c85c8ed3199646546a9803f125e0934a358d7d233a2552081c00119fe05e40468d8b0a2e040a2efc2910141145e31680710eda0ebc3cb91790ec1040e1a78355061202340bb85df0c5a362c3b785490a821db42a78527075e1e5c3cd87430ec21d042dd861f0206242c70041039bf618e445086a71a32252c28b8102929734cc8998cd882ef08641078d0e811b362c6bc808d046a19443ad817702f6254a4a0cd37058a360a485c047231a0fa2429d3ed1c8105de6bc8d8b011a08d432887590eb605dc1aa8001068e0b844b0809386aa0d3c1858d371a32024c6c3417780020d541a382e1046a0d642a9834f0a821db430e90112866345c3268271061a17cc0bb848d12a635f442986730ce22cea429cbd70cea2cfa046c08d18f5024e10592ea811b000467f8d791b16242c11582090062214c4a0808d1296024c4a68d4512b6349a4a6c031011a252c0498355069e0c2c000834705c234dc68c82c505e62eca049cd431a4a36848ef8f3f0125252e1a78355229e0c244a6408d929600c469b8d831ac635c4906805f100e0c4425a808c92b7483440191de928335e46c5876d0eb6123a429cd8b0eda25046bc8d8b0eda123c30d9213121608ac3b8876f0eb2190c689904f0a1e34dc6c18d8710a63462485c6510eb6256c25189611216335c20f889b1aa5242e0008355068e0b8469b8d83042e242a4a0c94119ad256e3b68955928235c24a9c00112a633cc68282c7198d254e66682c505923322116c61d045a50ca4a6c7591205252e3b689418b522ef22efc0010bc6177c682493b98f6108c6b849298d3a2e9248cc69d1729242e1628af092071dbca2948f395da) (ReplayFast.packedGroup 6 0xebc00d80251376265a012c3af0036069c1d7801b0f2e26e401242e79346006c0d483ac834f0b9c4a488f12672265a073c1a708ce0a5c073898b12c624fc0f2898888cf006c4b6879b1346266c4e98c7f06ce0e94423886915e2241a1d6c2e71335039e1d680e708cd0eb60d3801b075e0eac1d682970ece2c240db8179036a05d44bc85cb20ba31ac49a89308b9706dc0da854f00623524669946d1d6a2d844de40e7834a17442e585d50b8622b400d82e713360ebc1d583ad11f2039c48341a7920e069c2ea85c30ba2172c456829d075e0eac1d680e711f3330c662905c834f259c14e817f002600841d783ab075a069c82e80d111f225440608ca892cf3b1464981a312cd324e0d188f095e3157c1d445b3898e16ca495c92b15e219cc712401b8036241a648c3990d79323e8eb804f0a11323691c8c469913420ca624c838af21e32609c78f2331303e31a8089084d23060ea893a860301bc02285ff11810bee18082fb06b92fc608a80610f412d4e3bd8f32969b0ac49514623882a188a59fc21719f51f7e08a87de85671cb4159830c939f151c2a28ebb273e51b207cc75f01f21d924e4c5f10bde1e124d9c7ed091123d619188f4859b0d8416648d1896623424aac76f12a9263e1c68c1283db00040f6493382fe50521e8c03d07a11e4e3c9893292bb00049e04941800247d2113c001044d18be2b7862e926f15dc59f41698b1e05a21c8c3911d8124b62b792508bf70df42fd4607846a181a385c5790e1517b62f68b4c905f17c4417482586962092239c473128100be2fa802e8d2306dc34849258cfe4d9223dc76d08f5242e3b6890a859b0e14166491186d62d4a451c395114524361a9944e9143099ca5948718b0a4f72412c35911411b3e15986ce8a630e1c2978531093e2094438833326ad23d647a85968fdf0ac40ab90d48d7b1db499842cf8ad6458211ec315054a0b3a0dcc3650712160c35e83a5020e4072073c0eb01d2244200dc23d0eda004c00d895d06fe06e482e817f236e0ebc3f7829705264bcc72c892d098e24dc48680c301cd06e61d5838312ba0dfc0dc81b5124a09c4343899b16de26ca4c0c365269124964928399130212cc4ae837f047a02dca3e85790d0e263c14f94950102044c3ea88910b3526561b083c0932312cc6fb498f8c0a1e343ad879c931b0e144c4495d92ba260611e89c892d734e409294c292cf4b1c4a4495da58e256249accd11a0e0b0c6a34925847a06aa48bc817111a4cd240cc89107511fbe11e83af13451f5e1b592388f2726044b5831b12cd119e0db81bb263606aa11ec1a9124a1e4c11e87d708ce20623ebc0c101862524979898e88cf128c49281a90f26273c2b985d10b96170c49a89170c9213244c7844b018615ac3f790850cce1a34233829110d625743eb93788fdf15ac061835f06fe48e44a487ef0cea490248bc925139e06a44ca8793047a15cc48b908506fe25240608e250cea263c2648c0f1319245e49a8925139e06a44ca8793047a320c1bf92f3052226445f8895d02fe0e3c48b4c838ba2170c3468949099203044c686311c35264649281a90f261db482e838317e24bcc4a4829d01820e644c84bf197e2263a49ac925139e06a44ca8793047a172c2e1864b126a0a8431992f3131e030c7114c7f870e258a610c4bf281a4ffa492c1a51249303e3188e228f271e4c4b6c1a5133624964b68365074a20fc80c892497e32dbc4cd49cf8b5a0092073c9af01ce41323fece6701e6406441f83a506661ff24e2c3650ad606224ddc2e71389262e0db8377075e0eac6958d2920b925e60dd81b512df0dec16f451f86ca0e242c1851f074924860db81bb2635247e3688bf092034a742d542e793760b9c4c58901139e247c4b749019376262c17381a5120225b44b7490186ca25e44908901064630824b7c56d0b86175438a8365074a4e6c420896f102e303a4d4c56d06ca0e944d4939a8fe3159c3f8491f8712069448f49b986f626e263dc38918eb161c9eb890e98df0e2493849d1a7be221a4d4c6d1108226a417242e785ce26ee012898b93a606944b6856d24e226e41bd89588f6b04943da477993a626244ac8907070a4e4c9a042e785ce17542e5873913a627443bc89d1036e06ec0da8323061626ec4be4913827a0b7a3bcc56d037206d43bc89591226205c46b92311916221405b866718de25f2489c36510824b8c48947798ada262c48342e786ca06ec0da89d31312274463a838511ca1de442086d10dbe205c4be942d024a0b9c1bd89592682241a63ac989063a2742637c37b04e126ee19f89ba90af0d9c1918857110931a683f94e698cf157c9e14c1382924932607d42d17e304949bd4bd79d1a3bcc1648eb8919f03040c2474f8e9e233c1d34bb7908e21a41d44bb3907e4e82533c3710ce6130467649bb85be04f453349b9837606d44bbd43f05c125be4b789cf12f21b8c4dd496f937225bc36e897693731b7c37489b896c304bc4984b098ba2170c0dc81b528fa1a241384991a84e245a492c991124923b618a83a6804b06a4476802516c2265c48081a512420e249f48b0896c323b40d2892513360e241b683a5107e40644c84b4591ae205c1b686c716c1244e0d2892491db00944768979035206944b593f712251d9e0db81bb0ecd25b61c48924928f0a945a2491d8c8e)) (q (ReplayFast.packedGroup 6 0x70e1e48a4d098e070c27692c716d513b61bf88810af24bcc343879d0f4e53bc5f0856112d613b2440c56118b23102276cae51895070e1e48a4d25a21584962859916a222341bf881703863064979868720b21e743d38703183e2b945e141c3949a13b41e441c18382070c65544ed8ac20ea4445888d102e219427646d5822a32ea276c5810ac2030c91c87d728224974449844b066a2f0c333883728fe13b460f4407800e101a26dc1290f6216e436a84db0e46220265dc151196b1f9400548c9872a0aac18688c921a932ce364811f09d132a6341867d0655326e26385610f7d32662c080eb15a71a745694c7f8c4e1d0262dc36b03150f261e48c5a98b34ffc4b5c817111a0ea21e4c3c9035225aa624c5fd21dd30fe0368172980b1d7c3b2879307652f7e4fe90b69747199c9b8498d87c214224b5c3c918520d9c52681a50ba332641d2883f2032326a1e4c5d1073a0f222e8cc57185246dc4b58a4d0ba24ce45b545d1949a157c2e88ca90752301462c888d131a4edc5f045d18abe293465483a9180a223444b85d10f7a2f8436383a692d731fc2b68a4d018a2f7c1e48ba3070e29ec730939b16da165461f88410da231243338817246250b405b896a98ff0f24526855f06ce131c63f4ca9949a0d9c1d28ca9108d0f261e48c2918ae293414981a30966157ca688599111a205c9a08b6a99571eb443f49af935e4cca654c86915e11fd61d487f528ad22762af859920fe2272653c4c325890f261e48c28864b18cc19287528793068c1e48a4c994b1fb42464a8581d22a12651c21d1b7d327e12e826306b926be446881728891efe2c187bf135d0f2662b83c915893276263942a99374db45624c05870a301264cc389158931763d0880097e331741f443b5876a2fc24adc3b512b5101e1da84068dc30ed43704ac9876a2b22005c3b500151ec61da87b08f430ed43d0487f876a21fa3c1c3b50f0516e61da85b891330ed444c47ad876a1eb2196c3b50659325e2a2914c992b404c9184c938b523eca647c3c309e531fe5d2858112610cce34e833298df223444b86c728913196632924a98d302dc69c47bb86da2ea20dcc1b90f750f2662d83c91749317600884e892ef0dec0e582ab12ed3136979918120b12fee927907f12bd2f8e5fd888c96c321044b0499d83ae0b82477c81711ae23ba2d8c38f096203cc2d849278ce60dc42588cec91bf15b463747fd910e237c43487fc91df0ed41b9856d285a062c94b8115006a47da0ecc1d92486323a3ecc8ef26691ee61eb92cc876b1ee42c083b5133a0d942b087d909620ce471747d98f7215842c087d8876b0ed449349098b022ea23ecc7d9111a2d842cc47cd8e061f321dac7b90ac2242425983b496c312c43dc49cb8e5e1cac19547b98f72272a5a2c36527b52cee1c491608633196c8424277854a0c6413b4b238d061e32584c09b0442025401448b78646238a442c55f18d2221241cc6d120b10ee63cd8118876f10e47e343b587720ed41db88b701d2162419c88389597113c19549278346249a48fc8d7102e50b448f902c93a7162c87b49bd8aa600a41f0850493771c3c82c47ff8b0e1ffa3c5c78b0a2926e6026902a935b00c42ab49a38f1e4bca4d0c405216a16ec00683e693370f9c49649978c4a0ba24c5c3e507c600348f548b781d2262a41ec83d116d2636828832327bd1ee63dc81a5124d21de371887692b30aac4d647c587a6256436893951f26199c3e28eba93070c743d147b98f72260a4c5c3b5076e162485381968f730e244848589076a0edc074936d0ff61ee425a849c931319c42ca491b8ae2246a4c1c1a9133925f60cb887da03220fc4874839a47620e23ffc1490a2a21f43ff82008a63163c92c42238c4a088a199c0eb070e12cc2c085311c5e0ea4199929311151ce6615873892f303d40d0496d9f1e37a41088f588f9b0aac3e6496790de1f5a3ecc3b707721f624b1c37319d925662ba93cf205a049446f8ebd2341254633d832a929301dc827493f8ae61e3249ad4bd27c9053e0a78be3189a1ba462e4931870e38ba495c2f50a223cf2490c7ed0e12485a485d0590f35241e12380b491f30aaca4448f191e2370c1068f0491e3082c1088db491a73bfc10b8f2a9177013c2f348ad84820a3a451c34920bd1ff62af900e8fbf0e243fe47938c322b5402186068ef318643ac86488ecf17dc32d832a8027004c4d046598026196238bc0131305016e009805a8097004c02540038026000a386c01315951c16009870482cf004c0b345e38026242a2ecc01311a5175600988a281eb004c07a45d180261c3223dc01308f5172e00985e28b87004c97e455380261762233c0130aa50eb600988ba8743004c1d0432b80260caa014c01300510b9e032911083d700ec3ef41df892a37aa0ddc37d0e3106de34e81de836b0e9442388691271039e1058f58804b3e3c796820f1e1100867ab8f23041a379200dc1eb0e2e3c0410a8f248027006c4e98907004a266c01281bb0036039c2e885c3036e004c0da8021075e0a4c34580d112562c8c33989588377039c14a899a834f16042d94025804a0e742c880e7003606ec0d581a7054250140da82e712fa26344d442e7873a2cec3bc41a7803600942c8839d0356039c0da82910f3624844dc897d0f262d149dd402580360b9c1d7879b05ce) (q (ReplayFast.packedGroup 6 0x11ee2c881ab01f213c426e847b0aee24e44468817201a049496b815f118a10b40be447b88f613c426e816f0ac203e4807888b111a225c43688170f7a40344768d3f024a0374a3788c507da12742428a42893b160422584a5093912162428a448a5b23b451444f182de11ec6a0893888f705bc50f43b1824a51ba0b7c0f908f60ec40b785610752223440b94e5024a51bc68e44cd8b221e7223dc16f096615842c08599111a205c69943b182de2f2a19ac5610b0248e4061844b28220cd41d8889282df12cc0b780f90ac20ea44468897102e1ef49ff900d024a11eca378bd91106311223dc5610752223440b93ff02de164423d8ae5099a170461e44cd902e2b9446b84cd20a23152266c81719e911ee2b083a9111a205c46b816f0b2211ec2e08c4a88f72fac5ee924b1a610c6618c847a82df12cc2c8816f03551216a2c943d28dd05be24280f90ac213c429685810752222c446889710da205c3de816f27fe52bc8068ae511da2fe405b8125099914b61bf815f18ad13c62b083a9111a225c40b87bd27fe4034476812509e21374a37882d17fd13c62b083a9111a205c44b87bd11da2b9446b8591180634c43998cfd278505be3998397185605bc416913d01ba4adc67b84e307da0ff497f8b23094232a419583510d2a1992242c591035615841d4888d102e4ffca57900d016e04942428bd9099b057c49b86870af24bcc82c8b230eaa439c295817d0a5a4dc2242c5610752223440b900d024a4ffc07c848509ba51b45ec44858ac20ea444688171a62158440b900d11ae4f0c3688bdd09e216443cd8fdf1f6610d43b240f98b2203e42b08be11456285c25585810b322234242881715ca28bca72812511ae0dac3d38a3312221dd41cf86d10aea142426690a51e2d2f86258859122c603e44f38d3d01f2340c2c8858f17c20dfc0af8d4309ba15dc29890f702d2189461591c90f3a1e226a1c59b1a83223440b8ae514952f862b085810b32223444b8be10f7a137447681691a7f30ac5144d3d81f2287a681c0f9143e15842c885810b32223444b87bd035623b440b8ae51a0613744168a289a07288c0af8d0322792aa65548ae5151d1e9e26e857706fe1c0449b87a720b248fa07cc59101f206aa69dc0cf18b109be1378c9d8e5e3272699cc2715ca2f2a698cbed15ca315267ccbeb19eb2b946294cf39f3605f207cc591096603e4242c4d30f3a3f7a0b4c15f0b1e439c4cb852681f312cc2c884d301f233e47ef40f98b22134c25980f902d2166c446815f102e347424292f282d316443cd8fde81f312cc2c884d31fbe03e4259859109a6063c2cd8169111a057c40b8c91000a242c67940059dd2143c7ee852b19ea42640028f470fce20441734c9184120a7a627c2411921121682c86870af2242c95b94990916033c815416982be163c0bf82410732036c35e81691a62535c627852682d3426428682e90b8e1cbc0b482b681f312cc2c884d30f36057c695858f1a6614ac9b485270e5e339c29e854d09ca121424580cf12f240ac07c89189a6716443cd815f1a663e6c038817c9a5716443cd8d2a9a67296471e85c70b761cbc38d875c9a6306642954d1d983a1f5c5e54cf39a3a2b946984a19943233ca698cbd9284a2dea697cc2717962db46194d259a4a292a696c047221933e60af879b06fe315a679ccf3148d2f8640b88d719f22f845248ae5143934ae2c884ba9a4f05640b18c190a8248b2692ca1f16da295a691caed1451073619f834b04e2073414f4d1f83024eca485c75512152c8e1bf86ff164530d637f832a928f0c544a34b95982a2e54a128c349a3b30f46139425174134661bf863b0eb6345e654878c98b3316406680289a2b0d844984d139e8e0bc47b84cf59dd214ac7ee82f521323d1a15ec38905792f8667a8a192785285650a8be113d12856190831b142934462dd83ea8977135425d8fde9a1f160c9bb4c2f9c2e376c0828e76984b423411b829e957f37546ec86a91bad2a5e54b8abe984708dc90f844282e305c40b58028979303a45454bc197822f1c61786e918452f066128bc90dba2f02682d4d71a0742642864cff802605f267ec6d10f361d7a67cca2f14663ffc50b4cf78a7a47b267aca1b1ffe291a679ca530dd2286a678c665065533be1a892d299cf1a1433f832a99c70eb42214c5998b200a2652d2631949338639b87351a25337e2f387ed0885328e651896c99b31c0c82c4cd781d62e4265bc3eb243e17cc2fc8cb699ab0ff431f843c92331a9448c8fe899a71d541714ccd8002511a665c63b0c820caa664cbaf17424c4c5d84979873225e2663c4e30a5133161ff843d0eb214aa62bc26f18ae1e9a661c72b1951330612b8556997f30741998b98997b377473c81051c3132ee96c8924993b137438289cb07be2d7262cc5412315315e341867d139530660b18c1898971e7447b4c4185621af2559c55b0aba2aca60fc4dd0aea49a254bc6e90dba2a5a60cc15900512f8618a89ea978701dc01447b38f6616e22e8c1c3052617425a8c36b26951746542859112d629341e492f3193a13442e84a858346070a4b5c3af038517465268a8501fe39e21dfc0e9077d070e6148a4d03860d942e848818b961d7a2e9c4c907a610fa0e1c1a5038513b61b285d286d3249419541c38386315a15fc81b06c20e1c11d82bf06d1) (ReplayFast.packedGroup 6 0x1e048b98cca84c31a9448c92f309a203fc411876d052e039c326875f0b8a186c381852b11a653c413683ab02f22bd40ac922918c60982469c53d0a7601ca3aec8d9000a1a94484829708c616443ed875d124a234c48584d30c7624da485c00508c6242414b87db0d4a1d7449288d311b232743af86f70e0a332c30d84b32806242a3aec5610eb913563b184d50ec923ee78b88f11b82083479448f1842e36ea46cc561000a1a94484829708c60ddc2c887db0eba2494469862d11b2128c269842f19964da4395853b0a8e15f42958599112222cc35b8667149e09940678d2691b3001423186a5124a234c14b8af5254a2364665872b274623ec010826704ca26ca46cc4b311423d3454f8f7c91a70a5c57a87630eca4a944e585ff00491d76002829712121f6c07f86a508c6164426884b311b239e42cc875d112203ac57a8f7d11664a944ac8f4d0c5a084435b8ddd0ce205e49e58b7e89e313c447888d281cf1cbc021864c804b0094073821304323c024b6c96d1946371410a8f2c94573c5c4b8c9710432082c7a449719ee6083c79449599efa3d343ed82131fc524dea2c89250e09039e0738f249233208c3b191170e5e272c6548717048a2bba488d2110a49242e7bc89189213068c00248fb8866500a46cc583118b2af4454ca7b15a11f6e25987da912716ec8dd4883a3fa14aa40cc2171e2d1f6e2b08a6b0f7e2baa3bac29700091d768688bc88e0f060445446cd9ee2396c7ed45cfa11a432c29544f191e236f226ac5ff139513364e5876288c70ebc002440389a612cc65e427d9db632ba13bc54f0d9a0d720ceca31144228bc13b8a1681f3158447d4005800a03e413e8895033a16442018a3309e20dcc4848a2c880709f42e7846284fb067451a84b3000a118c979819d04fa100a231c59104fa131c6254403984e30c46328c3284fb067451a840301f216442b084c7035609f423144038b2203e420186a5124a06ac38387748807067451a80f92746001426681cd8e06253c0e6853d0a761cbc039875d07fa100c71e44cd833a32fc53d8c328897163c0af8978800b16443ce80f90f361c0c3b680050f56163c1cc93d102be4f344bc427d8faa2062111c577156d00160ce8a350b221e7407c859123ce06ac0af858f236e0dec9d182230f3633643818005089613443978759195209f426680da800b03e42c8879b19b2131c38181ab12b2057c0c784d5172a0a7c10481cb000a0b943ac817b184a520a342c37b2081121629e934c85170e141c38a0883af114c89141cd995248ca0cec591035606741cc80f901b609041bd815f23ce163c4bc81d50516033c14194a9236e4e041388ce70d0a19fc34384f1090a07344e5879b0fb507360af85910a561e6c1fe8882833b121414588930b2203e427881ab02be163c8db86a5124a1c1c3ce92f31106236429384e30fb61cdc67387370d4a24948f381cd033a4ff40eb47dba80e23120e6c15f185607343ed809700fd2366242859101f20a2c27888930d4a2494383879d11064bcc8db81ab0c4a0ffc0eb8685211623120ebd1e706f607340ce8c01219215040eb93810655073606d8c59019e0732383c90b13961c1c0218764918b40045258a550dba295a449c5910356057c07c91e706f61644873852b09c61dd43ce86a5124a220c1fe93f519ce0cac0eb83d5219234ec9b848838b2220b625892868eeb439c271815f0a5633643cd875f0ec61c1c30d832b0d4a2492145c5910356057c07c91e70b1e0a2c26e813d21ee149c3128775073225e406d800f19fe0ba23bac28b0b2206ac07c8223090a1e7426884b10d4a1dd23d3c4a514891e7e312861908890a2e2c884d105151dae04e817c85170a2c2c8879d09623f7a266cc0106f652fc29e852707fe43242a08ccd275d09f63aa8349297a334c90f827c8517164407c81ab02be479c2c7850f099a0e644bc80db09a212c40ea8139279a3c5c381879b05160a0c7be8eeb1d523fa47a6820b26b513362c884d101f2121425886a5148a1dac26687759fd21cfe34e8a12899b164407c81ab2746057c8f391b706f61e6c3b68703279a1cfc06d90c3196e33142a0835d08961cbc65484cc889733dc225476b9496529c9f18a3c8e7f16443cd87030692478414f45c189ba149403d90f689e315d426e85c10355121624284f10b9f16440d580f90aea13742e0c17f0b1e32ec26e813d02be439c84b914d00b614c2278c59109e212143ba81ab01f2164425985cf0732134439f93d10b1e05fc26e84eb049a1e7c0af90e701b614c44bc80f702d218942e081d507b60274912840f1e2e3ea44b8876a8eeb16440d5848509ba03e40af90e70a620a7c2e0d2dd013e491a278c5910356121407c822389ba04f4277815f21ce14c4111817c899b33bc9d744858b2212140d5449d870a2a92242c4b30ac20ea444887d5090a118c07c4485890a0d942b083a9112e1ef4475888d102e4ffc46b85910f3a2e649798cc8890b15841d488970f7a0d9407c895929be0e9223dc61b0a55118e1cc91e702be036c07a80dd027223640be444b9a321d820b7c579000503e607c816f0ac211ec50b8485145e403c446881710ca235ca72812528de28b422584a5093a28c48288a3306fe15dc96b83c308c6199c2669084893b28b450b8125145e16041b58937175228ca242d30915c9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22346328b2d11ae319c368855f073a38bc1c28b2b05564c6c92b82991ae909561bd9323111a225c3de801511ca2ec45758b890396333211dc6d1191d06f6629932916e5059e0b38a13037a17442bf8d6482cf06f42e8828b04762dec2bf816729be172211dcd5b0ba106f614589a91426287c2b0870306fa0e1c1b28981074a049442082e5102e206c0de94af140a26cc11d8a451a8609524d4c33312634b1c59a44a5894a49fa475c23b1355211e5db88ea85170a2c42385d10afe26a450e8a070abe0d9c49849a99ab62dea423c28b108e27dc50e8a070bc240c4560484785160ccc5bc933916510a2e4238d551ac635a4145839d205e26a26b4c55f0ba215fc1ce84c70b32223440b88d7201a319c14f8d67824a1b443894d63908e17442bf8d63142235962b08365126312c44984d639aaa15fc6ad8b87070a17226adc57f1ab5357e9638b32836b0e1c1b281b49ab7131c1b285611261211e4238bb1166a4ce4509484786ca0e1c1d28841108e205c4348d590abe49c42b48a049ab32dd49658a569aab0dec0bf83970556229c9f893f30b950e063968380952b1c240c894f30eca1d7c1578a9489eb072c1bd82df23c2049436884f4929f15e44a749bd8aea26f217bc15705ed2bfe33393d487f30d843b483a510820fe441f901913a216240ca819711df03b403088ee8ddb1bb41d24acb89122bfc1ef8aca9a9f004400681729a9b53746e94d4b80a20f9a6a4cde11fda08547a84d4786960d4418445318e7a4724312853090a30054193885095ef0d0457b4d45856204d493243918556529432591310c320e426a1c66719052c5e966807b087d26fe31e832a8a6733d41d044db86fa53bc58b42bf895a26fa153c2a709b5061640b94d9030a14cc15f4d41a036065269fc589032905be340816e9a7b18c425686b68d6318cc93084950d61244e155891289db15ac2764a6394c61942440c703110127064e087f6847b04bc11e4d3b884a017c19692f68dc704cc09c8028847b1b8c11e47538c661d4c35a86990d2e1b82698c56d24e107369d181cc82db05b40144d278da21d4a43bc31d168906ce26c8876836306c40d988349a3b075401449c189b2270268cc56f0a0d26961b989a49a1f15ac33a80c924fe49244524d0386fe1a0c2f8878c99fb0f9c007800d04ad3106120839518812146319885099eb111c30d843e92b704544ad43f587ea0fdc6554cef898e277a666c2ab1999338e198923899c309742304ccd91ae205c9c74cc9848e3272662c36306c22d020b3c2ab072e05fc35e824306f64fcc0b34cc386a20d0c1714cbfa4fe27ea0b3c70327e24cbc2e58167240932f63928aa4996f0e145ff4caf87122af2651cca3148932963c8894e99474b1c5b240d981b2166a12cc67504b12ea6a0f900e866f0d9c5d4425986c63c1c19b8258913b12f444e4c9d872a41c262bc0c913ad315668f802884b349fc0648258894b12949604c4b86e22fea331c66308a93116338867514fd303e25e87a69367030c0648a048cc7198c1ae46cb8d9626ca5fcc18126b92d161c68b4497c313146074bc9807a450a27ac57f09e9039e0738650972b0b5c6664b4d86f633ba4c6c13b13190ede21683b6860317bc8344225844a0c0224ec3890939174600285d0936b1d5c4da4a87872a2a1a1e8c5e907a125962fe8964873f0dcc1cf44f58ab613d2588c38927b126ae1b789aa89970864265450b842e142a586c38707122a32577c38714252b9e05a802895c712cc3d34ac1870e4e8255bc67116e91c7622994ac84c30dac38e4005800a0a4c1304a9f983201dc29349b3942603cc4f3499d8c3614924a6c37317f5118e2318a1292131d147f8481981e6283a3edc6711491098600281a304c20eae2b08a130962279c07983aa8eeb0dcc5d443ab93ce0eac1c78a128b633aac1098e9688c7399c4f343ab9a1e279a1bbd3f518b10ade5728a1e84c3001414985b1000a1dd4231894d04c20adc48480ff013a025c2598c5923ce05643ed817b09ca02045a6856107524dcc44887d5022602dc7ef84310c0e149c012853b0a8e329215bc5b1000a1dd4231894d04c2068c07f84b310321f6c1d583770d4a249415b8c77254a05944d9817d0a5651648e182fd1f36267467042b792da0084734800104ce097413285f5174e192c1ae85c7126e18640b2816302b244ec46082b690331f6c65e8ddd10323df22d8c0050966164426982610eea1944231894d25e63f8c0d180ff1cf216c4319863501d62e4a28bc2130a2d25360028463034603fc2c884d1153d1efe3df94e112991cee39d852a953f12cc3658e7894d303ac0748a8894c724dc32540e381aa37a206fc0e301be1eb2460c0b5118209c202ac17502f2015460c4a4f858a2c324e5c6e3158126ce29586272336338a4acd2cf0c951ebe26e87ae926f0ff430c852a9033099440c47db83461f6a465c445087e17cc465491989c611fa329c5bf0ca516c62b089190c622b8c53185b11621246657387bf14d1242e39b830e8e77138c39d48d9848602d2469c06d00e249623c0c73506551b3e27186ce8ebb4264923830e82d705ac5a646cf8e6a1b3a31cc6390a0d0986002829304c11b2e07480eb151909de1ae82770d9614a2130c463000a0ddc2c889090eba1a9448c82610c761c5c3c0878719861d7a3c0c53f0dea) (ReplayFast.packedGroup 6 0x3e8437587611faa46cc9298fd91f7e104c5ad849916511bae1cc823110fe18f411593ab01ea23aa197c2b90e062e6c1be8c8324e619ec0b7845704121d0c3b98fdb1ee23e8419785e91062213c45f83d10dd63a944b486b902ea256c4d848f7813e191c3b093a90e3e0fb4057906b02fa1364092900d184d1e262c7815f23ce25e409c8e4305c9036e1cc858f02be036c8f389790272026ca2a44a5894a29122adc55b264613648b446fd997e28b2302c211043a3d220cdc1a30b221e744e381c30576066c0fac591096223da0cdc37d0af21e2437e816f0c0a19ec19581f5112a16440cd84b1130127d61ae82470bb205f24c0c73d1fd63d347be82f31301066e37e816f0cf60cac0fa85790eda134c235809f0c7e066c11b82dd02f9271e2c7815f23ce25e409c89c7057519be513866f258a2d224c0c9f5130228a24facb47258e28923e3c1410f8d27864f392b3150127662278cca9323131c2608a3a92d320dc5a1495b83ea0caa4a6d0832866189c295416f8b7616f40b749438b3a1a7a33cc67913c924f61558c9d00020b8209bc13701e9244e3458d3891d7427c14748d188323f1a455c53d24dd227663f876291033d5c1088de490ff1d6431e82b5065521be77485111f7d21a64b691e5004120de1b785610311208e2c8840f09564a1a31fc63f0c8a0caa0cdc17f0335208640b85610f051f0e44688170ac24acc9188b7488cf0e640bf911308ce0b8a3dfd25713e2205c965925715b91e0e91894d914051cee58e87fd15ad1c8639d8526837b06f452a46d3848e462a360c5bf0b761d02337c4c7144d127e224927483cb059c0cc849f03ca19bc2b08a9d149919be1ba8a4d079225ac2e88a79127a23aca2d8ab48abb2dd43378b7286e319dc93f8371149112962ae84a5140919be4a68b6883cb07940b3866e8d67481c195467993c6275c4f08581189519be00285b993ce4b1c540453793ca4b1c53f44c3948629045fd8a3e880f0dcc2c192b528f2165c437823a86e321bc4af42bf93f6312c517427b8b324cd467742038ff64064410883f04f507960cc81cd9cce12c495e419996f6020e0418167093e07340cc8a8d0b06157c2e88a13098e16644458407203208045c441cd8ac206645468bb10f22080c1458823039a19f45cc8ba51102303c5098b8902921efa0ccc199151a1dcc2c182be83332a342c181e50b0606620f2ca1113ea0a2c3ec8a0a81cb136409486d907ea1ec483587270b71020e24f808302ce0394544837503ca2e742618b310ba20dc499144c3941e160c44e92c5172e128c26187c5172507961ba81e50ba2160c4af83719116223480c925704020aac5c240e582ce020c24f853701ca0dc409e85d10abe539c445901904022244430888d11ae205c1ba837324ae062c645902d052e0aac05b86670da22b845048a7b16fe4d1ca3b8b7d0cd70f0c5f043718ba2157ca73888b20320804446837511ae492c92b82ab170103960b38083093e14dc2c183750abe0dc427587fd128627d41b984c70b32222c4469019102e495c1558b2b071a039411d819686e30dc459689f50b67131c632437186e22fec2d98a0c8a6f27641ba855f267229b42e894e7111a223c3db9257052e0aac52d8a830c661c9418f875089eb12ac2cc42a9902e2d8211dc06112b60622041c167093e2a3411d858306ea2844263859b111640649648b330ba208045c382ab010613d40e58913173d020e5088bad06ea2ba41c8863301fe020c0748e8684772ebc2c185610b2e222c44688912032205c43988b30552174410085371712284c26c84c7055613d457592610cce19ac19883390316062491c8837016e04945cc8449101615e411d848c8cd71b2c0cb42a98b060aa229bcb890bf62e8224fc1670f5511360b28737061e18a429542a78c6234f435a866b0cde1a64153887e880f27dc44642bf94262cd42d98bb08553284c0ccd2c91669059e0cc816703462e42145c579194907961458a0e833307940b38b3711a207940b385d1034609344b48bb7178e001e2b0857f098e166444888b323121f54445886d10d203ac34e8ad31322066482b86b50d66127c15f80b9017e001c04784070bba14dc22687c311561e0c33c86d30e420aa43604bb78afe1d0c5db41e783ce07fa5dbc561098e166444888b30faa222c436881f01d61a744c88a3703fe1ad435984a1017e17745d1c2151d9123460f2816711a22cde0d18a169653158459448d183ca059c0d188d1166d2de67d98ff51e4642f47e74b29898e3b1a503d231191602dc5d141e583ca068c5034ac18e4a28a24c0c57f25922602503c5910f3a1a9434e8ffc83cb068c0b38a350e86281c5ac80051aaa4b445fa84c70ac2166444888b30faa222c436881f19ae264434e81ff146e128405f86b50d6607946674a07a67223ac49e8c330cce30741be8703190526c66898ee893271c3ca3f82671ae9066625980eb13620ea209bc199026d1dde46b881706e648c4a168777016e0494333899293ef0dd49d849ab863a2ed24d4c37b152926065b5872516951d268018f890e923fd2498c5790d0e136a12ac2432315059e0da8b7b036a284c0da816704aa24c41ce85910f3a12cc979859b1037223440b93ff17310a6696093fe85174b1c5984255836a059c5d7828b04aa1742145cd5f06ca4b1c259858115e2)) (q (ReplayFast.packedGroup 6 0x40fc44887d500fe02049d640d98ac204c425880d88263009c54040e385560aea06dc1bd026601fc01382b90ac2036c275813d03ea160c2cb888d102e038c1ba94750556055447f8a03144e1e0c41b838d0176031ca3c92b502860ed40984155857204f41ba9475055615842c18597111a235c27581550ac227e4474838d080d038e2b085830b2e223446b88171466038c37e41f58ac227944eb867713be478c46b80e3a5061dda06dc1bd0ac204cc03f802701b60dd410e85830b2e22344488897102e22cc3c180b701c6294c47f8a0314920dc41b788370176031c09484c3024a51d415582ad144e0e34a3c92b5028a03743d686d30962004c1538a3a81c7160c2b088170f0602dc46b876906e6495ca168c8b05460aac092866701c609fc1b8824f098620ec244838d094607d213fc9ff2496280210ec027037a19e206dc0db0b0627720dec1bd027a04cc03f8027043a0dd4a3a82ab057e160c19792c904fe2d220aac15529b50cbe2c1855f0b2e223446b813d25064ee215fc0270a6e009c2b081bd057e22342b442bf902e235c918902d065e04da10ec561057e160c10e92c90b06165c44688d7102e51148168b4f065f1b443bb42bfa58e29c215dc2d928e908769648b56837b08740de427f8ac21fd210ec5832592160c2ae41bd804e14dc01381a714fa16cc53b4133873a04ca0aac6d1277104de06180c114e903561b28b10811b420c102861d088901fe0138591118601fc3b6813702aa04e40d58393043a3964434827f172a023406a88bd0f0d05560be813700fe164401388c3035606f410e82bf02c6055210ec591004e3c4a0dec76d05560e441d78e59037904de013821c80ff164409983930f2a01fc09b813910d209fc5908d89172904de03f85910f2a0aec01388c302fa0afc09b84dd27721c44197802112da522c325919b0a76186c8c3432f89ba3224898853b2916035215fcd4f28d221a4156807902e504de2c880271186038c0be807f02660e4c3ca82bb065e0afc0b1835f004225b42fa91b90c9604dc147435f8b22420c14282050c3a110c26984b112e90afe6a7886900f2055203fc07f027a0afa03fc02729aa01fa071d1d718920b9203fc561057e01fc25893b906e61664368949e81ab03540718dc481ab03544148f0881ab085c06a8f24865f0a0c5ed886882ab05547c442bb8b22009c46181330f2a0e4415d813d05b2257415f42bb8b221e541c882ab004e47140be800102ca534415d896d1b120a0216cc2ab158e066c37142bf80fe12c439d8c650b0227bc9628ada8577158425887bf29990876a6a89f325922b7a0faca250af6288a0e8d4a50c9d066e0c18cc8826f4f1466141338b22009c0d540db94620afc519407f95ba4b1c4f8402780fe009c0d1859101b605ec099819b05b104ce155940502f6057486a81fd114e04cc1728045246a0cbc89c41338556057486a81fd114e1b0c8be873881b701fc155815d158e05fc0be8125026604e43718979048e1524464835f127215843f5408d85b645fa03fc1a3004e01fc04682bb013e34aa046c2bb00fe164404681f5026e4e9425d408d857601fc013859103ea036c37c8709011a07441dd8647097507d601381a30b221e6403f81f4837b0a044b6407f80fe009c0d181bd043a0aea16cc2e5235a1e6c3b2421d8b223d049d2882c83e71b043b041d183a208720dec1a3057201fc15d80db038608243848743004e16440f98179012a027c0bd809b216a00c481582d90f363bdc7e78b790a2206f216cc709073205fc16c90ad06ba444c12380d10052048ca31937083e7068c03f82bb01b61c2437c80270b2207cc10e83bb0eb6191c41643bb846e023444e421d873205fc00082d9215a0b744fa41f381b6070c38486d10b2204e40e894550f36208c7c48de51e463acc742805907763ecc2ad83d7009a100c51c41bda28a400a0aacde511020874102861d1fe904de2c881a3004e1e6a07bc4d3090d01fe15d8027034616440cd8b9b065e16040de8155027a4cf46ba813703a6158407b85d901a200a44bc809503e601fc2a384050b8a244a0dec5610b021cf42c887990b2e223440b81bd2002400c3a38f88865f479c22540f7877a1b4c05b856101ed066e01385810da215842cb888d102e235c8168d5881ef223440b87c30f05009e3b6837d004e0aac0ae8ac724be435412381fd0dc6119a013c4b103460cbc07b819b0e061e240e1857f0ac2166444688170dfa035c2c884d11c22009c4d98cb681ef12cc19780d70576066c38187890b22134424c80f713a912662cd88970f7a0cbc06b819b0e060aec5cd87890346164426880f7294e1264301909f0d1a04cc0bd80f526f91a363818b9b100a50a41a882ad0d1a4e9c07a865b15cd126606b821f183a0d9465b83a481ef027c323844526fa1d8431280f721250cbe25881a303361c0c3c481c30afe12642b08599111a205c15d8b9b06fa320c37585911062134c1978027070a28a2418c88d102e222c43c809f0c8e1d849d4871f07da02bc835817d09b204948068a2e893312cc24c46eb82aa4c74277813712f2120c36985d889330df40cd870319060aec5cd849902aa4c7480b84ef26fe04dc4bc8483197205e49be44998b36223440b888b10f20df40cd8703190619ec0b7894f05762e6c0d187890386164447b84d324e6) (ReplayFast.packedGroup 6 0x316c07483ef0c6202dc438849f084902ee0718147278e15842ba802701760f242c084f5111a0e7c5ba40bb828e038c08180272646223440b93c7081e15842ba80230b2213042698f7101762dd41b985af2462269433380b724dd02ee53786c714fd009e05d80270ac2160c25892c50b32223440b81bd29b102ee0df80270b064b240a380bb01c60f4c2b084b10b6e403c509888d1122205c459883729b2049405b824f0cce498414a89f2837f009c2c192c9037e29520ecca07134906fe01380e3028e4f1c0df92c714ad02ee05d92c7147906fe2c18926817702ec013858314cd02ee0138583194e0dbc2b080230b22101c0df88ff143a294c3ec89910c62290c2cc8375111a224409581271042218445980b701760764104842683b3009c2c18ca7080e06fc5298023143a038c32889f103b24a820dfc0270ac2160c2258597111a205ca6c80bb016e22444598861004606fc233836f06ea049c0958209194e16442608631094a2414213c427078641dc95844279a76109a233c583194e287a0dfc0e30aee051c1bc80270b06329c0119291143e19440138583194e06fc225c583194e29520dfc1bf13e5101e0718147278e009c2b085831322166444688171ab106fe0df86370fd1100e3da888c804f040c2c0802684ff12f4960421d84fe08721dec4c725810eee34e8a8c87272f8c99143919e623eac8998ed486eb160c3f5859686e31cbc3b1435f8afe23d2199c673188d0cbe01e81ad18ba33ea15fc6bf26450aee1c78b90854f055c6a2425b922e1f5a0a3c1030f5503c6078814704b5057e0c1815e8547305c0978bbe851707ec1ca82f7005109be75282c91fb5093e9b8909683e315d4283850909c206d61f0897882bf15d42ab8451137904ce26e858f02be149c87b862502fe1db4729844f074251645ae816908fe2e3c19f8c828207040c57181b5258e160410e41038346038c09981f10aea008c0e1858f02be137429390f7049e30ac6a2816900ee0f4ca369459137a040c2f190db08a2317a127c0e30266070c2c7815f21ee13740f88531229a04ec09a8979053907c6542857502fe163c0af84dd0a4e43dc1378771089e448a0daca0503e22b8c2c081b483e3038c0998a4d034628d40118a1f049e295419181f0849f160426e824e84ff281425e8b64843b15840118a0516ca2d044b38598836b4b142b08945148904ce0da84b10afe08742b08599111a205c09987d7194508760d181b5096215fc2b08599111a205c37e94af037b26cc52241b5834606d40de857f096204cc9628b73116e2d620dec4b1146a2954a768132836b15fc10e81a3037a038c0ae8d450b2203dc0da856101c605746a284b102664b142cc836b16b2223444b8333102e1ef459a818b03120e9c07a80b7024a0c84369817d16122b7a0dac1a304fe28d40da8a1284ff1644071857f043a068c0de815d1a8a03dc4bc8545049f158401184b1146a331450285990ffa223452b88170e020624092914c81ef15d4007800d02760f844de817d0a9a010404e80f6847718948aa41bd837a2d2a10ec1a30afe04cc10e84b30ac24b142cc88970f7a23b45ac421d826615842bf83bd112e1ef44768a3483eb027c3238237211a110a0f8c561175107961c283c081c7038c0f280e3149507969638b6881c7008c0718817111a16044af41338046287c9638b4081c72b9450f93291681036615992a9061e0c3414681fd068226dc19586ff2831031e3019146804f4b244f340238ac20ae401181e502ce020c0e681f480471644013802301b207c4983824f079215fc2b080c701c5036609980d9043a0f242b080c7004e07d210ec56101b2031c0118027112a25ac0fac57f01c740fc446881713c103660118223018e009c06c80e2834f20fc420881720321da40cb81b10475031e2c1903f004e1644719888d11ae008c0fa8709034e04f410e880b018e2d6210ec1a70b22008c0fa9307049e0f244459019040222342c1821d1695093e09e8c1f13aa191c04f880902fa148c2688444843b235c443866e83eb069c013859101b206aa0f8d3c70355069e2c1903f034e008c111889512d617ec2c1888b203208040ded2c91451069e0118223112a25ac2c181a7111640fa0d3c0230bf640641008b4a81c729c455681a713b9036e55b8b64818f1784619407f85564cb2011c023004e031c54040238b06008c01385610b2e225c3de807f01b6038c098c36502a9038e011807f018e2d643c8828b01ae38844d98b6480ff160c2b0807f071214d203fc0c716b20a5403f40c7818e009c2dc40db86fa1db416c87cc818f147c06385832592292a063c023018e160c3ec92c9148a0a2c51a40c78b064b2452a85830ac2165c4458879259201fc0638a4d131e038c51440c78b064b240638a29072a04c2063c5610b06165c446881729820494964838d28f224140a084b1018e2b6451e40c7911a205ca6c80c7298204a405d81450379008e01180db140906f63d6889111660a9a06dc0230ffa295a06cc29501b5008e06c85610b06165c446881709664afc074833104b6008c0c4814102df0204a214155893a0e92098c1f12951038e1558a870f8e4cb203fc13100fe036c01389e714aa15843b6837d01c6160c2cb888f0f6e2814446881724fe20dc0928a2913e629140b794f5246a4fba098c0d90b06))) (q (q (ReplayFast.packedGroup 6 0x1db40a3819a804f07dc213857f004e157c0a580f7000e164450f8bcb135e131c4b181b90b922f642cc866715360e144468bbb102e235c153815d285a48c48168125016e1b4469c94770a8e06d2013c1f7084e15fc0138561029603dc50f83bd143e2fb45e593ff01f22f620a5c0f70b22287c4bd8bdd0ac2131c0a58bed267231945a08beb0ba215fc99184d912c6096c2c9888b111a19b43348bcb0f361b4436c8879102e52bca1680bf017204a41fa93fb0a25052e2b080f717ba287c0038027084e15fc99184d9111a205c439814b20b21a1c36884f3078606640ff8bca83331724a578339016e471c2249078829703dc2139323111a219440b888b143e0cd45ec40f7839a095407b802704b615842139323111a205ca728125112e1ef446b836b0afe009c003859104f640b4368827f247206648a6898d0a8a13840d5814b03e106660cc88ed17fd09fe2968a3484f730cc4768c0c84b70a4c00340f783ee073412a825b0ac2109c991888d102e539409282a7004e0dac00385910f363e240d586c702ba3234411817d01ee30e404b84ba84b7109c9918a3518de295a12ac007039a009c1498007004e109c991888d102e225c3de857f01f2066412a87d711c60c841488b1a84ab109c2bf8199004e001c14885d713e507de0ff8006839b109c12a8007004e0e4c0fb81cc84ab109c2b080070afe165c44688171a6607fe149802683ef0c841488393163d07364718a4a82cf51bc71f945881d7303419b8bfe800f109c00381a3039a001c2bf80eb02ce2e44509844b004e2ec42b0900f01f2206a0e6c0eb000e059c1c98ba081f3164462640eb800e068c003816701f203ac1c380270ba20a5499140eb81f2001c0b380270ba22214618877301d506660e68a3481f3066400381670572009c2e881f7073a0e1c0ff80f9000e059c2b08361108d03e652b84af01f107fe1c385d10afe15844ca81fe83ef001c0fb81a3004e16446268c3283ef001c0b381f7004e174461988390805066600381670572158401385d10afe06641c389950ba215fc2b082be83ff0e4c52541f78346001a0ccc0270ba215fc00381670332068c0e6d4a1183a158413f8c5a8333068c51a40f9946a287c12a8a54810705840fb4007884e15fc00381cd0756131c0cc80831536008c09e89bb15a215844b185990cce2234448881711ae2184918902d016e1b4496d934728ee29ac3358ab0810706642bf8007039a0eac26385910ac21664446881711ae539462d8125016e020c568902d2656322a041c199039a001c2b083ab098e15fc2cc802703fe2abc44787b720b212bc3688acf064a0a5c5354007884e07341d5819901f2020c011837b0afe131c4918ac32646222c4468879102e235c0038ad124ae164c918942d19160aac37280bf017219a40728aa4800f248c011824d19b2001c56740f9875606642bf84c7158603e454d41cd839a119ca6883ab03322af412d88a91326009a12dca9b04b62af20e6c19907562acc23394d104f6222c4468817039a020c4368c99157907360e68a9a83ff2c344ca41cd8fae2af20ccc31903fe07341c78ba107ee2ec40cc84c70abe160c2cc836d111a205c2d786670aea1644918849f13490fde0ff8591004e3c4c979438f8332131c2c180f88633326c0e6c1cd142507fe0ff8c9b0332160c12d8b98857f287c3d38d1483ff284c2b0838f0d964ad20cdc37b03360b6415591c5158e34720a5c0f501e21762072c58109b203941fb814b0a2903ae1b585610e8607fc01385d10afe16440758575096233b4252859881d7009c2e8857f0f7612c424c80eb171507fe01385d10afe0afc18c84c701d72bc4075869d19da222c4488c95146e19b440f886d116602fc0ff84a117461ad225dc0f518b112ce393814b195512ae4f280eb151503ce07480f2894b22343338817134a316c24fc54d18d1126651987bb14590afe51982bf145d119e00280268897157c2598c6f0b31109e2e88026884b18741874407a8ae4fe45fa4403934e309a1e5d2ab02f90ec65608a548753172c3b140f381e628421cfc0e9021f043c6dc819286f3120c8c543758682534a1b8cc310e4a2fd21afc15723490c660cc8b6d17190aee619877518390a561b5888d1092225a12ac36b0ac20d7a127c38d07122fca0afc15f1379087631d83708177151c05d41d98002327a0dfc3890575051e0c08c40820705fc62740f1819a0952041c2b90105038e1a888c0817714fc18c4027852a009c05d8583043902ee07880bb01c6009c0818b5b07a615841d48575111a205c46b81d916e9040e0138a0481e302ec0718103004e008c0788b41028e160c2b08a0509662d6c2cc888d102e2dac1d894e4828f15840118a6f13ae29e4539836b0752100ca3740f18046009c07181030ac202eca73888d102e2a0422b84eb140a2d044ab8b5b29ca316c07883d3024a04ac09380b701721ec4127850910aa1dec1e58fb28177038c2ba8027037e02ec1e484dd0ac216042cb888d134a2dd205dc02701760a542b081470956160c2cc888b20322dcc318802301c606fc5a0888d102e5394092840f0b22134c1bc870b140a2daca2b87af1696208c7ea911b02ca1de42954295820616e20dfc0bb01c615d408180270956103c2c884d326462244430888d102e222c436856100462a045028b4116e6) (ReplayFast.packedGroup 6 0x157459740bb8aaa02ea2b0c5770ac114de30d85368983018c26040038aba000a2ecc51d19650cd61a38334857f17cc15f45d78aba52fa2d6c5ad001503661ca80d8838306b40e045d18ada26922e4c00d0f71038e1a080e28b73052c38645058be6352a255c56f0b16274c26e937b0c4a141452c800d06b903ce07984aa8b6f15b49cd45b3a1ee137448845af8a3605f22cdd21102f906ee84281bb0f090f264b581c3253e0f222ccc4dd0b8243dc0ac815e8b2f1cac66345939dda14447f945918c322c4a2c1c4c903cd1606331855686f302bc22541ed80a648dc0f64171a18e424c0b8832b089e347c014824b06f21c720b8c6cf0e6a3b6c95b845102e115fe4559277091614a422787808a43146c290847e837b06f45b24109a71a04246d48df28af729a440c89e28aeb24dc95c45698d3a2eba2b0c6fb26cd126624c808f811e111c0f044b7896e07822afc2330ca1117e22f8f628abb15cc005455b8a9a139446c80288a7f0004852921708d2394a0a3c14712c106d642b8389063a06d21f7c3ef03c114de217930c87630ec452641098212041c6d2444b888a112c0f045358806380c22d8e0482ff05fc2ab80b1034114c6a5581e0878b0f140f0451f81622f0a0c5c5750ada0dcc40b88d7134a062c645854d15fd078628f81e1182914b6061907483c306a40f04147871234c441f88412032051a28fc51f15624d3c51e41478b120e240a3935e8a3f06940f0427d8ebe09f43b14507872a00c427ad3d10335136e29e8f5a89a3162c48044c78ae6304c84286f5068633c209bc13718ae277a1b0c3e717ee0f921aed02b0bfa0eb4419844f07cd09560c681a31e25063608c81e6829f0d949e18c8b0da2199c38991e1024a06345a64027804e06a40a74027829e09540d2802684ab2fa45e083672072286a0c2c36b06ca0952077c0ef030a0792059c0b306b906161b0818488bb2c240be418581820612225d483089611746e741bd849a03040de44c3897a266a260c60f22b512f6496805126f512ee6f686a91bdd12c61f18aa11295129637981d517050e1e0ff838701dd09fe5ea831517f9096e1b293ff0312096c097827e89431a044a8449f808e441a24dc40d07ca011c0be44998c9633d432844679eee119c7c886af1f19119e7bb84670d5a3e2a233c6ab1eed0b861bd82af0df20b8222ec4171bbd112e21188d0884f1aec3d9440b867e5022202c5731a05100e7b38f7508ba38221fbc69d17310f0634e8b90877b0e6c0ec43b9a4e60f948158c8287571e3c24d439986e230a21c9c4c902990e3e2c48b1085ef06043f78d0905ed08e616c91c481cb12fc11c405f81ca009a02cc05900be39aa1b7cf451d9614447b04333a13e250a06dc0db0cea0cca1b6cc4514ea19cc55d43378302152c2a88183153e00a219ac35500020b7a192c7612382190c4df400b8016079a18cc89322d90b06157914885530aa4a1642bf8872011c1f442bb8c5245f214cc76d297e51fc81e4005800a0ee20a7c005029d0a5600287c08233001408c4293800a207213fc005187509ee0028c5084b700145e94255800a2f1211fc00517cd083e0028b2483ff001461641f7800a310a0f3c00514a107960028b7083c3001461b41cd86de233a0dcc327036b1e8c2c480f883634f1490941a79e0a3dfc1078f2a80d701ac9c341998ec21e5a0cacce326d9056e7df8ebf1dd105362b9878f0b55052e3b78771065504ae2e58ed0824f01c420540ef800a2eaa053c56d06ce1da4a4b9161130a078441f88410db61b9c3348671103e06c440b942d024e04ac1608835014e032c3e587a1047e2264077869b03cd051e477819482071014929861b0ec503e61c4856d06ca525c0d38b1081eb0c9c420949681d70f4c9b7877b0a0503960728a930dba2a62072c6df1395031648486d1113e1d147f940bf88f24882047cd4d011e3f5420f8faa811f108ca5b40578dea1dec8b9832a804f2a5c56640238aca49c2005c0050189001e207808e800b109c2bf81030abe03941b3814b03ca040c2c880270046001c14987730f3603940a5855f0482001407c8399028e063c213857f06f6261c07584c712c61664333888d112e1a1440b87bd285a48c414883a7017e02e4581832724ae302c1568a9501ea300c0788c590252176402b800b0fca053477b414b804e008c0038241000a03e41cc8147084e15fc51483850f510396081855f0ee6009c01180070482001407c8399028e109c2bf829306f6164451a899917ea0aec26389630b32199c3368669111622343428879102e235ca169231205a02dc05f80b904e200049e880f501e217644bc854701ca34e46134103884e15fc2b0810306ca056c1c2814b0206056c1c283650ac2109c2bf83c1004e008c00382930b2224c4081815b070a0d942b084270afe1e9c717415b820615840138023000e090400280f90732051c213857f052616446068a291262131c14c8bfe82970f0452b41038ac2009c011800701f20e64213857f05260dec2c88c33146a1db40818931098e4f4460e94a10b32223444888170faa5044092814b0e064f3438982e501ea044c040817d02b6099494c80e30a7e136a0a5c0270046001c1498241000a03e41cc8147084e164439e879d06e2400a0a3c37b1aaa497c0ae88a70c224f9207cc0270046001c14987aa81ef)) (q (ReplayFast.packedGroup 6 0x79c2b985ab0946239442187b7108a22cc18e83851236178c35a86b713ce1a6434b86670b12466484386ff161e1b4450f8143028a03b43a682cd0e46070207ec3851a62295a077c385130500160d18005052a079a002c1a3000901d6262811280af325c0f8400580ae0e040f3818d000a46042bb815d00ea07fc07780fd074e210442288170faa079406081cd096a05bc08940fd80ae0e042bb807502ba002c11f81e50642096410781f725525014398834109421e32077c0570702079c002818d230215dc03a81ff001606141c383a510820366077823e80eb2c8c1bf878d0cfa32a409585cb1679015e0f381a3052a0e5c0ae82b3031a1e6c03a81a10a76151c02b86a501fa0c341ba830f06a203640fc829e81b303643c68665186903f60d181e700ae0e5c0ae8075034214ec0c6829505661e6c398875501b21e341bf829c81b332a414e4057872e057403a81a10afa0634615896b03ce068c005829505661e6c0c281ff00ae1cc43aa827b047e136457288170fe621041d383a506420ce41078539280a07dc1a084a11905015e0c68375061e07ec95481fd0a8e14ec15090f100ae345a03ac18d0346079c3cd829502ba0e5c06e80750b1e1ccc37980fd03fe036461081f681fb4bfc1588d050e66300457a8eb715b101d606e81e70346002c14a839702ba0acc0c6879b030a190c8b584e9033e01d4768862303fd01d61c3876d0016079c03a80fd02fe15642bc81ff074a412c12d4643831a03740f381a3052a1e6c0ae81ff0c460a0c187462398421d5413d81f70ace12d482c8ec703c9181e1f5808e8b033ecc3c88de489f713ec90e44978166160220acb3f1006188a176c57122e1024674187471d01017611585f50eee017478b85f30bde17c432285bb041202447ba8fa51fca3d2c01f920d10021a9c17682e91ce2419420a42ed8eee01742f780910be6191411a8782812341942fa877700ba3c5c2f985f10c8a16ec2ed8209012245dc1748a592422117c1768f47082a395473986a11c6910562608fd885db203485c8ee3049a071c01b8f71058a532c70a40918eee17cc32282350f11017602e86430c0d017632284d30b52191426985f30f2a17c432285f3242201742fa82091f6637947c490011e463bdc019920d10064ba202ec5f30c8a01743c5809109a63d5c84c879481231e2c176805d8c8a134c2d485bb0c8a125c174864321ea17c42fa85f30412017404886071b8a37bc6e68db71ba200fc9068ceb1001024611a8df080bb021c02e8fbb082a3f4a02ec05d0cae3da47878f9f241a2004353809121c23ef417586528caf017420a8fd11ede3c54307866f2419125e321864521ea17bc2f885f50be6176c10486070cae3a142fa85f30be2125c043900100c617d47c48f23241a0b1472d88011d9a0bac35386530982401a24bcdc51bde37c46e68db7098200fc24b46579d0a1e8c6f78df11bda37346db803f0cad1e8e04390011e463ff432b8ffa8f430bc477b479989a61e566f28c930f2310547e7448da16e42a4246478b8c8a43b2327c6130c9d1e267d08dd3082a3efa3c1c7831f491e1e89192528f073f0420a8dd68f03107c6f047778c8a12b23bacd4b09fe1da62dd87458dea005c52c47398e72149239dc84129191ce63ac844a8e530ecc2d947279ade108c6bb42c99d420b247e147138b52023a388c7c518391c3625388a5107a1ada384c7091bc11c2e1c486fe861702bc8a8830a8e1310647e447078f1e3a52381c39b0e0d1bfe1b286f886274264929910b1d7e0c4a37ecf3f01151bee7d684211fd91be69eb8154816702cc2ab4535883e3eb222fcf1729c600fc6e344038806117c29a46f58b7a0f7c22a46eb9fea108c7ef455d8dd61572379c73302ca33da375c53d0ade05a40d5455d810a126e7d98fdf083e37920b4c1691855074629e81650a76002c29487330ae215bc24d8527089a15742d286eb011e26d40b282ab213252a449a833f04620742375c00b02ca12a2373c5e30ea11b9609284588dbf112c2d48de51f9e106c7fa46db8d864b7a36cc77b09091b1e41994228d83492429646bf90de3f7234dce831c6e1444731468d85863a9a342ce6d1cc6105c73d46799cba398c2098e7a8cef386c70684131c1d19d69bd94b91a3111b6056846c8ce713643ff451f8ade137492c851f0aad11b623684548cdf2004353920a8caf06b430784c10cae203440986e123a119ae2c58e528cc7136c2a1464f85ce0bd439446378bc612b480544e78b1213640a483ef0f16139a31acecf1ed614447c344f5872a13d2318c6cf094114ce2f186b68a0712dc0afc5e31fa903ae1e9876d01d6057c281844f012e14ca1d6c61f0759043652e89e9021a2bca308c1830302004a301c04706c112a629e8cf7248e150a086c0c301d212a408687d10fa6406440b81948a0315bc28044ab8b1612ac92c440f9ebe3be417a9008879f103c1e743cd881e0f321fdc40f07f5078631a81e0884310840f0408981120782043c08703c112e625c81e0895b12b40f044c5898a078220fc41f03c1107620e81e08837106c0f044198832078220bc41703c1105620a81e08827104c0f04411882207821f9c3f303c10fc61f881e08847108c0f045e38c62078202bc6ff00ad0e7e2c4839e8b27164c7e341bd936606f2252c37b094906c63ad81b08bc3) (q (ReplayFast.packedGroup 6 0xc26264800486031e3c00242ef8b56001216ec5a900090b6e2d38004859b169400242cb8b460012164c5a100090b1e2cf8004856315cc00242a58ae2001214ac0050b5205a2149c0050b1618bc3ac85b284f71bbc00242718b760fa212dca8126722b4212ad037227501ae03590b6847f01c48b7423d898a12dc522420f888614c20ffc5ef009507ee1058db083f322ec911876483ef00fc90141e79e7650ba0f2c6df000907462e98004839b00142c5851e800b00140f341c1835a17ac213920c830b194402e86488267010c2f8875e82333c7426640d9a09e015e00691aa800b095400281fe801716141fa85150966144a002c119073a1e6c005839d030a38cc00281190f3a0a4c1d28b6f1082205c0fb823f15ca12d413d8133230212bc4b581e501b2073409281c100ae14242698ebf07de42fc1648f168383460499e41b980ee42a2058c0b10152231a0d5c4c5077d06363b8835906b60d1c2ea893c82e33654918416f89ca150a027c04f0ed503ce013816501e605bc0d2858b03521e5ca6b873315ea0ff41ff86a5123a14a456c8647013e153c2a88713093e46f42fe80ff02e105be5de80f3831a06a414f8027031a06940b28ad9024a1a9407f8e851ffa03cc1dd82a90781059e0c181810051057687c8630804f059c26980270b52059a05dc65100ba05ba013c02702ce134c0b380bb02ca274c7c0892d0e6e426452c8475002e057423480310cd50576496937b097a162c01881aa804f059c05d86cf1a0a059426981c102ba05ec3ae852b0e6e133c0a190011d663e247fa82c70e9606e401341c182ce05940e081d10dbe1e540f8c49f2945074684c890b14b107060b380bb1a0a059400692e51f3607040b486df1b3a426449a41c1a9461e5484c8143061d06e6250919882d3379464984211fe9059e0b281690372059c2c5862f09a2198c2d58737248e15c40e88a590aba00347cd8361011d059e0b381b982d206a40c6416f8286109432441699a0a05940b4852b02de050c225416f82ca05a429580bb1a0a05740bd8143095a433c7ed8f711d4a0b1c5f5416982ca1d7484c8165061e426439b851914b205bc0b441ab881a0f9c37a84fe82d334140b48f130b4e06a4047873701761b3c0b2879703560dfc68b41ab85420a7411b89cd217d05be68281438ca2017483440bb82ca02ec018816f0b1616a40a189d324b21cdc9238a59001a484c0d1c08f06ba06863938c78828705940a1852b21320c3a0a1c0bb03421df40b785a90e6e484c0a1924714b2023c00683b8828702ec0b781a10e6e484c39a877d0ef616a40d481a51a0a05942a1844b0a9a05ec0bf81432932486c38c869f0bfe068c06b89fd17be010434280a1052215ec0d581b5898a07120d5c5031489068e22581a3261609c41148d46834706f433b41a1817605bc0d48d050f2d067e0748ac282ff011c1dc416f81760ebc0b3c005035502ee0c68d0502ca162c0b380bb0ade18bc87b925903521cd439b8997213205f409e8af702de1c545f28b77046e41940bf90d5053d05fe451829e82df421425084ce8177059c682816502fa06a48ca816f0a62023c84c85a5061e1cd439b8a591f360b6c16e93e5139a0d2c1a6834f224602ec3b3908b0b7a11b4138829c82df05bc0bf83010a5505fe2f8861b0c9105be2c5816f213238f41878f9b210e26d20b7c5f10a56149c39a89b50a7a06ea0b3c16702ca162c3ae85270a9a14ac39b87351f0212a4682816f094242140dd8341067e17f4184901120f105be0b2858b0952133c2d5416782ca1d747c08d050d2605943ae852b0e6a0744226858b0b56341426781670942421a0b3c1650b16149c2a8854d0a561cd40bd83351f020aac84586c726aa17dc19f9371202252a20aec17b24f60b9419f8ce92951050e1558143089a162c0b292e524f647149a88ce927ca0c3c86a834b0e6a212c19586a50eba503c33241438b16059409e92590eba4b92095cd0f1409044e1c48d4081f33fd4a758fce814f0d9405380f90dda287a07cc36503ce06944f380f9140a0dec9d8873a81f3079c0d288df13cd029e1b381e70746261405388410dd2287c9d881a506f6279c46f8a04814f079c52583670746210448f8a4d022609340d289e70b0e029c07c411393a2281207ac1e70226295c0a18a2901ea04aa0a1c38906ce079c17789831082247c52540f58ada215c50f837b055625dc92b80f513e504ae52b81e7140a06944f3812b145205942b689e710ae287c155838917664064231932d037227ca095c56d0369044e0d289e681fb079c0d28a05145203f44728841102e0d8c413831d070a500452281130256287c1118a4b0ace53040929161016e479c4f3883f2032118c2c484ad0dfe2c3c0a080dd0da633fa095c31d047a0a9452581670959044e0f389e714520c741c29401148a24143b688e510861edc42288b31082209c41f882b0b160d8c0898a1f047a0a9452581670b32178c38f86b50b121a5c444874d0d322c3c0a181450dae1b8407681c115920b2a089c1e713ce28a418e8385280229142b988e5108a22cc42088170446292c2b39161298202dc09281130cce175c2c486ff028216a402dc48b1156122495b844f00b6150a089d2610d6e27cc31685e30b06027c56c8e650a46112a07eca0503ce28a418e83850b16500407e81a5148a) (ReplayFast.packedGroup 6 0x13341ae8091067200c40d8850309a211940d0800f001a095c419409189ba0ce4048946f06ba133401881b107c21664232862522ee068a048c38709ba0cd419c817b02ea04f409a90f7012251641e980eb105e023a048c1750a020ce487b8625027605ec1c384dd00aa009c01881b10346068484c82e9011e13241ef844f0656419c3cb83b9067e0d0c728828f1849015619c82b305c60d5c02a84dd28b22d741ae8031036211fc0bd81a080ab0ce417182a505de015415981a908de1db4343867b0d0203140bf8091140a044c0a08a63126e18fc56c815d0e42138c1ff838f0dc6067407e8a54812305fc06282e308de1a0433d86870eda0ce415282ef00aa0acc0d281a90122298c49b863f15b2057439084e3080e0ffc1c787f720321b8c40b883f026234ca048c0550b1203a40bf80c505c611bc1ab82b3034a06a40a0816302ca06ac12780910e1630c2127c17902fe0b8c23786810a3a02bc2b641ab8cf61a1c3b682a5067242a45ed83370aae138c31f82a082ff0314171846f0d0e0d5c02a82b3034a06a4013847b028648440a0817902fe06ac07484ad01221e245ed927283572814089c589022628d20bfca55049e162438581ab01822d52062c33905c60a94177846f0efe129c258817f0a72129c1ab833905c60a94177846f0efe12c40bf802700aa0acc0d49177248e0f0c06284c3016e093ca138a548963129c237876d05c6112c04781a124e6148424f44a788de1db417184a728e6112c047857709420ffc1eb90d30a41129e171846f0d0e06a404f82a088e72f0481c8a1888df0b8c0d48339054a0bbc159879687870b8c19c854d08de44ec690861b011d02460488e56871f0a940c1905a86af0ce417182a505de0acc0d4912085c703bc0d48c1d035203bc51a80550cce0656296886310d640643f9819483ff129c0edc4b5148903d614887ec81df03bc9a7805481df0acc52a80ef0566291412c8a0506ca0ce415882ef0ef6015407a81ff03b60b8c23d8ad9024a271440b8841057a287a171c14102ca1624588831d1451076e0ed857283ff129c86741db8282059450a838e81eb1a0c33e833905620bbc3bf877b0566088c9e683eb01ea12640bd817905c6298c15790cf065615d425b40f58d06088c19c82b105de1dec9e683eb0cfa1dfc15991e103960abc172832b02f605d466a84b081df0acc07a8a5480ab06944f38055034a06a43338aaf157a1b049ff4055834a06a455781a513ce13cc15280ef056606a419c83c30bde160c2b681ff07fa0ffc88d91b50b0a14a402a855709860d341ab906f117a4e64857828e80ab05d4228847318320154a4881da8b0b0acc1e180ef09e617bc2c1856d22360ffc0ff82a5034a199c19c80af02fa16142ab845108e642a4371810915360c8c56745859a1a3cba2b6c2a50672149421f879f08de120c1eb814b0ada155a2c1c33902f2102429343c386720a9417782b3034a06a41e1456d866e318a279c33901de0acc01881b108ca135c0d0847f011d135e19c92471a411196269817908950f0e3cb877b0b0906c619c818502862672077c2b3034a06a4333833909ae15342a78551088613742718ac30ada162c01380ef0d0e163a077cac301de27745558aad0bc61b742628fd503623f6a077cac30786278c4f280ef13b50f0e1e18acd154612d42c143c3958615949c888db10ea36bc23280b7024a130c1e192170d8e0b9402f84f28adb069426e8ac30566199c19c856d13ce2af42c28567018618b4386458b8b160ff40d484430566138c2c6458b88860acc0d281a90b1605942cf86870f2d167e26e8ac30b1f279c5578a81093a1fc22c5c58b0886138c15981a90ae2163625087968b17137422182b3034a05e404f852b0ae6212c2c2c9e7159e12d4867456d96a63ccc15882ee8567069419c814d05662b441598585067205340d4934f18650ace15985850352199c2328c8b024a235446e90190faa101c9d6816521750ace2c28339029a06940d48667155e29ec2b6825b157a16541c1849d161a059428682b303fa339a2c2c339029a06940d4866706e7295c1b98c8b11c21ef451a948d13cd160e18e8f708af7137426645799ee23d9420f8dc28aef112c047876d067215c41eb83ff0942434c48c45738bde298a2b8c93728e515be0958a4489630ac4258808f08f706140a1847a8abb3fbc7ec84171f95156631293c50189150e7b58f7108223d9229cc5391f423e7420b8faa8a7314e47df84131fa914e6208841d1f8d02c678b84111e210016058800482df05bc002416982d20012298c7130009016e02d800485db0bb40024405880a001228fc7070009140e30180048a033e0400244db8cc60012269c543000913462808004899b3c8400244c98cd60012263c675000912ae25580048987422400244bd9e3e0012259cd19000912a6935800488db246c002444389b600121b0c3610009109e2618004884b131c00243ab875600121fad27900090f064d1800487270e4c002414d829a00121dfcc9300090eee48f8004877324fc00243a393a600121cbcc1300090e1e3178004870b270c002438192a600121bac92d00090d769bd800486b743fc00243599b3a00121a8d26d00090d2e8638004868f43940024341918e001219cc58b00090cd62b78004861b163400241a9835200120d2c1a50009))))) (q (q (q (ReplayFast.packedGroup 6 0xb9436881c7188e067424e85b6838f12fc7eb8a2b0ce22c9a0b5d19f02d506ee01394d7237210f20b5c17b02f200fc4a6816b004e004c051861105d605c428781c71d5e3e0c778803d022a08dc218852b1f96189c03381ba846f143c02a8fd91fee179422d83cd109a1f840a8806100ce39fc15d8fca838f05e401f894d004e071c219843100aa08960e286ad0d563fb2068ce071ee2034472b41c782f200fc4a6817b02d6009c0098611035214ac269943506060bf42a6854f0506071a0ebc115039b43cc1fd41c7a25e241a0ddc03d022a05443f187e50fba0cb442d8bc90b6a06b41fd8f11044a3f320b8c03f02f205ec2878f651daa3a7c08a81c7039a253401381bb1f3a05c40338faf02a218343f2885b07f505c60e6803f051a05c20ddc1cd057606ea0e6c179007e3d940e3817b1d3e3b5408a850f1e6201940a887e70fca204442d839108123b54032850f0a563e7430a83fb01cd071e76a82eb05e2253479841bb9aa605ec74f81791daa3d946a8803f0a1e06ec1668431004e52040d590831e16448c798820b227e3ec20ddc17100aa3e847d786ab1f5905c672e803f02e201041df80551f423eb40bb91cf0d5e3eaa0dac5190c420ce496c869e82ef0154020803f02f214ac26984db090a27f4050843d0eb246e20b8ce0d01a20efc7d040e584264c12068c4a3020e0154244821f1489032606880d7015a12f203ac36501c9017e0078017014100fe0bc817b013e032422b805f039a0b7403a852b041205c404d82330eae3e6480083bf0bd23c8c74d803f038e201c77283d11d6505c623d809b877e05147e74075812a026c04f805f039a05c401480c905ba128c0bd857b054a009c0bc81a503520204204924714b21d8c2e385bb00ea06ec979847d0e92295414e86d301ba04443e887d32032205c2038ac3265229f203aca590b8a16ec03a868b18b20a4407f40758812491c3b18a59278a156484c82a5091a31640bb82e504c201d40aa8841102e33e203acbc1081e2fca02fc09f012a026c0bc805f248e29641d1827080bf025404d809f00ea05c406483390b8614fc97882dd054a05e40bd81a50352140415f902b0f0a017c62c85df01fd017e3b282e504c24004239805e80eb0254064809f004e026c0bc817b034a06a4040833900aa075c280852b09a605bc15f83e9242e40ac455802905ca02dc066865320ca0534130807502aa06d451a40759a4a21143ea807483af027c01880950b86026c0bc817b14b212ac13841cd80aa032404f81790672121426b852682e305e40b841b188263f3a0d5c54d09ad05c627284d702dd05162098ff48193032404f84ce819305ec04f809b06c215ec0138095041205e40d281a902e203240d581cd0362479c09c802901463e847b88ea51dd204540af8ab917fa26c40a28ce9065e3c5a0d8c57b1ee23a9415181b104fd073604f84c5019106c619189aa819305ec04f809b06c2291411e817b0af603247d04171867205340bd809f01360d842bd81b1188e027c04d817b06c215ec11e81b100aa009c04a8081148a06940d48bff187a2af460e894711be2f645b2817123ce072c1bd8541282506c60e681b083a70ce419a84dd070e06a40bd8d2101224c9431c41cd813e015422b84b70ce2024c0648fa483630ce40a681ab14ad03260d5809f004e015419c83c514463dc40648297145e0c74523814d0fb63f5a064c45701ae27fc0648e10835708d404f80950356115c04991750a7106ae04f84b908ae01540d58c09018638420d5c09f0972115c0498209045e3c5c0d581b1213214e20d8c4571fb2087c7a38e6d01ae13041268d0a83573e9c7d286a91f45068e0d190230c0d068e0e9805d046d067655393e117dd04e605580e38c360612055c13928e204e405591e70122015419c80e30c32240c8e48143223a1c842eb819c81c7069409c80ab23ce024402a83390a56149489d814102f2058c22184e303463384221910f0f2e175c3be855103560e6c14f86a501fe1af48b980e30c7e26e4242823d0f1106ae67082910ca2232c24c81ab06920a1c16f84a518b2487a0d5c5d70d7a0a3c16990b71705068e88787970bae1df414e82a10462118416f8349034606ac31684b526d606c20d5c8b903561ef40988b5883631994147863f17b6528c3c441ab915e22c480c8817080e4ca456141a3940a044c4f3419d813e058c21f83390a3a26d4172921f071e393a09cc0ab067205d429586190e4102ae04880550672009c0b2844d0556134c295853d0a9a15440ce817b027210fc2f985b907d615fc531932d01561a94903419d889a0594a388ad90c9505fe19c857b06ea05d409e882f21ed057696c871c818b0cd426881a1001e3302048c4dd066a0ce404880c502f605d409d90f70a0218940ae8031036206840d19123011e1d14213415d818a05d4280833921ee189409d8135027a05ec0488387066a01541ff85530306057404791bd07b2052c0e691230f2e114c056877307720cac34f8e5106fe1ae42b7810903fe2afc8678f1716c6142c70a415d8306189419a91fb06ea20bc3b681d70741031604884dd06ba133406283db02ba47ec1c085010c3205948e4415d89ba13340628465085a0574291817c82bb0d7426e84cd0bfa031423283fd02960f6c1c38339074630640c1883308a60e843cb40c589ba) (ReplayFast.packedGroup 6 0x7367ef8de508323f3a0e3c18109c212020e0c03103ca06842408056837713244bf41ab9fea3ecc20e8fde833b16ec021818482e337947fa84211f65031e158908480d701ac7b540b181623dc201cc2dd00aa06740b882dd037643d411e8fd905ba06740b881bb0356028c8928651018e0a4401c83f68377067416e81ab01464434015923d214a05c43a183010eb60c64104823d1e2e05f40d28d4f05d61b320d5c19d02e217bc3bc82dd047a25ac0bc86be833b0b740ce81ab036b00fc8c941ab80ae023a0cec2dd00aa53aa058cfdd1fb63d1c30981c080730b740b885ef018e1de411e8185049a3f7470888930ee61dec7ed86bb0072028c6e990a5154248f4a718f1709d609bc3784039a0da157c7d08543016200e41e282c50de105c616e85391a5a0792062ce0f082e386a02bc0c500ae38f2062c171134200c426e8339066a06842ab876907ce352c00680c482e302141f1809307ca16ec848844a82df0694a33416b80be06948104151814603b41ad81a9046a4572076c0a300ca028c4b582350ca205e43ac84ad0d7d028e3c480a31b9210446e740e580da353c05040e18352070a06fc1790c69028e3c48419083e3e72035cf7f08263d92034c339183214741c7406380c63b32033ca4f0d1900fe0bd8179007e019406485010a56134c0b7854f0aa2138c034806b00ce028c21b801300aa03447888f3d076e3a8c4a69435060600ec17594d7048e132c8ab8fcc81a3475c90f80cd05d9028e033806900ca05e401f80c9004e253479e406780d601a40328179007e032428082bf008e05ec0d280671d2e028c9f6921720560b947618f4f1c963bfc08a81ad00760b0c7698219100e27a406f8a5c814705e4032803f0192140415f806900ce10dc02a8f511e9e1abc7a3406780d605e401f80650192134c27185510a9e14ac28082bf02de011c0bd850f128201bc4a694350606028401482eb29ae091c051915705ca03847768eab1e32019c08a80d081c303847488eb104320b1427e40e18c12038475c8ef30076132a070c06703ad01ae034806502f200fc0648501057e05ec287806b1e563a747678f6b1efe253408a80670c120bac0e640d1a25606b401d8cb480d701a40bc803f004e25347954069807e0194064817902f601a40358f6a8193011c038842d014101ae02383390a1e01ac05088d300e20afc8158edf1d463f1c43d8fcc80d710b41db8edf0a2e3a8a034c065008e00fc0bc817b07da140415f80691d9e3bb4109806b086e015477486af1ddd01ae7768ecf07da14040d48027242e40ac20b8bd705ca3ba447982dd0ec901a6032817907da140415f861500d2078c023803f02f60694287806b05e203241fd802727da485c068930501ca082c78c40d18b62328471540c985e2078c42d885f0fca204c0a89159022a16c2035c06502f20fb4280816f0c2a01a40d7803f02f6143c74e811500d60fec009885f01461ec401a803b1c0e2f3c782406b857e3dfc20b8f7105ba3e22032c17902e205ac03582dd00ca03440ce80e10192104c77b82f10f263dfa064c0e102f205ac03280d1033a01ac07682f119ba336c0648ede81db03840bc816b00ca03440ce806b1a6e34d40648f6a81c30344032806b05ba05c40bc817b0a1e10c40b780130146038476f82f11ed503860d780690c2a0fec42c87a11d3a3b3c01e81150659034603582dd02d63d5a064c2cd0191019603582dd02d63d5c03582dd02f2019477b40c98356448a032c1af00d60b740b8817b007e05e40d2850f00ca03440138eb3022a03240a887e7102205dc82a81b501c203b44ed41b59cae44cc73d41778ca2039c099888281a301940d7806b02e205e40bd850f086210ec0b780130146032474e8ea31d5618541fd885d2265032601e86d480d705ac0b8817902f60694287805500d605dc0648fd71e8e3a9477489b101a217940329467043e071a064c17700d601540b5817102f205ec28781b5037603247578ef11fee01942f2845b038d076e196880d03dd071e01e8115226e0f320dac06b00aa05ac0da81bb9ea21aac7a941b580d605e40648f8305e23bc2064c06b00aa069424a80c928ce122410f81da8193094420480c8833b527417882f31de905de035816b02e205ec01f8179034a143c82a80d1083a10440bb84951fde10247e541779cf6102473140d19e8e3f647528ee9136239b4032860f022a09d4129815080d700fc0bc833900d6102430b852b09b606ec3ac872080d7015403582db1fbe3fec3578ff480d701ac0bc80d102d600fc0bb81ff061e39944d88c0a82ef05dc30f869f20ce1dc48308475224606ea0bbc3390a9a197c855852681a301540bc82a5097a12242aa92b7036a05da035c05502f201ac15284bd06661cbc95b406b834a01ac810816b0a1a015401f81790676087c0688a450192071c080819c838f3d1c7ea89b104262bea0cec33b02f205ec19c823d020e004c71082db17f103267368e7d0d5e39ea035c6a520ca0ce40a6816b0a1a01540b8803f02f205ec0d281a9001e007c0c1805f048e15d434f814b08a612f40e3806b148a0a848fc88d9033a0322035c21f00d639b422d8e7c838f015425e86a5048e060c00f800f20ca0ce40a6850d034a06a406e89070192067452291d506e6116c33889b114562c020cec0b706724754144826904ee)) (q (ReplayFast.packedGroup 6 0xaec17ac20905410aee0c28309054a0bd415d861b19ce1674665832b080a0c24247835a85770bd406680cf030a0c2410482bb00e200a40d4817b007e06948a8823f0882045c1368349090a158a15dc2f50576061217ac209019207740c2842b054a0c2406780cd07aa11c4175c2eb22a25142175c33928e60ffc0a58c5483db0a941958ce718210776104818503ba0c24152861b085617d4195844f0b3a32c426141dd830a08240f68071085a011401f90930b760ba40ee41ed835200040c28309054a082404781ed07a60f541eb87ed23ae31b48ea929906f60974455917124ee122c65d84490656188431283fd0802070c727892f12760e0c14f893320760a1ca10814105d60e4c1798aaf0b0e30cc9a989c1184d0bce1b283a5107e210480c935324ae2b42175c20903860bac033c10914c24d4c80c883f00ce243c1cc406780ce387a175c09308cd0ba61338265068d07be195892503b906161048185290207ba0c2c18505d600fc0f7c2e9030a07ba175d099232651420c2c2e929d6186c175817703090bae17482092622010c07142e98412226c10480c921320bac310910b22ea0ba400682f305ea340417e906507d10bf619c83df159613740a5848085eb180490b91d515950bce88583390412032484c82f318da14fa175c2f305d611a4104800106b2180402987ed03ba2494195862505ea0ce426485c122010bd60d4897f0412426414f811711460d34164820908d213fc419948685d7082415282eb05e6180402987ed03ba485c8ea89bb115649dc17783af24d21e5a179c20901924264a2842eb8412032484c8d1b28a10ba62fc865885c7052c1ea8030814710fc05142a9960e0aa453242d38fda014c8eb8601243e46fc1bd834b027a0e1493484e124f609fc0be42c5a10645442988866857f02bc679909485770c2404742a793d6065452f427f80f606940b9413ba64e006494a406984fe04ec19c8068854706a4618429b83521e5c890877d26150a5665783a480eb0a5403a8a64852b0e2414a429793e60a565b78b1a851731dc841828b23de437a149c7590285067621d8619033a1932123c243048e0a6a09bc68f026e0db4709428f80f6112a146c5bf254d09fe19c857b07c201a213bc56912521c9434e8b8880d301a42cc4275861210dc8de817c84e32c6c06189f284c3030c55e4057811e015c225416985ba05a4a75858082ef082401f826104120a543ad817724221602130c2dd1809010e25e835b01da186ca7592110085095e202895920b1094e5ac8d0f18390946657867115a1093e2c48ad0846f387c3518e0e846b17f41a591f11a36475424591be828b3f3c0a28fb2844b112c0bc85930d7e105c7e7421f9c22383c20c8da683a701ec827416f85961202093c9fd216902460d480908217285451089ed062e285a04acaf315f62bb458a409381260c9c18d8a24812728c418f8a2080cf30bc083810b1b5900ee6889092806b06a40da84ad02f200fc0e18093008e1afc01a85bb0c32187c1f481a502f600ec9f68e6d1faa1afc10f81e11fbe27cc89a87551e2e405c03380e914b900ee0bd82a5034a17142dd803b204205bc07f91711fbe0a44180868a8077025435f80470b760fa42e2803b0906074c27081270965074e0148c5923161a2c1a183aa80771afc30f8619043d00d60e186bf02f600d411281d30075089602382bf044a0fa201dc09303861afc3a082eb02f600d475281a5008e0f7c56582a70656519c11a892518b20254037918f23aa214c515803a846b070c17586bf16be08241178f17007700ec093c7551fbd00ee01d87430d9900d604981c30d7e011c93984830bf2427c09381d309421d041958035054e19748c58029012a0a8201ac2eb1d4a024c2418e11006a011c93982a5034a1d0c07f905504124cb415591351e2e08d427b86cc846b1afc31c8fde83a7137c36184b2824f0a944928ce70e0a0e2a049c047012634b48d583e70a3e16ec0e98127044b419410fc2250ab9019e0338bcc843744cc178832883df0a5404741e386721ca20efc33905dd045e15088ad053d012e0258051022e10647eb404b809601443848fc0822f012c02887091bad01f69df84c68097012c02887811fad014616e8ffa809701447f6811700fa01440258d7b0c3653ac71e9211001a528c26480432235045e0288fb50c36484476c94eb0a1e045c84c8f3500fa0a940258d7b030a1d0c02191231ff2077c32682090c9e1aec7db875b1f71077e2fa91af1e1a1aec106864e80870ce42cb844f256e010c195407d80a2012c08b8d7b00fa133c29a8fa480fb268419c807d06c2003c0068a5904ae16ec1f18833084d012e6c68d570be6012a0ebc9c90849045e0288dcb1bce17cc30d811721220f9a08bc61b0be632046bd94eb1c7a0ba40068dab07d213242348dd705263b840ef405180a2378205fc117017e1894929807d14b200341b040bf854a11a43c3405180a2075a03ec77508190146211862d1fae014403e8d4900fa3d4475f9253134225fc7778ff908f239f417386fd1c3901462118fd71afa35ec19c853f1e36086c028833509ba155c234876919f901464c590991ea202fc70e83390a1e35f46bd82a508d2155c891851b1ff23bbc17a82e7101e20443f2831125ce022c7568e7d00a209c417441d78c5a1bea062c0c51c21) (q (ReplayFast.packedGroup 6 0x9cc0499011050619dc33c80a5076a026e0bc8eec81273f1c04d92271e9d01167d5803d041e33a411780451e9e0a7c150945d014206bc13982650cf201b433b80a51dda045417881da80fb13842664067858633ec2f682091609006e00d8f9d0a720b740d8401b8a72104c1df4003800601042df820909320f5c146844b054a0a8400d905925e60a6c23880cd05d5006e0208209051a112c152879703be454400d4003808216fc104849907ae17342e391d70fda0a7c94c91d504ba000c93b8067204e11b2033c5bf054a0ba48ea8d1b04c61fb424585552701017e1c0827b296222aa020c185008201f4184805f087a028c17491ac80bf01f4184804100020614104860100a61fb48eb837b019603c407281ed00ce112c01f817b012e184449d948700be024c27a873d19a608d42a3846c812708248eb87ed06f6017c000903505120a04315406780fa0104300820923ae032c3f68053000210e403384f501a1019e0d480410c0208248eb807d0196039418481ed0c3a185c08b8185035201f418482a5034a0104300820923ae032c07281ed0fda18ec05581c30c32185c21c83830736346c93b82ef204e4164911817d0282019c04983b11eda3dec2488f9481cb01041048bce81a30c2435281ef0f3e1874187815702c23162065c07d07a6010410491d70fda0c240d2818501fe032c22580e501a203ec5e88241054a122c2aa8287172a4efa072c0410412346a065c2a500fa0c240d280410412025ca3390a91a36122a03ec0410002061410480cb28ba03943f691d7034a3cdc07f819b03ca485c3f681a5027a5174328892100fa05f2072c1070145032e02081850412032c07280a30a7219448d6802f09de2282072c0cb0082061410487ed242e475c4dd80e504121fb48eb837b242e04f402981a90f2e064401a817d06920d4c2258227231e045a072d21704121fb48eb82a5034a00040d482ef070e4c740e186510d0a089439e84f50d95032e0208001030a0824065860100a61fb490b91d708d204f41bd82dd059203940f7810b19d205e40b48475106649ea085c10b03c905a601f8ce9152a19448e540e5834a06a4104918f0d4a0794283803f19d203940e191b30c6a0dbc1098592821719440f189a881970614065810785ba1e62065c1a9007e070c16e806f87de3f3a02fc1a919210106104804100be032c037861d223e041c328864d22da04cc16e8042820f017c02080cb045a0694104806f223e18740bd81a90612027406f82a119ce3164242835e81bf001481040cb80be01040c2820901960824184816b04120c248c7819d03520a7c01f81c3034a045c1ca80e5122a18d416e820b06dd032e06f80cb0c32041c21c80350ca1041e0d281a905420a7c01f81c302f605a4136826b09861144810817911461a6c18786bf0c6a08dc16f8107021505a60d281a905420a7c0bd84850912519c066815102f2228c0918012819706940d482a101960a7c1958ce70be610141ad848928ce054408b8ccb204d037e0d482a125f2032e2de85c5089e249433f8ad5078e12f202fc04100be061406580df02de332c104816901be00820b7c0a30be60824898802081bf061402f81d10082032c10480df1196028c2f982092262164415281a503520a7c15082410f2e1db482c82570da20a6c05584f5016e11c40e1816f122a0b2c486819f034e05dc1c1849d0d7a0dc467241a7842e07ea0cfc19f1bc608347aa419f8352070c1b8892b10a2302a0bbc1a90386082414f8797054209040bb869b050e336c35e41778352070c35f81a502ee0dc41d891610ace067a0bbc4931dcd05be0d4820905421e5c82c829b019a1a1c15281a520a6045c1a682cb0531037e020820900be332c06f816983520a7c15082851249037e02081850196028c2f9805f0c76052c66582090b220f5c0e881a5035231ac14f82a1124a07b414491f9220605bc090837709d1017e02081850196028c2f9820900bd032e02081a90196037c0e18209061205dc32840df80820c24065850f02d1032e10483090be6017e326861d09e101060c2805f0082112c23c820e808305e40d4803f0386017c020818504120694a3380c500de0284184843d1c820f5424180cb0c6a189ca1a8825065643c490340cb80de06a401f81c3030a082410c8593054243c4313836880bf017c062c2ad034e08648cb405f80be0614184843d07aa07740d4803f0386082414f82a1050607b47208627018a086406f40c5835200fc0e181790b25017e0c281dd02f600fc0d484570412017c0f080c500de0284008802b008e19dc0358eab1e320b0c0d6829f054206948788283049a249433c80a501961f2c3e783b5100e07242f685db1dae0cac0fe8c3e818b0784156409b80d609e410c82131dfa104c77d405f841206140ee805f007e069481080c505ba078404d82ad834e09e678c820b1e9d026e03791d90135031629c80c50d0a39040238107230625c20eec44b061207920c2c2ad03ba18a410482790192061415d82fd28a10ab60d4818504f20f5415d830903da0bd213cc209030a0aec17e81dd06120d041a3854708a20c0c312808f08da0ebc18b817b0d0e09ac8d187970ec209e416f82ad00250c0e0c282bb04120bf41848302862f0ebc1504303811e00fc9ba42fd8c3610ac1a08347089e332c8da42bb8352) (ReplayFast.packedGroup 6 0x41c184809f07a633d42b0832a820f12b429940fd801611b401640cd80160a941d5851f0e020334180814d068a19ec3b2846b020e18642dc40a794ae0fe418a80a71451008e4f38177028e05dc4f3839d00061f7c5098589017e16b44dd947f14aa281433393a1022620fc4228141203222cc0cb86b113e601fc51488770446070a001c1a5149605c40bb839d017e061c502802314ae00fc0c68a55274203f4420816f004e059440b800315ca06144f9418d801605dc2d68393143e009c5728a29102e301a0c3c9e702ee0e7405f8a4b02e2159c0c3876d07824bcc82c868706fe295401f87df142621f469f814105ba016c05b8b3b063a0c8c0be8a2905b2287a0c3c9e702ee051e52b8905028d05c60058171061205dc1ce81a5017e29344f38a4b0fbe284c43e82011a7e28a40a08187143e34940d9814d14a9061e4828177055647bc03f89f30082051c3b786c314ae13d42f0417182ee069452589e70b1229340c3818d01ba0fbc256867314520c4c0b8418d949a0fbc26c89e7073a02fc2738a2926c21fdc3fc881720fa144c28a871f028247bc15b418781fe1cfc35286cb1cfd05c67df82dd02e1061603f8a1e82ef06a451a4171805a3afc7e740a7814e295a0b5caef02d505be5028363073a069405f816b874a20fc80c846282d3473415a415b8016243416f41518016013424080d2829f063c37c41458352066209fc0c905a503d607a90be82770ac40eb405b854a016a09cc3090f8900ce1098032815706a4055412d835204e2094c3090b91045610b841482170c246b041078602382a081c519027503ee21e853881b310ac06c40f185621c5a073c1a91839039615888e681a31b1427d40cd86024122065c39505ed02fe4f38389146901ce005854f00e6052a031c00b092e155c08088a2801706a4005830d00c6279a05cc17906f1002e186800b037e15f43658197017228d439f8203142502e600580b9061a06fc2be86cb12f902e618686a501fe032a005c00b071228d4031c4b505960b247ef400b8672070c2a48063146a12d400582a31f2e2d6405c84f506e21cf416582c91fd502e619c8a351f2e2d649b687f711ae205c25a81c3179634cc1b58b5120a2307461980cd25e60fbc06882c70282056a005c063146a4db43fb8817096a152405c931d0016309c5fa932909ea2d6205cc339146a4db43fb8817038614ec2a28bcb1a660dac5a885d1183a30cc066830107de02fc1648fc480170ce40e18149146a4db43fc907d0fee235c40b89990afa4c742d68c271866136488a9231191640b43d2812d025202e4334866d0d76002a031c3390386039c03180e5148a15ac0788a55020628a410088fd168a0c6c3fb80fb143d040e19c81c30a9213d40538a1f14ae0fd41a88a4b0da2269a078c0e701ca29140318339038615242a28877145213d450f81b3057a0c8c525884110860b3c40b87b70522271413881250c66349c25940e580c6039c1b28339038615f42a480f10206295443b8a2909ea287c15e83231082035440b80e482070ce40e1853b0a8a12bc9348a57143e029c47e8a2881e30ce40e1854b0a92292c2b380f1207628a44c78201168a0c6c52a87f701f727cc2d6881711ae053c52b40f19496287c69281b307822952031c0e706ca0c3419c81c30a92151c29d8a0502264e8412c88df282e05040a48841148a295c06e8a29102e0344066830900c6159c6388ae5031202dc50f8125120e121c1be823908ba475a073c3650afa4d62072c141019a0346165802c819b0c244e740cb97220b2486840bf8672040a059c1830165029680182dd03fe3f72050cfd505ba3fd204dc18d09e900be01787ed0145024e8548556811730cc3888c2680df0b740bc802c80cb00b4908879880070c2400140639586205452540518b8e010201bc1ff1fbd00ce30582f103ce43aa016c02d006e00cc0da8144806700b4204803700a200b403280e1008a050c3ab9001033a08cc10480631dee0efc59c8032808b400c0228fce80c705ec0164051806e06ac0168409006e3f7c11e82a502a2267c1774037805a3bdc01b8035007e03848c98fdf1f9e144420b900302863fd201bc02d007e464c97882cd00de0f22019cf2303d63aca016c02d039a126c04986eb1bc900b60188ef7005a05c46c48de51fea106c7e780332006133c234847708f242640288e211eae0854173880d102242e4188803701163c8c74281bb06b100ce6f2841b1f9e362401880be805b00cc1f68581242a3bdc03180e1008a400c0a1861907661d5c7cc87432002061c1048de51c4200b472d82f103d1018e28081f0806700cc00690371f9d00ce7e794eb1dee038c04d874323fe3a1430d850f067200cc2f887570c9a3e24801852921ee082427290991eae018c30982b921d204fc75940338a1e038c80080a12006039c7cc820903d237947d9803301c61d0c1788e5b0a6e3c8a050d00101c61d0c35d90991eae193c29b8020813746aca518469242a00c48ff8e4d29d60ce42d984c91f321ccc5d38d2905e228a2049ce3d29d600341c394a280d7023c11f843c80cf448c84a40458a223bda01ecedb0bfa155c4198bf08037083c035817b0352070c107801b1d563f1c7d583f307e2011478c806710021a9c01e820904523d3c45a809a807b1a9c78c81ad1f5600f40d4820f053e)))) (q (q (ReplayFast.packedGroup 6 0x984001403d801600f20cbd31f000501d603a8002832b002c1c7415d801605720c8c00b038d063600581c0829b002c0a6418b84b6000a0c3c00b0e710616656800282ef002c2cb4171801611b20b7c00b0b3102260448002810f021c001416b880e000a087c10f0005042608480028293002c68f4147a7f2000a09cd37d000504d619e8002825f002c4b2412b80161202094c00b106504769ff8002822b002c8a9411380162432088c00b0b71041e5b38002820b509c00140f7974e000a078d329000503be91c800281db318c00140e9801640f2072c00b1db5036e005852881ab044400140c18182000a066c0e90005030e0618002818f12fc00140bd820a000a04cc00b0aad024e763800280cf12d4001406380160bba02cc2a1053a027c9d2820f212a02bc1e58098808b000c0168007001a133c16e82cd073a00fc433821d0e56083c05783ff008a4e9456c805901ae4aac4b981f505060a145d3802b00c61db40338767097632b43548e8b020a389a031c00301ae1a3c25d80db195901661ff80af15b2219c9d282d505220e6c0fa804f09aa4c3c0ec4045805a001c01f820f05ba219c24e82c512da0a5a015c0031bd23a1c0828e22801b0b743b14007899e0b74016839d085e001c006852b008a070a006c007099e10ec16e802d0c8e18ec7cc817d073a0a7c15080f10042026c0064021893a0a5c18d806117fd003603c81f91641001e0058003099e18ec320814b087610bc32382dd059a00b41ce8175000e05940b1857b26d212741028ccb001a1d5c7cc851d1b12155c229865b18320e5c14b802106420c6c15081d5176a29ec5dc4019801641bc049400d8016133c2179369199610ec31d86410c8e0b74166802d073a09542928551054203c414b827d004209140ea91d504ce156c8fc8664800f00b41ce8175099e18ec320814b087610bc32382dd059a3e2400684eb09de13342a8829f000e2f6c1418cdf0042004614b838914d5001e6f28059005a0e74150824d000e3ecc59081f71e45001e001802d073a0a8414f82410bce475413182670056353c65682fb000e3ecc2f283ce800f21543e4800704223d5a006c003099e10bc7c4843b001a00446438cd11aba41bc6b68115174e2f44683401180160e74267863b0c82191c00c800f00222f6c6a78063252a172c851830525b2045a031c00b02961d7c81e829f0542115404d80f125590066001800d073a133c31d8641029610ec323801902ae00a4031829f0542091c04d80f100f2008417d912704d609a46f28cad16ce0c845f6867117b101e614b83890179018e8f285e701360a7a00cc00b073a070c0a084cf0c7619040a58647093a05cc6308205003e2bf408e811f0aae0a84957810101e2045c19f840b05e6179a006c003073a070c0a084cf0c7619040a5843b0c8e005c00c800d13fa4efc0b08079174e127414f82a101e20a5c01082630bce0bcc160834909d2018a05fd34f0005022e2b293c2805b06a4151800b011602fc063814d06020334001802d0282128c5ac80c1073d03361c98252818f0f04073830101ca199c0ca8002817f000c0458aab0b5a0c0405f83c107ea03940738aa90cce1b0205fc5ad151e0c0405f80cd01fa2b0c0ba812f1d6502fe5388d0f01cd022e5578c33000629ec0739339011602fc1514069812201a416e80fc817f000c5ac80bf1a5e04e41dd80270fee101a05fc003274601045858977080e1fdc40b88d7285a359c816408b8006070c53d80e7267202fc04580c718c212d40748e6c818f000c5fa84b502923ba2045c00b000629ec07382a5267202fc17781c3018e022c1518b59096a03a435f8e6d0eb21cb4398844b19ce4084a3382ec8117002c001915114f6039c1529339017e0bbc15184b501d20c3c11d92530eaa1d643968e551c9239d471a808b1cde0104374821a818f000c53d80e7267202fc0e181410546000c53d80e70b0e4ce45ac84b501d239b40c980ff0fee026c40b818b1a6502fe0e182dd061203f475f817900062d6407483ef1ba239ac044909d01fd02f6462800280c32dbc001c1770006292c05e806107ea0352030c06114a9000e0308a550016000c05e8301029a16b426780bf018e12a42fb86d101aa03c433e863b0752348c50f40d5800615ba05fc0bd000629141bf812a817b0694001839d148a15ac0a389e50ce202fc2ca4061834a03bc1ce80bf0006291412c8a05020e018418e8323145203dc50f4061873a000c52289e701da02fc12c8a05020e03bc0308a1f01ee0a4451489f3168a070c11180d480c30e740018a4513ce243c4208817138a210c3db8845116620fc80c80bf09da02f412c8a0501de24140ff85891a7e2c3c0308ac905221d4c4f94107800629142b5898914ad03be1b2816a81db000c05b8a4509da0e740d280be81ab005442187b7108a22cc319832706fe1d0c1ce8003148a1d441d880d5018e4c2c90f82dd08050356001866701de128c35b40bb813e0c5a037c06f03c902a61848129019e015424440a78052316405482ec804703b407d4003834a05dc1ce8023143e279c2c480bf0006029c0668a5506462c3c06a814101fa05dc52a82bd108a22cc41f882b0006041c07584ad05ba29542f18091149a0be451480bb1fa903ae00582a506120f4c24280eb026a1332083c0030cce1a0433d86b113e6) (ReplayFast.packedGroup 6 0x174118822b0656117c010cf170caa02c200dc75b0072012c008859b01450046256814d073a42942f980850a0a3c5ca63835d13aa09bc0e180d917da374c10f83670ce202f4a0b8a908003003400380010062004401c8057095a00fc01a801b00e2457c0e24011802200fc01a91930035004616d81e50342023c00780110ec2040c8a784f902f900462a691950b5e00f2007c08f034212b40cd812b037204e2000c00d05b6001c0a6802d073a00440a0817902ea111c222807b0042070c007802502160f5401580330002065401480af02ae051424e86d106ca055441f88412032235c9a98ad101162b0a000c0010d2225ca019c39d0386424c02880128057047c015402585b605e40ba800f0042111403d8447029a009457e80d72182034c05681730066026401584f70ec20c1417f910280670d541a7830a804b0e7416d817902ea003c01081c3088a111c0a0803304fe060408f802507d6533c0f9403385b605e40ba800f0042111403d8447029a055c0148183006615342a7802b025202e43b04033888a01ec0ab802903060e740e18447028200ec012c14d096604543688024801f0084222807b088e053400783db009a0f5c1ee90930b8a189422a8bdb028a03b44aa80e88057176427486c5028900960128c7b018e018406182511c2500961b28295195e210463a88d7205a2aea010c44500f6111c0a682b30a3651cc29181450bfa052c00c80170042173437b83eb001e013422a80ed01c900862fe814b002e07fc3688165093a0504195802107b60134029871b17060d9409b814f0a5e4e6c127402198324c3c0ae401787ae065460c401180ce00b41ce80070022111c24f844502fa003416d801703860acc0bb83ff0ae200841508025005646f43b08733093a0234a28829680570f5417180a703da11c40a44025827e2f3c30081ec8043070c2b8844507fe05dc1598447093e05f40a6802112e6143430082d106564c3c01280f5104a4b740d18b950512481a012c3bd0539008601080f30b9d008614281c4802f00b40038011001a005c22284470a1e05f40a6839d22a225cc0008021028a0c3c9558c851c8a0a4412e87028043143c84a823b00423e6c07a90bf07a61b2c13283651bea505c0cc402180020e740e582d706ca0a7416c8155107e40640a3818a802f143c223844502fa45440099451027e488c0858761088a143c8a8839d053e0a84223879f212a08ec15f89cd0e8246cc1708bcf04ce042455f8605002729ac0668365282d00460168007001a00fc05d801100ce020404f839d0386032400b829f0c22027404b8fd50d7e1d547b8802105c60f54009874119ce07b41ca80a702560484881401382f61b240b481950025008603a80210432026c3f68f16802f05342e385bb0b8a019c35f861f0b96127400b80410d1200842334017832e29aa008c067000e03ec04f800d0176093401f809d029a004427584ef1e4e47c48a88f171f4228ac0fb4011805a02ec01f80fb013e0e7414f809702f64254849915100d600440a285c70b76037c174871b114625ba008c0fb212601ac44981c4801b001c03182a5006d001e01682dd000e0c2407e8179001a019416e8309073a03f40bc800d026605d401882cd094611e423b84690022009400b875f0c320444492920704920a7200bc46908ee11e4184813302520fa41ac8bdb002e187431e82a10816045a00bc1330276005a012c2dd030644a407b401781ca04bc1958461240d0046316869524b604cc01880fd23f203dc008875f007a009c09840118132047c30b87570a3a1764088898d0cc2462c01481612365003616e806f229e1d8a003c2dd005a0e742678007086a10dc00691f9002e0a7c142896d0021005e21b843508524e948398275075a081c3b8865f12e6308c0298129218203da006c4cf000e10dc21a82dd005a00343b2876304ea005c008802501ae06f47118e250d52389a012c29101fe1b2c7458e890d523a1a00bc209214625b2006c4cf086e10d421482dd059a17e463e800d00e61d943b1811904ea196c0b1851d003203dc04c400d85ba133c21b843508521d943b1911704ea0c1c1ce800d053a0a7c1338972801b25b43b28011052225cc611868f0e1e42fa003c4cf05ba128c016839d000e003402281c300b2005c1078081013e027414f8ff500fa3ff4015803301ba0a0c13380d5004a1f44535901907124d8203ec39d053e1d9414291b300ea026c8f880c480570b740038ff51ffa00cc63e802d073a0b742678007001a011402c8017041e05ec0e18ffd1fea00cc13582670d52027c14f82410eca1b443088081059a00ac2a6854f016a004c03e81210196056c1408094805700b41ce82dd000e0114267800d00b2005c107817b038605e47fe8ff50066099c354809f053e1d943689117013a025c04084cd005600a448380b31146435460d88930b5a02560128095021a29ac47e82a68167189c3b38ff500671aa47fd402b8246469463f88a2802f00b41ce82dd000e0114267800d00b20b3484a8431015e08ec312915113fa03dc015829f002e1d940be80d10066040463980988067228c5638c1a80570b7401580f71dee0b349d28973222e05f40838001039e099c068832b0132197c25d81850d5217740198f5c80073e5c001400b801602ca0ced3f70005066e00589ac8333)) (q (ReplayFast.packedGroup 5 0x4400c80e68023030c09a81050fa60cc4008401980ce00ac0b880fd019a16240a081930ff61f5408780d5018202245ac8291003100b616e8e6c8057063c07f86a5036e2e42011c001095a178c050402182e20c241e980eb19ea1584250401d800212b40af400d80260b7400e800d0045007600980cf20b21a1c16e84711372064427b80690252029c0c6865121ea0a4c6bf82911b0a020c13b4019803a2c2a009c7430001004640b80ee8003069401680bf00022b3a006c0e3011d00263b68796800f001c29c81e5008e00a2003c06d051d0006016839d000e003400087590012004401f82b3002605640b180190c8e0a8405383d701510066021921100bd004e159852b01b60e8c242842b03e100460168007001a00043ac800900ce0e740e180110d7e4644a75864708560a84174915111f6004a008c02d000e003416d80010eb60024033817902ea00440e980a30be600641f4801ba9622f6c09c4019805a0e74003800d05b600043ad80090eb2019c0bc81750022070c0e98dd30112021c25984e109be00640b98013046208ac010832480330e740e18dd30112028c2f993bf0272532c241825f00260a4431e86a50d6500460a68647162e0f5c2158011005e3c5c1378bed033a2a6a008d33d0c82191ca4382af13b2044a004c1ff005a001c0068001002200243ac801b005610ac03d801902ca4b3200cc02d000e00340008011001200ac03d842b0eb2006c320863b0296191c16d92cd210600b424e807b0a360a5c00c88fb17a204e2015c02d000e00340008011001205d43ac875b003618ec32380a30056535c0b1818709ba081490f88fb1e2e0b941378af8805700b4003800d00021d643ad80110036028c00481750c8218ec0a58647005627f457e80d7009a034c0b9824311f2028c02690c1005e3c5c1378af911f609a417d402b800e00340008759005a1d6c008801b1ba600240ba8139014a3dc47528fdb224e23347a340098eb20e740ff8009004b1afc29581c28013006c012800900ee04e2004c42b073a006c0be8647029a4b34159817701b64adc665811b0012013c03c88fb054244248b940098052092c38e800901690096215801b0c76191c4fe909302fa0124092814d02fe0a2c1878bd1093a23ec015401b873a00fc0bc8433038607fc35f4011801a00043ac8007005a0e742568011007e05e48c886bf038500460068039095a00043ad8007005a012c00880a30036049c4a48138803700b4003800d0002006c0ba81250eb21d6c01c804b0022028c30d8579095a05340138177093a009432685f51e2e00ac84188f080570e7403082a916310096051861b0412) (q (ReplayFast.packedGroup 4 0xc0308abd003a2a940008015063a004200ec00300c22af400a83650022006e0008003002a210440b801c802b054c005c001000600541c18331093a2c3453583a704420c8c54d82ab150e01fc563801b1586176400c87f311c24c4c56882b10eda0df4005816c8037000c00d401d86460c9c54d8a6b00322b0c00dc13d0bf611640c540198006159c07881890dca2a02008c0130352000c00088430f6e210440b86e702e21e5c0038ac301e22a0441c874e800f00840bd8006801f0694009801d0286038c256800f070203841f78fbe801f004c0d4801d01c6050c256802502f2004c00e84ad01c6028c00d94a2801b000c0008cbd1589001e184817107a651b436c8508800b210440b811c800702fc00981a9031e004400c800901ce0a943cb8005003e0384013803f17ea05ac1c687f70006205c5ac868720b20b74048800d1a66016c17688ab23ce04b40078006803f004c03383ef0046038c16e8fbe800b006400880e700ce033400f80050059007e009801101ce0c240d480190f2e002403380cd07a60f5c613856701262d6434390590052038401f802b02ce029c00f815909ca054402d402b80264fd41ff86db0156112a014c001019a063c0d9898f179639b45fa84f501fd0016184818f1e6e2f6c00280df005201dc05140198352) (ReplayFast.packedGroup 3 0x1a5000e000418481a900062abc55e80050029000600181a90002001c2678aaf0bc6005442288b30c6e2a3400481c307de0b7407c40098352000c0098aaf002a210440b803100161c7c0b78ac301e2008c54082910ca1001e0d480130002000c007800703862abc00a809100aa2104561881711ae2b94638924b153602dc0cc8ad10bae016c45584890eda005a003c013000606a4005800f0a1e003455780151082205c1b2811d157a05c40048797000e2b0c57280f115362a0400c84f5053d002e00181a9155e000c00e8331093a002c00d8841102e03bc0088abc803b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32523 : (runProg 6 (evenMask 217) (s32523,get4 s32523 0) p32523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h56 h63 h64 h72 h76 h80 h88 h92 h103 h108 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s32523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u1 Z3 1)⟩,⟨Z984,(R Z4810 u72 72),Z984,Z984⟩,⟨Z1801,Z5688,Z1801,Z1801⟩,⟨(R u113 Z2558 113),(R Z6970 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z141,Z3735,Z141,Z141⟩,⟨(R u88 Z1179 88),(R (R Z5221 u63 63) u127 127),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1968,Z6012,Z1968,Z1968⟩,⟨Z2777,(R (R Z7155 u44 44) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4042 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1403,Z5361,Z1403,Z1403⟩,⟨Z2182,Z6378,Z2182,Z2182⟩,⟨Z2984,(R Z7500 u64 64),Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4470,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1552 u78 78),Z5525,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6640 u44 44) u108 108),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3201,(R (R (R Z7713 u44 44) u92 92) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1015 u24 24),(R Z4838 u72 72),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1834,Z5733,Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R (R (R Z7021 u44 44) u64 64) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3793,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z5255,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨(R u39 Z2002 39),Z6088,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2835 u120 120) u127 127),Z7257,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4246,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,Z5406,Z1424,Z1424⟩,⟨Z2233,Z6434,Z2233,Z2233⟩,⟨Z3002,(R (R Z7550 u44 44) u108 108),Z3002,Z3002⟩⟩,⟨⟨Z776,Z4556,Z776,Z776⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5571 u63 63) u127 127),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u80 Z2470 80),Z6704,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3317,(R (R Z7741 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),(R Z4873 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1867,(R (R Z5806 u63 63) u127 127),Z1867,Z1867⟩,⟨Z2668,(R (R Z7088 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u14 Z261 14),Z3847,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1317,Z5296,Z1317,Z1317⟩,⟨(R u56 Z2047 56),Z6164,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2916,Z7324,Z2916,Z2916⟩⟩,⟨⟨Z512,(R (R Z4312 u63 63) u127 127),Z512,Z512⟩,⟨(R u93 Z1485 93),(R (R Z5442 u63 63) u127 127),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R Z6520 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3051 u127 127),Z7600,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z900,(R (R Z4692 u63 63) u127 127),Z900,Z900⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5601,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6831 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3351,Z7771,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3656,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1125 88),Z5197,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1943,(R (R Z5868 u63 63) u127 127),Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z7137,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u39 Z304 39),Z3879,(R u39 Z304 39),(R u39 Z304 39)⟩,⟨(R Z1355 u92 92),Z5328,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2116 109),Z6280,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2961,Z7364,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z546 76),Z4412,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1501 29),Z5476,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6574 u44 44) u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z7632 u64 64),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z934,(R Z4777 u72 72),Z934,Z934⟩,⟨Z1756,(R (R Z5642 u63 63) u127 127),Z1756,Z1756⟩,⟨(R u49 Z2525 49),(R (R Z6864 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3422,Z7803,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3496,(R Z7852 u64 64),(R u1 Z11 1)⟩,⟨Z989,(R Z4814 u72 72),Z989,Z989⟩,⟨(R Z1814 u103 103),(R (R Z5701 u63 63) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6987 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z160,Z3756,Z160,Z160⟩,⟨(R u88 Z1183 88),Z5232,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1973,(R Z6028 u64 64),Z1973,Z1973⟩,⟨(R Z2781 u120 120),(R Z7166 u64 64),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z360,(R (R (R Z4047 u63 63) u72 72) u127 127),Z360,Z360⟩,⟨(R Z1407 u92 92),Z5368,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2186 u108 108),(R Z6399 u64 64),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2988,(R (R Z7521 u64 64) u92 92),Z2988,Z2988⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4510 u63 63) u127 127),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1556 29),(R (R Z5531 u63 63) u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3207,(R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1021 88),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1845,(R (R Z5742 u63 63) u127 127),Z1845,Z1845⟩,⟨(R u113 Z2617 113),(R Z7035 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1273 29),Z5261,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u39 Z2034 39),(R Z6100 u64 64),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u56 Z2841 56),(R Z7271 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4252 u63 63) u127 127),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1435,Z5418,Z1435,Z1435⟩,⟨(R Z2238 u108 108),(R Z6446 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3023,(R Z7580 u92 92),Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4596,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5579,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2481 80),(R Z6737 u92 92),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3323,(R Z7747 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1083 93),(R Z4887 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,Z5838,Z1871,Z1871⟩,⟨(R Z2675 u120 120),Z7099,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R u14 Z267 14),Z3857,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1327,Z5305,Z1327,Z1327⟩,⟨Z2067,(R Z6192 u92 92),Z2067,Z2067⟩,⟨(R u113 Z2933 113),Z7328,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4326,Z531,Z531⟩,⟨(R u93 Z1489 93),Z5452,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),(R (R Z6532 u64 64) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3061,Z7606,Z3061,Z3061⟩⟩,⟨⟨Z908,(R (R Z4706 u63 63) u127 127),Z908,Z908⟩,⟨Z1730,Z5606,Z1730,Z1730⟩,⟨(R u113 Z2513 113),(R (R Z6841 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3359,(R (R Z7777 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3677,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1135 88),Z5205,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1951,Z5968,Z1951,Z1951⟩,⟨(R u56 Z2736 56),Z7143,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u39 Z309 39),(R Z3989 u72 72),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R Z1359 u92 92),Z5338,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2133,(R Z6290 u64 64),Z2133,Z2133⟩,⟨Z2965,(R (R Z7370 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z551,Z4425,Z551,Z551⟩,⟨(R u29 Z1505 29),(R (R Z5493 u63 63) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z6588,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7696 u64 64) u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z957,(R Z4786 u72 72),Z957,Z957⟩,⟨Z1762,Z5650,Z1762,Z1762⟩,⟨(R u49 Z2530 49),(R Z6873 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3451,(R Z7814 u64 64),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,(R Z4824 u72 72),Z997,Z997⟩,⟨Z1819,Z5710,Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R (R Z7009 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3761,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u88 Z1228 88),Z5238,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u39 Z1983 39),Z6046,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2785,(R (R Z7208 u44 44) u108 108),Z2785,Z2785⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4198,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1411 u92 92),Z5380,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2209,Z6412,Z2209,Z2209⟩,⟨Z2992,(R (R Z7532 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4526,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),(R (R Z5541 u63 63) u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z6664,Z2435,Z2435⟩,⟨Z3303,(R Z7723 u92 92),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3582,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1028 88),(R Z4856 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1851,(R (R Z5751 u63 63) u127 127),Z1851,Z1851⟩,⟨(R u56 Z2645 56),Z7058,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1292 93),(R (R Z5276 u63 63) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6126 u92 92),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7275 u44 44) u108 108),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4262,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1468 29),Z5428,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R Z6498 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3034,(R (R Z7590 u44 44) u108 108),Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4616,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1659,(R (R Z5586 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u49 Z2494 49),Z6766,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3327,(R (R Z7752 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R (R (R Z4897 u63 63) u72 72) u127 127),Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R (R Z5846 u63 63) u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2679 u120 120),Z7103,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3866,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1341,(R (R Z5312 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z6230 u64 64),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2946,(R (R Z7352 u64 64) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z536 u12 12),Z4350,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1493 93),Z5458,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R (R Z6542 u44 44) u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R (R Z7613 u44 44) u108 108),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z923,(R (R Z4726 u63 63) u127 127),Z923,Z923⟩,⟨Z1737,(R (R Z5616 u63 63) u127 127),Z1737,Z1737⟩,⟨(R u113 Z2517 113),(R Z6855 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3392,(R Z7793 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1146,Z5211,Z1146,Z1146⟩,⟨Z1957,(R Z5986 u92 92),Z1957,Z1957⟩,⟨(R u56 Z2748 56),Z7147,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u39 Z318 39),(R Z4006 u72 72),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨Z1368,Z5342,Z1368,Z1368⟩,⟨Z2156,(R Z6358 u92 92),Z2156,Z2156⟩,⟨Z2971,(R (R Z7379 u44 44) u108 108),Z2971,Z2971⟩⟩,⟨⟨Z558,Z4444,Z558,Z558⟩,⟨(R u29 Z1509 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),(R (R Z6604 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7705 u44 44) u92 92) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z967,(R Z4797 u72 72),Z967,Z967⟩,⟨Z1773,Z5658,Z1773,Z1773⟩,⟨(R u113 Z2550 113),(R Z6882 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3456,(R (R Z7820 u44 44) u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3527,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1004,(R Z4831 u72 72),Z1004,Z1004⟩,⟨Z1825,Z5719,Z1825,Z1825⟩,⟨(R u113 Z2603 113),(R Z7015 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z177,Z3765,Z177,Z177⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5245,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u39 Z1996 39),(R (R Z6074 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 (R u39 Z2793 39) 56),(R Z7238 u92 92),(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4220,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1417,Z5388,Z1417,Z1417⟩,⟨Z2229,(R (R Z6424 u44 44) u108 108),Z2229,Z2229⟩,⟨Z2996,(R (R Z7546 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4549 u63 63) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1593 93),(R (R Z5558 u63 63) u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6676,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3313 u127 127),(R (R Z7731 u64 64) u92 92),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3594,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R Z4861 u72 72),Z1042,Z1042⟩,⟨Z1860,(R (R Z5788 u63 63) u127 127),Z1860,Z1860⟩,⟨Z2652,Z7062,Z2652,Z2652⟩⟩,⟨⟨(R u14 Z249 14),Z3832,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1307,Z5282,Z1307,Z1307⟩,⟨Z2043,(R (R Z6142 u44 44) u108 108),Z2043,Z2043⟩,⟨Z2893,(R (R Z7313 u44 44) u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z499 76),Z4280,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1476 29),Z5433,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6510 u92 92),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R Z3046 u127 127),(R Z7596 u64 64),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4662,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5596,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z6809,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3335,(R Z7762 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1119 u24 24),Z5193,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1931,(R (R Z5861 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u113 Z2708 113),(R (R Z7127 u64 64) u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3875,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1351,Z5322,Z1351,Z1351⟩,⟨(R u45 Z2084 45),Z6260,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2952,Z7357,Z2952,Z2952⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4366 u63 63) u127 127),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1497 93),(R (R Z5463 u63 63) u127 127),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z6556,Z2329,Z2329⟩,⟨Z3083,(R Z7622 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z930,(R Z4770 u72 72),Z930,Z930⟩,⟨Z1752,(R (R Z5624 u63 63) u127 127),Z1752,Z1752⟩,⟨(R u113 Z2521 113),Z6859,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3401,(R (R Z7799 u44 44) u108 108),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1171 u24 24),Z5216,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1963,(R (R Z6002 u44 44) u108 108),Z1963,Z1963⟩,⟨Z2759,(R Z7151 u64 64),Z2759,Z2759⟩⟩,⟨⟨(R Z347 u72 72),(R Z4030 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1383,(R (R Z5351 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,⟨Z2976,(R Z7396 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4462,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1530 93),Z5519,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),(R (R Z6632 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,(R Z7709 u92 92),Z3183,Z3183⟩⟩,⟨⟨Z971,(R Z4801 u72 72),Z971,Z971⟩,⟨(R u39 Z1784 39),Z5673,(R u39 Z1784 39),(R u39 Z1784 39)⟩,⟨(R u113 Z2554 113),(R (R Z6925 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3463,(R (R Z7825 u44 44) u108 108),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u1 Z5 1)⟩,⟨Z985,(R Z4811 u72 72),Z985,Z985⟩,⟨Z1811,(R (R Z5692 u63 63) u127 127),Z1811,Z1811⟩,⟨Z2575,(R Z6982 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z147,Z3737,Z147,Z147⟩,⟨(R u88 Z1180 88),Z5223,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1969,Z6016,Z1969,Z1969⟩,⟨Z2778,(R (R Z7156 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R Z352 u103 103),(R Z4044 u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1404,(R (R Z5362 u63 63) u127 127),Z1404,Z1404⟩,⟨(R Z2183 u108 108),Z6386,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2985,(R Z7512 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4488,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z5527,Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R (R Z6644 u44 44) u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3202,(R (R (R Z7714 u44 44) u92 92) u108 108),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3542,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1016 88),(R Z4842 u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1837,Z5735,Z1837,Z1837⟩,⟨(R u113 Z2614 113),(R Z7026 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3794,Z194,Z194⟩,⟨Z1254,Z5256,Z1254,Z1254⟩,⟨Z2030,Z6092,Z2030,Z2030⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7258 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z455,(R (R Z4249 u63 63) u127 127),Z455,Z455⟩,⟨Z1426,Z5410,Z1426,Z1426⟩,⟨Z2235,Z6436,Z2235,Z2235⟩,⟨Z3003,(R (R (R Z7551 u44 44) u64 64) u108 108),Z3003,Z3003⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4564,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5572,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2471 80),(R Z6706 u64 64),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3318,Z7742,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),(R Z4874 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1868 u108 108),(R (R Z5810 u63 63) u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2669,(R Z7096 u92 92),Z2669,Z2669⟩⟩,⟨⟨(R u14 Z262 14),Z3848,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1321,(R (R Z5297 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2048,(R Z6166 u64 64),Z2048,Z2048⟩,⟨(R u113 Z2921 113),(R (R Z7325 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,Z4313,Z524,Z524⟩,⟨(R u93 Z1486 93),Z5443,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R Z6524 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3052,Z7601,Z3052,Z3052⟩⟩,⟨⟨Z901,Z4700,Z901,Z901⟩,⟨Z1712,Z5602,Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R (R (R Z6832 u44 44) u92 92) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3352,Z7773,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3671,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1132 88),Z5198,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1945,Z5954,Z1945,Z1945⟩,⟨(R u113 Z2726 113),(R (R Z7138 u44 44) u108 108),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z305,Z3881,Z305,Z305⟩,⟨(R Z1356 u92 92),Z5330,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2121 109),Z6284,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2962,Z7365,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4418 u63 63) u127 127),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 Z1502 29),Z5478,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),(R (R Z6576 u44 44) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z7689 u92 92),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z936,(R Z4781 u72 72),Z936,Z936⟩,⟨Z1759,Z5644,Z1759,Z1759⟩,⟨(R u49 Z2526 49),(R (R Z6867 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3424,(R Z7807 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,(R Z4817 u72 72),Z991,Z991⟩,⟨Z1815,(R (R Z5706 u63 63) u127 127),Z1815,Z1815⟩,⟨(R u49 Z2579 49),(R (R Z6991 u64 64) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3758,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u88 Z1184 88),Z5233,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,⟨(R Z2782 u120 120),(R Z7169 u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z366,(R (R (R Z4048 u63 63) u72 72) u127 127),Z366,Z366⟩,⟨(R Z1408 u92 92),(R (R Z5372 u63 63) u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2187,(R Z6400 u64 64),Z2187,Z2187⟩,⟨Z2989,(R (R Z7524 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4512 u63 63) u127 127),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),Z5533,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z6652 u44 44) u64 64) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3208,(R Z7718 u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨(R u88 Z1022 88),(R Z4849 u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1847,Z5745,Z1847,Z1847⟩,⟨Z2626,(R (R Z7046 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1281 93),Z5265,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2035 39),Z6114,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2843 56),(R (R Z7272 u44 44) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u14 Z476 14),Z4254,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R Z1437 u12 12),Z5419,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2239 u108 108),(R Z6448 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3028,(R (R (R Z7581 u44 44) u92 92) u108 108),Z3028,Z3028⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4602,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z5580 u63 63) u127 127),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R Z2482 u108 108),Z6743,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3324,(R (R Z7748 u44 44) u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1088 93),(R (R (R Z4888 u63 63) u72 72) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5842 u63 63) u127 127),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R Z2676 u120 120),(R (R Z7100 u44 44) u108 108),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z270,Z3860,Z270,Z270⟩,⟨Z1328,(R (R Z5306 u63 63) u127 127),Z1328,Z1328⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z6208 u44 44) u108 108),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2934 113),(R Z7331 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z532,Z4332,Z532,Z532⟩,⟨(R u93 Z1490 93),(R (R Z5453 u63 63) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6536,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3067,Z7607,Z3067,Z3067⟩⟩,⟨⟨Z920,(R (R Z4707 u63 63) u127 127),Z920,Z920⟩,⟨Z1734,(R (R Z5607 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u113 Z2514 113),Z6843,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3372,(R (R Z7778 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3679,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1136 88),(R (R Z5207 u63 63) u127 127),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1953,Z5974,Z1953,Z1953⟩,⟨(R u56 Z2738 56),(R Z7144 u64 64),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u39 Z310 39),(R Z3992 u72 72),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1360,(R (R Z5339 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2136,(R Z6292 u64 64),Z2136,Z2136⟩,⟨Z2968,(R Z7376 u64 64),Z2968,Z2968⟩⟩,⟨⟨Z554,Z4426,Z554,Z554⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5498 u63 63) u127 127),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6596,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7698 u44 44) u92 92) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z959,(R Z4787 u72 72),Z959,Z959⟩,⟨Z1763,(R (R Z5651 u63 63) u127 127),Z1763,Z1763⟩,⟨(R u49 Z2531 49),Z6874,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3452,(R Z7817 u64 64),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,(R (R (R Z4825 u63 63) u72 72) u127 127),Z998,Z998⟩,⟨Z1821,Z5715,Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z7011,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3762,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u88 Z1229 88),Z5240,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 Z1984 39),(R Z6060 u92 92),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R Z2786 u120 120),Z7210,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4202,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1412,(R (R Z5381 u63 63) u127 127),Z1412,Z1412⟩,⟨(R Z2210 u44 44),Z6414,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2993,Z7535,Z2993,Z2993⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4528,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z5548,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6668,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3306,(R (R Z7726 u64 64) u92 92),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3585,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,(R Z4857 u72 72),Z1031,Z1031⟩,⟨Z1854,(R (R Z5752 u63 63) u127 127),Z1854,Z1854⟩,⟨(R u56 Z2646 56),Z7059,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1293 93),Z5278,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2039 39),Z6130,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R (R Z7277 u44 44) u64 64) u108 108),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u76 Z488 76),Z4266,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1470 29),Z5429,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2300 45),(R Z6500 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3035,Z7591,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4618 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5588,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z6770,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3328,(R (R (R Z7753 u44 44) u64 64) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1116 u24 24),(R Z4901 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1917 109),(R (R Z5851 u63 63) u127 127),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2680 u120 120),(R Z7119 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3868,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1342,Z5314,Z1342,Z1342⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z6232 u64 64),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2947,Z7353,Z2947,Z2947⟩⟩,⟨⟨(R Z537 u12 12),Z4360,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1494 93),Z5459,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R (R Z6544 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R (R Z7614 u44 44) u108 108),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z924,(R (R Z4730 u63 63) u127 127),Z924,Z924⟩,⟨Z1749,Z5620,Z1749,Z1749⟩,⟨(R u113 Z2518 113),(R (R Z6856 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3393,(R Z7795 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,Z5212,Z1148,Z1148⟩,⟨Z1960,Z5992,Z1960,Z1960⟩,⟨(R u56 Z2749 56),Z7148,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4012 u72 72),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1369,Z5343,Z1369,Z1369⟩,⟨(R Z2157 u44 44),(R Z6360 u92 92),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2972,(R (R Z7380 u44 44) u108 108),Z2972,Z2972⟩⟩,⟨⟨Z564,Z4446,Z564,Z564⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5507 u63 63) u127 127),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2358 109),Z6612,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,(R Z7706 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z968,(R (R (R Z4798 u63 63) u72 72) u127 127),Z968,Z968⟩,⟨Z1774,Z5660,Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R Z6890 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3458,(R (R Z7821 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1005,(R Z4835 u72 72),Z1005,Z1005⟩,⟨Z1828,Z5720,Z1828,Z1828⟩,⟨(R u113 Z2604 113),(R (R Z7016 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3767,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R Z5246 u63 63) u127 127),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨(R u39 Z1998 39),(R (R Z6076 u44 44) u108 108),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u56 Z2794 56),(R Z7240 u92 92),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4226,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1418,(R (R Z5389 u63 63) u127 127),Z1418,Z1418⟩,⟨Z2230,Z6426,Z2230,Z2230⟩,⟨Z2997,(R (R Z7547 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4550 u63 63) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1604 u127 127),Z5567,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6680,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3314 u120 120) u127 127),(R (R Z7732 u64 64) u92 92),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),(R Z4866 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1863,Z5797,Z1863,Z1863⟩,⟨Z2662,Z7064,Z2662,Z2662⟩⟩,⟨⟨(R u14 Z255 14),Z3835,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1309,Z5283,Z1309,Z1309⟩,⟨(R u56 Z2044 56),(R (R Z6144 u44 44) u108 108),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u49 Z2895 49),Z7316,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z500 76),Z4288,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1477 29),Z5434,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z6512 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3047 u127 127),Z7597,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4666,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5597 u63 63) u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),Z6810,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,(R Z7767 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1121 u24 24),Z5194,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1936,(R (R Z5862 u63 63) u127 127),Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z7128,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3876,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1352,Z5324,Z1352,Z1352⟩,⟨(R u45 Z2089 45),(R (R Z6266 u44 44) u108 108),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2953,Z7358,Z2953,Z2953⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4368 u63 63) u127 127),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1498 93),(R (R Z5472 u63 63) u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),Z6564,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3089,(R Z7626 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z931,(R Z4772 u72 72),Z931,Z931⟩,⟨Z1753,Z5633,Z1753,Z1753⟩,⟨Z2522,Z6861,Z2522,Z2522⟩,⟨Z3412,(R (R Z7800 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1172 u24 24),Z5217,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1964,(R (R Z6004 u44 44) u108 108),Z1964,Z1964⟩,⟨Z2768,(R (R Z7152 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4032 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1400,Z5354,Z1400,Z1400⟩,⟨Z2172,Z6368,Z2172,Z2172⟩,⟨Z2978,Z7491,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4465 u63 63) u127 127),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5520 u63 63) u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2381 u78 78),(R (R Z6634 u44 44) u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3195,(R Z7710 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z979,(R Z4802 u72 72),Z979,Z979⟩,⟨Z1789,Z5675,Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z6931 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3464,(R (R (R Z7826 u44 44) u64 64) u108 108),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R Z7847 u64 64),(R u1 Z9 1)⟩,⟨Z986,(R (R (R Z4812 u63 63) u72 72) u127 127),Z986,Z986⟩,⟨(R Z1812 u103 103),(R (R Z5697 u63 63) u127 127),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2576 49),(R Z6984 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z148,Z3738,Z148,Z148⟩,⟨(R u88 Z1181 88),Z5229,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1971,Z6024,Z1971,Z1971⟩,⟨Z2779,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2779,Z2779⟩⟩,⟨⟨Z354,(R (R (R Z4045 u63 63) u72 72) u127 127),Z354,Z354⟩,⟨Z1405,Z5363,Z1405,Z1405⟩,⟨(R Z2184 u108 108),Z6392,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2986,(R (R (R Z7515 u44 44) u92 92) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4496,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1554 29),Z5529,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6646 u44 44) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3205,(R (R (R Z7715 u44 44) u92 92) u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3543,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,(R Z4846 u72 72),Z1018,Z1018⟩,⟨(R Z1839 u44 44),Z5736,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2615 113),(R Z7030 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3797,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1255 29),(R (R Z5257 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z2032 39),Z6096,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z7265 u44 44) u108 108),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z459,(R (R Z4250 u63 63) u127 127),Z459,Z459⟩,⟨Z1428,(R (R Z5411 u63 63) u127 127),Z1428,Z1428⟩,⟨(R Z2236 u108 108),Z6440,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3009,(R Z7556 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4572,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5576 u63 63) u127 127),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2476 80),(R Z6720 u92 92),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3319,Z7743,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4875 u63 63) u72 72) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u108 108),(R (R Z5815 u63 63) u127 127),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2670,Z7097,Z2670,Z2670⟩⟩,⟨⟨Z263,Z3849,Z263,Z263⟩,⟨Z1322,(R (R Z5302 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u56 Z2049 56),(R Z6168 u64 64),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u113 Z2927 113),Z7326,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z529,Z4314,Z529,Z529⟩,⟨(R u93 Z1487 93),Z5449,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),(R Z6528 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3054,(R Z7604 u64 64),Z3054,Z3054⟩⟩,⟨⟨Z906,Z4702,Z906,Z906⟩,⟨Z1723,Z5603,Z1723,Z1723⟩,⟨(R u113 Z2511 113),(R (R Z6838 u64 64) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3355,(R Z7775 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3672,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1133 88),Z5199,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1946,Z5956,Z1946,Z1946⟩,⟨Z2731,Z7139,Z2731,Z2731⟩⟩,⟨⟨(R u39 Z307 39),Z3946,(R u39 Z307 39),(R u39 Z307 39)⟩,⟨(R Z1357 u92 92),Z5335,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2122 109),Z6286,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2963,Z7366,Z2963,Z2963⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4420 u63 63) u127 127),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5480 u63 63) u127 127),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2335 45),Z6580,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R (R Z7690 u44 44) u92 92) u108 108),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z941,(R Z4782 u72 72),Z941,Z941⟩,⟨Z1760,Z5645,Z1760,Z1760⟩,⟨(R u49 Z2528 49),(R (R (R Z6868 u44 44) u64 64) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3427,Z7809,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,(R Z4819 u72 72),Z992,Z992⟩,⟨(R Z1817 u103 103),(R (R Z5707 u63 63) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z6994 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z164,Z3759,Z164,Z164⟩,⟨Z1193,(R (R Z5234 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1975,Z6034,Z1975,Z1975⟩,⟨(R Z2783 u120 120),(R (R Z7181 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4190,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1409 u92 92),Z5373,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2188 u108 108),(R Z6406 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2990,Z7526,Z2990,Z2990⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4514,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1565 29),Z5535,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),Z6656,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3209,(R Z7719 u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z4850 u72 72),Z1025,Z1025⟩,⟨Z1848,(R (R Z5746 u63 63) u127 127),Z1848,Z1848⟩,⟨Z2628,Z7054,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1286 93),Z5266,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6118,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 Z2846 56),(R (R Z7273 u44 44) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u14 Z477 14),Z4258,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1438 u12 12),Z5424,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R Z2240 u108 108),(R Z6494 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3029,(R (R Z7587 u64 64) u92 92),Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4604,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5584,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2490 49),Z6746,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3325,(R (R Z7749 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R (R (R Z4893 u63 63) u72 72) u127 127),Z1095,Z1095⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5844,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R Z2677 u120 120),Z7101,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z283,Z3861,Z283,Z283⟩,⟨Z1329,Z5310,Z1329,Z1329⟩,⟨(R (R Z2078 u72 72) u103 103),Z6224,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2939 113),(R Z7344 u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4336,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1491 93),Z5454,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),Z6538,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3074 u64 64),(R Z7611 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z921,(R (R Z4708 u63 63) u127 127),Z921,Z921⟩,⟨Z1735,Z5608,Z1735,Z1735⟩,⟨(R u113 Z2515 113),(R Z6847 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3375,(R (R Z7779 u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1137 88),Z5208,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1954,Z5978,Z1954,Z1954⟩,⟨(R u56 Z2745 56),(R (R Z7145 u44 44) u108 108),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u39 Z315 39),(R Z3998 u72 72),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1362,Z5340,Z1362,Z1362⟩,⟨Z2145,Z6350,Z2145,Z2145⟩,⟨Z2969,(R (R Z7377 u44 44) u108 108),Z2969,Z2969⟩⟩,⟨⟨Z555,Z4434,Z555,Z555⟩,⟨(R u29 Z1507 29),Z5500,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6598 u64 64),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7703 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z960,(R Z4788 u72 72),Z960,Z960⟩,⟨Z1765,(R (R Z5652 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u49 Z2532 49),(R Z6877 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3454,(R (R Z7818 u44 44) u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,(R Z4826 u72 72),Z999,Z999⟩,⟨Z1822,(R (R Z5716 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z7013,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3763,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u88 Z1232 88),Z5242,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u39 Z1987 39),Z6068,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2787,(R Z7214 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z408 1),Z4206,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1414,Z5383,Z1414,Z1414⟩,⟨(R Z2211 u44 44),Z6416,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2994,(R Z7538 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4542,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5550 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6670 u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R (R Z3311 u120 120) u127 127),(R Z7728 u92 92),(R (R Z3311 u120 120) u127 127),(R (R Z3311 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1034 88),(R (R (R Z4858 u63 63) u72 72) u127 127),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1856,(R (R Z5760 u63 63) u127 127),Z1856,Z1856⟩,⟨(R u56 Z2647 56),Z7060,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨(R u93 Z1299 93),Z5279,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6136,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z7291 u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u76 Z489 76),Z4270,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1472 29),(R (R Z5430 u63 63) u127 127),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2303 45),(R (R (R Z6506 u44 44) u92 92) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3041,Z7592,Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4620 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5589,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2498 49),(R (R Z6799 u44 44) u108 108),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3331,Z7754,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z87,Z3641,Z87,Z87⟩,⟨(R Z1117 u24 24),(R (R (R Z4902 u63 63) u72 72) u127 127),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z5852 u63 63) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2681,(R Z7120 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R Z296 u72 72),Z3873,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1343,Z5317,Z1343,Z1343⟩,⟨(R (R Z2082 u72 72) u120 120),Z6244,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨Z2949,(R (R Z7355 u44 44) u108 108),Z2949,Z2949⟩⟩,⟨⟨(R u76 Z539 76),Z4364,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1495 93),Z5461,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z6548,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3079,(R (R Z7616 u44 44) u108 108),Z3079,Z3079⟩⟩,⟨⟨Z926,(R (R Z4732 u63 63) u127 127),Z926,Z926⟩,⟨Z1750,Z5622,Z1750,Z1750⟩,⟨(R u113 Z2519 113),Z6857,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3395,(R (R Z7797 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5213,Z1167,Z1167⟩,⟨Z1961,Z5996,Z1961,Z1961⟩,⟨(R u56 Z2750 56),Z7149,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z340,(R Z4016 u72 72),Z340,Z340⟩,⟨Z1380,Z5347,Z1380,Z1380⟩,⟨(R Z2159 u44 44),Z6362,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2973,(R (R Z7381 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4452,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5508 u63 63) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),(R Z6628 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3181 u64 64),(R Z7707 u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z969,(R Z4799 u72 72),Z969,Z969⟩,⟨(R u39 Z1782 39),(R (R Z5662 u63 63) u127 127),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2552 113),Z6893,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3460,(R (R (R Z7822 u44 44) u64 64) u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3531,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,(R Z4836 u72 72),Z1009,Z1009⟩,⟨Z1830,(R (R Z5724 u63 63) u127 127),Z1830,Z1830⟩,⟨(R u113 Z2605 113),(R (R Z7017 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3773,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z5247,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨(R u39 Z1999 39),Z6080,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R (R Z7241 u44 44) u92 92) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4230,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1420,Z5401,Z1420,Z1420⟩,⟨Z2231,Z6428,Z2231,Z2231⟩,⟨Z2998,(R (R Z7548 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4551 u63 63) u127 127),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1606,Z5569,Z1606,Z1606⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6688 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7734 u44 44) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1050 29),(R (R (R Z4867 u63 63) u72 72) u127 127),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1865 u108 108),(R (R Z5801 u63 63) u127 127),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2663,(R Z7067 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R u14 Z256 14),Z3840,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1310,(R (R Z5284 u63 63) u127 127),Z1310,Z1310⟩,⟨Z2045,Z6148,Z2045,Z2045⟩,⟨(R u49 Z2901 49),Z7322,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u76 Z501 76),Z4296,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5438,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2314 109),(R Z6516 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3048 u127 127),(R (R Z7598 u44 44) u108 108),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z883,(R (R Z4670 u63 63) u127 127),Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5598,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6811 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3339,(R Z7768 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1122 88),Z5195,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1937,Z5866,Z1937,Z1937⟩,⟨(R u113 Z2714 113),(R (R Z7130 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3877,Z300,Z300⟩,⟨Z1353,Z5325,Z1353,Z1353⟩,⟨(R u109 Z2110 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2958,Z7362,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z544 76),Z4378,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1499 93),Z5474,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),(R Z6566 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3099 u108 108),(R Z7629 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z932,(R Z4773 u72 72),Z932,Z932⟩,⟨Z1754,(R (R Z5637 u63 63) u127 127),Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R Z6862 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3413,(R (R Z7801 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1173 u24 24),Z5219,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1966,Z6006,Z1966,Z1966⟩,⟨Z2769,(R (R Z7153 u44 44) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4040 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1401,Z5358,Z1401,Z1401⟩,⟨Z2179,(R (R Z6374 u44 44) u108 108),Z2179,Z2179⟩,⟨Z2979,Z7492,Z2979,Z2979⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z4466 u63 63) u127 127),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1533 93),Z5522,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2382,(R (R Z6636 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3197,(R (R Z7711 u64 64) u92 92),Z3197,Z3197⟩⟩,⟨⟨Z980,(R Z4803 u72 72),Z980,Z980⟩,⟨Z1799,Z5677,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z6954,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3465,(R (R (R Z7829 u44 44) u64 64) u108 108),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R Z7851 u64 64),(R u1 Z10 1)⟩,⟨Z988,(R Z4813 u72 72),Z988,Z988⟩,⟨(R Z1813 u103 103),Z5700,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2577 49),(R (R (R Z6985 u44 44) u92 92) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z154,Z3741,Z154,Z154⟩,⟨(R u88 Z1182 88),Z5230,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1972,(R Z6026 u64 64),Z1972,Z1972⟩,⟨Z2780,(R Z7162 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z357,(R (R (R Z4046 u63 63) u72 72) u127 127),Z357,Z357⟩,⟨Z1406,Z5364,Z1406,Z1406⟩,⟨(R Z2185 u108 108),(R Z6398 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2987,(R Z7516 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4509 u63 63) u127 127),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),Z5530,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),(R (R Z6648 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3206,(R (R (R Z7716 u44 44) u92 92) u108 108),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3564,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,(R Z4847 u72 72),Z1019,Z1019⟩,⟨(R Z1844 u44 44),(R (R Z5737 u63 63) u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2616 113),(R Z7033 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1267 29),Z5259,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z6098 u64 64),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7269,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u14 Z465 14),(R (R Z4251 u63 63) u127 127),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1431,(R (R Z5417 u63 63) u127 127),Z1431,Z1431⟩,⟨(R Z2237 u108 108),Z6444,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3019,(R Z7560 u64 64),Z3019,Z3019⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4588 u63 63) u127 127),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5578,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2477 80),(R (R Z6724 u44 44) u108 108),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3320,Z7744,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1082 93),(R Z4886 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1870 u108 108),(R (R Z5816 u63 63) u127 127),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2674,Z7098,Z2674,Z2674⟩⟩,⟨⟨(R u14 Z264 14),Z3854,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1323,Z5304,Z1323,Z1323⟩,⟨(R u56 Z2050 56),Z6180,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u113 Z2928 113),Z7327,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z530,Z4318,Z530,Z530⟩,⟨(R u93 Z1488 93),Z5451,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),(R (R Z6530 u64 64) u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3056,(R (R Z7605 u44 44) u108 108),Z3056,Z3056⟩⟩,⟨⟨Z907,(R (R Z4705 u63 63) u127 127),Z907,Z907⟩,⟨Z1729,Z5605,Z1729,Z1729⟩,⟨(R u113 Z2512 113),Z6840,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3357,(R (R Z7776 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3675,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1134 88),Z5203,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1948,Z5958,Z1948,Z1948⟩,⟨Z2734,Z7140,Z2734,Z2734⟩⟩,⟨⟨Z308,(R Z3988 u72 72),Z308,Z308⟩,⟨Z1358,Z5337,Z1358,Z1358⟩,⟨(R u109 Z2128 109),Z6288,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2964,Z7368,Z2964,Z2964⟩⟩,⟨⟨Z550,Z4422,Z550,Z550⟩,⟨(R u29 Z1504 29),Z5489,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6584,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3105,(R Z7692 u92 92),Z3105,Z3105⟩⟩,⟨⟨Z955,(R (R (R Z4783 u63 63) u72 72) u127 127),Z955,Z955⟩,⟨Z1761,(R (R Z5646 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u49 Z2529 49),Z6869,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3428,(R Z7811 u64 64),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,(R Z4823 u72 72),Z993,Z993⟩,⟨Z1818,Z5708,Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R (R Z7002 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3760,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1200,Z5236,Z1200,Z1200⟩,⟨Z1976,Z6036,Z1976,Z1976⟩,⟨(R Z2784 u120 120),Z7205,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4192,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1410 u92 92),Z5375,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2189,(R Z6408 u92 92),Z2189,Z2189⟩,⟨Z2991,(R Z7530 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z724,Z4518,Z724,Z724⟩,⟨(R u29 Z1567 29),Z5537,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),Z6660,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3302,(R (R Z7722 u64 64) u92 92),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3581,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1027 88),(R Z4852 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1850,Z5750,Z1850,Z1850⟩,⟨(R u56 Z2633 56),(R Z7057 u92 92),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1287 93),(R (R Z5267 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2037 39),Z6120,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u56 Z2852 56),(R (R Z7274 u44 44) u108 108),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u14 Z478 14),Z4260,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1439 u12 12),Z5426,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2297 45),(R Z6496 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3033,Z7588,Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4612,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z5585 u63 63) u127 127),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2492 49),(R Z6747 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3326,(R (R Z7750 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,(R Z4896 u72 72),Z1105,Z1105⟩,⟨(R u109 Z1905 109),Z5845,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2678,Z7102,Z2678,Z2678⟩⟩,⟨⟨Z292,Z3864,Z292,Z292⟩,⟨Z1330,(R (R Z5311 u63 63) u127 127),Z1330,Z1330⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6228,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2942,(R (R (R Z7346 u44 44) u92 92) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R Z535 u12 12),Z4344,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1492 93),Z5455,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z6540,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z7612 u44 44) u108 108),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z922,Z4722,Z922,Z922⟩,⟨Z1736,Z5615,Z1736,Z1736⟩,⟨(R u113 Z2516 113),(R (R Z6849 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3378,(R (R (R Z7781 u44 44) u64 64) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,Z5209,Z1140,Z1140⟩,⟨Z1956,Z5980,Z1956,Z1956⟩,⟨(R u56 Z2747 56),Z7146,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z317,(R Z4000 u72 72),Z317,Z317⟩,⟨Z1365,Z5341,Z1365,Z1365⟩,⟨Z2146,Z6352,Z2146,Z2146⟩,⟨Z2970,(R (R Z7378 u44 44) u108 108),Z2970,Z2970⟩⟩,⟨⟨Z557,Z4442,Z557,Z557⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5501,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2356 109),(R (R Z6602 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7704 u64 64) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z962,(R Z4796 u72 72),Z962,Z962⟩,⟨(R u39 Z1770 39),Z5654,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2549 113),(R Z6880 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3455,(R (R Z7819 u44 44) u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1003,(R Z4827 u72 72),Z1003,Z1003⟩,⟨Z1824,Z5718,Z1824,Z1824⟩,⟨(R u113 Z2602 113),Z7014,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3764,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u88 Z1238 88),Z5244,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u39 Z1989 39),Z6070,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7220 u44 44) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R Z429 u13 13),Z4210,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1415,Z5385,Z1415,Z1415⟩,⟨(R Z2212 u44 44),(R (R Z6422 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2995,(R (R Z7539 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4546,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1591 93),Z5556,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6672 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R (R Z3312 u120 120) u127 127),(R (R Z7729 u64 64) u92 92),(R (R Z3312 u120 120) u127 127),(R (R Z3312 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1039 u92 92),(R Z4859 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1857,(R (R Z5782 u63 63) u127 127),Z1857,Z1857⟩,⟨Z2648,(R (R Z7061 u44 44) u108 108),Z2648,Z2648⟩⟩,⟨⟨Z247,Z3831,Z247,Z247⟩,⟨Z1304,Z5280,Z1304,Z1304⟩,⟨(R u56 Z2042 56),Z6138,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7311,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z495,Z4278,Z495,Z495⟩,⟨(R u29 Z1474 29),Z5432,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R (R (R Z6508 u44 44) u92 92) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3045,Z7593,Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5593,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2502 49),(R Z6805 u64 64),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3333,Z7760,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨(R Z1118 u24 24),(R (R (R Z4903 u63 63) u72 72) u127 127),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1924,(R (R Z5856 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u49 Z2682 49),(R (R (R Z7121 u44 44) u92 92) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3874,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1350,Z5320,Z1350,Z1350⟩,⟨Z2083,Z6256,Z2083,Z2083⟩,⟨Z2950,Z7356,Z2950,Z2950⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4365 u63 63) u127 127),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1496 93),Z5462,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),Z6552,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3080,(R (R (R Z7617 u44 44) u64 64) u108 108),Z3080,Z3080⟩⟩,⟨⟨Z927,(R Z4769 u72 72),Z927,Z927⟩,⟨Z1751,Z5623,Z1751,Z1751⟩,⟨(R u113 Z2520 113),Z6858,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3399,(R (R Z7798 u44 44) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1169 u24 24),Z5215,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1962,Z5998,Z1962,Z1962⟩,⟨Z2754,Z7150,Z2754,Z2754⟩⟩,⟨⟨Z343,(R Z4024 u72 72),Z343,Z343⟩,⟨Z1381,Z5349,Z1381,Z1381⟩,⟨Z2170,Z6364,Z2170,Z2170⟩,⟨Z2975,(R (R (R Z7382 u44 44) u64 64) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z593 76),Z4458,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1528 93),Z5516,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),(R (R Z6630 u44 44) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3182 u64 64),(R Z7708 u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z970,(R Z4800 u72 72),Z970,Z970⟩,⟨(R u39 Z1783 39),(R (R Z5671 u63 63) u127 127),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2553 113),Z6895,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3462,(R (R Z7823 u44 44) u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1010 u24 24),(R (R (R Z4837 u63 63) u72 72) u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1831,Z5732,Z1831,Z1831⟩,⟨(R u113 Z2612 113),(R (R Z7020 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3774,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z5253,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨(R u39 Z2001 39),Z6084,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R Z7250 u44 44) u108 108),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4242,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1422,(R (R Z5402 u63 63) u127 127),Z1422,Z1422⟩,⟨Z2232,Z6432,Z2232,Z2232⟩,⟨Z2999,(R (R Z7549 u44 44) u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4552 u63 63) u127 127),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5570,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2469,(R Z6700 u64 64),Z2469,Z2469⟩,⟨(R Z3316 u120 120),(R Z7740 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1065,(R Z4869 u72 72),Z1065,Z1065⟩,⟨(R Z1866 u108 108),Z5802,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2664,Z7086,Z2664,Z2664⟩⟩,⟨⟨(R u14 Z258 14),Z3843,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1315,Z5295,Z1315,Z1315⟩,⟨(R u56 Z2046 56),Z6152,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u49 Z2902 49),Z7323,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4310 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1484 93),Z5441,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R Z6518 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3050 u127 127),Z7599,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z894,(R (R Z4672 u63 63) u127 127),Z894,Z894⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5599,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R Z6817 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3341,(R (R Z7769 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1124 88),Z5196,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1940,(R (R Z5867 u63 63) u127 127),Z1940,Z1940⟩,⟨(R u113 Z2719 113),Z7133,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z302,Z3878,Z302,Z302⟩,⟨(R Z1354 u92 92),(R (R Z5326 u63 63) u127 127),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2115 109),Z6272,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2959,(R (R Z7363 u44 44) u108 108),Z2959,Z2959⟩⟩,⟨⟨(R u76 Z545 76),Z4396,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1500,Z5475,Z1500,Z1500⟩,⟨(R u45 Z2332 45),(R Z6568 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z7631 u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z933,(R Z4775 u72 72),Z933,Z933⟩,⟨Z1755,Z5638,Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R (R Z6863 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R (R (R Z7802 u44 44) u64 64) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3733,Z139,Z139⟩,⟨(R u88 Z1175 88),Z5220,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1967,Z6008,Z1967,Z1967⟩,⟨Z2770,(R (R Z7154 u44 44) u108 108),Z2770,Z2770⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4041 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1402,Z5360,Z1402,Z1402⟩,⟨Z2180,(R (R Z6376 u44 44) u108 108),Z2180,Z2180⟩,⟨Z2983,(R (R Z7494 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4468 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1535 93),Z5523,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),(R (R Z6638 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3199,(R (R (R Z7712 u44 44) u92 92) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z983,(R Z4806 u72 72),Z983,Z983⟩,⟨Z1800,(R (R Z5679 u63 63) u127 127),Z1800,Z1800⟩,⟨(R u113 Z2557 113),(R Z6958 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3467,(R (R Z7830 u44 44) u108 108),Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32523 ok32523)
