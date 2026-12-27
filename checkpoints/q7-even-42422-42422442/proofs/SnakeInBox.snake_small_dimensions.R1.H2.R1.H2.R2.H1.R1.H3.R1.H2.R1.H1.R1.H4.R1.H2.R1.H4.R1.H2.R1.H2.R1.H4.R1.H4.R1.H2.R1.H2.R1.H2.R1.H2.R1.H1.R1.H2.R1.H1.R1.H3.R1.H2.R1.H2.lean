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
private def s22028 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 10469531676) (lf 548869) (lf 548869)) (node (lf 10671538318) (lf 123156845821996) (lf 10671538318) (lf 10671538318)) (node (lf 15503909063) (lf 127557308317776) (lf 15503909063) (lf 15503909063)) (lf 7449976939)) (node (node (lf 10268778631) (lf 13423370312) (lf 10268778631) (lf 10268778631)) (node (lf 11068532865973856059404) (lf 78074452492296) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 100344237589254090412032012) (lf 7852597337)) (node (node (lf 10671480971) (lf 7379400274593406222360) (lf 10671480971) (lf 10671480971)) (node (lf 65424633159703) (lf 7969930265536739541004) (lf 65424633159703) (lf 65424633159703)) (lf 65426915254295) (lf 3309867)) (node (node (lf 118207768879251) (lf 8264961085922410414108) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094009373) (lf 1949806) (lf 4094009373) (lf 4094009373)) (lf 12986944728738600517712) (lf 3449251))) (node (node (node (lf 1597587) (lf 10940039198) (lf 1597587) (lf 1597587)) (node (lf 12148121765) (lf 7896125293534955274286) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 7674728341350577111096) (lf 44535120437257) (lf 44535120437257)) (lf 130307430383788)) (node (node (lf 13624254603) (lf 5829855753602429288464) (lf 13624254603) (lf 13624254603)) (node (lf 96218744414351) (lf 108860778528776) (lf 96218744414351) (lf 96218744414351)) (lf 130305886822541) (lf 1843393)) (node (node (lf 114908697059469) (lf 7527046284777389129752) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010591510958326464662) (lf 127552879132686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1108004270019068102) (lf 3350935)) (node (node (lf 7896026205551489900678) (lf 6715398556030482104350) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4228243487) (lf 114362497499206) (lf 4228243487) (lf 4228243487)) (lf 1925351) (lf 878288798419763216))) (node (node (node (lf 11074117765) (lf 963864889196724268) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 112162266251316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 8560181070686570725444) (lf 119310502125705) (lf 119310502125705)) (lf 202317388120144)) (node (node (lf 112709673787531) (lf 6641539514444890226704) (lf 112709673787531) (lf 112709673787531)) (node (lf 16308936883) (lf 7969885227341442498568) (lf 16308936883) (lf 16308936883)) (lf 130855844004038) (lf 3293449)) (node (node (lf 1220629) (lf 105563317338136) (lf 1220629) (lf 1220629)) (node (lf 106115288719541) (lf 9003074038853966594068) (lf 106115288719541) (lf 106115288719541)) (lf 123709622395033) (lf 3457353)) (node (node (lf 101715094462613) (lf 8265042151815214858270) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028280) (lf 135255768875116) (lf 175926223028280) (lf 175926223028280)) (lf 6778560549) (lf 783715955561054232))) (node (node (node (lf 10134610055) (lf 12080021539) (lf 10134610055) (lf 10134610055)) (node (lf 1400875) (lf 8265042170506912530496) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 8560262136579375169606) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16443539636)) (node (node (lf 7527046280383705464964) (lf 98965710602256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101716973740197) (lf 107761535320076) (lf 101716973740197) (lf 101716973740197)) (lf 15101206729) (lf 3522845)) (node (node (lf 810733705035423890) (lf 6641602571436743295004) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1414164371881738282) (lf 129753378816036) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 6510321741) (lf 3473761)) (node (node (lf 1279072873654419468) (lf 8264952087519248678956) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 11953940561512599404548) (lf 108864805060676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 6912794663) (lf 783715955829489692)))) (node (node (node (node (lf 1138821) (lf 1008895937198424092) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 7527082325669036064814) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 127557845188696) (lf 44535120453701) (lf 44535120453701)) (lf 1071986469458493610)) (node (node (lf 110510650499205) (lf 13690830915) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812884109) (lf 1114120) (lf 130304812884109) (lf 130304812884109)) (lf 100344827939109294114897932) (lf 1693418338862825528)) (node (node (lf 11745222791) (lf 6420178589958019465240) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 90169483231246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 103366625961301253300994070) (lf 3359023)) (node (node (lf 118207768879239) (lf 109961632350236) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559213) (lf 108863999754296) (lf 12953559213) (lf 12953559213)) (lf 1585320401323098192) (lf 3375485))) (node (node (node (lf 1409359877) (lf 963877533244899358) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 7084369478396991160372) (lf 15369281669) (lf 15369281669)) (node (lf 57730333810761) (lf 7969885253729721565240) (lf 57730333810761) (lf 57730333810761)) (lf 1958123)) (node (node (lf 15944059559947) (lf 6715299469142098378768) (lf 15944059559947) (lf 15944059559947)) (node (lf 855780147877691534) (lf 129751499767816) (lf 855780147877691534) (lf 855780147877691534)) (lf 8707854109071898132620) (lf 3227907)) (node (node (lf 936828446616682632) (lf 6715398552731947221016) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651826838) (lf 1212436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1108003719927611542) (lf 3473729)) (node (node (lf 48929945346069) (lf 7895990176750040891422) (lf 48929945346069) (lf 48929945346069)) (node (lf 1581247) (lf 135253218738246) (lf 1581247) (lf 1581247)) (lf 1990891) (lf 864780748316999696))) (node (node (node (lf 13221798021) (lf 864786796906020910) (lf 13221798021) (lf 13221798021)) (node (lf 15637880999) (lf 123157382692916) (lf 15637880999) (lf 15637880999)) (node (lf 128107668906181) (lf 8560226106682844512324) (lf 128107668906181) (lf 128107668906181)) (lf 16577880275)) (node (node (lf 86321394720901) (lf 86871082516496) (lf 86321394720901) (lf 86321394720901)) (node (lf 8929043885775664726162) (lf 7969930263337716285448) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 130855441318030) (lf 3457297)) (node (node (lf 29139004497941) (lf 109961363914776) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288719513) (lf 114359276273686) (lf 106115288719513) (lf 106115288719513)) (lf 1008925627905540248) (lf 3490125)) (node (node (lf 101715094446217) (lf 123155906297886) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115624304824) (lf 107763280150566) (lf 106115624304824) (lf 106115624304824)) (lf 15638241445) (lf 864780748853870616))) (node (node (node (lf 13355901063) (lf 963869287243235380) (lf 13355901063) (lf 13355901063)) (node (lf 11611234443) (lf 8265105220901695832128) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 8707836094666878156880) (lf 15772262603) (lf 15772262603)) (lf 16577880279)) (node (node (lf 1171471) (lf 100065222246416) (lf 1171471) (lf 1171471)) (node (lf 101716973625493) (lf 129751768203276) (lf 101716973625493) (lf 101716973625493)) (lf 114912724066449) (lf 3473695)) (node (node (lf 1237015) (lf 94568469331996) (lf 1237015) (lf 1237015)) (node (lf 1564851) (lf 118758396592166) (lf 1564851) (lf 1564851)) (lf 6241755165) (lf 3162467)) (node (node (lf 103364630315148) (lf 8264961094718503436332) (lf 103364630315148) (lf 103364630315148)) (node (lf 1026932878649893058) (lf 129755526299716) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 15638257831) (lf 819744752848519196)))) (node (node (node (node (lf 1138823) (lf 810737553727979550) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 7527091332868290822190) (lf 1368227) (lf 1368227)) (node (lf 48933703852103) (lf 135254426697816) (lf 48933703852103) (lf 48933703852103)) (lf 892973)) (node (node (lf 10268844169) (lf 1008918479804039244) (lf 10268844169) (lf 10268844169)) (node (lf 1062952877763674252) (lf 114358336749576) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 130305886871693) (lf 208914994790492)) (node (node (lf 9346855575561) (lf 7526983234382605828120) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 108861181181966) (lf 101717107859607) (lf 101717107859607)) (lf 119311441748119) (lf 3359031)) (node (node (lf 118209782145171) (lf 117658213859356) (lf 118209782145171) (lf 118209782145171)) (node (lf 12684992669) (lf 129754720993336) (lf 12684992669) (lf 12684992669)) (lf 123709823844560) (lf 3473789))) (node (node (node (lf 2483134469) (lf 819749701120606252) (lf 2483134469) (lf 2483134469)) (node (lf 30239724199943) (lf 7527136372163099492404) (lf 30239724199943) (lf 30239724199943)) (node (lf 99135754527527676485877828) (lf 9002983986652628320312) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1958063)) (node (node (lf 42333143965709) (lf 5829873768000938803216) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176664227982) (lf 7674674271766769500168) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 16040730827) (lf 3350935)) (node (node (lf 114358941221000) (lf 7895990173451506008088) (lf 114358941221000) (lf 114358941221000)) (node (lf 3825655861) (lf 114359142055956) (lf 3825655861) (lf 3825655861)) (lf 5973401673) (lf 3195205)) (node (node (lf 31337759285257) (lf 8264952079822667284510) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819226783) (lf 127557845188696) (lf 12819226783) (lf 12819226783)) (lf 1990819) (lf 9663963152))) (node (node (node (lf 4764803079) (lf 918841538044854318) (lf 4764803079) (lf 4764803079)) (node (lf 15637717129) (lf 8265006136212335362102) (lf 15637717129) (lf 15637717129)) (node (lf 119311039013001) (lf 8707836088069808390212) (lf 119311039013001) (lf 119311039013001)) (lf 2007157)) (node (node (lf 112710479126669) (lf 7527046280379342618640) (lf 112710479126669) (lf 112710479126669)) (node (lf 29140480991253) (lf 8560262102494514708488) (lf 29140480991253) (lf 29140480991253)) (lf 53331750395921) (lf 3375385)) (node (node (lf 99516071190675) (lf 117657945423896) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622745) (lf 135249997512726) (lf 12416622745) (lf 12416622745)) (lf 761931) (lf 3359067)) (node (node (lf 828746454143238280) (lf 95669054717996) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 680003) (lf 134151559610406) (lf 680003) (lf 680003)) (lf 16443547813) (lf 10939990040))) (node (node (node (lf 13745036271623) (lf 12214362166) (lf 13745036271623) (lf 13745036271623)) (node (lf 15771984011) (lf 123158724870216) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 9076843033735778336848) (lf 15772246155) (lf 15772246155)) (lf 16577650871)) (node (node (lf 96216999387275) (lf 112159850332176) (lf 96216999387275) (lf 96216999387275)) (node (lf 9002857885867424759956) (lf 108861046964236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1728595) (lf 3195173)) (node (node (lf 30238650327059) (lf 7895990175650529263644) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548349) (lf 135251071254566) (lf 1548349) (lf 1548349)) (lf 14832738461) (lf 3285391)) (node (node (lf 990895282651824268) (lf 7896071249239915102252) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1026932878448541828) (lf 114362497499206) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 16577781927) (lf 864776894858919964)))) (node (node (node (node (lf 1204363) (lf 900827138461597726) (lf 1204363) (lf 1204363)) (node (lf 29140078338053) (lf 105564793733166) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166964745) (lf 130857722298476) (lf 48933166964745) (lf 48933166964745)) (lf 130307497500845)) (node (node (lf 7379382255801213173892) (lf 15033720928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142112669538808283150) (lf 130851011411976) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 121510062301325) (lf 1711431637323710524)) (node (node (lf 1224988445433233416) (lf 6420241640352802766872) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968418967) (lf 134149948997646) (lf 135801968418967) (lf 135801968418967)) (lf 135804116164807) (lf 3522871)) (node (node (lf 6715326495144419672198) (lf 7379472335485979164702) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592303) (lf 118760409858116) (lf 4362592303) (lf 4362592303)) (lf 1925349) (lf 878285499884830736))) (node (node (node (lf 10000343173) (lf 918841537910636588) (lf 10000343173) (lf 10000343173)) (node (lf 11745419399) (lf 7527172400960118521908) (lf 11745419399) (lf 11745419399)) (node (lf 110514274869385) (lf 9003074058645175894072) (lf 110514274869385) (lf 110514274869385)) (lf 7315726417)) (node (node (lf 81000833945388945089052676) (lf 7084252365015470014480) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187603) (lf 8560172030501967134728) (lf 3557187603) (lf 3557187603)) (lf 16040730767) (lf 3514795)) (node (node (lf 14161191059) (lf 98966247473176) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 134150351650836) (lf 35737953542169) (lf 35737953542169)) (lf 5973286937) (lf 3211591)) (node (node (lf 10330573028832560988180) (lf 105563719991326) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047702584) (lf 135254426697816) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852630117) (lf 963877532305375248))) (node (node (node (lf 9597689991) (lf 963877534318641198) (lf 9597689991) (lf 9597689991)) (node (lf 127554490237064) (lf 112162400469046) (lf 127554490237064) (lf 127554490237064)) (node (lf 7969930299079227113608) (lf 7969930297422576746566) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7852564533)) (node (node (lf 112711552835717) (lf 95667175669776) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864357) (lf 90169349013516) (lf 64325255864357) (lf 64325255864357)) (lf 6510223377) (lf 3391773)) (node (node (lf 99516071190661) (lf 6641539521041959993372) (lf 99516071190661) (lf 99516071190661)) (node (lf 499763) (lf 101166076067876) (lf 499763) (lf 499763)) (lf 1810635) (lf 3318163)) (node (node (lf 972878684850667656) (lf 7084360466799689891884) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1728707) (lf 127555697705016) (lf 1728707) (lf 1728707)) (lf 7449927751) (lf 734173611149213724))) (node (node (node (lf 9740205143286557491204) (lf 1008911880586788928) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926403964965) (lf 8265105227498765598796) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388872717) (lf 9003074076237361938520) (lf 44535388872717) (lf 44535388872717)) (lf 7986913337)) (node (node (lf 96217938927759) (lf 6346382606463792283672) (lf 96217938927759) (lf 96217938927759)) (node (lf 1499191) (lf 7231952416195958210572) (lf 1499191) (lf 1499191)) (lf 1089988771729391762) (lf 3211559)) (node (node (lf 47832447049751) (lf 98966515908636) (lf 47832447049751) (lf 47832447049751)) (node (lf 532541) (lf 1704016) (lf 532541) (lf 532541)) (lf 6376054815) (lf 3482023)) (node (node (lf 1288081174635470870) (lf 112161729380396) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12027736550504384708614) (lf 130855172161606) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 860233) (lf 918823944650850332))))) (node (node (node (node (node (lf 548883) (lf 13087506460) (lf 548883) (lf 548883)) (node (lf 12751986838) (lf 8265105209906579554348) (lf 12751986838) (lf 12751986838)) (node (lf 14430036103) (lf 129756331606096) (lf 14430036103) (lf 14430036103)) (lf 16040960235)) (node (node (lf 110511187370119) (lf 963880277192015939) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119232770189) (lf 81372987424776) (lf 95119232770189) (lf 95119232770189)) (lf 100344827885064449117683724) (lf 7852597305)) (node (node (lf 11745222795) (lf 85772107743256) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855654) (lf 9002947933666353479692) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 65426781003847) (lf 3375405)) (node (node (lf 87421443301511) (lf 7379562406379015110684) (lf 87421443301511) (lf 87421443301511)) (node (lf 499757) (lf 1998964) (lf 499757) (lf 499757)) (lf 1585320401457348696) (lf 3539321))) (node (node (node (lf 7158066364012550996100) (lf 10603749406) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 117659421818926) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745221) (lf 7969876246530466807864) (lf 57730333745221) (lf 57730333745221)) (lf 1957999)) (node (node (lf 11476787339) (lf 6346364587667236257808) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971431) (lf 114358336749576) (lf 131403384971431) (lf 131403384971431)) (lf 8707854109071898132676) (lf 1835200)) (node (node (lf 114908697059465) (lf 94568200896536) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651925158) (lf 134149948997646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 972895731106496662) (lf 3375425)) (node (node (lf 7896026205551422750854) (lf 7379481342685233922078) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 118760544075846) (lf 12953575607) (lf 12953575607)) (lf 1990887) (lf 774708755769425936))) (node (node (node (lf 13221601413) (lf 810743601377476654) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 7896125296833490157620) (lf 12416508069) (lf 12416508069)) (node (lf 128106595147913) (lf 8707755023276515573828) (lf 128106595147913) (lf 128106595147913)) (lf 7718199347)) (node (node (lf 95118293049483) (lf 6715326490739862650896) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282388627) (lf 8560181037701221892104) (lf 12282388627) (lf 12282388627)) (lf 114362766901390) (lf 3178765)) (node (node (lf 15944596496403) (lf 7896071238244798824472) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416639157) (lf 1228822) (lf 12416639157) (lf 12416639157)) (lf 123159866687688) (lf 3244363)) (node (node (lf 101715094462601) (lf 112160789856286) (lf 101715094462601) (lf 101715094462601)) (node (lf 175926223011896) (lf 108862657576996) (lf 175926223011896) (lf 175926223011896)) (lf 15906709733) (lf 878297595049787416))) (node (node (node (lf 11208351879) (lf 12080930868) (lf 11208351879) (lf 11208351879)) (node (lf 3154485291) (lf 112163071557696) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 9002983994349209714758) (lf 1663051) (lf 1663051)) (lf 2023543)) (node (node (lf 7527046286980976582794) (lf 8264952072126085890064) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 99517816152213) (lf 108861046964236) (lf 99517816152213) (lf 99517816152213)) (lf 14027399313) (lf 3359007)) (node (node (lf 810731505810817156) (lf 6715389547731715719196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1564861) (lf 134151425392676) (lf 1564861) (lf 1564861)) (lf 794717) (lf 3490145)) (node (node (lf 1279072875734867988) (lf 7379517379178834346028) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 125907840344261) (lf 114362363281476) (lf 125907840344261) (lf 125907840344261)) (lf 16040927463) (lf 783712101566103580)))) (node (node (node (node (lf 1204357) (lf 1008892084880957468) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 98967723868206) (lf 352291) (lf 352291)) (node (lf 48933166964805) (lf 129756868477016) (lf 48933166964805) (lf 48933166964805)) (lf 1941613)) (node (node (lf 10268778629) (lf 13691805772) (lf 10268778629) (lf 10268778629)) (node (lf 846771849111306380) (lf 101164197019656) (lf 846771849111306380) (lf 846771849111306380)) (lf 114912724082829) (lf 1693418338862694456)) (node (node (lf 11745353871) (lf 6641539518842936737816) (lf 11745353871) (lf 11745353871)) (node (lf 101717107957927) (lf 91268994875406) (lf 101717107957927) (lf 101717107957927)) (lf 103367511432038939215151126) (lf 3277107)) (node (node (lf 118209782161559) (lf 7896107269240841109532) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559197) (lf 114361557975096) (lf 12953559197) (lf 12953559197)) (lf 15101305049) (lf 3391869))) (node (node (node (lf 2483101701) (lf 783720904101576748) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 7379517383576880857140) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 7969930289725995352120) (lf 48933703852041) (lf 48933703852041)) (lf 16040943791)) (node (node (lf 24740957888523) (lf 7379382255796850196496) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664260774) (lf 130851011411976) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 8707854107422429315212) (lf 3260675)) (node (node (lf 936828446616682632) (lf 7379481339386699038744) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 101165002326036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1777753) (lf 3506497)) (node (node (lf 31337759301641) (lf 7379508364282998194206) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292335) (lf 118761215164496) (lf 12819292335) (lf 12819292335)) (lf 1925315) (lf 900799095143686160))) (node (node (node (lf 7231862348606289805445) (lf 900827139535339566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637733513) (lf 8265105214304626065460) (lf 15637733513) (lf 15637733513)) (node (lf 119310502109321) (lf 8707800059272789360708) (lf 119310502109321) (lf 119310502109321)) (lf 16577880243)) (node (node (lf 95117487743109) (lf 6420241635954756255760) (lf 95117487743109) (lf 95117487743109)) (node (lf 1482805) (lf 8560226073697495678984) (lf 1482805) (lf 1482805)) (lf 1712209) (lf 3277077)) (node (node (lf 10182728842672787832836) (lf 7896107267041817853976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416639129) (lf 118757322850326) (lf 12416639129) (lf 12416639129)) (lf 123159866572952) (lf 3359063)) (node (node (lf 119307280490633) (lf 8265105202209998159902) (lf 119307280490633) (lf 119307280490633)) (node (lf 565315) (lf 108862791794726) (lf 565315) (lf 565315)) (lf 16443613413) (lf 900803493189935128))) (node (node (node (lf 13356032135) (lf 864791194952532022) (lf 13356032135) (lf 13356032135)) (node (lf 15772000427) (lf 112163608428616) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 9002983999846767853648) (lf 13758980235) (lf 13758980235)) (lf 16577880247)) (node (node (lf 25840603766799) (lf 105562780467216) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460757) (lf 134149814779916) (lf 134702859460757) (lf 134702859460757)) (lf 123709085556881) (lf 3490079)) (node (node (lf 30238650343447) (lf 7895981168451274506268) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564843) (lf 127554489745446) (lf 1564843) (lf 1564843)) (lf 761885) (lf 3309923)) (node (node (lf 120956816359564) (lf 7379562415175108132908) (lf 120956816359564) (lf 120956816359564)) (node (lf 918844288368394372) (lf 130855037943876) (lf 918844288368394372) (lf 918844288368394372)) (lf 16040911047) (lf 819740898585133084)))) (node (node (node (node (lf 1204359) (lf 819744752982736926) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 100067235512366) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 129757942218856) (lf 57729796874311) (lf 57729796874311)) (lf 7315497005)) (node (node (lf 110511187435657) (lf 14362632278) (lf 110511187435657) (lf 110511187435657)) (node (lf 8707709974640019669132) (lf 118756383326216) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 130306155323589) (lf 208914994790460)) (node (node (lf 44531361898509) (lf 86871619387416) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802102669463) (lf 118756785979406) (lf 135802102669463) (lf 135802102669463)) (lf 135804250415303) (lf 3408183)) (node (node (lf 100615985488007) (lf 123155772080156) (lf 100615985488007) (lf 100615985488007)) (node (lf 864795044384964764) (lf 134152767569976) (lf 864795044384964764) (lf 864795044384964764)) (lf 827459) (lf 3506557))) (node (node (node (lf 4630683653) (lf 864785697394393132) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 105565196386356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135754527527676485877768) (lf 9076770962947600744504) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7449976937)) (node (node (lf 42334217707533) (lf 6420169578360718196752) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 7305793433487435923464) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14027415695) (lf 3416479)) (node (node (lf 1543675923) (lf 6715425574329711493144) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 118757188632596) (lf 35737953558553) (lf 35737953558553)) (lf 5973401625) (lf 3293509)) (node (node (lf 48929945329673) (lf 100066161770526) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564847) (lf 129756868477016) (lf 1564847) (lf 1564847)) (lf 8929278100447367282850) (lf 9664225296))) (node (node (node (lf 1543626759) (lf 11677319203) (lf 1543626759) (lf 1543626759)) (node (lf 15637880969) (lf 7527172402059630149686) (lf 15637880969) (lf 15637880969)) (node (lf 128107132035209) (lf 9002983993249698086980) (lf 128107132035209) (lf 128107132035209)) (lf 958579)) (node (node (lf 112711552868493) (lf 94567664025616) (lf 112711552868493) (lf 112711552868493)) (node (lf 64324987412517) (lf 9002983960264349253640) (lf 64324987412517) (lf 64324987412517)) (lf 5436448785) (lf 3424537)) (node (node (lf 99516339626131) (lf 123155503644696) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526425) (lf 7674674279463350894614) (lf 12953526425) (lf 12953526425)) (lf 778315) (lf 3391835)) (node (node (lf 972861642219094152) (lf 7895990184446622285868) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1614019) (lf 9003074048749571244070) (lf 1614019) (lf 1614019)) (lf 15369543845) (lf 10201096216))) (node (node (node (lf 40133852274697) (lf 918839888039215168) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 8265105225299742343240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679437) (lf 9003074071839315427408) (lf 1679437) (lf 1679437)) (lf 1112522164304265398)) (node (node (lf 9731956875) (lf 117657408552976) (lf 9731956875) (lf 9731956875)) (node (lf 9002839869819446395028) (lf 114358605185036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16309215443) (lf 3309861)) (node (node (lf 47830836371475) (lf 6715425576528734748700) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575925) (lf 1507384) (lf 4362575925) (lf 4362575925)) (lf 123160135041180) (lf 3375473)) (node (node (lf 1302559) (lf 7527172396562072010796) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 118760544075846) (lf 1630279) (lf 1630279)) (lf 15503777959) (lf 878307490923020316)))) (node (node (node (node (lf 1335435) (lf 918823944785068062) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 8265006131814288850990) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259986953) (lf 134156257230956) (lf 57729259986953) (lf 57729259986953)) (lf 130307833233612)) (node (node (lf 1006739467) (lf 15033172035) (lf 1006739467) (lf 1006739467)) (node (lf 11142328842320922066958) (lf 134149546344456) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 130306155323533) (lf 2023663)) (node (node (lf 1225023080250851340) (lf 6641602569237720039448) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 105015642742935) (lf 135249460641806) (lf 105015642742935) (lf 105015642742935)) (lf 118211661586583) (lf 3359035)) (node (node (lf 7895918115861830975622) (lf 7527046288075924013086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592287) (lf 127556503011396) (lf 4362592287) (lf 4362592287)) (lf 1990885) (lf 702640711203520528))) (node (node (node (lf 11074084997) (lf 11544059948) (lf 11074084997) (lf 11074084997)) (node (lf 15503581351) (lf 109963242962996) (lf 15503581351) (lf 15503581351)) (node (lf 119311039013063) (lf 9076897063737167347768) (lf 119311039013063) (lf 119311039013063)) (lf 202317522370664)) (node (node (lf 81000834017446539126980612) (lf 85771570872336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92487031301390908245950482) (lf 8707745983091911983112) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 16040681671) (lf 3547567)) (node (node (lf 12013723795) (lf 7896017195049270280216) (lf 12013723795) (lf 12013723795)) (node (lf 4362543157) (lf 134150351650836) (lf 4362543157) (lf 4362543157)) (lf 123709622509769) (lf 3293511)) (node (node (lf 10330573028832560988168) (lf 8265006123018195828766) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047702584) (lf 129757942218856) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7315693605) (lf 878287699444989976))) (node (node (node (lf 10134560903) (lf 819754099167117364) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279761125512) (lf 8265060179407863906358) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8560226109437932765320) (lf 8560226107782356140102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443654372)) (node (node (lf 112711552966797) (lf 8264925050528321617936) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 91268860657676) (lf 64324987297813) (lf 64324987297813)) (lf 14027432137) (lf 3440925)) (node (node (lf 99516339626117) (lf 86871887822876) (lf 99516339626117) (lf 99516339626117)) (node (lf 499755) (lf 107763145932836) (lf 499755) (lf 499755)) (lf 1728715) (lf 3375457)) (node (node (lf 972878684850651272) (lf 7527082324569524437036) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1613893) (lf 129754720993336) (lf 1613893) (lf 1613893)) (lf 7449927719) (lf 711654507528044572))) (node (node (node (lf 84122371432583) (lf 1008913531800387648) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403915789) (lf 123159664394326) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 9076897081329353392216) (lf 59928820162573) (lf 59928820162573)) (lf 7986815065)) (node (node (lf 10671497359) (lf 6420169582758764707864) (lf 10671497359) (lf 10671497359)) (node (lf 65424767508519) (lf 7674674273965792755724) (lf 65424767508519) (lf 65424767508519)) (lf 1761367) (lf 3227943)) (node (node (lf 84023517438318590189256710) (lf 7379517370382741323804) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4094074925) (lf 1769560) (lf 4094074925) (lf 4094074925)) (lf 1843297) (lf 3252619)) (node (node (lf 1288081174635470862) (lf 7896125292435443646508) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 14430052551) (lf 134153707094086) (lf 14430052551) (lf 14430052551)) (lf 15638257865) (lf 918820090991370268))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963856087936163868) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12751986830) (lf 6715425586424339398702) (lf 12751986830) (lf 12751986830)) (node (lf 8486466154191170060422) (lf 130855843250256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906726059)) (node (node (lf 13490004103) (lf 963880284506996808) (lf 13490004103) (lf 13490004103)) (node (lf 130303739125901) (lf 82472499068936) (lf 130303739125901) (lf 130303739125901)) (lf 100344827939109294114947084) (lf 7852466233)) (node (node (lf 96217938911367) (lf 7895909108658213191704) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 8707836057283482812428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 65426780905495) (lf 3391789)) (node (node (lf 100615985504407) (lf 7527136358968959959068) (lf 100615985504407) (lf 100615985504407)) (node (lf 499741) (lf 2015350) (lf 499741) (lf 499741)) (lf 1585320401457348688) (lf 3187075))) (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (node (lf 15369347237) (lf 123156980039726) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 8707746009480191049784) (lf 48933166948361) (lf 48933166948361)) (lf 7449927727)) (node (node (lf 909820592747806859) (lf 6420151563962208682000) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 131403384971407) (lf 118756383326216) (lf 131403384971407) (lf 131403384971407)) (lf 8117504253868195217548) (lf 3162371)) (node (node (lf 114908697043081) (lf 7895981166252251250712) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925142) (lf 82473304375316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1108004270019068054) (lf 3408193)) (node (node (lf 1253401) (lf 7527055295275178770462) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 127556637229126) (lf 12953575599) (lf 12953575599)) (lf 1892547) (lf 774698305241579536))) (node (node (node (lf 11074183301) (lf 819750800632234030) (lf 11074183301) (lf 11074183301)) (node (lf 15637733541) (lf 8265060178308352278580) (lf 15637733541) (lf 15637733541)) (node (lf 128107132035269) (lf 9002902928456405270596) (lf 128107132035269) (lf 128107132035269)) (lf 16577896691)) (node (node (lf 112710479093899) (lf 7379409277394614468624) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308953267) (lf 8707754990291166740488) (lf 16308953267) (lf 16308953267)) (lf 130855844003982) (lf 3375377)) (node (node (lf 29139004465171) (lf 8265006119719660945432) (lf 29139004465171) (lf 29139004465171)) (node (lf 101717107974297) (lf 101165136543766) (lf 101717107974297) (lf 101717107974297)) (lf 123159866687640) (lf 3391821)) (node (node (lf 119307280507017) (lf 7896125284738862252062) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953575609) (lf 134151425392676) (lf 12953575609) (lf 12953575609)) (lf 16443580645) (lf 810731499300347928))) (node (node (node (lf 13355835527) (lf 12080144436) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 117660629778496) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328511995280900106) (lf 9003074066341757288518) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 7986896951)) (node (node (lf 7527046286980775231620) (lf 7379517363785671557136) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 114358605185036) (lf 103916265447589) (lf 103916265447589)) (lf 15101206673) (lf 3408159)) (node (node (lf 810733704834072708) (lf 7084324429206577840156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1548467) (lf 1359910) (lf 1548467) (lf 1548467)) (lf 6510321693) (lf 3514795)) (node (node (lf 1279072875734867980) (lf 7527091331768779194412) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 112713432342661) (lf 118760409858116) (lf 112713432342661) (lf 112713432342661)) (lf 16577798375) (lf 878297595318222876)))) (node (node (node (node (lf 1335429) (lf 774708756708950046) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 7896017207143898185774) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 130856380121176) (lf 57729259987013) (lf 57729259987013)) (lf 893035)) (node (node (lf 110511187370117) (lf 963882476215304259) (lf 110511187370117) (lf 110511187370117)) (node (lf 1062952877763674276) (lf 107761266884616) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 130305886871749) (lf 1693418338057388088)) (node (node (lf 6420178585566483398790) (lf 6715326495137909162008) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101717107957911) (lf 1163278) (lf 101717107957911) (lf 101717107957911)) (lf 119311441748167) (lf 3391797)) (node (node (lf 100615985488019) (lf 112160655638556) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685058221) (lf 118759604551736) (lf 12685058221) (lf 12685058221)) (lf 15101305041) (lf 3416479))) (node (node (node (lf 4630585349) (lf 783720897659125804) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 100067638165556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 8707800052675719594040) (lf 57729796874249) (lf 57729796874249)) (lf 1958119)) (node (node (lf 24740152582149) (lf 7526956208386795044880) (lf 24740152582149) (lf 24740152582149)) (node (lf 1071952929991475342) (lf 134149546344456) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 8707854109071898083468) (lf 3293443)) (node (node (lf 114358941237388) (lf 7527055291976643887128) (lf 114358941237388) (lf 114358941237388)) (node (lf 1515577) (lf 107762072190996) (lf 1515577) (lf 1515577)) (lf 6510288983) (lf 3522881)) (node (node (lf 48929945346057) (lf 98966650126366) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819292319) (lf 127557308317776) (lf 12819292319) (lf 12819292319)) (lf 1925283) (lf 918813493921603600))) (node (node (node (lf 1006706695) (lf 918829992434565166) (lf 1006706695) (lf 1006706695)) (node (lf 12416491657) (lf 7379562420672666271798) (lf 12416491657) (lf 12416491657)) (node (lf 128106595131529) (lf 9002947964452679057476) (lf 128106595131529) (lf 128106595131529)) (lf 16309182643)) (node (node (lf 112709673787525) (lf 6641602564839673528336) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579237) (lf 8707800026287440527368) (lf 31339638579237) (lf 31339638579237)) (lf 5436448841) (lf 3293461)) (node (node (lf 10182836929063844724740) (lf 112160387203096) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953526453) (lf 130851950936086) (lf 12953526453) (lf 12953526453)) (lf 778333) (lf 3408215)) (node (node (lf 119309428007061) (lf 6641611587432091074604) (lf 119309428007061) (lf 119309428007061)) (node (lf 581699) (lf 118758396592166) (lf 581699) (lf 581699)) (lf 15906676933) (lf 918823944382414872))) (node (node (node (lf 7305658333200028598407) (lf 900819985864613942) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452171) (lf 7896125307828606435400) (lf 11745452171) (lf 11745452171)) (node (lf 1925323) (lf 9076770976141740277840) (lf 1925323) (lf 1925323)) (lf 16577781975)) (node (node (lf 25840603750411) (lf 7527172381168909221904) (lf 25840603750411) (lf 25840603750411)) (node (lf 6936804533563976614036) (lf 135249326424076) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 123709085524113) (lf 3522847)) (node (node (lf 47830836387863) (lf 6641611578635998052380) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466539) (lf 129753513033766) (lf 1466539) (lf 1466539)) (lf 15101305037) (lf 3342691)) (node (node (lf 120958896808084) (lf 7527136367765052981292) (lf 120958896808084) (lf 120958896808084)) (node (lf 8412634141899923931268) (lf 134153572876356) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911015) (lf 878301993364799516)))) (node (node (node (node (lf 1335431) (lf 864780749256523806) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 7896026214343152943150) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 130857453863016) (lf 44535120453641) (lf 44535120453641)) (lf 7315497005)) (node (node (lf 13490069641) (lf 14362001475) (lf 13490069641) (lf 13490069641)) (node (lf 1062952877763625100) (lf 127552476479496) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 114912724033677) (lf 208914994659388)) (node (node (lf 44531361898505) (lf 7895918115857467949080) (lf 44531361898505) (lf 44531361898505)) (node (lf 100617327796375) (lf 127552879132686) (lf 100617327796375) (lf 100617327796375)) (lf 119311441649815) (lf 3424567)) (node (node (lf 118208171532423) (lf 8265105201110486532124) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 108864805060676) (lf 1564735) (lf 1564735)) (lf 106994141370981130044981282) (lf 3539325))) (node (node (node (lf 4630814725) (lf 918828892922937388) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 7896071253637961613364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502125765) (lf 9003056044246666379320) (lf 119310502125765) (lf 119310502125765)) (lf 7449976913)) (node (node (lf 24740957888517) (lf 6641530507245635469328) (lf 24740957888517) (lf 24740957888517)) (node (lf 1466419) (lf 7674728314962298044424) (lf 1466419) (lf 1466419)) (lf 16040730823) (lf 3449251)) (node (node (lf 10134659219) (lf 7084360455804573614104) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 129752305074196) (lf 4362543159) (lf 4362543159)) (lf 6510288969) (lf 3342661)) (node (node (lf 48932092846101) (lf 7896026205547059920926) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564831) (lf 130856380121176) (lf 1564831) (lf 1564831)) (lf 1876069) (lf 13087408144))) (node (node (node (lf 2617368583) (lf 11677491246) (lf 2617368583) (lf 2617368583)) (node (lf 101166211170440) (lf 109963377180726) (lf 101166211170440) (lf 101166211170440)) (node (lf 128107668906121) (lf 9003056050843736145988) (lf 128107668906121) (lf 128107668906121)) (lf 7852679221)) (node (node (lf 95118293049477) (lf 6641611572038928285712) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412501) (lf 9003074032256896827400) (lf 64324987412501) (lf 64324987412501)) (lf 6510223433) (lf 3490073)) (node (node (lf 86321931657349) (lf 8265105198911463276568) (lf 86321931657349) (lf 86321931657349)) (node (lf 864792845495992472) (lf 7969930271034297679894) (lf 864792845495992472) (lf 864792845495992472)) (lf 1558297154291384394) (lf 3490139)) (node (node (lf 972878684850667668) (lf 8264925065921484406828) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1630403) (lf 114361557975096) (lf 1630403) (lf 1630403)) (lf 9003074085041038983332) (lf 13087473688))) (node (node (node (lf 9739988966106397196292) (lf 12886237248) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 117661435084876) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 9003056061838852423768) (lf 59928551710789) (lf 59928551710789)) (lf 7986913385)) (node (node (lf 96216999387271) (lf 123154966773776) (lf 96216999387271) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 129751768203276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14430134419) (lf 3326245)) (node (node (lf 30238650327047) (lf 7084360458003596869660) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362575917) (lf 1605700) (lf 4362575917) (lf 4362575917)) (lf 6510338135) (lf 3408241)) (node (node (lf 1288063580368977934) (lf 109962706092076) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12027736542807803314182) (lf 127556637229126) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 1908841) (lf 900805692213452828)))) (node (node (node (node (lf 1597579) (lf 918821190502998046) (lf 1597579) (lf 1597579)) (node (lf 10773348927598900822020) (lf 109962840309806) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933703852101) (lf 134156391448686) (lf 48933703852101) (lf 48933703852101)) (lf 130307833233580)) (node (node (lf 9597722763) (lf 15033983072) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 91268592222216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 130306960629957) (lf 2023615)) (node (node (lf 1225023080250851336) (lf 6715389545532692463640) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 135802505322663) (lf 107761669537806) (lf 135802505322663) (lf 135802505322663)) (lf 135804116164759) (lf 3391803)) (node (node (lf 7896026205551489900690) (lf 94568603549726) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228309039) (lf 129755526299716) (lf 4228309039) (lf 4228309039)) (lf 1876163) (lf 878287698908119056))) (node (node (node (lf 13221568645) (lf 11543273516) (lf 13221568645) (lf 13221568645)) (node (lf 12282290311) (lf 7896107282434980642868) (lf 12282290311) (lf 12282290311)) (node (lf 128107132035271) (lf 7674737355146901635140) (lf 128107132035271) (lf 128107132035271)) (lf 202317522370640)) (node (node (lf 86321394720907) (lf 6346391609265000529936) (lf 86321394720907) (lf 86321394720907)) (node (lf 12282405043) (lf 9002893888271801679880) (lf 12282405043) (lf 12282405043)) (lf 13624729743) (lf 3178761)) (node (node (lf 14161207443) (lf 7084369463003828371480) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 8707691946493453205524) (lf 3825639449) (lf 3825639449)) (lf 123709622509721) (lf 3342663)) (node (node (lf 10330573028832560971784) (lf 7527172388865490616350) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047702584) (lf 134155988795496) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7852564549) (lf 734173610880778264))) (node (node (node (lf 11208302727) (lf 864790095440904244) (lf 11208302727) (lf 11208302727)) (node (lf 127555698213000) (lf 8265105215404137693238) (lf 127555698213000) (lf 127555698213000)) (node (lf 8560262138234951729288) (lf 8707800060372300988486) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 134706416615604)) (node (node (lf 6346382602072256233604) (lf 6715425569931664982032) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025198314593337380) (lf 1146892) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15101206733) (lf 3473693)) (node (node (lf 6641530511650192507012) (lf 7895918118056491204636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516147) (lf 114360215797796) (lf 516147) (lf 516147)) (lf 14765670602) (lf 3408225)) (node (node (lf 1286173) (lf 98967589650476) (lf 1286173) (lf 1286173)) (node (lf 97926681079912863791333380) (lf 134152767569976) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7986798663) (lf 878288799225069596))) (node (node (node (lf 9731907719) (lf 918844288233209928) (lf 9731907719) (lf 9731907719)) (node (lf 11068316684945203691532) (lf 76974940848136) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928551661581) (lf 9076897090125446414440) (lf 59928551661581) (lf 59928551661581)) (lf 7986815033)) (node (node (lf 11745239183) (lf 6641530511643681980440) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508503) (lf 8707691942095406694412) (lf 65424767508503) (lf 65424767508503)) (lf 65426915254343) (lf 3309863)) (node (node (lf 87421443301523) (lf 7527091322972686172188) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094074909) (lf 1900648) (lf 4094074909) (lf 4094074909)) (lf 53332690018385) (lf 3408249)) (node (node (lf 10551960982613777367054) (lf 8265060173910305767468) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13490512007) (lf 135253218738246) (lf 13490512007) (lf 13490512007)) (lf 15638241481) (lf 918841536836894748))))) (node (node (node (node (node (lf 1106053) (lf 963877533110681628) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 7084360467899201519662) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 134154378182736) (lf 1646665) (lf 1646665)) (lf 16040943787)) (node (node (lf 9731907717) (lf 13691543628) (lf 9731907717) (lf 9731907717)) (node (lf 130303739076749) (lf 7674521149379438624776) (lf 130303739076749) (lf 130303739076749)) (lf 100344827939107644646129676) (lf 7047159865)) (node (node (lf 10671480967) (lf 6346391613663047041048) (lf 10671480967) (lf 10671480967)) (node (lf 93696104703966975552176150) (lf 82472901722126) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 103367511432038939215151174) (lf 3457325)) (node (node (lf 118208171548823) (lf 105563585773596) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953559221) (lf 107764488110136) (lf 12953559221) (lf 12953559221)) (lf 1585320401457315920) (lf 3219847))) (node (node (node (lf 872488965) (lf 963857187447791646) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 8265105211006091182126) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 7674737348549831868472) (lf 57729259970569) (lf 57729259970569)) (lf 1648378493627318318)) (node (node (lf 1155085) (lf 6641512492847125954576) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 127552476479496) (lf 131403384938639) (lf 131403384938639)) (lf 8707800064226900869260) (lf 3187075)) (node (node (lf 79724123619464) (lf 8264916047727113371672) (lf 79724123619464) (lf 79724123619464)) (node (lf 9076626847213796245654) (lf 91269397528596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1108004270018969750) (lf 3440961)) (node (node (lf 13745439023113) (lf 95668115193886) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575583) (lf 134153707094086) (lf 12953575583) (lf 12953575583)) (lf 1892515) (lf 819744752043212816))) (node (node (node (lf 13221666949) (lf 878301994572759086) (lf 13221666949) (lf 13221666949)) (node (lf 12416508041) (lf 117659824472116) (lf 12416508041) (lf 12416508041)) (node (lf 114912455598217) (lf 7969930296323065118788) (lf 114912455598217) (lf 114912455598217)) (lf 16443662547)) (node (node (lf 112711552835723) (lf 7526983229984559317008) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308920467) (lf 9002902895471056437256) (lf 16308920467) (lf 16308920467)) (lf 130855843971214) (lf 3408145)) (node (node (lf 15944596496389) (lf 7527172385566955733016) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953526455) (lf 108861718052886) (lf 12953526455) (lf 12953526455)) (lf 119311374549144) (lf 3457357)) (node (node (lf 119309428007063) (lf 117658348077086) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559225) (lf 9003074047650059616292) (lf 12953559225) (lf 12953559225)) (lf 15638241477) (lf 810737553325326360))) (node (node (node (lf 11208417415) (lf 13087703092) (lf 11208417415) (lf 11208417415)) (node (lf 11745468587) (lf 123158187999296) (lf 11745468587) (lf 11745468587)) (node (lf 1679563) (lf 8560262142076933308496) (lf 1679563) (lf 1679563)) (lf 7986667575)) (node (node (lf 7527046286980976582788) (lf 7527091316375616405520) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702859493557) (lf 118756651761676) (lf 134702859493557) (lf 134702859493557)) (lf 123709085556937) (lf 3440927)) (node (node (lf 810733705035423876) (lf 7527046286976412385308) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 1548459) (lf 114360350015526) (lf 1548459) (lf 1548459)) (lf 761933) (lf 3539297)) (node (node (lf 103914386137229) (lf 100067101294636) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907571875973) (lf 127556503011396) (lf 125907571875973) (lf 125907571875973)) (lf 15638257863) (lf 878300893853155356)))) (node (node (node (node (lf 1597573) (lf 878297595452440606) (lf 1597573) (lf 1597573)) (node (lf 1351843) (lf 8264952088618760306734) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 134154915053656) (lf 40136939708425) (lf 40136939708425)) (lf 893005)) (node (node (lf 13490004101) (lf 963882483530252364) (lf 13490004101) (lf 13490004101)) (node (lf 1062944631225090188) (lf 108860778528776) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 112713566560397) (lf 1693417238545760312)) (node (node (lf 1187857) (lf 7084261376612771282968) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 101164599672846) (lf 105015777091751) (lf 105015777091751)) (lf 135804250415315) (lf 3424565)) (node (node (lf 118208171532435) (lf 7896125283639350624284) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058205) (lf 127555697705016) (lf 12685058205) (lf 12685058205)) (lf 15101272273) (lf 3441021))) (node (node (node (lf 1409392645) (lf 810742501865848876) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 7379562419573154644020) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 8560262128882793775160) (lf 57730333745161) (lf 57730333745161)) (lf 16040911023)) (node (node (lf 24740957921293) (lf 83572547584016) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071961176664260750) (lf 135249057988616) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 14027415751) (lf 3318163)) (node (node (lf 114358941237384) (lf 95667712540696) (lf 114358941237384) (lf 114358941237384)) (node (lf 35737953558581) (lf 108861583835156) (lf 35737953558581) (lf 35737953558581)) (lf 53332287348761) (lf 3547567)) (node (node (lf 48932092846103) (lf 7896017198347805163550) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564855) (lf 129756331606096) (lf 1564855) (lf 1564855)) (lf 1990851) (lf 918841536031588368))) (node (node (node (lf 2617319431) (lf 918829986596020270) (lf 2617319431) (lf 2617319431)) (node (lf 15637880997) (lf 105565330604086) (lf 15637880997) (lf 15637880997)) (node (lf 128107668971721) (lf 8560262135479863541828) (lf 128107668971721) (lf 128107668971721)) (lf 1108019665060905138)) (node (node (lf 95118293082253) (lf 7084324422609508073488) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864371) (lf 9002947931467330224136) (lf 64325255864371) (lf 64325255864371)) (lf 6510223437) (lf 3277079)) (node (node (lf 86321931657363) (lf 7896125281440327368728) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288703129) (lf 134150485868566) (lf 106115288703129) (lf 106115288703129)) (lf 761939) (lf 3539287)) (node (node (lf 119309428007049) (lf 7527055302971760164908) (lf 119309428007049) (lf 119309428007049)) (node (lf 614467) (lf 129753513033766) (lf 614467) (lf 614467)) (lf 15906676901) (lf 918841536568459288))) (node (node (node (lf 1122313) (lf 12215148598) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 117661166649416) (lf 15772016811) (lf 15772016811)) (node (lf 1663115) (lf 9003056057440805912656) (lf 1663115) (lf 1663115)) (lf 16577781943)) (node (node (lf 25840603750407) (lf 109960827043856) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424759972) (lf 107761535320076) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1008921229187940496) (lf 3178789)) (node (node (lf 47832447000599) (lf 95667980976156) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466222563498) (lf 134151559610406) (lf 104466222563498) (lf 104466222563498)) (lf 15101304989) (lf 3244399)) (node (node (lf 120958896808076) (lf 105564659515436) (lf 120958896808076) (lf 120958896808076)) (node (lf 1026930679425286276) (lf 135253084520516) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16577781959) (lf 864780749122306076)))) (node (node (node (node (lf 1597575) (lf 900806791725080606) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 7527136368864564609070) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 135255500439656) (lf 57730333745223) (lf 57730333745223)) (lf 130307900154029)) (node (node (lf 13490135177) (lf 14362894422) (lf 13490135177) (lf 13490135177)) (node (lf 61026049777679) (lf 129751499767816) (lf 61026049777679) (lf 61026049777679)) (lf 130306960662733) (lf 208914457788476)) (node (node (lf 44531361882121) (lf 8264852997332330070040) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418983) (lf 129751902421006) (lf 135801968418983) (lf 135801968418983)) (lf 135804250415255) (lf 3506487)) (node (node (lf 118209782210711) (lf 6641602572536254922782) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 114362363281476) (lf 4362592311) (lf 4362592311)) (lf 1892581) (lf 3383707))) (node (node (node (lf 9463472261) (lf 918828887084392492) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 8265006135112823734324) (lf 12282355879) (lf 12282355879)) (node (lf 128106595147973) (lf 9076843020541638803512) (lf 128106595147973) (lf 128106595147973)) (lf 7449944145)) (node (node (lf 42334217805837) (lf 6715317483540607893520) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 7969876220142187741192) (lf 3691421747) (lf 3691421747)) (lf 14027382927) (lf 3482023)) (node (node (lf 12013707411) (lf 7379508360984463310872) (lf 12013707411) (lf 12013707411)) (node (lf 3825655833) (lf 130851816718356) (lf 3825655833) (lf 3825655833)) (lf 6510288921) (lf 3162439)) (node (node (lf 48932092846089) (lf 8264961087021922041886) (lf 48932092846089) (lf 48932092846089)) (node (lf 1581121) (lf 134154915053656) (lf 1581121) (lf 1581121)) (lf 7047258181) (lf 963849490866397200))) (node (node (node (lf 4765048839) (lf 963865983540641827) (lf 4765048839) (lf 4765048839)) (node (lf 127555698213028) (lf 8265042165009354391606) (lf 127555698213028) (lf 127555698213028)) (node (lf 8560262142083443769540) (lf 9003074065242245660740) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 958517)) (node (node (lf 112710479093893) (lf 6715398548333900709904) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638464533) (lf 81373255860236) (lf 31339638464533) (lf 31339638464533)) (lf 5436416017) (lf 3375389)) (node (node (lf 99516339658901) (lf 6346391615862070296604) (lf 99516339658901) (lf 99516339658901)) (node (lf 516157) (lf 1343524) (lf 516157) (lf 516157)) (lf 1810643) (lf 3539291)) (node (node (lf 7969822186296669536392) (lf 6715425585324827770924) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1663171) (lf 118759604551736) (lf 1663171) (lf 1663171)) (lf 7047274567) (lf 963877532842246168))) (node (node (node (lf 9740205138888510980100) (lf 12885450816) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 24741897609229) (lf 123158993305676) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 9076843038133824847960) (lf 59928820162629) (lf 59928820162629)) (lf 7986913369)) (node (node (lf 9731956871) (lf 5829873772398985314328) (lf 9731956871) (lf 9731956871)) (node (lf 9002857885867424645268) (lf 134149814779916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16309182611) (lf 3162407)) (node (node (lf 47830836371463) (lf 7379508363183486566428) (lf 47830836371463) (lf 47830836371463)) (node (lf 4362575901) (lf 1622086) (lf 4362575901) (lf 4362575901)) (lf 6510338079) (lf 3457393)) (node (node (lf 1288081172555022350) (lf 7896107278036934131756) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 98531217821732469624815622) (lf 129755660517446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 860263) (lf 900827138327379996)))) (node (node (node (node (lf 1335443) (lf 918841536971112478) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 112161863598126) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729796874309) (lf 7305793459875714990136) (lf 57729796874309) (lf 57729796874309)) (lf 130307833036972)) (node (node (lf 11476770955) (lf 5756068777307456864272) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 107761266884616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 121509793800333) (lf 16510730430)) (node (node (lf 79724190736521) (lf 7379472332187444281368) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 118756785979406) (lf 135801968320663) (lf 135801968320663)) (lf 135804116066455) (lf 3522875)) (node (node (lf 7896026202252887867526) (lf 7895981169550786134046) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228309023) (lf 134153572876356) (lf 4228309023) (lf 4228309023)) (lf 1876131) (lf 734173610343907344))) (node (node (node (lf 10000375941) (lf 13087637548) (lf 10000375941) (lf 10000375941)) (node (lf 15503515783) (lf 8265042163909842763828) (lf 15503515783) (lf 15503515783)) (node (lf 128107668906183) (lf 7969885260326791331908) (lf 128107668906183) (lf 128107668906183)) (lf 202317522337872)) (node (node (lf 95117487743115) (lf 6420178585559972954128) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170899) (lf 7674737322161552801800) (lf 12148170899) (lf 12148170899)) (lf 16040648847) (lf 3211529)) (node (node (lf 945853788350218387) (lf 8264961083723387158552) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 4362543129) (lf 9002983966861419020308) (lf 4362543129) (lf 4362543129)) (lf 119311441666201) (lf 3424585)) (node (node (lf 84122774184073) (lf 109961766567966) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028284) (lf 134156257230956) (lf 175926223028284) (lf 175926223028284)) (lf 7852564517) (lf 774708756306296856))) (node (node (node (lf 13355786375) (lf 918833290969448500) (lf 13355786375) (lf 13355786375)) (node (lf 127555698196616) (lf 109964048269376) (lf 127555698196616) (lf 127555698196616)) (node (lf 8560262142083443769480) (lf 9002947965552190685254) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16443654324)) (node (node (lf 7526974222789667537028) (lf 7084360451406527102992) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593337364) (lf 101164465455116) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 14027432081) (lf 3490077)) (node (node (lf 702645114753925252) (lf 6420241642551826022428) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 516139) (lf 118758262374436) (lf 516139) (lf 516139)) (lf 1810525) (lf 3440993)) (node (node (lf 1279055281468375052) (lf 7896017206044386557996) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 11953940559313576148996) (lf 135252279214136) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7986798631) (lf 878296495806578716))) (node (node (node (lf 110510650499207) (lf 13422362691) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068532865973856059428) (lf 76974940848136) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 100344827939109294114947140) (lf 7986683961)) (node (node (lf 96217938911371) (lf 6715317487938654404632) (lf 96217938911371) (lf 96217938911371)) (node (lf 30239992635415) (lf 7969876222341210996748) (lf 30239992635415) (lf 30239992635415)) (lf 48934106488855) (lf 3326247)) (node (node (lf 100615582834835) (lf 100066027552796) (lf 100615582834835) (lf 100615582834835)) (node (lf 499765) (lf 1933420) (lf 499765) (lf 499765)) (lf 12986944728738600517712) (lf 3424633)) (node (node (lf 104464276177038) (lf 117659287601196) (lf 104464276177038) (lf 104464276177038)) (node (lf 118210990497927) (lf 118761215164496) (lf 118210990497927) (lf 118210990497927)) (lf 128108541542600) (lf 10940022812))))))
set_option maxRecDepth 524288 in
private def p22028 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187a6e7ccc70771373609c855c87bf082414b8232863f0f2c1ef4235841208d2120c06704220c7c1204dcb8b96340a6e4c029036601e2081c1030045371e3188d369b8b15b46e0451580d214526e1c3d500d2147c2024dc188ce15723b7c77b0edd1c6e3cb871b06c134a62f38d289b7f0e3417a4dbd8752323a39ec05718661cf437f43ef87a60fba6d9c55b0a4136be23384c485f7082417d4da78406360a28ac5e707aa10fc28a4d35879a0c046d38c33093f36bc39d448f893e123c2ae4d298b8e34a239bcdb30e6d0c761ea85e5087e34d218bc317063a0dba6ddc209009e0bee2ef82fa9a5310dc2ff41c1838234a26d5cdab0c3536e607e812e8f0f12fc09747318f0e1cc2619c2090bc208d239ec7210e7a30ca6dbc3cd0bba13f41fb4db5876a080a6d9c7850d7a01e26d8ccff0e7136be3ac86fc9b5b14442ae4dab8b52196a6d4c3cb0b7a0f7a6aec3d5087235726d3c5dd0a0a0fda360c7590d810ca62f7805f08090c9e19383690651369601b811f1b01368e1d48cdc8a2b14542024da18016001c0cc4d9f800e066a367c7710d9d0bde272859085e70bdc1b282f29b3b0fec2904d9b888a171c2ff466186f20e0c4ec41a183422cac0d98b8c834306c40db8b32833b0684009819c8aa30e6c2bb85508cbf119c26146218cc2166c32f461f8032031465545998c42166430f4d9989ce15b42564d978ace02cc69d8615050236563c887078ef21c1a6c9c263053936462e9822c9b1f027406e4d8d86c608126c5c1010045243e487890b065e24326c4c3ab0641086e09a819a8063081c018827b0435361e1d38c8f0406361609a81629b0702740864d81813a0382602cc03180a18cc6004cc1998215726bfc211048317c41204d7d8ada16426bdc3a51a2935e62c88d778ab213026bac3d30ada0fc238fc3610e5e1c7a38ac7810e2935ce146829504d2037a683c3b11a0d2f7e04e80de97b32f7c5ec4d71842609a40114d6380a2358a6b7cc8f06a6057217dc2fb046931ee1d283c8987700542d94c338bc20fd61e683f487d30f4c1f446878d0e1a0c3408c328d0f30ec3438c7a9adb0f4c01e83f0985f19e433b8c2e9ad7011c0af4d69827a144427c4d6780b2039a6b2c65711c11bc637887878f0e1afa6b1c3cd07ea01dc39b87850d793586318810d0985357e1e9844b1abb00f41f74d5b8b6619242ae4d598af61a8a6abc4490bfd35561038cf7043d1e2e1cc83ba8d671e2c359875d0b051dfe1bb83bc8d171e3c34586b58d6a1dfa6a9c3790d2535462b1869087bb0f2c1ee4d4f8f0a1cda6a6c2070435352e02d80989a9314a42a34d4786fe1a4a6a2cb7b16fa350e33d8b849a83119c2524d3f8c8e1572073c26701460432071c0e30012039a652c3ad194915462a885829a7b0e7c0b581f89a5f0e646974d3b8706185434b4551877e12263b187650e55120e24185510911059e2b3860f193905860b0800b02cd34e602383ea982f14742ae46d38f021b4a5eccc0917b219fc60b4bdf97be2f5c33e8c1097bf1a1c33d8bde9a6f0ecc34f46cd8b8e0fa2357c6af0d9934d628984049a6717bc32283130ce534c615e83229a5f0de41df4d2d808e058a695c019033534a609a819e9a4f173424e83f08a3712bc28d855c8e671d6439946f58f0e1bc2358c6b10de934962b6846709ba1292688c22300451aee37685850d761d9a371cd110dc5348e150836e9a4309042f685f10d3d347e10882409a3b04ec0cc4d1b826a066268cc4e70b21345e2b78c889a2b099c1574d138c62042c1574d118f2e1d6a687c4b9097e2e82686ccfb0b09342e1a98ce09a132de458684b716ed341e08582049a0b08442f982408d971dc43654d038c8a196a680c56d094933fe3c387308e971e5c3a54cfd8db21d72382c78d0e0933ee64c875c99f315c41c581ee99ef1ccc3ac86f2991715c46454cf58cae0dfc34a4cf38c061872678c70f0f021e3a677c267055533b62f285fe99d7099c30c8225051933a62e2865d0b4617fa5c7cb8f0d021a0c5c64b8f971e1a145d84ce797262edc3438bbc99cb1ae43c947778f16184435987750c811ade35b877699770e0465d4ce39932333a670c3890791333e1be8cce99bf0d4c1e44cdd869e323266dc36d0565336606b81ee99af084c10a836e99ab099c1484cd381d20aca668c6770cea2ec2667c56b199b195c34a4ccb872e32a2664c6b70d92046a663c7250db31e3436c4cc599620eea661c221071a0a2a660c13d04051c363c6870c997f0f5c1ec855c9937326c3204cbd8c220a0265dc56b0c221a5a65cc2bd196f099c1c6836e996b15ac0f14cb38676195c1dd8693196332643924caf867e0cec49b4cad871e055c0f64cab83de07ac1c7816299530adc1824ca78ad61a52652c1850405328e37786f78f0a1bda3b4c0eb16191cb635d872c8d4f1a9c3b485948ee70a743b987098f2e1c22650c1350045327e113825a993b18f434b8c9b8eea32663c6878a992f0e6c1df8c9583f6324e3918c918f2e1b8a375c7650dd5323e1a68c8d870e0f22645c0db19130e440f746df86ee0efc057872b03ca1ae635c86de990f02bc0f28c8582361b643c686c6878716a42d08203030e061433943c187860d5c1e04c838aca0ddc0f14c818aee0e6c0fc4589812e076a2c3c5890a9a161a199c333072e0f0263fc46d0981) (ReplayFast.packedGroup 6 0x1ca2365c4151c150536365814c9e270f542604f118b4217fa787c4db0bfd3c262e68f089e1b10d42024f0b89c604c2784c49307d13c1e0db80788e77178c26046fd98661bf439d83f89e0b328c0184f038bc6366a780c3dd0e6201da76ec5771db93bfe1ea84c89dfb138c2ff4efb87360ef277cc439086e096277bc16d03ed3bd605b81e49de70ef4778c7150e4d3bbe2b28e469ddb063c0ca80229dd7152c2934ee984da0aba773c3d307ae128a772c3ad032e080a771c18704053b862b28ed89dbf159476c8cfd0b053b760fd8edb8dc6160a6e9cdd309913b661c080af03c93b5e23384aa9dab3124565840f18b53b4e03e812e9da314342614ecf8a1e157275ec37507363af2766c15705e53b2e1ba8e929d93137c6a04ec788061322158c631055b0ac41b582ac9d4f0e3c7534d3b8ac2393469d4327846e0c9a755c6711d55378611b8de105553b162e4822c9d8715bc6564ec1814e05045c74ebf81a207aa75ec61119653aee2b18cf49d730a9c0974eb784c61daa75ac4f5027d3ace1d28cde9d63100c32f4eaf89ba1642756c5570a493aae0c583249d5311bc0524ea782ae07a272cc1411cb13a9609b81629d47159c34b4ea18ade0bda70ec2631c393a7e32484f89d3b192c7104e9b8d16329a74cc71b0e0609fa74bc36706c60d9411b82ab0d360c8a74ac0d119f13a4e13182809d23159c69d4e8f88ce128a746c3750ec60d7c6594e8b87760d7416f4e8981220d440ed4e7d88de39f26f9c3a31be5397632b8e5c9d0f0d1c1e44e8589d635f273fc0cb1cfd3a0e13380fd0c620ecc1574e8184420bb273fc0bf004539f607980a49cf7088412a4e79857a0bc273bc5cd07dd39d638087929ce7199c1fb4e71998a1a52737c60f1cdb0eec735ccb10d2d1d1e3a3847e9cd3034c0984e678ade345c0f6803f0186053c0114e5d856e0dfc72e4e658e2a1b9a731c56f03d9397e1c88e5e9cc31cb43c14e5f8ade38c272ec2df0e1e1e3c34a4e5b84420bba72cc65105e1395e29e85909cab14f420181890a4d394e2cd8e2a9ca3134c0b34e4f8cae28ea726c7930e9215fa725c6111976365413f4e37876238da724c52d0b0d391e0a481e299e333c416f4e45993233d2721c2f51c830db41464e3f87920dac1464e3d8ade365a71dc16f060938e615b871a9c6f03e410247478e8e1e4a71ac78f0d6a1a3a719c7910e8a1212718c0cf03dd38be1458e2d84d6186a715c5a90c3532361d18341191938a611b82a89c4f15bc0f74e258d921ba266cc1bf0435110e2218cd89c4717142e38c569943018465042098bc20822710c13705910a9e03182a69c3f01040984e1d8e361c0c1404e1b8052109418f4e1980860faa2e9c5d300920fc270bc3a319b9181e30382729c2b04e427c4e138ba601241f74757895e1436286855c888b171c22280430ead384625e855c9c1b0b647064e0f8b8a17fa706c5bf0439382e2ec8027022e358a234c4690c11382615e83249c0f101c6ff40bb8d4a1b0c05d4e0580660b5c10e4e03871a335239ac181027d1ac639a86b1043938062f185fe807700ec1474dff8b82353467b831e9bfb00f41f54dfb8dea08726fcc157071e15c40f644ad8d460f1434f44a7894e156425642a7854e17b468f4df386920f22302c2850c0a37ca6fbc5830d561d726fac5a10c3537ce04f82729be30e9c1024def875e0dba6f6c72707810c36186819e9bd715b42514de3807a0fb62e383ec9b63171c6af4d97871607b26abc2bf027d34d6161813e9a4315c40f542339b6208ca673c5cd1bad321e01e805f190d336602f877888d711ac0524ccb99fe0c7a65ecc9103f117ae2f58404990f10142cb83ee985f156c26140bd817a008a3c0c1350f02086a5c7c56f03d51e5e6ef85908f1b0ed410246cb8d9600123c2c19b0f03067c1d682048ef717cc20247798bce10123b8ccb90b211db61c08c868ed70e0c6cb4765842234823b1c38319791d665c78ce68eaf0f4c6f1475580ae34d23a9c675185d1d462e38d568e5f15c466c421f840e087a10ec20704390f861e583e087ef0cbc6654233879a0fda104c20904650fe61e683f88e331cbc38c46ed8e5e1bb2370c72f0dc11c063b287008e931d943b147478eca1d2236ac7650da91ab63ac86ac8e771d6439d47458ef21d1a3a0c7790e811b263bc86c88e7f1e0439f470f8f021c3a355c78d0d550d863c683608e871e343a2470b8f2e1c2a388c7970e210aee3b882ba88cb1dec23246a58f0a1a922cac76d0b291c763b585948aab1d5c2aa470b8ea21552380c7550aa91aae3a9855488cb1d0c23243618e3a0d8215dc70b057509963808264800b1aac00246a98d520012352c6a500091ab635680049bd316a430e4de78ade1642619c05718650ca61ea83289b23083c6c840318b7600c26b4c3d91ad134e61e98d389bcb0e946704d2787a6349a366c3d30d9909ce1098272845b083c11643eb87a60faa1f8c3d307e110161ea84048593085416444f987b213e2653c385194d0fb61e983ec9b8717bc6e14d0580d634126f1c49507d937861b6836b064534ce0be8022852b147c699428f851e0d9c14a4ddf8ab213126eec28906dd180e301861a997315642614721875632e237fc7210dfd376e23584a89bb30c2c1b74dd788ce12a26eac60318fd374e2ad85289ba3119c260461f8ae2)) (q (ReplayFast.packedGroup 6 0x148a21ec43d09913da606180a49c070e142db42fd9fd60bf41d48a66996b0e1465a42fd85fa1a8a159c63105650bf61a682fc9637103455f4b07870a380a17ecde505f929a615e832094a3016c7b442fd8d460d3417e4a1b8406018410249bb871a056c06a81e883ff041c0ff49458ab2132243dc467099121e62f2869e8c8b0fec26042fd9fd60e3417e8645047a0f2450d810f1ff20e347f583c91dca29a465289450a8a14cc5bd42fd844219141c683c914360bf412f85e91a3e018c03381ff1ff50bf61c683c914a208843228a1b10f221ec087805d05fa251458d89bb1efa03ac0b58b07026a066258dc2031eee08841c681351fe22c6c1024f7784420e3401c80371fc92c6e7768d711eed0bf6322805d1fda092c682838d0792294450d810f0116025c5308ff713763df40758b1116362c5458782fd082e2c1c0e28b129ff72c3407589ba8c8b0e341e4887910f6088412b8ffb14a20af41918e310bca19142e28fb70b653fee1c683c91ff6251419b8b729ffb00dc04c4ffb871a0f2450d822104aa043c04580811fee3fe64dd8f7d0ed13fde43c887b1f192c2e0758b0a9feb00240864ff389f21572319cbb3176a18cc5d84f8d84063e341024ff180b6067a720c037051508ae1158e409fdf002c0cf4fed80ba35fa7f5c3b70d453c462e18f110c353fa60b583049fcf0d0c5b94fe599860db41764fe38ace11ec34b4fe181b615c46eb4fdf985e148a77fc3b51dfd04d615f813505d93f761bc86949fb719c434f4fd98c5e34da7c6c17d020d29e62698a7884df09bc7c64fd788da18a43044fd587f611627e9c0eb05fd3f467ca85b69f9f15e464b4fcd815e2b727e5c22705e5077e0a081df015e28027e4c6631b8d3f1e05381e4990b02c46424fc581d6325a7e1c3770b6d071e0e3820293033d2c4c04fc187f6131a7dfc27d042e0bca7dec2151f153eee23e8c209f7333946f14e0399321b642b58de30d2e029c3058e029f1f18c47c74fb784d60dba17fcc910e120bfc38d4d33830634ca7dac61104c609fa7d9c10704093e1e06d8f869eb33e5465a4cc9876a3d62374ccc90dd1362e1008107820e362a7d8c22104ad3ebe2b586969f5b0e840fd4fab99321a5a081c10902053ea615f8cb69f4f15ac1c28fa503c5041629f81d881ff041407f4fa599ca329a7d1c7070db93e8632d82ee9f3f054c0ad80229f3b119c2b88f8309813e6e32d82f29f33324c0fa4f9786da0aaa7caccc7077d3e4e64983be9f230e6c19f8f151e693bfe3b280630409255627c8dc0922f25540bc8916936f0db41b382ee81ff03fc011493f87ae3bfa395c93f14ba05b44db46d58daa1caa4fec61113f93e3e1d9810b1a293e3623686089f170afc01142ff85320bfc0fa4f89870615ac7a68ce50d2d3e1e2b881f09ec319bc7b04f8582a6008a7c1cd370aba17bc32485190ce52dc60f68b7103dd3e060208d8e96e300fc0704b6f998e0f025b5cb6b16e219d45b74f7f84420962089cadd16f2044c5864f7d81ce360c6614f7b8f2a1cb41e04f79822e2b727bbc09d19853dd6160836e9ee7166c2cb86729ee30a4c17a4f6f86de335c13585b29e270f5c7894f6d80ce1d927b5c019033d3da602c82009ecf028c13942e185c20dba7b2c3b50d3d3d8e3088b7e85d30ba41474f618cd616ca234c26b08d13d7e26d84a69ebb15e40fd4f5b873607ea7acc0e904093d5e0b581f49eab0de4748876b0f2a0d7c39683be9ea705e42bc81f89ea3183c2698c9b1d453d3e3968f389d47183c7514f4d8ad63b627a5ccbb0ad6339476c429386da0a4a171c2e305253d2614e87090e453cbe1c781ec9e5b088412f4f1d87f6149a725c3851c953a363088e8c846710341194f07884a3c7277bc04f1e0d187e004861e99cf119c67343f580a20fd2755c3af1d553bd607a8ed29cb715e477b4e4786fa391a718c38d1cb537fe01a8dfe861b04ec18642bb841a0aea132c20b04c911961e784649c470e0477a4de3870a3cba6c8c56d1e59082602b820899b3170c7114cb380b63362618c3911c611a1e1bc8cb28cf71a1c33a867d0cf630c2143c5cf050d1dee2268de280d701ac3bd4049809236427a3c3a71dc53d161d9862f047633ba7a1c561099e161277ac5691de939661c2856b0db232640f18e59194d362611b8d889e83119c26e84c49e7f0dd41dc45b78ad216da79ec3b1021607fa79dc5ef0a321012673cce70949399e1c88e669e730cfc1e04e81857a0e347404f3786d60d8c146414d813600bc0a64f358af205b40fc4f3381f60812714c3ab1c5106160c283ad06413cc61b6836504420a32720c38d1c820bba797c56b03c93cb623384dd09513cae0318d7e893b12742624f29808e39da665c57103dd175e35d81fa8b6f02c40f2449d9b060194260428780820a1c1164309891a12742ae4233805a16dc119807919961afa119c5d7005a16dc2998233063d0c1e184835d060d3c9e01a85c1063d36ae2e58daa9e4b136c32f46b18b8200d43584da98132073c12b46b19b520b6c3584f23806a17046a64c3b802e30ea790c4db0c353c7e30d80d90c393c760d989489c0b17047024f1b8b9a010c25083f09e3319c42944d0d9a1a1a5a21ec43d09890cae338832a9b9317341f447318e623722651cca31a990fd620783f49e2f15ac1c286969e2b324c1de4e0b8e0e) (q (ReplayFast.packedGroup 6 0x42fe85f8c4f081e3182861c213051943062068ac0a17f106c2138c3ea17b158450f46078c0e360285dc68116f91cd627a8734a1733a4445e50b78a5a271a7f9c56111153ef62b288ba857f0afc1608ff285e30e3c7de82f105de083c7cf50b586f23bea120c2410a4142ce1d08edaa0f30ed483c8202a163083c108825aa147083c85150a98aee1aec0fb5079876a3d947718ca5215241e2066c0cd004542be1d783208e6b0afc39a50ad8012001c08650ab9eca0ed46e18202a15316c42d386729edf0e347b750a786c61a7a7ddcfbb1859429629a8988a147084412a50a18db2388a84fcc5918ce106c5644e43871a390a81ac3af0cd640d2172c53705c9427637181f8a0332c3480c8b789db715dc76d81f8992b0e6c64a509b9ec21a7a172c52d12a10b8617282e09bdf0af46f74d039ee6340a84cc36d06ce0bd284bcf3106a238c27bccb791ef22a222d1c4050b4613e284ac1870a7e148a4b2c0b112c9424e73583bea12303ac424508f8ac63f72846c38f1f17335c7c5836e9f630d447d8508b8a6a23ba844c2971819421e2d185970cb5420e10782152105421629b89129fff0de47ff8fdc9997034466550838b62167c7d0508199323a4283fc3a11db941f62ad84c8a0f71d242c34f6b80223daa83cc1871f1a16bc2d28672998f388c6638fcaa0ef02440975075875a3cca839c0fb0f1940ee03385229f5f0e1436c8c991bc63ebc053903a94d314cc0b68a691e6941c61d38f32922f3a741b7472b922e1caa837c337037541b61bc8c96a0d7182c7f050698cae2922251c46709b6128a833c347069a0b2261dc625187616ca7fac0591fea0262832c0671a3d400e18c836e85fb417417e4917a006245a831c0d520c305540f4505986260d5218cc31920b10fde1cb83f6a0bf2b7454481111619417600c80130219356e65f8d5a987730ec00e810c84af095c12a80970bfd416e16c82d71675416609d83058c960b22152c39f060907ae2b8815503d505fe0bf82a49d4b3a940f6505799f2029c8005055831201640ec4f8787223e1a373c6e703e9414e0338d1ca0a30e9c101471f8292264a13bc37b04ee0b64166871e8ba318442e8504f86e60b7a826c6110d0d412e074901483d7035c0f5504986f21a5a823d00f1ff93df60838f7d0045174632b869280bb174402e5015a02a1312822cc990d260b4e382836105a609fa4fec60f13f9410e66b85710e5e41062338cc11f65391e19c8b6f1c8d3bc6318903086070adc1cb90071de20c0a81bc223206d0fde19783f6a07f05240ae8b288c4b006c00a810c8bef18942fb863ea07b18845c1503b8c160a3a71cc39d1c7140e62d98f610c5a1a7a701c3851c0540de06c828a8c9b193427a82c8a06b0b141915033856e0b72818c237075633ba163c2c706dd40be00c800b01bd40b600c80de9fb702847ed502b86ee0efa743c3a31d0d40a61fd845e9fa30ddc7e8502786fe3a8a812c20f0422095a811c22301b20a3a7edc22301bd3eae01b80de99bf0e9c66f4ef38ad63bca7cbc6711b8d19660a48b288cab0ebc7ed45958caa19642ca4d8982c22ca2151c2371c520ab41b682a2912334bc64b87250a9a3eaa193c1f702d20c9c6c4869b1f2d1b6e44886daa0430cec1de42a585863622051c2a501451c7e38f87950d250a7e1cd83be85370a7c1af829aa03f1e5467a501d8b920a3a7a9c6e10f2a333a779d01d199d0fde77983f69c07380c6728ea29ccb0e7c7a9430582f215e41828e6503f140763c986b91c8d406e020803f05d9406608a8a88a02f0dd413f4d138762344a7f7d00f1fde038280ac4c907f613ba809c37505014046003815ea01f004400380e0a01b007400780dc83bf077c351500b92a614e453841df869a077c35150099b42352a7cec6311f39077e1c38c7b03bd11ae0858f3d08ce18c46e384c510f6136c6e1426d84da03142355007872e0ee213cc2790d2540162e485c505e53f7e1fd8fdea00705bc0b589ca8dcf1b4c37346998c221a6238cc7190f0517c62f8867285471a6c1515001870618443b18ff79b2a1a4a151c2a306453fae0c9818d00453aa60718ea88c0f00fc02082f283bf1a8c1a681de8147028c3034a5194a2026271dc6671c753f4e27a855c9f6732fc7d94fcb86ea0efa7dfcc910e1207d414c8169045e0c820efc1df0d4529a637388918da606e20efc1df071e0ea466b8a251fee098c3b58a691122286c53b8f85871e15c46fc872f0c3e3e12534cff7144a077c1d489c90c22098c3b58383071e03ac1d08fbf0f121e4464887091fa61c1c0fa82990ec605a411780a714d233e452d4fbf87061a5c349854d0ca207ec372870506c20ad47124f859f0a3cba448ccbf0ae222427d2c59916fd1a661c182811b2a1a62712c2ef06de085c130827e93ab029c67c405d84ae097c02e8d1e9303389408c41df83be264a381c1591f95077e7f581de85fb01840cc427d8086363a0efca671f4a0bf41c387031fee0e04131827d03be0ad415e826313020e7438d47039e9627520efc0af07020bf436b870303be3efa13ec0af07020bf417782f1042e09f40ef4fff99620efa7fdcd83000e363a7fcccb1194d3e964c98ff70ca23e927fbc2fd14013e967d28f4c84fb3e8c13e48798bc621e27f8c5170d3d3fb6133828c9fcb360c0038bde9efb060c1004f7787f6) (ReplayFast.packedGroup 6 0x32fc25c878d16261a6c8858bb908ea425442544759ebe22742c387610d6e1d6c648913b103e20a42ba85031bee11d431e513b9ebe227458d8577074203ac0fc85050f73221427187b8a0570e6c81547af899e1eba89cc3791d45324e79a8c931df51eee3d087baa26f132c6b0c3d5002e0f5c00e8d61098143ce26790f2a26b106c55a51338e8a1d82894c4072251122624483bca14342843ae4f1987aa0f6478c5131866a0f0278cc18b1e3144be3d087dc9c8b39143ae507ba0f61e4a371c5650ed916063718580a25b15c465f47d78a6e14b43eb512b8bea1a3a894c54b1635448e010800f0722448a893c65d0cae2e0a892c0d10949448e067912182c607a2725c2631c9532c66588efa9cc33984347511f876a3b8a75fc5711d7d120e751860f0f221d1424142a5856e0cc433382a49ce30de4738511d9e6238c288dccfd0b0d21f6267887c8f5f13643d7511981d207da403c7bb100e05b43ee4eaf8ada3aba88bc0b315d1444e3d087f69073183c3088838a21f13fc5a54bc397ee2f0c13d8af09c7f0e2471f4b1ba21e44648898b1b222d444e889910f0a6a227288cd10f0816108c1ea8b1b1749445e1ea83d3222e31042148c3ca22f105c2088c48a21f443c58d8bb0a21f443c20683d317310a8e1d782a2a21f0f545d150bfa17e106421784251881443620584171571355601a8d54a2170f541ec8520a207108c561488b97322e8c2078a928f9f135426c87f70f9e1e72433c577073e1822401d0951ebe1e842d5859d0b5e1a8c32d889d100615c430d888b0c1e133c5df8baf0cae113c4338bbb0d060d345c850958b5616747f185710c36157c7af83d507b2425444e888b221e133c2968d9d0a461e6434d8169215203a44a250959766183c4454fe38f42200a7afc7a107ae0f64401856f0ab93c862b78cbe9dcf16342ae47a18f420f4c5ba47a18f422c6c773840d16f93b9e1ea8b769c931e8472483d507a63b9c5ca841317353b9e204841f174939263d08b1b880e16942ce85fe912f109c58d4851903e41fc428488f841608341b048818742440a3dac56b0e8e3c5a3d0c6dd113a444444087b507aa0f4c27687a08f6b2204773888b1c061ed23eac221051d1b763ea88810ad61b742c385850aee15d43ccc3d507b2209444b909522191b7636e888b11020f4c3ae86d91932378c78b80a70c163d7a36ec6dd0f321d7436c8c991bc611f478b47998faa22042b583d507a6161c2c2852b0aee15d43cc84e30f43025422c479987aa0f644478799212a380c3d047999c0614dc3cc488f9c061ee23e7c4e322151b763ea83d3172e220436e84e3111d1b763ea8fe3113a22042b58de30dba1b643a2875d0b0a154c24084db0f9d223e3ea8fe3113a220444784db0f5e0e142b58d0d1d46183c2a98746911f029c72480b1111d392644085ab0b3a3c82447c88109b61f547f1911703ba15ca3e7c3d507b2161c2c28e490a6e15dc44787cf212a207a88bc3d707a612ac4454fe39fc6444e2c68cbe9fc70f4c5cb4ee789ce3b9a3eac8811fc61f5444e91118b1632fa885c3d507ae44427f1c7d50a56132c2b583d507ae442c2688fe30eba160c2bb88250f6a444607d84c2a2171f542b591110eba442a888c4cb07a61b6464c9112a21714ac26583d507ae160c2bb8825098603ec26c87b48fab1f5426583d307aa116404a889d099607742d5859d001e0074773861b01be442c4454ee78ada3b9a885d10b07a6444488ac47b173944461e98ae08fab132c1e991110faa1d7436c8c991fc6444e6f18f17014e182c253888aa223444426583d907aa14841eb869b0c8944462ba857709960f541eb8829098603ec26c87b8a21f14b444b47d58ad6160c26583d307aa116429b80970fa93f8e1c286d919323f8c6f1510d8a6e1f52885c47908ee2d427dcc65102823e9a773c3d707a63b9c2528dd98c162ea60538b519f723c5a187c30f1bb101d608880748a030e0c30885630d2d13fe27f8b470a022ea227fc4ff09fa2d42884c0d3025933161c28cc51e2d01e606985d28053014401481b100f13436267860f1a19441e1c581e88bc7178c2f68258a20b0e641df835b0539440e26c80eb21fd44061c186111a1943fe2bb85630bad426e1d5909aa1fb0cd48034d558b82355287dc0d1094d17662ec86a6a1f3353c1fc50f7806a087a641cf95190543d654f840b154135566aa83e0a1e7135426c88eca023004c80850f18a6e161a877c16b073e3b6a0f8c56f03e13dc61c682211ee143b62b5857f19f6329a875c4e10b2143a67ee86790779439e1c48df2a1cb0ec43c6820302fa03fa735c3790c2239ac7e550e38c7a1adc3b050e18c5a1302810c37320413bbe2ba852d0b050df61be81e284670144119417f869605fa381c3510e0518ae1be8eee84df18ac1374d0d8ac634326e7c3771b9d437e07d812e8457171411550dda1ba039255bcab7083e2b42844cb1f21122f3286ec01902bd0c961b18324a1b7004400380e49b9f373c0f2473582a21cd279ac39b1e691dfe1cd877e9f5b03ac7d650d980d2101284ec011000e0372304d09d0b0909c61388608a18342fc55b90c115a1435e2cb8404a1ab0da41b182eea1a712241e050d18032002c07050cf88fa2b92866c13902bd430e10790c2a19714d429b88aaa19301cc0dd50c7884e311a862cf9f03d9)))) (q (q (ReplayFast.packedGroup 6 0x18546b84ecd876234ca73fcf4f0f2935ee3188d7a9ccf0e946474e49a1021d72718c52f0b05367e1c5856f1c4e367c0f64e1b8cda19a42d94d9fa0a232fc6f84d8b8aee3eb26b8c37921251b561d39042837b06f436a83bc9ac344cc23f4d33840a003c1014d31867e0de46494d118122076a314c62d0c5216ca651c02b009e328c11a4083811a020c0114cef805a10840278f00997f027401f800e96df08141b181ee80eb2dbc76c404d809a009c03a4ca186f20a7a0a6ccb5029a378a36bc6d70f123142601c56b1b9e300c66244a587ca035c2524c519bc63c5c601c0a71773182c6c8400f801e32825b8c00f21352d1600790e49657003c86242f1801e0bc258dc00f1edd2c4e0078f8a960b003c8464aff801e3e7a57ac00f1fd524fe0078f7c913b003c6994885801e40e243ec00f1b1521660078f8483ff003c0ff4851801e3e32081c00f0205041e007810681ff003c07f484b801e3d82423c00f1ccd20fe0078eec9073003c73f4829801e35c22d9c00f0b65008e00780228bb30f342ec47318e62386a412d0f5084a10645ca481f8c22183c4ed48198b86186a407c03d07dd201e1a686208dfb178402b86fc8ffb43e43774125824a3ff23fbc13919820d8c0f647ed89ba119c3188d371f3a3d04260866f0ce21f9e08484048f4315bc06887a11d7d1f5e2b78de71b5a080a3e1c2010a3e131a3ddcf9503c91e8623384df0c1312a47948d408b57003c148828d013a3442066c4011ba5030600780c1019902f600780c9017916765a28a8b034e2caa24bc00b1b3d0f5e616867918e50f561ea83d7160211dc57f43d788f611f462343d598d22c1423c8c5085d314145d1412186ee43f2010c7231df5007619f90d321e1005e26c8586801f003c7af889c801f3564304800f0752342c00e400f8752005c0078021225d003e00e800f0b5616740678e9508ea448c883861b05d100861ea8f5f113a0ea400b80210f7614dc87787ed01d20f5c34f867102410f5e85487a1100d0f5601083d507ae132c2604017a0e2003e7af801d001e322c01083d507ae1f0c260400f9ebe22740108cbf002e1eec29b855f07aa0f5c26084cb0b0e1d7464c84970fae00741c4800f1ae608843d08cf50fcd1f5e01083d707aa130426d91292225125e2d5859d092e186a3cec3a30fad16be1a08d308b4b0ea434f40178b5e00741c48eb3003a169400b90e71a3d16be3ce8021003a1f7c2d585a50b3a16bc61d87ed804224fa3efc3a519dd18ae067828a82431e843f6401d8242007431584cb1ebe22743dd87a10fbe14043f2c7930e9243c23ebc3411c11048600e862b001e1f5c65f878d0ae204846c391068faf20fc7af889d0c56132c2b1843d0b0a15dc412443d8eba326428043d3869e3b3200ec80f0b5616942ce85af07a610f41c5879d187644b401083d5003a25145b8443d87a6203c7af889d0f3a44bc21e87a111021f923cec021001e41e221ec7a10f390f4e1e9862b06a60e9423a8f5f113a16942ce85ff099600841eb84db087a3fcc41c87d702161d742c28577225d1f5e64c87d687a70d4c1d284750f4216ac2ce861d101e403431583d507a61e743ef861118262bd45f48bf7016610343fe84db0fed203e1a980910c5616942ce800f0752323c1168efd04bd200e07e82ac8fe7158c3eece4d0a011f5e34b8f1707061f7a3e7c5370b051ebe1c58df28dbb09ec601462b80423c4a090c00f003a04840704503882610b455943d9a23618aa139c47908ee2ba2010c0211c923d7c44e802104e61ebc89b912d0f9d09ce7af889d0042132c13985030f9e0f643ee450387ae0f4c28143d99ebe227401084cb07b214ac1ea86310cbe44b407487e507423b74304c55f197d09ce7af889d0042132c1ec852b07aa0f5c31884c320e63fcc07484cf10a1008601083d9197e162c351402180423f8a0e6c69b0a51071e1a98474804300742d581c707520e2c010836f0c6209ca010c3a9004216bc8338474838f1b741d4860907b216ac2ce912d0c3607343eb8d610fe6071c23a47f387b218247908cbf1006152a3ebc0cf02620a3c1268474839b182436e83a91e420e441ec87d7019e138c0f4854b039a11d23ebc6091e4244b43e1ccbf100613ba36ec6091e421a8a304cb790c12138c3e1889d0b4a16742ff86dd0bf22df236ec6dd0fed18261ec91110c460f6431887a1113a14ac2ce85af0fca1f5c2b185870eba326467a87e70cb618223ebc89d0f3a14ac3f985870eb61d9c384872d220a03a4075878d0fb91826304860b1e620d3471847c3a2220f623dccb97219e2eba3ccc0d31a49182687185868a0715c4892447587160f221eccb1b07b211d41ec84db07b218242818baa8c133d7c44e83d507a6132c3048459012a44dc89687a10f9d182658d8475a25a444a1eccf5f113a2c6c1ec887d09963d7c44e83d507a6116404a87ae87b311d41ec84b90a073d7c44e8b1b07aa0f4c296869b22161f5c442809708b10f6623a8f5f113a2c6c3c683d9103214b43cc43d98c623d7c44e8ff308ea1e3428183d707aa130c58d857707420f642c2875b192207ec075852d0f710f66318878d0a060e847af889d0aee0f541ec852302d21822281cf5f113a0f541ec880f0a5a14dc42c87c31e32148c423816910cd11d67af889d1fe618c458d862307aa0f4c5d58ba31732) (q (ReplayFast.packedGroup 6 0xdec169427784f609da17fc39d05fd0c0e197830290573dac7f74825871e2caa2e8c37b0ba10fde1b983f690430ebc442481b866e38ea409c3831f6908ae2e1822a901b119c26f84c4858b0b1432744898912160a3fcc351210518ae1c8862a8fd3170467747cd8b4e167c81290a3012a17fa3b4c32f056e413a374c3b306dd19761bb8c828b7f14ec78e42f18a7643aa177c4d3190a3f0a159c86b073a21220cbcd8b01d61ba20afc85d015b218c0af87ff113202b419d856506ee333c3f4832b0f2620841cb874910de3bbc0cb889282bf0bc417782b30b3e003400f85b1041e057c7cd42b385e20acc3ff42ef85e21ffc15982f10ffe167c006801f0b620854107815f0cb60bd4196838d05de20ea178c7ff0f9a16fc32e839b072e0bc47bd8f1685e318441788ca5101919762b58377198a0ef4735860f0e4a046441a45bf8f9a0ddc2df8cc5077a183c39286d91932314444345bf873616fc3fc87688b7f0e5c1ca85a70b3e16c410a8ca5163619742df8b828f9b0cb43e6480982321c92177cf7b19750ace05682b31f4d0bb61778fb905d91fe665288208fd3158c3f0c379067632c467a47d199f63bba00ac015065a0f0439286d90ffe083c5ab85ad0b3e20ec3e8861d16fd1f4613d8de285e318444184015801a005400f820f00360bc4179815f0f9b083c2d3859f0422095a3d3c00d003603743f487a71f9a20c23e3c85f15d2202456e40f9872e0e643b480f910890cae7fc83bc832f0eb41088215032e0caa3dfcc991d751da61cd839710251b1e2bb85370763158c2c140f98422084c1d880f88d83169c2cf8211001a005410780990bfe0962312c3b519ad0ace3e882b310c50c4e1d483128b7f195c42d44538c22183c41a43138b3e16c466b838705b319740568b8285532bdc13d8bc481f303e415442b382921ffa10ec7910f2a1c1c396901306be0eea0fbc825111506162d6859f19160e4430d90c282331b6464c8c5082230e5c1cc8844821b12d42934021821e003400a801b00420434088865102320bc406e8adc823308440868215075e0c8416c821d00de008441781f71dca0614159831302321b1c382882f1086098c3b14313821a0b641d78021043a01bc4178d0703ed0ace00a801f01d21e120fbc211042a0c840b483230426204418982b3130207dc2bc867110d10c4e40882151086114c13183a102323efc36242d98cae044210ec10d04220854857820f0422043412d81110042005417c831315b22b6c56f8a7d0b7e0b64015821d0dde1bcc37b86c1186636ec5718aed063a370c57384071ded0c4e087810d0222194400680150036037417880ac822304442cf85b10cb5044600d800d021a0054087802115d603741788b911726044418983ab0c4a2c64229833b21222052229c81101d6210a189c1110036003400a82f11722083c5b18b930422084c10a832106de05a40f38b3905ae20bc42e881107363f2c7ff81178e46153465e41118036003400a82f11722083c5b18b930422084c10a83ad030a0dbc0f38b3905ae217419f87c6821b167c2d883430cba2e0c1a180ad8cae218a010c453004202bc05980a7003e16c410a80ad109a1f842b884670f9a15741a58eab09f102b605380ad08a6008405780b3021e04343c6811106962c34075811682231e341d780a70422005400f821506460c845878671022203ac0cd8a8b0fb2348440d410d8b5a167c1078b59075e005400d810d0406167c10783131eca33cc42f445387560844109863105550ee63f683398a823aba14dcc950781045e3ec87cd10350086056833906860d2c1a3882f0f7e20cc1b981171a0e20340108c911e6a3e5c4204117815a0ce41a38833075e0d0c417837306961efc17c882b07320ee439187270e121b4c2298ee5108214cc3c6820301d205a418990c903761a7c08b86231a1e1cf414d44539056043c40686250ed10ce65b980ad8b5a167c30e832d04220ce410780ad012e0952056c0ad065a084410a8339030a2034087845310e620ac3128b0a856703a41594453865a085405682f904220ce40c280150b4e114c20287f910e70eac196859f0422084c8128e0105551fe6406810f041e20ac31280eb162e2c445848f051865114e10a8eaa867302b43df832d0b3e16c410a820f06720cf441783871f410ce63df833f106502b61968211042a0be4790845306460c84798820f015a029c087800d002a0ce404c8dc31786184419685a70422083c5b08b6d18661be437a8e0d177e383c8584339842608541b787f90671217e5bf880984f62d5a19cc0af01660ce430884db175d1fe605780b3014e084c10a84cb022e0dbc19c84a70f9a184426c8a971012112c75747cd801a007c7a743398ff21f341c7838b10be0ce44394f4f8ae232aa798c5ad0b3e1872229c0a7021e08440068015041e0eb41d5862504aa4094089845301313c8679080af0ffd3ca60b281d09e43029c1968211042a02cc00f85b1110e15c40f783630642062c4aa4d21842208542b88d2103de06fc1b1832097230e8c1c58cd696b32d6413d861d17213c66045822304a92ace030806919712346308860f11a1037e8868ab28023004400380de9e2b0fec79246db8db632d2654c1790662199c1cf8ca89e273c540fc42af8c620aba780c16d0a5e3b6a77ec0fb04013bb61da90409db3) (ReplayFast.packedGroup 6 0x202c1e6847f09b2343c2d285170a3e2e8a42cc3a70309215641b8575109f0f3c1e885631bed1f462b187d119e920de090889a8fdf05a46da463b8ca2182c7b841218d42048443b447f8f361fc483887da8243048423f8888824304842958eae8c5b1c9487e41218242208c31d87ee8243048440e862d0c3920b643c85fe8c5b048440e88370bf20f2c1e68eaf09ba41cc31687b309ae30f43a88c5a903b1e3425f90aa8fdf15b41e883cf1002208c2b584dd0dae207472b87ef0e1518ee31d833f067621943f6cdf90fa518ee1bc839b191620dc2fc83cb079a1fb434686631df61ca43a086b70862135c41e86110c76188c34f836319961eca3f6cc8b02421e0c396878b1e7e1fb44164837824221fa40ec39b18060cfc3e947ff9b5a3aba3fbc5eb0c511f660f583b5030907c669c8e1903e1169e1c88d17018607b406a85a68f570fac1f4800721ad1d1e01e805f013111fe23f859f873620ca243c56f0722345c06181ed01aa0ed42cf447f8fb21d1c09083cb079e183c2b383791d461fdc3c8874508fe121c26680a70fea1eac2b788728fb304841e583cf102e133442a47b587960f3c3ec47478ffe20741d781dd08e6048430787470fee1ed479987aa903b0484436860f0f691ffe2b48397107d1d1e090881d0ffe0de409083cb079e20dc3fa87fb1d46183c2668746906f20dc6978725193220e241bc39b1cd621643078837109e3a0c42e87ac90b30e6c6b847b587960f3c26687b4903b0f2c1e78817103a1f6c26687d88ddb326489c41218dda208c83984e1024121561bc856710a9212e667833b1ef51fde1bc856710dd04863d988590a5614ec2a081210fee0de437683d1079a208c40087d3112a0ed419f8db5143605a41e087230e4a1d2c64c85091d4615344448cf5041e2192090c5410fee15ac3e9884b067e3bcc03a8865107a2024090484b90962222437c3cb079e134c42ac60f0e8e3a8a090cd2f02422154390887090d70af41a28eaa90b321643fb87b31afa21764448f551f861b6437087250f2a34bc0908ccf10e220f442a872110c921666f3880090a33a4430a87910e8a121a425c3cb079e134c3ec4847867e42d2419c567107d1bb637687f68e9b15b468c46ed8e9a20cc37690eb0abe15642ab8eaf09c20e6c412888d107f183c6b84839a092183c44448338dda43ac2af839b06f20f441e785790e161c8c3c48fdd0d0a0ef2412c6450d363672410c6710a4d1d363a686ed079a225440ac3fb174520461fd88048fff15ac2b387fa8ff3183c78b47d98c1e1ed23a6c57907a20f341e787d90d561d3428383cf07a21c043c986ab0e4a1fdc1bc839b21d11f662af86ed21d51d3e3188f408ddb15043e9853b112a14ac2bc87d90e9e1bb479a87f78d4221da3f7c57911291f661e883cd02da1422180c30119451f3614182e08f930f3c1e886aa8f8f0fcc31447c1875637823dec335066e0cc449a47a980ca1de2139c86f04e51e9e0a780bc8e73015c20587391b6d0ace15982028f470b2c32b862117251e7e2338571020e1b063fb855c8cb30e2c36a462989ba197a312c36919b5187626e8dd08b6728ec4a48149131100360068cbe8107003404145b1801a18a22d6c00d1c3516ae0068eec8b4f0034766459f801a34ca229c00d1b3d0e4e00685aa817b003405e40c1801a0302007c00d001d0cae0068b70862700345a242db801a209216cc00d1ab50b5e0068afe8567003457a4257801a24fa10ac00d1139084e00688208423003443e420f801a21620ffc00d03fd0616006885082bf00347d94103801a040a083c00d020d03fe00680fe82bb00344254111801a20fa07cc00d107102b60068846804700342d9401f801a008a00ac6350c723052006c59f0b5a084c00a820f015a0574315861d001a0344088400d802a02b407c856f001a007c655415d81f215bc2d6859f003e16c436081850c3a2dfc22984e710862552088c45316fd03e618986a2815b167c00a85b10ff20b62010c4e90261006e2b78e56802b0c4c3ff887500360084006801f002a05740af8377041e2d5c59482d705b60caa00ac377041e0efc3928faf06ee0efc3928c99002a1944653402190ea169c2cf8211041e095c1a880ac80370854010801b072e03e43d3401b86260444006801b10661fbc435839f102a38dc3d180dd1f99044608882b280430e4c18980210f521fbc006801f0f9a0d2c1a187c9207e21721c9c021001a007c1cd83930fb21e7c3e6834b06861ef40ae865910210e4e1cc80210c4a32943d187c1067e0c4c7f383928f4716b42cf800d041e006c71b87a301ba18743e3421586260e542d3859f0b62085458d912702bd22161c78cca84e709cc570487381f62dba437c7b904e64452434c61119390cce199816b1f31218e26c910090b70e346f7484d8f1e1e54387872d1d150d7619d83790d0e351c1ae8cf09093150487547f9871e1fe2422c33b1ce115461bc85630a6e1542421c53b0b210b0e1618eb48e731ce467f8f268053103c014468b8ac6195c3458cf490830cf432b8e350ba1067e0058007033d0c2e188830b027d20ee2c7844f0a9120d61c18f7b0d2d045e1cd8fcb022e39aa418c60f16a11b7636e8af286070dcc18144a58ae21292019c03307c120be20c910c8b5f107c44b4469874616ba1cec5c121ed0cbe30b846885a7))) (q (ReplayFast.packedGroup 6 0x271c834888114450cae47987cd16f205343c68ca5074e23cc0c284b91eca0f0c7b9861b06560d4c670833306b6380c7a589fa86570cac1998b7e8fa725c4440895c8f9b136453c43338c1e18444fd432b82aa035488342d387360cca0a6c14d0f4a1f34479832b129e0de416987d3122a0e6c1df8725193204644828c8b104624923e9c32b08d6253a169c8f30656253c1bc8931073234bc39282d3122a3f142a68119120a2054735892485a734bc39286d907320cac4a783b50fa624941318f4d120a286c107893b0c220b4a3e9c32b129e322c408890486570cac2cf891486573d54492832b1262169c70189048657159c1cc883e829b1e943e6814d06561fb43e989ff1e721c9464c882389ba119c31884c501d20de430890490a9a325c4e347f18ca2354a3f6c7cd06f21fb479c432b8f4a053419587f0902f3ebc392432b902e18c469b832f0cde0cac30c856d09ba18747a0859102123c3474748178c6215b42338f830c391fc63e687d30fe205323b3c39b0ecd1fc631887f110170e6c1cb903113691f6e58387248fa7341c0a645a78ade169a0a6c14d0f9a1f4c51188f313fe184440589c68fa705343ed88f30f4a205c4e98f4b0fa625c240bc7cd0fb61e9440889910fa70ed423384dd0ada1b043e984a502bd05363d287db0f9a0534645897102321c9479c48159a5e1c9464c84dd06f23f8430590490a9a3f144e3414d8f9a1f6c3d2814d10232024697414d8fb6322c4c84001800205322cac0010b291aa600086a8800b000400246a580021a9238ec0010e391a9e00086a68d5b00043564805931e3d544b547db8f9a23cc3d287db0b322012405c37901d62242402c8050ace183c7aa8d710732274a402cf6313f51f6e3ed87eb10031fc43fdc39b073226a23edc56b11e61f6c7018d2f1c8e0e643928a431ffe35c419f86d90ca2182c6e78cb50feb029c0a08f708fd71fac3f8c379077e1fb63928c991d4629d23f5c399072e25c450a87e387220aca346c5f90d191ee66c88e771a4909ce13987b88fb7380c51047739c0627121adc98f11e625ac2cc80e3222d059e30784d302ce18f41ad83570ee51f363e68a648fa7151c75747cd8d421e923e4ce191a722e3a3dbc58f17310b4e64c82d31aa509b61cb8a1481ff03fc13647b588de3da23d9c39904c63d2479f47ad87323f2a3d2c74514f51e763108bb68c77378c65a8ca70c763c5a3cdc4db0a8a2ffa3b3c39713691d16172854516f50c9e15e8e58854708dc15180e9064d1cfe2bb888110c6274a385c0eb074214dc76e47018ac6391436346af99ea283232fc6571aa90eb632b8844856715bc71381ed007e0eb4159809d040914fe4dd8ea7013a0852240c3a3068e11d2218ccc70c2602dc711835f1f46404a176c38d04420af417643d997ae136c2a443d1993217421e7c72519410f3602980ed01771b6464c80ba87971c8c3ad8789077a0ec4342908e817700041c2856b196a07947518133005e02ea0a5d0a11e85048605e90608003048435183a90296000441b856507960f441e783d91bee15d41e68f470d5e1e3444680fb030a1edc26c84311106136c1f28b96879b20dc000856507a20f3c1ec8df70aea052c24083cd104e10c440b853f102910c641b83cb079a17e426a873f08610f660a5848107b23d1c41143d98cbe20da0a5c14b07b2120441143d9a0e21ecc3e98837000215941c284d91e960f642c3883d10ca1d7436c8c991bc632d465386970c77029c0a0863a8d5f20dc00084cf0f691556338879c8903000441b85650f3620dc2bb80010aca0f441e783850aaa1f24370875d03ca1614053814b099620dc26c84d50f66120443f414b829620da335c37702f215e47894593875e19ac34f457d8736373a240c09302610f4e1fd846709b61302000c001106d0a6e2b884e908ce3c54252855d01e603dc27a801e843f1d9c14d40d7811605fc040801e8003000440040c5818a035c00f40178806148a000c0170002052e29b87d28007184441a4001802e1e943808ea7014e120400b870102ae15f475387a508e606942b180010ba60f4c41c887680030b2c00b83cb000600042c98b2d173e052c35786f30cee1a147488b85170e20f410f869d0f9a2d6a2bec0170e023a9c05387a50ca212048478da310ed12062b183cb07a20f3c3c487910e161d142be84808e03158c1e883cf10ca197c67a911f0f26208c2bb87008f4b197c88f87a50aee208a3d2c1a50ac60f441e788890fda219473a8cf48cbf14b444a447f82ae1cd475380bd031201ec0e9401788fe215400b415b8ce2195425d8528802f225441b865f106e005c41190730ac60f2c1e78db50f1a056c053809d0222035c06a87ad10a21e920adc78d1b6a063c772911f020e158c0ad910703d20e3c1aa87d310ca0cf43d1415b8282056c3e9887110ca0cf472e4017906e208c2b187db19ea1e4c3a480168fb7447c1da856307960f3c50d84d90fa62194107888921e2183c6b0479b87a20f3c2bb8df68ecf03a478a475f89ea063c0a98d568e7f161c39f875e88ff0484405847f0fb6197e2bb884e88ff2154090880b08fe132c26c84cf09aa1e6c3fd87f501f6204432f447f88fe1fc442a88050242202c2c3875b0ece1c24396878d01d2042c3f183c1220a188c32a83350fd511fe0f98df11b6a0edc42a88050242) (q (ReplayFast.packedGroup 6 0x37c482f84b1002204942c08dd30a52193414182590bc6347a2c0c0111afe1a6c12c8fdb202912c682f880501aa07fc141836f0962251475244b1899612c434d855d0a52157c0b485870eba326444d8581093733d44d641ff84b207fc4a281ed0fd636146bf852883ff1a6c2f190650a51044e0898d5906a615ec02d854b078a0e240ff8285810a023c12681971b06359c14541ff9ab20d4c2bd805b0a960fec08981ff078a0d341a383891ef2126c17e8fe51b060f4c031869b0a52155c326828505063a3c2f1875104b1126e7bc83530af6152c1fd83c50712080c0c781970a2e088c021845b0bf617f424d828d06de419c2d9c5a91e3d126e1a6836d04d6125601186210c9d07fe1a68353100a0f141a383fb0806080c0ff8823011e3de2201c2fd0b9e14a46cb869b1aed044e6ac83530af6016c2a5834d0712044c80c808f0882100c78a84c308de3eaa201c80505b3131c65c81ed1b0a0732092cda1002224d202dcd59078a0d341a38353071225ac02d8125080612dc17e8955215a149c2ab855b0c9a136c795826b1ace20fc16c85fd088f089412c4403824a016c4b584471ab20f14101857b09b612e42598f650ae6305a092cd591be2016c4b584cb06a6111c26d8b7b0ac642141ad886480b725ac6ac8353069a111c0b083c50af613bc02d84b9096e04940cb8ff5165216cc0fb8f091c26125414741978406063c0834125a046186443f84ac80b715ec4b584ef099635641a683531be2065c129824d0c4225c424d8495024a175402d840310fe149a4b8c389051e0a2c30c836d10fe193c2d885a4832f2dec82f8537210a029c0cb892e92bb13d4414864c83ff080c0c781fe92ab0bf47bb44479ab20d4c1a3834d078a25541c48621100a25744b58f771b3a0c647db836f0b5a17f41128259011e111c6c285d5050a07a24b5c4d916f125763b28d0520752556645894f8af624fe27790f316f124f61b7864d060a149249ad02d033124ce2e588988e77100439d42c78f6a2e5c5988f07152106d61638022834306845418a8b036a2a4a48acdf11ab122762cb8df49137269c4338a12913338bc1474897844226dc66148959a0a35fc29345818aee16046c547fb9b0601843fd45cfa0ba42b40b142918522173c145464d8c9a0dba449c4f30c9a3edc0114891885e108c55a488d8d3641f2445c623209522267e98102910f0e5c1cc88d690ff1a6c43f48838bce149a43fc32f0b5921f6709828e90ef17242ff485d8af6217243acba1175a103420d8b97007a2a42439c5770b0521c61cc9020897712ec28647b58af61ed2437c03d008e074a436c4670982339c2d8482183162082432ca1f1c0625ba42ec54b02c2422c5998857917622bc0a488e090ab117c22c85c707e11ba613386e890a30e6c81047b589de43cc5d545d78aee175a0ffc7b503fd1ef642887bd067e0cec49948518f7a24f419e8a28909f195c51948458a6e22b241fc5970bca0fc422e483d8a6e22ba171c36d05c5185e30c8617004520e6133828a906f3b542d791351879208e0618822906b113c12c48279a5a00e422e482381aa0442052c5590149193e279864e902b3844294480b8f2a1cb465047ed83121fb23b1c0c30ec520161c8855709ea32240f680d502c520061b58a1b10511fee20185268fdb060400f475f85160a3c2e18e2c84231d7c4dd82110f6b041c0ca811110521ed23f5c013000e058a3e9c2e514f509f613e8e8e8f770cfc19d893a8ee717e4730476b802610123b3c3770f751d8e06a801e8e7f36bc43d84db1e751b3e3678004850302cc30982808d7701cc552464b8c9204f427c45f187123aca18bc3170c9617c2357c17d04050cae2cd8de882e315b42ae414d82e21a840a6426d8bf23d420a6c171029a09b44798d0714ca1abc1958f4b13fe0de431881190e4a202c1df46af86561dcc1cd86ae86570cac1dc899086571cfc76186bb0c460de41958e510736271239fc95d0b3e263a35dcec306560d7c1cd8767138a1dac818899e865720cc19546af9fa229d2195c32b0ace29d2136c6bb02e2053453288f30d5e0de44c8826d0ff61cfa136c8f30d5e26441bc8ca504da1cfe40483be8d5f1abc40087eb1c0629d235dc171029a3b0c31086bb170505c635183b702e11aee32b8a468d5f1aec402833316a10cae1d68a4284db0e641364327876a061417fc39120c5098665d82299b2a1d8a062c0c519f105c60b886a311e608a40ef8a4b0cae40f2114c8f309b2098468389c70aee158c2c2875d193208a2130c3891d660532114c50113fd05d62b18e490b0905c6195814d14ca08a4479817103be289c525865704c205d450142619e96098c82b899482eb23cc0ef8a4b0cae0dfc4e58a2701d6322c4ca8ccf0f121e3c3c9870f0d72378c05390e70712289c52e82ff056e0cc413082dd042e0a2a0b8c8f302e21cfc4d4899f04c63d2c280895d0f2233e438380a70ec505c61c481a511e6322c3e989c702e20d2426c85630aee22042c2875d19320c9c357417189b2158c2bb88810b0a215c50a875d073e219c36c8c9921fe05d40b88ccf000108a60a68ca51dfe23cc3e68659074e06143c683530116097412a88791f0208a47878f788f9b0e2466f46bb8d7602cc058896a8d7727ec057898e86b715dc35d8d8a865705344798a6506560ea466e86211706) (ReplayFast.packedGroup 6 0xe4413380cf0521049e09389b90ac215dc3e784cf003a049c16c85770eb609066488240847f03f43188587047e1222137c63108d1049e1ad80e7074a11d41a680e706b60e94111859908ea188407e8dc70c620ac413785ad08d2090c12482470baa386409342d99f2e039a111c38b04ce033c16c86e90c56441c09b822302c511a607e823e85b3033c16c44519d06039a1adc0e71d0614dc1ad84cf0b0d0d6e3ad875d192232647488ebb0ff2255c4b085771a7a32344b14167899e34ea0adc3c706dd039e0b3894d01ce059c29b88f1004e27e409ac4d920f61402073c0e7217a059c6ac907101ce26942bb892d0a6e43bc2c18a110eba32642808ebb139e28241c484690682155411e8221026a11c2073c56301ce059c0ad8d58849b098c34c415ba0e2270a073c0e702ce2532073c53721de15dc2c1875d216605a483f80e90742059c6ac80e7099613540ad824d14a5056e64c8ebb02b6155451c40e78af62de40738b7a82cf133c0b3835b03ff02cc2b081fe86b7059c22884ac82cf059c228802713a1059e6ac845109b63adc26d80270b32059c29b892282cf0d6c1d38df101d2080c30781671766188c7f8435b8ac20d6c4ce44db893e12b674887930e9220f42c3449f804e234a228c45109c62de224ac0e902d2138c7ef44898a6a26fa228c43b08a111c611080f90faa24cc44b44518af6152c5bd443b8a6e14d44a4440389aa26f21ffc39f0cd50486005812085c70e3417143f98b8633b218ac31520a50f162b788488727009c0a643018872321a17ac4390e8d0b861338e28806716f401942d99bca099c1d2838905c108761ba821c858f109439842938f863d92142c4d5128d09c61cc839b134901b62b1806c849b3b6c76e816901d220fa0adc3fb09c6056a120cd3d149d08fe2718fc0844b0bd4305829283ff05d474886150aa638ca05bc0b7119d065e1ba90fc82230444101412586ea1e2a073c4e30a950296102836b014a2dba042c47104e101b61bc8488804f356401385f11ab20b1c013404b9a0a012c29140638bce148202dc67b18e9012e6828240804f35641c48e8700da02146ac838909620f1414280271ab202140368c8b080e016c1e28353069a012c856905d05fa0f4c1fd8d6f054e1a6c031404b9ab20d341a98c8b0406063c08380d904460f940b0804a810b009c78a806d8c9e009c6ac805b06a60d34645885c804f35641c48e87004d018e42b8b85165e2c943aa8b26804f193c0cb8d590712009c126806300b2039a031c027060235641a68353032e15ec031806d107e11441ff406d810a356402d8d1b00da114441e8b7a80db10ec6cb822480c740242c040279ab20d4c0cb805b0712009c24f883d00da018c12180e680db0d4c1a685cf07f60f141c4806d16f6113c2f1822480db0d4c1a682fd0b9e0fec1e2838907f217f42fd8b79112614a4201869b1fca215c59b8a83165e1b2c56b4027804e0e4c1808d59069a0d4c1e2805b071215ec1fd883f07fe113c03682430bda1fac11f81250a1e07fc112c8571651049602d8d59071214a440288931ae6215c2e58d65167101b641f83ff089e0fec0368259044a2574294869b202a11b42d640279ab20f147b68d590712016c0cb8353069a0c041c9802707f6132c0b4840700b620f45bd844f0a2e158c3108d6511922dac5d388670e79009e1fd84071f8230bc34d8b8505b23614092885715062cbc56b85dd004e20021c9cd5906a6127a180c57b0602023c49f43019ab20d4c0cb8da1044642b4003830107f620fc1ff85ed10690c066ac8353032e368411190ad00b609d42bd90cb09de43cc3da8a9116922d742568d050802144c12c8b670bfe2e142ef85b50601065e7728d59074e0e241e489151ab20e9c0cb8d59071224541d38203031e286c24a83930446136c1d38eff129e0dbc12c85fd1c56419a400c16110ae2a0c6b18b2e893f016c2bd90cb0a961ed224acd59074e080c0c7880104460db4135834d04ea15ec77f8495011e094c01e84ef21e6207443a8b5d1bfe2e5a24ac2231ab20e9c12c8879129e17f42d684948413127c10445d7963e0454552449b8b960bd2073c0e71b060a2a1fcc45b0ba6096211dc5e107f106d61338ceb206e08ec0da810280b7356402d85f11ab2016c163c3a504ce0e247cb8d7b1b8e344c31880e9021219a433687df1bca399c12182471fda20e4305861706de19348338d1d1d3a002c5ef81ed0ac63c6c2ac82c71eee191429584cb0b0e1d7464c849b0bae0d5c34b42c78af613bc879854b058d223632b89ac85c30b8414544698ce211a243dc18b021906ae0d58b5490ef170c80e486586da04fc414483f87f612b233ec67d170917b66bf8d1f0bda374a327cd5909630e2425845818132017c2568eeb09de1a6c43d44db8446390202dcd590712016c258c3a90791043632a867102190ffe1fd8527111a3dda036c3ff00d9056e2618c2f02b512b62638c2f039910ee1fd8cb88587116422f80430bfa0fc20c8c1910585044e12e887704a9016e02d81131ab20d4c2bd854b089e10ec22883c5069a0d1c1c484db096212e425985810bc612b42b98ece8bc7173c82e82fd100a07a46d3852900c60c14336866904b23edc1128c3a8b030f1410185171ec912c66ac83530af6016c2a5811309b6113c21d84510a560f141a683470712))))) (q (q (q (ReplayFast.packedGroup 6 0x1c446f88cd194a3bfc28087910e0e2164409821706a6022c12a40718066060c303807101523d1c3c6814d01d203ec26c86e313b903ee2ba89610a5a13643f940a993b225d42b284d919921db2038c3b50066060c3038ca50f1a36d40be80710716028c310836f05920c141958f650cb212e440f8bc106a613641eb407193b23adc3ec8a308067060c470818312720b040c183c31ab20e4c14984710ec21adc3ae8c990db211cc29780270af603ec65a8de31e2e329c0a381430152182c2dc886109b217dc30686530e3a408c39986ad1f5e1e6c01980711c26294454f40fb8ac60e4c14984710ec21adc3ae8c990eb61c4429780270af613641ec860b0d2e1a44320835706b21a0c40d834701f50f66811879b0a921aec4bb4347868e25ca1e1cc8b05250b060c188e103060f0c1608183047e27721e1c1830c0e0f0c46f865905250f0e0c18939052619640c18607047e2762160c8a712363d2c47e40a38f1a0ed47b380a307863d9212bc2c1200a196a0c1cd59076a323a090c16f0cce142a07dc3d917a902f626a9100803b1b5400e40a581f63ccc77e836302fa060c05e8121014a095a398c08702611b3e29689908d77294435d46cb872623321d8c52d07611b0e296814c8d3300dc6c74607876e3562244cdf90c0e3a9a16fc62307a509de1bd83a104ed0b7616e82df042e050412f848903b509e615b837b0e4a09e4386903284f31c8c392871b193209e2346c37f20890f361cd8d2f0e461c9464881fb079a07e2167c39b059b15ac735427784c6184416782cd04ee387214dc57105350b3e74c82cf1fee09fa044c66b0111068e0058007034519ae3358891056519ae20e842908562ae2327cbb3152e06cc59a462b96662c940d68a828bc72b2c84f8417157d022655b8ac880ff022403f801e89fb06942f144c78bce131a0dcc4fd0a0a06e230ac0931e1518267e980c08be303f42d3c0950b4d17b626f8131093e03022f1c5330fa51776298868c8b9f03f42e740b98d8602e214dc0d108ce137c14d86088b9f18c440645cb84c61eb47059016824b0dd40924105812604121d6c55f075916f607b801e8b4f138c097458181fa158627190768aab15a43b3455384d63f5a1ffc3510b1103c611b817f05c20d2c07a80f11e32007a0cbc4e3032d05460a88159003d09a61348e7c841b0cd41ff420b8416083438d452986fe0e1447e44db9dfa03ec5598ddf0bd632e2267c0f9007604c2256c8430a76155c2ac8824824b3a4c7058124893f03dc769449b8f521312244c52b2255054e1c78f2f02a602f40f743a58ace3b62157c3a501fa0aba0bdc6cf02f50ace6248c67084a2b2a06fd0c1217e037a085c10b12a507fe3108bbe82171a84085413391320db424d410b8d46042c4a6400182660002085c94102160acc2cf81ff1d060de475187950e5a34bc83a890885672504085856706f23a8c3c987950d721cb4697880b056643f449442b39c6e24341cb90071f96243c483838d0442397c41c8fc711ed042e085894c832b0e44374410b86f23a8c3c987950d721cb4697859f02160acc0ca8909114a3f0c3f188fa85670de475187930d72159c24488a11146388c001889f06760acc1c788a689130de475187950e5a1e4c35c8fc31eaa23e448383c105660cec1c7891a832b167c0ca8f8f114106561bc8e510c4640c2085c3791d461e543968d2f09120654256849f021624a2256c10b123906567aa8194893f0de475187930d72183c2b385a71ae20e5c4548fc311fd1226085890c84df0e3413744858cce1a2a238c56308a111b6868900f03350a8e1a382a288d326340a48a4088c700fc86e44518aea38c2201ce830c6240c4461435b84ce1ba43188dc7062e1f7a151c3a905450a4e047829285b30cf446f42938af61d12142cc99109e329a137c2211071088e0e08202832f03dc1ad40e787423c02047cd59003b00740cb80e70af6088c01388ad1242218c2bb808f1221088e0cb8223003a039c1378284844700740cb84511242039c71b89110aee44020cbc0e71a0e088c013801d032e266c463823f8a6e04d20cbc223047e13642bb8223004e0074878875b19220b640cb423f803a039c2b1884521de3e5c473419790c6065a111c01d01ce100c1118293133618c4234823e8527039c00e840304460e9423a80fd0526132c097824705610a4e2bb90f105261d6c6489101032d100e07380fd003a118c3188d7b08d2266c11fc403047d118e07380fd0a6e00742b185770b061d7464c90ef01ce3e5c4be8d7b197627921f3c43d0d8d0a4e29b85870eba32642b18c8d0a0233d44ed4197933634f44f24195832e22a2085c3971065023e79e8dc70c62042c1499015031e065428f851709de11b4237801f0b5a0f9c04785fd08b9089e113825e803b039c683801c82eb0254098401d82ea0074489423f8a021e4c3a4823e86b701fc0974175803a0d6c267857702ea009c491435b88a207fe2cc860f16fd007623184d103fe0074013835b1339118e1ad801d004e133c878875d193242e21adc5770ac2118c26885850ec21adc364875d0e8600742bd835b01ce007401384631f2e15dc2b084d10b0a1d6c6488d3d13cd118e267801d0aee05d424f435b8166184c242811b0c7a118c445429182d24462093c391019e3354148861a803b049c267801c8523) (q (ReplayFast.packedGroup 6 0x1e443c986e50e36082c38386b903f60ae413f80ed01de086416886a506fa02e2149ce95052510ee2bb83a10b0607ec0fc852b092a10ea073c0e7118107ae0f5862488a325944f643c3a13a3ff2054c46701521822192c365064905264a08a330292261a1d8c5cf05270c5c14943838fa224c2162cfc90d15084e16282128703138c6dc437b814e132c098436d830e074a1aec69b0a490c5e01083171ab102fe05f85bc8633137c73443178752342a16ec3791cdd048629981208593195c1ae401d87160072160c52b0cd50ade27290de8523138425642858876402a054c0f7015109a60368a0e817f02fc1344277834a0a4a118c82702c507ae1b68316817b0dcc42640a58dba2d72010c021014a267405e88d30aee0d1c4ee84d90307158c7228584817b35640388021068e27742b180a5133a15dc4b48cf50f261ae43a48de30b06029c30a83c280430d1c0c180a51ab2008405e838b029626b42b1837b09b207ac3088c9d06320b0431185f91d6e26fc1e989c28307008405288c9068e23846ac80bd071618846b2861106a63acc46c822904ee029c61c8cf90b3102f61a380a50042060c05e814b8aee218a05ec347014a3564010818311763ef44708577029623c46b28cf50fa2184405e8fa70f12053422888ef028232442958f1506a6025c14881d6830723240c189ad12b60ec477041eb829a42dc2ba852e820b0b240ed40219ab201c40108d5903d608c4082852b0cae3e9c0a0816786a63442082c37b214a3aec32b80930f1e1c3c35a835302ce04140c5897e846307ac010852b1ab214b436782310cae3e9c1a981410b1107ae01080a5034a0d1c296853512f226b45238a3b0aca0e042bb814b1482140400083a108fe01b2010cd590752071c1c185631ab200840528353012207ac32b8ebb0f1e1e4c38786b50e92059c43983a907920d9475589b283d700846ac835307520f241b28eab0ac606941a381eb12f20a141cf8a2c82cf0cc415b82dc8043008405284850aee059a242c1670aea271a160ceb3134d00866ac802100e30ea40e34021868e158c6ac80a509a212142bb80210b06338c3ae4021814a35641a384d1090a15dc4c680711312160401082c112dd141631a8c1a890b256c4e386570aea121487689b31d0e0d4c04884cb1d2e04c416089a689a3158c4d6857712f2160c3ae8c99197508c629a8a6e80ff02441a5817f046e01fc089862f04610ec6370901e846319bc3e040ab99521c6405542158862270a0f5c0a5068e26b20bdcdcd02c9051668388b281ff183c4f640ab8662199c2ee40a58156447c65287d90ac602940a685750a0a03fc75d87930e92051426886c30afd051646986c302cd03fe2428a58816b07ac79e817d01fe0852052c0a501570d1c8398d07006602ac2c380b51e8e261c4f78f531dc102d68398d070ae200ca055cd07006641cc0d283b1015602d44258968816b00cc05a8565067601d205ac03312de1eb43df872481571e3407484fb006607cc7de88d311761ec446c833b07321eb41318dcf0cba1c8c05a80ab028a1c2414e82990c463d9432a866311d20fdc118817a8763341c839814d0aea00cc2a883b08b0f23844758f470ae31f440a645518676434a242c52d090914be26c87dc890b0cc4242450b870621a2282cd07006500063c4879319221ae40fc8c9103f6082c00042858aee160c3ae8385111e0a121fac0510e6e0fd226ac1c51b6903d65c28b490a0a2e8203fc4e900fe04bc09880f5018111fe07e8f1488e711cc78a42db8ae2187c16d447388ce222206fd0c101be42fc417910288e3105463044518ac61acc6a8443d8bae2ffa113c087044d008e2fd85fd00450f6616b81e887af14b402943cb99162672073c56301cd0f0e29a89f486b300040fc43578c22279a1a3cdbd1ab10c663bb8500859300340ec42c1814e08a209ad085026908a613182290a010a161c285771dba3b6c2c18cfd0001087e04e801e830715944ad4147a10e383a07dc0d3051d014e2b283a10aee3b6c76e858300a603b43ae8c9901f5050e16783cc81f732ec05d40a989be3ac2036c06d14150086049802080e3158c28084d51c9901b66de803300e2269c2bb856314320e6c1bc83cb192232040fd806d0a5a02a41bc81a512de214c511800110d61b643168a12815314b42958a2308fe21ac1c988d913a23d540548a1e80db0de42bb839b0796324464081fb0ac601c40d2858300da1d7419683350db232644478001211e19444b7838f02ae39e4509400180a600040f140a98aee14d450c8a13143a0cd410f4071941636f40198a19125e15444d34033a0e600cc30380710152281c3e68607006601c40548a071e8e283446a89cd01f625b42b28ee10db21d7477740fb8c0e00cc03880a9140e0e2c1d386af139a3d1c5068ca51b6a028c502836f0cce0c64164861106562f02054ca19074e3372038c607006601c48388a1880e300cc5058d59006624bc14983870af603ec3d2865900e2158c228875d0db2326431d896e80e315ec3d2807111963ef421e8eee80e315ec3d2852f0aea01c405440fb804e1b5429b88d909b2161c3ae86d901523b844e840a9826a257a038cedf13a100ce83981830c0e00cc03880a90f9a237a054c0710066060c303832707261f342ba89750aca13642c282850eb901c601981830c0e) (ReplayFast.packedGroup 6 0x28c010814d0f92188429e856f1cae009443d80b501c201c428d80df1c9e2a6c5d38bbd176e08cc5cf40718042053429e802503a605540f38070816b1a746a2405b816a016a070d05f0c4216646b288d11835016e02d867b186a19fc63e40b58ca21d4c33d8c770d0a30da056cbb71a862ef2051c3c50d45028600090692079027e34e8671122d022604482c1013e0acc2108c4e813f10b48634071a1a2038404f893c804b01c400bc01704ce1a8c010814d0ade14f40568e57072200840a6818900260ecc012893c802f1a8c2b78021029a14f40568e57064e00942b7853d072218840f681411a2e02b40c48c8b078a395400b81f10cc61a74336869b0ab619344498ec70c0a0a0c82a85d5065a17d405080e70cae0dcc344877d0f061c3439687690f1621444d040a19466213c64586890efa3264051402583120432010c00100423b0c0c14021826a1a8409a802107720092010c157004a008405080b51a0e039e4d6839b1066290205ac66111be28c41368a2e8147409c53140a1878a04d2010c0e7026a02840af802502fe008432b833b014602d418980ff02aa1a1c6a98b8f072e1e4405389e70e0e3a32051c9b3133a0e5c051417f804a0e6c01082a506ae1a1a0afc135014200940af8d071371057e0128a4f004232a44f783d10e250286050833b06961e8a050cca51372195c1bf81df026a0094310802113de17443c4879119221c1c3088579004a15bc27d817f046e0d2c81a84f90aba02841b2836702be0d7c14083b914c502862b78e2703da02840aa80e109222efa0efc135194a055c47581df117a0cec32b85d10c22087476080bc83bf055c4758ebd11a5057e1d5823706960c8419181690d36334c0fe4157826a0094010c4fb072202b417f86e90026008209ac6a301cf00941c58eb28173000450040a386fe09e41dd4025814602e40128ec31415009605c86a10172028c09a8ca50ade3b0c0d28db50f1a0ed477f832702fa057c3ec83c5004a05542cc881f103a2e3c5e78bf71b4a010c2f08aa901ce2fa209ac0b9014604d40ab83791d8600cc4d641578172028c7618a32826b02e476180a311c102e600080a3017209a40da88da8173028c09a8ca51b6a1e3477f86a30716196405c81571d4e0d3c29f8da51b0212240ef901a81730c9c05c41df84ae327a09ac0a300e2000409a41b58002077a09ac1350307077c047414b8002299a09ac001146e00041bc88e3006626c2077c001149102e600089e111c641a41318eb72002275452240a3817203bc05140ff8c22183c4fc40ef994a0b2c0d2878d076a3bfc19387d9078a061440e802502aa2e3c6d280430c42195c5568bd117f62fb42f080e7881e0fd2051c001144a000405c82cb194a36d41da817d011e1a8c32c838b01ce0c9c05189fd0b320dbc18286671781039e0008a5b1d6e0c9c4f440b981de02e407383c50676195c4d389bf10e214c43b940ef81de039c1cd857906fe1f847e28567143e413464589d081df039c05c83c50cae0cec47785310bf21a3c35a88d90e4e21c2073c0b90d42039a076c61101fd039e165884f207902e603886a2811f000447a40338af23f12013c38d04423d1430b8fec8043040c6e3863103d5007609c81628003356400083b1003a0004013838906b500760198347003a0004010808f0ac608fc4cb85770d8e14dc3ad90ef19220a8c4eb408f80420d1c46083e71199008601083471236229c0a5890a80db33445c2401d803a00ce6838000803b00740008537067a0b1200ec01d0066008403640338066322c01980010fa2053404784d9030615dc076408f8042228445185772202132c029cf971f3900ce019805300db023c2b84053803a0082019c0010066014c03688f711423d2c483406d80a615dc2b180010fa205346e386310cc60f4c0368f97065a02e426c85850eba326407383711999039e63d800081730cc4454406d80da052c48f85350d1501b6865868a80a70004010803387120ea46bd86310fbe0cbc0da4001800209dc1a380b91d2a039c019806d0ac6014c4ac83a109be14dc1f38edd12c203a48844053821e14dc4d6886100a5039e05c907101ce000413b80b91d2a1c044ad40e79de6000205cc00101ce00cc05c80e7000200cc13b86591de622ea073c0ef00da00041a3856301ce1c2c4d640e79182039c1f386ca81df000405c8ebb0f261d2436388c8817313643f28eba800302e483880b90066007400040b980020c5c0778293004e02e41c1806c817300040778293004e053418b8347026a0a4c01380b9029903be18b892f062e0d1c00080ef021e0e4c09ac8810fa2242a077c317068e00042b180ef072624e475d87890f2632443a489130aee160c21d82e481df1f4447e890b0f8a0f5a05cc7d1114d00760138570800300040198021068e15ec05c801d0a8a18841728657176d02e60008021017223ec48c8f4b20e2229205cc00120e200844918001006600841a385290ac6184428082630f1222bc7c484d910c6142c2ba86231c7224142d2867111fd00060108001052603b405c891902962292076c2930042241c09a88a0817300841498881115d000601080b9000224ba05cc021122500060108563068e15dc1d08529017223f448d8001197502e601083470a52248c1d085770ac6098c4408d0d0c221404114868d0f12))) (q (ReplayFast.packedGroup 6 0x193a0c1c019071e0b6c86883d882230ecc0ad806b0622019c68381991f5204f400c8d1b1a3a3684010824304920a9c1508d3716262c1428f82e705ca117c088813101ca3abc2478285030504461d9836f196e0e3c0888eaf0b32042c071864f1ef223420adc06b0622068c1d48f6d0d42056c3c682a705423d941e3900282b70c441d48f6d00ce347403a82a102b5068e035831106a901d60979019011d01ae010831100ce01ac68f8d7f1a0a36cc870406b838609240109029062208bc6e386310cc6147c1a9835105ca35e40f581df060608ca010c249062201d42f98243048e341403584611b8e0a547b986730c92070468385f103e2068c0a68021011e40647bc848f17bd07066e383b300ce0c440e0819d1a260c3484c905883e31d3468381a307e101d6124824708be08fc0338311038205a40f88075033a0d4c1a88eaf0b2215bc52f807f064501d6121822f065a3bfc8398de7029a1a840fb8a4d12f623942b5807510960f044f187db145507de1968667060e1c4c64c81f713060e142b586951976333c34b865113d628bc3058e4283ef1c54393913083e30c441178169065a07dc1198667060e1c5c37581f11dfe07dc188823302d20cb41178667060e1c5c37581f10e2a1c9c1d9830d078207aa186c06706a60f1c6f8830d1a4507c673281f0847f092412382e483cf079c779823e86b70a0c05c431789da0c5a1acc53d03a50d3e1c2881707750c4e6da80610f190bfe1a7810a85d318d45bc42e585ca0bfc174831315810d5e0438e1e867b03f419e434f82c2068218bc541062e024c082812e868f18440f343418c4201b219ec4e502590cc62cc825718590cbe2ed83de815f02c422880af13090c8e47780b39312380c535403b9ffa00ea011c0b300461a8a059c0b30646447c0fe80011b1102ce19180ee816302c40598968864f41cc0474323a0e60442145ca630162261a099c38d051e04cc145417589d205d2190c3431d010c5e04984ed026108961c68fff1ae2194411241ad96a62ac40d68c2a860b1864182431385fe104c568430587c6366217fc2e505d210a42088ac285d310b4215847085cb178c84f842f0832316a16bcbb5153206b45a642d18aae1642162c84307dd0a4e14988370b5e140a160cc25185a11e457e42b98a1a168a159c3c1054b1bb439241b387360a8a0d4c62b0352069c0d98b4a83532a4c0d48a8485470de47ac4293906e0a4c210840915850a4e55c841518810a3603f884e84fb15642c8426b9d5a395a118c3771f21088e414885a84233b0c442810a8407085c2e541e98af20d620cfc0f910ed064e26d82f6831f372443e4105823e04120c6c611017104460da808e8203326c78b40d589ba15b413e8d90818742743fb409f8ada3a3a01bc61112cd008e011845320e2023a011c3a70186080c7a3838b01aa208c0f48023006e361a011c0c308a603541c583a70406208c0f4810f031e3d1c32c8df104223de427784b709721694334809f0a2e09ac011823081ab196422980c584ae3e9201bc039006e441a061d071029a008406290511ed6030c088838b0cb220ac06a81e881870e9c1c583c907160e9c062810120e2114c061808e82230314838814d00420e9c0cf82028203286c08840c5874e080c838814d004206340c9878520e20534010818d0326031408584530202441c3b18da50a8a06841a0828c8203064c838814d00420634062810b08a6040416b828c8223088c0f440d5874e37c400782028187036c06183a701aa0444087814d0042042c0da828d8a8a13f4134879c85071a8c25883530d450a0627a8eb510ca0d94146427f86f239b213cc56b016909de226880e8003000438f410b8002042a136c0010e5509a6000906884af00044fe423f8002249a119c00114ad08a60008a708433000453b4201800227220fec00112a507ee0008a2483ef000453941f1800227020f5c00114c1079e00089e083bf000451f40ad90de0faa036c06d0159062600380132241060e5db8b5f17321ac4599417f813a047c7d540718ade32b4038415f8cda3f620abc53b0e9901a66f387d90a8e1f64233856f094a1e7c1008d8d1e4a01a43c081ec82ab1b0476883630e5e041a09ac5c30c05043602f8404820712f428640e78ade3cba03dc4e505ee03f465c87970ac204bc03d85ea816b00044c9407fa0e601fc05a884b12b601fc75e80b592f20b3c4d6407f80fe02d483980e7132103c627f82e9170901fe35180b500fe333c3c487950e221cb443880e7194a38dc6da81691ce6284a073c33b199e1e54396877f10e22674055ce83134d01fe05a907312b61394055898900fe25a2055c39b0a820eb42c8407f8cae0cec1b985310bf202ac347877d0f063264396902719ea25fc3498871131a157c305896f01a6376c03f40b5948e25e483989dd135a15e4106810f145a21841e680f1141501c6010814d223e00840a686a30a7a3abc3518021029a14f403880a304a602d45bd868516e502d601285990c42306c5ee80b501cd03861d9863102063ba2051c0e12079021634d80850b5901c6010814d0d4614f47578021029a1a8c29e8071014615bc3108e570f9212dc5c181f71c9d039e01285990c42213c07f8c1a81c342ec5bd407180420534351853d1d5e01c40518ce91706213c32b80e6816b0cec40f40718d46) (q (ReplayFast.packedGroup 6 0x23247a5899d0ad60ddc36c86e10e4a1e541e086971fba0cb43058651223a223205ec04b11923f0c3708795227102ae30982e4809702ac4ce804b135a0804350888d137218442e8884b067602f410e8ec112b502ae10086a11372397c4ad804b135a333c3ca872d10e202aa025c04b1b7a26e2025c201009613ac094899d01a6032c0ba87b882530804025888512b613ac3088cbb0f121e443ca87090e0e1cb479c89130b9e269c13183991d96204c053821708ce04a2025c201138644e430787910d6e08444ce81ef05ca15bc0a9838f009613b477a89a6842344e43ca872d0f221adc307837904023a0c4d3878b05ca0cb419f8317122507be10a895a809708440f7833f009508be19a827e83670bcc0a081b282530d44048812901d203dc079829d05320544311822f1d120744260851504b50b960c181eb0c810b8e2bc816d19221d2c72d850901d21f1a16cc53d00fd0b3e16c82ce85c30b8414982a317550b865cc81f1172d0b6e0d68bac85b30b6412182a317290b665d1821317310b5616a82d9189a082c63542d9846207fc62942d598c631140d68c5e85a731540d68c74859f2f9c5fa820b181101de2038076859b101c18f42c5880e0f72010c43300410aee2128020856b109c01042a388460082150c53900410a7e26b8020852b10840104293883e008213bc42b004109ae298802084cb106c010424788320082121c417004108fe20a80208467104c010423188220082114c40f0041084e20680208417102c01041ff881200820fcc42f004107de216802083e310a401041eb8bf200820f4c53d04d506261c88188831f057410940e19c32063a03fc3b700fd002600480e08197032c39841df823e1a6202ac055065d075e08780708387147432541c180aa0cbc37d876f052e176c3008626835b1074010415582aa06b2078c0f1221d01ce0398020837b35d416241b783ae042a0d7cb21154e045460041ab8bce040e081840483530cfc16c4087810e01f400f41a383b240420d0c1db0342042a0aac155036e06aa0ccc5f30bd202ca0cac1d102161ef42ce408981121184010418b8206168a0c1c4cd0041014e0298b7c82f311ec7dd415f96fe057c5be417796fe0ba45c04015980a00545bf41738206151a0afc63916f1056e70084c70bfd055656481af150d050e2e68d5e824b09dc1f880d10261045e1cd81bc82130a142a5862102c209a406e8b3e81bf117c172802081770b0457c847715f502ce22d8293004101ae06f80208097029c092402180960082029cb790c6e2e02025c6a1045100ce23384dd0c62371c30e84c502123cea010c02114bd00be32b859903fd00860179073004200cc89c87950e5a34bc2cf89a2806700cc0179073004209c405d403380660de40258399077e1c944c481190451012e0198989005e41cc01082290096268a019c2290f4200be0178399006626241bc83bf0e4a1b6464c82291bc63c5c053860b1b220c8a019c3b7045201c44a48229006601a4017833f07821c8c6488c8b137e3cd44fa814d11de03ac3d982d30c46195452a4033805e0e6405d402f80422872013c3bf0e46082c2b5884b0e4a1b646488d3103d23f3a010c021045201ac26e8032804300bc1cd8027016600844c4856b0dbd0086114802700d600bc1cd8375076e01c4029814d004229547c98e6480a701ac0298032816701ac47740338452009c01783b7016615ac4c48071022e00cc085816b1f2e2952059c02f073639ac013402184520084017406b80d6173c535406b805e0e6c1d28026805f341c4df402793ea00bc6838027131226fc1cd8195056a0edc114810f00e20de41df87230e4a3244388870d00d6042c6e38f350cc6053419f8f971fd22952035c19507220ecc1338f8701b601ac7ba82e30286185c0af814c80d7050415a8caf1c9e413c51d40278766099c0178d070166380c4de806b071a3dd401340b3816600ba0a1c39b1eba399407482e114a902ce815822903ba1c9408c80b2805f00bc4fa82291cbe23ba017c98906ee341c0a18725005e0a7c462402f9a0e00bc7418998805f26241148e83005d050e4c481431a0e3a0c114802f1331050e64c822922720464476411186860bb2061c4dd01aa375c0618f4080d313746f3856f0222119c0aa80688223119c26e87d700d103be0d4810a81bb07f4000c00101dd02ee4198a6a813719c432a853d0316208425a826a80670534010817914a900be1cd8379077e0b3c39286d91932378c89c8f17014e2ee44f94005859e15ac2bc839b06f23f3c41983bf054635c47ff87230e4a1834648820b0db207e46f1817702e6026c017800501761ab4354803304ca11941b086ab0c860b5415d40179cbe3b0c00b406b909626aa010c02100d60374423839b0e461c946488c991e6a44e44c58a6d1cbe27dc44286110d0e28f206ec39b1202084472f8937209a247a035c379029a15e4698810b1156325c01980e90e9e24aa010c021029a08c4035407599221c8c815406b8216012e404902a80430e6c166856b021e00843e5894b123e15e40a1892b0e421f8449b4021879e0e6c1bc8c9922720cfc6498c0314d90066010831100d6012c12380188097019c77f804b027a066200cc15b0622019c1d9806b1a0e368468d819900323ea4088812f030601d406e85911ef215b4085859911a2) (ReplayFast.packedGroup 6 0x171c2e48253055a12dc2c78031806207be0f78bf2855b17245ab824904a6171c2e185c50bfa16d4158858f05590ac616483530b92092412985c70bfa0ac40fd854b006242245528be5096a08a45f942c98d460b240658b788593163c2e48b570492094c2e385c30b8a17f42da804d055b00c46078bcd18162a945f2802d04522fcc02acb1f00aa12d46064299959e0aec635427f98ba08a45664277952208a45d0421986a201fa07dca8d047e2e52065c4cb0b92171c2e182990196129c87d80fb014e086405a818d16a108662e184cb0b8e027c06541838c6a09fa065c5fd0306086415682990bfa060c26585c90b8e170c06582c913f209dc0858091025e09c43d4853d009909de0c184cb0bea0a844208277067e2fa45ed829504a62aa213bca31093e09dc4c282d910be081a16cc985142e2ea419e42c9819617f40c185c90b8e170c2e2827516c22efc32f8b9c81970ab414c85fd0306132c2e485c70b86171430889f91e6e3ccc53182c90216397c06542c99cbe024484b82d90099032e19f80cb069e2632160d0d5191d0ab62fe81830d42086214cc5fd05320a760c1829f11e10a662fe829f011e132c2e385c3013d0a5e138863517d60a54555427f97d607fc5fc427184e207fc11f8aba84e3310c14a8ac4824b036c2c782ce822f07ac08040ab80923b1470880b280df116406f85c7024900be83986a10ade30c401784eb1996034475f88851d0a0dc409881410a56072c03780ab0f7609c44cf8117124909c63dd861104e2045c164893a84e30b244d740ab93e228d44a1884102ea07aa017d07304e202ac2b78c31066600ba055c56f18620ccc3508271146a277c52189af2272159c1cd879104fe1adc19687bb062e02aa138c2771d8613946f381970a8d046e138811b151a0a4c54a411b83ee2e6c14a811a84ef15bc0a9426583d62eea0bcc265152102ee1608179017500de4b48613006d09c608d8a9083cb2a540f28a9284c70a8408542619c3237f4098404d809a2f945ff82951549096e2c680bd85c202f206dc0db04b62e6c0ff8ba484b70a4c1198b94837701cc0dd42359d2a033c3af40dd81ba09a40b08621167108562d48e211f6d036e5d08b9704262eb2011c1fd0d46042c0118467076a15b46e280db0f1a330410a81068047008c2b684670ffe36d210ecf41021507f635081fc835701940d542158a8e15b41f284f91a4a128c2cd85b28423143c7b9420784c60982100cec919ce357c09841ef954a08a45f241e585462a320b8ca8f04162a32094ccdd028e435208dcbad056a2e5a026c04d04ee06b454f404d95460aec5f1403196ae081c0268253049204a40b881e5048e0aec5fe811b17962f842e285df088a3c0c5788bf91c1e16840f78bf7178616ec018860119461bbc33286a683cb04a454e8aa1155e1ce433b8a9f155a171c2228f031c1e29fc55585a103ca2aa40f7c4930c3507962f08057040e16ec01886010dde1bdc2ec8665046905c6094826b16ae0fe40b88a9d15422aa402b85e104162a7c2228a7f0ffa00c20b8c5e5048e0aec6cd8be0825304a4551824717e104a611882771541046e5fd867717f901362f38b5704a609240268a9d1a522a7c0d680350b822a8c25b8a810bfe170c2e28aa9155a015425a8aaa80ab081c2ed80550c021be437f85951bf5013612482bb009a34a45e4404d857609dc2f382a116ae081c6948be3096e2c742ff85c302362bbc25a804c8237179c7078bed0cee2fbc2ff85c317d212dc12482a104d6046c085828512a2122c28c817082372c741a8869b17d60ab42ed8055052e180437f85951415013602686bf0d7a1bd437b803100aa306206dceaf0215032e7418270817b2e6c16d8bb0809715b406a84a3086a18a2010c02113721a841004021817a244c19f83c10e4a326401091391385008605e8913067e0f043928c99004226b44468ef30196354a010c0bd12260cfc1e0872519321c1401083af06860af4025895b071e0f2c1bc86110fe23892025c04b11923d2c088899c8043036c01089b281b702f4489833f07821c9464c86511aa6329c065c6110796256a010c397017a244c19f83c10e4a1b64010899d1916256c6628cb51bc6182c3fa40218196080402588c9017a244c19f83c10e521d04391874b000615342a78121029a18a478a83f300e60a7c15081eb0041032e100856d0096232405e8913067e0f043928c990e461d2c074811912b6370427880cb053e046c2a681291aa61944446838f03ca267406d8305044220e40f789b305fa04840a6887f0b7d07be6f78343136d079610080bd12260cfc1e087250232256c64c81291aa622341c7865106f21c140f283af06860af471241e58402046c2a6804b119203a42b680bd12260cfc1e087250232256c6e084f101960a7c26e87230e961c244d98f9d072e04844d38d9305be0532094c20109ba182c3088fe11339046e05e8913067e0f0439282010232256c26e83791932000c34b906b1339032e1bc804b119202f4489833f07821ca435b86c90e4a3264391874b0402047408d8073014e3644305863d0c82354c34b86230cea1a042a6861d07a60fcc28389c6817b0edc02588c90402075c4ad80cb017a270c1008811134d032e1db804b119208040eb895b0ad60ddc7a5899d04ce032c0f280a71986212c4d640cb8096)))) (q (q (ReplayFast.packedGroup 6 0x11605a86a30142023c00981fb01220d4c12f82171c960d6a009c0450d46059c124801307520402009c0450bd2004c014c0170bfd004e00980a1011e1a8c3d7834907460f2470b8045048a03142f4823d16ae169c30a8105014e027c3a882690c422fb40338bdd155a00a45fd4013808a092c2f480170bfe028404786a30752337412481c700260e0468f4067816a09e409540138026001c033807c820311d406e4045808a028404786a3002e025470081290b4903160508091011d0116050808f008a1a8c0808e950716093c11a80c482031a8c022814b02020a0c1a680dc820302d40fd85f502e202840478611040e0dec0804171869a0d4c0f3414b8142023c3188802808b0954050808f008a0c640a581679b7a1a8a0aac17103dd052e02285c90142023c116800b0bd901162e480a1011e052c35183a907920e1c116804506ae068422780ca829712c4351412b8256329a084c03d021104d619380a1836a028208acb23022a301a022c25504ba011476241178b32095c5df40a98ada02a2049c5cd1ad902360a5911f011a23ac15b84e51dfa07140498192811b052c0eb8987011a0a2c0aa83390c160a7c08b408d826a052c0eb8987067215042708a63070a0ed40c2808d09a63d4424185f507b602220aac14b014e3644145413582963294527881d1b6a043c1da8ee3029a0a7c09a80cb03d609ac3338c7118ce070c7b9858b09aa37041f480b2826b0ed40a582051b6a12e4259869f03863b9a058cc6f189a0a8c635409b813604d2052c0b1014904d635183491be60d94755412b99ca0782094c01719d9044e350808e8213010c09840cb802e20b2064c39f1ead02fe0b582a120dd02c605881ad05463002058cbe303e22f9a012cec3004902965f28c09059e0a4c25b8bfe813f145418e832480fb025c794406f8262032409781d30f4e019403740578b6204d467980d30f320f946e2812b09ee02fa02ac0171c010136138827e8053381437880288063048c0af40178196042400b858f16f1005e2e285c30bfa00c406585c7002e01341258b7300aa015c5ba8b6504162ddc68484b503822e0202bc685183501562e285c30b8e17240188017009a2dcc12585b516ae302c6078be5179a00d470686ef0dee353c02b8bf3096e015202bc5970b36015c619823b05f60be427d8673182101362fe80310b8e0b242fe85c50b8e00c4084801716f6139426e858d054209ac342810b029a0ac428d81d8802f04242e285c30062032c2e485c70bfa16d400b807d009a027c052809102160a845d540a591a208a203ec5b50bfa17142e185c70b92032c0188109002e08ac03e8d65180d01f601880b1045602942da85fd0b8a170c2e385c90196042400b809f0d423a8403e80910216058408982a1185502c62fe85c50b8e032c13b85c90b6a00c414c85c3172e1a14058411382161ef40d48191033d02962fe85c30b8e032c0188109013e165c0528113055a43640aa81b6822717142e181090b6a17f42e385c9019600c400b80a505e6044c22187708227032c2e385c50bfa1ea415682d51aca047c43b40a58b86171c04f80cb0bfa02943d482ad0b2215bc0bf8876814b00c42fe85970b221dc42b784430ef243640d14017814a005c62380b196ba09d479186f30e6600d4634860f07c1005e052809f0d42098c087809f002e09ac0a6911f016200844c68a630ad61f840d98a4081630084701859f130d029604f86a1021e2d740528071021601cc1508112814b043c07180b1014a27e2058c3d501620b6405d411398d2311c564827b208e2c02084c0cb0b8a042435183a9191e09a46034109806217242e181091c7e1a8a084c1090bfa13bc2e485c30b8a044c24c86a30752323c13481de822704242fe84ef006217242e385c30b8a1a8c1d484670956044c01f8c8f08ea05ea089c2f304d20bcc5ab8c1b17ba416c1a34109822600c42e485c50bfa1a8c1d484750252063426f8ce104220bcc0b381088423095c01884750b8617142fe8c8f04d2058463c8cd901220aec56a418d8062032c2e385c30b8a3a3c670833104ae0842094c0310d460ea408980cb0b8617140948ce1031a08a6616821198e61a14634412980621a8c1d4847509be15ca089c03105b61a8c1d4811309be11d467085730d4600c42e485c505820b6c08984df04ae17f42a1854b04d21d5c048822882271a8c16d80310b92170c2e285fd022613bc24c8e3f0252077e60d82a90171044e35183a9006211d42fe82db09de171c2e18ed71b821a8c01885c90b2e38fc84e82df0c62371c39f821103be08dc08942df8bfa0b6c27785c70b863b5c2e480310d4638fc84e8dc108ce0b7c34d831d0a1e08442648549194a3fea16fc5c305b61a8c2fe84ef0b8e3b5c05383a9019617d434f86230c7e1dd436c8de301690b6e06585c5180e17242fe803102510b663428b0284f711f413d89f88533308461582bb156109de14c8c4c848f09dc5f141298d46152c09482688453170c2e28c6519b208a456a417182e20aec1238b9485932e3454582bb170d0ac615882c9157a082c56342c9848e0aec62242b198a6318c1148ad28477015c11d42ad855a311c55a824718790ab615682bb04523162156cabf04162b2213fc27f189500c60658b790b92094c2e385fd055a12dc01882b10d460d4c2a542b18bfa) (q (ReplayFast.packedGroup 6 0x4ac14e81eb175901160148009024604ac022812f021a12ec029404581ee040a004cf111b92020400484b7017900266d58081001202e414e8dc9008a07ec0f7808900be01a4194851f06ba1312022c00902163724150804500da2ec415a8a9280db0204257821d1b56017c79d806c8103372416740099b920b3c0048dc9013603ba004cdc907e6002404080ba81df022402e804700be02ee44e84048173372478880b1842a0622051c4971a95026e051809b03c9028e09581e503f20ad4022409b97620aec5cd408b815203ba034c0990162022c08582a118da19d4633405d820201a202dc0b9045500960048097011605ec08283ea8013056405d817b030e0024012851f03aa0d44051402582f600240128351068100960bd81d5024e146a004c16509e6146400481c90136100401281330cb63acc02e402582f6072402d400982ca146427a817b012201c40458081037e12d404d8105096e007c0bd80090d3e22540124165895e0872012c36b1d5200947d88164830f056404b817b059d056604b80170bfe179c094817b04a62fcc5c2867f171102ee04b80bb02f604b404b8214817705ec05d413385d61882080c13303e20402099c133046206b462041339892082c62d410180d2090c1518c3c810b04045ba847716fd018e04283fb00c5021603180838bce00a2031c13302f6067c062806307fe1b32031c01702f607ec2908735008e0214031808308b104ce0bd815903f6148c0df813302ab11640aa41338b8e06f205dc0630052156c39d4063805204a403140b181620b4c0f8829318a5024e01481291105011e0bd819f018a02ec0ed8093008e084a05dc19f0126011c0bd8089039206fc0f48dcb02f61d62049c19f018a04cc0ed809302f604cc0c38dcb17b1024e099818702f607540cf80c50126076c0e9845705aa02ec342806883b7227404b802883a7147c02d4187833e0314049817b012e094c10a413382f6067c062822d1b9240a4116819f1a4e042478d80c51b92174c0bd81db065a074c0c381fb0bea10dc29085990cc604cc1a98f790ebe23ac6b283710d121e0c3968efb119108b60bd819f018a0224109c5c3113a3f542ff4047808e349a04ec615013a04ba05dc213045a08c405d422d9842082c613422b97322e8c0ff8baa842730a461581ff184501a60348c47187e08cc627406980d231641098c6680d307fc1498c60800301a40004229890e0002012c025000108767738000805f00bc000421786b20002092c1250001085612d800084230b8c000404b80960002019c033000101c6038800082af055c00040c381860002103cdeb0001006e00d8000840b371400041fd862e000206ac0d5000107a60f48000837b06f400041fb85a200020f7c27d0001039e073800083cf3a14000407b80f600020efc2f100010766148800083af212400041cd8f72000208cc1190001071e30e8000838718a400041c18e9a00020dbcd7d000106d6601800083671b5c00041a9a1d600020d1ce3d000106867a08000833f395c00041939cbe00020c8cb8f000106366f3800083130bdc000417f9a4a00020bdc53d000105d629d800082e31504000416789ce00020a5c4e1000104d626e8000825b1644000412b8b1e0002093c58d0001048e2c58000822f15bc00040c58ada000205dc1ad183d02e605c8ba104162e5a05cc231035a2e52054c09103a5015e0008057021613ac02980010152015c08584eb02bd02a6000810b09d615b40548ce71d9204c400084eb007a357431480f71d0a06f422580b88153000408584a1018a045c05d805f015202e208bc0010216015c25084eb022d0316000810b00ae128408284eb018a045e3c380b2820b3abc0004101821e2d5c5bc8b7515121fa45b240dd8002119c05480dc8173000475780b91a4a02ec08f85eb1e81037600084eb0ada210c68084a9021239da068c00109d603440988ebf0ada3b24757829b0171033e22580c5888202ee000856d1d92047c31440b9800213ac2b683010c52047c10040578002042c02b80bb09d604c46d880010216349402bc001021613ac2b685910172000408584eb0ada02a42a38449087e128c30e85c300ad02ee0008e85021502e6000810b01723a1422a80548173000408f821c816b042405940a59b220002050c4a704e611a204fcb3d017611a2047c4e50001007600e855c80fb00041c88e6280d711740354035806a381a033ccf7059901163db800080271a84000c01302ce01140d281610c4209a40008b3a8027004c24086a280271a8c02281a502ce03740b38045034a0ea403e80670712004c09a80a1011e033c74a91070312201468d8215024e07ec3b2809f025a04c404a854b04c2029204fc067008a069400980a1011e027c2d285ad088e0254091854b050a422204fc4b5039901f609a8045034a06741368b4280cf0284047807d04ae173c033407d80ce028404780130c62173c2cc801509c61664009826480cf07ec05c8067016a0284047807d040e029c0ba8045034a004c0f582a10a96302203ec0b90b32019c05a8e4b040e085c42f40678d46004c050808f1d2a095c2cc8c13075211d40f584e3002a1a6c5e08675100e306a022c6a3008a02840478e950216368c0508045011e3a5408582830c4209a408b40458d4607f435180450142023c7598367055d) (ReplayFast.packedGroup 6 0x18c01c808b02c20b2c08582d7011e018c01882e9173a2d8454b802d00cd01060188197011e018c09780f30056005c01c83f100d204c407280fd0bf6347c028805300da0884031808f010900ae0478063025e03f40798131003201a401c8031032e010401580491a3e34142cb8199016a0fc2024c08f025e03cc0988069007201241a18f2d044e0392024c031011e00e40348131025e03cc02080fd00da01242cc82890c0a0c3c12f402b811e04bc07e8131007200c40cb9073001a067424b821b033604f403c831506360c84185806500560bfa031c09500610066018808f02ea0062020c03104b20104031804880db00e4018800d02c200ac0454069807200c40cb808f022e064c0c681530b3200aa01cc0d10062023c0068205017a07040348039032e031410080c1027a013a034c0cf006101963028ddc80c73dfc0724057841208ea028c08f16f100e6034803180c60194043800d007202ec102812300ae0144018406580c600e40918057011e03cc23780510989018e02b808f025e00e40068063018a05ca031c057011e04bc25f80310071015e031803900ae015401840638136015e04780db00ae023c13040578072003402b40598072028c0a680f102520134167404f80da2a22026c0070a8d00f6003812c806b05fc21a81cc80370a840dd4015800e0412006c007011e04b40628091001a02242e980390c2a037c78d80c31df201dc00a400d800e02440478039013a04bc30a800d015200fc00d815100ca06dc42a401b800e00e430a800d0152006c0a0808f012201bc053801300fe00d430581d70abe0a3434887930d7207844c34035800e0034054808f012200e4037861503f600d410280aa806b006c003808f012200e4006806f0152185401f812f0026034c310828d10aa12fc01e401b800e00e4047801983de07ec412400d800e02440478039013a04bc06186150026003400c8061006a0db40cf8157008e060400d80630fda157c07c810906ae1884026884f01da2b545e38c7918ae2f4c5a0804f0b820b1a026c621000e030c19680390c2a029c026888d0afa035a026c00701860cb401c8615014e00842be8037177d00d60478007018600e430a8091014e004c1a8824f03ce04b40c682c30c420a342af82191a5201ec50c824d16ae00d45f6403d811e301c2828c1c800f05c400380550106071c366803d008b04ac0404007825605c401e817b0016046c00387aa807b071401e4025812e01141f98025007a0414004805f0bd61de4319804507e60094048826b029901160228129012200f429380f10299011601e8105015a049201ec091002601c4095817102f636d404f80ef008a00f418081431c26070c0e3804d00b20a9c6d4409f825605c40bd8055088604a4050829d013d03be0b8812502e205ec0488db500be17ac07a829d01dd03d60b88123025606846a082050066360a077c1cf02e205ec0958b8b08860ca433e8bac81030204041811a81c3119c15f40dd9bfa0b3a06bc65712f1031e44e8b1b0b31030e0fe8038805f00bc0a640bd827243346b5803f02fd02ee27a8546816f14440cd407981ca436c6954049811e0a1c015808900f20122059c0b71171019e2e080670739009e1cd802680bb05ec04480b300b902e608a8aac81670fcc01240ab81c600fc04e80e48017002c05540b18136070c0e3800b175a05e468740818102091a04fc17b029a071407a409b80aa071a026c05908ce031425480c3018e035c6c1400b813608fc0fb8ba4800f031402683091cee027c0058007057102ae5d0817917590286233849b038d027e2468dc881372a541198a8e810303ec0ff8295151d01de047834b1d71015e06e854680a3017c25d85ea805702545448171011e00ac1ab8051011e04bc0b081630272045c0c980aa80a300ac0b88057011e2ca40d88b73049e057a015cb7f16ae16ec015808f025e043c0bb84bf16ee014403b86bf19fe1bd46a68613058a057c2248b7480db2d0c0d38b2880d305c402b405b818a04d4747404d814a081402183ef0b36165c3b584f8808b112c6fe40398072023c0f38260807302c4047808300b500c609580310136005c0ad4031825600c401c80db0256098201cc12b007204241f64039806204ac01c818316f100e601c8129010200c40958045021600240268bc1023e0944129814705e6028404f867916810116048812b04c2002403640318246384401c804501e603dc091812b00123cec0d580690016020407280310261020609190a703d901a609180f7031500e607b8123025600e42ad81390572130201cc04501e6048c095800900d200e40e5800f1c2202e40af40699a7203cc07b8131001a00fc00f80e5029e38442a380b302522052022c0f301ee048c095800900d2007c04080451a7204e4708806c817304a46a44045801204ac07b808100d20114079801f024602e405d85d302e61304059855b1a6a04fc110824f06d233840ca40bb8502151a05cc00902560204034812303a20fac05c8f37019602cc7088f3b0d3d02e6127809b8256002400a4081823e0a3c128815e80d3002c267404581ee03cc091812b0012007c09e8e11008a01a41f6806d852e091a034c12b01c202ca022c11f051e09442e980da8013372402280090256227401480da80a7375440c80b2808b227402280290012))) (q (ReplayFast.packedGroup 6 0x3a7c1078211169e2e141fe86d10cf206e45a3400f8436003c1fe81c2804b006427d803f03e60094016807d00d900b6698816d0053068c0738621109e2d3a012c0190296004c27d803f03e6009410d8cb300c2022a012cd3102da2d2403c8a628033045c00c400d8012001408b800d0033077c017400d8af2001401f810b001a41b4074807b034218c4497400d800a00fc00989408013001401f8009005a042a004c0b1000a00fc0f982a100e6009c0418055038e002427d816d002a00343bd805900a62d2200aca9102562a4a004c2a1004e02c400a800900e61bf402b816b073e02fc03d86e6802b020c0388ba0801300a42f48b6702562da2002c005002a002404f8d310026261a004c1d9002a001405881a5004a01cc1508033001200dc00c802700aa19544b7807b00fe1b1464880c912fd009e0f58bb10256002a00cc1eb0c620ecc03780cb00322a52012c1350136002a00ac0051206004c4c3839b002a20cc4c6400b83d602c45d64005800a0774013800b004a0134082800a804b041423380c5000e00942868068804b03140598049028605fa005c01300160e6c04c8024804f00140a581dd004e01dc0628467006202b4025805b038606841f184391a5216c469f80ab015e1a0405a40319bb2009e0ec809f006a052c00980a5070a0774013803114c601e4572403586561664062817f00ca10d40824025810227e2005c08914c5001600580050112010a00dcb7b02562de2002c01b000a027a00dc01b00ea00d431883b3004a03a468a402587363d6c0fa854d02d202c41bb902b0e4a1ca436c86c903c601fc0a08073004a042a01ac01b00ea00d40228169007201ec0f58b1500aa04a4066802880730e6c01c4045873607d403d80398132287a01ac39b03e603a40fa816901220fac01a810b011a0a840398045152500d604883eb000e024c02e84b701ba01aa00dc00503b2027a005c013007204d40f98015020a011c01a80550016070c00d813503d602ba005c08d097e002a01ac10508ce04d40e381a1010a024401a40478c62371c0e381a10bde144c3f3403988ce04d406281f30072001c04e8095008e013c78a806700921a6c0544095813e001404a409d81b20f940bf40958af206cc64880951cca28647788a4e807307740ec809f0af2001401c8941036604441204005841a001204dc0830135006e04e801a8077183c234401b807605fa008c01b0021003600680a2816b02e4008404b801a012a059c00d078502c614f8010815f06bc008407380e60042056c00d01a902ae21e8010815300343fd40a185de004204fc00d0299027600682f481333f4400840959f5a0042048c00d2159023e7bc8010811b00347fa408ba0320042044ce030021021e2db8010810b003424e40819e96004203fc11d002101ee075801080f3134c0084077801a038a036c06d032101c60958ba2806700245d7812b176500b6000802d02090046008800d0225004600688eb001a00cc008810b11e239fc89c4011801a004465280711a0e221a038c071001a004465288e880e3003419a803311e201c42b482dc80e300340088ca5076e01c401988f1116e0e5c3078076802300341db8071006623c4008859f11610046006803311e210c44698569002244e43ca872d226234bc03c807b08061f8477888dc80f7003401988f122721e543968d2f117e1f8446a40798222003413788d680ef003401988f10ace08ba008c00d00660edc03880a711e2004403b8555001a0edc03888b1194a01e2008c00d00660edc03880e300f60e34817801100fe0af41a2901b044501fe006807f07360edc0388079916e0cd403c407f801a0e6c01980a70aaa23c203dc00d0066029c478807b07361554006807b07360edc03888b5067601e203dc00d014e0edc0388077001a0edc038803311e201e419d8831116901e60068379006623c415283bc80ef003401980a711e20e643078b51028a22c2037c26704720aaa019c105001a01dc4798033000e01bc4578d31004101de0198175005900ce006846b0002001c03788af1176236419f8399036900b6006804d026a119c00380c5040a143476880331fea00b2037c013001a23aa036c00d08d901a609a80b080cf03142394065826a21b2031c13d016d017e009808c804b009410b4053800e20ea028c1670949013e0a58644809304d46eb40438026298a020c6471c2900fe006801300e100ee006805f1ff900e60b081490c42213c59c4031801a02bc05988f08033003400c402d826a05d4058402b8b52166c003813d08ce04d42618061016e041c1f282071e3e05fa00fc00d11d225fc7018a58803300ec04c40178086087a006c02b011e018c09780fd0262006403480390062065c839800d002e007c0ce84970436066c09e8079075e04ec19080650c42154c0c7401f806200ac2fd8017011e018c098812f00d200e4006801f075e00b404582c302c2118c25f82bd0b262c6a016c3af002e023c0348039006210fc224805300da0d0c704869b18fe057200fc08f00c604c400680390216007c01f804e803f023c031812f01fa00c40cb802b0bf6347c00b8131014e03cc00c801300d2003401c810b20e6007c07283f104ea010421f84bf025a022c2af814102c204dc73d8221065a00b472980c7072a00845348a651b9e2642016c00d00d2) (q (ReplayFast.packedGroup 4 0x2402f898d10962902006c001194a000a003c0070001002e01f80008013031409a803d0003000c0008022800b001404b878d1b6a0c4c7b284bf02fa055400b808e800b002c09480551eca000e00280208003004c002802100060004008859901fe2dfa001c011001225a4007833f07821c943948c990d6e000c3088d530c821a0400d4003801200444b48079001e0cfc1e0872519321c8c3a58015034a184400185d11aa626342a6854f12f219440ab809f024225fc2358343001a25bc10182f2802b00244c380b100e60a8419f8027002a094c5b9401180320cfc00e801f0fde004200fc6d31bd9007600e80c5013a16aa00ec0090452006419f82b3131900660048229130d003e0048986801b02f410240098012003419f83c102321c92004c00d067e0f0439286d919320ddc2b58cb50d2e0504006833f07821c9436c800903ba00ec190856b1bc6088400f80a7072e0892006c08914c60024006809f0a663bcc51980c504420444527833702de199c36d8e9b028219440708dbe801b055c150809b004d002604089ef070a0cfc1e087250db2021c040811913f100160f98005022e00fc004800d003205b469880250352003c014820500c635a41fe802a801f00fc30f811708ce01440b6853309f607cc0a0800f040a007427881390082) (ReplayFast.packedGroup 2 0xa000c88f8000800b000c0038001076a1e3400486630009002600680030002002c0048d03076a1c0c0c2400b800e0004001878d076a001634f84b900090026001878d01d236d40b4800f00160284004400f8006017c000400b801a002c4bf83f712f1002600080030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22028 : (runProg 6 (evenMask 217) (s22028,get4 s22028 0) p22028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h42 h56 h60 h62 h64 h80 h84 h88 h103 h106 h120 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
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
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u128 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u88 88)
  have good : Claims4 f s22028 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4163 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R (R Z5489 u42 42) u106 106),(R (R (R Z772 u77 77) u80 80) u111 111),(R (R (R Z772 u77 77) u80 80) u111 111)⟩,⟨(R u103 Z1808 103),(R (R Z7661 u24 24) u88 88),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2682 49)⟩,⟨⟨(R u84 Z175 84),(R (R Z4564 u42 42) u106 106),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1119 u24 24),(R (R Z6736 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1946,(R u60 Z3066 60)⟩,⟨⟨(R u103 Z341 103),Z4911,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1380,Z7009,Z1380,Z1380⟩,Z2199,Z3524⟩,⟨⟨Z542,Z5133,Z542,Z542⟩,⟨(R u29 Z1508 29),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R Z2457 u16 16),Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4226 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z920 84),Z5553,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1831,Z7689,Z1831,Z1831⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨(R u65 Z227 65),Z4734,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1186,(R (R Z6820 u24 24) u88 88),Z1186,Z1186⟩,Z1969,(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨Z383,Z4957,Z383,Z383⟩,⟨Z1407,(R (R Z7112 u24 24) u88 88),Z1407,Z1407⟩,(R Z2236 u111 111),Z3613⟩,⟨⟨Z563,Z5223,Z563,Z563⟩,⟨(R u29 Z1567 29),(R (R Z7453 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2511 113),Z3984⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4346,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z988,(R (R Z5618 u42 42) u106 106),Z988,Z988⟩,⟨Z1853,Z7735,Z1853,Z1853⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩,⟨⟨Z277,Z4771,Z277,Z277⟩,⟨(R u93 Z1287 93),Z6849,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R (R u103 Z2024 103) u111 111),Z3357⟩,⟨⟨Z459,(R (R Z5005 u42 42) u106 106),Z459,Z459⟩,⟨Z1440,Z7284,Z1440,Z1440⟩,Z2286,Z3656⟩,⟨⟨Z594,Z5272,Z594,Z594⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7481 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u49 Z2532 49),Z4066⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4441 u42 42) u106 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1042,Z5712,Z1042,Z1042⟩,⟨Z1870,Z7776,Z1870,Z1870⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨Z296,(R (R Z4831 u42 42) u106 106),Z296,Z296⟩,⟨Z1335,(R (R Z6936 u16 16) u80 80),Z1335,Z1335⟩,(R u103 Z2061 103),Z3458⟩,⟨⟨(R Z508 u106 106),Z5089,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z7406 u16 16) u80 80),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u45 Z2331 45),Z3761⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5438,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R Z1737 u42 42),(R (R Z7643 u24 24) u88 88),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u49 Z2591 49),Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4170,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5512,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,(R (R Z7667 u24 24) u88 88),Z1819,Z1819⟩,(R Z2731 u125 125)⟩,⟨⟨Z180,(R (R Z4595 u42 42) u106 106),Z180,Z180⟩,⟨Z1141,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1141,Z1141⟩,Z1950,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u103 Z345 103),Z4923,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1385,(R (R Z7068 u16 16) u80 80),Z1385,Z1385⟩,Z2211,Z3536⟩,⟨⟨Z547,(R (R Z5150 u42 42) u106 106),Z547,Z547⟩,⟨(R u93 Z1528 93),(R (R Z7435 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2461 u16 16) u64 64),Z3873⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4232,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z925 84),Z5587,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1835,Z7698,Z1835,Z1835⟩,(R u127 (R u103 Z2827 103) 127)⟩,⟨⟨Z249,Z4739,Z249,Z249⟩,⟨(R Z1195 u88 88),(R (R Z6824 u24 24) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z1974,Z3321⟩,⟨⟨(R Z401 u80 80),Z4967,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1411,(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),Z1411,Z1411⟩,(R Z2241 u111 111),Z3617⟩,⟨⟨Z569,Z5229,Z569,Z569⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z7459 u16 16) u80 80),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2515 113),Z4006⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4378,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1024 84),(R (R Z5633 u42 42) u106 106),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1858,Z7742,Z1858,Z1858⟩,(R u113 Z2933 113)⟩,⟨⟨Z284,(R (R Z4777 u42 42) u106 106),Z284,Z284⟩,⟨Z1304,Z6856,Z1304,Z1304⟩,(R (R u103 Z2029 103) u111 111),Z3395⟩,⟨⟨Z471,(R (R Z5014 u42 42) u106 106),Z471,Z471⟩,⟨Z1445,(R (R Z7299 u16 16) u80 80),Z1445,Z1445⟩,(R Z2293 u124 124),Z3677⟩,⟨⟨Z605,(R (R Z5293 u42 42) u106 106),Z605,Z605⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7568 u24 24) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2552 113),Z4078⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4446,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1076 93),Z5738,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z7798,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u127 Z3037 127)⟩,⟨⟨Z300,(R (R Z4842 u42 42) u106 106),Z300,Z300⟩,⟨Z1347,(R (R Z6941 u16 16) u80 80),Z1347,Z1347⟩,Z2069,Z3464⟩,⟨⟨Z512,(R (R Z5095 u42 42) u106 106),Z512,Z512⟩,⟨(R u93 Z1489 93),(R (R Z7416 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2338 45),Z3765⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5449,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R Z1759 u106 106),(R (R Z7647 u24 24) u88 88),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u113 Z2605 113),Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4202,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5523,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1823,(R (R Z7671 u24 24) u88 88),Z1823,Z1823⟩,(R u62 (R u56 Z2749 56) 62)⟩,⟨⟨(R u84 Z184 84),Z4604,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1145 u88 88),(R (R Z6785 u16 16) u80 80),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z1960,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z354,Z4928,Z354,Z354⟩,⟨Z1394,(R (R Z7073 u16 16) u80 80),Z1394,Z1394⟩,Z2219,Z3572⟩,⟨⟨Z554,(R (R Z5172 u42 42) u106 106),Z554,Z554⟩,⟨(R u93 Z1534 93),(R (R Z7439 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R (R Z2483 u80 80) u111 111),Z3877⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4322,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z953,Z5599,Z953,Z953⟩,⟨Z1839,Z7715,Z1839,Z1839⟩,(R u127 (R u103 Z2833 103) 127)⟩,⟨⟨Z262,Z4751,Z262,Z262⟩,⟨(R Z1199 u88 88),Z6831,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u103 Z2006 103),Z3328⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4973,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u60 Z1417 60),(R (R Z7194 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u60 Z2250 60),Z3633⟩,⟨⟨Z579,Z5242,Z579,Z579⟩,⟨(R u93 Z1593 93),(R (R Z7468 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2519 113),(R (R Z4021 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4388,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1031 84),Z5658,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1862,Z7749,Z1862,Z1862⟩,Z2946⟩,⟨⟨Z288,Z4804,Z288,Z288⟩,⟨Z1315,Z6863,Z1315,Z1315⟩,Z2045,Z3432⟩,⟨⟨Z488,(R (R Z5036 u42 42) u106 106),Z488,Z488⟩,⟨(R u84 Z1453 84),(R (R Z7305 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u45 Z2299 45),Z3733⟩,⟨⟨(R Z612 u80 80),(R (R Z5424 u42 42) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7575 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2557 113),(R (R Z4094 u42 42) u106 106)⟩⟩,⟨⟨⟨Z146,(R (R Z4487 u42 42) u106 106),Z146,Z146⟩,⟨(R u93 Z1088 93),(R (R Z5769 u42 42) u106 106),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),Z7806,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u127 Z3044 127)⟩,⟨⟨Z329,(R (R Z4869 u42 42) u106 106),Z329,Z329⟩,⟨Z1356,(R (R Z6973 u24 24) u88 88),Z1356,Z1356⟩,Z2083,Z3489⟩,⟨⟨Z524,Z5109,Z524,Z524⟩,⟨Z1500,(R (R Z7421 u16 16) u80 80),Z1500,Z1500⟩,(R u109 Z2364 109),Z3823⟩,⟨⟨(R Z722 u77 77),Z5458,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R Z1763 u106 106),(R (R Z7652 u24 24) u88 88),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u113 Z2616 113),Z4147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4216,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z900,(R (R Z5535 u42 42) u106 106),Z900,Z900⟩,⟨Z1827,(R (R Z7678 u24 24) u88 88),Z1827,Z1827⟩,Z2779⟩,⟨⟨Z189,(R (R Z4654 u42 42) u106 106),Z189,Z189⟩,⟨(R Z1169 u24 24),(R (R Z6789 u16 16) u80 80),(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z1965,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4952,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1402,(R (R Z7079 u16 16) u80 80),Z1402,Z1402⟩,Z2229,Z3579⟩,⟨⟨Z559,Z5212,Z559,Z559⟩,⟨(R u29 Z1555 29),(R (R Z7446 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2507 113),Z3976⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4336,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z968 84),Z5608,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1848,Z7724,Z1848,Z1848⟩,(R u56 Z2852 56)⟩,⟨⟨Z269,Z4757,Z269,Z269⟩,⟨(R u29 Z1260 29),Z6842,(R u29 Z1260 29),(R u29 Z1260 29)⟩,(R u103 Z2013 103),Z3337⟩,⟨⟨(R u65 Z441 65),(R (R Z4984 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1425,(R (R Z7199 u16 16) u80 80),Z1425,Z1425⟩,(R u60 Z2262 60),Z3644⟩,⟨⟨(R Z588 u16 16),(R (R Z5261 u42 42) u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7472 u16 16) u80 80),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u49 Z2527 49),Z4028⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4400,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5673 u42 42) u106 106),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1866,Z7769,Z1866,Z1866⟩,(R u60 Z2961 60)⟩,⟨⟨Z292,(R (R Z4819 u42 42) u106 106),Z292,Z292⟩,⟨Z1322,(R (R Z6932 u16 16) u80 80),Z1322,Z1322⟩,(R u56 Z2050 56),Z3452⟩,⟨⟨Z499,Z5060,Z499,Z499⟩,⟨(R u29 Z1469 29),(R (R Z7400 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2315 109),Z3756⟩,⟨⟨(R Z616 u80 80),Z5432,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7637 u24 24) u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2587 49),Z4122⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4534,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1102,Z5802,Z1102,Z1102⟩,⟨Z1937,Z7824,Z1937,Z1937⟩,(R u60 Z3056 60)⟩,⟨⟨Z334,Z4906,Z334,Z334⟩,⟨Z1360,Z6982,Z1360,Z1360⟩,(R Z2133 u106 106),Z3500⟩,⟨⟨Z531,(R (R Z5120 u42 42) u106 106),Z531,Z531⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u45 Z2395 45),Z3830⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5474 u42 42) u106 106),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R Z1791 u39 39),(R (R Z7656 u24 24) u88 88),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u60 (R u56 Z2645 56) 60),Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4164 u42 42) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),Z5494,(R (R (R Z773 u77 77) u80 80) u111 111),(R (R (R Z773 u77 77) u80 80) u111 111)⟩,⟨(R u103 Z1809 103),(R (R Z7662 u24 24) u88 88),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u113 Z2708 113)⟩,⟨⟨Z176,Z4567,Z176,Z176⟩,⟨Z1127,(R (R Z6749 u16 16) u80 80),Z1127,Z1127⟩,Z1947,(R u60 Z3067 60)⟩,⟨⟨(R u103 Z342 103),(R (R Z4914 u42 42) u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1382,Z7013,Z1382,Z1382⟩,Z2203,Z3527⟩,⟨⟨Z543,Z5138,Z543,Z543⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R (R Z2458 u16 16) u64 64),Z3864⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4227 u42 42) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z921 84),(R (R Z5566 u42 42) u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1832,Z7690,Z1832,Z1832⟩,Z2787⟩,⟨⟨(R u65 Z232 65),Z4736,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1187,(R (R Z6821 u24 24) u88 88),Z1187,Z1187⟩,Z1971,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z386,(R (R Z4959 u42 42) u106 106),Z386,Z386⟩,⟨Z1408,(R (R Z7115 u24 24) u88 88),Z1408,Z1408⟩,(R Z2237 u111 111),Z3614⟩,⟨⟨Z564,Z5225,Z564,Z564⟩,⟨(R u93 Z1580 93),(R (R Z7454 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2512 113),Z3990⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4370,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),Z5619,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1854,Z7736,Z1854,Z1854⟩,(R u49 Z2913 49)⟩,⟨⟨Z281,Z4772,Z281,Z281⟩,⟨(R u93 Z1292 93),Z6850,(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R u103 Z2025 103) u111 111),Z3372⟩,⟨⟨Z460,Z5006,Z460,Z460⟩,⟨(R u84 Z1441 84),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R (R Z2289 u106 106) u124 124),Z3665⟩,⟨⟨Z599,(R (R Z5278 u42 42) u106 106),Z599,Z599⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7503 u24 24) u88 88),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2549 113),Z4068⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4442 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1044 29),(R (R Z5718 u42 42) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,Z7779,Z1871,Z1871⟩,Z2999⟩,⟨⟨Z297,Z4833,Z297,Z297⟩,⟨Z1341,(R (R Z6937 u16 16) u80 80),Z1341,Z1341⟩,(R u103 Z2063 103),Z3460⟩,⟨⟨(R Z509 u106 106),Z5090,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1484 93),(R (R Z7408 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u62 (R u45 Z2332 45) 62),Z3762⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5444,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1750,(R (R Z7644 u24 24) u88 88),Z1750,Z1750⟩,(R u113 Z2602 113),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4171,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5514 u42 42) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1820,(R (R Z7668 u24 24) u88 88),Z1820,Z1820⟩,Z2734⟩,⟨⟨(R u84 Z181 84),(R (R Z4596 u42 42) u106 106),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1142 u88 88),(R (R Z6782 u16 16) u80 80),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z1954,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u103 Z346 103),Z4924,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1388,(R (R Z7069 u16 16) u80 80),Z1388,Z1388⟩,Z2212,Z3559⟩,⟨⟨Z548,Z5151,Z548,Z548⟩,⟨(R u93 Z1529 93),(R (R Z7436 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u128 Z2473 128),Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4314,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,Z5588,Z927,Z927⟩,⟨Z1836,Z7705,Z1836,Z1836⟩,(R u103 Z2829 103)⟩,⟨⟨Z255,Z4741,Z255,Z255⟩,⟨(R Z1196 u88 88),(R (R Z6825 u24 24) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z1975,Z3323⟩,⟨⟨(R Z402 u88 88),Z4969,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1412,(R (R Z7191 u16 16) u80 80),Z1412,Z1412⟩,Z2242,Z3618⟩,⟨⟨Z573,Z5237,Z573,Z573⟩,⟨(R u93 Z1590 93),(R (R Z7461 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2516 113),Z4011⟩⟩,⟨⟨⟨Z87,Z4384,Z87,Z87⟩,⟨(R u84 Z1025 84),Z5638,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1859,Z7743,Z1859,Z1859⟩,(R u113 Z2934 113)⟩,⟨⟨Z285,Z4799,Z285,Z285⟩,⟨Z1307,Z6857,Z1307,Z1307⟩,Z2030,Z3417⟩,⟨⟨(R Z481 u42 42),Z5015,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u84 Z1447 84),(R (R Z7300 u16 16) u80 80),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R (R Z2294 u106 106) u124 124),Z3716⟩,⟨⟨Z606,Z5298,Z606,Z606⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7569 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2553 113),Z4081⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4470,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1077 93),(R (R Z5754 u42 42) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z7800,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u127 Z3038 127)⟩,⟨⟨Z308,(R (R Z4852 u42 42) u106 106),Z308,Z308⟩,⟨Z1352,(R (R Z6943 u16 16) u80 80),Z1352,Z1352⟩,Z2071,Z3465⟩,⟨⟨Z518,Z5096,Z518,Z518⟩,⟨(R u93 Z1490 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u62 (R u45 Z2339 45) 62),Z3773⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5454,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R Z1760 u106 106),(R (R Z7648 u24 24) u88 88),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u113 Z2613 113),Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4206,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5525 u42 42) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,(R (R Z7673 u24 24) u88 88),Z1824,Z1824⟩,(R u56 Z2750 56)⟩,⟨⟨Z185,(R (R Z4650 u42 42) u106 106),Z185,Z185⟩,⟨Z1146,(R (R Z6786 u16 16) u80 80),Z1146,Z1146⟩,Z1962,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z357,(R (R Z4930 u42 42) u106 106),Z357,Z357⟩,⟨Z1396,(R (R Z7075 u16 16) u80 80),Z1396,Z1396⟩,Z2223,Z3574⟩,⟨⟨Z555,(R (R Z5173 u42 42) u106 106),Z555,Z555⟩,⟨(R Z1552 u126 126),(R (R Z7441 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,(R u49 Z2493 49),Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4326,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z959 u20 20),(R (R Z5601 u42 42) u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1843,Z7716,Z1843,Z1843⟩,(R u56 Z2841 56)⟩,⟨⟨Z263,Z4754,Z263,Z263⟩,⟨Z1200,Z6839,Z1200,Z1200⟩,(R u103 Z2007 103),Z3331⟩,⟨⟨(R u1 Z408 1),Z4979,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1419,(R (R Z7195 u16 16) u80 80),Z1419,Z1419⟩,(R u60 Z2252 60),Z3639⟩,⟨⟨Z580,(R (R Z5251 u42 42) u106 106),Z580,Z580⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z7469 u16 16) u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2521 113),(R (R Z4023 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4393 u42 42) u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1035 84),Z5663,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1863,Z7751,Z1863,Z1863⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z289,(R (R Z4806 u42 42) u106 106),Z289,Z289⟩,⟨Z1316,Z6866,Z1316,Z1316⟩,(R u56 Z2046 56),Z3434⟩,⟨⟨Z491,(R (R Z5037 u42 42) u106 106),Z491,Z491⟩,⟨(R u84 Z1456 84),Z7345,(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u45 Z2303 45),Z3735⟩,⟨⟨(R Z613 u80 80),Z5425,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7624,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2558 113),(R (R Z4095 u42 42) u106 106)⟩⟩,⟨⟨⟨Z159,Z4518,Z159,Z159⟩,⟨Z1091,Z5774,Z1091,Z1091⟩,⟨Z1924,Z7809,Z1924,Z1924⟩,(R Z3049 u124 124)⟩,⟨⟨(R u103 Z330 103),(R (R Z4883 u42 42) u106 106),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1357,(R (R Z6974 u24 24) u88 88),Z1357,Z1357⟩,(R u109 Z2121 109),Z3495⟩,⟨⟨Z525,Z5115,Z525,Z525⟩,⟨(R u29 Z1501 29),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R (R Z2381 u106 106) u126 126),Z3826⟩,⟨⟨Z724,Z5464,Z724,Z724⟩,⟨Z1765,(R (R Z7653 u24 24) u88 88),Z1765,Z1765⟩,(R u113 Z2617 113),Z4148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4218,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z906 u20 20),Z5537,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1828,(R (R Z7679 u24 24) u88 88),Z1828,Z1828⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R u1 Z195 1),(R (R Z4655 u42 42) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1171 u24 24),(R (R Z6790 u16 16) u80 80),(R Z1171 u24 24),(R Z1171 u24 24)⟩,Z1966,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4953,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1403,(R (R Z7080 u16 16) u80 80),Z1403,Z1403⟩,Z2230,Z3589⟩,⟨⟨Z560,Z5213,Z560,Z560⟩,⟨(R u29 Z1556 29),(R (R Z7447 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2508 113),Z3979⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4342 u42 42) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z969 84),(R (R Z5610 u42 42) u106 106),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1849,Z7730,Z1849,Z1849⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩,⟨⟨Z270,(R (R Z4761 u42 42) u106 106),Z270,Z270⟩,⟨Z1278,Z6843,Z1278,Z1278⟩,(R u103 Z2015 103),Z3339⟩,⟨⟨(R u65 Z446 65),Z4985,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1426 60),(R (R Z7235 u24 24) u88 88),(R u60 Z1426 60),(R u60 Z1426 60)⟩,Z2273,Z3649⟩,⟨⟨(R Z590 u16 16),Z5263,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z7474 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2529 49),Z4052⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4422,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z1039 84),Z5675,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1867,Z7770,Z1867,Z1867⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z293,Z4821,Z293,Z293⟩,⟨Z1327,(R (R Z6933 u16 16) u80 80),Z1327,Z1327⟩,(R u103 Z2057 103),Z3454⟩,⟨⟨Z502,(R (R Z5066 u42 42) u106 106),Z502,Z502⟩,⟨(R u29 Z1470 29),(R (R Z7401 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2322 109),Z3758⟩,⟨⟨(R Z617 u80 80),Z5434,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1712,(R (R Z7638 u24 24) u88 88),Z1712,Z1712⟩,(R u49 Z2588 49),Z4123⟩⟩,⟨⟨⟨Z172,Z4536,Z172,Z172⟩,⟨Z1114,(R (R Z5838 u42 42) u106 106),Z1114,Z1114⟩,⟨Z1940,Z7830,Z1940,Z1940⟩,(R u60 Z3060 60)⟩,⟨⟨(R u103 Z335 103),Z4907,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1369,Z6984,Z1369,Z1369⟩,Z2189,Z3501⟩,⟨⟨Z534,Z5128,Z534,Z534⟩,⟨(R u29 Z1505 29),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2435,Z3854⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5475,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u103 Z1796 103),(R (R Z7657 u24 24) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u84 Z2664 84),Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4167,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),Z5509,(R (R (R Z774 u77 77) u80 80) u111 111),(R (R (R Z774 u77 77) u80 80) u111 111)⟩,⟨Z1815,(R (R Z7663 u24 24) u88 88),Z1815,Z1815⟩,(R u113 Z2714 113)⟩,⟨⟨(R u84 Z177 84),Z4568,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1131,(R (R Z6764 u16 16) u80 80),Z1131,Z1131⟩,Z1948,(R u60 Z3068 60)⟩,⟨⟨Z343,Z4915,Z343,Z343⟩,⟨Z1383,Z7017,Z1383,Z1383⟩,Z2209,Z3528⟩,⟨⟨Z544,Z5139,Z544,Z544⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R (R Z2459 u16 16) u64 64),Z3866⟩⟩,⟨⟨⟨Z35,(R (R Z4228 u42 42) u106 106),Z35,Z35⟩,⟨(R u84 Z922 84),(R (R Z5567 u42 42) u106 106),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1833,Z7692,Z1833,Z1833⟩,(R u56 Z2794 56)⟩,⟨⟨(R Z244 u77 77),Z4737,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1190,(R (R Z6822 u24 24) u88 88),Z1190,Z1190⟩,Z1972,Z3317⟩,⟨⟨Z392,Z4960,Z392,Z392⟩,⟨Z1409,(R (R Z7173 u16 16) u80 80),Z1409,Z1409⟩,(R Z2238 u111 111),Z3615⟩,⟨⟨Z565,Z5226,Z565,Z565⟩,⟨(R u93 Z1581 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2513 113),Z3991⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4374,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1019 84),Z5620,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1856,Z7738,Z1856,Z1856⟩,(R u113 Z2921 113)⟩,⟨⟨Z282,Z4774,Z282,Z282⟩,⟨(R u93 Z1293 93),Z6851,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R (R u103 Z2027 103) u111 111),Z3392⟩,⟨⟨Z465,Z5007,Z465,Z465⟩,⟨Z1442,(R (R Z7296 u16 16) u80 80),Z1442,Z1442⟩,(R (R Z2291 u106 106) u124 124),Z3672⟩,⟨⟨Z600,Z5279,Z600,Z600⟩,⟨(R u128 Z1639 128),(R (R Z7509 u24 24) u88 88),(R u128 Z1639 128),(R u128 Z1639 128)⟩,(R u113 Z2550 113),Z4069⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4443 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1065,(R (R Z5732 u42 42) u106 106),Z1065,Z1065⟩,⟨(R Z1894 u39 39),Z7788,(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u60 Z3003 60)⟩,⟨⟨Z298,Z4839,Z298,Z298⟩,⟨Z1344,(R (R Z6938 u16 16) u80 80),Z1344,Z1344⟩,(R u103 Z2065 103),Z3462⟩,⟨⟨(R Z510 u106 106),Z5091,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1485 93),(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2333 45),Z3763⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5445,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1751,(R (R Z7645 u24 24) u88 88),Z1751,Z1751⟩,(R u113 Z2603 113),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4194,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5515,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,(R (R Z7669 u24 24) u88 88),Z1821,Z1821⟩,(R u62 (R u56 Z2736 56) 62)⟩,⟨⟨Z182,Z4599,Z182,Z182⟩,⟨(R Z1143 u88 88),(R (R Z6783 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z1956,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨Z347,Z4925,Z347,Z347⟩,⟨Z1389,(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),Z1389,Z1389⟩,Z2217,Z3564⟩,⟨⟨Z550,(R (R Z5158 u42 42) u106 106),Z550,Z550⟩,⟨(R u93 Z1531 93),(R (R Z7437 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u128 Z2475 128),Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4315,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z934,(R (R Z5591 u42 42) u106 106),Z934,Z934⟩,⟨Z1837,Z7707,Z1837,Z1837⟩,(R u127 (R u103 Z2830 103) 127)⟩,⟨⟨Z259,Z4742,Z259,Z259⟩,⟨(R Z1197 u88 88),(R (R Z6826 u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z1976,Z3325⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4970,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1413,(R (R Z7192 u16 16) u80 80),Z1413,Z1413⟩,(R u60 Z2248 60),Z3619⟩,⟨⟨Z574,(R (R Z5240 u42 42) u106 106),Z574,Z574⟩,⟨(R u93 Z1591 93),(R (R Z7462 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2517 113),Z4015⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4386,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1029 84),Z5653,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1860,Z7745,Z1860,Z1860⟩,(R u113 Z2939 113)⟩,⟨⟨Z286,Z4800,Z286,Z286⟩,⟨Z1309,Z6858,Z1309,Z1309⟩,(R u56 Z2042 56),Z3418⟩,⟨⟨(R Z483 u42 42),(R (R Z5022 u42 42) u106 106),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u84 Z1450 84),(R (R Z7303 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 Z2297 45),Z3718⟩,⟨⟨Z607,Z5418,Z607,Z607⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7571 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2554 113),Z4086⟩⟩,⟨⟨⟨Z139,Z4475,Z139,Z139⟩,⟨(R u93 Z1082 93),Z5755,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z7801,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u127 Z3042 127)⟩,⟨⟨Z314,Z4859,Z314,Z314⟩,⟨Z1354,(R (R Z6944 u16 16) u80 80),Z1354,Z1354⟩,Z2074,Z3467⟩,⟨⟨Z519,Z5102,Z519,Z519⟩,⟨(R u93 Z1493 93),(R (R Z7418 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2357 109),Z3774⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5455,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨Z1761,(R (R Z7649 u24 24) u88 88),Z1761,Z1761⟩,(R u113 Z2614 113),Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4210,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5526,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,(R (R Z7674 u24 24) u88 88),Z1825,Z1825⟩,(R u62 Z2754 62)⟩,⟨⟨(R u84 Z186 84),(R (R Z4651 u42 42) u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1147 u88 88),(R (R Z6787 u16 16) u80 80),(R Z1147 u88 88),(R Z1147 u88 88)⟩,Z1963,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z360,Z4931,Z360,Z360⟩,⟨Z1400,(R (R Z7076 u16 16) u80 80),Z1400,Z1400⟩,Z2224,Z3575⟩,⟨⟨Z556,Z5178,Z556,Z556⟩,⟨Z1553,(R (R Z7444 u16 16) u80 80),Z1553,Z1553⟩,(R u49 Z2505 49),Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4334,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z960 u20 20),Z5602,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1846,Z7720,Z1846,Z1846⟩,(R u56 Z2843 56)⟩,⟨⟨Z264,Z4755,Z264,Z264⟩,⟨Z1254,Z6840,Z1254,Z1254⟩,(R u103 Z2009 103),Z3333⟩,⟨⟨(R u65 Z434 65),Z4980,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1420 60),(R (R Z7197 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u60 Z2259 60),Z3641⟩,⟨⟨Z581,Z5252,Z581,Z581⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z7470 u16 16) u80 80),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,Z2522,(R (R Z4024 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4395 u42 42) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5665 u42 42) u106 106),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1864,Z7756,Z1864,Z1864⟩,(R u60 Z2950 60)⟩,⟨⟨Z290,Z4813,Z290,Z290⟩,⟨Z1317,Z6875,Z1317,Z1317⟩,(R u56 Z2047 56),Z3437⟩,⟨⟨Z496,Z5042,Z496,Z496⟩,⟨(R Z1462 u124 124),Z7370,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3739⟩,⟨⟨(R Z614 u80 80),Z5426,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7635 u24 24) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2574,(R (R Z4096 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4526 u42 42) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1095,(R (R Z5796 u42 42) u106 106),Z1095,Z1095⟩,⟨Z1930,Z7820,Z1930,Z1930⟩,(R u60 Z3054 60)⟩,⟨⟨Z332,(R (R Z4884 u42 42) u106 106),Z332,Z332⟩,⟨Z1358,(R (R Z6977 u24 24) u88 88),Z1358,Z1358⟩,(R u109 Z2122 109),Z3496⟩,⟨⟨Z529,Z5116,Z529,Z529⟩,⟨(R u29 Z1502 29),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2383 45),Z3827⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5466 u42 42) u106 106),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R Z1788 u39 39),(R (R Z7654 u24 24) u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2628,Z4151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4219,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z907 u20 20),(R (R Z5544 u42 42) u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1829,(R (R Z7682 u24 24) u88 88),Z1829,Z1829⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨(R u65 Z221 65),(R (R Z4656 u42 42) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1172 u24 24),(R (R Z6806 u24 24) u88 88),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z1967,(R u128 (R u127 Z3244 127) 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4954,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1404,(R (R Z7108 u24 24) u88 88),Z1404,Z1404⟩,Z2231,Z3591⟩,⟨⟨Z561,(R (R Z5215 u42 42) u106 106),Z561,Z561⟩,⟨(R u29 Z1564 29),(R (R Z7448 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2509 113),Z3980⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4343 u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z970 84),Z5611,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1850,Z7733,Z1850,Z1850⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩,⟨⟨Z275,Z4769,Z275,Z275⟩,⟨(R u93 Z1281 93),Z6845,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R u103 Z2016 103),Z3351⟩,⟨⟨(R u65 Z447 65),Z4991,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1429 60),Z7243,(R u60 Z1429 60),(R u60 Z1429 60)⟩,Z2275,Z3651⟩,⟨⟨(R Z591 u16 16),Z5268,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7476 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2530 49),Z4054⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4426,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5693,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1868,Z7771,Z1868,Z1868⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z294,Z4826,Z294,Z294⟩,⟨Z1329,(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),Z1329,Z1329⟩,(R u103 Z2058 103),Z3455⟩,⟨⟨Z506,Z5067,Z506,Z506⟩,⟨(R u29 Z1473 29),(R (R Z7403 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3759⟩,⟨⟨Z671,(R (R Z5436 u42 42) u106 106),Z671,Z671⟩,⟨Z1735,(R (R Z7640 u24 24) u88 88),Z1735,Z1735⟩,(R u49 Z2589 49),Z4124⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4556,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1116 u24 24),(R (R Z6716 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1943,Z7840,Z1943,Z1943⟩,(R u60 Z3061 60)⟩,⟨⟨(R u103 Z336 103),Z4908,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1370,Z6987,Z1370,Z1370⟩,Z2197,Z3505⟩,⟨⟨Z539,Z5129,Z539,Z539⟩,⟨(R u29 Z1506 29),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,Z2440,Z3859⟩,⟨⟨(R Z750 u13 13),Z5476,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u103 Z1798 103),(R (R Z7658 u24 24) u88 88),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u84 Z2670 84),Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4168,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5510,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,(R (R Z7664 u24 24) u88 88),Z1818,Z1818⟩,(R u113 Z2720 113)⟩,⟨⟨(R u84 Z179 84),(R (R Z4594 u42 42) u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1140,Z6771,Z1140,Z1140⟩,Z1949,(R u60 Z3072 60)⟩,⟨⟨(R u103 Z344 103),Z4922,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1384,(R (R Z7053 u16 16) u80 80),Z1384,Z1384⟩,Z2210,Z3531⟩,⟨⟨Z545,(R (R Z5141 u42 42) u106 106),Z545,Z545⟩,⟨(R u93 Z1527 93),(R (R Z7434 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R Z2460 u16 16) u64 64),Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4231,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z923 84),Z5572,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1834,Z7697,Z1834,Z1834⟩,(R (R Z2813 u39 39) u63 63)⟩,⟨⟨Z247,Z4738,Z247,Z247⟩,⟨Z1193,(R (R Z6823 u24 24) u88 88),Z1193,Z1193⟩,Z1973,Z3318⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4961,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1410,(R (R Z7189 u16 16) u80 80),Z1410,Z1410⟩,(R Z2240 u111 111),Z3616⟩,⟨⟨Z567,(R (R Z5228 u42 42) u106 106),Z567,Z567⟩,⟨(R u93 Z1582 93),(R (R Z7458 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2514 113),Z4002⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4376,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1023 84),(R (R Z5632 u42 42) u106 106),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1857,Z7741,Z1857,Z1857⟩,(R u113 Z2927 113)⟩,⟨⟨Z283,Z4775,Z283,Z283⟩,⟨(R u93 Z1299 93),Z6853,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R (R u103 Z2028 103) u111 111),Z3393⟩,⟨⟨Z470,Z5012,Z470,Z470⟩,⟨(R u84 Z1444 84),(R (R Z7298 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R (R Z2292 u106 106) u124 124),Z3675⟩,⟨⟨Z601,(R (R Z5292 u42 42) u106 106),Z601,Z601⟩,⟨(R u128 Z1645 128),Z7558,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R u113 Z2551 113),Z4070⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4444 u42 42) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1070 93),(R (R Z5733 u42 42) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7797,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u60 Z3009 60)⟩,⟨⟨Z299,Z4840,Z299,Z299⟩,⟨Z1346,(R (R Z6939 u16 16) u80 80),Z1346,Z1346⟩,Z2067,Z3463⟩,⟨⟨(R Z511 u106 106),Z5093,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u93 Z1486 93),(R (R Z7415 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u62 (R u45 Z2337 45) 62),Z3764⟩,⟨⟨Z714,(R (R Z5447 u42 42) u106 106),Z714,Z714⟩,⟨Z1754,(R (R Z7646 u24 24) u88 88),Z1754,Z1754⟩,(R u113 Z2604 113),Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4200,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5516,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,(R (R Z7670 u24 24) u88 88),Z1822,Z1822⟩,(R u62 (R u56 Z2748 56) 62)⟩,⟨⟨(R u84 Z183 84),Z4600,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1144 u88 88),(R (R Z6784 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z1957,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z353,Z4926,Z353,Z353⟩,⟨Z1391,(R (R Z7071 u16 16) u80 80),Z1391,Z1391⟩,Z2218,Z3566⟩,⟨⟨Z551,Z5159,Z551,Z551⟩,⟨(R u93 Z1532 93),(R (R Z7438 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u128 Z2478 128),Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4318,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z5598,Z936,Z936⟩,⟨Z1838,Z7712,Z1838,Z1838⟩,(R u127 Z2831 127)⟩,⟨⟨Z261,(R (R Z4744 u42 42) u106 106),Z261,Z261⟩,⟨(R Z1198 u88 88),(R (R Z6827 u24 24) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u103 Z2004 103),Z3326⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4972 u42 42) u106 106),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1414,(R (R Z7193 u16 16) u80 80),Z1414,Z1414⟩,Z2249,Z3620⟩,⟨⟨Z575,Z5241,Z575,Z575⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7463 u16 16) u80 80),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2518 113),Z4016⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4387,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1030 84),(R (R Z5656 u42 42) u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1861,Z7748,Z1861,Z1861⟩,(R Z2942 u125 125)⟩,⟨⟨Z287,Z4802,Z287,Z287⟩,⟨Z1311,Z6860,Z1311,Z1311⟩,(R u56 Z2044 56),Z3427⟩,⟨⟨Z486,Z5023,Z486,Z486⟩,⟨Z1451,(R (R Z7304 u16 16) u80 80),Z1451,Z1451⟩,(R u45 Z2298 45),Z3724⟩,⟨⟨Z611,Z5422,Z611,Z611⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7573 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2555 113),Z4088⟩⟩,⟨⟨⟨Z141,(R (R Z4486 u42 42) u106 106),Z141,Z141⟩,⟨(R u93 Z1083 93),(R (R Z5768 u42 42) u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z7805,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u127 Z3043 127)⟩,⟨⟨Z317,(R (R Z4861 u42 42) u106 106),Z317,Z317⟩,⟨Z1355,(R (R Z6972 u24 24) u88 88),Z1355,Z1355⟩,(R Z2082 u120 120),Z3488⟩,⟨⟨Z522,(R (R Z5108 u42 42) u106 106),Z522,Z522⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z7420 u16 16) u80 80),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u109 Z2359 109),Z3821⟩,⟨⟨(R (R Z721 u77 77) u80 80),(R (R Z5457 u42 42) u106 106),(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R Z1762 u106 106),(R (R Z7650 u24 24) u88 88),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u113 Z2615 113),Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4215,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z883,Z5533,Z883,Z883⟩,⟨Z1826,(R (R Z7676 u24 24) u88 88),Z1826,Z1826⟩,Z2770⟩,⟨⟨(R u84 Z187 84),(R (R Z4652 u42 42) u106 106),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1167,(R (R Z6788 u16 16) u80 80),Z1167,Z1167⟩,Z1964,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z366,Z4932,Z366,Z366⟩,⟨Z1401,(R (R Z7077 u16 16) u80 80),Z1401,Z1401⟩,Z2225,Z3578⟩,⟨⟨Z557,Z5209,Z557,Z557⟩,⟨(R u29 Z1554 29),(R (R Z7445 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2506 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4335,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z967 84),Z5603,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1847,Z7721,Z1847,Z1847⟩,(R u56 Z2846 56)⟩,⟨⟨Z267,Z4756,Z267,Z267⟩,⟨(R u29 Z1255 29),Z6841,(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u103 Z2010 103),Z3335⟩,⟨⟨(R u65 Z440 65),Z4981,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1423 60),(R (R Z7198 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u60 Z2261 60),Z3642⟩,⟨⟨Z585,Z5253,Z585,Z585⟩,⟨Z1606,(R (R Z7471 u16 16) u80 80),Z1606,Z1606⟩,(R u49 Z2525 49),Z4027⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4397,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5667,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1865,Z7760,Z1865,Z1865⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨Z291,Z4814,Z291,Z291⟩,⟨Z1321,(R (R Z6902 u16 16) u80 80),Z1321,Z1321⟩,(R u56 Z2049 56),Z3451⟩,⟨⟨Z497,Z5058,Z497,Z497⟩,⟨(R u29 Z1468 29),(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2314 109),Z3741⟩,⟨⟨Z615,Z5431,Z615,Z615⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7636 u24 24) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2578 49),Z4100⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4527 u42 42) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1101,(R (R Z5797 u42 42) u106 106),Z1101,Z1101⟩,⟨Z1936,Z7821,Z1936,Z1936⟩,(R u60 Z3055 60)⟩,⟨⟨(R u103 Z333 103),Z4904,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1359,(R (R Z6979 u24 24) u88 88),Z1359,Z1359⟩,(R u109 Z2128 109),Z3498⟩,⟨⟨Z530,Z5117,Z530,Z530⟩,⟨(R u29 Z1503 29),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2386 45),Z3829⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5467,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1789,(R (R Z7655 u24 24) u88 88),Z1789,Z1789⟩,(R u60 (R u56 Z2633 56) 60),Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4220,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R (R Z5552 u42 42) u106 106),Z908,Z908⟩,⟨Z1830,Z7688,Z1830,Z1830⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨(R u65 Z226 65),Z4733,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1173 u24 24),(R (R Z6819 u24 24) u88 88),(R Z1173 u24 24),(R Z1173 u24 24)⟩,Z1968,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨Z380,Z4956,Z380,Z380⟩,⟨Z1406,(R (R Z7111 u24 24) u88 88),Z1406,Z1406⟩,Z2235,Z3596⟩,⟨⟨Z562,Z5216,Z562,Z562⟩,⟨(R u29 Z1565 29),(R (R Z7450 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2510 113),Z3982⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4344 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z972 84),Z5612,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1852,Z7734,Z1852,Z1852⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩,⟨⟨Z276,Z4770,Z276,Z276⟩,⟨(R u93 Z1286 93),Z6848,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u103 Z2022 103),Z3352⟩,⟨⟨(R Z455 u77 77),Z4997,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u60 Z1432 60),Z7275,(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2277,Z3654⟩,⟨⟨Z593,(R (R Z5270 u42 42) u106 106),Z593,Z593⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7480 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u49 Z2531 49),Z4062⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4434,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5710 u42 42) u106 106),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1869,Z7773,Z1869,Z1869⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z295,Z4827,Z295,Z295⟩,⟨Z1330,(R (R Z6935 u16 16) u80 80),Z1330,Z1330⟩,(R u103 Z2060 103),Z3456⟩,⟨⟨(R Z507 u106 106),Z5088,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u29 Z1474 29),(R (R Z7404 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2329,Z3760⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5437,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R Z1736 u42 42),(R (R Z7641 u24 24) u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u49 Z2590 49),Z4132⟩⟩,⟨⟨⟨Z174,(R (R Z4563 u42 42) u106 106),Z174,Z174⟩,⟨(R Z1117 u24 24),(R (R Z6719 u24 24) u88 88),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1945,(R u60 Z3062 60)⟩,⟨⟨Z340,Z4909,Z340,Z340⟩,⟨Z1374,Z6994,Z1374,Z1374⟩,Z2198,Z3506⟩,⟨⟨Z541,(R (R Z5131 u42 42) u106 106),Z541,Z541⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R Z2456 u64 64),Z3860⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R (R Z5488 u42 42) u106 106),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1800,(R (R Z7660 u24 24) u88 88),Z1800,Z1800⟩,(R (R Z2675 u120 120) u124 124),(R (R Z4162 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22028 ok22028)
