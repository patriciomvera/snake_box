import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s29849 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 57349) (lf 57349)) (node (lf 121506572181645) (lf 8264952078723155656732) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548469) (lf 882790748645785614) (lf 1548469) (lf 1548469)) (node (lf 1585320401457315920) (lf 15570108496) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 84122371432583) (lf 878296495806578716) (lf 84122371432583) (lf 84122371432583)) (node (lf 466953) (lf 1008893184392724510) (lf 466953) (lf 466953)) (node (lf 44535120453701) (lf 140750642962500) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161865) (lf 8707746009480191049784) (lf 7584161865) (lf 7584161865))) (node (node (lf 11745222791) (lf 7379400270195359711248) (lf 11745222791) (lf 11745222791)) (node (lf 532497) (lf 11677630510) (lf 532497) (lf 532497)) (node (lf 130856783495310) (lf 90169349013516) (lf 130856783495310) (lf 130856783495310)) (lf 16443662515)) (node (node (lf 100615582834835) (lf 123154966773776) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 109956800544840) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 108861718052886) (lf 6510288981) (lf 6510288981)) (lf 3244301))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 999903581552459918) (lf 10469605404) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 1107970730551590934) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 17181769832) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 11677491246) (lf 9597722763) (lf 9597722763)) (node (lf 7315234829) (lf 8264952087519248678956) (lf 7315234829) (lf 7315234829)) (node (lf 57730333810761) (lf 82472499068936) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943787) (lf 1044942872669454404) (lf 16040943787) (lf 16040943787))) (node (node (lf 79724123619464) (lf 6420241635954756255760) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987297813) (lf 109963242962996) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728595) (lf 891789697402585100) (lf 1728595) (lf 1728595)) (lf 135805189939383)) (node (node (lf 7895918115861830975622) (lf 6715425574329711493144) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 1080981565829988428) (lf 3825639449) (lf 3825639449)) (node (lf 119311374549144) (lf 1153056754604359702) (lf 119311374549144) (lf 119311374549144)) (lf 3440925))) (node (node (node (lf 10000343173) (lf 3342701) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 94568603549726) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 16509788278) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 9076626836764408348708) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 13423370312) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449468943) (lf 94563637755948) (lf 7449468943) (lf 7449468943)) (node (lf 128107668906121) (lf 8560027915313891016712) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080994218402152620) (lf 1044953867785797712) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 29139004497941) (lf 7379508356586416799760) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 105565330604086) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 8560181040999756775438) (lf 65426915254343) (lf 65426915254343)) (lf 1693418338862825528)) (node (node (lf 84628054252196339615170568) (lf 83568521478168) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 499763) (lf 698140414741495816) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 118758396592166) (lf 1827019) (lf 1827019)) (lf 3522869))) (node (node (node (lf 9597689991) (lf 878296495001272336) (lf 9597689991) (lf 9597689991)) (node (lf 319525) (lf 100066161770526) (lf 319525) (lf 319525)) (node (lf 1026930679425286276) (lf 972868789379727398) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 8560118003799113007142) (lf 7986864231) (lf 7986864231))) (node (node (lf 9961448974183116652550) (lf 16107044931) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 385069) (lf 7379517380278345973806) (lf 385069) (lf 385069)) (node (lf 59928551661581) (lf 1153029265873731592) (lf 59928551661581) (lf 59928551661581)) (lf 7584211049)) (node (node (lf 810733705035423890) (lf 900799095949033488) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 101717107957911) (lf 8265042170506912530496) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 6789140490831622602772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17248952513)) (node (node (lf 972878684850667656) (lf 8855148809891132719132) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466523) (lf 9396248588) (lf 1466523) (lf 1466523)) (node (lf 1826911) (lf 108864805060676) (lf 1826911) (lf 1826911)) (lf 3195205)))) (node (node (node (node (lf 548871) (lf 3244369) (lf 548871) (lf 548871)) (node (lf 990895282651873420) (lf 8264961085922410414108) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 738675560972320788) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942040) (lf 16509747280) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110510650499205) (lf 900806791725080606) (lf 110510650499205) (lf 110510650499205)) (node (lf 1400875) (lf 117658348077086) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 127553751547984) (lf 48933703852103) (lf 48933703852103)) (node (lf 132506789388489) (lf 972878680488017976) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9346855575561) (lf 8264843985735028801552) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 123156980039726) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 108861046964236) (lf 44535388905489) (lf 44535388905489)) (lf 2007157)) (node (node (lf 118208171548823) (lf 702645109854011416) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655861) (lf 1008916274136907848) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 129752439291926) (lf 5973385241) (lf 5973385241)) (lf 3178773))) (node (node (node (lf 1597587) (lf 3408225) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 10469670940) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 12349300792) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876131) (lf 17181818990) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 12214362166) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 8264961094718503436332) (lf 103915460010125) (lf 103915460010125)) (node (lf 99135754527527676485877828) (lf 107761266884616) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129722466349) (lf 8560262135479863541828) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731932296) (lf 774698305845559312) (lf 9731932296) (lf 9731932296)) (node (lf 101716973740197) (lf 963869282075836468) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309182611) (lf 1098955282677628940) (lf 16309182611) (lf 16309182611)) (lf 1112522164304265398)) (node (node (lf 7896026205551422750854) (lf 98966247473176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 466969) (lf 1008923970718318676) (lf 466969) (lf 466969)) (node (lf 761939) (lf 108862657576996) (lf 761939) (lf 761939)) (lf 3359007))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 3691372583) (lf 8855220868584682405918) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 747687708499165220) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 7969885242734605287460) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293082253) (lf 622659) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384971431) (lf 11543347244) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262138234951729288) (lf 7231871349203642138632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13503521126143666995246) (lf 1071984262045827152) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46732801187861) (lf 7084369458605781860368) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 100061195894838) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 1153040261392826382) (lf 65426780905495) (lf 65426780905495)) (lf 1007723)) (node (node (lf 101715094462613) (lf 1008889885857841176) (lf 101715094462613) (lf 101715094462613)) (node (lf 516147) (lf 828747552714588168) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 135251071254566) (lf 1663131) (lf 1663131)) (lf 3522871))) (node (node (node (lf 10134610055) (lf 107212048007184) (lf 10134610055) (lf 10134610055)) (node (lf 466983) (lf 7896071241543333707806) (lf 466983) (lf 466983)) (node (lf 12027664485213765386246) (lf 882806692436803640) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 972868784883367974) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956875) (lf 6641512492847125954576) (lf 9731956875) (lf 9731956875)) (node (lf 532527) (lf 8265006131814288850990) (lf 532527) (lf 532527)) (node (lf 100344827939107644646129676) (lf 1153030365385375752) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7584161873)) (node (node (lf 1237015) (lf 109960827043856) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 963875879145537600) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 7305793440084505690132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371)) (node (node (lf 221203) (lf 774704902915325980) (lf 221203) (lf 221203)) (node (lf 4362575925) (lf 882790748511567884) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 129755526299716) (lf 15101321431) (lf 15101321431)) (lf 3342661)))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 10551960965571011592206) (lf 8265006121918684200988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 972862741596012564) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668568) (lf 130856380121176) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 7379382255801213173892) (lf 107213927055404) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234443) (lf 7084333445201925619756) (lf 11611234443) (lf 11611234443)) (node (lf 48933166964745) (lf 17181139024) (lf 48933166964745) (lf 48933166964745)) (node (lf 128108541542600) (lf 8560262128882793775160) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 44531361898505) (lf 6641539514444890226704) (lf 44531361898505) (lf 44531361898505)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 135249326424076) (lf 62128917192777) (lf 62128917192777)) (lf 16443547829)) (node (node (lf 100615985488019) (lf 7379409281792660979736) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558553) (lf 8855401035659521736776) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 7969732112650693017622) (lf 5973286937) (lf 5973286937)) (lf 3277079))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 13288562758) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 6789149506826970382372) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932939) (lf 12885450816) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062952877763674276) (lf 7896071249239915102252) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128106595147973) (lf 127552476479496) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429734148748914294828) (lf 1153049061109858372) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 12013707411) (lf 94567664025616) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 8265105214304626065460) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610133) (lf 101164599672846) (lf 64327403610133) (lf 64327403610133)) (lf 7986913337)) (node (node (lf 48929945346069) (lf 864774696976515096) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703129) (lf 15033172052) (lf 106115288703129) (lf 106115288703129)) (node (lf 778267) (lf 129753378816036) (lf 778267) (lf 778267)) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 100617059360903) (lf 810734799982854174) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926090784102505085681668) (lf 1044925283906158628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676901) (lf 1153030367264423972) (lf 15906676901) (lf 15906676901))) (node (node (lf 774698310208405636) (lf 117660831105108) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131403384938639) (lf 8855401020266358947884) (lf 131403384938639) (lf 131403384938639)) (node (lf 7181279307) (lf 8707610875103090622472) (lf 7181279307) (lf 7181279307)) (node (lf 132507192058031) (lf 140753326932048) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516071190675) (lf 7379562399781945344016) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 12214501430) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748167) (lf 107762072190996) (lf 119311441748167) (lf 119311441748167)) (lf 17248919773)) (node (node (lf 119309428007063) (lf 117657945423896) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564861) (lf 1044920334828765192) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 12348686392) (lf 6510321741) (lf 6510321741)) (lf 3350935))) (node (node (node (lf 13355901063) (lf 10939924496) (lf 13355901063) (lf 13355901063)) (node (lf 7046897703) (lf 900806791993557022) (lf 7046897703) (lf 7046897703)) (node (lf 14430052551) (lf 140749837656120) (lf 14430052551) (lf 14430052551)) (node (lf 16577847527) (lf 9076770953051996094502) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938927759) (lf 684626313834856464) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583834159) (lf 7896107279136445759534) (lf 7583834159) (lf 7583834159)) (node (lf 16040845511) (lf 1107960283043332104) (lf 16040845511) (lf 16040845511)) (lf 141303419347177)) (node (node (lf 47830836387863) (lf 1080943082922934288) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418983) (lf 1008911876090396736) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 8560181044298291658772) (lf 5973401685) (lf 5973401685)) (lf 3293443)) (node (node (lf 1269899) (lf 7084333436405832597532) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 1044920335097200652) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 13288210502) (lf 14967038111) (lf 14967038111)) (lf 3260743)))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 1138823) (lf 1138823)) (node (lf 105014031999119) (lf 900805693018800156) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575599) (lf 738675561106538518) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 129757942218856) (lf 843843) (lf 843843))) (node (node (lf 900803498022609028) (lf 13087637548) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8633859947400709554314) (lf 95669054717996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 76974940848136) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261412394) (lf 8707908139066776682552) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5435957261) (lf 711647911599128592) (lf 5435957261) (lf 5435957261)) (node (lf 16308920467) (lf 105565196386356) (lf 16308920467) (lf 16308920467)) (node (lf 12396644407632368042000) (lf 8707691942095406694412) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7986798647)) (node (node (lf 118208171532423) (lf 774702703892070424) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953542169) (lf 117653516222540) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441666201) (lf 7969822184643240591382) (lf 119311441666201) (lf 119311441666201)) (lf 3424537))) (node (node (node (lf 4630618117) (lf 3506539) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 7084324430306089467934) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 15570526312) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 7305739405685070168100) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932933) (lf 109962102210632) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062952877763625100) (lf 900814488574951468) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128106595147913) (lf 17180983304) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175177957) (lf 140750776565830) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161436819) (lf 8264925050528321617936) (lf 14161436819) (lf 14161436819)) (node (lf 101716973625493) (lf 864791189114060854) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 17181032462) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852597337)) (node (node (lf 48929945329673) (lf 900803493995544600) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717040857240) (lf 131955757547606) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810643) (lf 17181212708) (lf 1810643) (lf 1810643)) (lf 3326247))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1543626759) (lf 1543626759)) (node (lf 1035927981531652258) (lf 7084369466302363254814) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125907571875973) (lf 828753601303609382) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 8781695104366632828964) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (node (lf 1071952929991475342) (lf 131952938975276) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 42336231399437) (lf 882780299124572168) (lf 42336231399437) (lf 42336231399437)) (lf 1080995317913796782)) (node (node (lf 99516071190661) (lf 8265006115321614434320) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 131953610063926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 129752305074196) (lf 119311441649815) (lf 119311441649815)) (lf 140753864720572)) (node (node (lf 119309428007049) (lf 7379409283991684235292) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564851) (lf 140747891343368) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 130854232637496) (lf 6241755165) (lf 6241755165)) (lf 3506497))) (node (node (node (lf 1677860873) (lf 83568521404440) (lf 1677860873) (lf 1677860873)) (node (lf 860197) (lf 1008893184392658974) (lf 860197) (lf 860197)) (node (lf 15503909063) (lf 1044942876092203076) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 7305793459875714990136) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480971) (lf 6420169578360718196752) (lf 10671480971) (lf 10671480971)) (node (lf 925741) (lf 1008901980485681198) (lf 925741) (lf 925741)) (node (lf 130856783528134) (lf 9076842994153359736840) (lf 130856783528134) (lf 130856783528134)) (lf 140753663541480)) (node (node (lf 84023517546408279848181778) (lf 1080943082922999824) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 135802505322647) (lf 117660629778496) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348761) (lf 1153040261795479572) (lf 53332287348761) (lf 53332287348761)) (lf 3178761)) (node (node (lf 10478164998020038606868) (lf 95667980976156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559197) (lf 1107970729880502284) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517712) (lf 134153707094086) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457353))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 90117) (lf 90117)) (node (lf 846763051944411276) (lf 8855247889082935050268) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 85221681266702) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401323098192) (lf 15838576720) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 110510650499207) (lf 107212853313564) (lf 110510650499207) (lf 110510650499207)) (node (lf 860217) (lf 1080950779504394270) (lf 860217) (lf 860217)) (node (lf 48933166964805) (lf 1044943975603830854) (lf 48933166964805) (lf 48933166964805)) (node (lf 925801) (lf 9002893914660080746552) (lf 925801) (lf 925801))) (node (node (lf 11745353871) (lf 702640711807500304) (lf 11745353871) (lf 11745353871)) (node (lf 925761) (lf 8855401021365870575662) (lf 925761) (lf 925761)) (node (lf 1071978770662473870) (lf 91268860657676) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16577880243)) (node (node (lf 118207768879251) (lf 131951059927056) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 1080973869248512072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287332377) (lf 10066984982) (lf 53332287332377) (lf 53332287332377)) (lf 3211535))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 8191210140077751713934) (lf 963856087936303132) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864796144030826654) (lf 11007123492) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 130857722298476) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 13087653934) (lf 11476770955) (lf 11476770955)) (node (lf 95119232770189) (lf 98967589650476) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933703852041) (lf 90169080578056) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071986469458493610) (lf 1062957271447371844) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 79724123619464) (lf 6641602564839673528336) (lf 79724123619464) (lf 79724123619464)) (node (lf 93089501971846011145191444) (lf 98961684267060) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5839167571) (lf 972854491232206860) (lf 5839167571) (lf 5839167571)) (lf 135805928259798)) (node (node (lf 7896026205551489900690) (lf 7084360455804573614104) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543129) (lf 14362001484) (lf 4362543129) (lf 4362543129)) (node (lf 1008925627905540248) (lf 91270471270436) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3473693))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682161262724) (lf 7084333437505344225310) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 2097179) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 7305793448880598712356) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293049483) (lf 10939433036) (lf 95118293049483) (lf 95118293049483)) (node (lf 25841409253391) (lf 963864884029259820) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874296258756) (lf 8707601867903835865096) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1957999) (lf 1062968266563715152) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 810727102864588816) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 7896107283534492270646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 972855590743834638) (lf 48934106488855) (lf 48934106488855)) (lf 1693418338862694456)) (node (node (lf 10330573028832560988168) (lf 963853888912982040) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 499755) (lf 10402988040) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 127554489745446) (lf 1826971) (lf 1826971)) (lf 3359031))) (node (node (node (lf 10134560903) (lf 864780748316999696) (lf 10134560903) (lf 10134560903)) (node (lf 3825524773) (lf 7379562407478526738462) (lf 3825524773) (lf 3825524773)) (node (lf 125357547602052) (lf 1044926383417786406) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449927751) (lf 9076626837863919976486) (lf 7449927751) (lf 7449927751))) (node (node (lf 9961448981879765196806) (lf 16107724912) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 4362461229) (lf 8264961095818015064110) (lf 4362461229) (lf 4362461229)) (node (lf 100344827939109294114947140) (lf 891787498379329544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584211025)) (node (node (lf 810731505810817156) (lf 7896107262643771342864) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802102669491) (lf 8855337980866691924032) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571222) (lf 7969732111551181389844) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248821441)) (node (node (lf 972878684850651272) (lf 86871887822876) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1400987) (lf 738675560435449868) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 13153992772) (lf 6510338135) (lf 6510338135)) (lf 3227973)))) (node (node (node (node (lf 548883) (lf 3391829) (lf 548883) (lf 548883)) (node (lf 8117414155484147122316) (lf 100066027552796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 747682760227078164) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095064) (lf 2097232) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 110511187370117) (lf 10603749406) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154485291) (lf 123155906297886) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 129752774836304) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992019110461640) (lf 1044936275599687736) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1140973581) (lf 85771570872336) (lf 1140973581) (lf 1140973581)) (node (lf 3691421747) (lf 131953073193006) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 9395896332) (lf 62128917192781) (lf 62128917192781)) (lf 7852679253)) (node (node (lf 100615582834823) (lf 702645110390882328) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813337) (lf 1080973869248577608) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 135249997512726) (lf 6510288969) (lf 6510288969)) (lf 3277077))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 8855401011470265925660) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 13154607172) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925351) (lf 135256305746036) (lf 1925351) (lf 1925351))) (node (node (lf 7453250302387237781643) (lf 13087719478) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 100067101294636) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135164195684672269221896) (lf 108860778528776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429734148749317144652) (lf 1153040265016705092) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1543675923) (lf 774698306382430224) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740181) (lf 1008905279020630068) (lf 101716973740181) (lf 101716973740181)) (node (lf 1089988771729391762) (lf 140746884251660) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 135805122822326)) (node (node (lf 1253401) (lf 7084369463003828371480) (lf 1253401) (lf 1253401)) (node (lf 106115288719541) (lf 1080981565829988436) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 11006509092) (lf 778323) (lf 778323)) (lf 3408159))) (node (node (node (lf 13221601413) (lf 3252619) (lf 13221601413) (lf 13221601413)) (node (lf 30239724199943) (lf 95668115193886) (lf 30239724199943) (lf 30239724199943)) (node (lf 46734412161093) (lf 828752501791981604) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 8560181053094384680996) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049477) (lf 1597516) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971407) (lf 963864884029325356) (lf 131403384971407) (lf 131403384971407)) (node (lf 1044953874296258696) (lf 747672310303211528) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175194347) (lf 1108013059601662032) (lf 16175194347) (lf 16175194347))) (node (node (lf 83417800140907063963435012) (lf 819734302119346192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002857885867424645268) (lf 1008906378532192310) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 6051207677487115059220) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17248985325)) (node (node (lf 119307280507029) (lf 10201235480) (lf 119307280507029) (lf 119307280507029)) (node (lf 516123) (lf 882790748243132424) (lf 516123) (lf 516123)) (node (lf 999920077649821850) (lf 17181229094) (lf 999920077649821850) (lf 999920077649821850)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 89619862028304) (lf 11208351879) (lf 11208351879)) (node (lf 319497) (lf 8265006123018195828766) (lf 319497) (lf 319497)) (node (lf 12027736542807803314182) (lf 101165472284728) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 1044926379995037734) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 6715299469142098378768) (lf 87420906365063) (lf 87420906365063)) (node (lf 385041) (lf 8855301942174068244526) (lf 385041) (lf 385041)) (node (lf 16040681671) (lf 972852292208951304) (lf 16040681671) (lf 16040681671)) (lf 132507192107241)) (node (node (lf 17044108140563) (lf 79170474967056) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802102669479) (lf 1008911876090331200) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 882786896194338836) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 1286299) (lf 774704903452196892) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 891797947766325260) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 134153572876356) (lf 1843423) (lf 1843423)) (lf 3162439)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (node (lf 10551960982613777399830) (lf 8855301932278463594524) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 1044920335634071572) (lf 4228309023) (lf 4228309023)) (node (lf 140752589652184) (lf 134154915053656) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 900799099506311300) (lf 11543085091) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772000427) (lf 7379481350381815316524) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 1044953871208480856) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033582792) (lf 9002983986652628320312) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5435957263) (lf 7084261372214724771856) (lf 5435957263) (lf 5435957263)) (node (lf 16308936883) (lf 7379562419573154644020) (lf 16308936883) (lf 16308936883)) (node (lf 53331750363153) (lf 17181016076) (lf 53331750363153) (lf 53331750363153)) (lf 134706416615604)) (node (node (lf 118208171532435) (lf 711652309645639704) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543159) (lf 117661166649416) (lf 4362543159) (lf 4362543159)) (node (lf 103971162662587912732344344) (lf 9002749780780306956310) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3293463))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 3557138469) (lf 131951865233436) (lf 3557138469) (lf 3557138469)) (node (lf 140750441922748) (lf 1269840) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 7969741127546529169444) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 13087801408) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062944631225090188) (lf 8265006130714777223212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 110514274869385) (lf 129751499767816) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177963) (lf 972886377069412422) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161191059) (lf 7084333429808762830864) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 117659824472116) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 9530114062) (lf 64327135043605) (lf 64327135043605)) (lf 7986815065)) (node (node (lf 48929945346057) (lf 7896071238244798824472) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992472) (lf 16107044948) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 680011) (lf 130852890460196) (lf 680011) (lf 680011)) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3506553) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 8264952079822667284510) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 1062939682415673380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 8560262117887677497380) (lf 16443547845) (lf 16443547845))) (node (node (lf 774704907479523466) (lf 688195) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 131404458745999) (lf 117659287601196) (lf 131404458745999) (lf 131404458745999)) (node (lf 1925323) (lf 7231952413996934955016) (lf 1925323) (lf 1925323)) (node (lf 16175194287) (lf 1153049062452035672) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339626131) (lf 864770298393133072) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 8265105215404137693238) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748119) (lf 108861583835156) (lf 119311441748119) (lf 119311441748119)) (lf 17248919741)) (node (node (lf 101715094446217) (lf 123155503644696) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 1071941932593037320) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 118759604551736) (lf 6510321693) (lf 6510321693)) (lf 3375425))) (node (node (node (lf 13356032135) (lf 9664225296) (lf 13356032135) (lf 13356032135)) (node (lf 7046750217) (lf 7896107270340352737310) (lf 7046750217) (lf 7046750217)) (node (lf 15503794375) (lf 891820488761327684) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 1153040263003439142) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671497359) (lf 7895891089861657165840) (lf 10671497359) (lf 10671497359)) (node (lf 7583686673) (lf 8265042160611307880494) (lf 7583686673) (lf 7583686673)) (node (lf 14966907023) (lf 140746615816200) (lf 14966907023) (lf 14966907023)) (lf 1153054011731837160)) (node (node (lf 47832447000599) (lf 9664299024) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968418967) (lf 1080969471202066496) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106603545) (lf 1044916484390387732) (lf 48934106603545) (lf 48934106603545)) (lf 3350935)) (node (node (lf 1286173) (lf 7379481341585722294300) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 1062934733606715404) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 118760544075846) (lf 1826975) (lf 1826975)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (node (lf 855771350710796430) (lf 109961632350236) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 747682760361295894) (lf 12953575583) (lf 12953575583)) (node (lf 843811) (lf 130857453863016) (lf 843811) (lf 843811))) (node (node (lf 1138699) (lf 900815587818102830) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 7084360466799689891884) (lf 1417261) (lf 1417261)) (node (lf 57730333745221) (lf 7969624018563054534664) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040960235) (lf 8707755023276515573828) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435957257) (lf 8264852992934283558928) (lf 5435957257) (lf 5435957257)) (node (lf 8929043885775664726162) (lf 900818886621462580) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716465226405969936) (lf 7305793435686459179020) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7986667575)) (node (node (lf 118209782210711) (lf 94568200896536) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 123151745450060) (lf 4362543157) (lf 4362543157)) (node (lf 123709622395033) (lf 140747555340310) (lf 123709622395033) (lf 123709622395033)) (lf 3522841))) (node (node (node (lf 4630683653) (lf 3178861) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 774706002426953758) (lf 125905692565637) (lf 125905692565637)) (node (lf 581699) (lf 15838961772) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 7969822192339821985828) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 109964249694280) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 900814489111822380) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 6125057697579801018376) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057823917) (lf 8560262136579375169606) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 8855220860888101011472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 864791189650931766) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974708232082422267924) (lf 8707691943194918322190) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7852597305)) (node (node (lf 48932092846101) (lf 7896107267041817853976) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565532897432) (lf 131956428636256) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810635) (lf 101166210285606) (lf 1810635) (lf 1810635)) (lf 3359023))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 1035923583015338118) (lf 7379517371482252951582) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125357748953282) (lf 882796796832153638) (lf 125357748953282) (lf 125357748953282)) (node (lf 1892455) (lf 7231952430489609371686) (lf 1892455) (lf 1892455))) (node (node (lf 25840603766799) (lf 15033172003) (lf 25840603766799) (lf 25840603766799)) (node (lf 1071961176664260750) (lf 8264952088618760306734) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162629) (lf 7969876220142187741192) (lf 59928820162629) (lf 59928820162629)) (lf 1974385)) (node (node (lf 99516339626117) (lf 8855301925681393827856) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104703966975552176150) (lf 900825483691229248) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 134150351650836) (lf 135804250415255) (lf 135804250415255)) (lf 140753327849660)) (node (node (lf 828746454143238280) (lf 711654508132024348) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 698139315498287116) (lf 1564843) (lf 1564843)) (node (lf 1843421) (lf 134152767569976) (lf 1843421) (lf 1843421)) (lf 3522881))) (node (node (node (lf 40133852274697) (lf 963877532842246168) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825508361) (lf 1080950779504328734) (lf 3825508361) (lf 3825508361)) (node (lf 14430036103) (lf 1062957274601717828) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 882806687403638840) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222795) (lf 6641530507245635469328) (lf 11745222795) (lf 11745222795)) (node (lf 4362444817) (lf 11677564974) (lf 4362444817) (lf 4362444817)) (node (lf 122059348295822) (lf 1153049057083326472) (lf 122059348295822) (lf 122059348295822)) (lf 140753663525096)) (node (node (lf 84023517546404981246148614) (lf 9664364560) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 8855446067257749012544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401673) (lf 1153049057888632852) (lf 5973401673) (lf 5973401673)) (lf 3211529)) (node (node (lf 10478164998020038606860) (lf 7379508363183486566428) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581245) (lf 140747891376140) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600517712) (lf 135253218738246) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3490121))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 90119) (lf 90119)) (node (lf 990878240020267148) (lf 98966515908636) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548461) (lf 1044920335231418382) (lf 1548461) (lf 1548461)) (node (lf 141302345490649) (lf 15972810832) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 110511187370119) (lf 10469531676) (lf 110511187370119) (lf 110511187370119)) (node (lf 860169) (lf 10603888670) (lf 860169) (lf 860169)) (node (lf 57729259987013) (lf 118753162035227) (lf 57729259987013) (lf 57729259987013)) (node (lf 860233) (lf 8707755016679445807160) (lf 860233) (lf 860233))) (node (node (lf 6420178585566483398790) (lf 702640712344371216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 925713) (lf 117659421818926) (lf 925713) (lf 925713)) (node (lf 53331750395977) (lf 101164465455116) (lf 53331750395977) (lf 53331750395977)) (lf 16309182643)) (node (node (lf 87421443301511) (lf 6420169582758764707864) (lf 87421443301511) (lf 87421443301511)) (node (lf 1515577) (lf 13422395464) (lf 1515577) (lf 1515577)) (node (lf 5973385289) (lf 118757322850326) (lf 5973385289) (lf 5973385289)) (lf 3244303))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 303139) (lf 1008892084881096732) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 11141341222) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 135255768875116) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 12080144436) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125925) (lf 7084369473998944649260) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729796874249) (lf 91268592222216) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941613) (lf 1107993268392165444) (lf 1941613) (lf 1941613))) (node (node (lf 9731948684) (lf 7084324422609508073488) (lf 9731948684) (lf 9731948684)) (node (lf 93091568025198314593337364) (lf 1008905279020564532) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309215443) (lf 1044912086343876620) (lf 16309215443) (lf 16309215443)) (lf 135805928259766)) (node (node (lf 7896026202252887867526) (lf 7379508360984463310872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 532537) (lf 15033172044) (lf 532537) (lf 532537)) (node (lf 123159866572952) (lf 101166076067876) (lf 123159866572952) (lf 123159866572952)) (lf 3490077))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 783713201681711134) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 2097307) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 7969876235535350530084) (lf 15906709733) (lf 15906709733))) (node (node (lf 86321394720901) (lf 13086916684) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943849737030778894) (lf 1008900880974053420) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 972888033719779464) (lf 1153011673687425032) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129856929839) (lf 140751984590928) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801155093) (lf 810727103401459728) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 8265042165009354391606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 1044913185855504398) (lf 65426915254295) (lf 65426915254295)) (lf 1693418338057388088)) (node (node (lf 10330573028832560971784) (lf 10201169944) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499739) (lf 738675560167014408) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 130853024677926) (lf 1728715) (lf 1728715)) (lf 3424567))) (node (node (node (lf 11208302727) (lf 900809545336029200) (lf 11208302727) (lf 11208302727)) (node (lf 2617548809) (lf 864777994974527518) (lf 2617548809) (lf 2617548809)) (node (lf 1630279) (lf 1062940781927301158) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 8560172046994641551398) (lf 7986798663) (lf 7986798663))) (node (node (lf 87420906365067) (lf 5756068777307456864272) (lf 87420906365067) (lf 87420906365067)) (node (lf 3154485265) (lf 100067235512366) (lf 3154485265) (lf 3154485265)) (node (lf 100344237589254090412032012) (lf 7969885227341442498568) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7584194665)) (node (node (lf 810733704834072708) (lf 8265042144118633463824) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015777091751) (lf 109964048269376) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 8707601874500905631764) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 141303419248833)) (node (node (lf 237595) (lf 6420241642551826022428) (lf 237595) (lf 237595)) (node (lf 855787295240175770) (lf 747682759690207244) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338079) (lf 118760409858116) (lf 6510338079) (lf 6510338079)) (lf 3260741)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424597) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 864776895462899740) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 828747553519894548) (lf 4362592303) (lf 4362592303)) (node (lf 1153045214564942040) (lf 127557845188696) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 110511187435657) (lf 13087522846) (lf 110511187435657) (lf 110511187435657)) (node (lf 7181033515) (lf 131951999451166) (lf 7181033515) (lf 7181033515)) (node (lf 44535120453641) (lf 134150821412944) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957033582820) (lf 1062950674377605176) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 44531361898509) (lf 6346391609265000529936) (lf 44531361898509) (lf 44531361898509)) (node (lf 3691405331) (lf 7084369478396991160372) (lf 3691405331) (lf 3691405331)) (node (lf 53331750395921) (lf 118756651761676) (lf 53331750395921) (lf 53331750395921)) (lf 7852433461)) (node (node (lf 118207768879239) (lf 8855139800492854706200) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825655861) (lf 13422461000) (lf 3825655861) (lf 3825655861)) (node (lf 53332287234073) (lf 17181098006) (lf 53332287234073) (lf 53332287234073)) (lf 3162391))) (node (node (node (lf 1089541) (lf 3473761) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 117658213859356) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 13154345028) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990887) (lf 17181868148) (lf 1990887) (lf 1990887))) (node (node (lf 1155085) (lf 12885426211) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 864785691555921964) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485861384) (lf 9127460872) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 110016382146554406048989228) (lf 8707908145663846449220) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 82814444134824463330082835) (lf 7895981161854204739600) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702591025331) (lf 1080962874132299828) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 1153040261258608652) (lf 64327403610181) (lf 64327403610181)) (lf 7986913385)) (node (node (lf 13745439023113) (lf 8264961083723387158552) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107974297) (lf 14362001492) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 118758262374436) (lf 778315) (lf 778315)) (lf 3440927))) (node (node (node (lf 11074183301) (lf 3309943) (lf 11074183301) (lf 11074183301)) (node (lf 56628540203047) (lf 7379508364282998194206) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 882795697320525860) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443613413) (lf 9002902910864219226148) (lf 16443613413) (lf 16443613413))) (node (node (lf 6346382602072256233604) (lf 117658683621460) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015105872015) (lf 1008900880974118956) (lf 105015105872015) (lf 105015105872015)) (node (lf 1044953874296242312) (lf 7969741112153366380552) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507192090799) (lf 140753058463824) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83418980840614172431630340) (lf 8264961079325340647440) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 12214435894) (lf 1499191) (lf 1499191)) (node (lf 103366625961301253300994070) (lf 90169885884436) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17248985309)) (node (node (lf 101715094462601) (lf 8265105198911463276568) (lf 101715094462601) (lf 101715094462601)) (node (lf 1007679) (lf 85221278613512) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 107764488110136) (lf 1810525) (lf 1810525)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 1080971122617221136) (lf 13355835527) (lf 13355835527)) (node (lf 860199) (lf 8855301933377975222302) (lf 860199) (lf 860199)) (node (lf 98531217821732469624815622) (lf 1044936279022436408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 140748629082150) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387271) (lf 7084234350616960499728) (lf 96216999387271) (lf 96216999387271)) (node (lf 925743) (lf 105564793733166) (lf 925743) (lf 925743)) (node (lf 13624729743) (lf 1044909887320621064) (lf 13624729743) (lf 13624729743)) (lf 141303419363565)) (node (node (lf 30238247673875) (lf 963849490866470928) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669463) (lf 12885524544) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 8560172037099036901396) (lf 53332287348821) (lf 53332287348821)) (lf 3219847)) (node (node (lf 1302683) (lf 7895981168451274506268) (lf 1302683) (lf 1302683)) (node (lf 4362575901) (lf 85221547048972) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 135253084520516) (lf 15101321375) (lf 15101321375)) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 1335429) (lf 1335429)) (node (lf 10551960982613777399822) (lf 105563585773596) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 1107970730417373204) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 135254426697816) (lf 843877) (lf 843877))) (node (node (lf 900803497552822404) (lf 11544059948) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11745452171) (lf 783720898263105580) (lf 11745452171) (lf 11745452171)) (node (lf 48933703852101) (lf 1071984265065775208) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957033566408) (lf 9076770962947600744504) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1140957193) (lf 7379409277394614468624) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 864790089602433076) (lf 12282388627) (lf 12282388627)) (node (lf 62127843385361) (lf 7231952416195958210572) (lf 62127843385361) (lf 62127843385361)) (lf 2023543)) (node (node (lf 118209782145171) (lf 86871619387416) (lf 118209782145171) (lf 118209782145171)) (node (lf 466999) (lf 123158724870216) (lf 466999) (lf 466999)) (node (lf 123709622509769) (lf 9076536757075279380502) (lf 123709622509769) (lf 123709622509769)) (lf 3375385))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 6420241643651337650206) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441922744) (lf 14496784472) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 8560036937906308562980) (lf 1925315) (lf 1925315))) (node (node (lf 42333143965709) (lf 109956263641123) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763674252) (lf 8855301941074556616748) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906183) (lf 134149546344456) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057873069) (lf 1044943972181082182) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12013723795) (lf 7379481334988652527632) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 123157382692916) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632900) (lf 118756785979406) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986815033)) (node (node (lf 48932092846103) (lf 8265006119719660945432) (lf 48932092846103) (lf 48932092846103)) (node (lf 105565532897460) (lf 8855446079352376918102) (lf 105565532897460) (lf 105565532897460)) (node (lf 104576584825608356753915930) (lf 134151425392676) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3539321) (lf 1543577607) (lf 1543577607)) (node (lf 127005875298439) (lf 8855247890182446678046) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 1071946881670430756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547813) (lf 9076770951952484466724) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907278172292) (lf 1597524) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 8855446056262632734764) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663115) (lf 7969822176946659196936) (lf 1663115) (lf 1663115)) (node (lf 16040943791) (lf 8781713156148537688168) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321931657349) (lf 864770298930003984) (lf 86321931657349) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 117659958689846) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 122610110881991) (lf 9932767252) (lf 122610110881991) (lf 122610110881991)) (lf 140753864851676)) (node (node (lf 119307280490633) (lf 131951596797976) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548459) (lf 1098963530357309448) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 127555697705016) (lf 6241820749) (lf 6241820749)) (lf 3408193))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 466981) (lf 109961766567966) (lf 466981) (lf 466981)) (node (lf 13490512007) (lf 107762542051396) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 8707908129171172032550) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745239183) (lf 83572547584016) (lf 11745239183) (lf 11745239183)) (node (lf 532525) (lf 109962840309806) (lf 532525) (lf 532525)) (node (lf 16040648847) (lf 8560262102494514708488) (lf 16040648847) (lf 16040648847)) (lf 132507124990184)) (node (node (lf 47830836371475) (lf 963849490866536464) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015642742935) (lf 12885590080) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 1098959680724140052) (lf 53332287348809) (lf 53332287348809)) (lf 3449251)) (node (node (lf 10478020865789331144716) (lf 783712102170083356) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559221) (lf 1071941932861472780) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 127556637229126) (lf 1843297) (lf 1843297)) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (node (lf 999886538786652302) (lf 85767544733724) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 882790749182656534) (lf 12819292335) (lf 12819292335)) (node (lf 942147) (lf 134155988795496) (lf 942147) (lf 942147))) (node (node (lf 1006739467) (lf 11677319203) (lf 1006739467) (lf 1006739467)) (node (lf 3020201997) (lf 810742496027377708) (lf 3020201997) (lf 3020201997)) (node (lf 48933166948361) (lf 78074452492296) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 1153030369411907652) (lf 15906726059) (lf 15906726059))) (node (node (lf 79724190736521) (lf 8855148803294062952464) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 900818887158333492) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078722576) (lf 8560172032700990390284) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 13798700558169410289718)) (node (node (lf 118209782145159) (lf 783709903683698712) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825639449) (lf 688204) (lf 3825639449) (lf 3825639449)) (node (lf 123159866687688) (lf 1153049058022850582) (lf 123159866687688) (lf 123159866687688)) (lf 3375389))) (node (node (node (lf 4630814725) (lf 3195245) (lf 4630814725) (lf 4630814725)) (node (lf 810742502000967812) (lf 8264916051025648255006) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 15973179502) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 8560118002699601379364) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017446539126980612) (lf 963880284506996808) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154436111) (lf 8265042159511796252716) (lf 3154436111) (lf 3154436111)) (node (lf 119310502109321) (lf 6789140484234552836104) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175177901) (lf 8707908146763358076998) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 95667175669776) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 8265006136212335362102) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400518164) (lf 891790796914212878) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7852466233)) (node (node (lf 10330573011789929414664) (lf 8265042148516679974936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532881048) (lf 698134917183275016) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810587) (lf 107763280150566) (lf 1810587) (lf 1810587)) (lf 3391797))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (node (lf 1035927981061849222) (lf 819741998700740638) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 109964384813188) (lf 891803996086911014) (lf 109964384813188) (lf 109964384813188)) (node (lf 7449944167) (lf 7305739406784581795878) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750411) (lf 15033172035) (lf 25840603750411) (lf 25840603750411)) (node (lf 1071961176664227982) (lf 98967723868206) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388872717) (lf 8560172030501967134728) (lf 44535388872717) (lf 44535388872717)) (lf 7584211053)) (node (node (lf 6641530511650192507012) (lf 105562780467216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123407757334) (lf 900825484228100160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 135249863294996) (lf 135804116066455) (lf 135804116066455)) (lf 134156258083004)) (node (node (lf 972861642219094152) (lf 711654508668895260) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564827) (lf 698140415009931276) (lf 1564827) (lf 1564827)) (node (lf 15101304989) (lf 135252279214136) (lf 15101304989) (lf 15101304989)) (lf 3547567))) (node (node (node (lf 4899086345) (lf 10201096216) (lf 4899086345) (lf 4899086345)) (node (lf 7046897701) (lf 10603823134) (lf 7046897701) (lf 7046897701)) (node (lf 8486466154191170060422) (lf 1071964473856475204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 7969876246530466807864) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 96217938911367) (lf 6715317483540607893520) (lf 96217938911367) (lf 96217938911367)) (node (lf 7583834157) (lf 1008901980485746734) (lf 7583834157) (lf 7583834157)) (node (lf 130855441318030) (lf 78074720927756) (lf 130855441318030) (lf 130855441318030)) (lf 16577896691)) (node (node (lf 84023517546408279848181766) (lf 8855401004873196158992) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 123158187999296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973401625) (lf 90170020102166) (lf 5973401625) (lf 5973401625)) (lf 3227913)) (node (node (lf 85837127663780156267462668) (lf 810733699934355484) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 10403037198) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 17181491270) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375437))))) (node (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 990895282651873428) (lf 819740899725983772) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548445) (lf 10403086356) (lf 1548445) (lf 1548445)) (node (lf 141302345474265) (lf 16375513168) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 84122371432581) (lf 13087506460) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046897673) (lf 8855401012569777553438) (lf 7046897673) (lf 7046897673)) (node (lf 40136939708425) (lf 118755510911056) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789404873) (lf 9076689898154307928120) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187857) (lf 7895909104260166680592) (lf 1187857) (lf 1187857)) (node (lf 7583834129) (lf 8855446057362144362542) (lf 7583834129) (lf 7583834129)) (node (lf 62127843418185) (lf 107761535320076) (lf 62127843418185) (lf 62127843418185)) (lf 1108019665060905138)) (node (node (lf 100615985504407) (lf 7379400274593406222360) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558581) (lf 963880277192114248) (lf 35737953558581) (lf 35737953558581)) (node (lf 48933972287513) (lf 127553416003606) (lf 48933972287513) (lf 48933972287513)) (lf 3391763))) (node (node (node (lf 1335443) (lf 3375457) (lf 1335443) (lf 1335443)) (node (lf 319523) (lf 1080949679992766492) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 11141079078) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 135255903092846) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 13087703092) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 819749695282135084) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333745161) (lf 101164197019656) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722712141) (lf 140750642348100) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731948680) (lf 7379472327789397770256) (lf 9731948680) (lf 9731948680)) (node (lf 93091568025198314593222676) (lf 12080218164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 1062926485121794060) (lf 14430134419) (lf 14430134419)) (lf 135805928128694)) (node (node (lf 7896026205551489900678) (lf 8264952076524132401176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362543129) (lf 16107044940) (lf 4362543129) (lf 4362543129)) (node (lf 778333) (lf 107763145932836) (lf 778333) (lf 778333)) (lf 3522845))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 8264925058224903012382) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 2097275) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 8560172045895129923620) (lf 16443580645) (lf 16443580645))) (node (node (lf 95117487743109) (lf 131954482479180) (lf 95117487743109) (lf 95117487743109)) (node (lf 96218744414351) (lf 1080958476085723180) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044945627757707400) (lf 6789149491433807593480) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1648379043718709350) (lf 1062977062656868432) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 46731190509573) (lf 98965710602256) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 109963377180726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426781003847) (lf 8560262105793049591822) (lf 65426781003847) (lf 65426781003847)) (lf 1693417238545760312)) (node (node (lf 84122774184073) (lf 963853888913047576) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007677) (lf 747682759421771784) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 134151559610406) (lf 1728667) (lf 1728667)) (lf 3506487))) (node (node (node (lf 13355786375) (lf 900827137522073616) (lf 13355786375) (lf 13355786375)) (node (lf 7046750245) (lf 864777995511398430) (lf 7046750245) (lf 7046750245)) (node (lf 12027736550504451858498) (lf 1098969578946330662) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 9076689888258703278118) (lf 6912794663) (lf 6912794663))) (node (node (lf 96216999387275) (lf 6420151563962208682000) (lf 96216999387275) (lf 96216999387275)) (node (lf 7583686701) (lf 864786791067549742) (lf 7583686701) (lf 7583686701)) (node (lf 100344827939109294114947084) (lf 8560181037701221892104) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7584194641)) (node (node (lf 810733705035423876) (lf 8855337954478412857360) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 135802505339063) (lf 105558754033728) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061472918) (lf 8707691946493453205524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141303352131776)) (node (node (lf 253979) (lf 7084324429206577840156) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 828747552983023628) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 127556503011396) (lf 6376054815) (lf 6376054815)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3473749) (lf 1106053) (lf 1106053)) (node (lf 10551816850382935736334) (lf 864776895999770652) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 85222083919892) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 129756868477016) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 684626317392527492) (lf 94568939356204) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745468587) (lf 6715398563727063498796) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 135250333057104) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 1071957873766563896) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1140973577) (lf 6420178585559972954128) (lf 1140973577) (lf 1140973577)) (node (lf 12282405043) (lf 8264961099116549947444) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 129751768203276) (lf 62127843418129) (lf 62127843418129)) (lf 16443662517)) (node (node (lf 118209782161559) (lf 85772107743256) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543159) (lf 8265105225299742343240) (lf 4362543159) (lf 4362543159)) (node (lf 6510288921) (lf 7231862349700968775702) (lf 6510288921) (lf 6510288921)) (lf 3211543))) (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 8855446047466539712540) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 13288824902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 17181884534) (lf 1892547) (lf 1892547))) (node (node (lf 24740957888523) (lf 12886237248) (lf 24740957888523) (lf 24740957888523)) (node (lf 846771849111306380) (lf 864785692092792876) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119310502125765) (lf 118756383326216) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429734148749316948012) (lf 9076843027138708570180) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 10134659219) (lf 8855211853688846254096) (lf 10134659219) (lf 10134659219)) (node (lf 134702322573477) (lf 12080283700) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972254741) (lf 90169483231246) (lf 48933972254741) (lf 48933972254741)) (lf 7986913369)) (node (node (lf 31337759301653) (lf 100065759117336) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288719513) (lf 1080987063388209236) (lf 106115288719513) (lf 106115288719513)) (node (lf 1007711) (lf 127554355527716) (lf 1007711) (lf 1007711)) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 810734799445983262) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412128261) (lf 891802896575283236) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676933) (lf 9076689887159191650340) (lf 15906676933) (lf 15906676933))) (node (node (lf 702640716170477700) (lf 117653516222531) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131404458746023) (lf 11543412780) (lf 131404458746023) (lf 131404458746023)) (node (lf 1663051) (lf 8560036922513145774088) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 1071986461069115472) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321931657363) (lf 100065222246416) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 1008906378532257846) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 101165002326036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248985277)) (node (node (lf 119307280507017) (lf 8855401009271242670104) (lf 119307280507017) (lf 119307280507017)) (node (lf 94905178124558540946620442) (lf 972862740790706184) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 108863999754296) (lf 6510321749) (lf 6510321749)) (lf 3506491))) (node (node (node (lf 11208417415) (lf 9663963152) (lf 11208417415) (lf 11208417415)) (node (lf 3825524745) (lf 105563719991326) (lf 3825524745) (lf 3825524745)) (node (lf 12027736550504384708614) (lf 1071957876786708536) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 8560262118987189125158) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956871) (lf 7379382255796850196496) (lf 9731956871) (lf 9731956871)) (node (lf 4362461201) (lf 900815588086579246) (lf 4362461201) (lf 4362461201)) (node (lf 16040681615) (lf 1071931485487497224) (lf 16040681615) (lf 16040681615)) (lf 141303419363561)) (node (node (lf 30238650343447) (lf 1008885487811264528) (lf 30238650343447) (lf 30238650343447)) (node (lf 100617327796375) (lf 963875879145603136) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 891794095449096212) (lf 48934106603593) (lf 48934106603593)) (lf 3227907)) (node (node (lf 1269907) (lf 94568469331996) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 972862741059141644) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 17181474884) (lf 1827031) (lf 1827031)) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 86441664369572064459407374) (lf 900805692481929244) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 10403102742) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 17181638744) (lf 876645) (lf 876645))) (node (node (lf 900803498022609030) (lf 11543273516) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15772016811) (lf 8855220876281263800364) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 1108016360619688046) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 1153040264211398712) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361882121) (lf 711647911062257680) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308953267) (lf 8265006135112823734324) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192721) (lf 828739302619283468) (lf 62128917192721) (lf 62128917192721)) (lf 7986896951)) (node (node (lf 100615985488007) (lf 6420241640352802766872) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655833) (lf 131954818023496) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509721) (lf 7231952421693516349462) (lf 123709622509721) (lf 123709622509721)) (lf 3408153))) (node (node (node (lf 2483134469) (lf 3359083) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 6715389548831227346974) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441906360) (lf 14496522328) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990851) (lf 8707610890496253411364) (lf 1990851) (lf 1990851))) (node (node (lf 42334217707533) (lf 109964249628744) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 105564659515436) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119310502125705) (lf 135249057988616) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726061) (lf 1062958370958999622) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161207443) (lf 783705505637187600) (lf 14161207443) (lf 14161207443)) (node (lf 134702859493557) (lf 131953475846196) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762089264516544363790356) (lf 135249460641806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 7986683961)) (node (node (lf 31337759285257) (lf 105563317338136) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 123159664394326) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 135250937036836) (lf 1827037) (lf 1827037)) (lf 3309863))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 819750800901554310) (lf 98966650126366) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115943859833552900) (lf 140748495478820) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15369543845) (lf 1153040262869221412) (lf 15369543845) (lf 15369543845))) (node (node (lf 774704907479523460) (lf 14362001475) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1071961176664260774) (lf 123156845821996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928551710789) (lf 8560117987306438590472) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 1153051262549065832) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339658901) (lf 7896071233846752313360) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 123157516910646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 118757188632596) (lf 135804250415303) (lf 135804250415303)) (lf 140753864851644)) (node (node (lf 119309428007061) (lf 6641539521041959993372) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548443) (lf 1107970729612066824) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 129754720993336) (lf 6241820701) (lf 6241820701)) (lf 3440961))) (node (node (node (lf 1122313) (lf 878296495538143256) (lf 1122313) (lf 1122313)) (node (lf 303113) (lf 86867056361502) (lf 303113) (lf 303113)) (node (lf 118210990497927) (lf 972885282054144068) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 9076843010646034153510) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911371) (lf 5829873768000938803216) (lf 96217938911371) (lf 96217938911371)) (node (lf 368657) (lf 95663149383726) (lf 368657) (lf 368657)) (node (lf 16040845455) (lf 1153040260990173192) (lf 16040845455) (lf 16040845455)) (lf 140753663541484)) (node (node (lf 47832447049751) (lf 1008885487811330064) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 8855401031261475225664) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288983) (lf 140747421122580) (lf 6510288983) (lf 6510288983)) (lf 3547567)) (node (node (lf 10478164980977407000588) (lf 8264925057125391384604) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559213) (lf 1098963530625744908) (lf 12953559213) (lf 12953559213)) (node (lf 53332555800657) (lf 129755660517446) (lf 53332555800657) (lf 53332555800657)) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 999903581552459926) (lf 1008892084881031196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 1044920335768289302) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 135255500439656) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033287691) (lf 11678277678) (lf 5033287691) (lf 5033287691)) (node (lf 7315234853) (lf 810742496564248620) (lf 7315234853) (lf 7315234853)) (node (lf 57729259970569) (lf 81372987424776) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 972885277557784644) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724123619464) (lf 86871082516496) (lf 79724123619464) (lf 79724123619464)) (node (lf 64325255864341) (lf 8855337974269622157364) (lf 64325255864341) (lf 64325255864341)) (node (lf 101553901350691461164236816) (lf 1153029266142167052) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 135805995245751)) (node (node (lf 6715326495144419672198) (lf 95667712540696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 466997) (lf 1008923970718318668) (lf 466997) (lf 466997)) (node (lf 123159866687640) (lf 8781713111068560949270) (lf 123159866687640) (lf 123159866687640)) (lf 3391773))) (node (node (node (lf 9463472261) (lf 3309933) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682631049378) (lf 8855211861385427648542) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 16510050422) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 8707691955289546227748) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321394720907) (lf 13422362691) (lf 86321394720907) (lf 86321394720907)) (node (lf 7449468967) (lf 109962706092076) (lf 7449468967) (lf 7449468967)) (node (lf 128106595131529) (lf 7969732104954111623176) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 1153049061244076102) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190509587) (lf 7084360451406527102992) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322458773) (lf 8855301946572114755638) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 7969885230639977381902) (lf 1761367) (lf 1761367)) (lf 7047159865)) (node (node (lf 10330573028832560988180) (lf 109961363914776) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 516157) (lf 698139315229851656) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 11140726822) (lf 1827027) (lf 1827027)) (lf 3424565))) (node (node (node (lf 4765048839) (lf 734170311808974864) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 8264961087021922041886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026930679425286276) (lf 91269867634726) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 7969822193439333613606) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603750407) (lf 15033983072) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781505959233624260750) (lf 7084369475098456277038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 9076680864566774104072) (lf 59928820162573) (lf 59928820162573)) (lf 62129856913489)) (node (node (lf 702645114753925252) (lf 900799095412162576) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957927) (lf 7896107289032050409536) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 17181081620) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17248952545)) (node (node (lf 972878684850667668) (lf 8264852999531353325596) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466539) (lf 10403020812) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 17181376568) (lf 1810589) (lf 1810589)) (lf 3178821))) (node (node (node (lf 79791760533807327459983364) (lf 13087473688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7046733833) (lf 963857187447930910) (lf 7046733833) (lf 7046733833)) (node (lf 1646665) (lf 1107993270875504708) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 8560172056890246201400) (lf 1908841) (lf 1908841))) (node (node (lf 10671480967) (lf 7084252365015470014480) (lf 10671480967) (lf 10671480967)) (node (lf 7583670289) (lf 1080959575597416494) (lf 7583670289) (lf 7583670289)) (node (lf 130856783528078) (lf 81373255860236) (lf 130856783528078) (lf 130856783528078)) (lf 16443662547)) (node (node (lf 87421443301523) (lf 117657408552976) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 131954281152576) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 101165136543766) (lf 53332287332425) (lf 53332287332425)) (lf 3195149)) (node (node (lf 103914386137229) (lf 810733700471226396) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 828747553117241358) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 14496235600) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391821))))))
set_option maxRecDepth 524288 in
private def p29849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11b6095846ca04717142b4502184560dac33c82589fb708ac7ed501f8a6a4076414880b90b6202a80dcf550b9604dc29550199f961c8a22ac43908a9405e20083e49e3f08ac78f501581f600aa78fc3691e3d3f6e33c8fdaa02704ac0d8817aa01f074c807483d89e6172a2aec44300e2157423e450190b220f227ec4fd0b821402422c84b10893fce150863d09c23fca7fac1d11fe940460ea900f80820252806c0f5012d1f2e42e87cb079d211e33688468c1317ac304500b8dfa1c8a804c6450d361bac360414d863e14cc0a646158c2a11aa234c43b08d1401e0ea8041012140161158f1ea007191c3778f669e6f19ac79b50018a5e2582230c44108c13ffe2358ffd81c21e143f74ffb8cd61a327fcc5c50b82157a7fbc68d0c720a5c36682da9fc319bc25f8fe08f1b00ec297812b08aa05ec3ef88570f19117e220804b08bd0cd619a83bc9feb156c1b681a286570cd419583e49fe71a5c3564ff18e061c9210fc21f1f353f76095817a9edb18bc318802a86c30d841f248478c923f723c8c791108e3db27f7c6970dba198c3644fed8cc611aa7f5c047019d3fa62ed8f569fcf1c041f2437786e20ddc1f24fe5845609727f1c66d09623f8632486909fbf0cf43894fdd89621a2a7edc36b04b93f6607a81269faf1e7c3d54f75852e0f923f0cf750fc13f560ff81649fa719bc7a24fd19e421fb27e7c33d02c53f363388f111f9718cc36c4fc78872190429684549edb10ec3f884688acf110c2598f6c8acb15942df856688db10e402e84850a9211b47e3817a9f931694238859e9ddf11047774fc79f721fc2236c6650a9211b27e2c1cf1f87018c04a43838cee019c23e438187020f641c14fc1807e04743954fbf8c8e1a423c2c84b0f093ef6009800f033d3eee00781a09f73211c3c8434b8982025a1a3c34b07a60d1a7dbc5ef08e2157a78fc0731e3d3ed62f5860e834f00fc047801901a1068e0d3801b03453ece7d98fb51b5e09ec6ea4fb584fe0a1c6d24fb39962329c13e8ca29f6308a4024823c9f5f0ea41d289a29f5b176c3af860e9f57140427c80a90209033605080cc84430f5c1e885ed04413ea607c802a9f4f0d9c1b183e49f4b10741bd4fa3825e06827d0c6211f3f188c36c415d866205727cec12f02c53e6e05081048e57028406847278e4e18b43954f3b88823cea7ccc4191e59184e2db86129f2f17ac30586138b7613e2231c44108c5087e2f9821e8c23184c2db86108f8b21443e24f958e3626ba7c9c4410ca6118a7c8c2b105720a440674f2b88423caa104c1eb04113e3e2f6860a9f1b02840674f8b83e207ac0674f89845a0a440154f87883210b27c2c0ef024d3e0e00e86389f03199c235c43b08d5116e220845a9eff0c3c1f24f7d845619d431c4553826e154c2954f7b8bd613ea7bcc67500ca096a7bbc0611ea53dd642c877a9ee73d9440247eb8fd6215c3bc4f71851e0b52406c85110193dbe22084bd1edb01142304f6b8e5a381a7b4c08102513d9e334868c8f6708943d98234909f20a42fe47758eea213a229c43908a5119e21d84669ecb215c3f54f639ec6370c1308dae9ec709e41368da29ec3018403384fa9ebf19a43454f5d845619d431c801f04b93d6e61f8c350e6630e27acc4390c76125c2294f578bd6182a7aac6ff0b953d4e14780a702093d467a88119021634ca7a8ccfd0226342a06bc12f02bd034e069801101ad3bc620f8ef09e9f079c209816f04253d3641788310fb13d2e0f6821e9e93153c21bc8190f59059e3ac875b0dfa193431c416182c2004c0b344358452010c32a833b0485026621b83d10869025e04c800f012d1db6027845c8ed700343b6876a8f3321443cc4f478c92116a7a2c22b06d209727a1c0a7058e04127a0c31707c93cfe187837c9e7b1104114805100553cee32784629087215c4214f398cae014422f47e7904a1f9a3d8c8590f613cde37e87289e6314bc4dc47b582620f923b9c7730f6902ae0f880aa903f211c40f47778f5e17fc3bb88328f533cc43d4425f8456097a79ac135033d3b862ee8ee09e67040c16d4f3190ba209a797c1031e5b0a3c16d4f2b8be607b408182209e5308ac33d825e9e4f0fe42194f258fc61e0642587809e370fec21947e583d63c6a3c5c7e5108e1e2a3e0c7770f813c8e200875a9e4321643f04f1f8cf6097278ec827102b217440a481b8f3e20a240cc77510311f1e40d88310f8d3c560f58f149e370fe410447b38fce20943d94f1987ee3c2278bc7bf10a21e8278ac5df080e0822789c28f05ad387631087248d2b1a5439c873b1ba51a566ea873d1c191a4e34986210d29376e6ed8e130e7e3872788c6710e493c3e1fb842c9e1b0ec477242df87be0b7a785c22d045e0f92784c28f05693c1e3ea879f90b61e7a782c7d50f7b216c3de4f03888a111c2e54f018ae2148c29c4eff8a46153a77ec3291df13bee1878ef9851e0ff41f24ef787fe055c1034ef5841208141ff816295c310342058ae09de70c2c1ac4ef183da061c10f4eef8ca611823edc7770fb51eee42e87ba9ddb04bc0154eeb83da0882774c7d31dcf21743d44ee587ea10b2771c3fd05613b8620182089dbf18cc31184070bbe081c3ae81570e25081e0f582069dbb07942e983ed03f1180e0f385e5081e084a300c6030b4e180276dc6a307c6172a76cc4d309f1) (ReplayFast.packedGroup 6 0x25d428c851d09b61b6c417859309fa14bc7b386451ac920be2a18b8f1a9619ac417868c92eb15dc2c089749e6f36dc79b8db4a05712e46d450278bea167a7accdad03b240aa722cf5914e7413428d44b3896612dc53944b39c9212cc72248f3863e15ac22484c31b5e1ce43998db711e636d27b9c4651b5e1ccc39c8b43968613f252dc31f0966392c399873914b6393a28ccf811ee6146280cc52f08a13f16322868c9deb40b43044e558f3e3b72721c3d504112d0e6db89911b6929ce25e8e4294b739344c884fc91e719dc805446d8b1e15dc479431f863e01942368097012a00fc09249bb80723bd24c8c6fd204d0c7e6978da314e611b418f90511afa3e043fa87b90cce016c4c8868f14b60d345a144558c8211524c8c9bb132205dc5a1c2bd049d29ce7b189651b51296e52d8a7302de2d0a52dc17302e2296a4c8c68f1321003600680e09c771b4c27e4d918b82183a578c66b0d2111b623681d91f8a38ec01f8af12032020472a8d90a033076482d8d9095e307645784d958da6096a6c9c3f9040d363e20d821a88db11b4697482f8c92191c6c78d9300763f1a236c46d1f8a414418f882f0102365472ac66f04b6415c27e4d95863e41447e2846d1b22074c6d48d7d1b5a150c27e8669170e3efc6a685311b6936466d18d6384d236925c7cd910a823652236cf63063e41447e280651c762bc43e881d3007e06ac27e86751ef23f94369834d075e35f422e8da92096358c7298e5508da3912578cda5050636ba4b1c26d1ca520be6d584fd105e1a3c4b1901901b6411c5788b8f0da6145c5c85065883e086a80cd04714e53f16033838310623f140ec90191b49418e27f9061814a033a82fc31102753f16033883107063f1282bc6d30d2541466d5905720a14176377868aa0b7019404950598cd6402a82bce3b007e117282ac22b0cea3f940159053862a04ea71dcd011b563fcc8288da709ba36ac71d812512bd41468288da90902369a828c0671062369c24b8dae801b1e14006504f8b82182a826c7cd0fc5412e2a18b5f06062e42824c5ed0439258e4b190479b5236b42a18d7ca08b368c815cda504e236ba7f9c04508b939066d7873f1b4925960338830909719242304849989e172a347c5f30439185626e84528b471854229431f9092168c031868f10620c7c01f89651b55168e031868f10620c7c02280131b56212c0e781a1034a107c2d18eea8d1f1a3c424c063063e004c41b468f909236ac18f8013008a00fc3478965839e021c4b28e3b9a5e0434680496592c620bc4b289610ada36b2424c31f0026018c41b855d039a073c7f98e408d1f018c815868f106a20dc0e681cf1c762124729468f8d1e392c24b8e42a057128424a8e46863f0c7c031902aa08715dc2c789baa083135427f503da07a3e02339c67308f940fe32f86e908d640f67b9851ca05702540e68da49f8b36bc6d687331b6d396637486e31cb1390671d8e410e6638f277ac4dd1eb11a3e24584811c8d0c7e0318dab012a3f140e38ff3106213f477a8669063e1a3c3778db8863f35346d683850c92191c6d383471b6a14bc18f8b1ca037193c23050199b5e1cd46db4ff39b5a1cfc6d74fcf8b7e171427d4ef59b5a12246d44ddb817e00aa42ec7650131216e2f68eea90b3177410248579eae17ac81a48518cea096a425c84b1c921204722484b892a1224721484984e238ca41cc34d034520de0d081a5083e17cc77548358cf611f2418c66d08f920be7ab85eb20551e360d8878c904b3c0c80d482383d63bd2410c67120311a5634a8dda8fbb075c7e742358dba3fca0aec13102b907e60f281f8841f079c107421583ce0852112c225046907ee0f281fa83fb07940fe41f583ca07d20fbc1e503ed114621c845088af10e422b421783ce085a109c1e7042508460f38210849f089c127446f887611ba3e4c7dd0f911ebe3ee87ae8f4f1f743d3479b8fba1e6a408c831105d202641888108ff720c43fd4771904a1dc23f9c8250fe51e4e41287929007212440147f990921fe23dfc8510f7d1dbe42d876e879f216c1e7412d90b604b23ffc85b0ffd1e1e42e87868b6b21742da47c390ba1f0a3e6c84b10111dfe42c877e8ed3215c3b4469990721a623c3c8370d31187e41a861e8b6b20842da476f904616d21e7c7cd079d04b63c3812c801b1dbc00647698ed200323b8c77100193fb602d8fec869707641a5438388860e0a7bcc22b1ef1154e22385529f03017c7c0476d88821db2787c4191e1d3d1e2208f469e8701ac7a14ee183d63b8209dc1ef02750a66116829884b708ac12d425984560962101c1eb040508160f58204841707ac105424584520912121c229048508fe114823e848308a412042578456095a22ec44108b911f6221847c863708bc18d452b888e14aa11ec229047908760f6821c844707b4111421b83da086a2aec6770ab93f4e0378fd29e5301cc7944f3988823ce281dc3df07b60df281cc02b0c5e096a81bc17f00550ae6072802a85670acc1ea82b8a06b16ec27f50338da61bd2818c0f5024940be25b84430aae0e0a816c5b7205716ec27d4efb8c9e117a2d1c5ed0b451f3e20e8efa8f4b1e941e788310f9d0976032822b1ef219d416482cf04b90cd621583348fa301947ed47b98fa21ee212ec25d20530d7c1f250278ce21c8a812c69b1db1)) (q (ReplayFast.packedGroup 6 0x3e4c35c875ca2ab107c0c3821aa2a717c40c4821ca2a317c40c48f4aa29f107c0cb821aa29b174c89e514b8ba644f48a4c81b0bf9451e2e9913d228b206c2ff51438b8a17042b15141842a44fe3d485fca04717bc8118502a27b0fcc05981faa2771794537513981de11ec27e5137880e1d6289ac5230ae614e2877c5df21dd44a62ef9128a267195412242dd8bbe3bda16cc2dd07b60b62886c3ff221944c607a86d305b544be7aa852aa25b06340f0512b8bba3bda894c407040d43962ed90e4a20f176c88351278cf20962892c5270275448e0208092a2430fec3b19082a23f0fec3ad511d87ea0ec4218511b80d6095a88cc5db1f69445e80284fca22b1c343418746a227438c3a3511187de08cc1cf8326a21f1354055510d82ae080a885c4191e1944263b187590eb641de32690770d81441e3b1875a9f9718b47e551058bba3d5a881c70320f144062ed87631f6943fe1e08354a1fb01bc12b50fb8ca208fa87cc3f9086143de33886d8a1eb1d8404c50f38b9e16042fc50f18b0214e2877c4070eb543b61e48324a1d71b4c07a84fea1d304f429b50e78bd2183a872c75f1f69438e3e08854a1c31a943ae50d989aa43627d2c2511f49437e3b8861e8d6b1aec35a8638a1bb021c09449bb882e26ea1bec37b06fa063c41048539022214a864c4030192080c0a7815501023e2486450cf880a433a86dc0c7018200aa86cc0e90155435e3e088129dc317747708207008e030c0a7802a842f104c2f381770e36085c1ac87c58f8a1eb2867c5db219d435633a8258a197100c86550d390261f0419350d18f4e204a867c75f216d43363af8610a197177484750c98192080c15a82af02aa4312863c2af218b194412150c38e960ac2860c3f7214d42fe0648f14a17b11e431c435784920d5a85dc5971ead42e6035802a8c1302640eb8608a16b177485a50b78d7a1d6a85ac7651f6942ce2f68ef0a137108484d50b18aee1802857cf550e2542b60a081f8a1570d24854c3df0561429e20c8432a14b17746c950a382e60d62850c30b0f95425684a84e4a13f0fbc2ea80bb213b05240fe509b81e2216a84cc0f105b5425e3378258a12b200c3d150938caa08fa848c7750e8d423e0648208a11b1e7c3cb4ee5882e0eac772508b809a08f2844c1690e2a0dfa843ca3f01762782842c5dd0411420e20b83af086142060e38fa2a0ff192c83ec0430481259625c8964a0f704bc0e5804702c50806023816503d608042e54eed80d23bb280bc713061e405a83cc13106350b4603582d088ab14cc22a485180d621427eac0471faa05947858ddaa0ef18cc389507580920902828c04d20a141ce2f88eea8e031c0418d4fd5808e3f52838c25b0f9e3f927a2c06f1e8941be0268655067e090a4bec96708e225f2836c04b08b941ae32b805108c541a614c83e48d431a8414c50678c66188c38945558aaa15442e5505d80a236ca777c04f1ddd20f6276883c8f9b1f343be50518c960ce4121504b8c8e1a2a823c64308a518563218614a0570c3c1bf5027825e3d2a80cc04b10953ff633684b11f7d3fbe3368fed896a1a427e8c67b04b51fae3318057005e045c3f5846a9ee711fc34847eb8fd601fa154c33305513d6632a82429e6f0c3c20e837e9e4b18841204e5187fa3c22727c64b097219b43484e4d830604ea725c063039a0252724c04300ca36ca720c64b0481159e32485669c7316fc30542a9855208f26dac66920b936ce337864b1b5f3f9412d82430f9e09026d3c657048135f6021823c9acb17bc2af4d6380ce12e40494d4d8bea1d9a6a5c03b203134be33d80f504b50b461688b8f8cea097a15cc12f05723e8a428c2d110a12d0e2948703027526ee1d7842c8007000c697481f854e1a7440f4845882e10ba2d1c03909ba168a402c5fd0ede20a22d1c51b100e20147908f650b4520be02d8fed05823ff2397c30f0681164e33c825a866f0a5c31c433585b60f7c14a802b02760c7e2df85c509fd000e0018065063e11fc6d5833708ca016c41787d1184636dc332846b0fde1fc44228fb90b2613043378fd31b5a096c7f290471afa1cbc15d834d202636d46dc8d4d0c8e074c19a868d04ba1bc46d98fef1b61164e02d847f1b5e164c6d681d90226409c81f482f866e1194001831f1b4a20bc2608dad0e7a1cdc5a1482f9b4a36bc39a873b1b6e2e3c6da47338b86172427d44b39fa23fb2215c46509f90cde001831f0e6612cc4dd84490cfe20bc62784c31a9607643e88e4f0e5a393472884fd04ba0cdc21583bc9a9738e439a873b1c9e39345c7c6792015207e05182988e671ccc40f8da8937726ec72584c11c9126ee25b84b91ca520be417831e8b27164c6d7483993761374539481f863e12e46d74733800619fc2c9ce410e661f446db40e3883610ca001cd2f1b4636ac08988390b260c7c23f881f098212fc6d38dad00b63e043fa87b90cce0af4127834d0fde1e1407180e100061fb47908fc71afa0d4c79b481f84da36ba071c81f01c5296e31e809d00720a8405e8f2508a520e618f902b1ec520be25b8dac903f083441c824e8b27368c6d58113063e02340d5847f1ac607640e681d3105e12e425f8da91b5a3e043f8881f0fde1f343f68f210b26369a479c6690c8a1bac346482f905e3dcc7ac482f9ac607646d688f314b609b472345939b56) (ReplayFast.packedGroup 6 0x41447f78bcb177e2f3c26e852f11e60b5c5e982bf15ed2a7e1908a730c8a07bc0f8917504d60a046458be518be316479e90511fde316c6058c6109ba14bc094896a94e721045e8826b18c5296e1408c6c93db3ef460f495b8cde1a3249dc93b125e2494173895a925f0b8c178892e9277248449d82fd126526660269132925b02747ff49298c9e116a447c0bb124121061428bc2907f17242e184f8905f0274085882e9077016c7ff47f38d363df23f5c1ef03d6057a3f3c1ef03da15640d047b7846e0aba3d9c1ef03e23db23b9c5c90b861ab6334866d09f111be3db87f308dd18fe23f86ad0f66114a1b5c11909ba24a2190cc3b111e0f5c1f182b506d618fc19082a10ee61f9c02287eb011220ec63a917b023224a241dc2a109c224a41758305152a1b4c56347eb80820c8415087eb09c22ae4560883b18221254607483b8a5e30d23f5c04518551f9e1eb83e3056a223c1b5863f0fce0c823f4c09d021602f23f3c2a107ae0f8c15a8bcd09be04643f3477387ae0f8c15a888f06d618fc5e18321008a30ac0208043054218f4270865b1812303c3738ac704c2302c33a8d948cb7010c32d8089098224a463d810b02322144601465b8cb62ae402181eb13d200b463d88510fd626640a0814308ae1fa43b98685044a31423f5c0871ea224a232dc0430082196c3348fbe8cb707ac4f483d707c20d2432d8a9c86432ef4022804300822fcc5f1827917e219a4190917b0fd613047df47eb97b62fa45f7852f15810c865ed8be317d20f5c1f083208fa329cc229463f97be18fc08a82a100ee0f5c1f182b50fa21f9e09489288fa3137c1428c888c7f09dc31f46ad83d627a432dc149158118fe31f807719160a8444783d707c60ad40f781f11e7a013432582810cb608fc1358c5b1816319c27085331581196e1358c588c7f0a041b58669022a0a844478015002e0f5c1f182b507ba214412d865b0c9618fc3198ff68cc3138452d465b90a201dc1eb83e3056a048c6d584df125118fe4288669002e07bc0f88f3d0c963df431f8bff18d213847b98a5a8c7f0f842e38fdb0cc10dae4478015002e0f5c1f182b50b92170c1ee85bd07c2171c76d863f05ae0dac13b828505021f4432d8c55192a1ab463747d187c2171c5f18bf117ce1ab6325866f1fb61ab232dc5bd0b92223c2e185c71db60f8c1ee863f05ae0dac13b82850502196c16d83d7056a04548bd82a101ea24a2364c83f0fce114a356c6390cc308fc383465b802a005c1f085c700a2013c5f18c511896302433786491fb640e431c87071f7e3ff423f8c4f0fd636aa1b5c3e307ba18fc16b85bd0b8617242e38edb111e005400b83e106d6196c2248bc504f209d45e88bc90cde19247ed86390e0e3ff427c465b86d62ef415083d707c60ad41ee863f05b62f2c27080f5230224a21b5c3e307ba18fc16d80f5111e010c5f9804507ae0f8c15a83dd0c7e0b5c61e81eb0b86171c1b58bc517d209e413a8c7918d21f447e9834b18fe307463b85630a8a27b456180b512590dae1f183dd0c7e223c0218bf3008a010416b82bb005a0f5c15a836b17c6138449481191b550dae36e827522f60daa190cbf7069214cc1908a9e86d718f434b81eb13d21ab441d883f1082210c3f387730d92115c112865b0cc205247f28c0d06d630528c0cbbd02322f325e2d18100a201145e251819796010c6265175823604545f64fbd86d23ef281cc1ef03da06ac0db81ad189630641b4819e8c7f40e4611863f2072322c13b827904b619bc5e84fdd8bca4502624c1ad1fb918fe5ef888f07ae0f8c15a9039187a2fcc02286dd0c7e31342708a95158e0afc8ba8c488c7f011413c82610c7e138463c917f18b518fe130863f00821b7434b802d03d62a544f486ad158e0bac42089290ee6021c8ba8225133205046055039a07230f28bfc66f04b540e60f881ef1e7a223c021802d07ae0f8c15a9039177a09ac5f2825b0cde0a145f850398dba0a8481c84e10c7a08d454a8ac7107e0afc3f3845322ea2f1c24c8c5ea2eb096c33786f4a0732f2c1358c5b04b619bc1428c7898a708ac81c4bf398a645d45f94c53853a0a846295177888613ea632c1ef03e245fa447cc6507ae0f8c15a9177111e2f94130826d17c639045f8488f83de07c4150888f22f6137c79e8c5f04c236aa8bfc2410452189c015517d881e109a447c1ef03e2223c448802aa2f745ec26f84db17d145ee5f684e118e945e663d84bf1917322c1308277178d322e624826b178931ee63d827904da312263dcc5104c2318a632c3d707c60ad48bb81ef03e2319463d802b045209846294c7b87ae0f8c15a8bf3088231ec8bc8c8b18a545e63138240a2ef07bc0f8822b0056189c8bb8bf322f209046295179888231ec645c29d112213746455177a2ee110414f889122f22fa426d8beca2f311048bc51778c4e11048bb82a1112245e627084df18e945de1208be2a2eb0a7c5f1517382e2084211fc33b047d45c605d81faa2df16044bc4935926e15fc49a4e3b88e2040c71d469f8d3e172a8b6c22d04560b528b5c5d3215945a678a80472251459e0c98199005545962d28564a2670cfc8995163852a0b6a8b0c6b90d6618e28afc70f0e2218e2385c7170e161d0a8aec41f0be2066c7a5515b8bc62de28acc62d0c421c4a8abcf150bbe101c103804708c6))) (q (q (ReplayFast.packedGroup 6 0x23a40a188fa8f9b05240a288e48f0719147f7477d8452012401547738c9e1ab602584628c3718ec22943dd8d361bb436c402f98761ab43e683dd0ee60db405780730d5a1f343b9836d015e0f7403587cd0b92170c281869b0d5a0f842e383dd0cea20fc7a2828504ee320c6028c1f18a210ec02b810f0ca20db40578bf1003e003c017809d1efa090c19c833b18261c1c0d6812b20420aec07087830f0a1dac3f7877d0c3625b403f8c7908fe3ce241fc28514b51ab62e485c30d5a210441f836d015e19140cf869120d611d426248418c8a17242e188f30d2212d427c436d80920db241fc19f191619bc41f877f17b120fe0cf8c8b04ee19bc62b877f8c8a1dfa3e6c19f17851dce611827f187111460e3808e86db19441568240833f0db46128065033e02bc420877286db067c1348c28833f067c0ec836d0f9a3f6c7ad81d90b8607342e38fdb0ac617244b284508f9b067c0e681d90b86171c3e6851b0c8a12e456389648f9b1f3428d47eb823a02ba1b6c06100ca019c28d85c30b9225f20cfc5c90b861fac0cf806100ca019c0318c1b04da29ca0cfc7eb03de07b4057803f012a1ecc4208a8f182e06840cf836d107d2a3e63d8f45183209e460f4841855a2102539cc1f12fb23cc281483f8b86171c25c84c10abd1fae3f5800f007e02ba3f5ca9f12fa2a3c0b485c30b8e025404780af023a20fc63d84b9098215843f58a7304c2000a41fc5c903de170c0f8822b107d25f65478a9f012a25f41159178953f17242e18f60951f17242e1865104820ab47b080ae94e7171c2e181690ac2318462e8c5b1816150c29781b1138d248e49180bb128527b61f183d703d607c406780d300920ac24b6c48708d524b60f781f1045601cc01548b59dd2109a32dc0731fa118fe245903e8a3730e41368c2487bb09ac1428c62864317242e184fe827f0d4c54740bd815e2f7c085811517fa01845e140af864202f409f80af11e63222057c0af0a3604fc1ee828318d63f6c21a8c8f0e5a32321eec3dd027f02bc28d822b12fa18fc45a813f0916125c639413f916a18fc28d80bd0cea096c15d8bdf02321b0c057822b12fa091c32d8c73027e197c02d892c8cb707c40f7851b0456196c01580bd10a22f7c08c84dd024a21a232dc63f0dd20c8428d80af045625f405e88f317be046441c865a916b18fc28d80af045607bc0f884430056010c13c8c228cb7010c539463f8642146c057822b12fa02f4479885117be0f8c0f783d703e231e426e80390e66110c015804300820abc6288c13053a190c31f865b15721254649483fa2ee00aa05ec8b5015e146c11581ef03e202f4644883f088600ac02183dd84f236aa05ec0af0a3608ac2e481ef0b8607c405e804312d902f6057851b116a02f4115897d07c60f5c1ee82af107e3f4416d89ed14e603d41b54a7398f209e4626496d8056212622184f8817b0a6c42080bd12d921060218c64817b08ac4be8841017a125c5f8829d18a102f6115897d108207bc0f880bd1092110c015802d13da046414e84dd18a2396472249ed97c609e45f848b58b9202bc28d83210b86191433788b509f125b65f6829d1b5521064208be8800b1374002477f8de21a323b9cc2304ea30a228dc0af0642146c3bf883f18f619143b988b589721a423bfc96d0a361dfc45a89ec909317242e185bd0b8e2fac14e884893db17242e185bd0b8e13d44248279190525f60f781f108820114015496d87c60f5c28d82af064217242e18c7b201213fa462c95f120202ec49348b586420f5c1f1851b055e40223bfc3d707c6146c157877f0641210614e8c4c8eff11942e485c309f2402463d451b986607c40f78229015e010c015851b17be07c40f78229008600ac79e8c2b09ba120445b8c2504da09a461c8c290982414461a8c070a5e231228dc443185d02f6232883e800b120401c851b0b46201c002877f01791f8607a8122836719143758f5e815f21040d980af0f9a0c8209fcc7d027e30023e6c5c90b86114647984f8827f214462d40af83de07ac0f881ed17e22f446448c83005e45d4246843b00ae1f343f0829d18a208a479e84c718f2285c45a88b7015e00ac0268c13027e1dec03f826b050206ac0d68c6313da31b209fcf210ed604fc22847e197e22f446448c8322ea1f3402b848d005e07bc0f581f104ee31441148f3d098e31e450b8ab9116e00ac026823718262c6c0a0814900fe1f8422847cd83de07c426e8c791e7a09dc62841b3908230e419088f3064219140f881ef088629cc115802b005a19ec1f185c307ba171c7f18a9f1e3e3f447f78fdb05b6158c4188d2f12da45d40d9868d0de232420d9c47f036631f463b8c7f183a1b8c2a2897d0de232020d9c1b317de13744b941b388fe2b0c5fc8c971842137437180550366146c3e6807e958711fc4b984dd17ea2f74371854512fa1bc45fd496d8b86171c2b18bbd179a2f2c5e09181179e2f5c26e854512d92a7e190864514e619ec54f847f15863f8c54f8bd9190212646484a9f86422a7c5df86f1050231c25dfca730cf63f141904a9f953e12d41908bc9179e2f6439e874b17a92a7e7f18321177e2ef45e68bd317961b8c26e8a9f17052efe1408c28958f2bc42b14ac38de21a2a54fc6f117b129ce54f8bc7179a2ef453983210c8a0f8c0f783dd03e209a46458bc91e7a) (ReplayFast.packedGroup 6 0x331c1728b088a9f1c6c291857102ee153a667c6790e49331e5838ad69977106c78640a98152134c834427d998e32ec13e8ccea06f40dc6538dbb04e637528d8c6bd0ecd46be19e91289e0f3c1c21351ad8e36148c5e7c5e7179d46ae05a8d0aa11b42340e2519d8bae46728d4cf9b001e3e327edd137007e3f6a8d3c5df22520cf43ae51a5830a1a3a8d1c5d707da46760a181f8a333329c08d8dd0a307018403282d4a2f71b5c7f282d48317062c7d2432f87be0cbc1585175874a0ea44da4b07960e42a61808b7c9ebb0c048544ef987fa0cfc156820a960f460c5838419051e3ccc35b86bf0d4a43043b083ab005e3be4194831322ea3d9c7ae8f62a2eb460c5838419051e3ccc352802f184a43043b083ab0762041c16b8f99233a01ac89b919922f53cce1fe8c1f056216f419d875c960f3ccc583432987fa0ca48ba4f339e662f1a8d0c14322693cce8c183db08523ccc35e8b069e670ff47998756a3073c3c8c14fd187fa08dc7e8519d851e19bc8ce8c5aa33f0ff411b9014a33b0ff47b388f304720ac28cdc41b0861466603c89d2935b0e541d489aca32f19d436c519587fa1c4435f8756a327323c36c4bbd8cd62ef43925191816a07da583c2eb060a2c1a8c7c5c1231b030c055518b84d233228c4cc830d1d461e23984fca30b1ad4630cc610c71460e1758b08a303148c5e7517b99623be413c8329194545e6187837aa2ef16942258eaaa2eb0a941f2517387fa056c0658202a2e3023c89b80410405087e0f6821f043544de01f808ea26716dc2dd8502a1030ff484051079ea63e6c15a50f188e243262f784f8a1730f7c15750ad993a046c69950a985d62ba2847c03f01213bf62f78efca10308e43238342a0cb19e4035825aa0870184821808ea08f018404990438022041281fc52b0b9540e681c827b04de368a81ccca504c6328a81bd03704e209bc65850379b860a1c6525023a1a244d25dec6250d19061e0c3902317793cc62f98f4b1e623baa811c37f0cf2096c035821aa02b00fc157500984722b1a7ffc80b0f2d3ff616d82d50cea3fde0328fe49fb700640674b8f80ca2e3a358c28f0d6130162108ef88d771aec60246b188421ac27e8c0cb055d3bfe2b98efe9ee743547b94fbda0424354794825722363ea603790229f173f3c2b04f83a24e3ca412b806f0ac93dce794911b09f93db62058391084d3d861dd8dde9eb70f7c1a44f49851e100435e875d1e670cec15846b18da63cca357cc831dd5185e35886170d5d3d163b38dde9e7b17bc41a46a38b921a8a607c3fd181e0d02798c17f19053c7e2878b9e9e371d748af8297852e318277ecc5d0ac13bee2cc8ee988e21312770c74d1e06457a76dcf0302cd39663a583449c8b0fb455c4dc783a23d2a6d3c47109f936560c684770ac934be1178c5e992f094c7894c9583122a3a649c4e11cf532463528e50991f0a4c1f24c8d830a40da644c0610125320e07f8fa89903105410a4c7f8202405263ec1ef06223be207bc0fd01ed31ee11b8159068d306e06d8415183531e6698911b1b7531de2e08c1898eb08dc7c64c7382a6056c0154c718e121d0a637c40f074e22d45e54c6d881a103c5234c6b82e606fa634c3df07aa0d0a07bc0f70055319e0a8802a98cb0c4c3834c6386860d14026824098c3134c3514c5f862200aa62ec5c509f1316e16b8c5505b50cde785833707c93166207840b14bd2b8e2068ae298af01ac7ed4c5580d63f92628c209040e011c3954c4f9b8637243968dc695c7102c5714c4d86260f92625c177041d1ca631286210e5130f61898348985f303c1a44c2b87ca3c2c1498638909311144244c1f87fa307a421c8b51e9d1b1e42186c69853019412b4c25851e0ff40178efd055d308e0538298984308dc1594c1f8562307619483e49837179c10a4c1985261a8a60ac1771827179c1094c1197e6090402184cc981f0f7c15b4c0d8d961b3c31c4c0b87fe081a604c5ef09fd30161fe823918070a3c15846cd8d9a1b4431c4c0197ae43222d1c4810b4520fe24e883e8c7f044c31f4bff8b9e43c25fec65308b52efe2f18bbe925f0bbc4974bfb8bce45ca3c3c10b0cc118561f890ac806f00dc30a47498b16410a34cc7490f0d07a63a48698825b07a40964be987e62fa25fcc03d208d0f7633883dc8fcf01c43f3423f8caa08fa22ac03b08a92fde031908097eb100c84742a980920aa25edc41b10b52a3e2f98bda848b1944122433186622a3a52dc65314b524b6221892c97e701446d34bf187f6441a5f7c5df226d20d6039883497db106c8a84beb8ba2142c2ff4be98bb245c25f3c5d9084e3c1c8b84be58ba60fc42c785fd103645aa5f1cf391df60aba5efc20922d203425eec5d722792ae62ec8ab897b71084081822297b3100c7704bd7819244325eac16f0c052f4e2f185d30bf92f460cd9064979f3d241094bcd87a20ac25e5c5e702e2084a5e4c0f302412f1e3b08f1a978b17cc5e0c0f31dd52efe2b68efe977b061c20f837a96370b5c16d80a121712b1e1fe90a906852b0e3bb8214957302d40fd4a9f8b022d721aec5d10bfd091602482ad04890d6e1ae83c906b52a3e098870094e71944155824094b7013c231497d80c604bc0e381a48efb07bc0f8877c92db155c39347eb80c21faa472cf8b015d210600f8f82907f06e479847cd8f9a)) (q (ReplayFast.packedGroup 6 0x48e2649cc931d1922e62c5858111714a2e2c585770b022e1a138ce0d1b8209c46e94c67808e319a855cfc902521dcc2634eb38f3e2fa2729ceb31d82124c6754e3d87fa42aa71ac1331079331e66380d49c63010463380949a670c441a44cfd80820d22356c1290d5a131266bcdc104c236b252cc3a514b1168e6ff8de51b8237cc686805f0b453336489928a99334a249484c1d9fba4a2a49ac94906020ba449a410d983a043464c8d0a84ff163c13f4c99821232b2086c10d02223262660c067197b010c0494c9d8f52084a60ecd3319fa045c64e49c781a63d444ba836a8cc3179489f821286731bc4336869108fe12d469a8e0f1a1a19846f24333816e02cc4ed427f8aee271a13ec917017623da13dc043191109be1998c1c84cf077419c81e084cb2fcc93684cc84c7098c137826504ce09fc13e426f84c60a1c138827c84cb32f41398e3084c709bc132826304f609f2132ce6104ca335a137ce3d1c6a09bc6604cbf9ca632fc133827f199932fe65f82731c65394e7298cf504ca39ba617c3fd0096013c617529ba536342c08a8caca537046408d8c9896df15dc2c08b6ea53311f4316852a9eb73e4415982b1008e3d6a94bc1890b3215821b5ce0f1a1a37fc6f282a106d545e6034806b22f1249e49382e31269249e2c58926a52b4a4c4924c5f9e16317c1f24dc585820af46e2497592ea11c44b0c5810b162582492c92515220bdc49952938602248256fc68908c5264e2c785811325244e7ee9287082a104c56f490f921e0c04949490f921e0ba4489529385d6290a945d28b2523290c1708a3895df17942078ac29563160448c49b18b1e26c24cbca930b1a265a552c8b504292a7e20a8fdc94b30e5452c49578a26143457749498b162a7a1abc41106ad24ae2c0892a921b25244868aa515624a4451c490da50e0c04486494985ea0bdc4a4895712264a462f3841322814a3e0648128a51b37041358cae936316044d8528ba50e4a2617482f514694a1e2f2840f22814a162e28502938f16044e3528390221802490c2e905ea2482940c58f0e8912ae2c6807b0a2612aa2a5c5e30a9549fe1cb8948924b0bac1708924a4fb03cc8a942c3882a079c161527b8c6e189c3895279883e2f1293bc40f15152f060b8857d082a2f0293ad1590db13e7e7b386691f3d49263869248a4e715f4938c1711783473c5e543558be6106c5e042c39dce1f0c3e5820f05860d52845cfb12116080a923c3e506be0b5276dc1eb0bbe3b6a1bbcf4306ed210692388410c7149be06589b582aa080a1b9c3b71bbd04d61b98134934f26d44d3526d8086023a420c841004a0412935c4f5098504d609a870306351f1620987c4a13b0fc42eb909ca4d3063403081e0a4cf0c145dd526580de3cd2918c141246143ee1198db8a127424c87d8756a4c734147d88da4a4c30c2c924525f87d20c9292ec19b151d496e23d8074a34b320c8d2802aa4b31c543a15257828a44d21e7c28b07de0f3a92ac4d30d81494e1c58324a4a300440108162a49f44a48b48162a49b10141f2524987e24922925c6811c0149269009208a48f008c00e8104a48b1c6c2b88742a14310448504c6b8afa31aa921cf170c291c163828527063549061c39206a47f1af48ff8756a06b16dc81a523d8a521c1a91dcd050232374291cc529027548de695811519e505f669c81131c1505e618c83e4800f05f40038178a46b11c426552338d7a0ac2918c145144948be1cc8f070c2948060a49200a45b05840a18d4ea45700fc0675229862a0dfa913c41b244b0fdc219522382862caa910c171037d26d61cd83a11369487e1fd842ca43b05243868324934f2c5c1d389a6a4371bf48ac8724a433106c5e351cda39a1e82165c39b084d029e16580a6a42f0abc906c6512419485612882d4a4270c541f252118092483e3258242a41b010c121520b8c960aca62ac66f18a948261f885d7029207e2903c40b084d30562098c14a40b1e7c0fc47c582ee179c1ac87c50425480e20c842ea4033c5c19251ff856a0ac48fec0491eb1331e0238348809b0d0c02680d6976f01240238340960f1c6c5db4ad5a152331c8fd8b0715a947ee20c8bc6a3f306a40ee51f78be63c0a8fac00f02bd47ce200801722be472e1a2804d0685443600c800f01a12fe63438473098d26f61ff89bc9713478c0218340939311fc5fc49bd82ae472c8864591937a16442c48b88937b27242c289bca3e30fd47c351ef989a18e28f6c64b0c8e0d1a8f5c4711f1717bc7c55117a22e0b623e4c7c910a947a614a910ea3cf08b411582d6a3cb1f141aa51e38682472412051e18daa1b5c31c51df832e064401551dd82062a3c8edd17b00de0b528ecc04700920d1a56ac2f7060a2b528bdd17b05b5475e33a8fe4a3ab16ec26a8bdea35f2d5c1248b088d4346bc5f740a7814e1a825d4c5891751474e3cf913ca1471c6c85151d18a4e172a357c5f31e061aba8e7c7ad239b1e640df50bd89fe13f426990bc825b0c3409651cba39241d41a051c9868219541a251c78ffe202c27285b30a6947163cc91c3837e460609e9128a1bf179c2b9918098c70d0c3288c628497093412590dea3830ea403c81c4a37f17c411151bb8bae46ea8dec4db17f146ee0a185890a7946e620d8eea837b01dc0de51b78cb613f28dac41116ad46ce2f98ef0998f) (q (ReplayFast.packedGroup 6 0x9e2008c11004e44ba8dcc0cd0be646e4965cf2b25294abe770875c81a3008400980d0a46b13fc27e84d309aa19b495380d09e63138468540cd8ec20332785c13302bd168e1308277199503fe8358ac6819b033407f832d8dde214481b410584524b2a07fd23507fa033427b86cb0d9e13d436986ef0dda036436d91a71f22131c72080ff020a46a494d80d9259a23bc19640ff87fa17d48d38c7507b603fc7a585a303a2169263ac3fd056231d415a45a383da0ff48d38f331e163b847ad823705464a6c2d188751e613d6e1fe8f5a8b4708e411b82a31b5e4a6c2d14f9188820ff483582b11f220f6c02792aea59f177c3ae52358ec20334369929498234a942ef84471821168e47785a29fd7034c94f4e51a3b23e3250bc50d0a26285a236c46d246a23be2c5858f11dd393624f8e9e97cf0fcc5f3486790d214144334935888e18dc31787250abd03363b080cc91fb31cc103432d9c9a37fa081c3ad08460cb2066c8fd0d7a033406c8feb05ba39040818935259a04162b58e4d020924d61fe80fb051e24d472852cd87fa441c008806904ce3e42081c5f51fd60b7447e86bd07fa033407c81030b3a45441ed82b5126b0ac402480ce820703347f585f302063bc488d893525194b261f681fa9fd723f42fa86bd019a169496492cd0dea17d42d28feb1bfe03ec49a52cd8d7a0ff42ef91290eba0cfc158828f126a37fa965c22d05613fae2fa85a51e8e32b46ff8de312c220fc94d8feb1aa94b262fa85a50dea3d1c9638caf02364b12963cb8112c12bde2e885cf16cd21ae2e885cf15ed2196432857f10d54aee95d8cae9c9b4ae472652c59bca32bc707849909b6257a726c9730a0a24549438950924f249c4a449f18a4e39324f3c9f113ce0bbc4f249f185f60b944f852b98a2614345c2513f8ba2173c4b548fd819a1d8489f82dd01a64a6c72080d9252a040c95c88fc865b10040f585df07ca0cb43ae52b9a572252262ecc5d0ad1349e14f829d1a4d2e06289850d0b022e02961cf3908b61db43298346a5834b04140828319e94b0666a82851d2144fe960913f0bea03342d280d3253625846e98281195d4b061ff85df18a1326e64d8ceb022a348a95fc6470c960d0a64dc11b0232326a95ec9690a0a25ca95dc26b050a39ba4cbc2eb05ee265a89fc761019a0eec18784010bea169489f894906024ae617a892aa27f30d46579295083a0f94163913e9d2b3c548b4872a9cbf28545b680b512b936666cc8e9506a6397a404c8090fb14ade0a181bea56b24c449e82e312b947de20b84191e5139062e98c2f8ba2173c50e421980a230ba10bc5770b0229fa066c0cd042e086435e86f507fa1af4309875d0e1e1c44343832f1c823e341fe82b51ca20f6c1f18293185647dc4204e4187fa184c3ae832f0e1e1c442fa81eb08c613146058ef7067e167c15885ef07b63902197c3fd065d39064248c2a819b085c10c8613019a131c20092ad0eba1c4423140cd842e4ad410c86f10d0e1d84066929b0c263904200875d253e0a5c438887522bd4ad61ff82170432184c3958208919b15dc2c088cca56315dc2c08bac921b1af437a49078bfa0c26848882a842f08644868015001e005c95884c70096013c0288761042e0d1c3a586f4842f0e1420084cb0ad6036437a929b0e960d24184830f06260eec8b085990e4e19f412b8103042e174c47ec91f250e257210bc8f7120e085c47e52b18432184c378868725620a5c95352b18c2600442f98ed9254f005400b8fe3880230468af875c921b184c0ad8c0a84331d84486802d254e11c427984ed0802086437a86a50d7a1ae43a8874b005e090481f8c6308c60d240eb84cc84331bc425a8fe300da3e3405784010886086494d897506d6394488342199f1a040c07c821904ce4a7a10ccc8d04323c2a486c02d08e201b40098159121a0fd41d889bb1e1a076c20d81a8921b00b40ac92a708e213cc27680d908024ac437a86a50d7a1ae43a8874b005e034c81f8c6306920eb4608856b252a040c94d890d2567174c2e78904a56300b40ac801308e211cc03684430de212d40f181dd075a06a40818219252a4abe00a82371e660a4c8af8e3ca07f0c4481f402d89e613b4238847f0bea3f2413f8caf1bfe046c01692ab1e754ab635c8462a5573f8c95580331bc900b66578dff0236100461a847f002600b495586f5099a1d443a5804f00a240fc1a452ab8db61bc47f18e0f1bca1f4626d863d0fa140fe189903ea54f0b742fa8fc9254d4aa61ff8d2f068a0d0c1148c72a54f4a9c9548f3b8dea3cec26652a988e213cc27686f107fe44bc2ef815318154a9e2fa8fc902b60ffc95386f5099a1dcc10152a780260ffc23884f309da1bc4897c1eb254a177c897875ca54b07ac2ef85ca9a1b05a43304863882a198242fc863074e217a462c0d3195e37fc6868e0d2536129446252a3976e035263cc3bb1227244c52c8ca704d631e2950c65120f939361888e4ca27f09ac6e04ae78bca44fc108490f85660ac47c883df176d043e087811319591cee39d8dd0820b1804414879f104e3b9c06c890f0bca08541df840f082a2b9c4f88ab912650046008800f02094a7e159929496b714345ad4c2b87fa30aa4c5d29f0b1a15fc4c5529f8b1e261a94ec80b0a6940e681c8ca704ee3692948c1e303c205440d452398302) (ReplayFast.packedGroup 6 0x110c31786ad0d211d36013812701de04a4200874d0bde21c442488650d7a041486d48658e9a1d8416e836b004e04a409380a11c8203d407980d901aa011c02581e31f7a3ba494689491932219457748ef9e0e07ea3a6c76106d6009c09482dd024e028407980f5084603bc06c929111de1bc448380d51e660f8c151874d0802041496a8e3d0b6e2124633474d824e03cc07780f52522446c323874d067a077494681a9026e20f4356928a920f004c02391f891df1bd435e88cd9c824ac4666487182a227c2432c2e905ea2a542828a9286d71004013812905ba049c05080d901e603d40778e4106d60c3c1d692a30d7a041437a83ad08020c3c95f86a30b32063c43886908d4717d4200830f257e1af42b5859d096a1a1c309825b25aa1c3c82c91851e7e1024066914111190dae3b082dd004e390409380f501e603642b5836b0d7a33321b5c761004e049c07980f508460b7472080ef01b204a42b5836b03ae1a8c2f789f11092219466648718bde19b43358c5c90cb031c7c48f328d470e1437a85f51c82167406684b50c264b54384867f0ad6241a1b5c0270ec2049c07980f505ba390406c856b122503fe07f8e5b04d6334a07fc281231503362f285e31511009e07f836b004e03342fa86cb0d9e1bbc3768fc90b4a40b426392d5254e3e4a07fc2dd01fd08e606d8a9e81ff0dac3778027019a043c07f8599257a233207fc0ff06d61b4c06685f5021e1bb489f80270ad613c42fe88290f3e219436786ef0b3a08e41d6890f20d640dc263807304b513c62f2891e847317d4013836b0dda24342ce80cd01fe043c36586cf0da61bbc2b584230e4e23bc43886a31f223ccc86a84c707be0f8c7b1844309e24abc19d82390b721c1c615490d86d61b4c3778ee5076223be86a9036918b103c5e546a3a566247c43285e522910dae1b58027019a17d47e484fc86d70dac06686a307620eb437a91170d7a4a52432c93112162fa44b946a386d6033420084fd0dea1d2c35e8c63061e401481b446d81b632021b5c027019a0c8425a866d206a1bc449342598bea1692013c259004e033447786ef0d9e0dac0f0810f08da25844ba84ca88db30d495d806f20e10dae12c88ef0dde0334087846d2581099648683fd0de20c8481a8105088619b44628fe307c61a8a12cc8ef0d9e1b4c066886506420dac0878265075a09644b092ba84cb0334477886506d60992477c0cd09fa21960668865138e1b4c32d810f12ea4aea132c0cd04ca043c36786ed004e23bc6ff8f912589271e432890d004d219622180cd0dde1bc4336903510ca249e7df92d4918b1bbc81a866d0de2110c96d8c771fc5219601383fd0de2041406686ef206a1a248c286331fc50dae26583218dde13f2132c02707fa1af48d341578bde1582013c761004e033443282650642078c0ab810f0da60dac49388c4804f219436586cf0da61bb41b584cb09e213ac0134865819a0c84132836b03c6055c43284fd021e25d4462486583c6056479d436b819a1bbc27e866d04ca0c840f0807108861bc40f1815702a2056408789c708fa302426a92c301a600ac432836a938f11fc4ba8caf255637fa499c5bf2509157664e85fe867317943ce879f1dce20a410a81130bfd0c4e117831284cb03341328339021e23ba19cc26506721bbc0668dff021e32bc70684a512d1099619c86cb0d9e1b4c37786ed099613c427580271dca3ca413243398aba0ce242fc58f0b1626fa2aec0cd04fe13f44ba847908e2043406983ff206a082427e91d5221a302423e433986720c849604339819a13f419086f10cda0ce41fa842d23ee4a3219cc4fd088640d42008d35021e374c70882c110be3c6c47383a712650c4e1ef831318c1043e08790ac864303341908339205a1d8436986ed08024b548d3833b1fd50ce619086d30dde0ce41d883ab21aa09942ae89979c1a09b46e0455d932e25d2132c47108ea099413f8cbe86730c8427584f10d961b3c36986ef0dda100401391a701a6231494d8974804f11c4266802701a641ac94f4321819a13f419086f1088603343a583390aba4b1c466ce01050a32b22aece0d050a32ba19cd187187a1332190c321019a1bd420091a71e8e271a190c0cd0dea12c42ae833d064216dc60589c686431bd42588689019a461c238832109fe16ec26992af246a233464d83388abb03342ae896d8b6e4b522aec4ff0b764b5207fd2d90dde46e42fa80cd01fe157436586ed0be625b4816912e92db0ff437681050d961b3c2218fc912da2b1e8af83fd020a2b1c1a28239259925b60e5868e8abb0ff437681050d961b3c2f981ed255e3b842dc85df205a3d6c2218fc9047230341d6896d18c903fe07f92d923720ff437681050d961b3c2f981ed019a4abc77085b90bbe40b47ad8443047230342ae8c6481ff4b6437791b90dda1b3c36584cd099613ac96e85f303da0ff40828ee101fd4b761fe81050be630447c84219843211728c2c63905264612487c3fd121d4b6e35e83fd0cda13fc08285bb09a64aba96cc0cd09fa46e435e80cd0be607b427f85bb09a64b5435e83fd0dea04143368ee0a55b188423e4c3d88024ab48358015009e30f48b0455d8aba087296bc3f303f14b56200875ca5a70b9455b52d185f62a62966c31318194abe20092aea25f10040f68f030eba1c443878f7d206d))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6c3e24cbf8762026265ec5f1252d32760f585df1e05326e18783ab0689326618783ab082e0dea640cbe918f3206c30048698a2e21a263bc8290bf12b1e2218441158d239600f801711c9319e13c82611cdd318629888c098bb106c8394c4b87b60aba61ec4191ee130762db8206912309a47344881910202d44484c11867e0aca2aec5e5082615724afc95f0c012a56313862f0886110454a4bf388423baa424c5eb10912c6e2f585ca8a63110c58d8530970712147004b1b88fe18bc313869095ff110c2208aff1bc2122c6f34aff8902125c6fa4ac7811a131254ac68d09852a4e05a9094938f110c22285f3138d27c63d0880d0a6d271e07984fa8a6714cc2fe498b89be37a2299c5e311b1115e299845686cb0d94814462b8c4218ac360454380ca403a2a0c3f9214d00e631e80388a63262c7068dff091637ca297c52f1b0215146fd452f8a8615046c5452d8a5e35442968d5a8a5f14c42978dea9317262c700848f1be1262e25084891be925d613c82751ba922f62ed88bc92e30afc57f445383b20252228c06308a100e601c84528f731ee412746ab8a021aaa0d2c12f03960692229c4e108a522f61fd88bc92cf019465e446b87f2080a000c48109b618f4235800108a5257e7a69206926b050c8e6919c924f0e4c90349138bda106c7a546c9867647f211ac4e100721b2411a4225807a0892487c90f12ce14144b8490f8a2614345c1490d8a22145c4af490780ca096a477c01b23e923461fd8756919b163c30048c382de104c33048bd8ec61d6245dc3fb0ec610ca45cc683072a1d1a3c6c3f7137509962138f4d0c01040e1f482ca814f178c2bb85fc805b01ac8bf4027805a0ffc05380270de2469a013c02d07fe029c01386ed234d009e0168761004e029c08186f50e960994486454f8bce153a3a4c5d9232118fe02d863e8dab104c62546ad8c8e256a351c3f122d51a5607d91e886330c6491e42978daa0a5a1ebc3e3005e1a941eb82b4866b45b419a46598bb644222e4d1e716350ae603482b889e710e43c64265818a02fc37a83ff07760db41878349024e054c07a80ef18a63d8a054cfc9015100b605383850206009c3b084f3025202b435e8e41005a1bbc36786cb04ca049c07984f510a2132c32c426587fa04142fa8fc90b4a131c220906b1fc60ac481683db10a21722016c02709e60ff42fa8761014e1af40828103025202b41c282650dea03cc07a80ef22fe1a543518689005a1ab2351ce410cb3196494646958b3e3f242d285ef1db2184c34388491fc519664c989b1081e15d44c544f3804e04dc279457587da23ba279c4f3004e040c3b0812701ea036405383851362264c2f2840f042a3b9c3e9842707da0fac17489e489e7009c08185f5024e03a407780f50252196418786950d4613cc377917f19ae3f242d2859f0c261a1c2f780d50aea4a9a279c5f50dea13d442884f28d47012406a469588021d2c1b68cc68cb31d8408183bb014d188e13c82611cd505e60f781788b933d8c28d82a3854609ba2bac6231fde3b62279cf6317e64aec054c4c70b49029e01380a7251e02a43768027014e040c09480c709e6007c00d815f120d13ce05486ef0d9e1b4c12d9036826f03cc09340a9804e029c94780a7004e1af437a80a9020604a4063846307fa041413280ef09e615ac13f8ee9026d13ce01380a70d7a1bd42fa876104ca03bc07a917f0206390407983fd020a036463c928d0d463f242d285ef21e2184c3438ed90b924aba09bc56b0d221d24317866d0cd617bc77e90db026e157a054c6472011029e01380a90dda1bbc36786cb0802029c09384ef09ee30441159036814f02a437686cb0d9e1bbc01388bb01d2029c4688128865b0cb406a4313881a102c57240a9804e02a432c84430252049c07780e909da13cc20083130bbe45a489492a511fa455c954857502a61bfc29586290e963ba434886f486270c4c3a591d901a90c4e22186f50cda100406a92a323b21c4418946598152040c01386590de21d2c34a46598dea184c96a8647080204a427e80e901de03cc3568659181615d4348465981aa4a8c00b830f06263cd43378efd0e924a322bac62f0c6231ca1b5ccdb092e33d2196c02102bd02a60548027020617d437890ab0b4902a601388bb01ea03cc06c856b020617d437a87611f92100430985a50b3e4b5434386890bde43c438788491db2172418986390152102460e85d10b9e230a081c02706d61bb437786d30d9e1b2c45e832d07620eb486a84010206041409380f301de03a427a84f70846132c79983e31dc2196449a8575257519660948c67054638f2081c36b0dda0cb436988bd0d961b3c37780271176036407980ef01d213d427b80a70762040c72084cb075a108c66688cd117221c449a802b0cb204a2486c129004d241e20081050d961b3c56348d188024a8c06a83d90cb122f61b588bb09ee009c07480f30d961b3c36986ed065a0ec40eb83ad025244a42118401117a041479983df07c60a8c7708348917b1bb436984230d961b3c37780a701aa19662008017002a012c953804922be16f432c91ee865b0dac19688bb824e009a2bac575117a15b445d45758aea15fc4684865942a1d3655b8be916d90dae1b582dd0e9a0eb40f18151061e009c09380ef0252028420092a30d7a041437a90db257e) (ReplayFast.packedGroup 6 0xcda2e4c0170b911fce00b87f291c7005c5ec46b5802e1ad2366c0170d99237e00b916691b3005c8b048d5802e457a465c0171fa922de00b90da9167005c6004335802e0cd215cc017057122ae00b9054914f005c7c44639802e3df20b3c01702cd164e00b86388057005c015437f8b260dfc12b48a380823e72446c0652021221e3378ff69107136c56447238c421c8a19cc40f07da174c19c81fa9103050c0fb487f802e1074147830f0f9e31f40f883d7176e00ac8bc921490eb0f7c1ea834090cf005c0628dda909335fc65381ad1a9d1df600b86510fe5111600b877d015d110e0098fba813f027c658826b1b85027e142826d194900961d68f36802f009400b8881111a212446f809f088623542e7844511b215b494380d909f9111604f844521e10096424802490831f6c400c3ed124d1d2607891548c6f20344004017802e22ca31ace55105118be07884211e59189e1f48399084d111e1f5917c86ef108484c425f8be220ea108c499090232aa00fc4dd1bc1005e22380171092237c04f825f06ee2a542ff88271dce084400f88c1111a189c6e288a28c4f085420a88a28423005c10890bf110e097c4468377088e212446f825f152a17fc414879f104e3b9c43f8f4f0d4622ac77288a6888f084400b884911be17342e985d117ea220a1bbc8b711c6212446f850b1195097e1aa821190ea097c42488df0422174446542118e923c6c42488df0c4e2a541bb88271dce084444643779092219c46f42119092237c2f2809f002e3e6406c88c10e9207ac1fb8443088e0854108841302d221fc4558bfb11b217bc1bb85688c4f027c31a862f0c4e110c31b884109f9220604f8443088a17cc27c4869882e22023a4c25f10fe097c42488df116e163c434860110521e7c3a448cd8b1e21b212fc017013e097c00f88c084bf228c45b82f311c5007e00b809f0c5e007c20c828f11ca316a00fc0170c5e007c3c6825e91831064789487b81920aba433c09f088a17f42ff887b21e2219a45bc017013e1af43b086f691331e7c41488cc91030eac8154877a3a620a2430d04504ea09e41308e608c7b02cc68945318bca452a261c0f505b111062c785fc80530fe44dd40179092005c012c445013e110c27c85ef0a62230200bc627002e00a401282411b550096012829f1131009622086350c4e0094360802904f23b1a220c0250c4e18bc34640258ec2130c2208029002e212446f8f5b004a03545f98ac7002e189c1208dab004a03546958ec5053a163c43b44c38ec23d6c00b80290c4e09046d58017004a0354695829d1102218211ac63d046900a6221809f0c2622dc261844521e200a47ad8849193922de2618443013e13f406c844509f217cc2f090f1005215ac42488df002e009406a8f91116e310e0468128916f17f44138ee7116d2fce2608128916f2fcc43f44c38886027c27e844509f217cc42488df0c6a18bc3138637116d110604f87610df100a62208443098a130c83f884911be027c31a862f0c4e111431b84f909fa17cc01488b790d247ec4204029813e111422184fd21e2212446f8029003e005c01280f518a622dc66b4849813e21225f9c88d17f6236257fc5a31b55271e2f6841f1e95231e0ea8206813f231c46f809f0ebe231c88c88de91cb0ebc78748b78ad62b1c43d486790ce143428988b6918f027c46388b30ec2239404f88c71166232c2e884431c16143443a86d3138e228c446841515fe1bac5f98fdd01b240b488f4bf38ad6163c563887e95ff271c4468443088a110426184c70ad6023443f8fdd0cc203640b884fb0bde2362472c09f1182232c2828e0b0dde2bfa463c09f0da60ba4451484587ea2112436cc790d4520ee0788bf28feb02b409247b989ba136c687476f815a048a2e1c02f0dca30e22a3cde31e62380a299c08d024d13de3dc87f4813f18bc04f847f0c4e1a2c57f809f8c6a18bc47285eb11be13dc2f785e10b6e1b6415d88c70ad6110c31b886d020e32747c885c31a7214cc6238c431bfa20a43918e2f0cca20ec04f876f0a8e23622e1c6350c5e23942f5886d0db213dc2e18d79080a049c3b38c3d04ba3c3a6bcc8e50bd6231c2db85ef10da327427b8017004a03540924c9d8c6a189c20390bf0d821d747b8859e90db18bc31a86d911ca16dc2f588df09ee170c0148637004a21a4436840722522f7c1478e0b0ece1064787924707ca0cac18d48e58c5e18d436c8443088a13ec64e80f511ca3c0c2ed886d11bd1d2643a88cb110e235443f81430e9131860a18d78952b179444648c7952a3182436c869004a005c0678887119646ac43a486990d221b428688c697070fe421648698a1621a257fcaff088611046f18b831be13cee1f8893489af135c402490f88063cea486c90f0a162432804d19d028642327f5c70d21da109a7a6cf4d084d14c62ce85309d673acc4144fdf8b3e385a3d4c7a90bf53efe0a081be9f23174c2e888829ee33bdc93d487b8b1e15dc43d4f5b8ec22fbc313863722523f7c04c4f3b81923c2278dc5f319393c062eb8ee18e1a3c02735c5df080e39ac8774e87880a1af43ab4e6f880a42da735c6bd17bd39a69048e3da1a214e2708c44b1bc5356e3b086bd223d300e35e8c02908b0eac4224c9b87ea326a69ac3531d0d336e2008344999b0e946ea4cc7890e32c23e2c30b071a)) (q (ReplayFast.packedGroup 6 0x357401d8c3f1c9236dc0c0824b1a6e3444704802d1bda137414e87e9024a1e0413a87e31bba00dc1a584951c29092e0c08d11187e39246db806522fe00f46ae88511c4e382414e802d1bda046437180051bf612e480680f5049638540ec8566849712548004181805a37b461f8e491b6e190c032917f0cde3fdc20e834d007a357401f824b10a20b1c08e85c91ac6416c0478dfb08fe13040c08e151b16017415c424b9a6e00fc032917f0cde3fdc20e803d1c12092c2298dfb0972415c19a44539b1601640168ded187e39246db86430cde3fdc1a68065007a357423284810572385426084530d8d0ae629784f2849730fc7248db71fa6159a01ec66f045630fc01e853f1eca32dc12580651fee01044b28e1522fe1074297812f038e11445fb836f00560ae477582950b820f9405581ff01ad1aae26d84dd1c4a0db4688403d8fbe41446db803d22fe0194355403d9c1200b46f687df20a236dc01e8fd31b1619bc7b28cb70496150c0e98e1508fe12e46fd805d08d21fb479091bd1f8e3894715877f067a0ef42a081609ecb1f7c82880308fbf1b1c65b873985023772363cc3f1c921f7a2b3c2751bb900b639c8cb7005a387c3638fe11b9100b625f802d0ace41bc71545678ace1ce465b84bd09611ce613b87388e7f1cf47154739a0d636da363d06b0caf09846db45678eda00b2258c7391c2906e614186c6805b159c6db865709623dbc0168e1f096238542b38db7037210d439f41b98372387a39fc7391c5512c62588cb68acf00b413c8e1e897f09e46db44b1805a10ae1428e1e83731cfc70a402d805a37ec2b38cb7096200c613b8db6805b38240168d3700b619246ae8113085619a43488465187e11fc25f84bb196e3854018826b0372372403f87791eca11a4297806f1fa641743efcddd04ea36da215c42b005b00b4030806b0dbe32da363c4531bb912c62588f38805b00b46db86c7196e30fc82e86df84d63722363c4bf1e7100b61308dc9005a1b1c13b8cb7008a024a363c4bf0d5709dc65b469790a2389a016c0f5005919762408e088003136c34b86df0cba18ec36380010d561fb2363c6970d8e1f7a39fc73f1bb946ae20392ce8eab191c3228754a34f0ebc3934d7f843a086c2db8d7ea2db0da41af813aa28307bc45b83d69efb10748b6841d051e0b5412884051efa22dc0f792129efb101420e828f07ae3d047be4f01873618a20d8c3ed0fa61f54773879f0c0606c40fc4eed88263bb2440c5d7110130160a48f00911b07b460244578076115a228c04108a11a6e8a0869a8497130444642258c860892113c227049540fe20e92468d5f07b4357465987f619625ecc5ef17b10866494821891fb0ffc47e4c9d976e32721f0c3e1207d428e1cb90a298d70e5c6354015802a47ca8d2c42123b9457e20b8bc68e0f0c5c3834f4da0de0aca314cf4d0bf9041631484050209225644a915f112a1af4314487b880621ea7c7c59b1f1d46462ec8574a317166c3084629845208ac3148f62a31310a44304e118a0e3842082c6bd020946162f28e550a2e1dda601c405180545e60138ad4a2d70fc455c4ddb88e2376a8b3c5951ead458620282aea25f0fb42ec81f8a1c315b43304d0f8bb63e3a609cee7182534062f68f4a906f03cc41b42a1a25e343c150829f1a0142662be871b0e853bb60bb9098913f0fb444f4e3387da3bb244fc5e50ba6109c2ba87d3015a3b9c10a80d9024518c6870802e845f15f4798422d8b1224d2011c5df0409007600e8419112a0b8444f401d802a08b400e822f00460fec8a083e501aa02ba314c6310c521a324b1c9631c65457e2028104864b1c241924f318bce05c4798515787e248ba8a0c1eb045a08bc20383e4a25f0a8414e8db0a21f36941308dbaa2130e1c93050ed883a0a3c16d81eb08060f9418a83170efa030c065802aa1bf02dc05a89eea1b701a4038902c8fe70b6c3f982d4a17b401446050b785b6479c07b50ad8032003c06750ab883622ea779c177071a1c6c2098ef2a13315c48d648b5916a084a814c019001e40a284ac30f075a0d12846c5d9016a15d283fc5d90286220422587a30f42200c406907389ca16cc29b50718842216a82cc1710af21982347c0f30d1d415621080f104350d76286835ca08b112c6f750298bda3034075821ca01f16046bc4fe38b4a385a7eac5790bf9244e1fc85dd210a244c1034fbb8bc635e229cc70d0a712f6e2bc8bd29227244c00b8bda9cab17942364bcba26a39545e54f9188e2055a7c4d01d0a711df6147877c9efb0a3c796877d85aa3c243be82ae9ee30a3c06180fb221d3d6e2c483a712693cde77386029e63103c78dd1cf042538f671e81f89e070fb41d38eed9e0e4672734c5d7029239a2730c17121bd395640687ac85570a9415583e49c63022c042802a9bb73f3c7db40178142011c00b4dc59dd635fe1e882088d37176c2f68407040e42148b4885b1e96028400b41678ce21d6c34d8166979b0a3c5e68f129af3173c2fe4d2f80961dcc2318cd78ca61d7200bc0171dd923f600b88fc9857005c6154c9d802e4612646c0171fc5320e00b8d2e98bf005c62f4c7f802e38c2639c01718e5316e00b91de98a7005c8d24c0d802e3232600c01723112fce00b91e097b3005c85e4bb7802e3032563c01718fd2a5600b8c8281ef005c07b4337802e) (ReplayFast.packedGroup 6 0x3dc10d45b591a6178c21c843f0b9e403c43f83c510521cc494e43cb81d6453a1e2c43f087a17f41e58827078e0f142da43cb887e10f431483cb079a2012423c84711a5222620385df1a5e008c0278a5b08c6193c8d54275883609d46c94847908e221243fc43f0876152c78e8fba909f09241ad4847887210fc2ef8407102e178c2e7887f1016213a40bc4a911b918de1d087428953440425444e589ca18dc29b460f8ec6183a254c4a91161202677b887c8ffb17a4306c5db0ec61832254c4a91191153646a88d68a77202429d443782ee305421b854c8ff7176c3af860c895312a487288e08fef1c9c00047af88ba116c00792ac89c7019c04844a98f5e1ff43fd8439087e10ec21e88d30d0217542c284a90fee1ffc40584e30a6a1a9438491aa8f5f1ebc45f47fd8f5e22223fdc7af117e3fa4442856b0a0e23f44428817108e3fa42b587af087210ec45f887310fa165c46988d70bce1a0425487fb0ff9211e423888511161a6c21082f11141226e0a784b2908f1ebc42388898a0e22fa423c89b108d1fee3fd87d8908f1ebc44486db087210ec6f18df1108e492a44dc81710e61ebc84d86db087210ec6f18df1108e380434082f111351ff63d788bf0a0e0fb420782fd112e0bc445087fd1dce085406c8f7d116d1ff62ec8439087a1e743fe81fb2412138c0568c91114923662ed916690ff43a410347af8f5e222c43f8d0e902f143c40b487f8ad6166c46c887f10f9244e3868e6890ff21fc47ec8d311c710e421f85d7028627c48d148d98b2a1ebc46c888a91bf0f0485148d9910a235c34d841f11ab22a4465c72704d122de40088a888b311c40ab8efd1f16149429386ef24d610d422c8334915f11c465e48958b723e4243fc8b121561ebc44544e9900613a2417d0d1233920762f685dd0c1d205e21c843d1c8a176454947af8bb63d5c2cd887d0b2a15ac40b880b11ae179c417881d0f5e23144698439116222f4384853b237604f4852888490cf1dcc6f748178b2a205c2f388d6902f205c2b588d7105f10fc21d81710a99206e1fa8f7e8a7714ec2d4853c8fd30e9c0df90890e851f8e6338962844703dc11147df8e121d1a3dcc30f20ea0d223c3c28f07a60c541588f09009200aa3c0c30f19b51dfe40d916a83eb0fa40a08f0703e91dee1c98397071a268a39fcdcd1baa12146e7473980da20c236fc5db0eb9092e2e48e43015508fe11f824a8d9b053c2e444b98bda12e47a546c78bca2a1235ac6010bfe17942c08a848d5f1af401390ee8413100c10442df87b20b7a27bc05f09ee3e02356c517228d1aae35586ad130e05244dc46ad8282051450c46ab93f626940a18b1c8d2f047489b401d803a450200bc01d002d19ee00e90288cbb00747184167803a059a32bc01d21d9190e00e89128c77007443f45c9803a219a2c9c01d11f9159e00e8c9c8a5f0074646452d803a31fa279c01d18e512fe00e8eda8973007462d44b3803a314a258c01d1819119600e8c0088ab00745f94453803a2f6221ac01d176d10ae00e86ae86df00745634335803a2a5207bc01d01ed0ca600e86b4859b007436642c7803a237a15cc01d11b10aae00e88d48553007445b429d803a238a141c01d0b2500ae00e802a84830aac12042799fce1d6213ac5b71e95007600e889505ea22ba082c5dd21750076082801c84d31c6c000424b8f72341a11fc5470f72262a11ac39f1f5d08ae2cd8f568453108492641b9846e320a0c0c37506de0f92018c22900560a544538f2504b500b609580590ed1003602c809d001900060168ded0062387c00084971c11015660e8f4a800306e465b80311c3e12fc0008e2500aa372403281811c4e00c470f8c3f06da194402192a11a22090c6d78a73054a0a0c33d8ddd1bf60ca41b2882f18520b3469b41818062387c61f828504da09e41418cb71b9236dc6ee804314e60972000c0311c3e00b46f6828504da09e41418cb71b9236dc6ee80011a221e1c11a86971a6d000621a8e2b030200c470f8c3f0552097471380011bf612dc25840019c1200c470f802d000237b20c0c181196e06e6018842a830300c470f84bf030201546e480650062387c0168043050606e46ee8e15086a392c2a1852f0a5a15945c3418180aa372403280311c3e060413c81b9008636da0c0ce15030201546e488350a7e3cf4032822b005a37b40188e1f0c7630fc802865b069a107404a8093031e009407a8d8b0ac634dc02c852709e600ac6ae88cb0d2906060188e1f008612fa039c31522490156018826d1c3d00f631986c0806300c46e4865700aa00f465b802d1bda192c0218e4f1bf601cc70a84c1047e35740c081d9086a02543488e2b00c219a422a8d370966389a0c0c0310302372211fc0311b9241440c0c2691bb901ce0c08d5d20a201ca0c0ce09007a32dc7278dfb00aa00c46e4802d1bda3e043f68f210d56352a039cddd20de1cfa02ac02d1bda015470a84951c1101560188dc90cae00b46f6864b1fde19746fd403d80621b7a01cd159209500de0398db28063060465b8e09006e00c439c40379c12046c65b4031830232dc7e98d8b00aa00b46f68499049600f46ae803b00fe1dec79084551c561ab401b8d110d9200c201bc02d1bda00dc01c8db71c4a1af411f424b830232dc01e8d5d036e06b46ee8fd31b1506060168ded007a))) (q (q (ReplayFast.packedGroup 6 0x1ad441488330f7a1f6c89482dd027a295c1cd83e91fd527c62cc8d94939b17445ce49b591ca442c78784190ee20a3c0f591291e2a49340a781c903ae440c061802b114b11ec2b2489b830600aa43fc477098921f6415839f0d064242420c59900561974896471d9f56063477e46f3916e45cc232833503320b1c453871c81f31dc48a883d922a6062407c84b31136449207bc61d11aa0fec07b86bd1d0e1bcc78492030d92300a3f2c41724491bce43e897e81ef187446a90c101ee25fa30ec8d50ec618743b088a48c3b235443f861d22161d843b186a112fe3cac3f2461d92fe23543b187610de63b9430e88410d4228b2379c87f11aa1d844bf8f2b0de521fe46a887f12fd234e1ca82490d06210a43fc76101ed1f9651685d3019a18742ff87e51745210659988cd13a11f96414879f22d62cca1a3c87521860d1a350c8d512fe177c35091fb1ab62102350c8d512fe1a8443f87e52252183604c85eb03ae18323f2cbef0bbe447c3268ef722b244a41fd87e50ee6499c07b841908621a340e981d7099a26d4705487f91a623544bf876110fd268e1989079235600f6312803c91a7235435091692252053c2ef87e5018600ac3b0897f01ee1064147918306de043a350c5df11aa1a846ad91fb12fe210656982e516091a86350887f12fd1a8646a83fb108210cc04c84170d420ee2420c8d522d244a44d181eb07f625fc07b84191e1e0a3c379903f07ca04c41b746f38ec6187437980cd1082209c7738a8911a627424dcc131249926d628b851317212696010813120d1210645f85fe8c3b210430e8bb49347177c46a841b1b2645a4215498b84fe2ea44e6442b8be6409c21549638396412247ec70f055610d45fc918708e63f0403084f90046135427948e38b0a1c343a3469b88421a6a470c39b0b0a112c14448dd873216240a2828891af09fc7ef4339816a0ce246acb79060225fa469cf4f16a9233e065802a91933cac54448bf8b9e17445cc454da25205542a68f149163160456545398b1214e2454c70d028a2ffa452d26712fd228635f86b70505225e386814524bd222e185838d249121fe18282f715a121f61758b0481ef0bac1828b0280ab108414784030ee2015443f80f70962463c775405582fe053c02a487987e207ea1aece551dce209c2f2835c90e701140f1485b8bba1dc4201829d040e006444d4771880649ba30fc7710c3d2136341839f0e8d210e6dd90971ba911b62368fd722991dde2f287771ca9210628b8f1e88d70554065846a902f102c5aa402d881e2a22004c00900590036004800c844f0024113476980121da230fc0090c3d1dc600487708ed700243b54547880616d21b0c41907ee0a3c1b08f0e847f08fc2a34587816a14242c3907e8fb33b0c4948e9e8f970ffc2da47a7881a2c123c9c28f080610840f686bb189a3f441668c7d216d1c7626a918c8de72d4c3938687960e000230ec5170a1a2e8230cc3911085178619c810b02322bba2dfc68322220e7c88945b58bba421410380470973107c25c80a110b516c619487868a9b030c44d454b8bbe356a29dc6a1013114e60a28538895f108479744a9883617cc74a8eea887f0e9c314443d9d0e1af48ca870f086a159c34386f288771d8c86044399d662faa21bc5c913690f363ec85052505002e05685748013002400588b111a6152c44b887d24fa325443982ef11410026004888a83cf2104419400b801600244458bed11ae22fc0f681e7102e174c0f2843f087610f42bb854d100a3bc48aa8c310b7e16dc41e400b8b6200240f388170ba6222c43e88d3028614ec40987a706aa07dc43980b51191002600481e7102e174c1e685b511a900262da8437102e079c2e984a9087210ec46a8661186e30b46188557095e169429f8c41087630c40058009035618642f0817a8c3310ec618861d0c321e4c426871d0bc30d341a99005184d16c62d888168b6b1f2c40b4437886e152e40b85e1116216d446b4437902e17940f385d30bc223541e6866102d217f44138815087e10ec46b84370a961c5446988a910f221a445248bf902e178c46b44e989d21e8a44bc81703ce160c4714885875647c243cc1e7087e244a423c52518c9079e0f38816901f19ac29ac80f0d190f1629a8bfd078a008a407c6470c8a46aa404c47b02ad16c62c785b083cf234c2c081e68f97160446945e18aee160446745b18b0221e229dc439087e173c29b4535809e3bbc80d91aa895717c44c343cf82d215a21e2c7732355079e25481e711b90a261f4870d0a76109a0f3c1e70b9e234a0f3c847110a10fc21e82890646222c0f385e5100a10e421d9129186e30b461884af0ed90c8e2f88c5d08363c5489480171e950a264588847110a0a242ef8323074e2022191c439087e10ec1e285e10bca222c16e8963130e21f4470887306461c244698535101e1fe425588bf05de38ec4504289908e221447e83c50b5e16c42f288a51116258c14488e0864746ac35e82fb112d0a261f4840722524574795813d11522284189920706161f4c3ea87cb0f7a0f3c1448323112e08c491949878bbe03cc10e8dc522d202fc1634963895210e436d876717de45a47c98dee91fb0e6c4524847908e235a46ac43f087a079c2f28804916f149c0c9815320bd03ae6bf80e581d603940154437887e10ec21b487f8842) (ReplayFast.packedGroup 6 0x2e740a189c4867317d42d28dfe8513160431442298ba617820c4c5d30b9e283a0b2cb751632482450a4111851e08a2003c0f91c82062400384f1174217f441488330f3e1f6c48c890512e6242c4a38149225d001e07c81891c82001c0b2847106720a24088873c851303e4003816508e20ce40c48e4105121cf219cc4050d7a1b4c6018f0909fa0b6e0248f8c8513160419c416581f229ec07c8405000e1af42f7816502220a3c3698c031e1201247c680cf05b20b6c26a841d200a140a0b2c28901f2062420280070d7a15ac5c084af0da6300c78480491f1a033c16c802112ce05942ad81dc851317d407c85a50b6611a20c4c00701f21ac4355828908e21f340c48599197a11642dc8e6e8f9b05843e6915d115f0edc12a8d4e851303e44b0828912aa254c49f88ff12a2141463c9208851325844bd89731216251c49e89690736112c0a4840d05111aae00386ab1cde16e447588af128923ae8ae83b704aa377a355c0070d6203e44a286ab11d62bbc2cc915d076e09546e8850d16ce283458a888b16712bbe22c819b03122c0a475c56b1362062422c46ab95de044672081110d5623ac30085fd0a1a16ac4898a2095df15ac22c81890b65251607c894514f72524583860110521e7c538cb6d163245ac50a4945800e1ac407c84af25721804475c8330fb620a43cf81110d5648244a289f8895f162c257471d8b321c7239eca6f16da2bb439bc50d0eed1aae1778adc8ccb2d944db8b19142a1634436455b82d2063c2ad4339973a2a1419c8a288cc71434538446982c2355c6ff85130d55015e2348f8108ce016c6e586631a720b44714400780ae001c33285991a9a1cdc4758e168e6f06242cc873d0e6d23ae4758ab10bca29ec5f5916e94f720cc3ed858112312516206810289d713ac2aa491992aa25145da8918920b23fc904893e8fe3243470547918f221fc42428cc68fe337d424f8caa8f2337846f384931951001e02b80070d8f1664332411783de4742084c045009e077202ec3d1055d001e02b81ab01f214fc720866508fe11c46a686c7069a063c7c885271c2e37f46c6805d000e11a43f88fb92026357c0b280470116344c65c81171cbe0424577473d8bde3bc2003c00700ba1e42363cd4d0d8d1cde7c8852508e215947888efc8d8f385c1da8ddf0e6e1cf4717921b1c5908ee11d82b08ccb24346a68e0a8ab739042ad857f0d8e17fc4138ee70c372a143018b748ab729d42ae8b46895f2d941778af482232dd41778b0080af03e42fa816100ae1f343b38d5e80af2414238847f01f205842fa853f17b21d9c5db8d5f1bfa0d3425787ed0fe23c847dc855b1972015c62481111b19156e23f84bd098237bc7108e0b0076143430d41118bea24145ec876701f239045db915d0ad605a42ad80010cca38842608e0b1972143428b811115ce29ea332c5f50ece1cd41de8dde895f14fc23384690cca01742574bd98bea1d9c2d98e16920b17d42d280f912092ede1db82551e8924160b0890d1bfe3554355857f0b1a272a478c6ff0ad11f363e6890511e205044a24bb5881e040a105c4030056233c0aa820a961b0e9c93f4b03876e09546e94ac3921a37fa539c5e5158525ae7e78568831b06340c1896a9343095453948a980ee07123bdc6b70e87419c8d5425584aa082238ec4710e391c068ae83b684ab1dec12a46af833a065401544af8002156c6c64255874e0e6c4d042098ef626ac1d08b0c81f303e45d080f912f6257425784f1123e35e420788330fb6040c4a382dd0bea29dc07c895d095e247c207897b09e235e441987db0206251c387882b0eea1c244b985d10bbe100c47a83a71186081c1048743129e054c19e833f119e1c5412a44af81f225ec4b985d112ba17d42a688f5074e12bc4a3870107d224f420681030c521f542d5880b115112be2fa8a770e1e1c4425788b70d5e10d4581833508a512be4ae8767130643bc17888a1127a1b5c257496b919e3c5218dc31b0c5a3f92475c58112d509560ce8381205609541ed88a11dc50e3e1c788ea9753258470b4ba18b0225ea5ccc5810b1e23c25c8c30105d62bb25c3c30f0e4230aa5adc50d174d088e2108222960f144c5ad40ab8b7602aa581c0cb1597010401142b785260ada4afc83d0ad11c06147842103d629dc4af924d0e02064c5474ac79266055a54ac3e924812a4e41987db0205226e0c6889a919f030c467495f880607ac147841d1e82257c3b38bef21de273635f871292bf1af460191ab0caa1c4a420c6bd1e1103e618080f88b6716042c789ca8a7b173c4e640f981f217940f58b6d0a1a17442ff88271dce3954576828f0a7a26dc7a78b410f9e10744af453d81f217945b685d10a1a17fc4138ee71caa2bb4147882910161ffc16e840316ea16043b88b6d0ba207ac58c870d22523c5409e814f015a030c5ff853d005616cc22584e716ca1a942cc8841235636547d3921a94b73f242b449b9862a49324afc1eb225226e492740f981f21bce1808a6e81f31bcc07c8a5b22ba17c42fa83b712be0e9c2c78ddf1ba61d9c7e486bd22523c5492791ab20f6149c90d856892bf27144e589af135214342c0838707d2257a53bcbef236246aa52dc0f916da14348ae8a5b136e2d041cb831d14e70edc6e84a5b8de62c6250cc5cf0ba229da07cc0f914de29f4542850d0ba2)) (q (ReplayFast.packedGroup 6 0xdb465f824281c7001c18b808f17da004427a80e30b320a1c2658adf1dd1038e0038135062e023c5f683f701c619a447986911122192c15891a907b63c9a071c007026a0c5c04783f721060b4404f408f862e04d400383f7066a018404780e300210cd609a80070fca026409a8341077210f418b84f5026a3e7c7d084c708c6012c19a9236868304d495c8e0a86373d4c3f842878b320a1a18bc13502f908ee2388568832745643ab418384a20c5c22283e4826b064c0c1800711ca04d20c1c007032602f409a836302020fdc2f78f0f22160a3c20c8341249a26d411d87510b9613bc4608c570636060c4af43639f3230f433a8ff7021d0cae7b58e0085b730f4128865684cf094c4a2423b851e0fdc16d41358326001c7878419051e0fdc05e8135249a3d0481f8365062a0dbc46086d708aa228411d4135800e064c05e813508e23cac7878419051e493413385c50a4a1c1460f86bf08aa4322133c5ef0b62040479a85690e063c4413388c0826b001c0c980bd0bea0cac09a40bd805e02f41b0c6a513d90cae787828f07ee3e9c1b0903f06ca459427a88c0826b064c0038f0f08320fdc2fa81350f0a45e41dc4135800e064c7958f0f08320a3c1fb85f5121a30cc09a8c1f06561e145f18362826b0fdc20c828f07ca169409a45b18bde3e6461e86d724ca3fc42b44317862e094c2d842679e6a333c2b441358bde099c1a08703026a1c9423c856086c717d448685a50fd909be13782ae85070d8c14143718bde15942b08ac706e219e42e3919291231914905442d91223a22143c4cb098a19247b34193800e1d841438193000e23ac216806108e217bc1fb8bed011616647bb8f9b220e3eac15790c507ba0ec4786856507b2114472c442d850e23ac030800707ee1a5c047926d0022010415982af085a0f7c3a5834891d70a1c47583351209255628b8ba6920b32b41358dbe91d717bc88d915d14f50a1e0038761000e064c238883f0b320a1c1518063226e3d42151c4710e660a8a143c3f7050e0432463c23914f9119e4e28a7d11862d32151c8ff11d50a1e2388fcf0e6617bc4824193800e1d8448680070ec21a4c2f788c712aa064c53d809e8327001c3b088c712aa0fdc2fa81ed08362fb494d842d050e064c8ae82a31f7a012c2d28466885b106c5f6915d077210b253dc65b10a201ac7d54a0f8c4a38724bcc6e11c09231e00383f7118e043a4b0c30505d62c2a463c0971ea200fc049801900c6019c8168f8b118e48aa4aad04717da025a143c6931ba238041438cac92a31cd400049458e420e0249fc5250e491c1e2928706920b219c27e8d2f0a0219a426348ff8bde219c27e8fcf0ad21c8428048eb8bde13f47e78fcd0ad1219e238902c80e70654039483f8bde13f427d8ff909a643da383c71f0e0d1fc67cd82ae866b145c5ad41938bde3d2c0c983348fdf149c453834085b73c6416d82b08fdb2b0c6f18d55107e32b23e6c28f07ee431c78c47b58b8e0d023d4c4f521791e1614791830126010c80a473f8e7a3b1c3708ece8e7b1b743728ec88d8f07bc3da4695a15a423a32fcf292236435412b91271f51185e2f287a91ca91786665826d19d9140634f86d888cf3ba44868afe871f11ec453436d856a194415742678bde099c1f243418e0a0f92141cc8f0505099e382855f0ac611ec79a42598b323e4207ccb75163203864458b40819f0c2c0a092528137129c24d8cd880af26bc4e59109131d001e02b895d000e015c04d8e0a800f1784003405b8b022dd2003c05712ba353400380f900b6009c02b83fd1c82033c2cc81d903aa0d0439e40cf9a9a016c02b894512922c1c6ff405b80ae257407c80071a9a015c4d888ff0db60a6c29f802708e21af402d809b8a1a2db202dc47f1bfe380c6f884bd0982380432f84670fda140430b8fdb047d015e12c8057000e1cfc62287cf051e0c04369805b08e213f41c7887101360dba02dc0f9000e096439f8c4506023cac27887cf175215ac3634057800e096439f8c450f9e0a3c15d830107fa0c7407c853f0fe211fc2388dfd00ae1fb43f787b10f0a026c02d80cf06da0e3c34a88710b32197444d8266819f0a6c6dc82af044a219a04dc237233e36e413b8cb880b70ff415882b518ea08dc0678d390136016c070473f84b2178600380f90bc23532363d2b30f9917861fe8841180608dc35e89ed1f1a1f3c369911687c70f6c1f18293170e18e481d425991d6178412c83010b324af470542598bc2001c363843d04b223aa2f0c00711d61b1c07c830107fa009c35e89050b3207640ea821906821784823832112d20e9439f45e188f617821a0d15122a60f6413d83408d8f23ac36380f9060223ac2b592b31a9a0e3c8ae84f10bfa20a43cf88f51216468c4bd49199742385a475c8eb1c2e0c045d048eb91d6246449f8945800e21c407c85ef004e11c4045865d010a1af445384d518ea13ea49fc301000e25844bd896912e6112c10c8de48f9b17f441987db0f9924666a68e170602160449b82f112f10e3e1dd8ddf07460e3a475c0f90602001c5cc8e1711d624165cc8027121623d44bd807707da0e9c80448ff812e009a475c3011732353470b47cd921620044a746ab8cee19ac265421988b6194c10c45e18126330401f8c0e8ab7163c4e2450388162982257c5ab201d11a61bc842288b3) (q (ReplayFast.packedGroup 6 0x1c2402b471384ca1bae28589d48c6f0fac21f41bd8bca06f221fc58f087d171e2068afa8acb0fb42e9855b087d0f3e2e981bd87da18a20b3c4710bde101c5f790ef0fbe456483382b91f3a12fc47840a981522db207cc5ef12d502a6132850d12ba09942828b650aca03e42e889b70b8e18dc5f781eb0bbe171c87786b90fbe05f42e284710bde03e489d85f515da29bc4d884150152036410a87ad0f322c641d08b750e26051437e83cf037d02a63ef8b1921de101c2ef8da709ae059c37581691bb6084c4448b750f5a02a40a2879903791f7e87786b30d72177c7378bef0bde222447e47519fba198406c816909ad18de4db84710bbe17bc89d8aed14de26c420a8fdd0cc217f406c81691056369c7e787750d961b3c3768569235614bc38a87090c6e2c622b2c0f90ba226dc89d8aed14de26c420a8fdd0bfa0364414879f0aca2dd207ccb6d04ca14344ae82650a0a2d940798bd109561d442e385f103da11c44338da71f9e1a7c36780f90eaf100415587588ea309942e385050a1a25745b280f317a212ac2f881ed08e2219c6d38fcf0d3e1b3c376852f01f303e450a45c796da09942858b7e854719847ee816901b20a8a28dc98f17d2266a26bc5ef08e2369c7e781670ad1001e2fa8007019229dc35e875684cb171c20387510a36103c26b85f515f6267c2c782650ba2180446183eb07d220ac5728a9915ba1e643ba87de8fcb174c2e889f48b8f135c3a8851b081e171a28dc4d70a36292a3efc30f000e032453b80230e1204f419e833f18961fa23a8c4d715d91c7e1f68edd035e45f226bc2e909ad19961788a8c89af2bdc38f8751082a146c89d85ff104e3b9c53980d91e9e1ddc26b86648c3f113c226861e8eaf304401144d7a27617fc415879910521ef43cf895d16da26c45a08757156e2fa450a84d716322dd438681452221135e2ef84d70d9e1b2c29782ab0dda2fba26bc5f509ae369c2d28c868eaf26c42fa8757163223341d08a150192008c091813d11511d5e5ba856514ee1c44387843508a5159650a85650249199628d913b0bfe209c773871f0ea23d3c5a08415042605a453980d910561dd45bf87a90cca1c961738ab68ccb2dfc5b286810b1e2db42fa87670eae2c6439286648f5311c439988fe8eaf2dd45b2821922ed1d4628d8a6e89af44e42ef81eb0bde222426b85cb09aa09c427980730b911c961d087df14ed1c7e17489b682d717942e885ff10521e7c4138ee71102467405c83bf14e6084c0b5800c8d3b049c7028b8f1b7d146e34e851b0e3e023c968893c8e3f17c4079898717a20c4c2e3c99f0b8e27e2382c5d10b9e270236bc2e313dd1a76174851a8b8f0fb4132451b8b8e146a26bc5250b8a148486484790aa20ae46428e9f09ae3b0a319c76721de2fbc32686c10c661a7480b451b8a3625722e3c5f1130e28544db85c70b1e1804414879f0e9919c65f48ab68b8f26dc00385c7142a26c4300882b0f321a3c4d8800701e62f440b486571676050c2564657872e4adc5ba464b87d63db2132c58f074e0992311c2e31335171e85f80068acb02b444044ad875206fa163c681089612b210ec125025203bc04a40eb8be222dc07580c5017e0394163821c81d717c445b856501d60b1c07280aa8b63296c2b1456587fe056c101451b811e0c0428d455f8abe2bac17f8a908abf0bcc1728ab48a374b4c57640ab9dd60f6c0558dc48a030c1c49782fb152d138e0e684e286e3143495a4361959225cc17d8b6c84e313cc0114115822a329a0e6c03f159505f62f790ae811f001c0be808f2181055e20c828f1012055c3d4917a83070a3c0c1408f800e1d84003817d04e22394138817d000e26d4003817d2216023c0e6435f805e0d841eb4271800e05f4147808f06be47c41d591a5227e09c21afc00702fa023c5cc835f09e23c3c1c2913f0bfa20ac3ba898312f644544a3435f9e5605f20e6c97b128e242c445894e82fb0d7c00381cd07ee489404c83db06e21af40be82b486e30d7c0e6800706c748941ed83f7247d0d7e0038761039909c61b1891e84b3010c0208875233d07361af81cd011e09642cc891884b31a4c7108683130507361af800704b216640e683f70cbe105c1b841cd84b2023c280800706be16640e68ba104e107361fb8429075e0ec40e64259811e1a4c48689690d0a38020e6c51b013e021404581cd0fde09621b8c18f0cbe196c1b890650ac914061af859908e217bc7cf850104b2157c0c78bbc8a03171487843698c4636aa1afc0070a02196c1fb85ef0cbe105c8ae921f20420da41af85690b8a171c9268c8f1e86465c604426d9c0209b46df4501811e17d45cc85b10b4a192c26085008c97023c09a89048b6337044cb826b04c21a4c6578dad08e249b4030883e8a033d8c936806100c60a8a1b1c94f11ea2e6446143418ce2140219acf3917c60ac209ac9830a1625ca047c007026a430404740e3a1de177c071431b99e6366c0d68d76862f1b94768417d8d7a3a1c3648ee2811f001c09a8099062e023c71483f70866105c20d84090bde3ef46e582bf02fa0364435831b0e3a255a18dca7314950c5e09a800707ee10cc20b841b01323ef46e5817d208609ac65c42838e3e1c8414142d1927e1592143c89b04b1038e13c88a0811f0c5c09a800707ee023c5f6801101c601847bb8f9b0636) (ReplayFast.packedGroup 6 0x159c018819513de067617c8a32832b174402b87510b1e0f0a018c5e50ace015c2e887bb0062163c46185fd10521e7c0f440318bca17441fd858f0bfa20a4415879f0eea2fa43288ad9061e0eac018869703e24a8c057819d1f4900c61fd83ab061e163c20c83a90d064a043a387150e123cfc4348c69239609440ca80308f77179402b84190ba20fdc14787510b1e17f431e87a9a3e21e9663e8f330d4a1afc0178c25189a0aa407687f28ea303d47be46c38d8629d2364c5d10bfa217c361c0f50da6369a34ec6510ec22112328c61517d22a8a31ec82710523b9c3cf8f4f0c2a2c4230bc0ad04dd159e02b8567083203d436991630b670494093803f01a9159e20c828f226110d62f7817d1eaa172c3ab843508f224ca290c76107f63a1c35e82b50d920ac2191c3231519138690c854b1d0e1af438484e113c62654542814314ae18541f883a10f4240243df8277064d13868ca844d8e1e10d437b43e383ca1e9489e40b187b62f1a02bc0b115f614f402b43578ba6288219cc5cf1581015e05889c5067202c402b83e30b1e02c419c808f06ae25cc5648a21227a1e7c41489550c010d5e1ab8057067202c41f1c9730ab60c8c463435780ae0ce4058808f01a625cc5648a210ec218f219cc0b115f614f402b8355016229f405889c50b1e02c41ab88c3153e218c06c816906722d343d486d6867302c45a6816906ae1ea419c435780ae0d54058853d0ab629f42f289c508ce105c3b088451e4e2c9c5f28a2085830b041ab42c5858a26521e1ca0b1186263a1abc0d9057a1a7215fce05057e36fa0e6c1cd012105b640d8d12816302c442f805702da1d8405885f51fc505b6058885f0162064c0b642c593c621b452b41e994162fa455541938a0a142c5cb416d81620ce20b3cee515b902c62d98057016207a40b687610bbe364c8b4816682db1d842e8816d133e292c31a89f90bca21145f28adc82db17440c9876107f605b41708a40844f0e847df41938ec211c42f783fb0a96356c74386bd087a16e481681930df6036434491ff0ace0f6c37e842f0ad20e140b48ae713c626545428f3b14ad07a60f4805706aa023c286893105c224f20f4c0b100ae1d84705413594822fa44f140b1816207a4286813483d316cc058808f03d224f458582ff153107a605881e9011e174411386170547260c1738930844f194448f41e98c0220a43cf80b1011e174402b8323107e194454c913d13f105b623884150ea23f7406c902c8163015c1aa85d10162142c5468b0b13aa163c15140b180ae174405885df17ea16cc1aa816d16160be454c40b180ae0d5405882270b6607a2113cb0b14962a644fc85e5087107a62e8816d854629040b5c2e7151902c602b8355020e02c44cf8a4b113a27e40b58b008163015c1aa85d10d6a20ac3ba87991052202c3cf88270f861eec40885b308e20a8c4f18a85132a23348ce8881028602c452b83c3077e0f0405680b907ae21043618fa11f9605b4530869707560f8a0b6c5ef072e0d5c0df870b0a423f3c0b6853701b2138426c844d058a07a4113484186aa11c42f790f10b8a0d5c7728a6086af0e5c0df81690ad21c541ab42a3882a0a8a41fc90b12622e64640481b903602d405b89e49037223c47c4809a1be242c05d89308ca30b941798ad88c6b2b944618a4a8abf06bc31a4437874e225a120c013086d07d61cc81f483631944120414d8ba606c201dc03b029914062af81070a011cf6373873c819f0fc406747ef8ada3eea254c355095113de33384f68d2f105c40d4503881e140a320c5dd045518ee202884081ef023c07b44bf80c21a5a01bc92d006d115e3208456817b041c05e426f9e1e0a3c20c83d707ee09ba1f3c40f1169071e0e388a286c30e5c84c426587fa18ea054c407097d015e054805704ca0d841f387ef0b8e29f42f280078a7a001a3f7c5c70fdd1fc620286bd0eb915961f6843e84cb099402b85650daf2e142888ba68acb02a402b83e706c2171c36b8a7d0a7a17942b28007887e0fac1f48ac9000e2c9a2b2ca7d0bca159451046d786c2015c05485c714fa1b5c5ce45c7881a103c52243618152015c1f385c7011e0d822e3c4ab0b8e1fbe51087ed9e062e7236bc5cf0b020a8a1f3c9c500af099428280a900ae0dc61748af480af02a41b884d700ae1744132850d07ce023c278843f07d624c226bc40d081e292a1f3c05701520e9c2c784710dae17443f685e51fba198421f85fd01b205a41f3882b10ce369c07c84d70eea1bb438a8c710eb91fb602b837101521c4c52589e3217e1fa61718a408e273c0c54246d784ca142c2828b970152099428583710dae015c2e8858f05462a3236bc40d081e29221b8c05704ca143428280a906e225a407984ab17a22b8450d8f0317190dc6389805704ca02a436b83708fbf103449e4371811e0dc413246d781e6369c36786cb10ce2f4425583130fbe27e43f486bd0dad1fa651483a70a5e0edc0b08a0511ba051426d8d668fbf0e9c2e88f0322ae2f9c5978acf0d7a14ba389c05704ca142c28680a9026a03cc2558bd106262ecc7818a3280af099428585d100ae275405489950c460e9420785e50b6618a2311c3eb07d20fb44cd89a9000e263a02bc2650a0a26fc38982650a1a02a44cf88f501e612ac5e888671b4e188c36586cf080a1af4297875d1352)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a48ad858f0bfa20ac3cc83c716f242fc8948441027a31ac5a044419e2a02fc89484070bbe07ac20f83cb0b92164c4d286b30e850f1e2e88007037a09a6003835504d10ce6020812884d3174419c857922be1c9c13486348673033419c88271dce2a247a7915f16a90ce62e885f5131617f2166c0ef0c6104d609a82cd23f62852166c1350ba2001c19c81ed084203c41e3915b0b1e17f4414879f0c2a19c458c828f1e5a1aec1fe8c4d05990f1e1aa8339826a174400380cd23f6163c2fe882710523b9c3cf8a6f16f241640b883bf233a186a0deca6f15da015c5bc41358ba2001c09a81bd2432285209ac5d1000e079409a921922b6163c2fe88290f3e202c5bc8b750a46050c8ce88810a6e0f1c26c8804826b174406684410b1e17f4414879f0c6a0ce402b8713026a1d842704441819a17442fa858f17ca17f4414879f0882111c576805714dd111e2c785d10ec21a7442284e100ae2b72220cb790ec221142cf8b2902c231821abc35516f109a602b826914c10ce65aa88c3151106f651689f913c6015e20a9058800f00c44e28525000e023c1ab803100ae1104223405780ae001c04781bd03d6177c2038f1517be034414a86c284bf0fac1f48a9c800f015c12f8357037a00c400383a70b1e42fc23383eb154e28ec19c88c288cf110421387d31dce2d345ea8a7c888f2b2453e83eb0bca10fc30c85cf16911106205840f14b906562078618800f06f40ca80570bea111c0de8357032a00c453e85e5081e001a1abc19500622db20dec357037a00c42208903011e0bec4f4444180620d5c02b814d1e5629f21abc195037a023c018805712a62ab450685d3227a1e7c4148f2b06ae29920a6c3ed0ba61794207814d0bfa18a42af8660837b015c0de842101e246fc0b4819500622db4510855b074e0fb449a8b9c837b06540188b6d144229f42ad840f074e174c0de43578bca110201bc0f50da613f4819803705b1065601889c500ae3cac1ab819500622e9c2338357011e00c417f8ac888cf00c44b94357832a00c41ab90bf0dfa2e9a1abc03114fa00c41ab80570b1e17942338a2117ca221459346fd85f22b22364c8770c01193e3ab86ed0a5d149679580568063015c795852500622652318c083024d188e327865311a114962928623006226dc18189d48a4b188c0188525011e275447a82ff133514964ea85250b630be44cd452580ae0a3c1fb85e513aa2fac414879f0a1610642e885f5217e263c3a889af08261574539816901b21b2429285b10dfa1c0c318924c8b6317bc2d846c9987a3e6433a828f07ee10643be88a1015a21e44d48f3323e1188e01881950c46023c4db88f505f6266a361c633249d188e02b81950bca00c44db86c90c4620cc3ed858d874a45f22b3c16119fd028e3a58e068063159c0518031011e0c1417b8ad88acf00c4051808f130613ce17c8930814700c42b38031011e028c0ca891f14820bec53740a3806206544138ee70bca3d3c27981eb011e174402b85df080e3c548b4912917be0344051858d02c618cc5a082fb155518ce20e8f7e8b1b17944ae8931081e18da279c03109e6159e2b385e509e214343dc45678ba217f42ff850d173113ce018808f10521e7c09a88330fb620a43cf88271dce00c404784f30c061c7c48582fb13dd13ce018819510521e7c0478670832b47ec02b403180ae18cc018819510221ee20cac7bb0b1900c63f988330fb61b0c2798633032a00c402b85f50ece140c313856714ad20462858a8c8acf17d48778bef0c9a1c3c4c984550ace44a42d2833f067a3a5c408839116b20bf451b4811851e21ea3f9c6c309e618cc0ca805710661f6c281862714ae03d42f786d321d640d489c84d50b25086610c90448d8700c43198a6e8b1b18042c686c28f77141436147b9932618021b6c6c702c50ca620e81eb08060a3c0648f0906da3d0419482cd192d1de621b8a848ed31da43bc465181ce03b401546338ba217942208651032a13cc2f288271dce3d3c5ac80310c660bf4555882710661f6c02b85f508060a3c064887b1e12177c3dc8ef914ed1ee620786270bca3b9c7a78b108c6713cc2f288271dce3d3c0188b4089e719440ca803100ae17d4223c41d03d603d47be863284e307ac203841d061e0f9414a8f750bbe094c128852f055609c427986b90f7106ee20e81eb08060a3c064890f1e820db43f941b5819218ea0a6c3ed037605348be879d036a3cda0ddcedd07da05340dd917c832b1eec3288447032918c62de8630888f1eec018844710211eee01886510f7620fc2fa8767077629646ef483f8bca20444138ee71e9e2d6440dc303168120462f285d108811eee02b80310bea19443b38c450f9e0e72389ca6113c629bc20587128ca3194402b4447904e20a44198ee70f3e1f6c33886030e3e27bc1d384468ce319c450a47a997d22adc8d18ace8ca303d43698127024a159c89c8543807e0252223cbe9088e28521cec3bd1bbe0c8e1ce8fae806300c42a190bf0ca20c8c34bc2f91481194602b841900622e0c1c2858f225204f42f285d100ae17f44158799038a01dc7ec454380ae10640188b8301ea1b4c81a8da7024e0b642a18d928acf03d46d341e9904e20a4773879f1e9e07a2018c0570ace00c40ca841907ee0a3c2c78a8d0a161ea41624195951a04d428588988063) (ReplayFast.packedGroup 6 0x23544a785e30af20e442fe8629104e0f043e190a281fb102420583130a06253c1478268805b053402685d1000e03f41628361005a178c2bc85fd104e3b9c46281fb05ea24c20fdc24b05ea2902016c97f15a607ec016824b81e220ec1e590550b6e17040c8824b0b2500b61f585d1005a10fa1b0c0fd0ba20d842f185790bfa209c77388c5251224841e583ab8bbe3c5405f859286c317444bf8ad30f4e07ec31b42c5800e01340a680fd0ba20b142f185790bfa209c41488331dce1ef43ed88c506c2251c31383c9086e25ea1b0c3610756081607882048757295c31383c90ef10d8693c9288858b03f44bf8ad3058a49e401642c583f60fac2e8843e848f0fac2e887a7087d03f62e882470bc615e42fe88271dce231407e90bf123e0ba4181893d0f26260a07ec2470ba2178c2bc85fd104e3b9c46282c5217e247c07e83298606260a07ec6bd01f90b1612385d10bc615e42fe88330fb642fc4a387df0c4d091e4bf82e906062c141948bb883f749e4066414d809a0c04003804d029a07ec17a89ee83f70134003814d037617442f185790bfa20a43cf84250f5106ee17a8ad2829b17440a681bb0bc615e42fe882710663b9c3e187db118a07ec162890b13c627e4505828f084203c41c8840b02e60b54903824721fd0b162fe88290f3e0fb48ce856508162d420fdc5e30af217f441387c3081a07ec1e083ed2146282a0fdc40d087d06ee516881716aa0e447198bac829b17440dd830f029a178c2bc85fd104e20a4773879f118a0ba40fd89e3111a27e20fdc30f07da07ec8ce80ad058a223458042c594960f5c3e7414d861e28b40a68a89058a223458242c5881a3c0c5d641bb86c217440dd85e30af217f4414879f07560fdc4138ee7118a0f0c31782c50a160f1a1e1c9e30c2a295a162c3610ba2178c2bc85fd10521e7c1d588271dce231416283030d620f0a1fbc9470d46242a1e3c6d307872cdc3518a3287572b7435189f8837717444bf81bb160a00b40788f7c86c3174420681bb0bc615e42fe88330fb6189c2b28a0483772ccc8ab8a2c82cf0f7c1ea8344826b1f3c13285bd1e9101360038135009a059c09a804d12ba06ec17b8ab684e704f41e141bb8ba2001c09a804d11aa15e48ad895d0a1a17ec415877510521e7c35e81bb16ea09cc0f591ab0e120d845a087cf172109ce50a8e5f110106ee35e85d10af2456c28685fb1052202c3cf8a71163246ac384925716e9069e7ce922902c503f6147841f080607ac78482b10186060c1f282d501fa1e1a0b3c8d50af217d43b38fde809b04d4003804d0d4215e40b3850d0bea167c6ff416782ce260c0dd84f282cf06ec003804d0ba2059c35085790bea0f1c1d587610b3e0ea474b4167928e0e8449880070d4215e42f185fd10561dd43b08f1517de069c7d887090e8e08cc0b341c38bbe45a421591288377001c02682730d42152c2e885790bc617f4415879900f20c141d481c3037605c454642738ba2001c02686a10bc615e42fe854b13060ea413943c78d420d5e465894e84e720ac78a80cb0eea15e40f5868325021d1c38d8709129e46ac20b82a705da493449e831506de0b6a026c04d04e62024286835705ee27ba1abc89917d22204567427384e6174402680f70af214342f185fb10561e641ab80790752070c0b9830516b10d5e13985d1009a03dc2bc850d0bc617ec41587750f320d5c03c91c1075204f40e18c9b02d21c2492c886886af174407b85790a1a178c2fd88290f3e0d5c1828a3286af45ac13ac305166d09ce07b81bd8af2001c0de404d8ba2001c485897f17b620a43cf8be91262242c003897f17b620ac3ba8799104e1f0c2bc804d129e05cc38d839706b6070c1399280809b001c4bf890b17b620a43cf8615128e09d44c183f710561dd42bc83ab061e0ea434192810e8e1c543848869009a1e0213ac90b17b620a440587611d0e25ec38491a083d315e40dec5f50ec23f7a0ddc1c5038604f40b4827482cf0a146624135826a059c0f48b7f03763cac57690bf0e4906ee003813502ce07a48ad8b790af217445bf850b0bf2209c77381bd14de230c5fd8b4101b206ec17c8ab683d30d5400385d1217e0d5c0f443c38af248821abc0cd0a1617441ab85790bf220ac3cc9129027a1a5c2bc817109590d5e17c8ad283d303341fc8bb9151a15e40f481711f0e17f41c291c5105507a654680571615059e0b381e90af20d5450a8bdb10561e6493c8b4102e6195a0f4c167000e0d5a0b3c1350ba2001c06683c70af217f40b38827105229bc0de8ee70f3e2fec461867101b23df45a04167819a059c0f488cb14c107a62e885790bfa20a43cf905900ae0f0c0f4863d077e18d430b81fa82cf03342bc8167151a142c77282c482cf17442bc85fd10521e7c4138ee700ae2fec06c844702ce27e47be82f913dd059e2e884390c2a059c7be8ee51545111e51986151dca2cda1e3c0cd0ba22ee45bc8a2d15122fac41388291dce1e7c7a7861516aa3b945994205883e3bac10d85b7040909c636786f884d303c48ed9054840b0f2c0c885c91046047c0208204826b09a479585d1000e04d413491fb22b6163c2fe88271dce07ac5bc81b514de41644618bfb08122d0406c85df080e0f1c18782711eea0b64368864e878f17442fe817110561e6458c83a1238509a609a85d1000e)) (q (ReplayFast.packedGroup 6 0x8c62c482310b1e002a118c00b0356269c0df86bd0192008c53b82b3027a2cd4384823107d20c9c213458996fa1624317800b0356269c2c9915d148e277c3188a808b27002c0d589a70c6e187c31385928c6f28045958adb0c631034719461f801606ac4d385930bb2455c1e4840d24922bf22c9ca2f05e227da2c4c00b0356269c31785888b1f2e9459a86371461162620785890d0e287a2c4c40f0b12289431b8b2a8b13103c7198a308ad306ac0b085891a9e488c500452181020e5e2cc887e872740b427e87f10d961b3c15541df83be076c046859c84df1af443882a901de11ec89c902d0d961b3c29741838bde226c2b4415190e2054404082a882a30304438889b0cbe163c15440e7880a1d2c63d8343068a0ab40a882911ed200aa005c00b037e039c5be80b18ec20264058852081cf039c15885931776060c8858392830706fc0c180ad217e28c45ab8b3506160e342e08bb0830706fc5dd818304de0e4e1d883971611060e5ab8b35071a0c2c0df8b35177642fc5188c43172a1a045d885c3026b438c47140e7837e0ac4005840513762df2005c1bf0016047c158400b81ce316421281bf0b26187c5d28b570bb218c41c9800b0c75039e21285930c6206fc04fc40518063df431d8135083a4844073811d0306027a317d0bf037d187e31781be8a77021c25841bf837e2b5a146c761197d06fe30f8699051a1d8429d8cbf0562211490c8a8b17622d5c0df8a308d3b09241ca868f1ee6398c0e88e708d330bd45be46979712076a30fcad7166a187c34b45858b0a2d8234bca3106b22ec2313cb9b0a022e7a30fc28d080e187c3b090a705c22c2230fc62716f906fe1f981be8b1305849188d4e843703cc10d428d851a2eea1c5c62b1f8909361c5824c8a6f052438690d318090e5e4698b5686b7175c187872f068604f43848e3c86b31c340a492091e2e444214cc299103e3b7a186c3fb13750a3617c8ad6849b0e8458741bf82de0e5c116412d8b1217540b784131e3606fc12685ab0f2a1e5c38b87191dce0a34405820f0a6e037406f812d0c3d09362c485d502de104c78d81bf0b561e543cb879b1dce1f0c146880b10aa083c1ac835b0a6e1c2c06e80df061a093430f46879c662e6a32bcc0521ae170a327c7270d0e2d5a006c12b028e0032129c2532015192e3878846845f0e9c117463d880e422a31bc5d922ad18d615982b5046e3da445346178b32131208fc617010e047a318c2e9161118be85f8a308c4f0bd456b45af875a16ba134c28f04d1186e077802a8c3303d42994617978a1a3c1ed817f030a12c415490d88c1f1d2c63145658ece159208fc68f01e605fc0c282a9023d164e2c98b7c8bf71c6c1ca81770a9e1f1c42745c387e248722e0c3f1213a1c3490045bda13a434460242698e92108413445b7810200aa2d7c30f1379164e1818bba8b1f03bc92d45838b3a077a0acc15102b200aa2bcc5df1dee1596877907717dd157e4458b708ab716bc109429185224362292c39317cd13462cc91ea851b134436286a7051a1a62280c5230ae2244a279c7470a8a1d02270cc0521a2427a26cc5db0c1d130e238861322cd12b62258d1e88cf1a3c07990db206a19cc81643d58cd61ca434842b193a64394158429587aa0a545ef43279e0a0c9a158c2b113a5116618783488563440415889d5136e0bf44cd42b1856227521fbc0f302490ac615883f7136d10fe2ca8ee887ef0bc44cf42b193aa271488c83f70bb60ac446c861d08b210fc346895b1ece19ac0008f13083a3e5222cc28f080a1a0c7008c390a1e23b41b08ccc8563176c158843f12b63d9c26142b187ee23642ed82b10d7e1d2c07a82cd1efa0494393911705520c6422a42b18b860a3c202875d056247fc32a86330e1e03d422a9116888f1b8c70d4441865e47fa21fc4050d7e191c3ae443785de23d2215cea11d82127467643f7937e1a4c283924a86c30ef431983ba84e70a3c20e89b8848f133433684c481a3034488681a0837b06f44fe8145143906f60a081431645015e01681bd00ae2e9c1818b6c80af001c0168057169a232c5d14057882e001c016805714fa091c0e18a20848f00b400381bd17462e9c2e98bdb10521e7c30a8b27110a0bb457d405787f62e8c1238a210bbe14f41b0805710562bec3cc8f871b260e1413942478ba62f6c82c8829077e1e7c8ce8b9c840b145c48b41bd8a7a06f20f4c4130e362f3a0dec007005a2e8c0de8361104e20cc77387c30fb607a45b688c514fa091c5a68205060225ca0f4c007005a07a45d14205a17e081422041bd9c8200b45108007005a06f45d1836110521e7c22c8edc87830f043ce43cb929602cc55341bd805a0f2c0de8b6c8797001c0168ba2878f107c5ac432d808e0cb21e1c3991f7d0f0640a8efe86c3178c7ea43138a0224ea162ca4905fa28d2123c40b11be249a07ec0fd16e507ee2fa88d6829b09dc72b40fd8e1a495a026c2950c6500b60268301029a01342e88007005a03f40fd85e30af217f441388331dce1f6c46282471e5629043258a60848f0c4c1258391048d092e55582e315c9091e2f185790bfa20ac3cc862907d62aac0b991c283f725fc40b8b5515a60e441f581fb084e091c3eb80cd0f3244a4347813d175a05a42c181be83f7205c5aa84270fa63b9c5ea88c881fb174407e8425217e) (ReplayFast.packedGroup 6 0x3e54000414d829a33da163c3f30ba607e2160c5df104a46aa15ac2d10ac10a8e14783fd0f6d090618e8f2b03f707ec7728057006e14fc00c81a3132a14fc2fa859f04fe3614109c177135d07a660a81771dce209c85880a70b5217dc0f441fb842a0ba4120405b8bea07ea01bc03700b60a34018802c806f085400c805b00622a2401b802d01ee0fd44dd8415117e2ee45d1850b028f0b04539402d805a051a01bc01900622a2401b802d17720b742f28a2d08722b4a01bcba30063016c2db8031006d05462f285d10e6e17444988ba11216039e8a48be880630a340184037842a185402d85b7003200c41d883f50426023c4dd8f0d01320f641ed80e7006e054415a421380620b7420a83b105460b1c519821317d22b62109c5e50ba21e743cf8ee71052084c35a85fd02d214142b581e1011a16045c542c780620b7415185d1082a17941d8850b17d629cc4138829105a0364773879f0ff2084c0b484d10446187c1738acf157e0b1c03b81db027a1dbc0fb461f85ce27ba151c5d10e6e0a8a30ac2150032171e1768a8c88db28842f2897308da2b222dbc05b000e0a3410a82ed174d164e2c58aba8b1f10547208fdc86ef021c2db426f802e078202dc21505d2016a016c02d13a1016e02d8b78828f015c4e1405b80b60ba410a405b842a163c0a3837715ee001c5b6805b01ee09bc4a4808d071f009c21e426f882a3f7406c86bd006e0ff4438826f07260e3c15a405b80b617942fe88290f3e19c22c7c019042a051c2c780070b26100443887e90d7a09bc31a4593811e1fa22b4c5d30b9e2772102c5ff17d608120a3c147177208540a382f116f10c4e07484fa84331a4c7584147842a0ba410a8593062615a402d8219042902e605c814703ed08660038189082a3f7406c86610bca17f441485f516ea05a4268879f0ece2db4338821916c9164e00c82150cca163e00c8a6e8ad3163c2b48bd700ae273c17889b28b1f0ddc5bc82f105c62b422b4cbd7000d0dde16e800686d70dac17882e3147d0dae53682e714710c4e46a808f062500362f2800d201d08560c28adc801b174c20785e5104e20a4773879f0c06085476e800d259106161b5801906ee292c0c2828d0ad1162680591330eb915a616e87e50bca17f44158775104e3b9c1d883f513763c34204821316162b94341839510860d4c3a24377830a00645258aed06d60b742f2840f079e27e210fc17703d106162c08b0082ff05dc2ae4019803205fc0c28aed17da061e8d9855a830b0dac00cc01906aa0dda00cc019011e06140c380f723661c9c000871b1621006600c8187128d00661bb8187030a2fb400c84a907f6106c219861d140a087c28b8b3680330ddc0c380190ec2034c2b48a04843f178c8a38aa2803306141bb841b07f244a43b08e6b1e2a466c00c81c9043d15a6689855f816a02cc54e4377830e05fc58c418782fe06141bb8355030e49f43938b790aee2d0493e8b790e361a721bbc18502fe32ec1bb44b38e36253a1bbc2eb12b9090602b89b6830b06140bf805706aa26da0c2c05705d623d20bfc2e906ee2b72055c0f30be62f1434783d102fe06142e48241015612ca29dcbc507b61a3c5e490d90a750dde1bb82e906d6061c93e855b8e4e0004572871b160911362bb8581144510865d1871b1699061e20f830f075a061a1e7c3a5079d0e761788ad88723015c4e2437785d22b741bb82e912790dde17492d101ee0dac16e87e5014e20a43cf89f91c8a2bea1b5c057133d0c9e8a28e4485870754087424d85e2260a0fdc76703f5088e2c58581171906fe77987c9248906d61fc908a835305dc8f286d48243186c09040f1813603c20c8c013001e06a204dc191013610aa0c8c4950942128c66e411199da394c2478ce281e30dac675409f9c06386424b8de880470224041802a801706fc202809f001607b4011828f06ee03c42108111189a1df416a8c7d018e0aa433a806f1142088c220896c8047002c1aa8022825b25f43474037818e3082011cb0905d22df2005c09f037e1014011800b051e47c420c87a48017064400581ab135a064401181bf217e002c0588b57151628c45dd8b0911b62e945d881430259008e0c8800b035626b40118191001606ac7b04023813e008c0df87670d7a300c11b80368323027c0df80ed1dca008a076cf7d0f9e03b400e4023813e06fc011919503221af42268e868323002c0d5862f22ea28c40c892771c6606d20c8cae905da2dea011c1bf0ece008c00581bf035645d435e824d146202b40c882b320d608fa126c1ab22ea28c40c88b7d24ee4642011c6bd0192008c7a68a76836b0c0c5d741978e5a00020c8cb6b0b8e1a1a04fcb35001606fc85f809f146209345ab830b0321027e04f8751037d027e59a800b032e09340df809f217e2c245188ba516ae46d42ec8355061628c41f88a8b0c2a05bc3ce8ee70ab60b0a0cbc1bf013e105c0cb87612449065e5dd82ed161106469248bb0813f06fc0c8800b03560c9c0da809f134e065a193c00b03561d9c1ce421b81ea115416c41918322086c3178b3d162e157c508421b8322086c317800b161e0e4431b42318cda13f210dc00b073218bc0c881ab032f0edc2b44191837e162435e8405064e08c4535841f01e6086c0cb819105520acc15a81230086229a118cb09081a08c2193cb7d081e))) (q (q (ReplayFast.packedGroup 6 0x1662fa8f87042a1054330805902d202342c142f5801a2ccc12fc1e91621059612f8165156d0b1622591c682cb097c0b282f712b90596162816504be2dbc1cb8948858b0e7c12f8af702ca038400691291e2a04f405682f5072e0b142f285fd10521ef45ba838716261c3488842f582ca44a478a86cd073e097c57b80e1001a0bd42fe882910160b34894813d08162c4c5af8ee116b90e7e0b2825f01c200345328b1516ce1794386900f105244a43de813d222104d6386839f0d0a04d488841bf8e1a0e340df440ba2523c5409e80ad070e2dd217ac5e30bca29a2162ca67070e298a012c02516f1097e12f84110816179417a85d1081a0b142ff85fd0a1a24aa12fc40b05ea097a208c1650816103c2f282f504be174420683e908220e5c2c68f0088230fa420785e5006a3c02206c2f5066d097e006825f153a2b042e7818888170bd41f1c0e114810e761c38a74872f44a478a86cd010222241cb43878ba21414225857f070e20a42fc85ad0b5613921c3c7ff101641ca0c4c40f0bca06221bdc5e306f50b2e2bb840f05950dee2bb8f008577295c7708a84851305ec5ba421f882a2bb2100c50d040106261cd828882cb087c5ba8581043e062400680e102c901fe3b4807e843f085c10f82f505760cde0068aa285971794780421f94521794807821f058b103c54942bb82f62b3a129c5771651085e0708253042d099e1b582c482cb44ec2fe88290f3e0592125c79f0495094e07089e302f62a12125c7f510f1087e0068a04842f003452b42018efe17fa0f3c80912e5038607081e71d2a454c78a84070bbe2f7c0529129029e45a40f6800d0bea17cc2548465104a0b04100856517de1bb418f41f190163b820f3c0ab01c1077e80e8ee082f748243cf88290b0212bc48941518e1a0542070c0e102f62fb479581e716e905ee0ef80e102f62eb456785e32562452a0f3cacf05c62c020bdc0e102f625ea0efca2901c305ec0ef81f1001a079c3cf88290fde3cac070821717da249210bc8d50c3a087a070c00d03ce1e7c41487ef042e173c1258bed01c1092e1f88ad3160a18744bf8b550516311c185841107c5087e1fd9082842f2c645f68b3283e305ec795929283cf48244a38bdd1545077e8d981df03ce2fb450a41e78be6077c5168a150fde106c4138f4b102a05a40c58bbe83bf3cac212817b13ce242a0c7c40d13f105ee93c817b1e56063c1aa801916ea2b3c5a88b9d08160e1c5f3418f9e5600640bd920907e21e7c3ea8829031e1fbc00c81df0f4e0b2a0efd15d00322a54125417b86aa3cac0bd418f86aa063c93e8b78831f00345b68ab709c22c620c5c71b141505ee4f78a1505c627e20a8c38d24890276185838d0cad003618e800d0032054404e805b05ba278a0a8c31d001a027402d82dd02a206140bd82e3142905ee04e805b05ba27ba0a8c00d013a016c16e828d185e0c7401b8185082a054429f844d0b1e0364330816910d2326441091b682a314fc226815102d719840bb8a0a82a316a42e7821f140d027618e800d003202740c2815105c629bc18e800d003202740a8818500b60a340b54151863a003400c8a40813b0c7400680370aee0c7402d81510ba6003401b8bd310521e7c96b813d0bea14fc04e8185082a19840b4817b05c61d320bdc3b103bd054618e800d030a016c0a8828d05d22ada0a8c31d00b6003401b853f006a05440c284150ba619840b48fdd01b205ec1ce8ab682f70eb41878401210621a464c88210cf2196c307858882a30c740068037030a10542e9866102ee2aaa04ec5d303e60c7400680370a7e006404e831d001a06140f9815108d904ae2bb8238813b085c28d8bd280b3078c0ed856b1a1900965a0841302ee43845ba400d80b60b74795818b1482062c012800d0b2500d62bb88b0801b062c15d859f04522b3c449800c804b062c4f7818b0802063c1f685e50ba617f441987db22fa0e14414879f1dba4b2401a9287013a209c7738603025604f40b4805900b606ac0f3817b0a7e0094555417b82f61e3c449876a831f062c02d910b156d062e30f837b04a63cac30f856903e2063c79581f1042e062c281418f9e56140c0c580cd0bfa20a43cf8be914f9062e02d8401075a013484a870f061e4724397818b083a063c1338445066d140e2818a610a4a29f20f8c05b03e229ba1bdcf2b13c5094e1298f2b0c3e0bf454642538c3e3cac02d910b14dd0096187841d212a0094129837a83e310041d881f089a328b42688a1a8c3f0bd42cfc59f00b6442c50a459f8b3e016c8858b748b3f16042e985e50bfa20a43cf805b221621922c9c58113d516362c085928a3720a43cf862688af40147f2866f099507c63b09202809b0c3c0c5815903e2013201dc12b08ae1e2c01d43eb8b9e1fbc291901e879702d41e5405b80b60c740fd824101da187a168c1770dd61572120c05b011e0c740fd82410f9e17d42cf827f1869090602d80f700ae0b4202dc0070482033402b870504fe016c4db85fd10661f6c4ca899b07d6163202dc00704fe0c740fd805b0a361d842a0451b800e090406680570b6e17f4414879f0a362712313c9e3123e44f4520405b800e016c772861f80ae001c30ac2d113a117de2e9914903ed16de2e985d113111586902882887eb123475d428585020a146ea42e7808633f2168c53f0e4e) (ReplayFast.packedGroup 6 0x80c4fc82e9142a1e347b98a0b04921d847364265875a09920d4c30b071206a2148c28f0da603d4898841d222d0a0e0c8861a840700d485f8a330522179414c8283058e2fac4158775104e1f0c28585d1006a080c85f878d13f2282c20a8ef3071a1574539816901b2134434088e314510a6615e8283806a080c14185e505321e3485f8a210a160a8a163c035217e288215ec2bd05210a1e2938286858b15dc01b42bd842a00d410190bf0f1a281450580370bf628a2151ca2914161c342c090f310a622e214cc035221642fc5024291806a42fc08f89e2850742fc1aa89e284070a0c01a81218192100c101814f0ee222cc0c88120850728541818a3284fb310c16682a884e7226c2b1404d875a0132137c56d07d5095e08383ca8353104c0d4425387be11020c9c1930dad038e20180e28467175c8d040b98baa02e204dc56b0135088e42f8590843f103c10f41fb818e0a8a0f8c0570b6d00c629f803083df07bc13941dd842a2b6a0dac31d03f500de18e8036830b0c740c2419181820a4202bc1ab00ad060e2f7871c82db17bc4af416b880a48fa0b2c3670505038e0f580e2829b10141a3413f84d2006203aca2106ba27e202ccd271b5500d602c8acf006a060c03a85cf00b2059400683fb0ec205ac0f591291e2a15048778bef21060cc4886881f04ae0f94204921b0b0224c411c8dcb000204fc330403582ca060c02c80e107f61d84841814d0ad6163401a8397032105360b6816507f600340c187612126026402c817b13de44a40eb81d30299060e02c8ad90b0205b403a870d0bca21f4807416d80b20cda0b5c059066e05ec02c89ee81cf0fc4119407587c6016617b805912f601640b280e107f606d43b0807503d6177c8948f150a8239ac8778bef21063a5409e910d04ae029435c86b301ce05ac69c80db086a156a0b5c1eb17de177c00690ef0d721acc52b858114fa14340b584350d41039e2c087612252150449e90f503ae39cc15e8d4880eb06d402c80e70306160403a83ef02ca034c3b085cf046608e48fd816d13e9039e02c81b502ca034c3b080e101ce0ccc68940e780b2039c0da807502ca034c3b080e111ee09f45588d2d0b7a16644bf407582ca1d842e780e1001a077403a8581047247ec10a40758b0201d20eec0d3001a24441998a4f0a1a34aa0dac0e70b9e0164070800d036a077431e9129027a088c0f88a8d0bca1604386900f1052202c77086a10b32385c6d68e130e960a7c707422385fe2cda0eec1b501c200340ee81f102f628ca0f8c2ff036907760ee8a0314aa160429841dd8a2e07742f286ad140907762e789d70b021b220dac0591306003402c8183128e1604894813d0e1a16fa0c1c059030605ec4854183801a251a0b5c5cf0bc605aa073c2f701cd05ae0f88c7681cf01640738968826b11ec0c140e781ce01640068947225204f409a40e78b02173c02c816501c200340ee816b01ce06d48a586c90bca198a0dac9d923f606d2073c00d01c2039c0bd8a1a82d7173c480891512820fcc0b541dd82ca173c02c80e103ba1d8406982530446144c364826f0a26173c2f285f910521b240068a0514421c3405b82c484df0ccc25689da84470384006807507de088c119890a84a71d84311845a8467173c0b5c14902d5088e47b827d122e05241c341dd83ba144c2e786c905fe28ca0eec05901c200340ee407580ea23ea0eec5cf09e217f4414879f128e482448541b593e6285c3bb40e793f62c7c4a08a4d0bca1ab203ac91101ce250a02cc165001a01642b5807503ba00a41ce8223011a14cc17c8253036a0b1c11941e384de078a119c233042f328c1358da283bb059403a80590ad6038400683fb0ec226ec84981910b0243ec1ac4191811a14cc09480a101aa011c02581dd1dd2064203ac0590ad605940068217044602341fc81eb225245a478a88890af2053c05f85c908160ebc0e4842913460f9414c865108ea132403a866f0a69102e894814f1e2a1724444808d03c201c426243598b162c7210bc35908160e7420685e5176610e410b422384460162206c39d1451102e0708a85073b160402c435980b20384006858113fe294459685e508722c8a17cc08d0b3214cc09480a1018a226c0ee86cd0a4211dc231868909950b1e035845682d717942b085fc80b30594070800d07f601643b0809921260b1c87d816a842f2e741ac8a2082d72c9c2058a5680b30164006816b22523c5409e80ad072e085c1ce82f917660e1c5cb439d973a04d45c24217965e2c9c1c38b2082d705ac17c8a33033b05ec5d9416b82d600342058b2682d70164070821722523c5409e80ad072e29f41ce841080b301640b280e107f606748fd8761178e26ec04c8409070a05ac163d12903ae385a0b5c5d1081a0b1c073816b14590b1e5428a89058e278a206c2e10429102e0738a04833b0164006819d081a0be45dc9129027a17442058bb2881b0be459b42f58a9e2c420cec05905ea0674073c5e50ba2039a17ac05901c2003417a840d05f22a1a206c0e1081a104617c8a82881b038417c90870b7a278217ac2f914a9016602c9129027a0bd45d18b9d0b9e102e386839f9dc2204c3e0911085eb0034593405980b228840bd8b9c858f0fbc119853680b305941fd80e1001a295c2f28a050ba617f4414879f058e04f402c83af05e9)) (q (ReplayFast.packedGroup 6 0xd400c828f00aa02c60048947123e18cc0f4894e805b00c4016800923f623d44bd895d031e173c1f48189123d00b601888f5031e00642788147036a257200cc035004a03da004c057003200b400480b1020e03dc070899e816300b406e80d88033006402b802d0012063c4cf4019805a002429f8187005a002400c89850162267206ec025133d0366016813f11cd00b602b802c818325ec058890a805b002400c802d018203367208031000e263c4e288f501b20802060c031006a03dc7208007001203048d98009006200d407b800700321c9c05380011052062c3cf83f115721082060d1b306ad009e2f18e410062001c95887270bfa0004414818b0f3e0fc455c802680eb178c0188a1516ea397c0a4856d0bed00b60188009005a063c21b402d805a00de20d81c2805b063c4db4009806200b40048a4a805b00b40048074805b00d407b8037001200b448f89e314fa1af42e985e30a1a0bbc05a85ff14de20a43b088d10f3e2a14384909d0ada471c52b844b087a29d201bc009006e01d602b8994806f00dc01a8009005a152c3794037923e002601b8009006a03dc06080cd042a01d40738b00819b00d407b8e410255030601a80f7001200b40608215126e039c47c40c19c82105401a840501ee25ec2b6866102ee253c174895d0ec2420a004c009006f015c4e2899f06ba23d2004c5df005a00d42a587f10e12001c35085e50a7a4ac42fe88330fb6002411c817a8013179429e8007256217f441987db0d42087c33081751fba07cc02b897b12e62574437893d04de064c06080dd089e00243c4814a805b00dc54680cd027e00b2066c037033a286400380cd040a20a43cf880b03be0bcc0c241df94ae286453e916b13c6460415d419d923e00de0ce8185006e077c0f88e551dce209c3f78bb283e3260c0efc19d05da06120cec19d03be001c10a85e515f62c2c5828beb105220cc3cf87db22d627e42ef817b842a03045768d9302f62c020efc35d174e14f48c2419d833a001c4bf85e5128e06d448580e712f506d62ef8d9312f605ee09e817a833b2574126893c81cf15b407341938fde148c2b68f88831f153401a41638266058a0bdc5cf03be403a0a3c5770bc60e6c1f4913f0c52103c181891c800f001c0478034827f03dc01a4121848223a2081c0a51049037e337838081b3178c4e840b985164282058c5230aee244a04ec71b168101fe0a48d5680630094003805713a201fc0188057004a02741c885d105a226ba04ec07f00ae00944ea85b10ea2009404e802d800e00b204ec09d004a0e4204ec07f00ae00942e880a710521e7c4ea85b1004a015c0da89a9217e263c90489ca80ff01fc8fd8025000e015c4e8809d00fe1d840188025000e015c10681a31f2a1c9c1098da0813b009403f876107f600c400384171e4e10bc0f88385013a015c4cf82e1133502763b085e50d7a3a1c13f86fb0e1217f433f830880ff009402b89b7004a015c018800713a2016c4d483e9138a17441654031804a015c4ca8025000e015c93c8614804f48245ce4025804a1864012803500fe08540188027006e2ccc0c880b104f9009e20a80270ba615dc7ee80d90a6500c603f8215006a04fc01885c680ff00d403f878d0062009401385d3013a02e40c8827d00260a1c5d18bb90ab6142c20a81468173027403f8035004a06441aa827d151202c60098286813b009c01a807f0f1a02740bd81e916a1027601a807f0f1a009c1aa8a61013a2a1203fc031004a17d43b380b10206085403f803716320bc459b407f842a087c013820d011a11fc2e981ab020e15dc0538fdd0cc220a441980df01ba05d43cf87db024222b45bf8b6d16ea142c05c807f19e5040e0c780b18206085401a813f006219945374031806a02c4018821f004a00d40468193071e2c640138031004a02341d2889e832700c40c7c21f004e009404682890736227a081c035004e05ec08f8a84806300d40588035004a0234018813f071e295a018c035004a009c0bd811f14ce00d408f802702f60fc435e808d0ba60e6c26b857506f602b4159906b1df629fa012c027004a063c018910b02062c82012c025004e063c101910b0d26064c925819c840700942fa8767006a063c13480270b16080c28886810c0220cc3ed824b103620041478405066a2db45ba844b0431092e0c787510069080e5bf8a8d0bca103c1e7418f804e009401880350f1a063c10182ed004e2a345ac81e9006e06760ce8b36840708540bd8b00831f0d540184121804e0fb426b83a5084d00c601285f50ece064c7054025806a0a4401a80b1004a009c0188b6514ea135c2f28103164200dc2bb83ce820705ec5c64031823e00d2012c035052200d40588121042a00d408f80270ba617d42c58103043e3f7406c82e916da2c642828031072600942ce8835075a10b2090c035023e009c2e9858b0242179410f85fd1fba20a406c824a8243162c5378a7d079a0302081c2e914dd030626b8102804f00d40908a210ba20a6401a8203011a04a406380c104fa0a1c148811f0a6603640c782a3142a28140138cbe854717441018299011a00d429980d9023e0a4409480c7018209f4143818f13c628543c689f9145a282c12481a8831f063c4f19287058a28120c7c18f019a0fa41cd8aa513c50a6650d8a21006a080c1488505006a) (q (ReplayFast.packedGroup 6 0x80600389de83e3001c53c41ef800e297a0f4c00714a507860038aa083bf001c59241dd800e2cc20e4c007162d070e00389d2837f001c55441b5800e28f20d4c007158906760038ab28327001c566418f800e28420c6c007143d062e00389088313001c5744187800e2eea0c2c007174905fe0038abc8213042422e417d9ad635cc2428d6e82f7028408e922a82ef179c0b885731cc22f2c3988f1a822b0454682417580ce11f20abc83502a313b42aa414b8bba302a0a3c5db1f1d04d604686928257001c5184101800e002c2ed810102562cdc1158b2716421a0428381471e8e3802095c30317722ecc2808a328203001c872800a80eb0094350915300ea4542078c0250d42041407340e39cd63a54052843481b3001c2c28b70819b450c0be40c3800e2e5204dc0f10136030c21584991d51030e2528e4c811f001c58b870d16e102160038ab305ee256202ac02d08d60094350840300aa0a3c20c80290f6a1f34061889b02ae00b402a8f0f03ae44a2035c5970ff901560358055005a11ac01286a1080607ac2a5818d22523c543bd880f029e030c015808524363e0c507910323562fbc121881f23120f92042c3af0e42078493486d900ce2b1a010c021050d01ae016854b004a1a842cc869300aa00b48948f1503ae01ac8d58029048a449c430406b805a1dec78a80250d420154894814f119e07540eb85990d2611ac2ab91591eb21b6427e806b04c5015601286a1031a44a478a814f119e229401286a1005a3c54894814f119e27c42a581d7031a015434980c308d617bc23d865f026a171427c8fa10486218202ac0250d420e0432d806b01f100b601685dd004a42ec350402d80ae001c07180070062015c894814f1e2a233c09e8889004a1a842a68c6d005a0bbc57981dd15f2238457e402d88f6021430b4025804a3cac003802d22562b54016912b00aa16bc0474055800e00b489583ff004a0a3c02a80d915aa023e18e808f019900b6080802d0256177429f81eb080e44a478a8e9517be053c88680a50bd6172c94c84fa828f2cbc5938b371c222c82016c02d0256251c0128147220a04aa0a3c29d00361dc41b785dd08060b0c10341018c8204aa016c02d004a04ac852814f02aa10643b188bd21f21f74308402d825643940a381010256009434d802d0f8a179c1cd83e916b20f9c8be8b510fae1c343208775168e1a042794147820204ac012869b14de2d040df8b74827f17545d3410182023c540959129029e101c012841d0bba14fc0f5829517be3d04052852b163504060958025053a094420e828f02020b52095c12b0a7e001c327412b8052039a090c007176103de0038ad681cf001c854805681c7100c147926714ee1af48ff4025804a038c8958add01c644ac01280e7128e190c895802914ae306c3d6881905ea2cba073c0e3004a039c177912b1631039e071912b004a251a071c02505ba03860038b3481bb001c56a40cd800e25da060c00716e102c60038b2a811f023c0038ad512363bb44a6408f800e2c3c7768a5280eb0f446284025804a001c5848075004b0094894814f011e3c5420385dd0bda14fc0f5885b1d2a2f7c82480a50b960b0401ec03d0a55023e3af881c80eb01d4177808e814f001c933408f804a023c2a69129080e177c628803108361d846c781c90861023e003926700eb24f401280570bda177403a84072252433c3fd8c5112c501d6126802500ae190c4ae4031800e2df2012c0250062016e0038b08806300c4012d0e50049015e0038980804b009402b8b0b160219041e28af51c222bea02bc00724ce24e2012c02505de0932018c025000e0bbc4c040278dfe14aa012c025004e0fe43b09083216a001c4c08a8b161246bc5ab80db0351009e00390e516f900960128b75000e44a42ef8bb10ec61822012c025004e00a489480310ec61832018c00716ae06fc5454027804e22243208b6516da38445bf4027800e2dec1798ae8804b001c4ae8981123e06fc890894e80331d841468362801b0f447a5400989aa320a003c0091e56001c2e9802700b600642f180250012442c0068a7d123e29bc2868326801b009c02d8025001a0d7c00385d3004e003402d80092216009400c828f07fa0c7405887cf0452029a003c02700b6006400680070012278c13281e91415009e018802700ae47ec0044027800e009c0048947140a2c641148f2b14ad015e0138275128d00d65d982fd159d009e018800700ae033400c80c1004e0c0403a4027800e015c0668019006a10144dd8026800f015c003402d951a0c1c48f4007811e001c4ca8f2b0011001e047802d020e001c35089c50ba2179428685ff104e3b9c60a89af00b6002406e82f7133503760f7924e81b307ac319408f811e002401a805514fa023c004803500aa00642e885e3005a14342ff882b0eea1bcc01a8055221600a452b8a8502a22982047c02d0a7a0c0404740a796da2d04286817e811f177c00c80350012023c8fd8c030fe2195406c81e91681023e083808f05ba006401a80091632239412f408f806a023c00c8009014e4ac4413882b1dce1dd460a80dd16a21c344268b5881bb00d47b885df051e17d420e81ef01b2082c310810101c60b6c3b340d99ee2177c147840303d610740f78f41249a082c22a825102020b7a016c031005a048420381eb0012) (ReplayFast.packedGroup 6 0x6fc18585c10325033e3b080e3013102c608380b081530c2405480b9860200c205bc0f705f600c2042c301010902c686f80b7035102a60c38761000e0a440c380db0162152c7438d5b0e1217340549227040207a492180ce8153061c058854b1ab61734743870901b60c240f78219043e08a4101916b02821e84406913501520942058c0b101b602e401b812a8173061c18491fb02dd02c606d830907f6001c0f281f301a602c40da81e903de07c419983f322d6429c5f0879d0172092a058c3090162087c12b80a904a216f410140b181ee06140ef8be90f421e640588c6b015207720c2c00703e602dc06981ab0282159a0b7c1b505ca092a06dc187032a001c8fd805701b605bc10540db8416104c0c280db041d061606e87ab0f3e061402d80e122d604ac2a582e501ed0656003819505220a540d5837281b7015c06d805a832b084c003820b052a00c402b80dd01c20fa42098195084e015c2d385ab0faa037440580e10a720482109c761030d081637186dd1c05044608882e305c20bc467241ed8c4a1c8a0f3c9751b490736003819d883222ea0c6c5db000d062e11e8fb10177010c09440b7816e090c05d818a816f02dc059818c83370a6c15181e683332cdc0a082bc8313116c4948cd682ff184c7da40cd8eb21d6c13c89cc81530c240c48037014e02a471d827481530be411185a5031222242ef8407061200dc053828d05fe07b405480cd23561fc435986ed0de205fc1db841f24ba2f440cd8c231dfa3d0423c82b882ff3a4c17a808f05f605fa066c2f9044616940c4827d006e0a34184810705fe4564066915d243606740cc80c300f6073466a419d85f209f40c48037051a0c2408385f1151e0ad42718f2919aa366403d8214819b0bfc17c8189006e1c02054c2f9044616940c485df061200dc053828d05fe17c40f68bef1d2e43bc8ac9067076e1ae4054819b01990626095818905fe077c8ae821911160812058c143016106260c480a70611062617f80e104de04ac116915d1e560c2408380d307e22ae43ce80b503ca48641098189033a2f8405c422da2ba09bc018830905f204ac17f85f104fa0fc455c87a10f7e1d846ad8e87013216e4384921b070a033c1018587045a08540b4823a84df0be413e83091e564574137812b07324232184c00700ad0bfe003829085f30be42cb859901860c245f68c9524fa0be42cb859922ba454c17f82950cbe0ed403e8ca704f6443a184d27d05f2165c02b42ff85f2165c93e829085f30be42f881a485f349f464a8bed048909360e4818f0426222c060424584ea0914174824c85eb0bd473d8e7d094239fa17ac2f51d12125c74842f58936125474542478d1a091c34941ad9b3a33ec0d68d7a85e30b8c2458cf485c7044417084a10912339a170c4a509460fd2088c1111ca6129c2488eb485bf16e471c42db87fa1162168cd8905a232ca16ac7e705390b460d68d5881f3168404a847b22721ccc7e7834101f10b2e8408ffa858f3a0474684dd1a310b16349809a809b01345d542c38ca61b7a124c7270d262d8c5758b3f013a1a141248e76856f101435b82b683af08fc5b641d18b7636420e5c5bb209d05560c090fc823f165c081ca13009a28aa076c3ed18dd0136083804d05820b12026cbb3009a0fb40818c6f13a9013617481030a022cdc77685e708020fb45ac8b0b075a0c3c076804d0d2e05a41d283e682072a340c381730bda040c5cb859b0349040e23f8a8d030e05cc2f681ed03ae14fc080868f178a047c0aa853b08ce0f641e881d1020505ce0c38a8d1766041c4ea81cb058605a40b983c71a01075e163810703e60b040eb42c7a20a061a162c1870bb63d5c0ebc18703ae2cdc1628a3283af14fc18e81d7020226320ebc39b030e44a413e888903aa075c2cd8ba717662e5c18e870d08963a0c73d8cd322b2412c2528e7e858b44ac13e42c1839628cc894813d045e2a3215ecb37028a289a0e5c983030e426c5198b0b21960b8c56c409d813a2de2081c1cb0205051e003814705e20d545b241a58bb6182a0aac4671ead039633d85ed0bba1b340aa80e51b89051e1aa82bd028e426c4cf81a505821a3c0b4909b058627e2160c2c10956426c58242c387da3d6a160c53f213649e42ad41a5a1362bb2081d2a302060d120a3c0ab023e49f41aa82bd21362bb457d8b05153204040d2814715e906963548bc507a20f6429d927d0d1e19ec859847f0a0e15bc225846720da1f647da8ea3034a074472c42bda1362c0215dc0a700ad0ac681c917f1f650a8e40480b314410a766038bc3035a305a071c0e322be0ee2071c3f90bbe1d843ad86b30eb2193414e81eb004a3c5407186a0853b1d842ef80071e4e364c866841703ae0ee20dbcdd7196606dc6ac428d851a070a14cc50101810a56018829107360382148c0dd00ad0a361d3803083730ff41f28c5f0372031c143428b9f9e19cc18f42898e7a1cfc37186e91da90a1e1e990b884ff12643e8400b835607cc9164007800e002a13ec007056109d60038f5c84df001c5714269800e18fa131c0072079097e003851884a3001c5a9424d800e24e2125c007148d091600389588487001c4b74241800e147a11cc0070a3908a60038a08843f001c5874219800e2d2a10ac0071689084e0038b3c8417001c5ab4205800e2e6a101c007169d))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c6840500061b7c00b801b0046432c7ab812703aa05842d0833d067e13044304023800e063420280030dbe06e40c890cf01de0a0c08e801d026620f40b780230456056401c4023800e101400186df023a03bc07a90cb02c20cf419f82b08037001c20280030dbe06e42f590cb219e063400d80ef0506047400e81330b9620f4269816f0cde077415581608037005c003818d080a000c36f90cb1eae049c09681d500ca2fdc0b0815d067a0cfc77183db051e0dfa00bc01b031a001c85d8003037217ac86580ef0506005c08e801d0266045c41e816d09a605840b7866b0a5d006e00381912196063400390bb02be049a001c0ad000e0644865818d0d4a0ab401780e30292000c0ef874b003605ec011815fa2ce0584477852c8047001c0c68f57080a432c0c880230b4104c62238e008047008c25b84c1026213f40b08343029b09747b1401b83be1d2c0038003015a0ab407181490d4a00bc15381b92202064486590cf031a101400d81cd029a11d40158133107a049a0a6c137027a09f426282cd0ad600ac0b081310d8e0d0c2048385060629bc9388b7881af08440c9401b800e04dc3a586a5005e1afc880819121960634202816101ae057c78588ef062202141a1812701ea05b40b284228007001c0c68fb5015a0ab40718149029a001c86786bf015a0ab407181492202000c14182a9059a006c093806500e30ef4430401b9b6a08c43454003800e44043a582a7055a17ac865818d080a006c0df8179114201c40039101219606347ab81e10ea2000c1de82b0800705ec00184c1077a25d20f0c27d076e09540f0817b0982461c8eb886083c304dc0d18848837f09f403983b704aa459c0148d4f037a141c6e841498d4a00bc0dc80072202064486590cf031a101411590bb03ba44640d4874b005634cc0808b19142a00a45ba85bd02921c345b485071ae9038e15680ad000e44040c890cb219e063420281bf01c642ec7ab9119023e1d2c0d4802b1a66040459b8b770b7a2dca0d4c0811f09038e003818d1f6a09f40df8007219e2e9c15680ad2202432c071814d01fb2cdc0cc80fc829b1d2c003910105b60eec0a640e3800e0784154828304fa06fc352802f054e0ab435f81b90bd644040c890cb219e063420281a9227211ec0148db502de038c03181991eae03e41b0814c83c309f40df8007219e2e9c15680ad2202432c0c6840503be1d2c6998b37033207848b380fd820617641f881fd0f421efc40680fd03ea0e641e485c3176503f607e8b7682f30c640bc8b4306f21c9a0f0c5eb00e209f40398199115d077e88c8006838711cc8c3866902dd06fe003818d219e06e415686a5005e077413e81c3027a2e9c15380ad2202432c2028f57223204b42b5874b020617640fb87a10f3206fc03b83a9038906fe09e85d903ee1e8c401802f0bd6432c083829b024e03d4141813302621b1c2e5883d0846133c0df84e7042208e440381610f620c741a1822506ca36a41318da283bb08ac7ab81d5039b049c34982831c6a05ba096d279025a04da0e1c13d054e001c2f581912196063485d816102be23bc1888085022e10242678007219e2e9c15680ad219610140e18007220206348b3911900521d2c2258343144e2dcc1c291908387001c8678ba70d4a02b486581bf146506e60dc86bf08c506fe2ec84e903ed06e620280071f261b7a0dad01b058611820d0c00f002620dc0d041a9804610fa0cac18d0bb60a420a3d0ef028d064e654848d1bc1061e259897e830b0ea41d28395135504462658111005105f61638d1509b6345a0b7c4c70f2200a20b4c44b0051030e1e0919c805300a40618b64828f3c8c0b040c3a202030a051c0a31c0500a60a3816901861d7c2ed90e7005105a617e8b96828f030c55f90cf06062e5a0a0c5b50766329a067d0cf166d01e6880800680532e4c03c89bf0052286c0678b650282051c8978b84828f051c5908141018603b453a857d0f421e641e18c6b02d2271c5a341478282030c2ed80ed14ea0fb420081470eb22e3438485d7204646720a3c0c30ebe2e5c0a3830712d105060a18b8c819f00a450d8b9300f226fc2be80c3019e2c840a083f1074205bc53a817124e6089c1e487970f7a0c9445e416fa156030a067cee5019d01e603c80c32242033a03cc0c300f243945cb407980f225a41838b6480f32d940618b930052286c06790b314ea103c1f68101061e0eb42008b8d0ae2148c1ad8079172e05bc132837082df0bf455f40798802030c2ed875f219e1d6455f8b8513322fa434b879d02d2304a038c5a10c1500a6067816f16ca00a406185dd1b2604f401b8a75069a2e4c4df817d12d22e4c4df8a7502e204f404b83a900f249cc65084151f4601c40378cab09ee32920bec1cd15ea0ea45e0416f884a030c2ee8b93080e16d453a812b137e00b477b9129157e2c845c68b85027a1c342ea839e8257460411741218292157c49140b3a1be28740598ac081c705f40718d71090235b2071c48b092e35a2016d0cb225600b206ec5db2175036e3748ed6819f1fdc5c9871b168d02c605880070f1a02a2058c00705ba0152054c12b0416015c06e80e111160482042c01d0371006605481c30612061c04280190612041c0c380dd010a0154180824c810b041c04280dd019e02c417b81bf03c20e240f080cf13de) (ReplayFast.packedGroup 6 0x71641a8380837b379c0de8e0c837f40e484b8fb2836f06dc6fa8e0d0292379a0c9c1bf0306064c6ff41bf9bca04cc6f14031806207647f441bd81ae38020dbc1b702be064c6f041b79be6053c6f240f19c1a15146c340d9912a3d5a060c8671ead01fe2f58312806306dc03f83af006101fe03f808d037901fe0db83ad075e001c07881d903a606fc0e4818f01b201fc06041bf800e06f61808056836f06dc18441b98fc60da409980d71cca098472341b7820e074c89480a88363041c054419b88fe0902014c49d0051065624f80288327126c014407d80fa00a20c8c5090051063628a8028831312640144183892e00a20bcc4a3005105b62bd802882cf124c0144165892200a20afc48f00510576246802882b3122c0144157891200a20aac4870051053e24280288293120c014413d890200a209dc4a7005104e625280288267128401441318d0200a204fc809013d017e333805e824712ec7a3411f892e20e2019c03304fd04060d5832281cb053c07240fd820e03c207cc1950a5d03ce866800681df065496a40e385f2060a02fc05f08de093a020c5dd10b2010441140d7892a00a2063c36b04ce290a05dc6db003101ee03d8028813f066c564409b82de13d437c40998cda02160a8847c80e30c04038407385ee0c045564071860a0bac5754053808a06d2028c247001d013600380158ec60262007c09b099a00a2001c00f00a60e140038003018e437413e9101080a0054028804f055e21d4191400f80a6001c00180c721ba09f488083230006003c202804d22fe014c1c28007018e437488090cf046e0abc1438185059640ea00ac003018e01c40918053070a001c86e827d001e02bc880818d02de0c8c11b8073050e0adc239801480e3014c1c28003000e031c86e827d220209641914027907a054401340538006031c19c8003018e014c022812880a7001c2028003018e433c88090dd010a0acc143818d00a6022403883bd05ce1d2c7da4085818e02ea041c2c5005101c6014869300e101ce20281890052003c009816f013620f40a8929880e337346e884971ba9013606381fb1e120a3c90b87e0800b141c01440038006001409240399baa1ba43708e8e803f29b40b88b76803b01345b94005850603bc003800307ee0f5c0dc85eb2202432c867818d1eae04a42b58077003a04f409981d50b9620f413e84ef000a0e140e287970f3e00e4011801f22ce4042011c023026100e62608692800b04a4083829b007234146e68dd11b9e3764371800480733d5c0ea83a904f9008e3748978803f2e9c08185d9225e07e45368b77077e49ca00ec007223200743a586b7000604a40c68f57050603d407783f707ae06e42f591010322432c8678405004609f404180730b42130425b801f232e13e42e2905322da05541ba8039054a0c8c0f3401f800e06347ab800302524464141801d004617ac0dc874b080a432c0c8910107ee03bc07a808300e6168425b84c1062a0f5c00f83dd09f217148298ff508d200e40d88070803f001c0c68f57000604a488c8283003a008c86785eb03721afc3a584052196064488083f701de03d404180730b4212dc260847f0d6e041c18c88a10cfa13bc1a684f9104218e4042826d003e027c68184dd1b79007e00f8d08813f098c17684f6810b00045d38c4f0656097c3748df481070f5c21183bb04fa00e412a8d051b9a37446a784dd0379008e00391190e9604a40c68f5701ea03bc1fb83d72202064486590cf080a08ac85d81cf03b21a4c041802308463dcc7b182a5010a4832041c1d9039e08ac817883d02ae000409c8381013a0d14080403982ce317a011c0070bd6433c2029095062a414c90692390b8a0abc45084f907b619d41be401d800e000c0c68f570372433c00e8693002d007609484c1002d006e26f8c92802f08fc5d380171c061ba470c40178dca00e2001c1b9000e063420280ad00061b7c3ad8017004603cc141811d003a11fc1159167010605bc801816f04fa001c20286df0bd6440486590cf020e0a6c76c84f90b8a027c5d3801b065e0aac09d866f03460d3407c80e301ad03e66f88dbf057e13da071c31d0472201c3d884db044a06dc19d8db081af32a41358dbc813f081470286e71c45020e0c68007045609f48b38f572202432c8678473096a13b427a8c190a5e0a2400d401d800e06340118f5701de007408e80030372020c04f81510b41027e0148007080a1b7c867816f209619bc06b89048107008c08e8283002e000c05681b901de063400390bb1eae007407a80f3080a1b7c88090cb219e1a4c0b7865b107a13d423e85290aa645640ed8385075a0a245d3811f0492135c8c84023802e001c20280030dbe06440c68f57024e008c11590bb03520ddc0e78253051604ea011c127000e06347ab8017080a000c36f81b92196433c01191ff051e0a4c04184b724ea13f2041c27d00521a4c0418039013d020e33f809f0dca06646aa84971aa100e66f38e010dce136c5d34023824e001c0c68f57080a000c36f81b90bd6433c38787110046459c22984551f8603e2011c18d000e3d5c09384050dbe168425b8fcf0bd6020c00e84fd0d3e1c3c3888639098211fc00384050dbe13f44c8810700023d8c19d80231c32379c7008dc31bea136c12f40238e6a373c69882691ba1006e07e8ba6802f)) (q (ReplayFast.packedGroup 6 0x29c0558cf1030633e2055c19503123b2a053ceaf19be04e4752409b806e05ba03ac1630b9501be7ab8018805b3ed400c4021a2d200640f590cb005a100c0109128800b038c0028972805300a46578df302aa3792031c861241a40da030ccc304d638da008c6fb024e0044094401980320c22022c84b006f011401b4019814e02e400c80b900af177c1fc8057020e10cc20b8fb501760aea02bc7630ec2029a002c00501c6260a003c0dd000d015615080ce800f0c3400380e680971a4457880de806f012c094402da256015200ac59b04f900463b9809a801b00dc0088015005a17b42ee807501ca216410380c5017e12c40064015802200dc07e80ab00ad004600a82ff002a052c03180150296056c0a987cb07fe421413e80ad0166233c2328061006e01bc0088b0d1b7609ac65340b3802a052c0ad83ff210a00dc05940ad802a1f2c07d406381d604b200ac063006e0052031cf1500c60324056805681674a543959070815b02b401b82770502042c06580b282170a0413b84b907660a149078da48193018c03b813680c73c54085800701923ec40628f2b006e177425c8063076606fa085c27d006e015c030810b0806151c0a083a30411042e01b92ca80c712fc1109049038e081a030c06100c6114489b885880c317b48248f4b00c20f448b840fb806e0eea00bc11d09ea1bd400b40f781ee03ec75e813d1d8d03ee0c1814f1d6d03de7568e9b02b23a8a071c18d03222e9a067c23f159102c60678de2805302c401481651bc1038627585a081b71b7470240cf995a05546f840b7995205746f0407980f202dc5bc40bda2523c540d486cc816f17745fa81ba81670ef493140a9811602a46548183196102a609c8de7031202a204cc099027a0574670409999d2062474e40978d260162049c1dd1771023e0b38cac80370b1c00d817c811702a465640839da604e4762407380e63aac762818919ed01ce0398ea702f23382039c0d7005233ca038ce0b031232e2035cdef1c1604f46fe40659bde38840c18e0a80bb41b47f9812880b7064c0de405980b2016c6f3813d1be9016e0c181591bc101666f88de3029e3802028c06d0131013e37380da80430a3c20e87cf06d900567958b90802300440c283bb00a23742008c04f020e016c00a808f00b20174010807100221c9c50780e308c649ac377918a8043017402c808f002a013c39380fb0042019494d40218116008432e40658e4e11c42f486ab087e0ad4025889a80bb023c0278059002a03043934059811e005402782df1f6e0732028c05104fa016402e80fd022634c40bd923a80bb005408781e3022901661808395168101460d5818500ba06ac91d8113097e34c2027c05900a2013c1dd919880bb046c6534059809e0612028c107012e013e028806b011e005402d8083009e019402c819100ba19b403988910d21017644381070126411c369805d00e501660328031009e0144047806b01fa041c05b8067198219b489186910c8e191444891ed00b2033c4f78d291aea048405940b780ca020c028808f002a016c0838f51208e1b4c7cb409386423bd2032c0512535013e028929b009e041c018806519822182032c051002a041c04980b71912011403240938226042c6918d2102be3492032c015036d013e00a8107200a04440188065009e024a041c051002a020c08680bd200a315408840bd802a014403581db0106043405e8071051e0b5c1e88693066a003a05ec4f5022222447af408380d601c40ed8051002a041c041805d017a0b4c7a840bd820e076c0388083051e3ff4644827b008a074c0dc4083851e259c8b0405d851e0b6416b827b00b9014605e8107011e01ac07e805b2352034c7c6804b0092038400a800f18aa184400a800f010619143788050810700545e686d30105038601f8c88817b01ac07e8107021e00fc8568092816f02dc05e8d4502ae350205ec13302be34f205bcd431a7e05646a340b199560524654406b811e01ac0f0819d011f02e417b80b101ed005600a859b020e0a4407080150b36041c2cc8025011e23541808299031d023e08380150b3200942cd80a70033457c0d84015802a029c047915f0db6006400ac08f002a165c04783af033a0782012c0250d4102a670081951bc5023e05e808f0b2e05ac05e810701fa02dc054929b1ca2043a0b5c3ad039902f604780b7015202f4067c301060a0bdc0b5870d019e2a6a0b5c2f7060207248678aae811f041c14880b70152023c05ec07d1969023e180808e816f041c05e8245016e0a44147816b080a1d2c8ff416b82d6029a066c1691d4902f60f7859703d2176c867840500e20a3c8ff81cd017a1d2c20e80cc83d307a4867807083d3165c13281cc815302a408381e900e2433c94a41e98152165c0f481efa1ca076a0f4c107080a1e1420e81cc815302dc083824501fa10143c2841d0151079e2f581e50ce6418a0f2d0611ef5071681781c480b707940f7805b216617b479585971b8e106c0f341e583ca016c8598f2b03e21d940f441f18c22016a0f7c05b03ca21748598f2b03d30be40f3c7270ab60004177809c83cb3cac4b041e185d6156a02dcf2b00b602c413a405b9e5603dc172805a83bb1c6c5ac41db86020c1417b8ab483a73c4c0d982b2809f06dc0278872839b1c9c000830101390726180830516e5) (ReplayFast.packedGroup 6 0x12e6f8808f1c01011667081391d6100d60a080348077032427c403399620564655401f9d3a0564758401b824e04940338542802f02dc09e801a80230314067801f0022012c00b804502b600cc87a803b039e221c1ea8001013a0e946cb8e791cb60ba41a9854900bd00ee06280cf009e005a019c0c50d26005e062805d00ea020406780c5002e0264339803b006502660628058802f01d400f80cf018a0264050811d002e03dc3738ba709be34740ac8d1a802f031406780750132005c050c0c5019e01d4040812500b219cc06484ff014a000c05e85b2813302ac0ba805880eb004400f80c5019e02640b7883501fd012e03a80110142031405381cf0096021c05f8754814f0314067804f82b6011402740a1818a1a4c03a4099818a017203ac0c500ba01d203cc0c51fe501d600880cf018a01d40e781c500b101d60628078802303140ec80110d2601e2008c0c503b20174067801102b6013e00f80b68023049c0b7801109ea00ee01186f4802b031402e8127019e1a4c0b7806d08fa02ac33b80150126029a00fc0c5019e007c0278183027a37d403a80c5027a007c067804f0036073c6c081d903aa06ac04c86471aa637e401d8dce813303140ec81cf0d222bc4025866f169a02641a8834f1ccd026669a8e5c80eb0314067801f009e04f426d8df6809f060c0ad8835035219cc23e86f5051218b43108ba70436136c0b48e7512e23b5201ac11d029500ce4b286730df1007e06280230306062422480cf003e33ec0ad8098803f031401180cf003e00cc0ba8271015500ce0c1813d1d7d007e0628023019e056c0d98148803706246554015802a007c144812709ea05bc006805c802b006c00a8c3b001a007c07b828900ce19cc02780b309d5007e36d800d0d25005600a801b801a3fca00ac00d01ce006c06786db0d26005200dc6db001a16840408693051219cc02c400d818a006c01984c1001a039c00ac3bd046a1b943738e8a801b00cc26080a10ad60314065803300ee0054073800b877a08d400e800b027e007a005c01d001a002c081401f966e00740a2803516ee007c0e08fff1dc100d659b8145006a3cc400c800b145500d60b98a8680670314019801b025201d40b081ff217e00d437380c680eb01d4062803301ae44a413e8199050209dc0738003077a062c6b040d780361b9c09380330036036c07086e51c0101d6062803304fa006c03a810701ad01d60938129018a00cc00d8161008e07ac05680f30dce1b74679807519dd041e3738cac81af44a40cc8c9e80eb035c03a40f3818a058485f81ff006b00d40854033806612ec050c0bf0df500ce05086db0036031408380c7006603cc87a82351b9903ce07383bc818f039c1de82351ba1028607380a1018a08d465340a1818a0ef203ac4ef00e9006e00d80cb018a005406382d10342006c09380c7225204a4050800301a9031e062801b002a049c00180e7010e032c0b08147235602fc01a80f3026e03d4063401b818a041c25b84c1097a039c00183bd046a35f47468e851d023a6471f86e904d2057c69d811d003503ce0938129187602cc06b804702c23e7400c8e0302e201d437184ef1b3d038607a8f9e814709f406787ae811712f47f9405b80ba016c0798692810b01dc18d8139035901e609481270142000c043805d02de01b4042912901aa004c0248079019e20d494c8c8b107901e62d0802f00f1021603680a10006011c06a81eb0d9a168403cc08702a100d606280cb04fa0584928808701ce43bc3a781f317be041c00c82c116fd00be16a827c804702fc4948097004602ac23c866d000a059435289290b423804051808b03b21cea011c16501ae02cc352869302d602ec3a5875301c2058c0178085024e05d481784eb02ce00040118ba702fa379c03c8169006905f60c1872d1bd5059e35280a3032e3802070c16702fa07ac74a8bdf01c241020bec0050d26034c7008d0b02622e9c86f898282cf0014349816682d71a4c0b28003000a05ac0b3c0cf02ea059a0b5c003000a02ec34981650e9622840b5817d02ea36ac835808a82fb05ac41a81750b4505ae2ab864b0e0e2682042c06d0109059e494808a82cb021c0374163806e406a0adc9650e72049a030caff00c2056c10b415f833641344e4415b84ee098414f888319910186030827704c2334202ac2b300a9055e262802881d7021c07540078192001a03ccb7302d22e9a00cc0790031005600a801881b3036400c415583ce00620a9c1e500310306060801880ff01fc00c404180820062029c0530031053e0da8018820b041400c414b9ef600620a4c17f003105060e88018826b0b7c00c412d83960062090c1a50031046e2618018822b136400c411388760062087c22b0031043646c801882171b7c00c40fda2ce006207dd0e5003103ae85d801881cf2fc400c40e58cb2006206fcfad003103762f4801881af181400c40cf8b2e0062065c595003103262f58018818b166c00c40bf8ebe006205dc763003102e630880188167181c00c40ad8bba0062043c5db0031001e003808d010e37cc6ff805d027a3792043c007011a01740438df10292378a043c15701ae3782003c019011a021c05689650cda184400382df01661bbc3488857141e03a413940b3826a02b6046805d00b502ae001862a809f013c18b8ecc814f))) (q (q (ReplayFast.packedGroup 5 0x2ec09084c1096e02242b58003010e0b3431592a10ea6409436081ed001600ac00483e08057000416683ab0c56001c1a4832d2062096c7b1400b833e00040448077000e09f41668101077a002c0198039120e3f9416782c910a240c40d3818102963f3c05288aa803f196c7bc803a803b00f42e5401b8222055c324803708c5005e001925501dd000600f86930036005c000801d023a0c8200ec01f0d26005c00086f1000e017410e804300a9005e02e80170037016c00f869300620074003866d00363fb403684f50c8a03a427686f70166045c028802b015e1fac023802e803f016c00f8001016600c402e800700b2006c2a887eb1079007e02e80a8803b001c06e8074800302e47058001096e00d400084bd09823884689805f1bdd00060008045003e1124705813d003a013a00fce0b000201140478ff3003d0116003855900e9007622480b9098201aa000c045000209f400e804500e2363405c806b00ca019c1a590071bbe06bc6af401d80b601cc00e84f500f21be43c186f680f301c403c401d808a01cc092803f003901e63498064803b019c00e407380d601c67f9804580e6011465c867f032a04e4753800500f101160228cfb1e8e01c467040459c1601147a381891bdd01160c48073000a011403cc27d0eda0212039c0731e8e01e403e8ecd02f233ea03ec13b026633ca03cc0731e8e020c67b406391aa005413e405f8dd2046408f4041802600fc020404d905e08ca019c3bd00c500c600285a0803b001c04a401181920452003c165000b031404780c5000a033c01987af015100160e780048003017c00880eb106a0e0c00e8007000a019c418801511aa000407880fb0262024a00ec0310701004607d8693000a042402c40058022022c0024011818a023a002c0c500b20314067800703b203ec002809c800f013400a80fb000e02340088081019e07643498079004601f41c18673038a0a2400e8ba70126033203ec08d000e03ec349807900b1017e043810e809b013400380111c15013607d80b9018a0014705401581d6005402f804d018a03ec0d5800500fa026404b809d9ba225941c189511c01026634980a880fb048c04580a3006501361d7809900fa3dcc026407d81d6469a026c05f01f603143498031075e00540758001030e024c03e818d0bc1005602f80fb009a0ec41d780310029026620c80fb0176430488e80e4811f03ec349401980321a8203ac5a100b5012e7c68152805300a480c8110801f016c856847d1062188422f800f02f600fc0aa40338066012a00bc0170161017e05d80b8804b0414012404f9d723afc0c18e9c806700cc0ae81391be9) (ReplayFast.packedGroup 4 0x74018403d96ea000c01f4007800e103c13e83a7007a1fb2026c00301da2dd2000c00100c5005e02b80168097000434a404981f6038c00b40478002027a022c07b002d010e07d8fa0807f000446a403da11a005a01dc001012100e61808016806f02d400b40358a1e005a019c0fb16fd00c607d8bb2805f0004069402b81f61b62013c0fb1771009607d8a32803f0c1c00b401d85e6005a00dc001007e012a00bc0c9022a00044ae80fb00020ca200ac00101a1004e07d8098801b00545b6400b80020092004c0ad1045000e2f381710afa050c2eb8177077e013449a87310185000606480df000600040658471023603640608135025a006c6b2807f01ea02243578fcc8007077c0648001000e02ec09080030012002c00683bd03160e2c7d9400b824e03a40948003010e001c13e8001059a0eac200800b065a035469780ef002606840248711053a009c04d895b00c1002e0038001019204a400182cd07560cb413e812701d203540d0829d0026021c3a5801d09da005c322809a801300040648121097a130425b80890006021c16680090e961d3c00683ab0e2241f400580f90f66007c26a80d500a9007e00082cd0756022400380c90b960f8401d8f0b029a478a005c4d3052e007c7b1400981920484000800901de0032004c0010192)) (q (ReplayFast.packedGroup 3 0x3e8c5fb847500d2052c27e84d3004200ac02184630385003e6c18035002e2db2006c0ad01fa0062003c001001609f2001c001001609f40018001800a0004008801f14290016000800504fa002c01240058002009400b80ad000603f400c812b0065000e0d58003008200ec0338407029e023c02c4003878a004a000c001000607cc01780470092342a001c10d0022021c01f804d021e09f2000c011000e10140018049010e07cc000827d008a00b465680230096014c0eb400183e606ac002800d006e03ac024800102da348c007801b0051000e043800700de0014065827d007a044c0018b05003a009a001c0031602) (q (ReplayFast.packedGroup 1 0xe40194001800a0004001800722520834006853f002600240b8801f001d00260058443002a04bc0044013801a007c0b8853f0016083400781a30886) (ReplayFast.packedGroup 0 0x110006007c001800114de3cac00e8aec8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29849 : (runProg 6 (evenMask 217) (s29849,get4 s29849 0) p29849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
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
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h63 h64 h80 h84 h88 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s29849 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z715,Z5122,Z715,Z715⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6130,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7462 u16 16) u80 80) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z172,Z4132,Z172,Z172⟩,⟨(R u24 (R u20 Z1006 20) 24),(R Z5293 u106 106),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1819,(R Z6566 u64 64),Z1819,Z1819⟩,⟨(R u60 Z2645 60),Z7692,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u103 Z345 103),Z4758,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R (R Z5571 u63 63) u106 106) u127 127),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6932 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z541,(R (R Z4897 u63 63) u127 127),Z541,Z541⟩,⟨Z1410,(R (R Z5754 u102 102) u106 106),Z1410,Z1410⟩,⟨(R u60 Z2254 60),(R (R Z7298 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z774 u80 80),(R (R (R Z5164 u63 63) u102 102) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),Z6286,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4419 u63 63) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1111 24),Z5438,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1835,(R (R Z6764 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2720 113),(R Z7742 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4799,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1327,(R (R Z5616 u63 63) u127 127),Z1327,Z1327⟩,⟨Z2083,(R Z7001 u104 104),Z2083,Z2083⟩,Z3045⟩,⟨⟨Z560,Z4979,Z560,Z560⟩,⟨(R u60 Z1429 60),(R Z5803 u102 102),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7397 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3817,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z932 u84 84),(R (R Z5221 u63 63) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6343 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),Z7520,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z276,(R (R Z4588 u63 63) u127 127),Z276,Z276⟩,⟨(R u24 Z1158 24),(R (R Z5474 u102 102) u106 106),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1864,Z6800,Z1864,Z1864⟩,⟨(R Z2783 u102 102),(R Z7797 u104 104),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z471,Z4828,Z471,Z471⟩,⟨Z1354,(R (R Z5662 u63 63) u127 127),Z1354,Z1354⟩,⟨Z2197,Z7139,Z2197,Z2197⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z589,(R (R Z5022 u102 102) u106 106),Z589,Z589⟩,⟨(R u29 Z1469 29),Z5966,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u20 Z990 20) 24),(R (R Z5257 u63 63) u127 127),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨(R Z1762 u106 106),Z6422,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2586 49),Z7582,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4719 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5522,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1943,(R Z6847 u64 64),Z1943,Z1943⟩,(R u24 Z2847 24)⟩,⟨⟨(R Z508 u106 106),(R Z4861 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1389,Z5712,Z1389,Z1389⟩,⟨Z2237,Z7204,Z2237,Z2237⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z616 u80 80),Z5069,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z6043 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2382,(R (R Z7444 u16 16) u80 80),Z2382,Z2382⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3691,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z721 u80 80),Z5133,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,Z6178,Z1553,Z1553⟩,⟨(R Z2482 u104 104),(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z180,Z4215,Z180,Z180⟩,⟨Z1042,(R (R Z5302 u63 63) u127 127),Z1042,Z1042⟩,⟨Z1823,(R Z6606 u104 104),Z1823,Z1823⟩,⟨Z2666,(R Z7705 u104 104),Z2666,Z2666⟩⟩,⟨⟨Z354,Z4763,Z354,Z354⟩,⟨Z1254,(R (R Z5580 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2043,(R (R Z6937 u16 16) u80 80),Z2043,Z2043⟩,Z2946⟩,⟨⟨Z545,(R Z4912 u102 102),Z545,Z545⟩,⟨(R u20 Z1415 20),(R Z5769 u106 106),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u60 Z2258 60),(R (R Z7302 u16 16) u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5177 u63 63) u106 106) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,(R (R Z6306 u16 16) u80 80),Z1639,Z1639⟩,⟨(R u113 Z2510 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4511 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1138,Z5449,Z1138,Z1138⟩,⟨Z1839,(R (R Z6783 u16 16) u80 80),Z1839,Z1839⟩,⟨Z2750,Z7748,Z2750,Z2750⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z4804 u102 102),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1335,(R Z5632 u106 106),Z1335,Z1335⟩,⟨(R u109 Z2128 109),(R Z7013 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z3049 u124 124)⟩,⟨⟨Z564,(R (R Z4990 u63 63) u127 127),Z564,Z564⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z5838 u106 106),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2298 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z941 20),Z5231,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1712,Z6350,Z1712,Z1712⟩,⟨(R u113 Z2551 113),Z7532,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z287,(R (R (R Z4619 u63 63) u102 102) u127 127),Z287,Z287⟩,⟨Z1187,(R (R (R Z5480 u63 63) u102 102) u127 127),Z1187,Z1187⟩,⟨Z1868,Z6808,Z1868,Z1868⟩,⟨(R Z2810 u39 39),(R Z7804 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z478,Z4838,Z478,Z478⟩,⟨Z1358,(R (R Z5673 u102 102) u106 106),Z1358,Z1358⟩,⟨Z2209,(R Z7157 u64 64),Z2209,Z2209⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z594,(R Z5037 u106 106),Z594,Z594⟩,⟨(R u29 Z1473 29),Z5986,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4016 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u20 Z994 20) 24),Z5262,(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R Z1787 u39 39),Z6494,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),(R Z7605 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4738,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5537,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1949,(R Z6855 u64 64),Z1949,Z1949⟩,(R u24 Z2859 24)⟩,⟨⟨Z512,(R (R Z4867 u63 63) u127 127),Z512,Z512⟩,⟨Z1394,(R Z5719 u102 102),Z1394,Z1394⟩,⟨Z2241,Z7248,Z2241,Z2241⟩,Z3317⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5093 u102 102),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),Z6062,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z746 u16 16),Z5143,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),Z6206,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7470 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z189,(R Z4336 u102 102),Z189,Z189⟩,⟨(R u93 Z1076 93),Z5420,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1827,(R (R Z6626 u64 64) u104 104),Z1827,Z1827⟩,⟨(R (R Z2678 u84 84) u124 124),Z7712,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z360,Z4771,Z360,Z360⟩,⟨(R u93 Z1286 93),(R (R Z5597 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,(R (R Z6944 u16 16) u80 80),Z2047,Z2047⟩,(R u126 Z2990 126)⟩,⟨⟨Z550,Z4927,Z550,Z550⟩,⟨Z1419,Z5775,Z1419,Z1419⟩,⟨(R u60 Z2262 60),Z7313,(R u60 Z2262 60),(R u60 Z2262 60)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,(R (R Z5186 u63 63) u127 127),Z883,Z883⟩,⟨(R Z1655 u80 80),(R (R Z6315 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),Z7490,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z256,(R (R Z4551 u63 63) u127 127),Z256,Z256⟩,⟨(R Z1143 u88 88),Z5458,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1847,(R (R Z6787 u16 16) u80 80),Z1847,Z1847⟩,⟨(R Z2760 u62 62),(R Z7758 u64 64),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4812 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,Z5638,Z1343,Z1343⟩,⟨Z2152,(R (R Z7071 u16 16) u80 80),Z2152,Z2152⟩,(R u60 Z3056 60)⟩,⟨⟨Z569,(R Z5005 u106 106),Z569,Z569⟩,⟨Z1451,(R (R (R Z5846 u63 63) u106 106) u127 127),Z1451,Z1451⟩,⟨(R u45 Z2305 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z979,(R Z5240 u106 106),Z979,Z979⟩,⟨Z1734,Z6378,Z1734,Z1734⟩,⟨(R u113 Z2555 113),(R Z7538 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4652 u106 106),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1193,Z5495,Z1193,Z1193⟩,⟨(R u45 Z1879 45),Z6813,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2820,(R (R Z7811 u64 64) u104 104),Z2820,Z2820⟩⟩,⟨⟨Z488,Z4849,Z488,Z488⟩,⟨Z1370,(R (R (R Z5692 u63 63) u106 106) u127 127),Z1370,Z1370⟩,⟨Z2217,(R (R Z7192 u16 16) u80 80),Z2217,Z2217⟩,(R u126 Z3198 126)⟩,⟨⟨Z601,(R (R Z5046 u63 63) u127 127),Z601,Z601⟩,⟨(R u93 Z1484 93),Z6006,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4046 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u20 Z998 20),(R Z5268 u102 102),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u103 Z1796 103),(R Z6530 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2612 113),Z7616,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z334,(R Z4744 u106 106),Z334,Z334⟩,⟨(R u24 Z1210 24),Z5545,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2020 103),(R Z6861 u104 104),(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2877⟩,⟨⟨Z519,(R Z4872 u102 102),Z519,Z519⟩,⟨Z1401,(R Z5733 u106 106),Z1401,Z1401⟩,⟨(R u60 Z2245 60),Z7259,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5104,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),Z6078,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z767,(R Z5150 u106 106),Z767,Z767⟩,⟨(R u93 Z1581 93),Z6238,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4368 u63 63) u127 127),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1091,(R (R Z5430 u63 63) u127 127),Z1091,Z1091⟩,⟨Z1831,(R (R Z6716 u16 16) u80 80),Z1831,Z1831⟩,⟨Z2705,Z7718,Z2705,Z2705⟩⟩,⟨⟨(R u24 Z369 24),(R Z4777 u106 106),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1299 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2052 u39 39),Z6987,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u60 Z3008 60)⟩,⟨⟨Z556,(R Z4957 u102 102),Z556,Z556⟩,⟨Z1425,(R (R Z5796 u102 102) u106 106),Z1425,Z1425⟩,⟨Z2277,Z7346,Z2277,Z2277⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3808,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z5211,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6326 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),Z7513,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z265,(R Z4562 u106 106),Z265,Z265⟩,⟨(R Z1147 u88 88),(R Z5464 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1854,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1854,Z1854⟩,⟨(R u126 Z2771 126),(R (R Z7775 u64 64) u104 104),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4821,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1347,(R Z5654 u102 102),Z1347,Z1347⟩,⟨Z2159,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2159,Z2159⟩,(R u60 Z3066 60)⟩,⟨⟨Z580,(R Z5014 u106 106),Z580,Z580⟩,⟨(R (R Z1463 u84 84) u124 124),(R (R Z5859 u63 63) u127 127),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z984 u84 84),Z5247,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1754,Z6406,Z1754,Z1754⟩,⟨Z2574,Z7553,Z2574,Z2574⟩⟩,⟨⟨Z300,(R (R Z4692 u63 63) u127 127),Z300,Z300⟩,⟨(R Z1197 u88 88),(R (R Z5505 u63 63) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1931,(R Z6840 u104 104),Z1931,Z1931⟩,(R Z2835 u127 127)⟩,⟨⟨Z499,Z4854,Z499,Z499⟩,⟨Z1383,(R (R Z5704 u63 63) u127 127),Z1383,Z1383⟩,⟨Z2224,(R (R Z7197 u16 16) u80 80),Z2224,Z2224⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z611,Z5063,Z611,Z611⟩,⟨(R u93 Z1489 93),(R Z6026 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R (R Z7440 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3618⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4095 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R Z5280 u102 102),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨(R u103 Z1808 103),Z6546,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2616 113),Z7688,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z341 103),Z4754,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u24 (R u20 Z1214 20) 24),(R Z5554 u102 102),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6872,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z535,(R Z4885 u106 106),Z535,Z535⟩,⟨Z1405,(R (R Z5742 u63 63) u127 127),Z1405,Z1405⟩,⟨Z2249,(R Z7277 u64 64),Z2249,Z2249⟩,Z3351⟩,⟨⟨(R Z694 u16 16),(R (R Z5114 u63 63) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1529 93),Z6094,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2456 u64 64),(R (R Z7458 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z718 u80 80),Z5123,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),(R Z6138 u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z174,(R Z4156 u102 102),Z174,Z174⟩,⟨(R u24 (R u20 Z1007 20) 24),(R Z5294 u106 106),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1820,Z6578,Z1820,Z1820⟩,⟨(R u60 (R u20 Z2646 20) 60),Z7694,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4759 u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5573,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R u103 Z2029 103),(R (R Z6933 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z542,(R (R Z4900 u63 63) u127 127),Z542,Z542⟩,⟨Z1411,(R Z5757 u102 102),Z1411,Z1411⟩,⟨Z2255,(R (R (R Z7299 u16 16) u80 80) u104 104),Z2255,Z2255⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z776,(R Z5172 u106 106),Z776,Z776⟩,⟨(R Z1604 u127 127),(R (R Z6294 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2507 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4420 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1127,(R (R Z5442 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1836,(R (R Z6779 u16 16) u80 80),Z1836,Z1836⟩,⟨(R Z2731 u125 125),(R Z7743 u104 104),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4800,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1328,(R (R Z5618 u102 102) u106 106),Z1328,Z1328⟩,⟨(R u45 Z2084 45),(R Z7009 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z561,Z4980,Z561,Z561⟩,⟨(R u20 Z1430 20),(R (R (R Z5806 u63 63) u102 102) u127 127),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2293 u124 124),(R (R Z7398 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z933 u84 84),Z5224,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2532 49),Z7522,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z281,(R (R Z4594 u102 102) u106 106),Z281,Z281⟩,⟨Z1160,(R Z5475 u102 102),Z1160,Z1160⟩,⟨(R Z1865 u104 104),Z6801,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2787,(R Z7798 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z472,(R Z4829 u102 102),Z472,Z472⟩,⟨Z1355,Z5666,Z1355,Z1355⟩,⟨Z2198,(R Z7145 u104 104),Z2198,Z2198⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z590 u16 16),(R Z5023 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1470 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z991 20),Z5258,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6426,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2587 49),Z7586,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4720 u63 63) u127 127),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u24 Z1203 24),Z5527,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1945,(R Z6848 u104 104),Z1945,Z1945⟩,(R u24 Z2850 24)⟩,⟨⟨(R Z509 u106 106),Z4862,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1390,Z5713,Z1390,Z1390⟩,⟨Z2238,Z7208,Z2238,Z2238⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z617 u80 80),(R (R Z5072 u63 63) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1496 93),Z6046,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z722,(R (R Z5137 u63 63) u127 127),Z722,Z722⟩,⟨(R u29 Z1554 29),Z6182,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z182,(R (R Z4251 u63 63) u127 127),Z182,Z182⟩,⟨(R u29 Z1044 29),(R (R Z5306 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,(R Z6610 u104 104),Z1824,Z1824⟩,⟨(R Z2675 u124 124),(R Z7706 u104 104),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4767 u63 63) u127 127),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1255 29),(R (R Z5583 u63 63) u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2044,Z2044⟩,(R u60 Z2949 60)⟩,⟨⟨Z546,(R Z4914 u106 106),Z546,Z546⟩,⟨Z1416,(R Z5770 u106 106),Z1416,Z1416⟩,⟨(R u60 Z2259 60),(R (R Z7305 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5179,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,(R (R Z6310 u16 16) u80 80),Z1645,Z1645⟩,⟨(R u113 Z2511 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z244,(R (R Z4512 u63 63) u127 127),Z244,Z244⟩,⟨Z1139,(R (R Z5453 u63 63) u127 127),Z1139,Z1139⟩,⟨Z1840,(R (R Z6784 u16 16) u80 80),Z1840,Z1840⟩,⟨(R Z2755 u62 62),(R Z7753 u64 64),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4806 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1336,(R Z5633 u106 106),Z1336,Z1336⟩,⟨(R Z2133 u106 106),(R (R Z7015 u64 64) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z565,Z4991,Z565,Z565⟩,⟨Z1440,(R Z5839 u106 106),Z1440,Z1440⟩,⟨(R u45 Z2302 45),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3854,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z953,(R (R Z5234 u63 63) u127 127),Z953,Z953⟩,⟨Z1723,Z6358,Z1723,Z1723⟩,⟨(R u113 Z2552 113),Z7533,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z290,(R (R (R Z4620 u63 63) u102 102) u127 127),Z290,Z290⟩,⟨Z1190,(R Z5488 u106 106),Z1190,Z1190⟩,⟨(R Z1869 u104 104),(R Z6810 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u103 Z2816 103),(R Z7806 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z480,(R Z4840 u102 102),Z480,Z480⟩,⟨Z1359,(R Z5675 u102 102),Z1359,Z1359⟩,⟨Z2210,Z7174,Z2210,Z2210⟩,(R u126 Z3195 126)⟩,⟨⟨Z595,(R (R (R Z5041 u63 63) u106 106) u127 127),Z595,Z595⟩,⟨(R u29 Z1475 29),Z5990,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z7422 u16 16) u64 64) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4022 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u20 Z995 20) 24),Z5263,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨(R Z1788 u39 39),(R Z6502 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),(R Z7606 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,Z4739,Z331,Z331⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5538,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨(R u103 Z2015 103),(R Z6856 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2867⟩,⟨⟨Z513,(R (R Z4869 u102 102) u106 106),Z513,Z513⟩,⟨Z1395,(R Z5720 u102 102),Z1395,Z1395⟩,⟨Z2242,(R Z7249 u104 104),Z2242,Z2242⟩,Z3319⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5095 u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z6066,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7450 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z747 u16 16),Z5144,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),Z6210,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7471 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4365 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1077 93),Z5421,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z6630,Z1828,Z1828⟩,⟨(R (R Z2679 u84 84) u124 124),Z7715,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u24 Z363 24),Z4773,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1287 93),Z5598,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2048,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2048,Z2048⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z551,(R Z4930 u106 106),Z551,Z551⟩,⟨(R u60 Z1420 60),(R (R Z5778 u63 63) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2264,Z7317,Z2264,Z2264⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z894 20),(R (R Z5189 u63 63) u127 127),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R (R Z6318 u16 16) u80 80) u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z7494,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,(R (R Z4552 u63 63) u127 127),Z261,Z261⟩,⟨(R Z1144 u88 88),Z5459,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1848,(R (R Z6788 u16 16) u80 80),Z1848,Z1848⟩,⟨(R u126 Z2762 126),(R Z7769 u104 104),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4815,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,(R (R Z5642 u63 63) u127 127),Z1344,Z1344⟩,⟨Z2156,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2156,Z2156⟩,(R u60 Z3060 60)⟩,⟨⟨Z574,Z5006,Z574,Z574⟩,⟨(R Z1460 u84 84),(R (R (R Z5849 u63 63) u106 106) u127 127),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2306 45),(R (R Z7407 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3495⟩⟩,⟨⟨⟨Z87,Z3863,Z87,Z87⟩,⟨Z980,Z5242,Z980,Z980⟩,⟨Z1735,Z6382,Z1735,Z1735⟩,⟨(R u113 Z2556 113),Z7546,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4671 u63 63) u106 106) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1194,(R (R Z5498 u63 63) u127 127),Z1194,Z1194⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6829,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2823 103),(R Z7822 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z491,(R Z4850 u102 102),Z491,Z491⟩,⟨Z1380,Z5693,Z1380,Z1380⟩,⟨Z2219,(R (R Z7193 u16 16) u80 80),Z2219,Z2219⟩,(R u126 Z3199 126)⟩,⟨⟨Z605,(R (R Z5050 u63 63) u127 127),Z605,Z605⟩,⟨(R u93 Z1485 93),Z6014,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R (R Z7437 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4047 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u20 Z999 20),Z5271,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u103 Z1797 103),Z6534,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2613 113),(R Z7617 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z335 103),Z4745,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u24 Z1211 24),Z5546,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u103 Z2021 103),(R (R Z6862 u64 64) u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2887 u104 104)⟩,⟨⟨Z522,(R (R (R Z4875 u63 63) u102 102) u127 127),Z522,Z522⟩,⟨Z1402,(R Z5734 u106 106),Z1402,Z1402⟩,⟨Z2246,(R Z7266 u104 104),Z2246,Z2246⟩,Z3328⟩,⟨⟨Z671,Z5105,Z671,Z671⟩,⟨(R u29 Z1508 29),Z6082,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7454 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z771 u80 80),(R (R Z5156 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),Z6242,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2498 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z194,Z4383,Z194,Z194⟩,⟨Z1095,Z5432,Z1095,Z1095⟩,⟨Z1832,Z6724,Z1832,Z1832⟩,⟨(R u113 Z2708 113),Z7736,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4779,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1304,(R Z5608 u102 102),Z1304,Z1304⟩,⟨(R Z2053 u39 39),Z6992,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u60 Z3009 60)⟩,⟨⟨Z557,(R (R Z4965 u63 63) u127 127),Z557,Z557⟩,⟨(R u60 Z1426 60),(R (R Z5797 u102 102) u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2286,(R (R Z7376 u64 64) u104 104),Z2286,Z2286⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3810,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z928,(R Z5213 u102 102),Z928,Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6330 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2525 49),Z7515,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z267,(R Z4564 u106 106),Z267,Z267⟩,⟨Z1148,(R Z5466 u106 106),Z1148,Z1148⟩,⟨Z1858,Z6793,Z1858,Z1858⟩,⟨Z2773,Z7776,Z2773,Z2773⟩⟩,⟨⟨Z455,Z4822,Z455,Z455⟩,⟨Z1348,(R Z5656 u106 106),Z1348,Z1348⟩,⟨Z2160,Z7123,Z2160,Z2160⟩,(R u60 Z3067 60)⟩,⟨⟨Z581,Z5015,Z581,Z581⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z5865 u63 63) u127 127),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z985 u84 84),Z5248,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6410,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2575,Z7578,Z2575,Z2575⟩⟩,⟨⟨Z308,(R (R Z4705 u63 63) u127 127),Z308,Z308⟩,⟨(R Z1198 u88 88),Z5516,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1936,Z6841,Z1936,Z1936⟩,Z2840⟩,⟨⟨Z502,Z4855,Z502,Z502⟩,⟨Z1384,(R Z5708 u102 102),Z1384,Z1384⟩,⟨Z2225,(R (R Z7199 u16 16) u80 80),Z2225,Z2225⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R Z612 u80 80),(R Z5064 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),Z6034,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7441 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3619⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,⟨(R u20 Z1003 20),(R Z5281 u102 102),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u103 Z1809 103),Z6550,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2617 113),(R Z7689 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z342 103),Z4755,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u24 Z1215 24),(R (R (R Z5558 u63 63) u102 102) u127 127),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6873 u64 64),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z536,(R (R (R Z4888 u63 63) u106 106) u127 127),Z536,Z536⟩,⟨Z1407,Z5743,Z1407,Z1407⟩,⟨(R u60 Z2250 60),(R Z7282 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3352⟩,⟨⟨(R Z695 u16 16),Z5117,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6098 u64 64),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2457 u16 16),(R (R Z7459 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z719 u80 80),(R (R Z5126 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6146,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2467,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2467,Z2467⟩⟩,⟨⟨Z176,(R (R Z4187 u63 63) u127 127),Z176,Z176⟩,⟨(R u24 (R u20 Z1008 20) 24),(R (R (R Z5297 u63 63) u106 106) u127 127),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1821,(R Z6601 u104 104),Z1821,Z1821⟩,⟨(R u60 (R u20 Z2648 20) 60),Z7700,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z347,(R Z4761 u106 106),Z347,Z347⟩,⟨(R u24 (R u20 Z1220 20) 24),(R (R Z5576 u63 63) u127 127),(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z2041,(R (R Z6935 u16 16) u80 80),Z2041,Z2041⟩,(R u113 Z2939 113)⟩,⟨⟨Z543,Z4907,Z543,Z543⟩,⟨Z1413,(R (R (R Z5760 u63 63) u102 102) u127 127),Z1413,Z1413⟩,⟨(R u60 Z2256 60),(R (R Z7300 u16 16) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5173 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R (R Z6298 u16 16) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4467 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1128,Z5443,Z1128,Z1128⟩,⟨Z1837,(R (R Z6780 u16 16) u80 80),Z1837,Z1837⟩,⟨Z2734,(R Z7746 u104 104),Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4802,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1330,(R Z5620 u102 102),Z1330,Z1330⟩,⟨(R u109 Z2121 109),(R Z7010 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z562,Z4981,Z562,Z562⟩,⟨(R u60 (R u20 Z1431 20) 60),(R (R (R Z5810 u63 63) u102 102) u127 127),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7400 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,(R Z5226 u102 102),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),Z7524,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z284,(R (R Z4596 u102 102) u106 106),Z284,Z284⟩,⟨Z1174,(R Z5476 u102 102),Z1174,Z1174⟩,⟨(R Z1866 u104 104),(R Z6805 u64 64),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2791,(R (R Z7802 u64 64) u104 104),Z2791,Z2791⟩⟩,⟨⟨Z475,(R Z4831 u106 106),Z475,Z475⟩,⟨Z1356,Z5667,Z1356,Z1356⟩,⟨Z2199,(R Z7146 u104 104),Z2199,Z2199⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5028 u63 63) u102 102) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1471 29),Z5974,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z992 20),(R Z5259 u102 102),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1765,Z6430,Z1765,Z1765⟩,⟨(R u49 Z2589 49),Z7591,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z328,Z4733,Z328,Z328⟩,⟨(R u24 Z1204 24),(R (R Z5531 u63 63) u127 127),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1946,Z6849,Z1946,Z1946⟩,(R u24 Z2853 24)⟩,⟨⟨(R Z510 u106 106),Z4863,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1391,(R (R Z5716 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2239,Z7210,Z2239,Z2239⟩,Z3310⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5088,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6050,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2386 45),(R (R Z7446 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3710,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z724,(R Z5139 u102 102),Z724,Z724⟩,⟨(R u29 Z1555 29),Z6190,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2484 u80 80),(R (R Z7468 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z185,(R (R Z4252 u63 63) u127 127),Z185,Z185⟩,⟨(R u29 Z1057 29),(R (R Z5309 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1825,(R Z6618 u104 104),Z1825,Z1825⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7707 u104 104),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z357,Z4769,Z357,Z357⟩,⟨(R u29 Z1266 29),Z5587,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2045,(R (R Z6939 u16 16) u80 80),Z2045,Z2045⟩,(R u60 Z2962 60)⟩,⟨⟨Z547,Z4917,Z547,Z547⟩,⟨(R u60 Z1417 60),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2260,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2260,Z2260⟩,Z3422⟩⟩,⟨⟨⟨Z35,Z3761,Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5182 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6311 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z247,(R (R Z4549 u63 63) u127 127),Z247,Z247⟩,⟨Z1140,(R Z5455 u102 102),Z1140,Z1140⟩,⟨Z1844,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1844,Z1844⟩,⟨Z2757,Z7754,Z2757,Z2757⟩⟩,⟨⟨Z429,Z4807,Z429,Z429⟩,⟨Z1337,(R Z5634 u106 106),Z1337,Z1337⟩,⟨Z2150,(R Z7021 u64 64),Z2150,Z2150⟩,(R u60 Z3054 60)⟩,⟨⟨Z567,Z4997,Z567,Z567⟩,⟨Z1442,(R (R (R Z5842 u63 63) u106 106) u127 127),Z1442,Z1442⟩,⟨(R u45 Z2303 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3856,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z954,Z5237,Z954,Z954⟩,⟨Z1729,Z6362,Z1729,Z1729⟩,⟨(R u113 Z2553 113),Z7536,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z294,(R Z4650 u106 106),Z294,Z294⟩,⟨Z1191,(R Z5489 u106 106),Z1191,Z1191⟩,⟨(R Z1870 u104 104),Z6811,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2817,(R (R Z7807 u64 64) u104 104),Z2817,Z2817⟩⟩,⟨⟨Z483,Z4844,Z483,Z483⟩,⟨Z1360,(R (R (R Z5679 u63 63) u102 102) u127 127),Z1360,Z1360⟩,⟨Z2211,(R (R Z7188 u16 16) u80 80),Z2211,Z2211⟩,(R u126 Z3196 126)⟩,⟨⟨Z599,Z5042,Z599,Z599⟩,⟨(R u29 Z1476 29),(R Z5998 u104 104),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,(R (R Z7434 u16 16) u80 80),Z2329,Z2329⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4036,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u20 Z996 20) 24),Z5264,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1789,Z6510,Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R (R Z7611 u64 64) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z332,Z4740,Z332,Z332⟩,⟨(R u24 (R u20 Z1208 20) 24),(R (R Z5541 u63 63) u127 127),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨(R u103 Z2016 103),(R Z6857 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2868⟩,⟨⟨Z515,(R Z4870 u102 102),Z515,Z515⟩,⟨Z1396,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1396,Z1396⟩,⟨Z2243,Z7251,Z2243,Z2243⟩,Z3320⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5096,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1503 29),(R Z6070 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2412 109),(R (R Z7451 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z748 u16 16),(R (R Z5147 u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),Z6226,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4366 u63 63) u127 127),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u93 Z1082 93),(R Z5422 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1829,Z6658,Z1829,Z1829⟩,⟨(R (R Z2680 u84 84) u124 124),Z7716,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u24 Z365 24),Z4774,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1292 93),(R Z5599 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2049,Z6982,Z2049,Z2049⟩,Z2999⟩,⟨⟨Z554,(R (R Z4936 u63 63) u127 127),Z554,Z554⟩,⟨(R u60 (R u20 Z1422 20) 60),(R (R Z5782 u63 63) u127 127),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2273,Z7318,Z2273,Z2273⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,Z5208,Z908,Z908⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6322 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z7495,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z262,(R Z4553 u102 102),Z262,Z262⟩,⟨(R Z1145 u88 88),Z5460,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1852,(R (R Z6790 u16 16) u80 80),Z1852,Z1852⟩,⟨Z2764,(R Z7770 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z446 65),Z4816,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,(R (R Z5646 u63 63) u127 127),Z1345,Z1345⟩,⟨Z2157,(R (R Z7075 u16 16) u80 80),Z2157,Z2157⟩,(R u60 Z3061 60)⟩,⟨⟨Z575,Z5007,Z575,Z575⟩,⟨(R (R Z1461 u84 84) u124 124),Z5853,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2312 45),(R (R Z7408 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3864,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z982,Z5243,Z982,Z982⟩,⟨Z1736,Z6386,Z1736,Z1736⟩,⟨(R u113 Z2557 113),Z7550,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4672 u63 63) u106 106) u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1195 u88 88),Z5499,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6832,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2829 103),Z7833,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z496,(R Z4852 u106 106),Z496,Z496⟩,⟨Z1381,(R (R Z5697 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2220,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2220,Z2220⟩,(R u126 (R Z3205 u125 125) 126)⟩,⟨⟨Z606,(R (R Z5053 u63 63) u127 127),Z606,Z606⟩,⟨(R u93 Z1486 93),Z6018,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R (R Z7438 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3615⟩⟩,⟨⟨⟨Z139,(R (R Z4048 u63 63) u127 127),Z139,Z139⟩,⟨(R u24 (R u20 Z1000 20) 24),(R (R Z5276 u63 63) u127 127),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨(R u103 Z1798 103),(R Z6538 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2614 113),Z7618,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4750 u63 63) u127 127),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u24 (R u20 Z1212 20) 24),(R (R Z5550 u63 63) u127 127),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨(R u103 Z2022 103),Z6863,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z525,(R Z4883 u106 106),Z525,Z525⟩,⟨Z1403,(R (R (R Z5737 u63 63) u106 106) u127 127),Z1403,Z1403⟩,⟨Z2247,(R Z7269 u104 104),Z2247,Z2247⟩,Z3333⟩,⟨⟨(R Z692 u16 16),(R Z5106 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1527 93),Z6086,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R (R Z7455 u16 16) u80 80),Z2435,Z2435⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z772 u80 80),(R (R Z5158 u102 102) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),Z6254,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2502 49),(R (R Z7476 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4417 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1107 24),(R Z5434 u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1833,(R (R Z6733 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R Z7740 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z380,Z4780,Z380,Z380⟩,⟨Z1307,(R Z5610 u106 106),Z1307,Z1307⟩,⟨(R Z2055 u39 39),Z6995,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R Z3025 u63 63)⟩,⟨⟨Z558,(R Z4972 u106 106),Z558,Z558⟩,⟨(R u20 Z1427 20),(R (R (R (R Z5801 u63 63) u102 102) u106 106) u127 127),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7387 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3811,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z930 u84 84),Z5217,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6334 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z7516,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z270,Z4568,Z270,Z270⟩,⟨(R u24 Z1154 24),Z5468,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1859,Z6795,Z1859,Z1859⟩,⟨(R u126 Z2775 126),Z7782,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z459,(R (R Z4825 u63 63) u127 127),Z459,Z459⟩,⟨Z1349,Z5658,Z1349,Z1349⟩,⟨Z2162,(R Z7137 u104 104),Z2162,Z2162⟩,(R u60 Z3068 60)⟩,⟨⟨(R Z587 u16 16),Z5016,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5954,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z986 u84 84),(R Z5249 u102 102),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6414,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2576 49),Z7579,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z314,(R (R Z4707 u63 63) u127 127),Z314,Z314⟩,⟨(R Z1199 u88 88),(R (R Z5520 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1937,Z6842,Z1937,Z1937⟩,(R u24 Z2844 24)⟩,⟨⟨Z506,(R (R Z4858 u63 63) u127 127),Z506,Z506⟩,⟨Z1385,(R Z5710 u106 106),Z1385,Z1385⟩,⟨Z2235,(R (R Z7200 u16 16) u80 80),Z2235,Z2235⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨(R Z613 u80 80),(R Z5066 u106 106),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1491 93),Z6038,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2359 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4119 u63 63) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1004 20),(R (R (R Z5284 u63 63) u102 102) u127 127),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1815,Z6554,Z1815,Z1815⟩,⟨Z2626,Z7690,Z2626,Z2626⟩⟩,⟨⟨Z343,Z4756,Z343,Z343⟩,⟨(R u24 Z1216 24),(R Z5567 u106 106),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6886 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z537,Z4890,Z537,Z537⟩,⟨Z1408,(R (R Z5746 u63 63) u127 127),Z1408,Z1408⟩,⟨(R u60 Z2252 60),(R (R Z7293 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,Z3353⟩,⟨⟨Z696,(R Z5118 u102 102),Z696,Z696⟩,⟨(R u93 Z1531 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z720 u80 80),(R Z5131 u106 106),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z6174 u16 16) u80 80),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2473,(R (R (R Z7465 u16 16) u80 80) u104 104),Z2473,Z2473⟩⟩,⟨⟨Z178,(R (R Z4188 u63 63) u127 127),Z178,Z178⟩,⟨(R u20 Z1009 20),Z5299,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1822,(R Z6603 u104 104),Z1822,Z1822⟩,⟨Z2660,Z7703,Z2660,Z2660⟩⟩,⟨⟨Z353,Z4762,Z353,Z353⟩,⟨(R u24 Z1221 24),Z5577,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2042,(R (R Z6936 u16 16) u80 80),Z2042,Z2042⟩,(R Z2942 u125 125)⟩,⟨⟨Z544,Z4911,Z544,Z544⟩,⟨Z1414,(R Z5768 u106 106),Z1414,Z1414⟩,⟨Z2257,(R (R Z7301 u16 16) u80 80),Z2257,Z2257⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5174 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6299 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4468 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R Z5445 u102 102),Z1131,Z1131⟩,⟨Z1838,(R (R Z6782 u16 16) u80 80),Z1838,Z1838⟩,⟨Z2737,(R (R Z7747 u64 64) u104 104),Z2737,Z2737⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4803,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1333,(R (R (R Z5624 u63 63) u102 102) u127 127),Z1333,Z1333⟩,⟨(R u109 Z2122 109),(R Z7011 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z563,Z4986,Z563,Z563⟩,⟨(R u60 Z1432 60),(R (R (R Z5813 u63 63) u102 102) u127 127),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2297 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,Z5230,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z7525,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z285,(R Z4608 u102 102),Z285,Z285⟩,⟨Z1186,(R Z5477 u102 102),Z1186,Z1186⟩,⟨(R Z1867 u104 104),Z6807,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z7803 u104 104),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z477,(R (R Z4837 u63 63) u127 127),Z477,Z477⟩,⟨Z1357,(R (R Z5671 u63 63) u127 127),Z1357,Z1357⟩,⟨Z2203,Z7152,Z2203,Z2203⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨Z593,(R Z5036 u106 106),Z593,Z593⟩,⟨(R u29 Z1472 29),Z5978,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),(R (R Z7420 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4012,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z993 20),(R Z5261 u106 106),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1786 u39 39),Z6438,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),Z7603,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z329,Z4737,Z329,Z329⟩,⟨(R u24 Z1205 24),(R Z5533 u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1948,Z6850,Z1948,Z1948⟩,(R u24 Z2856 24)⟩,⟨⟨(R Z511 u106 106),Z4864,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1393,(R (R Z5718 u102 102) u106 106),Z1393,Z1393⟩,⟨Z2240,Z7243,Z2240,Z2240⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5091,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z6058,Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R (R Z7447 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3712,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z745 u16 16),(R Z5141 u106 106),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),(R Z6202 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7469 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4334 u102 102),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u93 Z1070 93),Z5419,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1826,(R Z6622 u104 104),Z1826,Z1826⟩,⟨(R Z2677 u84 84),(R Z7708 u104 104),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u24 Z359 24),Z4770,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1281 93),Z5593,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2046,(R (R Z6941 u16 16) u80 80),Z2046,Z2046⟩,(R u126 Z2979 126)⟩,⟨⟨Z548,(R (R Z4920 u63 63) u127 127),Z548,Z548⟩,⟨(R u20 Z1418 20),Z5774,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 Z2261 60),Z7310,(R u60 Z2261 60),(R u60 Z2261 60)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5183,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u88 88),(R (R Z6314 u16 16) u80 80),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2513 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z255,(R (R Z4550 u63 63) u127 127),Z255,Z255⟩,⟨(R Z1142 u88 88),(R Z5457 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1846,(R (R Z6786 u16 16) u80 80),Z1846,Z1846⟩,⟨(R Z2758 u62 62),Z7757,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨(R u65 Z434 65),Z4809,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1342,(R (R (R Z5637 u63 63) u106 106) u127 127),Z1342,Z1342⟩,⟨Z2151,(R (R Z7068 u16 16) u80 80),Z2151,Z2151⟩,(R u60 Z3055 60)⟩,⟨⟨Z568,(R (R Z5001 u63 63) u127 127),Z568,Z568⟩,⟨Z1445,(R Z5843 u106 106),Z1445,Z1445⟩,⟨(R u45 Z2304 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z962,(R Z5238 u102 102),Z962,Z962⟩,⟨Z1730,Z6366,Z1730,Z1730⟩,⟨(R u113 Z2554 113),Z7537,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4651 u106 106),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1192,(R (R (R Z5493 u63 63) u106 106) u127 127),Z1192,Z1192⟩,⟨Z1871,Z6812,Z1871,Z1871⟩,⟨(R u103 Z2819 103),(R Z7808 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z486,(R (R Z4848 u63 63) u127 127),Z486,Z486⟩,⟨Z1368,(R Z5688 u106 106),Z1368,Z1368⟩,⟨Z2212,(R (R Z7191 u16 16) u80 80),Z2212,Z2212⟩,(R u126 Z3197 126)⟩,⟨⟨Z600,Z5043,Z600,Z600⟩,⟨(R u29 Z1483 29),Z6002,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4045 u63 63) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z997 20),(R (R Z5267 u63 63) u127 127),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1791 u39 39),Z6518,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2605 113),Z7612,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u103 Z333 103),Z4741,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u24 Z1209 24),(R Z5542 u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2019 103),(R Z6859 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2871⟩,⟨⟨Z518,(R Z4871 u102 102),Z518,Z518⟩,⟨Z1400,(R Z5732 u106 106),Z1400,Z1400⟩,⟨Z2244,(R Z7257 u104 104),Z2244,Z2244⟩,Z3321⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5101 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),Z6074,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z750,(R Z5148 u102 102),Z750,Z750⟩,⟨(R u93 Z1580 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4367 u63 63) u127 127),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u93 Z1083 93),Z5427,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,Z6694,Z1830,Z1830⟩,⟨(R u49 Z2682 49),(R Z7717 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z366,(R Z4775 u102 102),Z366,Z366⟩,⟨(R u93 Z1293 93),Z5603,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2050,(R Z6984 u104 104),Z2050,Z2050⟩,(R u60 Z3003 60)⟩,⟨⟨Z555,Z4952,Z555,Z555⟩,⟨(R u60 Z1423 60),(R (R Z5785 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2275,Z7343,Z2275,Z2275⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,Z5210,Z926,Z926⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6323 u16 16) u80 80),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z7496,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z263,(R Z4556 u102 102),Z263,Z263⟩,⟨Z1146,(R (R Z5463 u63 63) u127 127),Z1146,Z1146⟩,⟨Z1853,(R (R Z6791 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u126 Z2769 126),(R Z7771 u104 104),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4819 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1346,(R (R Z5649 u63 63) u127 127),Z1346,Z1346⟩,⟨Z2158,(R (R Z7080 u16 16) u80 80),Z2158,Z2158⟩,(R u60 Z3062 60)⟩,⟨⟨Z579,(R (R Z5011 u63 63) u127 127),Z579,Z579⟩,⟨(R Z1462 u124 124),(R (R Z5856 u63 63) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z983 u84 84),(R (R Z5246 u63 63) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1737,(R Z6398 u64 64),Z1737,Z1737⟩,⟨(R u113 Z2558 113),(R Z7551 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4691 u63 63) u127 127),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1196 u88 88),(R (R Z5502 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1930,Z6833,Z1930,Z1930⟩,⟨(R u103 Z2832 103),(R Z7836 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z497,Z4853,Z497,Z497⟩,⟨Z1382,(R (R Z5701 u63 63) u127 127),Z1382,Z1382⟩,⟨Z2223,(R (R Z7195 u16 16) u80 80),Z2223,Z2223⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨Z607,Z5060,Z607,Z607⟩,⟨(R u93 Z1487 93),Z6022,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),(R (R Z7439 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3616⟩⟩,⟨⟨⟨Z141,Z4064,Z141,Z141⟩,⟨(R u24 (R u20 Z1001 20) 24),(R (R Z5278 u102 102) u106 106),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1800,Z6542,Z1800,Z1800⟩,⟨(R u113 Z2615 113),Z7621,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z340,Z4751,Z340,Z340⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R Z5552 u102 102) u106 106),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨(R u103 Z2023 103),(R Z6868 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z531,(R Z4884 u106 106),Z531,Z531⟩,⟨Z1404,Z5739,Z1404,Z1404⟩,⟨(R u60 Z2248 60),(R (R Z7271 u64 64) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3339⟩,⟨⟨(R Z693 u16 16),Z5110,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1528 93),Z6090,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2446,(R (R Z7456 u16 16) u80 80),Z2446,Z2446⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z773 u80 80),(R Z5160 u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),Z6270,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2505 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4418 u63 63) u127 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1108 24),(R Z5436 u106 106),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1834,(R (R Z6749 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2719 113),(R Z7741 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4783 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1323,Z5613,Z1323,Z1323⟩,⟨Z2056,(R Z7000 u64 64),Z2056,Z2056⟩,Z3041⟩,⟨⟨Z559,(R (R Z4978 u63 63) u127 127),Z559,Z559⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z5802 u102 102),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R (R Z2291 u106 106) u124 124),Z7388,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3816,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z931 u84 84),Z5218,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6342 u16 16) u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z7517,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z275,(R (R Z4587 u63 63) u127 127),Z275,Z275⟩,⟨(R u24 Z1155 24),(R (R Z5472 u63 63) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1860,Z6799,Z1860,Z1860⟩,⟨(R u126 Z2778 126),(R Z7786 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z466,Z4827,Z466,Z466⟩,⟨Z1353,Z5659,Z1353,Z1353⟩,⟨Z2189,Z7138,Z2189,Z2189⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z588 u16 16),(R (R Z5020 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1468 29),Z5962,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3974,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,Z5253,Z988,Z988⟩,⟨(R Z1761 u102 102),(R Z6418 u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2578 49),Z7581,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z317,(R (R Z4708 u63 63) u127 127),Z317,Z317⟩,⟨Z1200,Z5521,Z1200,Z1200⟩,⟨Z1940,Z6846,Z1940,Z1940⟩,Z2846⟩,⟨⟨(R Z507 u106 106),(R Z4859 u102 102),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1388,Z5711,Z1388,Z1388⟩,⟨Z2236,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2236,Z2236⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z614 u80 80),Z5068,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3632⟩⟩,⟨⟨⟨Z163,(R (R Z4120 u63 63) u127 127),Z163,Z163⟩,⟨(R u20 Z1005 20),(R Z5292 u106 106),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1818,Z6562,Z1818,Z1818⟩,⟨Z2628,Z7691,Z2628,Z2628⟩⟩,⟨⟨(R u103 Z344 103),Z4757,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u24 Z1217 24),(R Z5568 u106 106),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6902 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨Z539,(R (R Z4893 u63 63) u127 127),Z539,Z539⟩,⟨Z1409,(R (R Z5749 u63 63) u127 127),Z1409,Z1409⟩,⟨Z2253,(R (R Z7296 u16 16) u80 80),Z2253,Z2253⟩,Z3373⟩,⟨⟨Z714,(R Z5120 u106 106),Z714,Z714⟩,⟨(R u93 Z1532 93),Z6126,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7461 u16 16) u80 80) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3672⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29849 ok29849)
