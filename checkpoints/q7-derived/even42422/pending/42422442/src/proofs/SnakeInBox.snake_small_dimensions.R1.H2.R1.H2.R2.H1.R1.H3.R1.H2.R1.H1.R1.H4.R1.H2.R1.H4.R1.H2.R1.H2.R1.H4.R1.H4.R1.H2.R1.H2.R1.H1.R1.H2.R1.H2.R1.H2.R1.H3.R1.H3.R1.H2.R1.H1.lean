import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s43722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140753864851644) (lf 17181868148) (lf 57349)) (node (lf 119309428007049) (lf 89620398850072) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719513) (lf 7527046284777389129752) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441748119) (lf 114358337101832) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 79791760533807327459983364) (lf 3473693) (lf 1044949476047650886) (lf 79791760533807327459983364)) (node (lf 15503581351) (lf 1008913530458210348) (lf 15503581351) (lf 15503581351)) (node (lf 175926223011896) (lf 7379508364282998194206) (lf 175926223011896) (lf 175926223011896)) (node (lf 15101321375) (lf 81372987424776) (lf 15101321375) (lf 15101321375))) (node (node (lf 43432789794827) (lf 3227975) (lf 43432789794827) (lf 43432789794827)) (node (lf 6936768500368374268044) (lf 954868679756505152) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502125765) (lf 8265042159511796252716) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892455) (lf 90169483231246) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190661) (lf 3309943) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 7084324422609508073488) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12322920488879339913230) (lf 954862082686828596) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449976937) (lf 17181212708) (lf 7449976937) (lf 7449976937)))) (node (node (node (lf 1335443) (lf 135255903944894) (lf 1044936280431722552) (lf 1335443)) (node (lf 1302559) (lf 783713201077731358) (lf 1302559) (lf 1302559)) (node (lf 11585104751533025017898) (lf 7527082313574408159256) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 119311441764553) (lf 13288824902) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 10268844169) (lf 3211559) (lf 10268844169) (lf 10268844169)) (node (lf 15637733513) (lf 819754091852234787) (lf 15637733513) (lf 15637733513)) (node (lf 1630403) (lf 7822284265248361283614) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 936839991085285384) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 711647915559436422) (lf 3490127) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 97318524510375) (lf 963880277192015939) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035209) (lf 7822230230848925761582) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 1062963870799069198) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830433718279) (lf 123158389325859) (lf 47830433718279) (lf 47830433718279)) (node (lf 9002857885867424759956) (lf 7084360451406527102992) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7718232147) (lf 7822338321638029361206) (lf 7718232147) (lf 7718232147)) (node (lf 1108019665060905138) (lf 15839133804) (lf 1108019665060905138) (lf 1108019665060905138)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 129756332163180) (lf 13221568645)) (node (lf 352291) (lf 918841536971112478) (lf 352291) (lf 352291)) (node (lf 4094074925) (lf 8265006119719660945432) (lf 4094074925) (lf 4094074925)) (node (lf 778315) (lf 2097275) (lf 778315) (lf 778315))) (node (node (lf 1140957195) (lf 3391797) (lf 1140957195) (lf 1140957195)) (node (lf 1044936280432214152) (lf 1008905279020367907) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111747289221) (lf 6641611587432091074604) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876131) (lf 1098992667415445512) (lf 1876131) (lf 1876131))) (node (node (lf 97316510998665) (lf 3490139) (lf 97316510998665) (lf 97316510998665)) (node (lf 8781505959233624260750) (lf 963886874261880899) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928551710789) (lf 7527172397661583638574) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 828759098391986196) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171548823) (lf 878307490117713936) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407757334) (lf 864770298527350800) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 8265060184905422045248) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896983) (lf 14497120324) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 2617434119) (lf 3522833) (lf 140751448506424) (lf 2617434119)) (node (lf 12148056197) (lf 819749701120606252) (lf 12148056197) (lf 12148056197)) (node (lf 12953575607) (lf 7527046288075924013086) (lf 12953575607) (lf 12953575607)) (node (lf 999920077649821850) (lf 1107993268728021060) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 112711552868493) (lf 3522875) (lf 112711552868493) (lf 112711552868493)) (node (lf 11068316684945203691532) (lf 1008906378532012067) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 118210990497927) (lf 7084369473998944649260) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 129751768203276) (lf 7047258149) (lf 7047258149))) (node (node (lf 14161436819) (lf 3244397) (lf 14161436819) (lf 14161436819)) (node (lf 12282405043) (lf 7895891089861657165840) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 7822239241346715402292) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 135249997512726) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13745439023113) (lf 878296495538143256) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 8265105194513416765456) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406036) (lf 963882476215320652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852597305) (lf 16510484598) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1106053) (lf 17249001711) (lf 1153030367264423972) (lf 1106053)) (node (lf 7969822186296669536392) (lf 954846689523949592) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416622745) (lf 8264916047727113371672) (lf 12416622745) (lf 12416622745)) (node (lf 119311441649815) (lf 10403037198) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 9740205143287027277828) (lf 3408159) (lf 1107999870830952518) (lf 9740205143287027277828)) (node (lf 100617059360903) (lf 878301994572759086) (lf 100617059360903) (lf 100617059360903)) (node (lf 869299194305118384) (lf 7896017198347805163550) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1843297) (lf 7305586267904576503816) (lf 1843297) (lf 1843297))) (node (node (lf 43433863536647) (lf 3424585) (lf 43433863536647) (lf 43433863536647)) (node (lf 8707709974640019669132) (lf 963875879145463872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 8265060173910305767468) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 107761669537806) (lf 7449927751) (lf 7449927751))) (node (node (lf 810731505810817156) (lf 3424633) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 7895981161854204739600) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556881) (lf 8265105214304626065460) (lf 123709085556881) (lf 123709085556881)) (node (lf 24696963180) (lf 108862791794726) (lf 24696963180) (lf 24696963180)))) (node (node (node (lf 872488965) (lf 17248821441) (lf 140749837828152) (lf 872488965)) (node (lf 1288081174635470870) (lf 878300893987373086) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1548443) (lf 7084369463003828371480) (lf 1548443) (lf 1548443)) (node (lf 119311441666201) (lf 1769627) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 7379382255801213173892) (lf 3375405) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416491657) (lf 864790088998453300) (lf 12416491657) (lf 12416491657)) (node (lf 46734412161093) (lf 900806792127774750) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153045214564942032) (lf 118759068073992) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 783713206178758790) (lf 3424597) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 97318524477583) (lf 954875284275494988) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560262138234951729288) (lf 7379517380278345973806) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 936831195797438484) (lf 1908841) (lf 1908841))) (node (node (lf 47832446984211) (lf 878288798419763216) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 7822230214356251344912) (lf 1499191) (lf 1499191)) (node (lf 16309215443) (lf 963870381587415094) (lf 16309215443) (lf 16309215443)) (node (lf 7852564533) (lf 2097328) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 11074183301) (lf 3211529) (lf 17181573296) (lf 11074183301)) (node (lf 1400995) (lf 954849988058832926) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 7896125281440327368728) (lf 12953559213) (lf 12953559213)) (node (lf 1007691) (lf 127555160989800) (lf 1007691) (lf 1007691))) (node (node (lf 3020038157) (lf 3359031) (lf 3020038157) (lf 3020038157)) (node (lf 11745468587) (lf 864791188308672547) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 7527055302971760164908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 9076897037348888281096) (lf 1892515) (lf 1892515))) (node (node (lf 792713258540826760) (lf 3408225) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953460911) (lf 1008923970718318627) (lf 12953460911) (lf 12953460911)) (node (lf 1495237412451287052) (lf 7896125293534955274286) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15772246187) (lf 140751985082388) (lf 15772246187) (lf 15772246187))) (node (node (lf 100615985488019) (lf 918841536031588368) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 900799095546380304) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 7896161332227578953792) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986667575) (lf 17181474884) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 10134560903) (lf 3162391) (lf 118761216049220) (lf 10134560903)) (node (lf 125905692565637) (lf 864785697394393132) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292335) (lf 8264916051025648255006) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 118760544362566) (lf 14832804045) (lf 14832804045))) (node (node (lf 7527046280383705464964) (lf 3440961) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 900825483422752832) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486466154191170060422) (lf 7822239236948668891180) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852564517) (lf 140749300662284) (lf 7852564517) (lf 7852564517))) (node (node (lf 3556941843) (lf 3408241) (lf 3556941843) (lf 3556941843)) (node (lf 16308953267) (lf 6641539514444890226704) (lf 16308953267) (lf 16308953267)) (node (lf 8117504253868195217548) (lf 7527136372163099492404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906480301) (lf 936849887629606934) (lf 15906480301) (lf 15906480301))) (node (node (lf 1261021641035644936) (lf 878300893584719896) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 35737953558553) (lf 6715326495137909162008) (lf 35737953558553) (lf 35737953558553)) (node (lf 1761367) (lf 8265105227498765598796) (lf 1761367) (lf 1761367)) (node (lf 206716105719864) (lf 15973679214) (lf 206716105719864) (lf 206716105719864))))) (node (node (node (node (lf 1597573) (lf 17248936127) (lf 936857585284857894) (lf 1597573)) (node (lf 1269907) (lf 1008889885857439768) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 7379481339386699038744) (lf 499763) (lf 499763)) (node (lf 135804116066455) (lf 11007123492) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 110511187370119) (lf 3522847) (lf 127557846040680) (lf 110511187370119)) (node (lf 11879637157) (lf 878307492130979886) (lf 11879637157) (lf 11879637157)) (node (lf 1153027620231119024) (lf 7527091324072197799966) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 23623114846) (lf 101164197019656) (lf 23623114846) (lf 23623114846))) (node (node (lf 87420906365067) (lf 3391821) (lf 87420906365067) (lf 87420906365067)) (node (lf 34637770711055) (lf 1008911876090257472) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311039013061) (lf 7896161321232462676012) (lf 119311039013061) (lf 119311039013061)) (node (lf 6912794663) (lf 127552879132686) (lf 6912794663) (lf 6912794663))) (node (node (lf 954862087049461892) (lf 3539321) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322573461) (lf 7084333429808762830864) (lf 134702322573461) (lf 134702322573461)) (node (lf 114912656949392) (lf 7822284278442500816950) (lf 114912656949392) (lf 114912656949392)) (node (lf 7986913395) (lf 135251071254566) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 114362498285638) (lf 1409392645)) (node (lf 122606218043535) (lf 864777994168983582) (lf 122606218043535) (lf 122606218043535)) (node (lf 1466539) (lf 7822239225953552613400) (lf 1466539) (lf 1466539)) (node (lf 123709622395033) (lf 15838961772) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 9597722763) (lf 3522861) (lf 9597722763) (lf 9597722763)) (node (lf 15637881009) (lf 918841538447507508) (lf 15637881009) (lf 15637881009)) (node (lf 97926090784102505085681668) (lf 7822338308443889827870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942181) (lf 972885280778911752) (lf 942181) (lf 942181))) (node (node (lf 1224988445433233416) (lf 3408215) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403384971431) (lf 116553870327875) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302231115) (lf 7896026214343152943150) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 107762072190996) (lf 15638257865) (lf 15638257865))) (node (node (lf 47832446984199) (lf 783715955024183312) (lf 47832446984199) (lf 47832446984199)) (node (lf 65424767508503) (lf 7379517363785671557136) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135158341) (lf 7527172407557188288576) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443662517) (lf 14497022008) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 1105927) (lf 3178765) (lf 936856486981173304) (lf 1105927)) (node (lf 10773132750418740527108) (lf 1008895937332641822) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1548461) (lf 7896161310237346398232) (lf 1548461) (lf 1548461)) (node (lf 1810635) (lf 891820488761327684) (lf 1810635) (lf 1810635))) (node (node (lf 5167489029) (lf 3522871) (lf 5167489029) (lf 5167489029)) (node (lf 15772016811) (lf 900819985864613942) (lf 15772016811) (lf 15772016811)) (node (lf 56630687899719) (lf 6715425585324827770924) (lf 56630687899719) (lf 56630687899719)) (node (lf 1990851) (lf 91268860657676) (lf 1990851) (lf 1990851))) (node (node (lf 936845489248239752) (lf 3514795) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11879686289) (lf 6346364587667236257808) (lf 11879686289) (lf 11879686289)) (node (lf 114912724082885) (lf 1008901980485697582) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742765) (lf 11812388886) (lf 7315742765) (lf 7315742765))) (node (node (lf 118209782210711) (lf 954870333050617872) (lf 118209782210711) (lf 118209782210711)) (node (lf 135802505322663) (lf 7822338300747308433424) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 7822338331533634011208) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577781975) (lf 134153707094086) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 1107999870696734788) (lf 13355835527)) (node (lf 56628540203047) (lf 900814488306475052) (lf 56628540203047) (lf 56628540203047)) (node (lf 1564847) (lf 7379481342685233922078) (lf 1564847) (lf 1564847)) (node (lf 6510338135) (lf 14497218683) (lf 6510338135) (lf 6510338135))) (node (node (lf 17043571204107) (lf 3547567) (lf 17043571204107) (lf 17043571204107)) (node (lf 130304007577771) (lf 918839882200670272) (lf 130304007577771) (lf 130304007577771)) (node (lf 40136939708425) (lf 7527136367765052981292) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1153030365653811212) (lf 15638241477) (lf 15638241477))) (node (node (lf 5704458261) (lf 3506545) (lf 5704458261) (lf 5704458261)) (node (lf 31339638579237) (lf 7526983229984559317008) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898083468) (lf 8265006135112823734324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960495) (lf 1107999867609726998) (lf 7449960495) (lf 7449960495))) (node (node (lf 1261038683667202056) (lf 864774695634100248) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 4362543157) (lf 7822131139562495524888) (lf 4362543157) (lf 4362543157)) (node (lf 12618104422856248672326) (lf 8265105231896812109908) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248985325) (lf 135255500439656) (lf 17248985325) (lf 17248985325))))) (node (node (node (node (lf 1597575) (lf 140753999085790) (lf 1107999868683468838) (lf 1597575)) (node (lf 19059081228) (lf 774708756708950046) (lf 19059081228) (lf 19059081228)) (node (lf 516139) (lf 7895990173451506008088) (lf 516139) (lf 516139)) (node (lf 9076770979996205891734) (lf 12349300792) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 110510650499205) (lf 3260709) (lf 1108016364176457838) (lf 110510650499205)) (node (lf 12416589991) (lf 1008901980485435427) (lf 12416589991) (lf 12416589991)) (node (lf 581699) (lf 8264961087021922041886) (lf 581699) (lf 581699)) (node (lf 141302345490641) (lf 135249057988616) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 96217938927759) (lf 3359055) (lf 96217938927759) (lf 96217938927759)) (node (lf 11142328842320922066958) (lf 109962102161480) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 119310502109321) (lf 7084360467899201519662) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 17181032462) (lf 15638257863) (lf 15638257863))) (node (node (lf 47830433718291) (lf 3383707) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996881045) (lf 7822203192758487072784) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 900819986267308086) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 13288996934) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 4630683653) (lf 3326211) (lf 1071965574777389126) (lf 4630683653)) (node (lf 999903581552459918) (lf 900806791725080606) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548349) (lf 7527136356769936703512) (lf 1548349) (lf 1548349)) (node (lf 977398781112287384) (lf 16375570548) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 13624270987) (lf 3506479) (lf 13624270987) (lf 13624270987)) (node (lf 1044936280432230564) (lf 954862082686738484) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 117111747322053) (lf 963857187447881758) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 118761215557640) (lf 1892581) (lf 1892581))) (node (node (lf 97316511015053) (lf 3539287) (lf 97316511015053) (lf 97316511015053)) (node (lf 8781505959783715651750) (lf 123151745400867) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 864786791201767470) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 127553281785876) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615582834835) (lf 878301992559493136) (lf 100615582834835) (lf 100615582834835)) (node (lf 93694038668630720082395158) (lf 7896026197850478526480) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1531270608053633044) (lf 8265042170506912530496) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16443416757) (lf 134152767569976) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4764803079) (lf 3375377) (lf 1062963873617641528) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 810742494416699427) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 6641602572536254922782) (lf 4362592287) (lf 4362592287)) (node (lf 1826971) (lf 118760410144836) (lf 1826971) (lf 1826971))) (node (node (lf 112709673787531) (lf 3391803) (lf 112709673787531) (lf 112709673787531)) (node (lf 24741897609229) (lf 107214598160438) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217785703672605851654) (lf 810742496161595436) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 108861046964236) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3342691) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 7084234350616960499728) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 7084369478396991160372) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315497005) (lf 13959872534) (lf 7315497005) (lf 7315497005))) (node (node (lf 7896026202252887867526) (lf 734173610880778264) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 963849490866487312) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 1008916274136858696) (lf 121510330671253) (lf 121510330671253)) (node (lf 1112522164304265398) (lf 15570960488) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1122313) (lf 3522841) (lf 140751985475652) (lf 1122313)) (node (lf 10847144912192639614982) (lf 963864889196724268) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047702584) (lf 7895990176750040891422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054815) (lf 17181638779) (lf 6376054815) (lf 6376054815))) (node (node (lf 25840603766799) (lf 3293509) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304007577765) (lf 105558351306816) (lf 130304007577765) (lf 130304007577765)) (node (lf 1477220814650114056) (lf 8265006130714777223212) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15906676901) (lf 140751985016844) (lf 15906676901) (lf 15906676901))) (node (node (lf 83418980840614172431630340) (lf 3178869) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 8264852992934283558928) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920488879339946054) (lf 918833285265195060) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13503516619794991923246) (lf 101166076067876) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 119307280507017) (lf 900803493190197272) (lf 119307280507017) (lf 119307280507017)) (node (lf 106115288719541) (lf 6641602569237720039448) (lf 106115288719541) (lf 106115288719541)) (node (lf 12618104422856248573974) (lf 828737106481709064) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17248919741) (lf 17181802604) (lf 17248919741) (lf 17248919741)))))) (node (node (node (node (node (lf 548871) (lf 140753864720572) (lf 17181884534) (lf 548871)) (node (lf 828746454143238280) (lf 83568118751256) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 774702704026288152) (lf 12416639129) (lf 12416639129)) (node (lf 122610110881991) (lf 1044920334828765192) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 9740205138888510980100) (lf 3490077) (lf 1062963874557165638) (lf 9740205138888510980100)) (node (lf 12282290311) (lf 810743601377476654) (lf 12282290311) (lf 12282290311)) (node (lf 141300197744817) (lf 7527082316872943042590) (lf 141300197744817) (lf 141300197744817)) (node (lf 1827031) (lf 936830095480487944) (lf 1827031) (lf 1827031))) (node (node (lf 43433863536651) (lf 3293511) (lf 43433863536651) (lf 43433863536651)) (node (lf 8707709976289488486564) (lf 954870336271843392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 918828887218683948) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449944167) (lf 91268994875406) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235077) (lf 3342711) (lf 117108257235077) (lf 117108257235077)) (node (lf 93091568025196665124454420) (lf 7527046280379342618640) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 100949364644899552838074382) (lf 963869282075787316) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 202317522370664) (lf 11812519974) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 1597587) (lf 2105569) (lf 1062950678941237304) (lf 1597587)) (node (lf 34636696838159) (lf 878297595452440606) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564861) (lf 810731501045317656) (lf 1564861) (lf 1564861)) (node (lf 119311441764505) (lf 13288562758) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 110511187435657) (lf 3260711) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416589989) (lf 819754099167117364) (lf 12416589989) (lf 12416589989)) (node (lf 1663171) (lf 7896071241543333707806) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 9076545756577952743432) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 783705509597364358) (lf 3539279) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524510351) (lf 1008916274136809539) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906121) (lf 7896017207143898185774) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781959) (lf 1071971070053826574) (lf 16577781959) (lf 16577781959))) (node (node (lf 47832447000599) (lf 878285499884830736) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002839869819446395028) (lf 7379508356586416799760) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150867) (lf 7896125297933001785398) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 15973351534) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 130855843790958) (lf 10000375941)) (node (lf 417827) (lf 89620801503262) (lf 417827) (lf 417827)) (node (lf 499765) (lf 8265042148516679974936) (lf 499765) (lf 499765)) (node (lf 1007711) (lf 101166882185272) (lf 1007711) (lf 1007711))) (node (node (lf 3020005387) (lf 3424565) (lf 3020005387) (lf 3020005387)) (node (lf 1400875) (lf 1008905283517022260) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 6715398563727063498796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1107999866670202888) (lf 1925351) (lf 1925351))) (node (node (lf 114908697043081) (lf 3539291) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879702701) (lf 1008922871206674467) (lf 11879702701) (lf 11879702701)) (node (lf 42336231399437) (lf 900815588220796974) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 936849887495389204) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615582834823) (lf 900827137522073616) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107957911) (lf 7822284257551779889168) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771155) (lf 954868679756595264) (lf 134704738771155) (lf 134704738771155)) (node (lf 7986896951) (lf 127556503011396) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4764917767) (lf 3358995) (lf 936857587298123844) (lf 4764917767)) (node (lf 15369412773) (lf 819749694678155308) (lf 15369412773) (lf 15369412773)) (node (lf 12953575599) (lf 774706002561171486) (lf 12953575599) (lf 12953575599)) (node (lf 15101305045) (lf 140750642700356) (lf 15101305045) (lf 15101305045))) (node (node (lf 112711552835717) (lf 3350935) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068532865973856059428) (lf 1008906383028650038) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1035945575462789314) (lf 7379517379178834346028) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693637) (lf 134149814779916) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 8264825971336519286800) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 7896026217641687826484) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676941) (lf 17181098006) (lf 15906676941) (lf 15906676941))) (node (node (lf 31337759301653) (lf 783715955561054232) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558581) (lf 6346391613663047041048) (lf 35737953558581) (lf 35737953558581)) (node (lf 9002984002601856041108) (lf 1008918473160114252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206716105818216) (lf 2097360) (lf 206716105818216) (lf 206716105818216))))) (node (node (node (node (lf 1138821) (lf 17249001695) (lf 114361021808678) (lf 1138821)) (node (lf 972878684850667656) (lf 954870333587488792) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526425) (lf 6641611576436974796824) (lf 12953526425) (lf 12953526425)) (node (lf 135804250415255) (lf 9530466318) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 9731907719) (lf 3440927) (lf 140751448621126) (lf 9731907719)) (node (lf 127005875364007) (lf 864786790262095907) (lf 127005875364007) (lf 127005875364007)) (node (lf 9445602264933595545776) (lf 8264952079822667284510) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 23623114846) (lf 936831194992132104) (lf 23623114846) (lf 23623114846))) (node (node (lf 43433863667727) (lf 3457353) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709976289488437388) (lf 963877535526600768) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668906183) (lf 954857684640317484) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449927719) (lf 108861181181966) (lf 7449927719) (lf 7449927719))) (node (node (lf 954846693886673028) (lf 3449251) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702591025331) (lf 8264916043329066860560) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085524113) (lf 7379562420672666271798) (lf 123709085524113) (lf 123709085524113)) (node (lf 24696963176) (lf 13960003622) (lf 24696963176) (lf 24696963176)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 114362364067908) (lf 1409359877)) (node (lf 1288081174635470862) (lf 819744752982736926) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1564851) (lf 7379517368183718068248) (lf 1564851) (lf 1564851)) (node (lf 123709622493385) (lf 1769595) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1006739467) (lf 3391789) (lf 1006739467) (lf 1006739467)) (node (lf 15637880997) (lf 878307492533633076) (lf 15637880997) (lf 15637880997)) (node (lf 55531042086981) (lf 7822320294045380313118) (lf 55531042086981) (lf 55531042086981)) (node (lf 1153045214564909264) (lf 140749300629512) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1187857) (lf 3490133) (lf 1187857) (lf 1187857)) (node (lf 131403519221927) (lf 1008918473160097859) (lf 131403519221927) (lf 131403519221927)) (node (lf 8560262142083443769480) (lf 7527091332868290822190) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 860263) (lf 90169885884436) (lf 860263) (lf 860263))) (node (node (lf 30238650327047) (lf 774708755769425936) (lf 30238650327047) (lf 30238650327047)) (node (lf 34638441930791) (lf 7896017190651223769104) (lf 34638441930791) (lf 34638441930791)) (node (lf 14430134419) (lf 1008906378532208694) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 107764488110136) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 13221666949) (lf 3260681) (lf 127557845778536) (lf 13221666949)) (node (lf 1466531) (lf 963857187447791646) (lf 1466531) (lf 1466531)) (node (lf 1581245) (lf 8265060162915189489688) (lf 1581245) (lf 1581245)) (node (lf 1558312547588390986) (lf 17181311131) (lf 1558312547588390986) (lf 1558312547588390986))) (node (node (lf 5167521805) (lf 3408183) (lf 5167521805) (lf 5167521805)) (node (lf 11611234443) (lf 864791194952532022) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 783720898397323308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 81373255860236) (lf 1990891) (lf 1990891))) (node (node (lf 936828446616682632) (lf 3440993) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11879702673) (lf 1008923970718318659) (lf 11879702673) (lf 11879702673)) (node (lf 1495254455082893324) (lf 8265060175009817395246) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1071986469458493610) (lf 8781713109969049321492) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 118208171532435) (lf 79170072240144) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 7822320286348798918672) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510599237829) (lf 8265096213702441074752) (lf 121510599237829) (lf 121510599237829)) (node (lf 13798700558169410289718) (lf 13960265798) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 13355786375) (lf 3277079) (lf 1044949475913433156) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 864785690951942188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292319) (lf 6641611579735509680158) (lf 12819292319) (lf 12819292319)) (node (lf 1810645) (lf 1044943975603830854) (lf 1810645) (lf 1810645))) (node (node (lf 918828891648401546) (lf 3473729) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11068532865973856010252) (lf 900827140743299136) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1035945575395639430) (lf 7896026213243641315372) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 6778560549) (lf 1153022669072302092) (lf 6778560549) (lf 6778560549))) (node (node (lf 5704425491) (lf 3441009) (lf 5704425491) (lf 5704425491)) (node (lf 16308920467) (lf 6715326490739862650896) (lf 16308920467) (lf 16308920467)) (node (lf 8707800064226900869260) (lf 864790089736650804) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 9076626829067826954262) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1261038683667218452) (lf 819744752580083736) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543159) (lf 7084261376612771282968) (lf 4362543159) (lf 4362543159)) (node (lf 65426781003847) (lf 963886874261880910) (lf 65426781003847) (lf 65426781003847)) (node (lf 206715971502136) (lf 16376332404) (lf 206715971502136) (lf 206715971502136))))) (node (node (node (node (lf 1138823) (lf 17248805055) (lf 118761215803430) (lf 1138823)) (node (lf 1269899) (lf 1008895936929988632) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 7527055291976643887128) (lf 499755) (lf 499755)) (node (lf 9076798002144061571270) (lf 11141341222) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 13490004103) (lf 3178789) (lf 130856380924014) (lf 13490004103)) (node (lf 12416508069) (lf 900815587817930787) (lf 12416508069) (lf 12416508069)) (node (lf 1153027620096901296) (lf 819741998834958366) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 2883681) (lf 13959757832) (lf 2883681) (lf 2883681))) (node (node (lf 96216999387275) (lf 3457357) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049777679) (lf 1008913531800387648) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035269) (lf 8265096202707324796972) (lf 128107132035269) (lf 128107132035269)) (node (lf 108203214782563847118569510) (lf 129751902421006) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 954862087250813060) (lf 3187075) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101716973625493) (lf 7379481334988652527632) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734800) (lf 7896071254737473241142) (lf 123159329734800) (lf 123159329734800)) (node (lf 111830139851395719213236274) (lf 17181229094) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 2483134469) (lf 3227907) (lf 118760544796742) (lf 2483134469)) (node (lf 855771350710796430) (lf 864780749256523806) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1466523) (lf 7896026202248525037592) (lf 1466523) (lf 1466523)) (node (lf 1008925627905638600) (lf 15973179502) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 11476770955) (lf 3359023) (lf 11476770955) (lf 11476770955)) (node (lf 15637815433) (lf 98966985883700) (lf 15637815433) (lf 15637815433)) (node (lf 97926681079912863791333380) (lf 7896125284738862252062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 1153029265873731592) (lf 942183) (lf 942183))) (node (node (lf 149534722342924) (lf 3424599) (lf 149534722342924) (lf 149534722342924)) (node (lf 131403384971407) (lf 116561319460942) (lf 131403384971407) (lf 131403384971407)) (node (lf 7181279307) (lf 8264961095818015064110) (lf 7181279307) (lf 7181279307)) (node (lf 15638241481) (lf 108861583835156) (lf 15638241481) (lf 15638241481))) (node (node (lf 84023517438318590189256710) (lf 810737552788455440) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 30239992635415) (lf 7527091316375616405520) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 900825483825446976) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706483601589) (lf 127555697705016) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1006706695) (lf 3244301) (lf 972885284000137272) (lf 1006706695)) (node (lf 10773348927599370608674) (lf 1008893184392585246) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1564735) (lf 8265096191712208519192) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 891820486613844036) (lf 1810587) (lf 1810587))) (node (node (lf 5167751181) (lf 3178809) (lf 5167751181) (lf 5167751181)) (node (lf 15771984011) (lf 918834384642531382) (lf 15771984011) (lf 15771984011)) (node (lf 56630687948871) (lf 7084360466799689891884) (lf 56630687948871) (lf 56630687948871)) (node (lf 1990819) (lf 11812306956) (lf 1990819) (lf 1990819))) (node (node (lf 1543675923) (lf 3539297) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766673) (lf 6420151563962208682000) (lf 106114751766673) (lf 106114751766673)) (node (lf 130306155323595) (lf 7896161322331974303790) (lf 130306155323595) (lf 130306155323595)) (node (lf 59930564993069) (lf 101165136543766) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 6715326495144419672198) (lf 1008895936393117712) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 7896125277042280857616) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311307415701) (lf 7896125307828606435400) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577781943) (lf 135253218738246) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11208417415) (lf 3424537) (lf 140751448604740) (lf 11208417415)) (node (lf 10846928735012479320070) (lf 918828887084392492) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1564831) (lf 7527055295275178770462) (lf 1564831) (lf 1564831)) (node (lf 6510338127) (lf 127557845606504) (lf 6510338127) (lf 6510338127))) (node (node (lf 25839664226315) (lf 3178821) (lf 25839664226315) (lf 25839664226315)) (node (lf 130303739125925) (lf 918841539252813888) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259986953) (lf 864785691690139692) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 118761215590412) (lf 15638241445) (lf 15638241445))) (node (node (lf 3556941829) (lf 3539313) (lf 3556941829) (lf 3556941829)) (node (lf 64324987412517) (lf 711647911196475408) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028197556295) (lf 7527172400960118521908) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927759) (lf 1108004265656238102) (lf 7449927759) (lf 7449927759))) (node (node (lf 84122774184073) (lf 864780748853870616) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825639449) (lf 7895918115857467949080) (lf 3825639449) (lf 3825639449)) (node (lf 12617996332616565440534) (lf 10402988040) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17248985309) (lf 17181769832) (lf 17248985309) (lf 17248985309))))) (node (node (node (node (lf 1204363) (lf 140753999085758) (lf 140751448358950) (lf 1204363)) (node (lf 19059408916) (lf 774706001822973982) (lf 19059408916) (lf 19059408916)) (node (lf 1007679) (lf 8264925054926368129048) (lf 1007679) (lf 1007679)) (node (lf 9076798002144061472918) (lf 12349038648) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 10268778629) (lf 3309861) (lf 140753461969006) (lf 10268778629)) (node (lf 11879637129) (lf 1008901984982138926) (lf 11879637129) (lf 11879637129)) (node (lf 614467) (lf 7379562407478526738462) (lf 614467) (lf 614467)) (node (lf 123709890961617) (lf 17180983304) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 96217938911371) (lf 3408207) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142328850567594852366) (lf 109964249645128) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128106595131529) (lf 7379508373079091216430) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 140749300678670) (lf 15638257831) (lf 15638257831))) (node (node (lf 17044108140551) (lf 107212584542232) (lf 17044108140551) (lf 17044108140551)) (node (lf 134702322458773) (lf 7895990169053459496976) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 7822320307239519846454) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 1704112) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 140750777352262) (lf 4630814725)) (node (lf 8191210140077751713934) (lf 900827138461597726) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 864774696573861912) (lf 4362575925) (lf 4362575925)) (node (lf 1008925627905540248) (lf 16510050422) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 13624500363) (lf 3522863) (lf 13624500363) (lf 13624500363)) (node (lf 1044931881714614408) (lf 954870335466537012) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 112713432342661) (lf 1008893184392675358) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 1044949471886901256) (lf 1925349) (lf 1925349))) (node (node (lf 114908697059469) (lf 3359067) (lf 114908697059469) (lf 114908697059469)) (node (lf 8781442908838841073806) (lf 123156241842254) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 7822284274044454305838) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 135249863294996) (lf 7315742763) (lf 7315742763))) (node (node (lf 118207768879251) (lf 864770297587589136) (lf 118207768879251) (lf 118207768879251)) (node (lf 93696104730989123407855654) (lf 8264961079325340647440) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531287650685304852) (lf 918839882334961728) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 134705544077493) (lf 135252279214136) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1543626759) (lf 3408145) (lf 1071971072872398904) (lf 1543626759)) (node (lf 12148121765) (lf 810742501865848876) (lf 12148121765) (lf 12148121765)) (node (lf 4228309039) (lf 6715389548831227346974) (lf 4228309039) (lf 4228309039)) (node (lf 1728715) (lf 1044942876092203076) (lf 1728715) (lf 1728715))) (node (node (lf 112711552835723) (lf 3440955) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403964965) (lf 954863182198366262) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821732469624815622) (lf 7822230229749414133804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 13959790604) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161191059) (lf 3424615) (lf 14161191059) (lf 14161191059)) (node (lf 3691421747) (lf 7526956208386795044880) (lf 3691421747) (lf 3691421747)) (node (lf 121510062301381) (lf 7379517383576880857140) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429720636300764741676) (lf 14496743446) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7896026205551489900678) (lf 711652308504789016) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 1008885487811280912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 8265096218100487585864) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913385) (lf 15839395948) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13745036271623) (lf 3375389) (lf 1153049061109858372) (lf 13745036271623)) (node (lf 88859811120685952352403462) (lf 1008900880973791267) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 8264925058224903012382) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6375989279) (lf 1062977063663534184) (lf 6375989279) (lf 6375989279))) (node (node (lf 43432789811215) (lf 3342661) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915728511117) (lf 107215269249088) (lf 103915728511117) (lf 103915728511117)) (node (lf 1477237857281687560) (lf 900814488709169196) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16443547845) (lf 81373390077966) (lf 16443547845) (lf 16443547845))) (node (node (lf 99516071190675) (lf 3277173) (lf 99516071190675) (lf 99516071190675)) (node (lf 64324987297813) (lf 6420241635954756255760) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322848423038629232654) (lf 7822338320538517733428) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040943791) (lf 13959987236) (lf 16040943791) (lf 16040943791))) (node (node (lf 119309428007063) (lf 900827138058944536) (lf 119309428007063) (lf 119309428007063)) (node (lf 12416639157) (lf 6715389545532692463640) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038389123694614) (lf 882790748243132424) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248788669) (lf 135255903092846) (lf 17248788669) (lf 17248788669)))))) (node (node (node (node (node (lf 548883) (lf 140753327849660) (lf 828759099465728036) (lf 548883)) (node (lf 972861642219094152) (lf 107212584894488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526453) (lf 7822194189957278826520) (lf 12953526453) (lf 12953526453)) (node (lf 122610110881943) (lf 10403020812) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 9740205143286557491204) (lf 3522845) (lf 1071971073811923014) (lf 9740205143286557491204)) (node (lf 15503646887) (lf 819750793317302307) (lf 15503646887) (lf 15503646887)) (node (lf 141300197728433) (lf 810734799580200990) (lf 141300197728433) (lf 141300197728433)) (node (lf 14967038111) (lf 82472499068936) (lf 14967038111) (lf 14967038111))) (node (node (lf 25840603750407) (lf 3342663) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707655931444491223180) (lf 963875879145439267) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 7822338316140471222316) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274567) (lf 11812323342) (lf 7047274567) (lf 7047274567))) (node (node (lf 117110136316053) (lf 3375481) (lf 117110136316053) (lf 117110136316053)) (node (lf 93091568025198314593222676) (lf 774698305979777040) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556937) (lf 1008905279020580916) (lf 123709085556937) (lf 123709085556937)) (node (lf 202317522370664) (lf 101166210285606) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 7158066364012550996100) (lf 2105537) (lf 1071957878195994680) (lf 7158066364012550996100)) (node (lf 1288063580368977934) (lf 810737553727979550) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1548467) (lf 7896017195049270280216) (lf 1548467) (lf 1548467)) (node (lf 123709622509769) (lf 1704091) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 13490069641) (lf 3309863) (lf 13490069641) (lf 13490069641)) (node (lf 11879620745) (lf 864790088797028387) (lf 11879620745) (lf 11879620745)) (node (lf 1728707) (lf 8265006123018195828766) (lf 1728707) (lf 1728707)) (node (lf 1013431976714764496) (lf 828759097586679816) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 783713206245908618) (lf 3375445) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 131403519221931) (lf 1008916280780783688) (lf 131403519221931) (lf 131403519221931)) (node (lf 7969930299079227113608) (lf 8264952088618760306734) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 140751448162318) (lf 16577781927) (lf 16577781927))) (node (node (lf 30238650327059) (lf 734173610343907344) (lf 30238650327059) (lf 30238650327059)) (node (lf 9002857884217955877012) (lf 7527082309176361648144) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309199059) (lf 8265060179407863906358) (lf 16309199059) (lf 16309199059)) (node (lf 7852679253) (lf 16376004724) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 11074117765) (lf 3383707) (lf 134154378674292) (lf 11074117765)) (node (lf 1351843) (lf 86866653634590) (lf 1351843) (lf 1351843)) (node (lf 499757) (lf 918817892102406168) (lf 499757) (lf 499757)) (node (lf 680011) (lf 101166881923128) (lf 680011) (lf 680011))) (node (node (lf 5167489035) (lf 3506485) (lf 5167489035) (lf 5167489035)) (node (lf 3154485291) (lf 1008905279020490804) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 7084333445201925619756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 140751448113160) (lf 1990887) (lf 1990887))) (node (node (lf 114910844559501) (lf 3318163) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751783085) (lf 1008922871206674499) (lf 106114751783085) (lf 106114751783085)) (node (lf 59928551661581) (lf 7896107279136445759534) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 1153022669609173012) (lf 16040943819) (lf 16040943819))) (node (node (lf 118207768879239) (lf 918813493921341456) (lf 118207768879239) (lf 118207768879239)) (node (lf 105015777091735) (lf 7896071233846752313360) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307530389) (lf 963875879145553984) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798679) (lf 134153572876356) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 4765048839) (lf 3178773) (lf 972886384317087812) (lf 4765048839)) (node (lf 99517413499013) (lf 878301994438541356) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 7822194193255813709854) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 114362497851462) (lf 15101305037) (lf 15101305037))) (node (node (lf 774698310208405636) (lf 3375425) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068532857727317475340) (lf 1008906378532118582) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 963880284776317062) (lf 7527091331768779194412) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315693605) (lf 135249326424076) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 3244399) (lf 1220629) (lf 1220629)) (node (lf 16308936883) (lf 6346391609265000529936) (lf 16308936883) (lf 16308936883)) (node (lf 130305886822541) (lf 8264961099116549947444) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676909) (lf 7305658333195195957270) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759301641) (lf 810737553325326360) (lf 31337759301641) (lf 31337759301641)) (node (lf 31339772813337) (lf 6420178589958019465240) (lf 31339772813337) (lf 31339772813337)) (node (lf 9003002017000365523092) (lf 7896161338824648720460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693418338862825528) (lf 15571026024) (lf 1693418338862825528) (lf 1693418338862825528))))) (node (node (node (node (lf 1204357) (lf 17249001663) (lf 936849888703348774) (lf 1204357)) (node (lf 972878684850651272) (lf 963853888912908312) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 864792845495992472) (lf 6715398552731947221016) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 118211661586583) (lf 10403086356) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 110510650499207) (lf 3473695) (lf 1044953874094161990) (lf 110510650499207)) (node (lf 127005875298439) (lf 864786796906020910) (lf 127005875298439) (lf 127005875298439)) (node (lf 1153027620231151800) (lf 7084369466302363254814) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 23623114846) (lf 91268592222216) (lf 23623114846) (lf 23623114846))) (node (node (lf 81605370723237347941498886) (lf 3539273) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1433647) (lf 1008911876090232867) (lf 1433647) (lf 1433647)) (node (lf 119310502125705) (lf 963864884029276204) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 13959806990) (lf 7986798663) (lf 7986798663))) (node (node (lf 954862087250813074) (lf 3473785) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 99517816152213) (lf 6641611572038928285712) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159329734856) (lf 7527136373262611120182) (lf 123159329734856) (lf 123159329734856)) (node (lf 24696946792) (lf 14496874534) (lf 24696946792) (lf 24696946792)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 118760410579012) (lf 2483101701)) (node (lf 10551960982613777367054) (lf 819741998096760862) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564843) (lf 7527091320773662916632) (lf 1564843) (lf 1564843)) (node (lf 123709622493337) (lf 15570526312) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 5033287691) (lf 3457325) (lf 5033287691) (lf 5033287691)) (node (lf 15637717129) (lf 900818886352986164) (lf 15637717129) (lf 15637717129)) (node (lf 46734412128261) (lf 8265042151815214858270) (lf 46734412128261) (lf 46734412128261)) (node (lf 1153045214430691536) (lf 936849886690082824) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 9346855575561) (lf 3539285) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403519221903) (lf 1008918479804039244) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443753096) (lf 819750794927980590) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 860261) (lf 11812372500) (lf 860261) (lf 860261))) (node (node (lf 47830836371463) (lf 774698305241579536) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772698647) (lf 8264952072126085890064) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929188018558074372242) (lf 8265096208204882935862) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724904574675183108148) (lf 108863999754296) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 13221798021) (lf 3293449) (lf 135254427172982) (lf 13221798021)) (node (lf 1351717) (lf 963877533244899358) (lf 1351717) (lf 1351717)) (node (lf 12685058221) (lf 963853888912998424) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 882806690289319992) (lf 1827037) (lf 1827037))) (node (node (lf 42334217707533) (lf 3424567) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772000427) (lf 864791188510081078) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 7895990184446622285868) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 7231790286609372577804) (lf 1925315) (lf 1925315))) (node (node (lf 7674638247921714299016) (lf 3473761) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 106114751783057) (lf 1008923977362178134) (lf 106114751783057) (lf 106114751783057)) (node (lf 12249124496039062568972) (lf 954858784151945262) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1941613) (lf 90170020102166) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488007) (lf 107212048023568) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418983) (lf 8265042144118633463824) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007239381) (lf 8265105220901695832128) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880279) (lf 14497136710) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 10134610055) (lf 3326231) (lf 1062963874422947908) (lf 10134610055)) (node (lf 1368103) (lf 878307491996762156) (lf 1368103) (lf 1368103)) (node (lf 1564855) (lf 6715398556030482104350) (lf 1564855) (lf 1564855)) (node (lf 1810637) (lf 1098987168984891462) (lf 1810637) (lf 1810637))) (node (node (lf 918828891648401540) (lf 3506497) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292645) (lf 918839882200645667) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646665) (lf 8264961094718503436332) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 972885281047347212) (lf 15906709733) (lf 15906709733))) (node (node (lf 1677893637) (lf 3457393) (lf 1677893637) (lf 1677893637)) (node (lf 8929043885775664726162) (lf 7084261372214724771856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898132620) (lf 7822284277342989189172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 936856484699471894) (lf 1957999) (lf 1957999))) (node (node (lf 10330428896601853558792) (lf 819738699561877528) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655833) (lf 7526983234382605828120) (lf 3825655833) (lf 3825655833)) (node (lf 47834326425623) (lf 1008922871206674510) (lf 47834326425623) (lf 47834326425623)) (node (lf 1007731) (lf 16510550134) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1204359) (lf 16577847519) (lf 1062963872409681958) (lf 1204359)) (node (lf 4093812749) (lf 1008889885857701912) (lf 4093812749) (lf 4093812749)) (node (lf 1007677) (lf 783709903281045528) (lf 1007677) (lf 1007677)) (node (lf 8191327264458147414166) (lf 11141079078) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 84122371432581) (lf 3195173) (lf 17181638864) (lf 84122371432581)) (node (lf 11208532105) (lf 95668451000366) (lf 11208532105) (lf 11208532105)) (node (lf 1597507) (lf 7822239229252087496734) (lf 1597507) (lf 1597507)) (node (lf 123710025179345) (lf 14496628744) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 87420906365063) (lf 3490125) (lf 87420906365063) (lf 87420906365063)) (node (lf 11142112669538808283150) (lf 918844280247222339) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 114912455598217) (lf 8265105209906579554348) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 130851414065166) (lf 16040927463) (lf 16040927463))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 7527055287578597376016) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329702032) (lf 8265006136212335362102) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577896691) (lf 12349472824) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 1044943977013116998) (lf 4630618117)) (node (lf 999886538786652302) (lf 864777994370547742) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1400987) (lf 8264961083723387158552) (lf 1400987) (lf 1400987)) (node (lf 8265118743802991411352) (lf 15972917358) (lf 8265118743802991411352) (lf 8265118743802991411352))) (node (node (lf 13624254603) (lf 3408175) (lf 13624254603) (lf 13624254603)) (node (lf 15637880969) (lf 98961281540148) (lf 15637880969) (lf 15637880969)) (node (lf 97926681115941660810297348) (lf 8265060166213724373022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843843) (lf 936857583271591944) (lf 843843) (lf 843843))) (node (node (lf 149534722342920) (lf 3473751) (lf 149534722342920) (lf 149534722342920)) (node (lf 131403384938639) (lf 117653516173379) (lf 131403384938639) (lf 131403384938639)) (node (lf 5167996939) (lf 7379562416274619760686) (lf 5167996939) (lf 5167996939)) (node (lf 128108541542600) (lf 13959856148) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 84023517546404981246148614) (lf 878300893047848976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633258023) (lf 819734302253563920) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 7822320312737077985344) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 129754720993336) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1543577607) (lf 3162383) (lf 936857586492817464) (lf 1543577607)) (node (lf 10773348923200854310916) (lf 1008913529518686238) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592311) (lf 8265105198911463276568) (lf 4362592311) (lf 4362592311)) (node (lf 1827027) (lf 114362363895876) (lf 1827027) (lf 1827027))) (node (node (lf 81000834017446539126980612) (lf 3211577) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 100066497511478) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 47834057990151) (lf 7379508371979579588652) (lf 47834057990151) (lf 47834057990151)) (node (lf 1597603) (lf 101164465455116) (lf 1597603) (lf 1597603))) (node (node (lf 10109185075051545919507) (lf 3162467) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12953460881) (lf 6641512492847125954576) (lf 12953460881) (lf 12953460881)) (node (lf 114912724082829) (lf 8265096203806836424750) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693645) (lf 107762206408726) (lf 7315693645) (lf 7315693645))) (node (node (lf 7895918115861830975622) (lf 1008885487811190800) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 8265060158517142978576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 8265060189303468556360) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577650871) (lf 17181491270) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13355901063) (lf 3473689) (lf 1044953873959944260) (lf 13355901063)) (node (lf 10847144912193109418018) (lf 94568939372588) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581121) (lf 783713201815928862) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 129756868599916) (lf 6510338079) (lf 6510338079))) (node (node (lf 43431850270731) (lf 3195205) (lf 43431850270731) (lf 43431850270731)) (node (lf 130303739125901) (lf 105558351282211) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259970569) (lf 7822284272944942678060) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 140751448145932) (lf 16443613413) (lf 16443613413))) (node (node (lf 5704425477) (lf 3391859) (lf 5704425477) (lf 5704425477)) (node (lf 33538930286629) (lf 7822131135164449013776) (lf 33538930286629) (lf 33538930286629)) (node (lf 43435743043599) (lf 900818886755680308) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927727) (lf 140751985098774) (lf 7449927727) (lf 7449927727))) (node (node (lf 101715094462613) (lf 864774695835664408) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543129) (lf 8264852997332330070040) (lf 4362543129) (lf 4362543129)) (node (lf 12618104422856248672278) (lf 9127813128) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17248985277) (lf 134156257230956) (lf 17248985277) (lf 17248985277))))) (node (node (node (node (lf 1335435) (lf 140753998954686) (lf 114361558761528) (lf 1335435)) (node (lf 19059408908) (lf 878296495940796446) (lf 19059408908) (lf 19059408908)) (node (lf 417835) (lf 6715425574329711493144) (lf 417835) (lf 417835)) (node (lf 9076798001593970114710) (lf 13154607172) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 110511187370117) (lf 3326245) (lf 140753864622196) (lf 110511187370117)) (node (lf 15637815463) (lf 1008901980485607470) (lf 15637815463) (lf 15637815463)) (node (lf 680003) (lf 7527136360068471586846) (lf 680003) (lf 680003)) (node (lf 141302345474265) (lf 1153011673687425032) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 96217938911367) (lf 3440975) (lf 96217938911367) (lf 96217938911367)) (node (lf 11142328850567594819598) (lf 954873077803057219) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 128107668971721) (lf 7527082325669036064814) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 936849887092736014) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650343447) (lf 107215269134371) (lf 30238650343447) (lf 30238650343447)) (node (lf 6936804533563976614036) (lf 8264925050528321617936) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7718215763) (lf 8265042165009354391606) (lf 7718215763) (lf 7718215763)) (node (lf 16577880243) (lf 1769648) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 14497218736) (lf 9463472261)) (node (lf 303139) (lf 918823944785068062) (lf 303139) (lf 303139)) (node (lf 4362575917) (lf 7822284261949826400280) (lf 4362575917) (lf 4362575917)) (node (lf 1008925627771322520) (lf 16509788278) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 7453250302387237781643) (lf 3309875) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044936279761125512) (lf 963869287243235380) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 117111478853765) (lf 8265096195010743402526) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990885) (lf 1062963870396416008) (lf 1990885) (lf 1990885))) (node (node (lf 114908697059465) (lf 3391835) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781505959783715651726) (lf 123151745400899) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1053954476615417994) (lf 7896071250339426730030) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 109412288176133265261412394) (lf 17181081620) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 87421443301511) (lf 864780748316999696) (lf 87421443301511) (lf 87421443301511)) (node (lf 93696104730989123407855638) (lf 7379562399781945344016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308434414017740820) (lf 7822338327135587500096) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1103514964915290292) (lf 17181376568) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2617368583) (lf 3457297) (lf 1098992670636671032) (lf 2617368583)) (node (lf 11611185285) (lf 810742495423397932) (lf 11611185285) (lf 11611185285)) (node (lf 4228309023) (lf 7084324430306089467934) (lf 4228309023) (lf 4228309023)) (node (lf 1728667) (lf 1044942873944719428) (lf 1728667) (lf 1728667))) (node (node (lf 95117487743109) (lf 3473723) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964941) (lf 963870381587324982) (lf 59926403964941) (lf 59926403964941)) (node (lf 98531217821735768159698950) (lf 7896017206044386557996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 14496661516) (lf 7852597349) (lf 7852597349))) (node (node (lf 12013723795) (lf 3359083) (lf 12013723795) (lf 12013723795)) (node (lf 7717969971) (lf 684626313432203280) (lf 7717969971) (lf 7717969971)) (node (lf 130306155323589) (lf 7527091336166825705524) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 127553416003606) (lf 15906726093) (lf 15906726093))) (node (node (lf 7896026205551422750854) (lf 878288798956634136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 7896161305839299887120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406084) (lf 8265105225299742343240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986913337) (lf 15973613678) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 40133852274697) (lf 3391773) (lf 1153055658179723332) (lf 40133852274697)) (node (lf 12282355879) (lf 1008900885470511148) (lf 12282355879) (lf 12282355879)) (node (lf 175926223028284) (lf 6715425577628246376478) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101321431) (lf 76974940848136) (lf 15101321431) (lf 15101321431))) (node (node (lf 43433863553039) (lf 3162439) (lf 43433863553039) (lf 43433863553039)) (node (lf 130304007577741) (lf 954868679756480547) (lf 130304007577741) (lf 130304007577741)) (node (lf 1477237857281671176) (lf 7822320301741961707564) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16443547813) (lf 82472901722126) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (node (lf 93089501971846011145191444) (lf 6641602564839673528336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12322920480632667160590) (lf 7896125296833490157620) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040911023) (lf 14496858148) (lf 16040911023) (lf 16040911023))) (node (node (lf 119307280490633) (lf 918817891968114712) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107974297) (lf 7084324427007554584600) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441748167) (lf 891797947497889800) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443613373) (lf 17181818990) (lf 16443613373) (lf 16443613373)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 134156258083004) (lf 1153022670682914852) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 954852741401444376) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 106115288703129) (lf 7895981166252251250712) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415303) (lf 96766419492876) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 9740205143287027277830) (lf 3359007) (lf 1098992671576195142) (lf 9740205143287027277830)) (node (lf 15503515783) (lf 819750800632234030) (lf 15503515783) (lf 15503515783)) (node (lf 141300197695665) (lf 7822230222052832739358) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826975) (lf 6124994647185017716744) (lf 1826975) (lf 1826975))) (node (node (lf 43432789794823) (lf 3375433) (lf 43432789794823) (lf 43432789794823)) (node (lf 8707709976289488486540) (lf 963875884313002048) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311039013063) (lf 7896125292435443646508) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274535) (lf 101164599672846) (lf 7047274535) (lf 7047274535))) (node (node (lf 117110136283269) (lf 3408249) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716973740197) (lf 7822194185559232315408) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912724066449) (lf 8265096207105371308084) (lf 114912724066449) (lf 114912724066449)) (node (lf 202317522370664) (lf 107763280150566) (lf 202317522370664) (lf 202317522370664)))) (node (node (node (lf 1089541) (lf 17248821441) (lf 1098979475960266808) (lf 1089541)) (node (lf 1288081172555022350) (lf 810734798842003486) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1548459) (lf 8264952076524132401176) (lf 1548459) (lf 1548459)) (node (lf 123709622509721) (lf 1704059) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 13490135177) (lf 3326247) (lf 13490135177) (lf 13490135177)) (node (lf 15637815461) (lf 864790095440904244) (lf 15637815461) (lf 15637815461)) (node (lf 1613893) (lf 7527172388865490616350) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942040) (lf 114361021562888) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 783713206245908614) (lf 3391829) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 105015240155303) (lf 112163272900684) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560226109437932765320) (lf 7084369475098456277038) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 82473304375316) (lf 15503777959) (lf 15503777959))) (node (node (lf 47830836371475) (lf 711647910458277904) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 810727102998806544) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14295916691) (lf 954863182198456374) (lf 14295916691) (lf 14295916691)) (node (lf 7852679221) (lf 16510222454) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 13221601413) (lf 3178761) (lf 135253890302070) (lf 13221601413)) (node (lf 1368227) (lf 107212987547678) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 7822338305145354944536) (lf 12953559221) (lf 12953559221)) (node (lf 1007699) (lf 14496956539) (lf 1007699) (lf 1007699))) (node (node (lf 1140957189) (lf 3522869) (lf 1140957189) (lf 1140957189)) (node (lf 7181033515) (lf 1008913530995081268) (lf 7181033515) (lf 7181033515)) (node (lf 8412634141899923931268) (lf 7379481350381815316524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1044953869933412360) (lf 1892547) (lf 1892547))) (node (node (lf 114910844559497) (lf 3375457) (lf 114910844559497) (lf 114910844559497)) (node (lf 97318524526737) (lf 1008922877850550356) (lf 97318524526737) (lf 97318524526737)) (node (lf 1495254455082893380) (lf 8265042160611307880494) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16040943787) (lf 140751448211476) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782161559) (lf 918813493921603600) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 8265006115321614434320) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470319301) (lf 1008911876090347584) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986798647) (lf 135253084520516) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 1153030369411907652) (lf 9597689991)) (node (lf 125906229502117) (lf 864785690750451747) (lf 125906229502117) (lf 125906229502117)) (node (lf 1581247) (lf 7895981169550786134046) (lf 1581247) (lf 1581247)) (node (lf 1843421) (lf 118760544624710) (lf 1843421) (lf 1843421))) (node (node (lf 918813498284261508) (lf 3408193) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11068532865973856059404) (lf 1008913531129298998) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1035937878814244998) (lf 819749695416352812) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564549) (lf 17181016076) (lf 7852564549) (lf 7852564549))) (node (node (lf 1677893651) (lf 3285391) (lf 1677893651) (lf 1677893651)) (node (lf 12282388627) (lf 6420178585559972954128) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132676) (lf 7379562419573154644020) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 114361021677590) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 31337759285257) (lf 810731500307120152) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825655861) (lf 6641539518842936737816) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834291348) (lf 8265096220299510841420) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 206716105818168) (lf 15839461484) (lf 206716105818168) (lf 206716105818168))))) (node (node (node (node (lf 1335429) (lf 17248936159) (lf 936856485773213734) (lf 1335429)) (node (lf 1302683) (lf 963877532842246168) (lf 1302683) (lf 1302683)) (node (lf 516157) (lf 7084333434206809341976) (lf 516157) (lf 516157)) (node (lf 135804116164759) (lf 10403102742) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 10268778631) (lf 3490079) (lf 9076843028238220197958) (lf 10268778631)) (node (lf 8486322024707295297670) (lf 864786790463569966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151792) (lf 7379517371482252951582) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 23623114846) (lf 11812274184) (lf 23623114846) (lf 23623114846))) (node (node (lf 81605370723245044522893318) (lf 3375437) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 25841409253391) (lf 1008911880586788928) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 1008900880974069804) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 14496677902) (lf 7986798631) (lf 7986798631))) (node (node (lf 7822230218758660702340) (lf 3506553) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322573477) (lf 6715398548333900709904) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229187940496) (lf 864791189248278582) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1990771) (lf 130853024677926) (lf 1990771) (lf 1990771)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 140750643134532) (lf 4630585349)) (node (lf 105014031999119) (lf 878301993499017246) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564827) (lf 819738700300075032) (lf 1564827) (lf 1564827)) (node (lf 119311307448473) (lf 15570264168) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 9814001136676590682123) (lf 3506477) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 12416589961) (lf 900827139937992756) (lf 12416589961) (lf 12416589961)) (node (lf 97926681115943860034904130) (lf 918821190637289502) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 936856483759947784) (lf 843877) (lf 843877))) (node (node (lf 1224988445433233416) (lf 3359063) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 96218744414351) (lf 116553870327843) (lf 96218744414351) (lf 96218744414351)) (node (lf 1663051) (lf 7822239238048180518958) (lf 1663051) (lf 1663051)) (node (lf 860233) (lf 101165002326036) (lf 860233) (lf 860233))) (node (node (lf 47832447049751) (lf 878296495001272336) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508519) (lf 7084369458605781860368) (lf 65424767508519) (lf 65424767508519)) (node (lf 1744981) (lf 8265105215404137693238) (lf 1744981) (lf 1744981)) (node (lf 16443662549) (lf 13960151096) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 7231862348606289805445) (lf 3358987) (lf 17181638832) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 1008893184392323102) (lf 55528894341157) (lf 55528894341157)) (node (lf 1548469) (lf 1008889885857792024) (lf 1548469) (lf 1548469)) (node (lf 1810643) (lf 891813889544077368) (lf 1810643) (lf 1810643))) (node (node (lf 3020005381) (lf 3506487) (lf 3020005381) (lf 3020005381)) (node (lf 11745452171) (lf 878307492667850806) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 8264925065921484406828) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925283) (lf 90169349013516) (lf 1925283) (lf 1925283))) (node (node (lf 936845489248256136) (lf 3490145) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12953460909) (lf 5829855753602429288464) (lf 12953460909) (lf 12953460909)) (node (lf 1495254455082844172) (lf 963865983540903982) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7315742797) (lf 91269531746326) (lf 7315742797) (lf 7315742797))) (node (node (lf 118208171532423) (lf 954842291477176336) (lf 118208171532423) (lf 118208171532423)) (node (lf 135801968418967) (lf 918813494055895056) (lf 135801968418967) (lf 135801968418967)) (node (lf 121510599237781) (lf 918844280381472840) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880247) (lf 127556637229126) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 1098992671441977412) (lf 11208351879)) (node (lf 30239724199943) (lf 900814494413422636) (lf 30239724199943) (lf 30239724199943)) (node (lf 12819226783) (lf 7084333437505344225310) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 140750776918086) (lf 1826911) (lf 1826911))) (node (node (lf 1171471) (lf 3522881) (lf 1171471) (lf 1171471)) (node (lf 97318390292621) (lf 918839888039215168) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259987013) (lf 7379562415175108132908) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 1153029266142167052) (lf 16443580645) (lf 16443580645))) (node (node (lf 3556974613) (lf 3482023) (lf 3556974613) (lf 3556974613)) (node (lf 1482805) (lf 7379409277394614468624) (lf 1482805) (lf 1482805)) (node (lf 8707854107422429315212) (lf 7896071253637961613364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960527) (lf 936857584211116054) (lf 7449960527) (lf 7449960527))) (node (node (lf 1261038683667218440) (lf 878301993096364056) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35737953542169) (lf 711652309242986520) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426780905495) (lf 1008923970718318670) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007723) (lf 2097368) (lf 1007723) (lf 1007723))))) (node (node (node (node (lf 1335431) (lf 16577847487) (lf 1098992669428711462) (lf 1335431)) (node (lf 156134677839884) (lf 1008913529116033048) (lf 156134677839884) (lf 156134677839884)) (node (lf 516147) (lf 7822203197156533583896) (lf 516147) (lf 516147)) (node (lf 9076798002144061571222) (lf 1441947) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 9731907717) (lf 3227941) (lf 1099008065410072684) (lf 9731907717)) (node (lf 15637733541) (lf 107214061289518) (lf 15637733541) (lf 15637733541)) (node (lf 565315) (lf 7896026205547059920926) (lf 565315) (lf 565315)) (node (lf 141302345490649) (lf 134149546344456) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 96216999387271) (lf 3539277) (lf 96216999387271) (lf 96216999387271)) (node (lf 11142328850567594852390) (lf 109956397858851) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107668906181) (lf 6715425586424339398702) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 135249460641806) (lf 16577798375) (lf 16577798375))) (node (node (lf 17044108140563) (lf 3416479) (lf 17044108140563) (lf 17044108140563)) (node (lf 134702591025301) (lf 783705505234534416) (lf 134702591025301) (lf 134702591025301)) (node (lf 1008921229187940496) (lf 7527172402059630149686) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16443662547) (lf 13154779204) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 2483200005) (lf 3293443) (lf 1062958375522631750) (lf 2483200005)) (node (lf 999903581552459926) (lf 878307491057238046) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 855787295240175770) (lf 7379562404179991855128) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1008925627905638552) (lf 16375832692) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 11476787339) (lf 3457327) (lf 11476787339) (lf 11476787339)) (node (lf 828759099600830600) (lf 954862087988478004) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926681115943859833552900) (lf 954849988058923038) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 972886380290555912) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 149534722326536) (lf 3490135) (lf 149534722326536) (lf 149534722326536)) (node (lf 7010555477762724118670) (lf 117660831105102) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 7181295691) (lf 7527136368864564609070) (lf 7181295691) (lf 7181295691)) (node (lf 1925227) (lf 14496727060) (lf 1925227) (lf 1925227))) (node (node (lf 87421443301523) (lf 819744752043212816) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633159703) (lf 7822239221555506102288) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531287650685304900) (lf 7896107289032050409536) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16443547829) (lf 130854232637496) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2617319431) (lf 3244303) (lf 118761215950904) (lf 2617319431)) (node (lf 10773348927598900822020) (lf 783720904101576748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362592303) (lf 6420241643651337650206) (lf 4362592303) (lf 4362592303)) (node (lf 1827019) (lf 118760410406980) (lf 1827019) (lf 1827019))) (node (node (lf 95117487743115) (lf 3359035) (lf 95117487743115) (lf 95117487743115)) (node (lf 1417261) (lf 100060793167926) (lf 1417261) (lf 1417261)) (node (lf 98530627489893313900199942) (lf 7527082324569524437036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8929278100447367282850) (lf 107761535320076) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10134659219) (lf 3309923) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 6715299469142098378768) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 130305886871749) (lf 8265105211006091182126) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315693613) (lf 108861718052886) (lf 7315693613) (lf 7315693613))) (node (node (lf 7896026205551489900690) (lf 1008913528579162128) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925158) (lf 954842291477528592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206597) (lf 963880277192065096) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805189939383) (lf 1769680) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 13356032135) (lf 3490073) (lf 1098997069488488516) (lf 13356032135)) (node (lf 10847144907794593103878) (lf 954870334929666092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702584) (lf 7822203200455068467230) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6376054863) (lf 134154915111028) (lf 6376054863) (lf 6376054863))) (node (node (lf 43431850270727) (lf 3260741) (lf 43431850270727) (lf 43431850270727)) (node (lf 97318390243469) (lf 105564055650368) (lf 97318390243469) (lf 97318390243469)) (node (lf 1477237857281687620) (lf 7896071249239915102252) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15906676933) (lf 1098997065730392076) (lf 15906676933) (lf 15906676933))) (node (node (lf 5704687637) (lf 3539315) (lf 5704687637) (lf 5704687637)) (node (lf 31339638464533) (lf 7895918111459421437968) (lf 31339638464533) (lf 31339638464533)) (node (lf 61028197523471) (lf 8265042163909842763828) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449731119) (lf 11812503588) (lf 7449731119) (lf 7449731119))) (node (node (lf 101715094462601) (lf 878307490654584856) (lf 101715094462601) (lf 101715094462601)) (node (lf 11511056563710617616408) (lf 6420241640352802766872) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 12618104419007622332438) (lf 747672313188892680) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17248919773) (lf 135255768875116) (lf 17248919773) (lf 17248919773))))) (node (node (node (node (lf 1597579) (lf 140753462083774) (lf 118759605272632) (lf 1597579)) (node (lf 156134677839884) (lf 783715955963707422) (lf 156134677839884) (lf 156134677839884)) (node (lf 1007659) (lf 7084360455804573614104) (lf 1007659) (lf 1007659)) (node (lf 123709622509781) (lf 13154345028) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 13490004101) (lf 3162407) (lf 13490004101) (lf 13490004101)) (node (lf 15637880999) (lf 1008913530592428078) (lf 15637880999) (lf 15637880999)) (node (lf 1614019) (lf 864777995108745246) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 7305658325498614562824) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 6420178585566483398790) (lf 3457359) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 91277957943849737030778894) (lf 954873085252239432) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311039013001) (lf 810743595673223214) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 1153022669206519822) (lf 16040911047) (lf 16040911047))) (node (node (lf 47830836387863) (lf 116561319460899) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424759972) (lf 6715425569931664982032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704933395) (lf 918834384776822838) (lf 5704933395) (lf 5704933395)) (node (lf 16309182643) (lf 15570698344) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 127557308907624) (lf 10000343173)) (node (lf 319523) (lf 918821190502998046) (lf 319523) (lf 319523)) (node (lf 532541) (lf 7896071238244798824472) (lf 532541) (lf 532541)) (node (lf 778323) (lf 2097307) (lf 778323) (lf 778323))) (node (node (lf 1155085) (lf 3375413) (lf 1155085) (lf 1155085)) (node (lf 1044936280432230536) (lf 963869282075697204) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125908377247941) (lf 8265105202209998159902) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876163) (lf 1071971069651173384) (lf 1876163) (lf 1876163))) (node (node (lf 114910844559503) (lf 3473755) (lf 114910844559503) (lf 114910844559503)) (node (lf 8781505959783715618958) (lf 123158389325902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 8265006131814288850990) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 8781388850795878055956) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985504407) (lf 864770297789153296) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104703966975552176150) (lf 7527136352371890192400) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1531287650685190164) (lf 7896125303430559924288) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2023543) (lf 13960249412) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764852231) (lf 3490065) (lf 1107999869891428408) (lf 4764852231)) (node (lf 15369347237) (lf 878300894926897196) (lf 15369347237) (lf 15369347237)) (node (lf 4228243487) (lf 7379472335485979164702) (lf 4228243487) (lf 4228243487)) (node (lf 1663131) (lf 1098986069473263684) (lf 1663131) (lf 1663131))) (node (node (lf 112709673787525) (lf 3506491) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926403915789) (lf 963877534855512118) (lf 59926403915789) (lf 59926403915789)) (node (lf 127008023060679) (lf 8264952087519248678956) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 127552744914956) (lf 7047258181) (lf 7047258181))) (node (node (lf 14161207443) (lf 3195245) (lf 14161207443) (lf 14161207443)) (node (lf 92487031301390908245950482) (lf 7822104113566684741648) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724033677) (lf 819754093462863924) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 134150485868566) (lf 15906726061) (lf 15906726061))) (node (node (lf 1253401) (lf 774708756306296856) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 8265096187314162008080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8117540287063797563540) (lf 954875276826361932) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986815033) (lf 16376266868) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 9739988966106397196292) (lf 3440925) (lf 118761216065606) (lf 9739988966106397196292)) (node (lf 11745419399) (lf 1008900880973979692) (lf 11745419399) (lf 11745419399)) (node (lf 175926223028280) (lf 7084360459103108497438) (lf 175926223028280) (lf 175926223028280)) (node (lf 1843423) (lf 78074452492296) (lf 1843423) (lf 1843423))) (node (node (lf 25840603750411) (lf 3211591) (lf 25840603750411) (lf 25840603750411)) (node (lf 130304812884133) (lf 954868685058244672) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912455614661) (lf 7896107278036934131756) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369543845) (lf 936831195394785294) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136283283) (lf 3277175) (lf 117110136283283) (lf 117110136283283)) (node (lf 93091568025198314593337380) (lf 6715389541134645952528) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12322920488879339945998) (lf 8265060178308352278580) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131407344877742) (lf 135250937036836) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 119309428007061) (lf 918841536568459288) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953526455) (lf 7379472332187444281368) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415315) (lf 114359612276744) (lf 135804250415315) (lf 135804250415315)) (node (lf 140753864851676) (lf 135256305746036) (lf 140753864851676) (lf 140753864851676)))))))
set_option maxRecDepth 524288 in
private def p43722 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4836058811ea0871e543de503fa082410c3c0903ea203083c8808660a4171a140ec519b88c6466a904c123059602c41845207893e198c33284caa40b0d3c2248467091d1ab61a7848e8d571ab432686aa91c3108447888e0919b262c466520386060c2c16580e6a4031a0435251ff8162039a8fec5a50f4147ee0588120a03f407c82551f984920b2c01251d980b247628fbc3af04f147d62318488a3e70c343bf51f1802e1b5a8f7c71109b3126426c51ed9092020a8f5c49900ca136a8f4c6e904b21eb444c897b92ce25ea8f3c361086d479612387210dad478e44f8846a3c3057c30085aca3bf0aa418051dd8106225644a89951091476e2e08660a3b3126426c91d7810623f647e8993108d475639482baa3a70b243bf4929931624a28e8c7db1f4d146624f8519008213228e7c6d70f3619828e6c5170e69472e4c387e6a3932524347498988ae11ea41ec83d131112ce24b84b29d9b00cc01d8ecca38f264c47e51c5847a09528e1c069015147065b08b57035e2d3a8dfc7150e6946f6205818890a7214c44b51bb85e210da8dcc7970cc146de1bb86e1006e095a8dac2c9016e047a8d9c7b9100546c60ab818aa35f14c42a451ad83821a1411d40ed8d0e11cc40f40eb81d6002c07650dd88d643728d5c669097215a28d4c6830faa20728d3c45d033a08a28d2c45f021608aa8d1c7b50f5e1b5a8d0c69108fa467e4a7895111d908de1078236a33b119c33f8827103a1c742258667100a1cfc0c951998cfe46628cdc2c9068a0cf28ccc827232f119c40f51958bea4626499888a892719b44024193900620143ca86f50dad06360c6800d0325124624984230921461e02584c490632124417c007106220ba890c7450a79155605a855501d113ae03a84eaa09b0d148904873931621ca275c4a10c221c8c275501fa03e1f7c82643d388e22082147c6f10985049e02a805700b2014c02881271e163d5c7cc8f8906520a747e7828f0e4a3f4c3ef82991f590a3e14e8fcf048e0a641478fad07a61f7c7e94f4f8dc20952093c12b00aa015c02980510942461c7078efd1e9e3d441948727024e13ac8a6868508d608da8c3c05700a601448c38f9b1e1a3e2c194829d229a0a647ec83d31f5e1f7c7f051878256015c0298051230e4624393839b232e465478751978e4e0e6c1948f0e873712841cd51879f061c9c8c35195a29a1c9c250812703a213aa8c9c46d1035464630384e88baf171c2eb8660a31f0da421b518d86c20f5a46ad17d11a9462e16b8356a31301447c684e5894213928c3d1730a0e3e728c2c5a30cc1460e2ae8590a3030b24180517f8dfe013426348f9928a23e28bec995112945ee3ca87d889cb182428384e4a2f3142444ec71922e50e6e304850709d1063e024839b031d20ee41d889c817b084c05e4327864e0c8421b5177817204828bac4a109c945ce25084e6a2d312848b4484391221a444218952a2bb19d433d8d0e910f457444351718af645be41f888ca2db1be43b5516b851e1c843928820a2d31c9c273516782ba074a8b2c5850d49458e164834306794586339857b22bf1a4448cc91922bb26644a3515b82fa060c012515984ba0c028abc2c90679455633485dea2a71284275515186863e6a8a7c40b069e12228a6c2470e4e0a3a8a5c6650b0a15a28a4c7692269451e2d185e490a725f442951459152450e4cc891890cf259c433496192fa2582463c843118d23d64ca88f4a283251c497c999125d247e43e8948907f20fc48f48ab932e22aa89fd13d0bf524de4a88936926720f4499513d926e2544467513b919a262c48e51398692122a89bc8f9128a226a89ac66d0add44ce461898b10fd44c61078213024144be1a4911ea25b154c330512b85920ce2894c7170e691d9e164876704be0c0a893cfe50fc23ec2892c437049a0d641bf51238f1225b641f896ca2431124244511f8816122285ec407217944761ef84310681446e124824b086d44661648306a22f032409951158a761982889c4510ed2201a888c7db1fc9443e0368120a21b115486f510b91ce21f64cb887ca21303bc42fc8ed108304cc420885e8ac31134164834304b644142b08302a20f10347ca510584b611341805103823a08e2880c15f046d43fe47388c1932e230287ec4a3094a198287dc35b070143e62cd85baa1ef1f2433b90f58b3617d2879c0e304ca0c22878c36121d543be07d90c6a1db03ec33d90c6a1d70b24226843697932f240858b6e908b211449785f4a1d3113412d8308a1cf115c22a8d28a1cb1f24459c47911ca211445988c921c70c6c20e83bca1c31f2486fc35b0779437610781bf046d436e3778734a1b31bec26450d79126227e4c9889ea1ab042c869c7771e2904960928013024d2556472847891df210c47748bb908622ea416c82d12aa1ada45bc96f116d43464cc88b2a19f055c01250cd841e08e2865c5a30bc1432613082bca18f116423e90c58456430e47290c19332221a447c951111d42fe20290bd888e122285dc44d060542e620c82e6a16f115c85ac43f216711f4064888391da08744208882a163032410e90af826621f44cb885aa15b19cc34844818d961b0c1078237038206fc3ec447f8902103c23f50ab887e086a854c67508b208a2853c0a7041942963bb878aa1470fa4850c45508fd427e3a584350cc1) (q (ReplayFast.packedGroup 6 0x118424552b38bd64ac6347886312914abe1b0839ca55b0da48fe45db85a21b5a265c5db099502ce05982d4a5571c5493352a988da10da952c6670ffd0f0e1e181d8a4eb018493a52978e3e454a93ec47324ab1a1c866525182fe058a922c6e7096920ce0d184da821b20cc0864857974e0fc45e0483390ae20ca920d25109b5485e2ef91e98cb615a28cec687046945ae94b84d8a24f176c86c511d80d645d2886c53b0179440e234911ca16310c41ef4f4f906e22924ccc70509b1265e38382769207240c92e49938dee131a4c5c46b13031a04866497f8e4e13a24bbc157242d186e38e861a92eb08f48f4496f888a42c24b3c70924a92576031898092b7091c8b54959a24e3faa4abc49f2549254624f9244929f1264920494580ca49f24a1c23d1e9d24fe8ce919884a708f41294259847a0962128c23d04a1095e11e8256895f125c25744b1892e12c225bc497096d24f61f1910c84f708fc13d4273847e09ca26dc49909b509de11f827684eb08fc13a48f188de440a3b3c3430ecd135e24c84d689bb126426e48d191e22342448c8f111212216478888490f323c443c486191e22182495c951129d24864a8892a922b254449048e392a2245243bc95110ed20e64718838906f251441b491392de244a485c96f121521764b7885c8e27262c389490993162422461c98b118523764cb88dc90c7265c4314835932e20d2488c99712211cf64cc873c917b266445e415593320552057c999015d23264cc88c89277259c4bf482b932620aa3c9c9770f2523764ba87928e7b257439e471392b61c4a35bc9590d6d236e4ab86b68c97250c32548d9927e192a45ec93b0c95218e49e864a8843236c210484f91ba108241ac8d908410d7e45e835e82ab218c0aa40af909e02ba003c835000d20ce4198006905720ac0034837906e001a41cc839000d4a9e38f84e2a503017c94052318c3e48c292ec06524b90f7625083dca4671284919426b848a09aa12ac6e504a9478625291e0a3df01948f7521f8cfe487a766c0371d9946b610791aca243128c89051a58cf646928c3c49f230d4136231904c89cb01d4272428f893e0a3a1cdc0750735058e108816285ab092416a453d894614f2262c49f0989132e24f84ca89d31284274436d84960db22d6c4a50b5908d610782348477083c11d4233841e08ca263c49f098d130e24f84c2932b1c8c4ca42f184920bc28d4c46d2351453603b914ca2ff127c8bf51138cda444a952c55f098d4a8e218842d07ad4a862d18612928306dc012430b82220092182c305084e0c2a46fc64b0842237c4a0529f8312006c072529d8e3e45ca286c50d0942181c1ee45658dee1592878c46921e14a6e0ae81d891bf254446f48a791c6229a94cc0b70245260e38e873f0dad21b64c1886ca52f20bc47f522b8e4648aa94ac5b725272524493c997124d176688584768b9317642e45291847e0c4c13b44b5892e12d213cc23f04f149d611f870724e90bc63a182f0a51f113c21b5255847e4a041899254a51b1c74933528b825a020a91ec075247917162e28660932b128403a861109d1139e250806b09cd25f6424895f932a257a42ac99310a925964be8964a46b01640f08153246949ce0fd9272a46b0edc2f7923524b94a262e88638a4b31bc492c52878cfe1aa292cc5d324b1235e4cc88d70841473637891cc8a071c6428152858efe1b2c3ec52838dda0222940c7090aee136293fc6cb0efd49f61d6925c83fb07f401f80a88bcf119c85f45e38bc6193c2f344c9893e132293dc6bb0efd49e632d86570c2549de213833690d3264c4345275875a09e22b2c49f008e1592939c60b0792075a8fbc23f23ed493e3ce8436a47b1c64250850b2479240e92789028acb159426345038de2140a938c60b03b1464625087170a164642178c32305e202dc16a526f8f3210da1e8c3cd07a210da4c1c8e3130526063868499248217bc48187cb128a2602936c0b10272048a935c23f00ae47de38791f681131cfc3b5408788e210da000c08700020222281c5030e6949a624b802f0969499e39f877ea4cb02fc0a85259893e4962931c87d111149861688436a4bf08fc38783b704f149660259258a4bb08fc3888278a4b711cc343881ca4b3145c2645257861a04a292ac903249e09da929c4730d0e08da17dc00900321bec2e884c885df0bec1778436a4a323d447f524f928a2292926c6050c021982925c7f9086d186e3bd86d68c33186432a861aa2d301dc8b452498c46491e2d18616a48b1e5437d86d6a4871bec2e88518a1b3127c86c52418e1a17bc26d523f810a21364a2884c87bb1c8c03584e887b70f6c21583dca36f08f48db485792fa215a91ec60909d148ee006800903a548e600481d4a46f478c04244e38942138a91ac1b5114621ae4b3886aa46701c427343a784c2061c1d1c3a7084a0e8a918c663245f19f4352522d83821a1430b522b8c0e138a914c46d1039076e7d881e71e6d075e0ed801503ad489e22c8675234148960ab8188a447198c31586a4a4431a9c28f86a8a43f108c411881ea43b16143328570915b25bc45648b191e222c290dc2c5063509ae37f826a8b93172433052198162039211cc42908461a0411c5217839205741d2840ca42b19fc352521388d20f52908c15703a9483e1f18c4084ab08f401982df04a9) (ReplayFast.packedGroup 6 0x13b494e8dfb09ea13cc7284dfb9bfa13bc6fd4dff9bfe13d472a546b909201fa728ce57289239428ebd1d728c1518e37b9462a8d314442ae94678ba2130aa32c04b2449518e2ae8088a8c3016426d545f8e7e4792a2ec49f094214a2a2dc6f728a1516639f881ea5ab4b544a754578d861daaa2ac2650601514e37b851128a31574263544f908e020aa26c25d009d512e376851d0e69510ea218254a893141c94e544780aa078403f5445a1ae0952710ce2109de38b2a21c89b109a0002a20c6a10b1950fe33a82eaa87b10fca1dc45908f550e60cf8226a36719ac22791b2a86f09fc1409152a86b034c10e543384fa100c15f5431830a1024104542f81a60874a16d31b275950ae37b86f50bb950a623d9427919a23a2a12c7450cc1508e1248247066d50860e581cf0049507e30c861d0b4618f2a0ec5a30c42177aa0dc28505755066167833ca82f1ec43db86d6a82b11ac34281d1046d504e36286b90f79504629685250e32454aa07c46b037e08ca11ac685038208d2a06c57b281720fc49a54098d0a070411b540788d6073411954058ce6500e9fc9401923e1a429ffc0fb05d54ff6349813310c321844a953fb8cb6195c30b42eb908608aa172c2eb08260b929fcc44501920872835c5950ad53aee8358ebb09e242029fbc34b029d478e8f18278a7eb239c23c53f3887a4eba9f8c27f056d0cfe341881c86770cfc216833aa7df166c45e53ed84fa0f6a9e9c7d527a54fae1f883eb1ab54fa63df881ca7cf09f49518338a6ab0fc49aa53e588da1f629f1c471103d4f8621e8478a7bf199c33f88230d514f7619e829906814f6e1a5813b06791a9633e86270d494f1633393c4a7b319f4353537b8896119c412848ea25f118c8975361904e112c333880326f64d8422588291ec94f5e2258804a7ab111c203848ca7a7071c1ec53d18cfe1a9a9e7c8c306fd4f3623393cb904a12329e4c8251005409e81187f1204d4c7e22f87770cf614c4085931ea78f042c98ec31b263a15fa85ec46321794ea641493a8a78b20a440253c382b64f063cd85aca6131e7498453bf888e1232943c827250d4ef60859374a7770c6c447c88f11714c863319320a773152c320868aa76f10741bf53b586b60f9c1bf53b3a1a20c6a9d8c349091d4cde2258825266d42f61a690bca75f0b1417353ad8a62152a9d5c1950142080a9d4c803100a4e9e37a87bd0d961daa9d2c7c907794e8e0ca85f4a74320dc46d539f8b124c5a9cec3ff0911263e345892b131d4e6e12d836307394dae33384510cfe208c2368805103a207c3af936aa72b03749ca539985920d1c238833ca72f0d8412d839ca72b035c012539386a2096c15b539186c20e829c7c6570ad94e3637b84c8a7171f2449e538987024e1e463892ca70b0a0c1ea53838cce4dea9c0c66710054dfe2988546a6fb208c401537b8cfe4de641186a6a6ef09b41dd537588ba19e40d787c9045a0ef49b9c8cd11154dc637d84c6a6df208c402536d88e20cda9b5c71d03252486490898e8d57208c3555369842610da9b3c5a702c54d9649688c707094d8e442892c932323bc4c853618c4e4664233867f103a1c748bd514f8892119c8a7535f84b64d6c9aec7f106054d6e12d839ea6b311241a29334a6af168c30a53558f561f9a9a9c67d0c4e1a9a9a8c5310afd4d3e0c283a0a69b01bc012534b92561a2a9a4c0e1060d4d1e34090dca68b112c99b532788de4c9a9a1c72309c54d061268300a2e319ec0d784cf22e208b298fd31f0afd1d260b7821a81770c1c05d87490a794cfe1d2933d88620c0a99dc0bf06094ce6413848ea66f0d3499ac463091d4cce2e18660a663133c2fc532f83460ef2990c67d26414cb698d8548a6571104069932982ee087a993c11913014c9631686630d4d4c8e205835509214c8630f86a6a63f45bc116531d9176248a98dc91311014c6639184e6a62f14f43305315894e151a989c04b13254c460ca87bf07b14c3e13e8336a61b01d48ba4f6588c210042464e9f82663a2642e888c9d0f3d94744806500c63a1a744cf651d3e01847444f6580aa015c02c8f6496bb2d745a9810b169d46fe37991bea19f01b4867530b8e2209da947c7bd06c24a3a984c15906d9063e2ea818e800302140938000909f0c6c45b884ea60f19fc40e52f180e24a72922c5b5248947ce8f98276a4ff1b1493f46ff8dfe4bc289ed13d0be94c1644a8256a6071a148665301886e4bfe3cc836ca5fb24c42f852fb808e1312890c0b522414be63a382d4a5ef00bc04252f58d961aec3de528b8052014c94552f38c1214044bf52f1809a1322977c6030bfa198244cc89904ad49b6194926ca5db0c4c4cb52eb8de2144c4ab51278096449a4abc04712ad4b961bc92e4a5d301d444e52e78dd612ca96cc71925b14b963748256a5c714e43a552e186c20f6296fc71924654b760369208913322640bc52db8e1609da96cc50924654b5e09f8122a5ab23f404052d390a20352968c1f923854b3e23090bea59b00e41bb8256a59701841d68278a5931a842ca52c7889a4462962c0e10ad5432e0c290caa58706ec0b152c18caa1a9295fc8fb1076095a95ed17d07ce095a95dc53f0b21226643388988b9f0cb4091457191960ef22b5c56b0ca215c2185c157061648422e2c5cf0b894ae6442821ca56f0bd43a180b2a56b))) (q (ReplayFast.packedGroup 6 0x16ea3c3c0f908ba113433d8777234a52fc9dd888d00f20b0c42e88b712da04cc18e80bf04da096c18482bd0e9a1ca43c35563823a558aad5c26503020e8aad4c7d507b1569e07d8dc6ab4b03e422f94fcab4701bc09155a1915a2202aa2c47d07d623948609544ab3f0494a948f06ab3b03bc8ce559b8ac63692accc5631a95565e13291feab2b43340589524922b245447655938d0e4372ac8d0cd016e5492ac7d0d110f5563601181d4aa8b32646d5867b19325514115558b8cf6469aac4c3f507d630d2ac3c431067156163d187e6ab07442c23e5581a18611f2abfc45907ea51e4a5e54f198d253c4687557d88ae116463d557b8e7e0c0aabcc3f518353c6e1ab8f1aaaef14eca92557592b601bc92a527b8d7249eaab9c1a303d555c6021818aaadf0b0c21b556d886e0b343bf556b87d63262ab4c89f04e9559e62a81af17e955962188427073d558e08d8024aac31b0435f8431084e0b3c1d0839f009205ec012555f846e44040ec555d986a36bc0cf8c98aab7029c15e555986ca1e82aabca7d15021b5aaaac1eb2aa721dc47655518ade14442b6554f86c60092aa6c44d21d6446c1b286d6a777469422f93ba87670c541d98224aa0b1f4ca82554b84fe047419d55498a7214ec16a554788e21f4c3e785dba236176c21b55459b5603ec64c554388b2115464c553988ae54e2a78c45929e15506885847eaa7f49246e6553d85860c22a9dc25b057554e622a8d32a2af11c48ab553786ca10daa9ac5631bcd54ce35e86b90fb154c6a7183a4aa5f258444b52dd846e4b74866552d886e446c16686d6aa570494a95550d889a5432a95cf052a5354a46a880fb18f554a607c80fd1975549ea3c91a6aa4b08dc866806d0245548e00d81d8a1af435c12b406780ce4672a90c8791271547e6e0859301963e6c17e8edaaa3b164c824551b86ae3ea2a8cc0b705a9545e07d95158cf608aaa89d25b291e03b2a88c4b90c5e178aa87c5931fc554361818387086d542e3b695098d0e11cc41055078efa1b5aa82c7cf0dad540e16692e2aa030f2411b54ff84ae435c13c54fd8cf208aaa7dc7771b0953e63b68788a9ef03bc86654f581f2067411254f38ef64b8aa78c0fb045553be2358436a9db06bca75c679045153a61a19118a9cf1db418b54e586c24d6aa71c4310611538647188aea9bf14bc43154d784b60b028b8c45d22e1510ea6a94d6a7ff19cc9ff542f888a50ba6ffc033288537f66fe8dfea9bb1194a5d54db8ce243d2a55c6e92955521e02c9486a7a711b49e954398cf250e2a23c02b288d1d262218748800300a4000535b889a4d6a2e7c13f0b9d4bb602b92ec878705741e1473d8fde1cf21afc24306bd1e4e3f6879291bb1fb446e54d38686534aa6cc445286949b6037926ca5cf00ec973530b80ca4c2a9e6c44b2799491601c9244a5e701d4979522b894248aa4a7c063129d52c6232898091e3083c4785485872252c2265c6fb09954f16250948492ff112c9e2407780ee25fa135c04d04d5260e233919713062072a6bc68701da496c86e871d0fb153562329408a9a711c43be828122555346340862d0d4d533e23d910b28695336221868f123e1d22a65d17f0aca0c02a64c44f030a1ee41d054c784fa484a914c67f24515316338868ea9870fd423f5195a32a08a2a60c42d08460d4418154bf84563a2409a54bd8cf2067c11454bb86a6123a987c469261d52de298864aa69b467c348533d837e11ac1ea52358862109412d8302a1a70ce419e80b126993c56226933d073d3bf623394b71b72199c2338db308e611c40928d3519362ef407c8efd1022434a77ec467296e36e433f86a708e6326c2388d351b664694446883f116e2174444887d0cf604945de80f908da362c229842f026a1ddc2bf8f150b020c7418d852f102e104c78b821b075e48d47838efd03f649340eb54b9819636c2a5bc47308ce326c22984711a6a2ef407c943e8deb1da42494563819608722abc5570ac619821e0c6f528bd0efe1e08417077d52d63f687ef105952ce33b859b281b50342f954b182b24bfa4cbc057132d132e02584caa95f00ec37584b4a95b38140968e08a9570dec12b54698dee51a2a54c00922e5529e15183a0a94b01b409451378dd644da58cc21104262c6458d802497932f245c95137807644da4b3c06512cd47ce3888065113e47caa51c03b0dd64712a50c27d03b947c600c91f09c071cfc7015137896644dc8e2523fa59a079c91f889a9c0710a43298e02a59b1bac966549f82ee05c45aa4869912621a40da549da1ae250a701ce030cb210bc219865d0f421fc440e549b8dbe12caa4cc27f066d525e3ea861ca8b713fca2d54958e42499aa49d1310681396e73584f11cb552460e38206a91f1c743bf548d89da020a44cc6e906f62262a45c0c914dd225644a91b6a8cf1beca335489a1ae4712a43c4f109b152161088213048e01dc01251dd8dd600ec8ee91c4a907015c04154818c62189c2715237a46e265aa3fc009025151f60378128a8f74694a3cd0c308f551de45688eaa8eb10bc32c881e9ccf05c46a64e039012064a2a1c543117937ee6fd8e029caf395c73984ef1ccd514637b80410a2a5142a39ce211c3951c636686bf0b0e1daaa37c2110426127c0208024a8db102415b54678a22519a728c7171041214e42980d49bfb) (q (ReplayFast.packedGroup 6 0x86ab3cc5931f3559de218838f0605551692d80ed0d0e1c74aa25675866e007ca2f5673889a0d3c20296730911408e812902320431e048105673880a0d3c226842b085a4d7c2485671904a4d62b37c17121f159b60088023031559ae232848cacd311343db87651001599e0658218accb21ec860965eacc703f46e3566181f604d2b2fd5171b8d59763a69122acb713bc75a565986c20f52b2bc3fb2ae9019e0348066acab08dc03690ccaca73e0c78283131f45594603481d2a41b46d49068306ac9f03e4652564d807a02a2b25c72f0f1559262d68660ac8f3f9c7f487811fc90e361c68436ac8b0d8c21b5643919221eab13d6272c8301a40ec563f87da3102addc44d086e56ec0c091f8ac7b0d3c85f563b88ca42fab1cc0cb00fa44dab1bc3592c6b05941d25633850a0f5a9c2c1cd270958c61fa8f94ab3711c4acd562f88de43aab16c1d107b158ae03e81f0ac5306747a855758d0e11ccaba562786c6055c1ce5625887e11f2871c68701da496c11b90cd0eda1efc0ca80ef21c5588e3ea8820ac4303bc136833aac3f239423f561d8fbe1e2ab07c5d9042d58066998da5087e158cb00910b131158360c283a2abeb1134a71839cabc71df41e955a38b2a3c32acdc77d0ef65532a2cc3a307421be421594590ed5563e37c83a4aac311fc23e83eb087a33b274fd51701f63a7aa49c72f0fd54fcea3b93f28e77430407c83b38766190c11543258e76563ca4983fd06c2113c2348e3f1f52446c21b832506460b44a63919327c63ff478c84eb0fa619347ea81930aee2cfaa49c73b07fa563cad1812b06c20ff4234827d298e0f5c0e1880b1012558421a9492aac31f4c21f836107fa113c1978469223610dc168959b10fa239c23e845914aa551ca0b9560ab3710fc22795eb2bc6566c1d0432f88d2083c0df933d086e0cbc8ce55a386c20b24227834326bd563e39d95a32b1e1ceaaf6d5830ac5563e1fe8361089e57d4af6843f08da113c1fe8361041e4cf4076925b223610dc13687250eda1d1c161825b26b60e74a0b8165153e086c22b958f062d57d6afa95a3ab4655f491bc43f08fa239447390c110fa48daad1c46d07fa0d84227812b041e06fc99e8437233a02dcad155f587fa0d8422795f52bd94e8e3df93a2abdb55f421f847d11ce21f412d95ecabeb11b422783fd06c2083c0df933d0d0e446c21b83d90e4a0b349ad95d58fe6566e87e9416aa8b43f40c9473b88121ceaa8ec0c91da548de9fc94f08e7757d4a8e92372bea54747de873b246f113cacd92372a8a385c21f8471223610dc161960f11ce11f422a954315ce33b4b0680c9110222b4170824d073a05ec0c095d4aa8b10fcb0e820f2a89587621f8471086e0c8cb0788e708fa4954aa1561b84c20e72b07c87d2c1d566e21f961b07d6566ab0dc43f110221f445688e708fa106422a8da519da54be3ac80cb05cd48de21f866d246e1d743b1952f2a89586613083a2aa5f0d8c1b284330862092c34390fd0dae1df414095092a5e1c5c04d90c8a46f19b421992372a8b550caa2560b8e9a1fc4171824d073d1cee39d8f94a46f0d8c218844f100e53cc1c7960a8e7711fc473887d087e57ac472844f0e7648dc3f883a0a46f11fc473887d087e57ac47281df0e761fc41d1830d071a0a9414882a71e5e3e147488fb300ae00ac3979236aa5f11c434390fd0dae558c3be83408e77578c21f8563089e11c470c960d08aa1cec21b83252bda0a9c7da8fb70f023eca39dc44f100e0dbc1ac838f1c363ed47bc88d70e761b9416d952eac17113c238911b0d0e43f4a0b877d050254241a087172ac6026c15e551dabea582c22686f5068604aca8e56178256584ab0ac75f0eca1b5ab09c5931f5d58463d195aaac170b24226812b0686534c882935f246a092c1b287690ebe1fc43b286d72b56007c07355f5abea1024b0555e38cda578ab05d539087e11f4473887d2c16583e1f5960da7f233b2b05c12b2c130d5c7ca56078f725442afac4092be958163e48de8abeb57d42269539087e1bd4b008fbcac07032c857560187d6560cacd55ff85ae14fc3b48fb50dca54be129952f0eb557f61638771063557d62269539087e11f447288e710fa158cafa825b2bde5664acd8cb507d603e470d83b30586087410d80bf02ca57ee18487f1074557bea9c843f08fa239c43e844d0ed257bcafcc309017e0872afbc0f9218d57d6a9c843f08fa23ac42e88e710fa096cafa821d087e11f4473887d0ac6566412d88eb12da21740ef812b1bc6164c07e8777214a04d47bd87890e5e37faafac44d08e61da4af795f3861202fcaf8d25501de04caaf7c4312bdb0e74af5c165043557a613e933ca407480c91a95e783020e72af2c43f08ed578e21f856327f23422acfc12b2b3d578621f8562abbf1efca8455dd83f608daaedc4cf2065576622c9516abaf1cbc3c655d5aac64952ae9c2cf086d57460e284e10c31573e254854ea9e331a48ae94f0ab9b193c32d856eab9709341d155c98496553a9c7c64d271d571e16684368767430486883b311ad25060de8940ab8b1ca415f55c3899e3f2aae0c8e708f956fe23995bd81de4952addc44d086e0e7413291f8ab7356e426786450bf556e6267857aab6f065492455b5824a3c12ad9d0c3045156c622f822aab5f08441b190eaab5b18a410554bf8c7e) (ReplayFast.packedGroup 6 0x3cc095964f06ae04ac78a868708e65652b31c0090245593e202807aac671a1ca9256318192032c68452f9816e4be2b16ced3090e3b9ab0cc40900f54fce9f994e6a3ab09348ea55ef8e9a2002ad5c66d09261d74aa255a9832a5672abcc87d27f154ae23981d12b514cbe3e4932e8acb168c2f285e10c421592a77c5ab0cc1539e21e847ca8b309b4a7353bb91164e1643981eaa4ab505431b4f15825654aa744c39d0dfa0e82703c46b270922a61b094ee90ab0b1487444ab8fb60ef20aac39f086e093416182e2825f1ddc687410faa9210da056ce89025d01ee227807b01e604ac056810f06ae055422280c9058a22a478a84ab100e1d34ad544ab858a0324222812b0cda42dc0758e07277505560569254821f02b4079812b1a7e0c941ab95791f2902b641280f3015a113c03d880110061d34326866d2b763424065919728b21cfc94181650ed6599c1318881073e21741b08133026e03e403c8c692aea0af2056c82501e6333c0648445153a2a64227807b06de46cc40088031aaa1d3433693f91a9621ec440885d115a244c4b7854b026e153c17382e5275a19140568053005a12ac20e824d07460e7c0b283611a66095c44988551056043c0d28154ab77111406482c52b574fe4ab8d5a105cd547e0c09618a74309c413793a0a9eb01b40e948a9888a21ec454821729ea0b8278ac445073e0e8412681651e2a085aa7ac1652b955396342823aa7770d641b088d708b6365296ec677228624bc2bf86450be901ee9e687a301e604ac3dc835724aa4b7403d8f95216e55e203dc44506de2c345888d3f1882372c162967b10f6598c03d52dd864a34fcb31896ea4ab04ac079835719f20c94b188c08a3ff002490c45bf86c258b22cfc1710b7d02be3ec950880f70324222817127f2220443f885d115a24a409782e705c216ec016807b0eae095c322859f112602bc41551638d0a074411d50e98eee4eea79ac7c90b3606bc2fa4f2b86c24f4a418c83101093c56ad082e09ca3546421b48d5832a07aa389c3f5142d135e34390fc85fb1c5472842c181fa04ca079c2fd0ebe1d9407991130256135c1a18e17058219ac389847129a643acaa68389094a127c2f24713889a0b2412d834306024d6c1d3842b06ca47fc073967522c50b0626b8343089a0b2412d83010e2603cc88982c12cfe21f447388d507c211fa46ac25b26b60e8c1b1957089af1c4c21f80f3222604acb3982c104b6113426b866b11aa0f841fd847f2a7223944739601218221f42b19599189653d465a820f08e61a1c8669655046e25dc0ec85a30cc202e4a9248d58e2610fc079825b26b60e8c1b081652a721e1e23e88e710fa42aa26bc713087e03cc88982c109ad1c4eb3980f322261e1c17ec0f322261134403866b04b65a1416082fd087e135eb3f887d11ce11fc23e83e129ca54e217ec0f322261134403866b0c9a096cb42967305825a046e08d3f2cce032c440885d026603bc07c8ca508e64332079c0f30fe21da4095950e81e7113412d87b92d0a03cc1fd82fd2a720f8423f88e52182239c43e843f09ae04ac389967b1aaa36b4a7a968919791c4e226825b05825a1407983fb05fa54e41f0847f11ca239c43e843f09ae04ac61a8c1b043a02fc87482c30e765a245fa44d7885a57e2079c2c101e61ee412d844d06c211b41ce84d72cda0e44010800f031503ce226825b2d0a03ccaf782fd889a096cb4280f30a7e1ee4b3982c105ae5a0417e83971e563cdc31e84ed226e3cc42888f3485fb59cc1608c41161e2c4c226825b0f720bf41f68d9506c211b41ce839109af0b34ae38309042255c21c8c46d06c21edca0b95052c650bf6226825b2d0a03cc37a812b05821ee41b78f791f6a3ec4aff86370e721a0c7db881125ba567a079c0f30f720b0421f967f10fa239c23f847d08ae55e2079c7b90f4659cc1608c411b965a046e08d3f2cce032c440887f10ba244c49490f90b7616fc322859d0b3e12ac25684a91b9a2c44586854b026e04cc3a7807b01f203cc07e8ca51072505448286b71b2a135c39587750f8e09c438942c184b659cc192840916262c3c1c8911326b60e8c6e0836502ca061406596671b96220448988d50e9a1d943af854f0dae12a46dc80a70e620af4160872505fa3b9476a87df1dbd2356b3983250722444c6e0825b08120e8c0b2966711022174065812b26b610acab295ab089a3c54184834323fe04cc69f92552c9d0e4646a8390a407165c7f148d5ace60c943b487878256547a1c8c25b089a480cb429673064a1ee46e58b130812077c69f968f072205ec3c3820f08e61a1cb2a95ba8f0f59cc69f825b05ae0dbc0958ca501f2371cacf81250f0e3c4c78083f70dca2354129568f961e2c4c204825b089a0e74afa836106c6036c0718d95004a116c0478203032a06f40e28ca51b9a5a363e496878b36465633c9194a40704ac90183432ce60c946e080cb1a7e5a1c0b296672d17220442e966302655a1eb3983250256102469f8dc101961ee46e5825b089a0e7421583611b2a116cb438ca52d131a1c96e568781f204cc42c885b2182244411295a5045606546e68641040e18a42a484a91b71480e204825b089a480ab42c2c906860c0ab40d6811881599622e9664ad0710fc10e568182e2372ab3fc43f2a6a086c2b18171189559f621f967b82e2)))) (q (q (ReplayFast.packedGroup 6 0x5b2447288eb1a1e032c06390d110ba25b407e8777026a57f4093878b0f121cbc396875b12fa0212b64d6bb199e4f2c67c84572bca23ac687885d05815b1e86b8d12863b1e8c18e56c599f2115c0228cdf18125b0e1f795e511ce21f43a456c181fa1ddc2bf5695988205bcb4a5501aa021032b5fc3eb1ac95af60df96b923395aee93e96b981de25ba420d6b9042e0ddc1708841115d5ae606490aeac5b06fcace8132a2c711ac8b153cb889620941078465223656acb1693caa86b4ebcad09434a797119422593ca866309f4987833b08620cc27a7c0651e9e4c2ab58d6b1261d561e113819527da531c4049586ad6f469468756b599160f8c64c56b388ba232486083b9044a09b40778336ad6310c4a635385a70a21fab57c3f119f15aae1f8847aad470f941f78d94ad2b3b54797929f80864a7ab1fc367298d574e1968356a5f3169c2d2836c86670ccc97c537781da496c240948e918b1efc9bb487790ee2312ac6c16902e620e2a76c367086d50a607180db004a456c1b381b926cd4dce20c82e086430c849515369aa2e361218ec24d06fd0c6618e84190631482eb47865b235543fea14893ca1af110c0bb821aa13f115423d4e3788ba53b228ac1952492372a286c87d04350e4643f88c306f90e1e0d78679077a4dcc114432588ee43fc1bf40f3a2660e0203dc01d001e039a022c04507f601ec022846906c2113c19294c704fa0f5c28a80f307220e841cf826304c20a9c8d8866b070e386471b87e11c590e1e405838687230d8422787b10f6e1fc43f9880b0faa1f4c4048387041e1974108865f03aa427c8f84387a1fa551a079c07b008a58fc192812b01e6113c1b08469070e1434336849310061d7486b8e191c0a5aac38983f514260e4286bc44f0a1a19b440184930eba145403d804506c2531c1928469223610dc191839124fa46a400c958c8a2b03cc03d80452c7e11a41b0827d07ae0c94095844f070e385c7ca8ed32d56435c1cf82630a29435e1b0844f0f6e145638995468a1b113c03d804508d204ac0798361070e1452192c12b01e601ec227804506c211a41c3912f298e579c19281c303722c4c58796ab004a3814ae94387870e4da2244c0eb1dcd011603d848908de113c107830d01e60dbc022850d0d0e49f447882370a2a19b487e920b2b12435cb55843f08fe239c43e9695100e1d8c3ae96a31f36154caaf96a5a49a3e72b51c46f041e446c191832d086e54dca8483630dae1f440ec569581e61ee406496aea4171224107868700f6011428a866d21fa113c237911b01e6143411b819524fa046c4789409064a06dc6e68cf91b2a371c01287c90cee5a94b518dcb08120e9a28ac0f3025658c4b56450d8912113c03d88252d29011603d848908de113c107911b01e604ac075969d0cda482c28a95890d0e49f4478823724320034022804303b21434b598807074a1d8c3ae83650dae541cb5856b388de113c107911b0f621edc1c595070bb65ac63e895088a1b49f490c8045007a113c237820f223603acad5969d1f2a14341918329065a1fc497182bd2a121c5ca0b4515a41604ac079848924fa5a8c90c84090a29482e09580f301d601ec244846f089e083c88d88252b551436237820f0a1a145421b80e524320d8c00990cd241608cab57cc092cf6344a86bced51da60a8c14c82b1055e3b3c7688edf21ae39f2b56c5931db55aae0648cf8a46f3294620819d1b29122607984892a8648da244c489194a5aac6ca5665994a59946ca56ab81e633e4b32d66527f15aa620393ccad4f10f417154a7a94e0e92a83c77b2a0d0b9e21e82e6ad4b4fe4422c59b108a21eab51c32501e6365467c807b08de1ee46e5868727f221ec4978dc712de03bc8d6823b1b9a065487b56a18f9243d2af4c4092bd15a7e004818aac3b0e84024839ea3f725b4b0e406f867a0ce403791fa81d3004c00480e8ad3b007c00880e4a6d314349b480e4abcf0984af3569b889e1ee4b4cc66b100d47fe8ff91faad2b49f42379695091d58b609580eb2c6258b2b4bc6690ade196c2f25695865a03b2ac4d5892d2912262028488ac7f0d2496750d7932e1b8401690d6ab135624b1f448980f611c4223834909115a56ac48d94ad27068c0ce8cbe8d871b2c36187d8ad2318842d1968f89724552b44d3e310361a0cb40c7250fb10cc64048330acff09241238338aceb1a0c41054238242508ab39c28106750cc619883d6acdb168c310866909721772b27c7db077507360e681c90049586e0398336ac3310c419e55e986c257a28e8c45d2a2d145602180450745143621882cf01ca0e1e021961a80f703cc03d836f0256113cb27961906ae59b476996310a7e19b42868e8f025a00a47828f9b0a2a200c4038fa50eba15747cb86e72a320e1c7bb8257113623e497384b709da16bc31e8f9c870f385c1c382ab086e3e7c40691d08a2b03ccb36807b0256593c1ab8ed32c320e543dc83971eee3cb47d487f11f420b7c60481711a251436079966d00f604acb2783571da658c4336853f089e0dbc15482b51eee3e7c01986e104ae226c47c8515100e3e943ed8fa71f3a14347cc8f9b28a23e5c27792e68a2b04acb2780f306ae01ecb368ed32c620aa47bb836f056a3e7c370803304ae226c47c853f0f721edc397949b1f2e010426485151f3546163349184acdb) (q (ReplayFast.packedGroup 6 0x1a1c23996d124fa08dc0ca8b0d08ae306c0b7955508fd2c3611b8195088604ac23b88e711d221f446088730ac62c341c18c4a961b1da488987a3116b59541079591224a48221c1c16f03d503de221847301ea5b8c0228b13070604bc85990d70ac6372c6e0911305de467407780f52dc6110c85985631b82444c58990d71b9611cc107812b008a1a1c1c18d3f1b2a0d6c09782ef233a263421b82c308b603dca8492490eda373418d88b51b8e20d433b86492639263697f89878036005409140f7808a03d4b718383088642cc2b18dc122265afc3d187bf01ee26143f340f7adc603d422190b30ac6370402283832d7e444c3d1876921ae372c69f8d9506b604bc22d8b11161a1a1c46480f704de55e40b2816902e6472c15882a30fae261c4c688c110ba0dfc09982d7017e030418488370586226c46b8255128639ea8e5c7bf008a5afc3d18d9506b6483c126837f1182472a907c04508e62c4c17796bf0f4655d434387d7131a21749078209057a18bc17e90daa41f01e409a42ef841e446c0de81b725fe10dc17782cb05da47e48ad809b0982013a859c3832dc634fc6ca835b025e116c239804510f62324b5f90b311022174b71920f2dbe3702907d6e301ea34fc1c18d9508860d6c02296bf10fe20f4461888110ba21ec868845b08e61da488987a306fe09343eb95090eda0c6c16195f28faf1efc3f3412fadc634fc6ca845b06b6110c239820f0d0e03d416b8045241e310411b816f081a3cbc70d9225025e0974025803f1daa3de47d596391d210e0eb7180f5162634fc2218473041e446c09594f10ed2444c3d18385037e100c8ce96e71b96435c0bb887f0fae230c494841721f20e0c6e6824d2a561f5421883db24da0c22b73d19d22261da437a8473041e446c3da96db07b60a0c1489208adb72024a8195048faf06fc8ce80ef22261e8c43d888110fe43448a1896d125257f43eb8dcb02ee43e46e687d512c75424b6d83da8faf444c29f83a916260b5c3eb8dc71b9a1ddc33b83190f161e242c0872d0eb649744538962870b444c3d18769088611cc3438c412da249f4b2a823702de06540f5887111820e141269208aa7f03e4112822b2b4a0654337953eadcb12e42ca56e381ea209490256658ece5992356c4490d595b861f283bcaa8b1d7caa256df819604cab6ec88110ba0b046c24391888605bc1c88748adb709b43b68318adb31f5492456a38f3e16ac1b65237988248dc0b78f532d463cbab5fd6d92d7e35c2b6cc3f107ce3652b51d23b2449483eb51920eadaf0da41eb56d586b60dfab69c34304fa11a489556bd819635fab45c4cf20a959961648281066a1b5c3b092e2ac630dac21b562d8da2008c1b655ed8a5e1982a14c3db07b20a0c2189429060d56d612f87bca73b11849ce55358886435ca9a47d7837e19b410786850b4649243eb86610a72468aab7c43f2bd90c961ad83e30649558643e90d6a9e301146b88dc10886032cb458562a3ff0fbc88fc5d90e914426122824705712a063d1880081e705dc0794a7b84ba038c182415988ca447a097c0bf0086085c0c4887b02b255bc46b40f5808a04bc07a8cdf23fe33e41f8847f11ca4304a7880f5008a337c09791ff19f20fc423f88e710fa435c68988e9107a21cc475885d11ca23242388a7f14f61a1c5408ced08aa55840ef95b50f7e1f248848d14ab6b0d6c1de83bb032a018411d80ef026a04cc06080c72af205a441895a78e5e1fa2abcc44304352a0667c83f114fa2a0413e9561037e100c99e823b27da0d9c08d811d0f7e558c8ad809b041218bc3f4872f1a01558667c83f1181208dc0b788d4a74b1d343c451ff889620949e540f5ab6a03d4b5d96652a8655e4ab04f4f89323d3a884c1c1249142ce077919d235a06549d28dcc90831cbc3f240f787720eec0ca87bf0f9254fa07ad1090192011442096d3025e56d413e91091082569c201844501ea116485940f5ab6a04ac1d480c9088a04bc1868a4f14a65b3423f8ed51f0a239c43e91ff1976085c78380f701ea05a40b9882f114209caad3c0c9008a5b4cb689501aaf211fa420d5b5221203242228045194a35c4a8084032c5a371cad38e9f08322102b16c12b1daa569c8ff8f06aa0301146b88c4102de085c440885d2b4e04ca9b9c19f03d54426ada80c92a024dccb5e8045184e49f41fa910890bf217c23f537381924dccb169630ad2b06fcace5373888a216c42e887d115623ac10b847d08fe0ddc9b95631ada25b52884d10908fd50b63ac942caa0356d4095812f019201146b896bd2a023104769816f253e3cb2a80c12b008a35c423480c90d0e5af4b68969524fa54041969508a79f58c47d44421a79e1082b6ac47f221249f2abcd57911cd5b4e64584591d3e3612b68c3f107e63102ad3d5a719495b3e07d9438ad9b0fc4652563181da0cb493e55b5904a56d2af2c16f1e5956d609793b188c6112c9d855aba23656aa9e5c463276104beaf293cb18d2333c07c804519be110c097882519f24574863412fabca333c9e58c6901f258c4095812f06ae56d2b18c04519be110cb188d09215f42bc2b1412f825e112c249874d2d6e448c44656cb87e24f82b11c46d2c455b2623083ff09155b163d387a90d6d5abe0bb87ab070157969e5952912dd4f2eb5d8ccf279633e422b804519be5b140ef96af2bca) (ReplayFast.packedGroup 6 0x10fc39d959907e2550239dc4730d0e10fc22b847d11ca239c464887d0ac60fc439d8da521660d6ca78432587e211f4474883d064a47543f2473b87e210fc22b847d11ce21f42b18b2d2a6a23a441e88e521a22c340df84030eea258a2e3c473041e04bc21f80f72dc603d4022812b0e76349422b85c7222611f447290d129f649f22e3c0451a4a115c563820f08e6446c343843f02561bd43b4847d11ca239c868887d0b8e06fc20189632db6097c99d821c8e7704bc39d96e301ea011409588b48e77083c239911b025e03dcb7180f5131a1f5c54f83f108fe2c3447381bf10fa1cec813d0d71aa91f5e107847322361a1c21f845708fa23948688769222619b43d190fd161a06fc201896310125b6c1f886ef0fad263637a80f4825f5b8c0228d3f1ae2110c0978dc10ac621ec860898d194a117cb2f498dadc604bc0228d7108e6110c6e085631102217406595f0825f5b8c07b80f5025e49b469f8ca501f204ac0228d710dea1da48d68f951e0a100c9068c41002a00241c2c16f03123cb2097c0452dc635c422180f701ea0e146ca835b22261e8c09796bf2042372cadf898ca043110cada498d808a5afc69f91131b2a116c6b8835b0d0e11cc107812b204254243b68f9524fa57744c684370586391c4275021a2261ebc37a87690d0e11cc5878b13101252743ec82fd1cf73e847d187811f3d1f5e813902120490e162398b0f162601146b88d3f0256444c1c287a3037e100c39d8dcb21ae05dc43d887f21a224a44b190f90faa373239dc40322261da437a87b52db650a207bc0f72dc6011439d87d7191634946b896bd1afe03e421f90ae8faf1cec73d96e301ee110c8fd87d70ac6566465a80f9218e4da633d8de28faf55f42218045110221f442e88e708ee0f8cb5a8d331b4a03e4b6f473b9cf65b8c07b80f5008a5afc936957d087e11e447290c10e764da4645473b81ea5b8c07b8e7b24da10fcabe80452d7e11e4473887d11ca444c3d1876921ae1f5c6d68cbd1aaa0c9439d824d058657e23ebc0f72a525b8c07b8e7b01ea444c936843f2afa0114b5f847911ca4304a9f88e710fa23a441e87a30ed252fc11582250cde065410e80bf0fae4924aa286791aad551686095a51b5e0c9439d953d849a54f2a5fc43f008a5b8c07a96bf08f223a441e88e71182444c3d1866d0ed2294452a8c9906b60c941c0824d02ca55143f387c9197e1a0c2d186232492177c0e281bb297d551607a91130f7e5512a9fc0452d7e1034acf526d808a5afc88987a31a7e35c46528d9501f2110c1ad93751b9a49b4a9f8dcb2b6b03cc86b553f8d06117c5878b13008a35c488987a30cda1da437a85a30c465274a9f9249111207140dd88c107020dfc0b2824d0bbe52fe26091f9004a036c184549da2261da440487d12a06468a936cd71246f5afc20692369cf703dcb7180451cf6322c6928d7101f210fc02290c70cf6361273dd6e301ee110c73d91fb2afa11f422188e511ce430443e85632b3254d465a80f92b4a08941158de9032a19bc3ea92490e92312a8fdcd3f194a370407c80cb215d39eeb7180f701ea1bd473d83f1235b5b44b6691130f4634fc07c845f235a372c86b817710f621fc8608929297e08aa8d6cd3f08be03e45878b1322261da409587b52db654fc0928dc7111a3c5c3bb91fa9cf703dc73d84032b3d39ee07a80f71cf611fc474883d22261e8c1d4812b05ae04943eb95291e0e3c5c157829905620a8c73f8f031e223c0402b802d0e1e527413c4efb803a005c08f4e7badc604ac07a80451a7e329462080f902de39ec0c681251df539ee889812b024a3bec2ea8f0e8eeb11cc107911b241e19ac8e5880685db1dd4395878a81ef03d4b718045025603dc6928d71087e39ec17682efad7a35fcb6e856285db35946b8843f1a4a115c239820f0ed2444c3d1847d2d7e239447388e921a221f441e82ed05de087405f95831b1246b4077926d086e0c243cc95b4ab071f243f342efa22634945638473041e0bbc8ce94fb81de263421b926d858653ec18d42ed9ae210fc692845708fa239486896bf222611cc107840d24fa03bcafe898d2bfe10dc1768f789cf701146b8843f1a4a115c5638473041e446c343812b08fa239447390d110fa158c6bf86f50ed2171c0df8403233a258cb6d825f043a02fc18484310596381c09145c7a2261da46b8843f041e309caca967b1b0e55dc2e340f78d0e11cc07a96e3008a110c07b8e7b2a7242cc93696bf2c0211dc1ad88e511ce232443e856329e353c411b5545888611dc474883d2b0953c60ca81c12c0a0ef2936c0f52dc603dc73d90b32a72110c022847d2d7e239447388c910fa435c9368dad06b6494c0ca81c1077a1f246f8526d81ee03d4b718e7b008a083c343866d21fa444c859847305de08da2e3c66d0cc2171c89a50b3808a04ac45a96bf081a585a45ac4730d0e49f4a9c84430ed2444c3d1847d2d7e239c46088b49cf7110c0958b0d037e100c73d8a9f07e211fc473887d21ae5664b738d549cf706fc201844308e6083c88d84571cf642cc2b19535165a0fc4335847711ca23a4868883d12c6472c403920f8ebe1d94a8251cb8f461f5a4b1d19d01de258a892c473041e446caa28804a167115cac14e7b88ae06fc8ce80ef0806110c88987a308fa239447490d1107a0fc43eb8962961b))) (q (ReplayFast.packedGroup 6 0x4b403f4833913e471c4198278a5ab015496a534f8d021a9a371c7b9269d00d637180348967177c9b885e0806b00d4259577b80b200ac0f380849e9f08fc7a7427b847e1e441db86b7114e09eabbcc4ef248949a636f84f524d15dde9f58d8b07ce359a481c90323d55dd603a86090a0245d2259c54509654bde27a92f6aee725ec45157718c4e4472bb7c60926195db638a872105755dae33491e9a3d21792bb4c45908760d6c23b822511c95d9e0b893852cf55d9622b847d08260c6a42ac10b10a95b4623496d0aec70fac84f57618d02119411b4259806e1ba412c556d889a43acab6575f805a020a8f5c71123d55d76993877ead3f196c32885dca13b19a42ee50619ef642741bc9060802b0054b4f575ba8020862bacc44b10015d5e949868caeab0674ba9c45d2db55d46226825b2a614ce62259338a69f0d841fe934eae9f11bc343927d046e06dcab1574d8f125d2e4b6894cae9311ecba3d19f0d255d1639784cf1fb23f2cba1c71909c54b8e3ae92e2ae831d8c3da8806ae7f10ecb55573d904a46a2874c10b21d13cd633c8f34ac0f0614b03560188ba5802a11c4032845547e204951ea9e70b44a7954d18cc65342a55c0372955537622494dcacff00b47bd53a98cce4ea2869d67f21a54d7e226935e861701b41854977836e25da701c6c51c055cde21f9736ac630844b18572f8c125cbab9dc44504395af6b5e90a8ae73536467057378bb20872961c17b25855c3e378970eae6b1404319563f81f258fab99c459297956c607c95b0ae63140431d572f80ea13a2b96c01300120392b95c67528015ca62f085df0f76011c263404d809a1312758d0751d613ade21f91a09d633ac475b8ec6ae4f196c32885e0ae4b111410d5723889e201ab90c7a32c395c7e349971da33e11fab8dc36523f95c662a28edaae2f056c0c55597889a0c0cacb8306a3eb111c8fa5715816e10da928c5a724a11ece1b287b2ae2713d483448a9841e22a2a67c445299d5c3e02384c8a0eb5c3c83a84f121195c46b878eb11d6f13bc75b570f89e613d483252c38b564b0ab86c3e104115c2e8bf84c3230e1bec1d157098dde1bcc1cf56cda186539a026c04d2d9959de2269676ae0f113ca0b8806ae0b19b42b34b0d881206145865703ae062d92b76c2452dd95c0ea6c8b70ae03098402756ffa9b2317206fc0df00495bf61b0846d07a949461b19250a5870d8c96156fb83ae058ab7cc6752def210c11356f588b211f2b79c7bb073d4cce69b856317211ece3d991fc8b9b173499956f1aa1211cc4ca8236aa5b1134a9656ef924e16dab76c247056d5bae43e94d8add3117c69b56e7a0fe42442798eb8a67f113499f56e58dee130ab71c46d0f9e5b5ab6fc181009d5b767868edb025a3a4ab6dc675108608a2862c45921895b46a828820a5530d8495456cd889a011c0259530ad7b4304b0f56b5838218a430a56b391ea49a2aa7d11b2a9e10dab49c06b029d59961f09584a8db096ca36566388aa0eeab2fd479045558fe22f943eac730fac62d42eb8cea11641754b5787d62d5ab16c6710be1585e1f68baeaa47004ca9156158da21b1c3ec5605a4c638da112c45f0449580633c81af045957fea6c95fda216539aafcc6d10d7e1ef2a9fc4732a7d4fde05093f6a86b034c3ac9434a977119ca5d556782de067c22f9566a9771124a5d55f38cd6468c401486f83d621bc43888c910fa0ef4208967aa0431eac81055f1833e559e9dd94bc844b430446488d7044a0c3c1dc43cd879a0c9aaaed5672ab9431eb1690c6ab6b1dfc8cb53bf88ce4efa91fc02f247d56ae1ff840506d947c677d91f10dad55f6a7d8436a9eb55f4a7a5567ad26559aa7dc3cf29f546b6b6891ad1ae10bbe22a82eeab3f002cb31559980160024090557d8036005408f51cfa1fa473a8f8d1f1003e047aaa2c2b9056e029c39a553f841e56aaa9ac40b279954a634193e2a9f70574a5f54f18812098404d82b6a97f1e741b6542987b20654116438788ba0e1aa13c28d07b54ca62219328a84706e4b1f53bf880a4efa99dc19d2d65459e0399166a4db1a14923520d85160f6a8d6c47524190c9621d91ad064947ee21d8380a3ab065449e515787c636aa78acd2507c634ca4c6c359109d258e32b9576916b0b1422088348ecf11841ff848c86e722ac41a837305c51bd622886f481ef0fbcaa0874881eb03dc07a898d116a04ac1a184710ece11440958471059201bc88c876912c51d9e4078f1508a20d0c23882c91c2e10dc4b1866d21fa1d9a4b1c12b2cf122d607b80f508e20b24b718045041e258c8ea88b5008a475423882c90686083c095845122ae10dc3b39678a3ab11c434382372caa0b2410780452da606fca0a8451086e0f0c8ea91fb241b5b441fa8c26a3f70d0c7ca51d5808a35c458996d10ece585a8d6c26d215d455e10782c908e2114421b94d3068654248ab912b0f3a046cb32836d001a039cb0a91188ecf11448898767218f1e64a8350b3a13e509c1df50af86b6115484f942707753c5600e801728452cb6861909e961b18bc853498d81ee03d41a18fa892c7114488d48b5ac5a1f5e22884368eeb09f4201933c81ef03d422880f68e7702e409745c787e211fa177c3e321fd04be334856f2dca15b207bc12f01ee3c52097c12f087e5b8c07a80450b8e1cec1778d248e77) (q (ReplayFast.packedGroup 6 0x10ec5968e36af375ccc861943aa0eb3efc7e584ef1fb12b7e83a8adf033e28babcbc9f705d62772bc8c1af13dd5e2e0cf8f58af1310fc91357838b264252b75c58d2dd55df651b8b0b160611740d79686add7128424f96eb1d7613bcb88c4f31d5d5bae250849f20c6596c84056b5a5ba251c34555ef899e15e2adac4ed0c7a395aa4bc459233e11ea8ded6eb12913f160698ee6969b1a0c25084a5038e525a5a3d0dd1f89135e10784d695632ac4a6c8a5e96271db42bf4ae78d065852563c3f909192a7e36686c70d0e11cc93e90dd046e04643bf979094ab1eac87c4a17a1ae275e9b185ba8e2702fc9d643818e9a15ba01cc71307022c4c21f803913ae5d8c23f847d15ce0fc422b8459158e2a7caf48a548e270e04589843f00721c4c23f89d78a1a239a1c0c6c70d9a275c1f096b5153e57bc5638443007246f45a3840b07fe285c573835b08b60e0445f88c9265e2d3441286832b6946f6011801123792d1e24f84a50f461eac4d08b4693af124407a89d68923209424849d786aa275ab5ac82508c65ad4225848ead6b0d3407a89d6abdf57bcb1dc3550bcd57be1b79782a0cf20948d9403982ca00e48338a1702de2c9456354b786aa101424852b586aa58ea938c3f9256945ae341861ca14f1dfca84508f804600641e492709f8b1b1c3688f3d8fb23a5e2399408967f113c1d04b25893e12943dc89a18cd6179201cd0a7167e2c4c79e81651d2e028410181951f8a2c943148b4d00720fac57381bf14aa116433c899984524304472962480733cf459f8b13214e3a5c0b280a104063f145928629169a18bc5a3859b0256077c4d084a1092a127c7d58e1b1f5a3a4401c80590102212442388f5238e10fc0b5882f211e3ecc4cc949b0cee52dc06292b8a11f2c9428e8fae9f8b0284250849f09da423c1f883eb158e2b9c1b081c7299218ca759cfad1d2213cc7d94e979d663cf474b840322d53a5e1008b251d2e188c2018fc49d2f0dbc35f86d11d2d429e79e86bf0da2429c1008eb306de100c8b58b251f8a188c74bcb470f7a1eac74b4fc595ce1b1c25086d1093e2d343ec87c91d323f1c2788fd29d2f128424f8e971f8a3f428b5cae706de1b1c35f86d10c5218bc5a687d9168e1ef43e487ab1ffd429ebc18b3f16263cf425083f11f5a05dc5a3862f0c462c94b888b4c9f8b13c47e2508f9d223eac2788fac870f0d6c1f387c9070d2cfe22586bf0d8e3cf4b548ac702ee2d1c3178623164a1cd441286d10d8e1cbc5a684a11eca2b9c3ec8b3f0f92133c84750798946127c3b480e122693cf60b28e9d168e3cf40bb8ac69e7b102479e50098d0a5ad279ece57164a05948534eb388122b1a74ec49f094a1ace33585de84b341dc33582590d665df42da8b1f157712847ea978909de3fca505c9ff02e2034c4f0499fa9b2266e48f86928d67008c008818b1e790966011801103163cf483b866d0cce27fc83390790d26252443e94d904b205ac0ba81710b6a266c4f08eb308a257ba12cd0670d26252443e94d90a3e13b4250899f141629dc0b6816702de114455d88010e9a3acc373924511e623dc47d91c712f620ec3d682590d6618dc2f4825b2012518474e5079a0ee199c833866d13fe13b424f869320e625242da924510fa282c47d874929b220ec55d8a7704b2096c7bd5067968e05c450b49ff965205c44ff4eb3893e128483384ed092a147428f869320f63acc4a4870500b224442a385310a6a45aa83bce3f21f93bb69a8914310f539d60b8975a8b634e0c589866d15e619ac5818e5715d61934250849f094a3bb457d85312f1619cc585868b0c26251c4a4894b0f7e21f441e90770b621f8c39480a50a5116c62d888bd082a39e4bcb87f71ce941de3358b0327062c4c3368af31dda2bec339868b12922444298849f0a8e152483c874d0eb202fc3f98a6d20ee1eacbc38aaaaf1719b4579938316262bec298866b1606127c338859b2f161a2c3fb87f3128e252443e88bd082a39d473b8e592f2f15142da821eaf174e0c589866d15e619c434589470cd62c0c2cd8e79117a14c457d4ef7824649f2776d383162619ac581866d15e6004424f801f1382039c06586931df23bb44a487f310fa3bdc2da9666a05b199c25184a52059466e0658ee6824304848cd57818cce5e02898d131295a37ca816c20f20594f4641393d0964f2c9c07d8a40a607193440e49c38b0a16244e1504b88ca4c0a72bc49f2096395cbc49796a05b1a043304ec795e612a45814e579cae5e247f24e579cae412c76384ed093e1ca4277902d093e1654bc590789caf3b1c250849f1cae0acc70b57998e164b2a825c4a10e5e5e24846433188da0cc2816d797028e412c277902caf2f41a42779090a0eb06740d18a4c9d8f127c2508ec72f1241d2bcac6830cc15c462678b3e9d8f127c25084ed0d8e1afcb8887351d8d5e4e7e08fcd09e23a52bc8c6c70da207040575241a482526abc7c46f21995e3607d8a3aaf17128c25286990d3e1982bc4c4ed0d8e1afc39a565b89ea596abbfc5b311791a5ebbf8e250d2e3f8abc3c35104b60c12996c0cb265941f683786a120f91a5e34e869721f95e1643f89290b712cde59b868eaf07275c0228ac6966f19cc3388b36af0319fc87e577f8d4238fcbbf4b1b8ce62c6abbfc6950d3643f2bbec49f1f91515e35c9456a6e3) (ReplayFast.packedGroup 6 0x1a4c4a4895310fa23bc7478f990b0e13b402c812b0242127c7cb8f7708fe38c48ee496787c213b4250849f1d0e2d1c29385870d2625244a9887d11de3a7425089671f313a76090835108fe452a4b3ce9d04b23e1c78289671f453e1e09082590032007c077812908e244ac8a582eb152d3a7609582590942127c7c38e8d1f123e3c017870923b215dc781813f1f052d1e276812b05621474155814f1f163dec74984a12ebe211c44f8f990032007c92b930a96335174573c2b11f3929de3419356879b03bcb294121904a0f34a5d812094bf5774b3549d18d0e2ca2090c121079a112400c801f24fa048c58c904c82430f3412c8019003e04844e84a4788c22d1a4f0c3f9231927461e68a47104a44dc2c9902c936b3e447fd83131e2d26be224912e8da30fe49e643cd948e00e4a9a8a7713c2423c4a4887d0e920f344da89af088a086cb3d8165164a27421e6ca47007254d453b89e1211e252443e874908960964011801927f2297c74e8659104a1a1c3418ae710361b440ea89c907f20d841e692129d3b096459449e193c2268ca028a0494ef29dca9a908f129221f474e89e10e92419c52f4e9d94ee423c4a4887d0cd6111410d81651d3a112ca9a9139148e09644128805232e51c4ad5508f948e2cce3498038965320948cb4a77948e44e4a9a95b514ee2ca4a9a8a472b6a008c008818b0c7a27ec41297a6965344e412c9471211d29de53b8b1f0b0e2ca4a178b32a3e31114b3d4b4787f24b821e1c3c3086d273612c95090d0e2d1a368c6c70d9a1b4435f91f104b212847fe8fd5139a3c62573c25908ce207c573881b88ce206a8ccc20103ee186289cc8251fc52686251849f0ad226842b5508f904a4f5c3269196a0ef118c89c502d803e006409182590942422c84d89cd1e492a5e52094d91439291e12c9198939b15dc5238a9701f22732763d08f046d2c9e05496dc9633119410780230da20b245144abb8232458a558cec715d527262239270902b266c3a4469d82325e3a2e7c8252645096634e85cf04b2199cbc08429100909664e4869d0b9e205412c8039156229b4bc48a1c95631a4c4a4887d093e2a7c83b866d2e323f2455d8a3a953f128c24f914b088a2c9c10e4a0b88b2539a4e4c81504b240b401c84d70cda135c343866b13911a762e7881504b247cc4088809101e2c6434e80390cd619b455889c98d2625244a9887d11de452c50593f929b242ac4e48a9f13fd282e53b843f21560874bb18a0b21ba2992558c0390d26251c4a48953218221f4477914b20ee29dc50e843f21565d8c0bb90a928762994558819507c24b8283bc693129221f4a6c9076a29729b4718d4d915e52c6626b90fd1c622c644118039229629b43ac8af2a29741dcbc48759143941debc48a409633135c251849f2e32159c35080392f5228ec57545cf84b21b3435f89a10ed6135c2e780390e9a270e3b68dfc8b9f47cc36384a10032004424f801f2f024f7c70b944b0b9e1614a398e0916325e344e14a3baf1228ea4d0c6cd0d7e19b43b54815902a209436686c7268a1dfa40ac2590d9a1afc251849f2d3a205433f897f2f024d843b5914b134120568f993b1104a119c36686c7102a207434186370efe102c245c3490915205641282592bf2205436686bf1ff21dac3369076abf34ec4412874d2eb24efcafc53b1a76247cc36686c70b8a0bdc70b49a180320044b4e97a50152268489889c2a7631b34363877f101e4ec2b8cc0110946127c00f85670ade161c07255ab8d0618ea17bc3490efd096617b82591f35528605f814c945356ac21b42f785ee1b343638a2884b30bdc36686c704b228a61a3877e84b30bdc36686c72f3e1b34363877f2ce20bdca508e170d9a1b1cb8c877f08e200e48f98451059210dc1ac851d0a3e008c368825901de0cd409d8301049a54ec15f836d07c2100cbcb974d05d60e44514574d87222aaa12cc6cd0d8e1dfc2388451059210dc16491f30942008c00c86d1094a4c3c1b694d7071210241c58b2503a618dc341861d101209648005719a9420bdc83c858ca9431a5c8f94e5b88ae11f2708c4a3093e158c10e8af3164f02fc89a42f7a3e61a5c22886cd0d8e1dfc17b801f0022039cb8c8e11093e00e42c994a12e9a44641968e5b1e1a49f4593574d8fee3f8ab8cc2c908e2008c3688449068a385c21b95ab091538464e0843f05ee273436686c70efe0b2423884511c22194c333866b086e00e44e890ad1292254c43e88ef21ae5d8c4da8361137138468f98e1129431a242c98e2529423f8a89bc8250de9384634b803885ef14fc16b84a3093e19b43b486f52e0a15bc411880f0b2a43f42768e1d1c2e44dc17b8e109cb73efcb8c8fda9bfb5d343494dfb82ca02fc10c49a189da1b1c35f84a10032127c33690fd0e6a37f472d8dfa8b8b128c24f84a50b8a17344d057ab82e2599abd4c6c70d7e128424f873528e550d62229434af4f05c47a4448b88962094245542f8eb250babd2c4a3093e5a743368568a3e747cc71497a5101e3fbabd2c66d21f9528640790fca3e73f5c25086cd0d8e1dfc9c185932f3a04ac2528fef1012203c7f6861323e6051c7ce51f3893e3f042508fcd1cae1b34363802300323a5402c802f0106211c8e391f3129e3e34a508f5aaf470d2c7d457a188b25892bcfc77f2f3b046493e4b2d87c6))))) (q (q (q (ReplayFast.packedGroup 6 0x22948be884d04ae0fcc04249dd9f9e3f443f08fac939b07ec28894672512156c2a8924c9383010426249b9805a015404249a991de268e1f1909e9343015cbaf499780ae00b44cb975f12860c34095918a933b22d4473494f82865932393c7272e5d1b3621f972b043917160b8821889470b24234849f9c2e10da1e2c431084e0e7206fc01101b2037a12ccf531d22078479741db80221be4a2f4039801a48e200cc0112dc6541a008c49f0946004400c83c5007217143668949129a21f44b681db081e087405f894f1352096454b866d0ade15a43a685870f1a1cbc51d42598b8a00640ed801108aa28bc22b8a2304b25b4a4a7c0190b8a1b340ed840f129221f410e80bf0946127c06593f91482452450e46cd878a2cca0edc5c5003200441e2803903b62934363c6711d6d17161e280390cea00442d8c4591d6d159e33a8eb683b7076c00883eb0b61076e1e2803903b6159c33a868f12a623bc12c801105d603bc22c8b4d15b24ffc0858a0b13722a249cc8a648b63159c1e280390cea1a3c4a988ef08fe00422b3c1db169a0f1401c8019002228bc252c3eb2e3d128622c96da892b19d4348412182ca42aa011c8ef003f10fcbb14019939a076a008c1db0242008c00c85c5092a12843418687161628dc0088acf2c2a07740d78f730c5e5df2008c5c5003e00e409084a10d062c2c3438a3715f60964a6289472182469454896d30b8a007c01c812109421a0c5858011298a252443e8a6d22965cec2c380bf1341128609085c5003e00e400881db15f619cc12c84a10b0e129486e8a370d16251c4a490c110fa46948a596d31521129609085c503b6125412c8acf094a18a431796152a125df2252c1210b6238a487e44a18242171400f80390022076c57d8673092a028c12c84a1093e149429386290c5e1ca45858b030d16251c4a5892f107a536c3f187e9032a1e8c3d583e11556113c2528acf2c2a3cd4a848a36894b0d84b7e8297073d12560908afb0242171400f80390022076c3df84a516161f2456787c504b2542451b8675014613b4095899d03be128424a849f0ace1ca439687df28ba149c317858708062c0c579859b0d1614c44a388bd1bf252d47278e4d005e016442380808acf04843df84a50ace2c2a252c5c503b6128425286830c52184a2b3c1210b8a007c01c81db04b21efca848a370cea128c24f87c9159e11b4410864d0d8e18bc581859b0d1625344b6878b0f1a1ddc3a68a910d9a159c57996d30eb229b2366c1210b8a007c01c80110cea1a2c4a6896d0f161ddc548878d128e161c28e8af30a621d6445e8a6d068e3922363c1210b8a007c01c801103b6028c12c84a1093e14942c38af30d1625344b6878b0f1a1ddc3ac86cd1521007e00f81da8d7f0464a0745c582422bac72b81db0b8a188c341872f0d8e1afc39a849f2f523f0c87e866d1561171609086c70d7e2c2c39a812115d600440ed83c500721cbca628949129a21f44b685c520f20284b7545c5824229b454f874d0f19007e3189382802304844e083c500721a4c4a4887d27f229b40ed89cd146e00443b48e11081e4ffc57d4011824227041e28011003e039c57980cb2d59076e0ed85c48d9b5b4c53644d78f7e536a0edc69303b6135c090894910fa4fe43668a6d13ee1d245558b252d3605943b4966715e51b364a4887d12a623bc26b843f0436059423f8b2513d1076e26b812103b627044d1843f07ea1b344d494970d25135e4a7843f03b627ec4d197890d2627744a484d710fa19b410d856313fd27ee4a789ef87ea5c7a4a7c689004600440c5812103b6007c4fb8b03138205c47068f370c6e1a0c87e866d01ce2bcc0658eca8dab0b241a3833c8d9b19ac26b46b188760fbc23d46978d0a1a72302c67f1031076e0ed85c580720f1634b938283b71b1c0ed86bf0e6a1a241e28e572b6a18ec72b84a1093e51cc34185c4878b04840ed8aeb163627ec21f94cd0d1e2abc4a4887d215659ec0b28b25163d076e0528b19078a1ac430280390242008c008849f1016076c7d58e1921fa19ac3f9818b1f723cbc2da971f1605076e090880b003227a436689f707da2b3c3ea8b0b03b619ac59284d721fa484451b819f1c1d076e01180110c6e062c0ed8e948d9b00e44f4844f10161b5436686c707ea0fac4f787d506c22cdc4a4887d2156059459283a10c6e38a4aea46b196320f142768a050752096425080230032127ca84846d10421a0c0ea92e1141e27a47d58fad1d223d4c7d8894f12ba18dc47f86b10b5e5aca4f4c9e902420fd41f98aaa93d304844f44a0f804600640ea81211d323eec7b081e513d327dc1f889e8940b0f1412c80230032281474c8fbb2a12074c7b08e3103ca283cbc889dc940b09640118019140a54240e94a05963200e41e28b4704b254245028e3115be3d6c7a9851d0fbe3d72718c4a1094a45aa502c12104b212844fb8a0513de0facbcb8fad0aee3eda5a3c3c509da04ac250849f1f963efc7498f591f5e00bc0f292d49633162c9ef496788da207a1e2cb19078a096423995090d0e3b1a302c4ed02560964250849f1ffa3f247ea8e9b0e1200bc8ec8fe30aee3c6409f8fa8878b2c6412c80230032259c93981d303aa0f14302882092cf2c64250849f12ce00e42c58527053e3a1c5a3496796320f84250849f12ce0a6414f82930a4e) (q (ReplayFast.packedGroup 6 0x1dfa251c6cf003a1a549cf43ff8cf2067c7c3407b801e007407286f500f50dee7f685ef1eb504c609883e507c627ca098c9e507d22a9a056c343094502a6125824506f612d43d180a9089e0e7a054c37b107e11b4125824707ae0f541ff86e900f202b4a0a933d0256003c00b80a92b7e2af40ca87bf096a2acc33b813110b22174497894d21ea2adc4ca91090a423e6a4cac7a305661a4c561862b12b102b6123824b07aa06541eb8a25015a03ec55940ad815a089c33c87d5157920fe25a837b07fe04ac0078245003a039441f4955802e007477b483f9d9e0de476a46e9848a091c1bd82bd096a0ffc00b83a9107e3b3c7688ed51cfa1ba41bc802d04ae224c44f925d24d63b6477291911db920fe095800f003a039225ac46d107e0dec1ff812b0d82091c00782490da6092c122801d07520f5c1ea80e51d9e3b447028ed5251e16bc4aa85d50ba23b2c76b8ecd0dd64b34449889b113e23e492e84b51db213b44ca495587fe04ac007801d01ca3b7241fc12b001e00741ff80e51dc50dee095800f003a0ea41ff83fb080603941238ed1048a3b3c360800f00421b4c0c48ecb006e20fc1bd8ee30f7a05dc76982b1055e3b7c73e870700ae09e445088f524d23b5c2e88edc907f091c76882451d9e3b4c15882af1dbe39f4370870700ae53fa287ca5b02de277a245d4ad055e37ca1ffc0c907fd1216862847e87ff122c24283fb07fe296c534843b0a1e20fc50c845912aa1164949483f88da1a1c93e823707922074410832d2e3e3e6c7ce86a114f9143e245848507fe29a423683fb14b610ec095801d14ae115c23b88e5218258cc5348a5708ae4a2450c4485891604ac2878a57090a11ac50c8efb01f23c1a242c50f09163864095911b1f2a0d5c2428fbc8a1f09142458f790066091c7c28e190d921b04369824b07520c3423494c70bb60f5c28788a122fa09548e28fb50dd21ff47dc450fa4ba09d41398fad0e0e049c4ca8fb30a1e3a42245c6c90d821b4c125824507c2032441f899908d2122c53483f114b6113c2ed839f0fe238fa4ccc0c907c2091c12589991432083ca0a846b267a0f5c4ef83f514d24ec436482490da6111c58549998192295c07c812b04423bec704899914d21184537c44b22352666095847525a920fe1f08247049620fc23683d6907f03241f0824704964e5499e8a1903be09149dd8a790cf220fc27680a7056e11b41ea819514de0d245348459133129be50c812b048a295c77d80f91e263c046ff8e7e907f03241f08247272a4eec53c86c9002e29bc274883f1f12133c53a483f87c203249ca824704964cf450c883f01f629d241fc3e1049603241d48247272a4cf400b86c9277613a4a0b94c7032a29bc50c8a790cf21efc113888d111620fc49995b914e9505e50c812b048a295c77d80f91e263c2c780944524b94eee12593d2a72b03244ef83e1001e00841258245272a0fcc52d8447073a5a6c0c553b187e6296a9cac9df07ea29a27d0cfa126d70b7c7bb53619c2e446a96ac3571e094af6b668228a5274304944d51714e949ce1ad96e0a32729948c952718fa23e2a865c09b04ba0ada7a1c7b921953ca613e918c9d073a0c7458f6903ce3ca2741d2711d0607947a1527183c607847565257867a28ec19b5239808a2f32909c0130012039a907c4650d025954bb094b1041e112c4bf88292672123417883c2a1bf06bc1f387c908ba437a8fcd479045147ce1b083fd074147960659736a3bb1a0458d51d988ae57fa776ceed0ac5468e33b918b899e16028b5c40b20ed456e16892e2a297067cb6d423388de04641195149a1864692897c4a91f9143f62318349217d21864308134a1f3383440e50d38b56072c30b50cf8fa21f3436b508f817e441283cd641001a4b42494d0f9125252f2826c59b0d1a4a4c2dd41db85921b541a383372232076c180502d87ea5d9a7e8c67f104e119c40e4fc38e9a5a6a7dbc5e128ca17727d1c1f12aa611ea7c7c0b924f93e2e34188189f0f11647b9d3bb0451275e4eb821a9d8f208c22788029d3b43048d24e878cfe199c40e8e0d103d395e21f83f50bb31764b3d4a1782ee285a726c19f2d0d24a6494888a85ff00b402b948904f10bce17982ff086d392638b879d0dad38c6388946111fa520a048c09d01220092708c0b1008600422b2c7b90aca5a6a706c71d100a1cfc0c94e038c5a4e0a6fcc16f07de550410b49b983c226e25a6c07122e92d1e029802926e12cde2b5826b1ef52cce2399100964b166c33885f2963f19f49504b1b8cca162435441c38372070c06f4b0ba5521f62581c6fb100d2bee3a080b50a79004600890ce95e70044b684aeb80225d3a56fc0112a592b660089706959f0044ae44ab18022553a557c0112be52aae008920e953f0044a4e41cd802207324a0c01112812a5e008950695230044ab14a898022566a536c0112a99176e00885da94cb0044a824a4d8022551a520c01121a528ee008945e878300441e049838022260a51bc0111c0528be0089420944700448ad4a1d8022505a507c01127292816008936a86170044185461b8022186a4ffc01123f127ee00891e493ef00448d1493f802224fa0c9c01103251b5e00886d6804b0044012407f80aa079403f49e98e0e015c01689e904f227dc1f6808493ef1b8495e884893d3015c370802d1142) (ReplayFast.packedGroup 6 0xa747d34899913243147e948999f4e1bc471d8fe1027e4bac2898ee51fda22647fb82551126227c985830d0b2a048c34a800b20012266289813f2305145e7d382b31d3200b4378800900da3d847f6851724b20bec2648f3b1ffe16bc0f081531131438e0f38fed24b23cea869d243218f1f847ff50c5a5b23f82589c0ef162542be37786ed0ffd400626384c91ffb156c2a891da8c6b198497786950c690036006800903b13fe60a983b103c606d2144c6a10a3a18ea0edc46905920cdc144845103b6283c10894ec83b7114423482c91c2e463c0ed4fb587e229e27bcc6831ef13e26234843106d2495a74ec43b1d392cce3438b329e87188c7a145658cd6159255bc45d156d29560bb8a549f0f083cb174f79838e5b62724c24b1c912c7e30f8b1e9e531a1486949e188c22782371c44f0dc53c1e336974095f7156457d47618ec2540a192c3eb06493bee22d90e29def08fc9d04ee1acaa557a768c44b27513b2e12590c6953f2a7c37a4e9d87c642ba743c4712d1138ce22b93f2809b5b9402642ef88760bba70ec3ed265d38261f6957295df1a1cb784ad588a24492543c4092bcd28de3698a3694eb1a0c1e9915b219d29a634190cf1039298634189d38896119c4dbc82521f22ca24d9ce9d128d26c64118e86935711443b4934890a709241258852826304c44de49558492092c2288e1710a7074c21b48438cf647e2245c4ed09e64a747ea43b58066214c8e243738b1618c490042d98cce01ec36786c1104619fc4028b1b0ed5074e23981d31f52091c00b801d08e220440948f05079a0b620e9c48b146601ec00b802106e611b456583b5081227cc0e99628876b2b2c12382450d921b04553840d070e028458382bb0e6a18a47ce4373823e01ea16cc2471f0611c4236880d1046287c5438fa715360ebc1db96bc823f1b2436091091d965bb203dc131091626f408f807b140e114422789b305b2208c4e9830f87e25c7a16cd27d01da574c7d4407b826210fc124824b048a269422c847d11ce0c3c03d8f811dce390471f843708a2113c4d589b305b20b7c7fc83730ffa4002187c131134a208cbc489d2823f04c424589bd087e091c229847108e611b44d88efb136e11f4472830f1046047a187c4531f26390478c830f0626235c7fe83b5102e400a245c44b08ce209471f911a823f204408f448387c60d6c8fd413189160924098848308de092c107843708a202a4095800f003a039421c8843048e38744aa8ed1043a21f4473894908fe11f485683ab15a925560648a6114ea115433991a08d9b0d0c18044838906210c21f89550d9a087443e8949147b42b452149558906210c1248245017e032c06497891c1228f2241c843091609241228a330cea500c5348451090602fc0658aef0611120e24588430cea500c5348691129a21744a4887d128e430410e8219026e103c221816504522a9c0f08ee1081227ca098c843091625540988a8d2c7e28ca098c955108638cc22b884312aa04c42458e3309060924122956f1dee42d451e80bf1c1328642288a2a890704ac77d8249049619d407c95f71c123c1478c8439086e120c1ab4e33af12287a709c6f52a352c3e52891a51675210e098848b008a2b0c58783f108fe23948608e1314a211644214e138262122c587804515860fc423f88eb10ba281c93e845101de445c53e495582562552245c48b0692127a245c467104a122a42cce131c120c4c719448b8896446c09588591df601ec247848b09193c0e21f87869c4303f44b74e1d94d2501457b4a6181922982705c4430ac538161cb840c95c719fc40f49e5ac06578240cc3f507e2279225ac43f1bf10bde39789ea83232b2c22d8a8c82631b3c364867f02622ca417b849e8263382c33f8823096a4e0c364800f00421b4c571845101521f64990862703222064098840d1e5d2b8e705867f104612d49c193df15c6199c36486c1001e1b4c402880328a6512c3de8e050c3e4f92705c67f104612d49c193df02562b8c33386c9001e0924369844f100a514ca258e05085e2c2c31285ff225a1642702c67f002e04ac36786c90492092c21b9361103e44c470e8e050efe51249108e210686522a42cc20f10b12b8e095882300f528ae3b4830889070d444088483023d210ea8b8b3a823f091c00b801d08e22034236811f1456210c5878a9b15c6274c4da80f907d601147058f0315860edcbb448438cea3c1c33a9789151a210c4ef4aef8ed22bba515ca3314a212945154f079e0e26f2789c3eb2e393c1e4db8f0187d65c743484ef7887e3b8e441847c83ef07dc10086169dc3092c122844d07393b7e1f083d69db3166c50b4ed78eee4c7276ac7bf1d9f0fec7944ecd8d0208da765c0a50e6939f6007801d01ca26dca8e8a609be73e84770936b1da529be22a845714de26545434abd8cea469a503c20f140d2ade0d7968c8bb310fc2ec4aa38cea29e69a6847a94df116422a8a2a932b091c124846f132926463f3899108fd281e239911a903329bc40c8a0694df05c40b78ab694b703246fc4a578c1618ea4f5c47b13221fa2098c13115462b2c1f789ea93bf19d4ad8449f88ce127a4ccc58b2445127e124824b0896127a4cac119066d21662328a6e903305dc4f244b58d9e1b2440e84b5103120fe05096ec8dd303ec099452188aa115c54344b588e2))) (q (ReplayFast.packedGroup 6 0x2cecaab8ac307de37e40b7847f11da24acbce8a070d9e1b24122877f075603b43bb87f91e960b7c79f4487af3a01ea057c37500f602bc1a5843f06e211f447288ed218224ac1d58b0f215a5e2452143ab953642b454a437580f60084369867f1046199c9ef9383264a38fc31385ad094502be03d86cf0d921b4c929979d1d2e06fc3bf80ae86e3115c22c8a1e8657113495442db922225a43c442a588e22b8a12ac46f0fad094612f968483ff19b440341fd8c4a48ba0abc265159d051e3f687ca821b054c02d882a81d3016c055810c806b03a47f881571f8e00d427a8e9904aa07fc7dd803509da055c7e380e91fe23f842778fd304a213d474c806b1fda3e9c8b481471f2207f479d91b71126227c965832a83ff03a47f881571f8e00d427a85551d3100d67f08fa705b63a640748ff1006a0eac47988fb113e20ec80181ff06e23eea0ffc2db1d320dd47e9805902ae3f1c0178035010a077c0748ff10e0a0eac47991c728c217a40ff8529054a161431b977b0fc23cec2ea8ffe875703a47f882db1d32055c7e3802f293614fc152c2db1d320dd47e9805902ae3f1c0178035010604ac07481ff0a520a942c9403581d23fc41ba8fd30e0a055c16d81ff0a523e9c7e38e99005e38f4424884711ea471c934949b0622518429f85310b3619dc46c900312da1a842c9813f028a3c5c7729281006a1e221bac1ff0a0e3fb21b8c2a30532121c7bf89971f210c46382948685b707fc7f0851f1fd909460748ff10e0e22620ffcfe11fda07fc74c825101d23fc40ab8fc7005e23d4a4d853f2882400a128cfed1092055c7e381ff1d3200bc801825103be021402b805500b23e447b087271fa5094642481571f8e07fc74c802f01d23fc439582db1fa63f84350863b0c123d8402a825101050b6e47f81ff1d3251842f4863b0d423f82152c6a1200507fe7d381ff05363e420ffc1ff04ab3dfc1528fa683ff03a47f88fa703fe3f4c12a88a1055e3eec7f69275065509560ab8fc7007603a47f886df11ea45f4a4d94af1286095c29f85af05ae1d641b787ab1fee4e9c7ff41ff9f4e055c7e3803b01d23fc436f82af1f7607fc47f890522fa229c12b83e724b907fe7d381ff028e3f820ffd1eb0bd203a47f88fa702ae3f1c7f682af1f7600ec0ff88a111ea526c29f85911fc107fe0748ff124ba49d41d48f6103f241e2074c1ff01d23eec1588fa681d303a487c423f80da1abca7a40e9a18a3e4402b81571f8e00bc71e86eb04aa13a4424884711ea45f444f91c725ce52bca51825725ca0dc41ba8fe101d24b647e9930b24ba47ac8f782c50756166c33b853111bd03a67ff86ef05ae055c7e392e70a7e52bc8e3889f218a3e447d386eb047e125c71e8f170ab602247fb803505b61d4c772814501d245e47e98711261647ac41683110b3623843c9455b9f223fec4da92da89d343147c8805702ae3f1c12a923f1e7600bc0418fed02563f840ab8fc70dd61474274825725ca0dbc7ff90db0baa504a274c89b11f24aec973425582ae3f1c01784ed09e23f4c7f68fe10e3248f47b090db1ffe4b9444d884d200601fc3508251825616520ffce9905663e9a0abc03702ae3fc492c8fec82af3f840ab85111fd9055e01b91271ffe1f8401b81571efe1bfc2e98fec82af3eec0ab8f9105323e9a0abcfbb1fda3e9c1578e9900ae1c1c2748037009638ec0ff85d3230e4e347fb8fe104a2157c2a8855b02b6055c77286351ec209546ff8fd31066224a274c0371c763e9c1578e9909e63fb47e98fe103fe174c128918702b615442ad863484a3012c2e9818a806f13a47dd82511fe2431c2e580371fa613a47dd8fed04a23fc479d92430ba23a6437f84f32ef622547bf45cb92ae3fb201bc4e91f763fb41288ff10a0200dc7bf86ff0ba2431a195d76f1ec100de7f684e91f7609447f8803721a63a6201bc32b09d23eec1288ff10b963e4401b89e88b973fb42809168865713a47dd8fed1f4e09447f88f3b0e0a1c1c3818fd31f223fec280829125e601dc14d832b1efe3d842f48e99229a46dc02a81e102a60ea443444e99f4e09447f891091f4e438c79d91171efe13a42aa8e9900ae172c0058009008e3b944dc8fff2956224c44d889f109a09dc4d0928b061a04ac0918f169373172c0238ee5222e3dfc27485551d323fb479d8e3b200226e47f089cd1ec14006424917d04aa3fdc3f890028b97445c7bf84e90aaa3a647f685cb1ffe1bec2e884c912af14447f045cb9e763fb4a55889b109a26840958fe10a224b248014555855e3e9a274d1171efe3e9c01b82af1d3100de27682511fe209b47f68fa700ae13cc7e98fe1006e002c004804728923b942748893113e09dc18692d7136913a67f68f3b295609547ff94691fed00de7f68fa71c76516c7fb803705ae0b7c77289570abe051435c92fb01d215542e592ef09d100dea2d8ff704a23fc479d80371fda38ec4a18893113e09dc18690010f023fea800c71f0efe138c35d86032001445e1518fa6a2131c1c871c2991f2122668b48f908d5f048c11797148a2f0cd4a4a42519f4e3cec28b8fe125d60ac47728fbb00620acc74c90e3054e0a747bf83771f223c5c02992eb1dca4dc4424884722fa227c128825704aa0b5c3578ff704ee518c4da45179132145c87c4899913243e67bf82a71f4d226644c8f91218b) (q (ReplayFast.packedGroup 6 0x115c22c8a20938f1efc2f848df91be4bf2498c93113b526e626196e50df61ffa4d1c54f13e626d458e861f16410e6e1cd9383137227cc4da882308b25b0c4d1867b138e2afc8d98b40938f187c59849b987364e0c4dc867b0cf2280c3138b349373208c4d1c39b087e116424e849b1c82218cae0490d8e5e13da245c82327be03b492d871d0b225d7439f848a89f3238c4b8448b81da1d14365847324a6496c340820f0cce4e0ca1287ff2202182c2e185ac873710fc24b849b0736108c2298667104620144dc847c873719fc2a784970932126c41186c10736207c228844f1346243448b854901a6286c53884f909ee595424549a3887e23bc44294d914c6268c52e439b88da4e0c3608249089e0e6c5138a1b07e25504a6c439b8cfe11b4411881f103a1c7424c93df046e0e6c7ea45039c3e388c2818e2e9373239c3a689b8885f10bc21486c0935b11444d3c4710d81153e58c854e926327cc524454f92624f7c2c289a71396271c24b84990936199c4118ad501da26b43b680d30eb2153c48791432b7e15f24d3c667139a24c49ef8585092e12644de882315aa29cc07580c91de213fc7774931a7be161449889a7147e26f44e64a0583a21f549364a0185620abc29649f78f56285a4f9c497093a05c4bc2967c93d30d841fe93d2939b27343558131092e1274312862b0c622c2458089f502e216e44968879110a3824b3d8acd087226924f1d3632cf52766414844b0cce1194bb08681091a1a9c0fd8625241d274e31586a6939b1614498867f092e126424d8667104604c45788af9146a11cc0768ad50eda29ac3ac8547121e450ca7b857c937b125c24d932d2bc1003e1a3800e926324c49c149b99222151a4dac6792e66222c4998994936319948b24997814608124c1c0a3041124c6312862b0c62265c5068a09156e27b433c849d093226c42f88983126126c63df88232451265e24b849d1362249c4cb89b4936f114ca5e49b58c4a18ac4d88927136a19e44ca893911225ccc0988b00936b26845a049b18c5618944d8867b0cf22cd24d8c931132a2d044d0892d110a04c4b3e8b08934b11b436049a1892e12744cbc1710b71265624e8499033e17ca4c1c49d0cce249c24b85b70f461eac76389e692d31a149ab4957888e479a17fc3b705fd25562388425084e0f7c4a8c8090681250607e84570ce6468485684132766251a49fc4a3047523e61b08b3e91eb03ecb7b48e18e92590c93948df89361274431489988d24f9a44ac43b02de583a434c3eb07da0f9c60f48539f563ecc2778fac907f199c403483b86864c3a419c6670aba20143ff8423089e1bec82193068abb1574b724819889a0d8c0ab82d9060102a601d80a885bb106416e8ee28e4f119c225866d0e4d1e4ea84846d2cea00e23a9d2391aed076e23883472255003e00781da8e4f003c4db4711801e274a383c00f14c11c0e0078a688dbf003c53a46d7801e3842369c00f2325024600780908387003c0e146cf801e433a364c00f1c191b0600789b081bf003c06f4019801e0062008c00f00211abe0078af28c6b003c575461b801e2b622e9c00f239d172e0078aae8ab7003c5554555801e2a7a0e6c00f0399148600789408a1f003c54b44a3801e2a4224fc00f14c9121e0078982870b003ca374375801e28ba1b8c00f14450c2e0078a1c85b3003c5074249801e2812123c00f06150916007861a83a7003c4a84193801e27da098c00f127d047e0078192815f003c36b4025801e0092054d4af0dd64afa03dc06124bd00869378802802f161c0a8400f802e127c05480af00f6005c70b800f023e2062007c0171f52385c4aa800f0042091409881891e5a143c0e98fa12e6d074e00b87f910a504c600b8e17023f113c42940a980f604c400b89551c2e047c0e9911b089e02a4206419190463ea203dc37500f504a62c493de80f701ec0948a3303220f84201840915962a9c1ad838720422c1c57f8623002e3e720c8c017107e04c2094c07b015e005c36486c1048e0914aa283e10252294421f8017048e092423d88e521822c3c59d8a9b0cf608ac077936c82530f8421f847b11da24ac5518a3c80f7005c36486c1048e0914aa28403081201ec3438473002e265436786c90da6047c3bf840d1e7a2082057c0af002e04a40c8845514de39f20c8c017093e0644565845d090e28ca0c8c521032104a609480a9802e127c05489bd001e008408f840307f627cc1c28aa68253005c054800f0042116409489a5023e100c1fd89d903125794512412988ae005c0078021140e1a1c86e848713c6113c0c495e5150502be00b8954803b113c3de401780f60d540578af700f61b3c3648017146649f4bce813f0efe2a343bb8fdc802f0b6411080af15ee1b3c3648017003a1dfc546812921a902be16c80ae8497042c17540af815e092c251807b06e215542ad83511431156eba394e68aab02bc1259789094513a68d390c32145128e03d8b3b14a20b6454d885506a229f216cc34b00f5092e03d86cf0d92092c1a5877e8497487c03d835105b102be057807b0d9e1b2450384a304965d7490f44a3940e113c2518a0101ee2aca251ca07089e10e433984870946468407b84571505128e4f183ab88ae4682125ca07089e02bc0078021031211cc124824b041e1f5c21c807b0d9e1b2436086d31426) (ReplayFast.packedGroup 6 0xe6c4128b11087e29bc341873f0ef62cf454e84571312239447390c1124e4694529820f102e210c3fd844f284a2b142d18b450f5616f2421c39b100e19ac2cf48178736121c4128b11167a1dec54e843f14de262447290c1234a294c107845710221a0c3f994250b46167e5a285d928122852243c39b02821a0c40e84671622496c5298471153a2cf4537867b021612120a0c39b0faa2b943df8141032a121c562868315562d144fe82ef1621121e0a0860b0c1e1a0c1cd844f090e167c5a2866b2d361b24a158a970d9e294c3a0820f0cc1121e1cd844f0f9a1f44341843f088a2c4453f870708ce20943299669090e2b7c400967701ea0d4c4ea459f8736113c0a086110c161f5457287d1102e167c367830b153620040ff882516562c4453784552e6e427ca6780bf11ce29fc43e95eb154d167e0a0819507361f5457286830b3e2ca45888a6f08aa210c52981c10bb22852421c4550736210a2cfc92d124605041cd84970932126c3b688090e7e200459e87a30b3e15e450a867b1559205e1cd844f028206543ea8ae50f7e23bc4688a9f155e205c40486c90ef61d1c07a8653153a10dc4ea845b06b20ef41f583ed16224c8c50a4aaf87361f5457286831652007c5884aad8382294a54fc8d1110a23bc1cd844f0282184430581950faa2b943e887bf0d9e0c2c54d880103fe20244128b2b162229bc22a89892bc20efc9f08a9d13aa09b40ed8a7e9537125c24c86f720c905061cd87d515ca1f4424b849b15362d1454f880902821b3c5558ac5089e59a418586c914fe200433684450e9a2cac069854d2572245a555c44306b61eac1f38177271216f20a0c80907362d145728141158a05161ad83e7204105061cd80f513aa1dec54e87470e7e205c24b849b089e1b2440084930ca62cac21b9485028229fc22280d30eb21524a7093ae82830e3c1c5839b061259dc0a081451d06080c50a4a9f87362a6c5a287d515ca1a0c5948b11087e29bc22a8a9f0ca219b4595801f2e6e533c47380bf14fe21f486b821b158a059455382cd0ebe1d2a553c4510fa21b3c185876504ce54c254fc39b0d062ca45888a6f15362d143ea8ae50fa22a7c36784550736007c473887d21ae2b1430d87630eca2a9a54fc4550736007c473887d21ae2b142278a9f0f46201c3af875d154f29fca678b2a953f125c24e96ef11cd2a6e1cd87d515ca1a0c4fe8b1108aa29bc33585a30fa2494c5298a970d9220242148451284a29fc0c986cf299e1ffc3b18b2a952f0e6c34187bf0faa2b944fe8b1114de2a5c4ea843f2876239486084550cd62cf433d91a5234e08ac54e8a1501de11c47a19399158a29fc74e94cf04da2cac1a086df084e3c1a54bc43f28762394860839b23a22cf2534d5090b461a1c8ce8a690c2d2a5622b956e8b7b125c24e81770b792a460b783f321f52a3e04d9423011e0092546c58724152a0e3428375047529f68d28b3c94eb168c25c968f0a4a060c0be84e1004a037c29d91aa94e710ecbb146c990121b22522c673148929863388a609087210c59e4a718c4224345914a6f87360f841f583f107ea2b945628f2b1429279e1f883f513cd29ae34185a308e60dd4a84823b24da29a630e862125e129963398af88b7f11cc3ea85be94c7127424d8675256129863398b3494bb1a0c39349098d2624244a54a518ce615ea521c911239128fe08a81110049281e24e8499140d28f633b8b3c947310049e64a338a42494a49ac671092e12743458935144625243ee96ee945f0454a034a23893a126c3478a23128e105445e4a25892e127424d8e632561288e24e849b14f2106c95849fd8cd61c424e3c6870e4d26561f093cc92d701144ea4935893a1264b1691412989153e0ca9252873704c41cd8af9073624d451a882312d62c242a7810b151e11c415293070eda1efc4fe454f92d60e6c5848935146a19e4411854f15d2127424c849b0af645c448e8acd1266271c9144935873624d44b58b090932126c929927d032a03bca598af8926b0e6c0988af9073604c44b58b09093a126424d8677132a27d449a8a3524a649f40ca80ef28192656098839b1c062c0249ac96b073604c458486790a9e2ba44ca8935121624324fec49d0932126c33b8579281617c246fc49d0932237a4b5c13112d527e641486a892d70e6c4b58af88abb1574a3387fe92d70e6c4b58a352706153c5748473143a494c305925b0e5e27e24b5c39b2706189c4fa854f15d219f433d84990936243448390c12286469c2bc8acd0eda588a281c66710521a9a272c4970932140a1cdc96b07361394bd0801f08fe28fc56983f5268e27f2272c4e50e5e125c24c88eb121613da510c2fd0e6927e633f849709321a8483189f92101287693e92f115dd27e617e91cc92d7139439784970932208c27b890912d6268e3c5878d0eda1d3490f849289cb1394473854f1346530c4fc49a38a9e19fc27288e7003e2b4486e8a391416092453844e58a9e0e6c58a89a314721a0450e849924a64f7c41184e51fa9268e493854f1442268c4fc86270c5a2c8458e8ab714aa2b44556844f134928862a7839b162a287e33f8a1d8cca4de2486c4970932243250dc371004a13042ef4a198b9a1ffa50bc0e114271da4bc34a0f8f72444a506c87b2cf9282633c8a07835e38dc8c485f2939b185439192329397)))) (q (q (ReplayFast.packedGroup 6 0x59424b849909ca387c71185d10c0e38e43ed8036800b1a0c002412d8d06168c33587ff100a1ed4002c42308521c0ca12881e800705040028003082a298a002c1410836298a001c487028219d41cd84970932298c347943f2db6252443e821d043638ac70f8e230c06181c28085fd0c7a17a471e81471c36126471180050006077c0fb8df5025a1ad40da83b722d2385235ac86b1096511a0a3c0030d6a0ec47fc886d028d121e0a08675092e12744218a630d1e10544a4895310fa249c477821b02ca21e4483890d090e2c245a08a232ec616dc1f08add0f4623e2486c14114c6105433a868f129221f410d816508365b6c0ca895311de249c4a3892f093a1264503962d0f7e24345808adb14465aac23683e125c22ae2486c141092e127449a859f0b6e2b3455487a3089e47ca483c1410cea210c531882511a305041cd8499144a39bcb9a8e7890f321e40a048438282210c43cca630736125c24c8e2b1c3e5cc47114843828219d44218879161210fc22c8a7907d60fc456e86e3157d21e642181410cea281c531841b082a21e48d08acc90f3210c0a0867514c6106c20a869312a623bc4a4887d0436059424c849d128e24bcb1696db032a50fc4a6890b0dc621e4b5588d1137e03ec57c48d188061efc1ed88d111bf18bc4c148d1892e1264574807709ee1f7c7274879882a106c0a091a11551210e0a08a630b7b19ac24b88250bf6398c2e88e788a2f19ac0c987fe89d7454c27580712339121e5a0859f157d05061cd8517162220942338487168a05045a58497093a167c562804513aa4f5450a81710b722494496892f110a210c8f88ae514fe0d4c4e445178736121c5a281411696125c24e843f0a2e294c22c89b5156e2854572846d0b3e2b14227836107fa16f443d8925043616dc0b287a323e516f633c849d093243044978229262217c22cfc49d13ed145e1cd8487168a05045a589f3142a10fc24b849d09322cf433b858310f6249486b821b0b6e2b140b287a3089e47cc57287c924a600d446f84eb1c45121e28b839b0cd61e8c2fd8b110b3e121c52985bd15ca1a1c239839b02822d2c24e849924a6433486e8195142a21e449c8a3d0be521e621f839b11de21e423d81eb08ae05bc54e8ac5023225aa2dec39b0cd6145c3d185fb1622167c2de8b3c90871f2424e8499034617da243c39b0cd6145c3d185fb1622167c0a08b4b08b2121c2a68ae4890f0e6c0a08b4b0cd6145c3d185fb162226d450a84870dc62b12243c39b090e2cf240bc9551e0d121e1cd866b0a2e1e8c2fd8b110b3e110c243819508da11640a08b4b0cf211ec47288e7218221f48d2951704562a744ea80ef001e29fca6c8b2b0e2209f44aa88071e0e1d7424f91030ff70f7c1b4850e8e2319ac40187ff084a1d8c3ae849f0da647f42874487873605045a58459090d17ee22593c88a2f0e6c33581411696127424c8b3d0cee145c588844b0e22209434391b314a62b142fd8ae51eca28540cf816f07e617cca9081ea8bf7127424c87c9035e44fc86f451787362cf42cf851715ca16f622a839b02822d2c3e4854d14a64284472839b02822d2c33b849d093224bc2a785fa8a2f0e6c59e859f0b7a28540a08b4b0cee145c860858314a611648d2822b2a2e2a7407789d5001e29fc22c843f073650eca6788eb11d22cac485883d121a1fac59187290c5e028c25c85870a59145e1cd8b3d0b3e145c2de8a15087e125c4728907130a262448687eb153a2c8c394862f080609f40539053057a0afc1a1826a8b7b0e6c0a08b4b136a294cb0f85838cee127424c849b228624bc2f98195233a17c407787bf2a16160a28bc46d0736167c21f814116962cf433b969b0dc60d8450a89b514a6145c49c892f11de26144c487e71daa2a7228bc46d093a12642f885f30f7e0654a8483df0a2e46722cfc39b07e20fac1fa8ac515ca1b8c50a454d887e06bc243c67923f10b6e23687cf104105061cd86830282121c4128b1114de10fc16d950907a6294c54e898911ca430453e42db87360b6c3d1859f0f6a1edc2a6459f85b6167c3d187fb0736121c4128b11087e29bc0a086830a1e02bc54e871f1312239c4758927121616f45a285a314e2184a2dec497093a16da2cfc7a307361ebc3d8854d968a2b142de892d110a435a16dc76d0736121c4128b11087e29bc0a0881705b6167c2d48a9b0f422b141b48ae515562d14468909e85b70e6c54b8a53102e121c408876d104a2c445378a9f153a0b6c0ff8843165611544de8ae51576275216dc39b092e126c3a687650ec629fc59580d305b6153254fc43f0736115c4c4884311ce1d343b28763115629fc59580d3275d167e1cd8a9714a6205c24388110eda2094588843f14de143c54e8457131223442cf4a97902e1db41cd8487104a2c4421f8a6f02821164a1d88e511ce430443e88d1168a435cb9b8ac5017e2a6c54b8a7f299e2cac0ff87630a1e2a7a54bc39b008a275454b8a9f94fa2a7254dc5a92ab12a5e1a391191c2e1d9454448d191d625b433593a5100d205e3b6839b090e209458884990936114453f881714a6282c4729143167a19ec2bc48178736113c5628487104a2c445378141102e2d14534819503a207045728a1508aa1ac40b79554902f0e6c24388251622113c5628425155603dc5728a15080654aa3fdc4871022) (q (ReplayFast.packedGroup 6 0xc08640e9800603a213dc00304f520c60018830945b000cb624a2780065632512c0031ded288e00194b4800f000c0034839800620e2415c0031055236e00188da8d6f000c35b482d800620b241bc003106d20be001882e942b116422b8c78940f19ec77649f593ea34f2501cca313eb46946e249f38952279a4f6c0f901f6353a4f3cfc90d423f024edc8191b8927564a08c4c9397115469849c9999a250468649bf9a9225046f049bda9ae595ca9d49418eee25024dad5af21e207624d0c00d156126163398c4c930712e431d972692d754dc5854345868a10148fa493991ca4304a8b8dee926b0fa4a9349318ce632e2496c455192d243631b8f9c92131d246b1490784fa0cc4077958691a311cc107844b13a22094a218333249e496a40cc67b045d0b7622886c0845f1ddc08591a522de4d42036c2dd16ee01b45e28473045e20622f1c4a70bc521e632188d72a7a0dfa436d5ff0eb2034ca6c84192b420b9a24cc44f0e9a1fc424c46b591ce007a036c06d05ba2ddc2fe86b4908718dc7f7481980da1ad65f0867317b101b616e8b7700da2f842fe8bc508e608be11786c116c2113c07b8baa8c071d3428b45fd8d0211942258829241e297c28145bd85925b4c987876d01de4d422c1c15d0b05126e1fa8a7880db0b745bb820f093620945e2843f17b242b44a988ef003e2ee42de8b8907562e6c8788bab299a01b45b045bd85ba2ddca73847f08ae0fd41f88b9b16c257a45d5458380e6076224dc2dd16ee083c24d847301da2b5492d866b17ba1a444a4887d21ae2eacb348a8909cb1c74a47956d06c21b0a24dcb890936125c5e9449b85ba2ddc24d8bc52a7e10942278bab01ee2d84272845708aa2e6c3ba8bb889cb126c5e28b89093b11148d0449b85ba2ddc4e3849d17110b7616e8583178a126c41185b117c1126e2c18bc5087e116424d84510b7a269c5cd847d09ca23922dec49b0dea543a2c1c49b104a160c0988be10d2213944a34583a6b22e6a280c267073d139686091a517b1126e24d8bc508b22e24a7388e711d621f44b684e517365e245f08823134e0a94227876d0ef61df45d590d717ba13ae9d2851689cb2e2442a8bd889372e24098882517c22f6442a90ad1736252443e84e517561d2424d8b6089cb209422591b317ba47c48b58b608957049478c449d97a603ac7e2449b889645aa24cc3a5049a5a9a24bd1bd0d210b7633d8bd884631cbc852422f82622f14036c68721ba2ee493e925307d608c4117806d17b2007c476892b215a0b745f0406d836e06fc0ca80ef023228fc0368d4f2aea11541f5801f2e6e239405f90d11192125c68682c506361db4a8487bf127a0ef46c18359089e2a1a24bd0d108aa114424b87bf2a121db418d82c306a2456224bc8c9127a360c1a894f0883b1c74942406d87d608c4117806d05bb4e0c41195dd1f7901b6117806d0222046478990ad003e239c43e88e5119210fc10d816511d625b4868845501de355c16e8df121ae3624227820f0eee0c6c16182c5086e34541a8881885bb11541f581b7037e08bc077820f1df61ddc18d82dd0fea0b0c3dc930085bb08bc1f5866b1df611540db81bf032a03bc10782dd083a3ee47fa8fa503f61fe417885e1086e1694204836c883b1ddc18d8785083a12aa16ec74d100e114468a877705ba0c6a1b9c66727be0dcc2c4848a890f208c92d439b897a50420a3c66901be130490b41418e4613aa01bc6cf14d5000e0a08037087e000c33984870bfa167c56b4003800600dc1cd81410d1e288c4a483e107ea0fac4f3887d13da048447c4003800611cc0a08497093a126424d940924a6121c9588e2b1c3e5dd47114037806e05045328141093a126c95884e50282127424d92b10d1e251c4978037028e2ba424b84990a0239a472985111cc9140601b814715d2125c2808e5909fe39c2280c0370282125c24e84990a02142c72e87db2c5a39843038b0889cb0e6c01b8497093239dc7368e5f0a02051c574439b800611cc01b8141092e12743d1839b0d1e251c4a489270b6e139457c8b010b061ee45848aa9299a50244fa44e589ca0e6e01b81410ce62be40a086730ce2000c239839b0b7a050433986b50c06121a35ac4551662280c3dc96c31569180e56b85fda82a000a2dec1410ce627cc50184871d2e000a2cfc693233e5d8a272c43f0282127424d92b108364682243ca6102810e6ea048b348007000c243839b1495121e0018037146a10fc0a0849d0932126c33894c52562288c4a3895308360f8449788ef0be658b40ca87bf076228b423692e12d56289a1cdc00302820e6c2438a450d1d121e0018037146a10fc4a4895310fa23bc00f8a2d08da3de43ea89db07ea1d2423d8a271d9e272a1cdc003006e28d40a08497093a2924498859f144e113c349894912a621f449388ef215616dc00f81650f4647cc5164037800600dc233839b104a121c34189fd1492167c9ea8a26890f000c1cd88250282127424d8a4b0ce24ac42de88d0873700dc0fbd253279a20940fd8fee828f050424b84990e5e242427b40378282127424d80370b7a27f433792b0806f05040a38673006e280a0a3c82502820e6c24e849909364ac45128e791cde140431e4037828219cc3498949124e268459840038282298c71584870006050453184150cea1a3c4a4887d0436) (ReplayFast.packedGroup 6 0x1f5a56ec42d2caa27fa56dc6290b2d2b660dd8024959b27fc21b4aaf956a327a54fd319248d27b651e815d26b22a7c3448a3d0dea164c4f64a9f947a496c076871d02ba1194107844b153e564ca21937b22f61e748dd9758953f28f43448ad50cd618dc37a8a3d0d125e0a538c3c526ba0e8a532c25b220a0c143f89564947b20940ae49ed80da27b40928f2493ab09f420196d6925b208c37a46cb87e24fe4810887d082e4fd211cc5172cba23aa0aec06d125a1b2c11c815d10461bd453289a7089e275447288e7218221f49fc8c6708b228f24eac47f2f422752532c06d024a27b478d4a498cf62aba51eca3d18cd281e1fa95412cf91b2e0ae86cb125a08e4411953f089e5344503925b01da1c743b6866715aa11fc52488eb0ef625b42754a4982ba1c74340820f0cce0d5ca479267284a1ffc2e1904e8d97057411c88232a7e113c33380ed24b64f3c38e948f24ce1b2c35d87bd0ffd28563d587ea925b08e40ae806d10461bd467b8dc5125a328c07d896e925b208ca9f844f1ade24b461f934729a2364c0a28dc8925b208ca9f844f1ade11cc37a8cf7088a032433f816f07e6085c440887f10ba21cc09980ef11aa08ea41dc417204108e641d806d02ba08e46f0843f125a312424590ed1965122e4118667269e18c4245492d887e0574411806d07ea11fc47388e910fa21ccb3d8de5236635f40b7962b1ba618ac9c1423982ba208c33f883b00da24b44d393e308a21db4af089e5110203bc4b68239155a2a7a503c3f507e230924edc0fb0909272ea1a8c06925b24b441d8a152ade01b2496c15d0cce2b541ab8a64907705740368dbf107624b46518dc501f619fc41189a727c610e43b68a06925b20ec0368dbf125a05722c1c583066d24b606586671046269c56a843919ee3714a168562907734f441d8dbf13b6328a41dcd3d1b7e0574333882315aa50d467b45b381d62924773415d8b6601b40ae883b1a2a37340228d8911bb0fc4a80483b9b9a01146c483f108fe239c43e95e121ae37a46f88769222620ec4df8d56907701146c483f108fe239c43e95e11bd2444c3d181df1bde115c1f8847f11d625b442e88e711822394868843b01fa1ddc85282c10f1204d418d872f1bfe4eda2d9c8dd02ba01b42d9883b2f1224b45388acc925b1a4c4a4895310fa23bc9fc847f003e33ac1f895e919b920ee03685b311ba05742289789139620ec6598769197242b44a4887d15a120ee164956f13ca20ec49649cb887e0b24228806d13961da4568887d11ce252423f847d215a11546d483f11152360a568d68314a702fca7449cb939642b46f0956f13ca1154077940f1b51272e4a4895310fa23bcaf0847f07e20fac6be88a91b4527263b49113137f53cc49cd4d3032516ce036893911ba05742288b0500da077c6e290ad128e25244a690c110fa244442e85b31b7e1da44df8ca301f6545c8e886e92cc25be420780c1018e049c10d8153036926fea7480bf01b6038c09985212b3916ce33980cb0ac6382cb3393ad235e14c420a8d6f0e9a22f4b4d85b31b91237646e806d137e272485b8a52937f2374036815d15b22b444e589be95b310fc3b48ad71a9e42b44a4895310fa23bcb41821b08fe02fc0b283e107e229f46914ad7887e2b4e22b974708f9272eab789e52d2a272a568ca152f1255bc65948fd824e20c246ecd3d00da05740ef8dc50ce603f43bb90ad128e2534868914310ba25b418c8581026604d4176878b00ae13cc26d88fd000116760b588390d6e1e942ce87c311b92aee48c9350955f10f487749d587e232220dac1b510d721ac003415d80da05744ea8c551b9a01146c48d1514b7110452d49d593aa2abc55d4acdaf12319a557c9d500da057493e80ef13de25bc6034641887a03343ac8acd0d2219042a5891711de22c45574acd887a25244a988ab11de2abea97841929cd2756036815d12732abc67b479b8eee486a0afc79b02be16b20aec06d02ba27546e68cbf2f42116449c49d582ba2aec0ae8ca30cea30fc4ea8691128e2524860887d234e1d246c98d6f0f2743c41a18e1682bb275410782c908de1f5c228868724fa494c478815d136a128c0ec94fb0f26463c3be877b065a143c48681930eca5a62565c95311de171a562d4d315871d943af80ae957f18dc82749d580da275455f8c551b9a01146c48a152d852afe0368abb1a7a58fc6514abb93de5e245f94ab9aaba3d4a4eac68708e601b44ea8c551b9a355c02283f508ae362423f843b11ce21f4ab788952cf637a405f8df10ed255dc09749d58d0e11cc036927d2caa2ae44f789d518312ae6077845100da30fc40a8ab91ade1da412d9208957336fc06593fc8eab1cb43aa878c956b19cc07e8ab38eee4d424d4c953087626a21e8c3d10f3a5a02557d4051b892ab63ac87889557110c10e4aa98cca1a643304aa78c6226c20acc449069e056254fcc6701f6343254ec4a90a912a5e2798fcc950f23bc53fc3eb131129f612d95f494e3501465c4a6f897615aa4e5c45713950eee51283ba948b29141b64a6580da03ac5248ee8926319d44984a63a7821982530d0ad110e474252fc6731b89294ea028d4e93db27b463c80fd1971292ead8926327f1292606580c91a0d291636286cb214d28f6a8b8d0c907703bc41d4a358cf624d2496c4591259043641588928007))) (q (ReplayFast.packedGroup 6 0x2b44856894910fa382cabc874902ca5a4461c9009099a19ac330852f2b7e4582568c0e7042a205474b8c3a94a30854073807114a22b4457e86290d26252443e881521ae30f257ec673215a251c4a490c1228621f486b8bd301f64744b7c8bf11b212b466e18c9f2e56435a528c21501ce01c42768a51088642b44a4894d10fa2174abc90d70e9208740b9816915fa030493e80ef15a1294672c8dc2842b039c0388d6b0ce61a444a390c12286085431084510cd6294463f80fb23a2089c6ac8bf1832a2fc2528c5a31ad6083c34286610a5e1bae31085a324fa38440778a50842b039c6b586730d22252443e8947228643040388d6d042a31fc07d951723a2089c2078d59032a59ec3418c1f0b7718a417d42158d0a039c6b586730d22252c439807108e608543148c1f282a08dc0b88b0f11a9085693e80ef0d0a039c6b586730d22251c8a182151ab2074417d421581ce35ac3398691128e252443e8911024235a493e80ef22261e8c4a6885d124e450c552807109da0ea43758da7042a16ec322859914a329442669008842b08540994da783be087410d80c1018e369a5f8c68305f504863398563019614c4b3384152efe46ba073c07101ce5e2472e8bf1024242b44a4895310fa23bcaf090ab0e9229cc0b2969117da3de46484121af120fc440a8bef1ef2324c22a801f23ca239c0908cae97e35e2472f90ad1292254c43e88ef2156435c3a48a7302ca2fc46ef8c949cbf396465b4e5daf1210fc64290ad1292254c43e88ef2bc242ac00f8c8302ca31f4b488c872cf62f9c6efc629080652426b0c7af0a0b143c36f40e781ce42b44a988ef129221f4af0850500e242ac0b296910b8e007ca0a8d5c8a0b039c6b180e7215a252443e90ab2d06254c477894d10ba251c8a18673087e1a1403884ed24fa03bc00f850503be18a40e082fb018e03045508d611b4f05ac568c8fd02691416a0a8d612cf6307217dc7d52c460bec30c40e78d0a083c038927d08a22b442d186210cd6198470880b903824024916872309c215543e6812306e22b0c164941d097a1414073820922320a8c1844ad195a250546ef8da71cb3266c86b4ddf87e2114421f8455028a0d6c00f91e52e6e239447388ed1bbe02fc460892b0ed2444c3488e3b8f4621e2090c87d02425a42568c68500e2114456885a30c4228143358d5f1c2211541f5922d23ca15546bc4ad188a21a4c4a4895310fa23bcaf0801f1af2357c3b491132c46504c97a8ad10efd384693e86850b46083c33080b9140a11cc929952503963edc97f80869bff1154b6142fb8eda13342c040718d1201c417d8ba1178219cc348894910fa435c3a48bc31cba2d6217dd78905f52c2e1038b5485f701c421f82fb16162e2434883f1102a25244a98a79169e21f4477845521ae2d5c7bc8b7496170bec0388b0b1bfe168c71d4dff8d2625244a9887d11de435ca0a8bd896171a242ca8dfe85f701c45b4869312a623bc00f9415173d01c617d86891c22396472f86750d22252443e8e6308861d24705821d017e399407d96f9032a19ac2d186830b2a38947868fd70cc2188c8bb8b35187201c43ea87691615399672e8c3a9cc7397c33a868905f63964348894910fa251c8608d6b27fe03ec8e8840f2df235642b1821d032a1a0c3ea8d69017e491c3b491131cc317448354e5f9cb20bec3448e11193e31fc33994cd17d639763118e1e9cb35e24708868905f616547eb8623061e394e4f78be69ac72b2c85642fb8d12384472985950d060bec3498fd7128e252431e90c110fa388c5e9867513be396486b8d3b08e21cbc7ec8d6305fa436c8894e599ad634648e884711ab2100c1a1890697a7328486b8c7e85f75e24344859508a21a4c7eb89490c7a21f4af09683017e39643b491130ad61bfc86c82fb061246d45e94e599962435c6414e538dea480a727c4ef1fa938f607c8d38838b185c30981c5253938ee3118e39939a49f2717c4c101c615aa715c65b2e09388e6da90d71acd387e2ca8fd69c2b504c86d49cd83821a144e6922c9c231a242ca8e971bfd38363798734967b181c59e4dffa82a2cd212ac2c904a937e630592529beb06345af9415081a2c3c7974dd3881a2c3c7de4d639c1655e40bb8dbc9a9312f42944be197862ea45a58b7497bb435c5d04bd99786007c5db4bd381365b725e2c21129dd2ee621f83aa97573acc020885295e32bc406d802496bf527c5af816f17512e6e8608b76971319d43398b7296ef2e448d28bc096c30b3418340878592021a5abcbaf173e2dac5a5c4592e7d092e5da8baf171e092c5b54b4596ae2d625a0c3f52c2d2cfe33993508dd710345878fb085ff1c3c37582fe967b5424978919c967720843eb872123a52cd6587840d1f5d2cc603c81f096572a245204b158e8a02e429e4b0f962a21a45874b239a4e0f9c68c4b1590d22c52590cc0f07da349a58ec675195d2c561fa83f118392c461828307052642c2587cc2907e63562585c61d0c32507c32d955096132db4ba98bae960f18f47f74b0187f64b8257fc36107bd2bc657880248d9b0b243664af990c21a4a57bcebb2cb65c44831493f88de24fa579c4bf21392bc64ff910c95df137c05747a18b521e82575c01b0b564c5a574c4090686096c04793f095b3071456c406b838a1854035820495cb10ec7da4ae386ce) (q (ReplayFast.packedGroup 6 0x24fa300c683013a0b24186803300e211342f4868909c2164c5cd84ed1c4a021c41d8fdb1fae18a43498949129a21f442e8bf11792180454483d31fba181c30586cf0e723f2c7ac874b00c61c2426d865112025c8c4b2838f0ef20c2405f86e897e311c434182c924fa08dcacb860b065a0f4a5cdc6890b2a1a0c04e80711c4a20ec7ed860115120f4c7ee912913671e047ec4601889a094204ec033013a2e443008e9713652c9e22f943f1457042c5e043b18fc60ec43f54601806602745c8807114561804b4d8aef0d261d34310894d177a25b439787830eee2f02515c033013a2e440388769222628ac4d9cbc116da25d64d990ac8c0300cc04e868900e21a4c300894717362db2386c66b1e8502763868e9700e225d488987b701ce2c9c96186292ba2049404e4bd989765b7a593ce9700661a240928b892b4525d6344870d164e18a44ba4b278d121c3474b80330b2e277e0928b891e191c36344868300e21c342d187b92d3619ac889875f15de18842cb8e250cc214f457d800b002602e4593470d8d1200cc03885e913be14fc3b491130f6e28ac0928b8901ce3c3c01a863d1e1a13b428f85070a22147473f8f0b1e123c4402c870d005f00bc92049df80661a240388693128e2524860887d0c022f244ef8d3b1a6e5eac6074bc999422facbd58c9c8c03083c300897497132e2471e8c9e971303ec07e8c6e93f711348794265874258748d84033806601c4270826490771a0c3af876515121b3c1e94265907600ce5ec80330de9092e6fc925a80671a245ec8265006601c43b491132d361e8c6cf8b89024a1a3c4a5883d13f618a44f4859504963c341f59493179127ee13280330d1201c45ec87692d36367c09291130f6e039c3d886830cda113431e8bf106c2588c2368da713f614e4ae38bc52aa219740718af1278a01cc30e4da786c20fec1eb4bf197121a3c4a988ef17e1367e1078e970c012f66019807117b21a4c4f4895316ae23bcb124bd992821a24038803304ca11343418bd90b465a6c33586210ebe165c71286930cc2254c477853d059602e4954927d17e3007c1254bd980e200cc13286890b2638943498947218218040928f0d16ba0fd47d783fb17122d5c12591a717b11806341847324fa494caca9525130e567c30080b9031619843fb87f32ea12f665ba8e57169d09965ec8a0500e21bd474b92c322261edc073812517c2574404ecaf104ca038c25d809d2dbd2f863448e1e97b3281401980710ed2444c5158b89024a1a3c787895316ba2e3e47794c294571a0ca0a8a2b24f92d5e22a8457171d2c2e91d91b095df168c3dc969b0cd61a0c3af87650bba178436793130c262a6c5774a058d1225d62c98fd692831a24a87404d89861bec02640e79012039a3ddc7bb15e5055e2d1861300ea491a019c15700e2283c0ab85a30b5e01c41b782d70d121ee4b4d866b0ebe1d9434186cf006a164c7128fdf0cc21e4457d8f9b1db60be47bd803312e91baea1880a72631055e375807109c2055a2b0c5611fc5055e0ab9789087e01c4349894912a621f447795e1215632c40b8976317da27a464846ebaf12055c21f80712e8e396c23e8c7708aa281c63689e917c9055e50290ad129221f48559683017e250403881650592083c226927d010e03bc08e811b02ae0c0419686eb01d9250621f8a05215a254c477894910fa42ac0b29683017e57840389415128229f63b4847f07c229f24a0c9412ec634aa502cb0b087e01c450294150d2625244a9887d11de5784bb18d9e961710fca0a869312a623bc23e8afd88aa115c6964a2b88e6083c22692532caa28ac11f4ad186ea494a528c7190c3128ae1c79208940b11bc164820f089a49f404395af023a046c251815701c628aa41dc6890b264542375c95311de253442e844d08fe04cc1f080bf2bf5138688987b70f62141217dc25b2d090856336861a81cf1d84367407180e2039c10a8ba11782110c17d8bc3215a251c4a490c1228621f44889579043a059405f9691177e14c4228866b283a129c2a3874d09c22db4a748b7689c319ac22886ea85f719cca0090d6842b039c10a883b0876138417d894912a621f4477874914e62d5c1f8943b1ef22d3a17dd0ad05f5215e33985310af520ee17d8071042a1884073843f09c22da485689471292254c860887d11de42a4855943b032a05941f083f51615138610a85a3041e1a1433586610a5e114417d80710c4249f470880ef201213348b042fb81ce2e9c21d885705f62e245b9934d28750bee0738071042a188417d8a051e022ed217dc0e7042a168c0388621174e215c10786850cd61984228843b24fa281470880b9176a40249168455003e0d6c39184e10f9a5cdc47288e706e22b0c05f88c11c76178210ac0e710760bec10a894912a621f447790d717c1085607390ad04290bee03880e7042a19cc41d86851bea18a40e090ad128e25244a9914310fa23bc86b8bd924fa03bc17d483b81ce10fc41d922716d120ee0738071042a19cc3428df50c520704345894712a6450c477801f173e49f4077867305f508565eb8ba721ae21f4473885710765cfa073c07101ce08545288ad115fa42b44a38949218221f470595790e920594b488c9d187247447bc8d8c95fb327c33a94011c1655e46dd81652d212b460388a510b460854073820f0d0a) (ReplayFast.packedGroup 6 0x106c11449419c2e0c1412e89409e7f0d5485f4f3d85b22b0c1838305059a27fc13480ae9e770da45614b618cea125a59ec30b2ab10e2e41294ba806700cc341882508ce20743e687070ca6465c38e89fd08960cfc93386bb0e8e5d643de843707164f32548c82506a62b0c24896652eb1012e0258b608a9b11742a6489587de225213dc67120990186030827a8c13182459e439988862a421c6c3990719275623489d49e5711349cd4f1b8dc2095a4abc46112ad0f2e1e5916693db1d2c4f64ecf88d23b3a192c45506493c5e22c91f884f71c3c13d4f1187da560a785d585100d126e21e849a94f310fc53c4f09a9b233ca73ac43f2156078ca1d461188b210fc73440338c225e2430880331cea27bc5f64e758c2200cc73a8ef69df719cc63a4ef793de2f92778c9531ddb23bc5404ee98ce62fba73ac6110d0600cc2f48e752c463ba43b683a913de1a444a6896d128e450c868845717de14c4852857907561cbc2098903062d39d673a8ee98ce627bc5f74e7593de39d2772c2cb059a14f273ac69112a623bc577c01f17d12ab61a8830690cf30e48d38d8c800f219c00346118c2200cc5568d3718de19d46078691128e43048d38d270d06588c3b68aef198a1d646fe4aef98de19d434889470d06303c86091a71a4e588c23687d5129221f42288d27181e1d247748d18955b1a0c0198e751dca588c3b68eed1dc61a444a3894d218225b457791a5155a33ca772c0331daa3b94776cdbb193a21546784ee59dc61a444a3894d218225b477291a715df327c5778c5c9ceb1a0c0198e752c4611b43ea8ed51dc61a444a4887d128e43047768eef234a20546b54eef8e9231fa776c4511dd30d441fd825b231a0a1472a4e7580663b8c348894721823b5477291a7193e1ddc4a6896d129221f43a48c7f0f121d34b4d8ca11cea02fcbc34ee5991a46946c74ee38ce619d464f4ed5987625d45f54e7f81a62e0273ed4d90e92334a734c3f52e912a0622b94e68e8b53645fb4033950200cc3a28a81006639a473e89ef182939f64f78e77a3b2300a734ca8100662b5c60a843f102a0fd43498d1f12a639a44778afd08f52a06540867300662ee44f78c12871f496c3e687d101da11cc107845115a22b545618801067e19ac3a392f52b8e0e3c1844b3b887a5d8a540c0330ce61a444a988ef128e450c54089ef1772007c6064aef8eee2ab2568c0dd01ae2b42540c6852c46458c3b68e7e80672a046dd8d371cfa1ddc3498815129235a443e803319e247c46fe8fc31b7900ce73e8a811a6e1a4c4a6896d102a35a46dd87770bd200cc7348b3b1b7a5a6c3a68aef0f0618843978db0967734dc6c6845b0d26252443e867302e239d4b3d8413167539a62398685041e0744b1187d506c255b43908afe967704ac349894b107a21cc4a3914321a234dc3bb86732aea36340f483ed032a07c48ce802901de160418f83b72b4e38c2590ce2119e92a0673b8d390ce639f4346894910fa536466294cd1a32113c342820f08e62cec69c86731cfa1a34a668d19089e252c41e8b211cd2496c07687bf0fa21f9c9338a809cd334e43398e7d0d1a252443e94d9198a533468c8033129a25b43428ed51a765a6c577874d0ebe1d9431086cf1a6a54243978e689dab55d469c86730d1a252443e94d9198a252c4398947299a3464298820f02e21714b3d81e9017e10540ca88bd233a16640888e0d2f0d3aee22787b7100139de3448ebb0e9639da75dce7d0d0a3aec3498815286a25244a6894b1ad633cc43e896d107a3b54771876d2a12588c3df8d8f07da1fa2771c7830e9a5a6cbc38dc3017e171276ac7290e5e36cc1a880a513792cee0e887d511520d8457f82cd16753aee33986910eee251c759d1432b7e4d420f4c1eb03d20f84587807927253a7639784a909f939f66078c3b0eee39f274cc375046d3a0e21e89889d030b648824e7f81de2cfa55dc68b0eee2aea73ecc3b0ce630e4298927d01de457c2bf474593de3112308c74b1cf9183634284df0c1a184433095090e8a1dfa73ec6891cef164c738c3571f3537e634196230faa37e22d4c5a92f2939be31092469cdb07443ea8a689cd31db43c14e65a62a1792731c7190c252b1e2308ac6959b52fc566434f869e397e224939c9cbb05bc5c64e559c221dfa6fad6d7254637d2727d17f29960c0a71ec777167d38ee38d8ac29c3f19a425f85de8e9700cc3a592049c230b34abd433fa91e0cfa706c7f70ebe4c5a6fcc33507b537d656183069bbf168c3594d9f8c9e193430a4bf186ca2b0a538d26714e12f26341962297370f148824b619326449c4034b09808200fc2ef4a7196c21dfa502c2cd0325259612d8a70920345a44804941860a0c1c12d825f086227fc27081629203231c38c82be918f0afc70682b68ef30afc8df82b68e97209401941e583ca3a02384c65d0b51194612d9565220903e607c80fd17dd180618386f9060116a6b51843689c316a4b5195c7015d0bee6dd8e0b1ad50276463895280e35954904404d9c9e3fca019c0330dea2504019c033013a01c434484e12d362bbc41d86210b2e3892019c0330c0202741648071089a1a242708593009a0bec5b68a051c4a18a49548b59175e067458442fb89c20b24107927d10760d0cacb404d89c22efc5e1844d177a01342548e5510760bea303c6850382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252c439894910fa39743a48b689cbb04ec72e93729cbf19c4347894b10e6252443e8eef02764dcc0b78d1886a70d4c72f486790ce24c43474867928e2524860887d0d2e19d443391a51f231d246c143a18862109c1d04f1f858a12622dec3430b793bae8d988429bff53645c04ccda1e232322a1c5b9082a150a602c307060a10c4165825d039a0f625add4d9199916ce0368a3d13da16ca595c1a30f9217d258ecca32eaa364a328c25b0ca237ec1d14a91ac3626d2433d4cd1a451a5e3a48c88848b25247e38fc48277117c8a5403382760914548824502761a5c61c8033087e489c5f6811922c630b422a906323411b563398b1c89c3168cbca449b88aa1164648424593de1a5c122874b02762efc67894051b75125648f90ac876b1d246b44245806604ec34b8495023209144f7846f29ca06548b18685041e33c46c6844507da5d9c6de85a30cd619844cd866b19e211143a4821b1ad205943dc969b180a1792122c03302761a5c24a846f023253940e781cb032a458c342820f0d1217a4164834708a21b5416c8245066e4464300876d0e4244143a687f709c22c3c330852f0d26251c4a6894b228625b443990650f0619cc2bc857f0e56017c7f0424588de0464a7281cf0396458c09582d705920d1c36a82d9220a10345878eeb1e3e02ac92d87cd048a1b6412f83b5200d1256019813b0d2e2d6c5958495193a324421f849a892b1a5c09d8675092a251c4a990c111de219c505905296b72d6c4f78c9c96b712544a3894912a6430443e88ef1bfe1f543a48ecf1ad11a5e09d86971f762a463a58c011f422d6a34bc03315221a5c3448593104a0d248244a919f2200cc1a6813b20ee32bc34986830ce6251c4a4894b19ce430443e883d259e2a444fe905323e232c283bc13b006619d434889471292252c860887d107a469cb9e8683152233948f889fd1b41419640a8d78a0c719cc622505398c2469c672504d8e92320a673d4cd19052ca6335942b02591a76b8e90ac82771a24019813b0d3a1d2c82685930d0a11bc075927d1db608dca0a80ef01a61a4c7eb894712a6182c8a188ef07a62ca4673504d8d1204ec34e85930e9603ac82680ef1db6034c7a1c0cb170a2e043498f4313a1413693e813a9fe30fa48594ce7803e339a7f0c12b03de07ac03c802b029a163427691d69f6f10f421d8b7c9dd31d245be469d82761a1434e8032980b1bdc3a0876a967f2524856449b88aa39a209dc49b02762cfc5f58c050e962d3c3208be2980b126c09d8b3f17d600cc6028be3087a1d6477486912342253422a896d1c322fa2602cbeb10763f845f78be717d219cc4d4c9a90d212cfe09d849b209a2f8ca178bee8277126c09d874b0cea1a447f88f910277126c602813b167d23161e988c506753866a7c8bc8967f19d424b8b3e8277126c33a869112a623bc602803308e21a0c34482c91fea20ec2288fe1081a2c3c3848b351c3216343eb813b0ef61df44048941161e50f46148c1f028a30f24a0c66b032618847db92468277114441d834708e21a0c1e993990f9a1f4498494fb022e04ec5618940980b00cc1a686830cea4134b9e89fd0922101424b8bfb17f20514602504d806620947fa500982e605a40744ff1929221f4a6c8b3faf122ff2358c40520ed126e7f8849b0d622cfc3a5904d019a1d64320869312922444804504d93de317259fc6b11fe21d2c59f46b189363fc43a58693129221f4b81449b9fe21d2c33a849b0d22251c8609143234e413435886750d22254c477894d12da252448880cd14161d649d687890eda2f246c746b18d6227bc67046b197921db435889ef19e541367f8874b09362cfe41280eb23351ac607d8b3e893719d434889472182469c4a988ef129a25b47f8874b00661a24826849b23521f545e480350eda164c35887590f063f6c3ed87f11fbd1ac65c084590d623b3c5be449b8cea2ebc22c849aa09b19d434889472182469c24b874b2e7a2dfa825c46923cd126e5bf849b175d410e771868aa0134eb464f50039056211a800c1131fff045c0124ffb822e09fc19d4ff984fa42c49874ff588e21a0c9f1877b0e0620743e6877d08a22b0c1284ff19f762cac7f88ff50cea1a3c33a89471292254c860887d11de469cb9c8e7509413fc65958fbb1fe23fd6349894910fa27bcb7f4ff180662cac7dd86750faa1a3c7678fed92a623bc4a4887d128e430473e8dff9cea42a2595cfbb00663fb4595883b161e3fc434886731dc632146ff8c929fe325244a9887d11de3bbc21f8749213e31f2595c67510763fc4347483b88e20d1cad78e1708e20d1c164883b258e42ec06e826716553fc633a89472182469c4a988ef161e50f440a8d589fdb00cc7f0c469068e0b245e4877d08a2003c08b8e17010e463c1b38f3c9fa71d649d64fc7928e2524860887d234e1d24a6c8cd09f8b21f47dc4fbba66e00ca594c76d167d2a462318683104a2ca440e877d0f7e1f345484fb98e92536462c4a2988ce1a0c11b81cb2096083c2258825279a2ca440e83330f9a28a2471d74b0d1522be22280d30eb2238c45793ae9f670b1422f85310eee4f1a471c92b11c64ee27d3c35526f53e864cd93f89f231a247bfc59322713d863a48d1c9e87251c3b68f429e9719cc55d4f43a2862cfa30cd143218214c42bc84cd0c2618642cc8195117a) (q (ReplayFast.packedGroup 6 0x46521c1c3ef07053996a6e83c29cbf05bc9c24e5da9b233ba346c43705aa54643464e3d9b1e133c6c54e278346067c6464e2598fe3b646504e1183ae3d6a1dfc3e9077d33360e6893e97e310f49134b8f87f659625b0c68f171e254a5afc3fb27212cfe239820f166b11441224aaf88e6160c8ce431d86060c7440349bd8cd626f24f0c5990cc23b9418389bd8e9a1fc45b0937e80bf27bc02f42fb8b263892122c361167d017e02f812b05f6091434480eb24fa03bc2c98edb019a3d0a346d523233917aea47877f0e4227821e7c68708e6564217dc05f025627b4338868d128e25244de8689048a450c43e85930d0e11cc107812b00661a2492996551fae389c31b866b05f617ac59a42fb825649f407792530d0e11cc1078033079e0bec8788a23938654921e7c12b13da19c43438473041e14c49a892b10eda1664a848661079e3b943eb49c385960caca9149bd848a16ce412868713fa00cc146424580be04ac2a186710d1a252443e82450b665bfc2d9805f025609142a186710d1a252445589472182452cb678419081e54bc67945b38d12017c09582450a8619c4346894910fa251c46485b3137a114409585931c4a021c1ac8eef0ac633342078e1c937b017c12285b30256150c338868d128e450c5578c6e8b67017c09585430ce21a344a4887d2296103c2b14543806616ca122c68902563dfa02fc05f006609144de89c3144619c4347894910fa5364338868f129621cc4a48927122221f44a3892f0a8633d43dc866b2d361d345af9739034638243e481650bea19142cc8e6496c3129c2f24b5fad361ee4227836111521d0c3b586f907f60e7a511ccf7144653625adce3719c1270e4de824500be00cc4e186710d1e251c4a490c110fa249cb7f914b1c6e103cb9c94d90a86086c67a8165163b1ee4548c3fb11f1270e6518b6119ed26f6122803310871a244128eea848b017c019824500da19c4347894910fa5364774424580be00cc12288431cbe19c4347894910fa39f2421c03307871a1c239965524a649f4107844b13a24f3419983c2848b017c0198245108619c4347894910fa3fb47774843994619d47f68690848b017c0198244851b1a244214245848a0a32484c4ed1f891a5e2258353904a0d161aa96c8848b209422586710d1e252443e824529b23ee43a4813b068a3302146c825089624c434b869112920a3443e8b5b068b0d34b64428d928e2524860887d051907a65598bc080bf017c1a98345006607a45d7975516da083c239868724a659542f5d523136a54920f4c3510bd611cc107803303d20b2408c8a91233907a601985eb0d0e11cc226957503d219c434789471296450c439825b1386494c48483e103de07ac03c8165137a0bf45af8e1106162c7499f4b5f88e61a1c17e950922f61b0ca998e490749270e0ca81a3233a349c0778ab31b1d07a6aba868708e611346c98d3d0d260fb44a3894b228621cc12d89c3233a06540f481ef02ca05c403c8dc9137a1ee4b4d82fd163b2fc41d249c381de38f46e24909ac4e0ada3c9d17b2a1117ae22680330bd60b2423895af068e096c882968501ba1d945208e17151117ae2268b1d0ce21e4c3479755128e25244a58c6f119221f4493887308b6150c7dd87b91c12387412d9636868b0d14019963b0bd6083c233882513a2139492d45eb80da075c484819f0bd524265b581a30bd720947b1435380be00cc1a985ea8f27349c09d8c8c8bd7242472f85eb0ce20b2423883470d1e252443e87932eaa3bbc1078119233a265619b807325361f5a484c815174117ae72f86710d1e252443e87930346252c41e88730bd655d42068b0f03de01e43e487e90e520d4415f47938e9235621a9d67106a51a5e34889471292430443e8909234e1a5a1a9c0330f261a241c58825132a1a1c1a94995932a39723c9c38b00d90a367c891a50d2d017e02f87930519219e87883471c2d0a36433805f0066270c1b0844d08da2d7c1464a0386c211b45014c0586c21ee460283a4851b19c43478949124e21f44a3844d08da00cc2a18fbb0f725a6c3b2875f0ab64ab405783fb27224634970828d24213eee650813b1a7530160c3817f039a28fc8ce49c386c211342368d3d13862d7e1078b3fab8e280e1fd935b06161f4c142918c93871a4c4a390c11405219e368805f80be00cc4338e5f0ce21a3c4a4887d138619c4347894910fa251c860800f01de0464a1c8eee944721f459f8dc490cf59c402fc05f10ce26542f583f31a322e84338868f129221f41f98947124e150c6b6894d12da450c1f0835116be288c06e80d7039a494a5afc66b15aa0d443a687650fe2156ca8492ad147635ac29887770af2133c6b380a52b8a1e0a511c66b08a211b44038c05060e1ed4166849e8bd719c4347894910fa1d242f5486780663eea2f5cc7f0276346202fc03310ce3eec338868f129221f402f85eb13871d245d045eb8d0e1a24412835393fa06345af86371e91017e43386710d1e251c8a18949129621cc1a9883d124e21f41d48815154a150c6b689c30f461f9c3f587bf0f821f14397872d2a121db46b5853126a215e402f85eb12ba4ac40f781eb144600aca2745438b3659ec2e281710a85270e228866b100e1d342ad89c32a113f1680180829f7701b41a98e5f902a35ba433c8671cbe0d4c72ec6710d1e) (ReplayFast.packedGroup 6 0x41e41f083f11a4a3e261a88f88a0f3206433d8459087e1224b9b943d1e2e02fc47288e711d20654860887d107a08ac85580ef02ca41e469283fd25c2472c8f95079832a0dbc7e383510142100c0a688df0b1941de22c843f1aa237bc33c847d11ca239c860887d045608a4b418105034e235c1f890758e7a3612832c6231653168c594506388065ac2829cc69285e32ea7dccd0f1bde3ee46d5504da00e50d4a178d50a00f343c40c8cce9beb3de44f48d131bea337a801c86d1a2a343c40c8ccf22ba10fc4fb83f11a2650f478b88e7032a21f485581650806400a3b7c7730ede28b2801d0030fa64832801cd151a1e237c2c68d0109c65a2a7f6c83906ba1ada5cdc35117353fae3678a9a9737096c2048b9a9fc3188c95043698faa071c20193d307b60d9c14182d906d13f1e63d8d551a4a37d61f890d7221650f21b4c7d508da11441a884031bea4f4c14183691e793f16417884900fd3eee699854d18f51d3e634854d19d91cf622883510812311a299c1ab2006511a163c5330ee21d3c163873c9f735814a6c4fb381a633e22a6c3eb0a993e46a1d847b08ae31ea7c4ca0306c20b349af49f78b3627da7bac00702f1235e20183511c8a3dd4120824311ad3dfe6f890d71b113dd6055835108060284752802920062d1a07cc0f9182a03ec5f24f4994aa4d8c99549f98cce27e2777c67727dd3b5e33b85311dad3a6693e80ef243539de73b93ae953b14c454e4e77a8ee3a0a72fc81f103a49fc38e948f0fb217fca124a29889e1b021e1ca29078537ee33b85312bdd312e3428e98933b19ec7d9484d88ae0f8c1ad899d1d051226244884d01ea2d8a426c84d0912312c627942f07163022623ca651bf62592622cab718a921ae3e482ee89cb1f5458e41b390d606ca1c7c47301da496c107966915120e3c2724c01868e4462426c489189621345b18045184e31041f8847f11ce21f47054aad965a309a426c4891882312c426979d24fa306c62780ef286a115c3bb843f181211f422888e511ce23ac868887d12da0c6cb418789058602fc3a68aac909b12245fa8c4b109a3bba58cc49f104121362448c4b18821164aff8c0908a228441648471068e313c42684ed1802309c1f89737017e44641808e170e9a0bcc1ac8b189803310441d886718aa30d4ac4854c963319ec298843f08b20fc4b9b943d017e031447288e70602430443e88c11222093411590ab0a8e0dfc0838a2711f64912426c489068e0b24228858d1886393ca698f48891304c4426848889d70d2c9874489891213ac54acc39181e50d45fe44eb891213ac6098c0108ae2a0447290d1188a21543bb8bed243611cc077898089d712244368bf708ae10fc54a847d16a223ac4b68e77214a1cbc58c8bfe8913122461c8bfd0eb25364069888112264eb461d4489934e208c152844f0eda1dec3be848918420fc423f88e711d621f44b690d709d6311a244c8232f46208c72f84889ec300d48888fea9ba711446e94f4988a23d847a490749ec345cc91996929e931cd46e9c76504a12b8e164846915c5213641182490322374c22886671046201417c880327be4e0ca34875f0d8210ac56a824905ae46cc18587b10e020f044f38f931f02528c449889b113e21347a482b1055e3fcc74d805725ed3d261ce8fbd16161c969658f6287830f0439286049ddf306c40c8c4e9cbf032c0698b50922b2454559472b8e561cbc26d4d79af3a2fd2673c19f0c2126d61f286119cbe1d221fccd79076a0fe401986110b66017c67392530d0e11ccb2a81d924fa0574338820f0d26254c47790a3177e500c67889b5130d339e6bc8ce702560ed41b781a30ce21a4c4a3894b125e21cc41e87c907da3c4487a8e090bf21fa42fa81ef02da016436e84f30b42212e04187ad12f6212a6bcc5b307f2017c4f78d8c99cf16cc1fc805f0066339a308c5b307f2017c30886932eaa254c0118c9c8c2336343088c908b6716cc1da882523660fe402f80330d12075c6bc8f491dde18dc7ba4f49aeaa32ca6bccda31b423244349817122962524207850c99cf368c6df83ed08aa35e453c43b5876a339a7a1c45514f1339e1fc803300be3d0c3388ce7299a5d546ae4eef8346067c6484de18f461ed43d787e70a1e577a58ec46d104251641ef43ef87de11fa368d7332dd252f21fcc05f00661b4458e8de10ce21a4c5b083f89d770fec77443f9929221f41fc844f11520d8459f8cf1088a47c410d8dbd02ca5a6c3dc87432b1e1daa6f0c3f9089e22a416183611b7e0fd423f8a0711ce379443e88ab2d361ee48d990ab02ca12641d2825b1a0d0fe622788a9104a27441fc925b0e8e1f4c24f830b1d761be4ab24b1d8da20ed6343805f00662c746f086710d26252443e8b61076937866be94cd1af319cc6f04b1d80be00cc344882513fa18dc0c68f4902de05c46bd46d19af21b4402f80331ec219c45b08693129221f464e914b081e086cb3d8165163a36f26bcc05f006635e47b08693128e2524860887d0e923bba7b0cdbf0c2232ca6bcc46d00be00cc412844b1e861a4c4a38949218221f48268749229604eca1c840f1ec203bcb3d8d7b1af227f433596cf0cb217ec9eb8ba50f5e1ed4007834d1f12515c2ed4f43996619d4a668d7c9ddf35a4b99904c9dd35a6c3dc8743073e0bcc8b64ed9a4c647c273ec45d0f92))) (q (ReplayFast.packedGroup 6 0x11443f288bb05925e74238808729a60d645618a6d06d61e7cb5f81dd06ff1a0c7fa83d30fee0dfc89085a883bb32946ca8dcd0f9206bc9ba8f6b01de52640ee48bb81420d446e385311a7e0bcc2ad845b0eee32946e6867b021615fc48d8923122222449d6822d017e06540a8820b0c5216323f2c3511c2e1d943af84510d9e37342ad879d810e534c3ce8ac28ab719dc69f82f30eee3294085857f22de5802289c4432d5d03ce22193290f5603ca10fc45108da564c05d8ca51a7e117c6e387770cf6042c9a8891b124621f444888bb045a06542898d3f194a371c085845f06a20284201820302ca156c05f821f0826110c18f8d7104da2e3a2adc307029210c4165947d07a9144e236855b08060f6c1ec82851e751406994936314a90ee61b084510fa6127c185850085d3144cbce8ca505d2365422e8cf90eb23ecc2228dc70cf64eb44878917218223244978885043e0594050834b077210241068203032a08b407793f70b1a18bc3f243b99b2a11746b896bf06b6437c9948dcd1b9619ac31185a3040a17840ca87b50f5e08b41dc850f2c411b36aeb84f92b9d0ba667c87591b8e3ecc22293ad122e22c423880a1069609f4a198403056e093437982e900320b0c19c451399f234fc16286cd1b2a116c2898ca51d2e49f46e680ef1dae371a289ccf90a2634fa3f2cdcb0c523cd46e646cd99f234fcac98ca50a2726746e34233846604640db81bd05b2107a1b4c35102910bce1a8927d24a6564caba8115022206dc17942e78d0e11cc9bb406b80d60b9a179d0cb004901ae244806b01765e742388e8105e60da465f979d1076322c05d8451059211c43848ff50d063264050851304ba0dfc05f80d715b21b3465e86232492082c404829303b51b36543913326510dfe1a384510d990da6238836906fe322a1b4ccbb0a6210fc05d8c9906b60da44729762863b114418e42f388e202ec74083470592114422c82f30d063fd441d87092e6e02fc366d1191c2e3834089841e8a270d1c22886cd2d0a035c70b8e0c89071efc404966304da076a179c0bb068e429c4a1867b05e50dfead781f486d3450c4648b1283eb0d1c1648ae8817711c41a382c908a2003c08b8e1715c6463c79e828b0efa076a035c48906d201ac05d8d3307d63494a9c801f2e6e239c05f887d215605945cd40bb80d610fc22880bb03ea3a5c1bf8c8a83eb07d41bf868724fa494c2399655022206dc0c082d917350dfe64c8cbb07d61ddc48941f59b0a322cb5f8d8924fa262433b80ef122901aea9c843f05ae0dbcb5f806b1a6607d463d8e9724a6355c0ca87c921fd07d66998a991aa254e421f82210cf650f485897371e2e239c34180d1018a06540d281ab10fa20acabc889302ca1f92035c36f2d7e02ec21f8451217e239c47588c112da07d43418e97193232ec1ad8a870eee42941a880a1197a1e24394866b0c46168c3a688070f46120c1bf8165049a01ac15d94c112b507d61a880a111ae1a1c93e925308e655d4b2a8111036e148416c90cb04ba05440fa82bb009e144c2c648d7887e42fc47388c111ca23248a18c99197632fc54385310eee19dc3e48dfb197a15e449e8cad0c5e17b472388bc8177206485380bb06a23ea21b4c48908da564c1b488d718f634944f490771c7e2cd246bc8d719160ff423688d891af206446b89e91b090da6236845109120da46a88c7b07e241e21b4c43f1caa32ec85f88eb12da429439483510142100c15f8e4b050a0da272ac43f1032235c85f8f7911ce55846f64e4b87e240a421f90bf11d625b4473892711ca450c65d8cbf0eee429452a8dfb204a1ca465e8cad101218bc80f4df58fa6231a543c177216d244e1a880a104b61024a3690250e42395246cc351166a3e2472542e789124314173942f2f3a31a433d845909122364676801f07d62394b9b90c1017e08ac077841e91b331a422c8df52006345466f83fd06c21b8c6898ecf298e1efc0ca9686883f02841a5814885cf431c3438e9724fa43740778111087e0b9c6678d1519da19dc5598a8712450b9e21f927d01de11cc74b8687041e14c40698759275a243c48b8913228622c49d782e71aae107c33b8eef11b24d446aa85990eda19ac3309509090214f2863d42f200e31a2862c86d1a1d430e27b8059217542fe1f88988a17720bca35418182f6060401243b3a1820eca85bc7ab090542ce0ca80ef0c2e20249cc50758cd6110c2289579043a059405f85e10fe24462589c347059211c433b87c92cc609b40ed8b13066d0bce164847108b21144b9b943d017e239488c83010c02385c86082f3045603bc92b879d2606008246bc459087e35446f7867908fa239447390c110fa53f41149683215604140a980bf02ca235c1f88b9b1b09250e4a190a69d030d1c16496bf2b5e2ba65748e80928719ec2988347059211c422c8451087e5cdca1e8f17017e239447388e92232385c30090c1228621f4488883d010e08ac85580ef02ca4e6492b876d15121e7c2bc89bd1efe15342f78d6526aa36b23f2c01f11d220f447388c107d610fc1b78fc70c4619ac2d192490bc21efc3d187e512865b5205dc4591b56007c1f588e72e6e21f405f90ab20ea059422881451bda188c33585a306a2178470b87f101765e52858d0a710323eec6ab50a79bde15346d5507788da114424490771032) (q (ReplayFast.packedGroup 6 0x3b5c8538459044211dc47290c11e2a08a408381012aba1164095834b014210247228f411d4a07740a9802b2175109e22c8ae929cd0ba623a96bf155a116423a806b08ee239447388eb218221f44b68e1921ae2b8c2388c05214e3b5c78a810702023c5c077834b0bb6109c19b833d05021db43bd81932a22592c17445db8b4a04ac1a580a10bb639522d2cf070cda1dec3be86c90a1e172c0c985a523fa203c0ff85e50866155a2edcf0708e219b48ad93dd067610c421a82810bb6172c0c985a523fa07fc2f2880b0aad395622c8e451e823a940ee816902e642ea1d9c2c507650a564ce847500d610fc2368e55089e0d847b583e111f23a243d882950a1e3a048ad83d7051602ba14ac459052a0654a7388e521823caa14ac8f90f72113c957824d06c23a2423684590cda596497086c91246127c29c92e30586539c14a88e7118a0824455863305c202fcaa84f6b88b23dac23b45159e2a08a407781950a293dae47290c108b20a5c0ca8f2b9dae08a214bc44f08da19b45c783fb255e4b8414b82910d92248c8114e5588ea01ac72a8f2b07c2281415bc0a104fa0d2cb7182bf056e1bcc287915b093e226279dd4c7084a028413e834b27da0afc15b86f31d013cae76b8459087e11dc79595b29daf19e476b4f2b88b2395421f847711ca430478a80ef1e56109c2754f2b832a116423a806b1caa10fc23b88e521823c54077866d0a293c56a7e822b1daf19ec6f74e818cda1b248ad849e8a2b09f41a585150d920cea73bc34b1f29395672a83f111b1395622c843f08ee231447290c1133a250c33c822908064eaa725c10101fe354259cca9910aa2ce2723c0bf083d38666b28e371b11377609580a1069642ec7524aad98aa2ab461a4c059b5a15346f84b139e2a21548ab88d895d32394571d0c1153b250c71b89129513355442a8dec933b11644ce94e694835a6c51ac9231d9d28161f88c26933b10fc47381650a19250e6ab88551bdd248e3ae8763093d246e1fa83fe922b32647048cbe922734cc42a8daa921f32d46d283e908ee23948609369234d236669288551b09235e3df86c922b6127c78393551be123166278855183522ee1a585148df352f435a44e990da13a463484750a7e01ac21f86f919da428c473887d0436059422a96c319be077cac485d91a265a6ca2b874d236623ac4b689110d0e343c4de88bb0f1216942d18ccf0eda1f641e946f988da13a423a853f00d621b463483f5041e10fc68788bb199e04648ce81950c225d9c66f8d13089e0d84954969b24c20b3c3b586f9180922ee1fa84570eee26242ec96c311d6344c66f896d11234e94b4d45a9887a39da274c4750a7e01ac2d4886d22ba13a467647ed88b2361451a8d648fcb0884699836b1b5516a623685a908b211d429f806b0fca1fb43ea88911d9e337a448cbc90eda1d64a73912311d51fb63f68d15087e55fa3f6c459087a539c47290c1297a36246f783f50cf63c5c0ca827d171d1f9622c9007087a1d64a7383f52afe23ac4b68e190f3b08846ab836b1bdd1c4e364881c8d6b36bcac58dee8b5311642adc4750a7e5b0c035451588d23fe2241cf35231258021ddc0a32b590dae8a48f90863b10ac179c43106ca495a174cd9d035e3772116c11101420604101421f91ca4304b5b406b80d63704244821f196a08b421f82331a96115c74b927d24a6564c6f480ef032a378c6d2877707d64392116cd09087a5e7493e95931a9603bc6f195391b4a0b143bb831b116e23ac53f421f80d63704244821f05d23694116854d05e637a47fa8d4a845b0ba46d2843f07d65d8c2a688e51bd22324341822d1076378c6bf867b028a0d6c78b8de7090656da116c2e91b4a10fcbb188e5218208b46a542e9887e116405d8d4b05d211f2179c43f14fe0ba647290c1045b46946f1421f80d6122417497a31a12087c6d28dc108b20fac9f088e52182232471b8de907d611641a58f951bc6102433d8d7f090a08a407781950459087e6e097a314162394860821e85d301ac6a58d0904cf21546f142418696418a116c683028a0d6c6f388c51012492210fc4710696100c6f1867b120d07d61f58459109a0d6c0b48a270fda0eec3e386b682f710240fa817b1e55077621f824104862b8441a86b480d7122403581dd05d1082e22882c90606446423895af04ce29043be877b1512194c30d41dd83ba087c6ca845106a2082c16484712d0a44646e9825b017e35c4b5f835b01e6372c33588070f5e143c0ed93db052e40fa105c35103ba371c298821f1b2a114469f877704160f842048d7108860d6c28a836b1b9a3a5c3e88ca50cf6042c2bf891b1182144c6e5866b100e281418e420b9b8e34fc3bb845b01420d4429882f30ab632946e6867b021615fc48d89231222224411681950416188c3148dcb1b7216349328a9c86ff03bc085927d194907763a68dc70a62087c6ca845106a2385c0ee83e1081235c41ad85a90a2a34fc164979d08e2021ca698ca515861e7c389837f1b991c4e1ad90df26ea232c07789110e26107a28ac35b08b61ddc1b58dcd0d063a5c652867b021615fc48d892311822244289851504590dae3e4836a8b531d943af84510f7e1b3c6e6836b0f3a34fa1b5c67708b61ddc9de8ca524fa494c07781950afe44ec1de41dd8e9a0d4470b87650ebe371c298821f1b2a) (ReplayFast.packedGroup 6 0x21f447290c112861f94b4d91b3033a469c321867b043635440b2822506b23c7a448d5392d862242368d5392d85052e015843f09d211b44ea836102961a0c5e487d505b6099c3688943140e32f24a1ca0715111b46227969b1e0e28ec6d3414b88ea0fd47c888e910e623ac4b688e71156239486890c10da2281c4a18c7b197632f422b82c50f365a6c8d980ef0e9a12647198165017e052a4a1d79b12851b4665a86d11bd1275601580f71121236630e8e6f22d1224646c8c8a8297244c598814a8ff710fc25a8c8b2f363622133ccb504ce352a3d0c0a30b0e052a370c6e12609176e33683fd076628d4b9143b3889e11c43db85da864b11c4174842512aa0f7c491838c85d311c47838e810ff60f4a14aca55270e144a0fdc4730d0e0f8410681dda192098417e91cd2dbd071ea9c84752d7e4f8447290d11192070c3cd8d571a664e2c69241c39bde36ac9c58d84836311b4868892f062e09b4b7e93a32319015602a90ba8057071c23a806b087e07742388d792f3a293c65d81c32a863264ab594e711ca239c49788ab03f60b8465f86770f920bdc6569607197a43d4b9b81b10352030c01541fbaf3a550ca7388e71932322c0a2850d197a05940fd8cbf0c461fba0fdcc8b2ad63264aa187c905de0bdc0ca8cad0146161c46f862f0972544450087a30649070e0e3847500d607746bc83b3038e11d403581dd1af2070c22783fd06c20d2c0508ecf28665c2474041c383ba071c6bc979d197e11d4035866d19160fc44fb8cbd052a044c08b82e9038606e401284c10f4207d4ae6813f143607ec7ca47a18ec6248c4ea834b0806143c44c4295838e07746bc979d19160fc414a438da9e61c4428b87b50efa1b4a127c6870eba1d8c49186af24b6143c3f892ac83bb071c21f838d049e3a5c5278c7b08ae0b140ee836f13d21c34ab58c99197632f4bb187772e6e239406190d1140a1e6c02e831683bb071c1c6843f049e3a5c3d09539038e11d4035843f03b9093e23a8a1118362fd422b94e711ca239c47590d112da093c1b78c4f0eee1e6c07781090206458c61a9589140a22446294a0588ae539c47290d1058a0c5c13888eb12da239c455887d2e6e086c067816b1056224c3c287510eae2894435c35d0b391e16b538f1b0f09093e43e8475184e281486b8c531cda093c2068e1a871b071c23a806b087e21ac1c68ae92a722bcc93e925301de04440ca94e70a42239447490d1125e20f45898b398f72547a589d5391626355c6a88d3321ee3552589c79b1bde36ac1f595830f46547a579c66d18f632fc64c956b058a5d8c47388e910fa22ac41e958304361e8c0b297230e9a1024ae596a695d319b4227843f0dc60ff4ac98c7b197e32f4162859b1502239c43e88ab124e086c10e8165017e47cc95787a3049a16dcb5384a70e9a15bc32f954925510e360e38c1b17ea115c540838d11c923163ae82d4871b43441c68c1a85b749fc16d486b838e11d4035843f0f4254e423a96bf08ee239486888c52a7249f492980ef032a21ac571cd250f363612435d53915c61e6c6ab886b1a652b8e6f7886b1b552676473887d11ca434440b879b204e3492462d53903bb11d4b5f81dd08ed1e863d081c72b2631ec23a806b1502077647388eb12da31ec65d81dd0eee2314489c587214a1cbc65648c5817e1e243a682df166d1e8621f81c717ea306c22b8a0508ee2394868838d989e1ddc74c41f58ad615b4260853b0049077643e973a838b59b40e241c783ba11d403581f5038e0b86170875d0ec6141436787b115350b86336972329e608543db877d0dbd00ae1a580a10812390c7528ddd005a00ac01490051e820b84161838c838f10fc0e3845908ea5afc23b88e511ce430443e861b1082205c3d095149083188caf587ef8b4619b42f08e1f1ac11e8623a96bf08b211dc07788e710fa391c10e461bad7e103473b42418f6a2bca0e3c66d17921f543bd877d038e0d84185861b0f421d8c28241c788b2539c473887d11ca43040e3822b0cf6313c7bc8816838f1164a7388e710fa239486080ef0fde071c12041b582d606d240bcd8521ae37b23f7cbc90efa1dec3ea91a90d06309c62790d70cf6314c11485a3032606544a0861d255a45a440b85048767071c17441f583ba11d4035843f133a11640fa94e711ca4304115867b1b560ecc6a841f583ea1fbc1f589128fdf231422c94e711ce21f410d81650fde354433d8f17032a028420482028fdf23143868a8910fa086c0b581751c962ce4082812b0142102485d8e9083eb1164589847711ca43040fa822b0c8619ec46c8dab109a3542127cc351836213461341f588b22c4c23b88e9107a239c460887d11ca2324341866d118a2ce446c8e4b21ae1f9454486230b4614340b281732d2217843d196d51082093c082884d0fde07d2420cd510cf63c5c0ca92490f7e21046a3499d83ba26744f488c4933b1164a7388e521a22f243b687d5044223147bc81c71f8e0b1418b826d08060f6a447c10b0eee5804447921a8bb71ec4740850f231a456c145830a884f0654174c4031e750a561a58403066240a20eec45908ea01ac21f899d052a0ba42138ed703ba0f84ac4834b0142176cb66822a8bb72ab476b845901de203c2ed8209032a4af2556c4592bf9203e238844f29921694b0c45db8c66161ca50821c83bb)))) (q (q (ReplayFast.packedGroup 6 0x2f243ea877b0efa0ba40ca8f732ece07ac20b8dcb10e221d42d1887d118225b44a0821706fa36e416f95d685d31f543418c4107e611b413e83df06b2109481082e91b950c961f98ce683f721546e341cf805612240e78cf91a1231a466f904d22ba0d34248874907c221ec86091a719da5cf46738d14839f122401581fb039e070c4128467043e11141928de31b4a19ec8d3861b11110c96a178fb91b561a0c22e819d27d2238210fd053196907ee6bf942f1b09073e0158697038737040cbd42f1b8d05566e08d3f1032371a0a5c43d213e23a44398382821b115449a4083871a1c443ae87630f5e143c369402b81065e74015810d010613a4684843f18d233b422a874f22ba5d8c68a893511ce0b84604887d19be2104b63410d810613a40158d09087e043408c86bf181246740ca83f52ece344c127969b0c22337a086c02b18d2020c2748d09087e043466f85db05c23024abf8d14821b00ac2748d09010631a48ae8459087e0fc423d8f1711ca239c0ca90c110fa08ac86b80ef1a260434604957f1a2a1a0c3ea85a311b20c92086c02b09d23424041843f18d20fc48ae84271e2d020e015810d19da333c22b84e91a1210fc0418c0907d211dc47288e711d6232443e88c112da59f4689814b19be5a6c3a68a011a1d052e22b835b073238743d18d152cda34041188d0e81070434041957508e61a1c0158ced199e115c2748d09087e3a5c93e92532caa345468780ef022206540db87770a42037c04a87c90296337c0c081fb1165052e68a87c907c624f446688e91311020e015810d087e31a46768ccf07d6020a086c02b09d2342466784570cda10fc0868c090296337c22783f508f2281c47288eb1a2643044b6969b1a1e46941188c691a0222a42c384b92a924adc2b4414b88ae5b0a086cccf08ae10fcac98c69043e11f2041c36b1a1d00ae0a5979d032e052c239868702aa54e401581df087e11d40e1958908ee2394868810d0bb2020c227820f01de044408a81cf2d364614aa485530ab2071c55841cf9aaa1e6c6f6408388ea077c336958908e61a1c107919d039e072c06f80832d36461429d8553038e2a0a041d19d2a7217642f4847711d625b4473887d11ca4344107812b1b5a35546f68b43058a1ddc3cd8231062e040c0848ddb04e2161c30680a5043605b40b3882f109223fc04184db1d690d7e3dc966c821b10fc0869252838f19b43dc8187098247a2086c47503be5624227953f08e6083c0ef9523001a0654a9c85d908ee23a441e887311d625b447388ab11ca2324868844f06de19b40e3969b0e9a1d7416a843715620d64028810d1aae28046f7410daa7238740f58d3315c236ac0b68167058a1ddc90d8785020604320e3d5391b5a35546f882c506be3c443d197228387065c0aa9539029600ac0ef843f08ea562423b88e521a2070c25b80ef038e2b8a25bd53908ee239c43e967d11d220f4439866d08e61a1c107919d032a071c6c391850a762a0c26081eb02ca5a448a38d7709331e8ca4941c7aa72447a0e1d53908ea077cac4847711ce04ac0e1861b1b11070ea9c847503be562423b88e521a2070c0ca81a3233a34cc6d580ef0f35070ea9c847503be562423b88e51192070c4748873038e0e0c0f581ef00a62b046928d6502da059c08187c9105e0bdc8f6419782961a1c0aa9539041e00ac21f84e91b4a352c1f482c5096e3a0c47288e711d24344464887d115621cc0cb967d233a379c335969b2366515c1af8de90b46198493387412a121dac305942a86bf382470e816506b212620aac14b2f3a052c34384e900561454336846b041e10fc1af844f06c24aa4aa4866105b6494c0e881c90b5a5a6c783875d124602bca8481550e423b7c23f4155889e19b4343820f25525524330925303a207242d6969b08d61d343dc836111ce22ac1fd815486bf0d7c22b85a181ee34921afc3f508ee0d7c8b18e6d01de26721afc3f508ee23a443988e5125e434447383a923fe2b046928d891b0a0b1433b87770f36040c18b80ef021246740ca81eb02da059c4178837114249742f986470b420d7c41a4515887e14546a58119041e46740ca83f5140e11fc6f388e711d219ac4558873107a0e0c0f58de11afe0594b91844f06c24aa48d982c30931145622b83f5140e26246f388e511ce23a486888ab10e6065c8ce8195070607ac6bf816506c25a6c78f91b2832f03bc3cd8de2829700ac274814b032e145230dc16f0a1914560ef843f0a2a186c170955d03ae0d2c7a8461baa86243a28ac1df08ea186a25bd1ff1afd065e0a5802b09d210fc0cb84b70a2a281c5208cbc8a2b0b84336845929ce3b5c22c844f11ca430428a44b7996a55fc6f487d51d9d065e0cb80f71915065e21f894307ea077c22c8477032e2394473868317921f54860887d0ef61df4b3e88911b0a361c33d85a3045608a44a080ef032a507c8b48324832f10fc4a18ed708b211dc3fd88e511ce23a406180cf218221f441e94bd045608a4b3e8def1efe2d240838195032e20ac47997a301de362445d866d1246235c404880b29e6255435783c70db212fc25b8faa928732d46bf889188b25b0a0a5c02b03be11d421f814b2a722244ac4847711ce23ac43e896d128631ecb3e8cbd2d361d3465d8a018eee1e224eac63b1eb5250ea9c847503be562423b88e71156) (q (ReplayFast.packedGroup 6 0x116c6e3877722261e8cb5f8d71071a110c1ad8ca50cf6042c25d89ab060a0b0c12696d5084222fc32481c2838f00ac3b480e12f0e00ac228876901c2300437a88251a7e564c652845f1b8e042c88984e91dae37342368d71097626ac1828431059a093437e849f038e372c26d8192838f110c52a81c7124a0f84860942889b7100c14292a289770d44015406b80560e2c03540e78a0a145426d80e700561da40709787071b49f492981b7147e1a1c01584732caa3a5c228876901c230043369113041e4bfcae384bb28260e3409f8a7a89771dfc3c940e7887e00ac37a84750d0e444c3d184510ed20384600866d189e306c61a95891312239c47588e9118225b441e82311886161c962856d0df612ec25c865b0a7614e46299583150e315461380e706ea187426f82148a0b145426d802b08a203843b48c010dea444c3d1866d087e14145fa8c992ad632ec63d8a7f11d623a44b6883d0462244c65692c50ada1bec25d853b2b0632fc31480e715b24fea282c02b08a203843b48c010a0a10fc015845101c21da4600853f2a860b5c09585591aa22a646998fbb0cf60fac00f879d1e2e23944738195218221f411581010aaa3554b41821b02ea179e00192d28aab1a0c2aa4559805603843b49787087e00ac23a845101c21da460091130f46550c2ac96bf0d061f94a1e836b11ca239c6c290c110fa23041ad88790452205c0ca85558aaa492228ac51509b600ac3b480e108ea564c05d8c1b087e179c4c497872359179e01595930176306c22b866d0ed2038434382db189e444c235820f11ca23ac868896d0462310c2c392c50ada1bec25c84bb0a7614e43de928f039a127c1b082c316391456015851509b6444c01580bb09d214145fa44e9979227a47bc84e88a2b136c01580bb22261e8c3b4843f0a2a32fc63d8cbb08ae11f447388eb124e25b41188913195a4b1425384b9197a166c2db4515805602ec88987a30ed203842f3978708b2038421f8d2507e23e4447288e9218220f478a87eb01de1cbc28a8d468bcf00ac88987a30ed20384bc385598ab2173e8d2810b111a430445b88e50eee5d922acced701c210fc6c283f1217e121447480ef107a1fac3978dd90a2b0d440e7450588b210fc6278c1b2b024692274d41325ea1dfa26dc47500d512de41689790f5910ce227960a884f044ca0c440b8c46377a0bec36702fa4d9a202c1a3136910061358df2871b037c0fa437d814618bc10641d1aee61eb20e5c4052799071e0bb87ab26ca29520cbc4450eb2034c5599145275d00ae0cb802b1f4e33e20cbcfa700560df40cb81c7088a077c035844f041e3a5c34384732f3a564c93e953f1b8e373469f8d9501de1ddc3e482c508b600d424088092a3238d44c68436838f00ac620837d032e083c3438473088a5e7493e92532caa34fc0888195058a50d46e081d12b120e34bb381cb06ea372c06f969b230a154c0e343e390125c6c287438d9a7e365422d958908e63104227820f1b9a371c0d186772ece372cb4d875d071a0d64346438d8f92068c70e88cb119e20d449b86470be9074633684730d0e113c10788a92a92494c16d866103a207242d6969b1e0e1d7449180af2a121c846d3437d832e0df41c683b391a249f21c6c19706fa00ac6b8979d005611040cb8d3f058a34fc74b927d2b260b9c6e38dcd01de36543bb835b0f92116c01a884f101238d21becfa7005631046b88197064b0fcc133d25303f7065430841c3a28615fa0cbc1c3005633e40cb96a9038600ac67c93370386337c0cb802b19f231a40fd866d279a100467683870e0e34520fdc1c318d2401c68441c3838607ec0cb802b2d5232920e1c1fb032e070c0ef90bd00d600ac1a58409217a113c2ed847105c236546e68ab71b961ee40c283a72992203c21884330226045c558421f86c24abc1cf81650f46275a0fdc197005607ec652844b1916102c1aa8f95273a0f9c64c41fb832e070c99b81df005601ac6b881fb1b2a0e1c0a28dcd1b96071631185a304821a0c36f85050f9a1ebc0e241fb83be01ac20182b68387065c2e781c2839f02942c3814c838700ac0fd8d3e832f00ac0e7819719f231a4604882508ce46cc6898171038633b422e819d156e3454341881d0f7e0fb443741c3904a113c1a24197839e070c0cb88252366099c5fa8cbd23e205c443f8873122a1a0c393821e84cf073c0cb83250d061c9c133834d0bcd099e826826686a706741f69766864b073c0e18197064a20948d99345153a3b645444325904a46cc2448c3518a619b43838c44832f070c0e7802b188232946ca845d033a0c9469f81971b8219b417095891b8e3b5c37c8dcd11162adc3e495f1126639f46e581650bf216643dc84cf0bca12e46dc41978056065a192c02b03f632920e1c1cf089e0d4c0e7802b194a070c6e388551a7e0ba63368ecf07f6248c1d99722838700ac0e141cf8056073c33682e919f231a46048cdf0e4e17ec33787a30d2e33b41c691a685d3073c336802b05d20c946b88c8b184e359438385fb1b1238643d1888b107a3c42192c66d246e1c1c2fd87a3064a2fd464c816f073221dc48a43258cda17ec3d1870706fa0c9435a8daf071b2224460839886fb31541c38c3485d300ac17486971ae10ba60e7802b0d2e11046208ca502de07ec69f8dc707e619ec1928dcd0d06) (ReplayFast.packedGroup 6 0x83caf09683003e02fc21083e513da19c433691130ed21e8c3dc84bb0b3616dc253856f0a5e3bbc20d8eb689772cfc6974421966a34b21f2cb351a550a1e22783e5050e332c3398eb708aa5c7c66183e106c20fa645481bf1c0e4a648ce428788ea501485a950128062bf41f08671050d0f96b5d89ef17ed0f7e3bb87c92d690f2e1e5847506ae113c1078f9d08e61a1c1e7925324fa549445480b92a464934336803287ab0e444f643cb8e960cae107832a87333bc434943918ce22ee21c7c43f1cb50e362f78fd487130704342862324921bac4b4437f8d1218ec7f7432b88e61a1c17aca2324a50a1e2df815c8477096c226839d26b605943d1827a8087010c01f81488133083c23980ed24b649f404c9252845f0d6c22d88b50ae107ee3348a1a82ff14bc253838082ab04fc93e4099866655f2046c00b28fd01ae04c808d004900ae0158155226e00ac0aa80e10ed25e1c0158155222603843b484bb060a1bf44d582cb059a05fc343847308a2300403581df235a071c0c982fd14f6312c56e927d24a607242069575057e029409e863b20ad071ea0987bd14e21e54a84417f8056055407087692f0e01ac0ef91ad00560d44883802b02aa03843b48351060a097c4d582cb059a10b42188a7b08a2444c600866d093e05fc0c9828525460f7c15494a5029105fe3de82db0cae4e3c2b785870991058e0b18a3f047504e609c927c82ab05540e3802b071e05fa0e3c02b00d6077c0aa817f167e11cc343835104b6114493e92532caa071cbc3923506061b5c16c8ee5074a1fcc59941c7a4fa0444343835104b61d7c3b287f10fee14f45998ee1147e3fac367809715865db4a84417f82fe0e2c015417f82aa08bc0bf806b03be00ac1a382c908a211c441d958903ae55740e38e0f2a1a54dc56241c783ae2ae20bfc02b02aa08bc0bf806b03be56241a8822503f6071a112d66906a2096c2288805100248d4a60864d0ca61ec4ae3881f103a1c7405741fb80d600ac0aa822f02fe46ccb3483510ebe0dfc0fd87b1061608943819271085a28ec9558391220908960ef81d7071905fe117806b03be5624015835102aa05fc0e3c25b08a2329464c954321461764b9b88e7197a02fc43e87b9220a42ac218963482ff00ac1a8815504b601ac0ef8451065619ac3dc969b02fe0e94215843106ca0d8c8828ac30aca0b64143808b05760bf439886550c765ca20bfc02b06a20554195969b1c2e1ee403581df045e562412d8165030e05fc1cc83890796035c17a82d90fae022c4098811101a47f4561828705761c643988225283e071c00888712ca621f48558d3e844b077cac48224879705540b2802b06a2385c335806b220a3b94270822487335a6c3dc835114ca4d6c16c836501162b0c1439392865701ac0ef822f2b1200ac1a8815504b611441e587f12cee1ec43db978729820c0c05f80dd086a0e6456f819d06560e5c1ea839105fa1cc4341863d1c210f56143895b13fe195434196fa879701ac0ef822f2b1200ac1a8815504b60dfcbc3933f017e2c2cb1483999b2a550cb9b439180560d440aa825b00d6077c15d8143014a18f47eb437f80560d440aa825b045e01ac0ef84510ebe1d940fd837f03ae2c2c34186cf15360e94561842b06c60f2c17e965105750dfe03581df06fe3d7c01587650ebe055403581df0d9e2a6c01a8ac30fb63d6c7ae87310c790e360ef837f8c6e3d6a195c45112ca2c2c7a941fb845e01ac0ce81fa858738fc8d9966906c2114416b825b06a20fec7c092af1f7a0e7c3d884cb1f92528c449889f058610b456f828525461c5c15c42c386a21144181830115860374380828523621c947c9425d8ca619643899474845f0554236802b097608bc21a8b34845f00ac70b832a844b08bc48d95f108be34fa0fdcd3304ba32620f6c00d24490556015838b02aa07ec03581df235a35c40f68d9506b600ac1a382c900d6114423887490722101443d824d1b9a4cec1808ad1194907ee0aa81ed00d6077c8d6802b068e0b2422881fb08aa08946bf8d85003e10fcb9b85d911ce1fb405f8d8710fa24446458c011c2e19ac855811904aa2b540b28aaf2d4626f2112c4552d8601aa0fdc02b068e0b2403581df08a23594b6184172a860e44107811904aa09345578ad1060107b605d802a82ab05540f68d3f00d600ac6ca81df081a35c40b7844306b6116c1f284510436051443d887f1b962324461866b1c3a0e646e687a3100e1d7c3b286cf044a07ec5344225994a067470d822483db05540f682c286d73b9433042c380d635941f481df005610341a88f9484bb369440c8daa83db0554368806a838f168c46a861c82ab01ac0ef802b235a05540e38d3f1ae237046e38ca50eee1a1c16d816f282a28bc929927d06fe37340ca81c90cee28fc9a8891d10e607b403c846d08a20d4412e8f3d05fa506a0e3c06b038e03dc6bf41c780d6168403581df235a05541618d851916071c3bb8e6d08fe362447286771d650b0e22b855a82ab01ac0ef91ad02aa01ac22c836b05865b0c69242c391220b0a1b5c2211bc635fc6a5843b06d50b0e40c8d84845f37bc76b8d57045e37a20e3cd871a4a115c2ec41c3885a10c420183d481cf081c10180a30c6501ae03580e7005603843b486f5104a3104bc3802b08a21da40708c010dea209469f81c71b2a))) (q (ReplayFast.packedGroup 6 0xf3cacf8437159a2912063c2d703be35ac042c6710d2225344b6885d128e450c07e877715660b0426a878b0f1215fc8c580c7024e021436d853709950f960608029048a0f941d98ba087cb0304014824507665aec66943178f3e0db2060c029048a030418b8b5507ca2e8218bc0c1005209144f68317183e308c3388691128e450c55a913718410c5e060831707cb44dc1fc43178d26251c4a6896d05da450c868824500520304929819524fa03bc55289ed0ce21d2c34384731ad654943bb95230a2a15942c08dfd0f160c641d487c10a6e1b6c92e81eb914e1ada060c687005209140608b5517421c9c1fc40c1805203041fc80290d0e091439381dd99a650146b540c197f23884611402983d60304014413982824a5ca8440c1881208b4239927d2aea494c08885210d0e59540c08095041a53c409c81dc805311cc014963d0052091406081ea85f346cc0c2844d05f1030622680c1030a3a5c28282f988120be44b24135889a0ff49cb40c19d2e0574338844d07ca03045d78bc30f921a2c4a3892f0a9e536a060c671298a251c49780c1298a25344b6885d128e450c33882d703be04d49fe80bf01960c5c3bb8dfd0ae21e2c8c585370e5a0004265c97d0eb50c5e2268dc31b761da4204825b29c608ea060c0ef01fa46746c78dc3032a5a82014c1eb076607ac1228e9702ba19c422783e500525a6c3a680c109962f02060c4bf09b500a60ae81df062e19c40148b81175e2f0422d87c90d16251c868892f0f3656a487a40298ce2136c71090ad01fa13543bb8a6719c24ff44a380290f9203048a18555231606a447e44dba80633ca20ec7770ce61a2c4a3894d21a2450c4b68ab30b0237f418c878b0afe0194396872f0e5614dc48188ff08b6257c3cd875a867f2f044b78cf2862f2f0c11bcb211b8507ae239824505ea3cfc0f5833f24a6065493e80ef046e137c61d8c3f0eee1a2c59f894718521f2496e423783d6285c1fc41eb88e63cfc18b81eb09be494c0ca927d022203bc3438473041e30ec5fe8c3f032e1ddc61c868b089e08dc4a392a925ba0cccaef431783d611cc79f84db24fa03bc61d8bfd185219cc22d879b269622e20f5c1eb07f249f408892530d0e11cc1078317089e08dcb4d88c525510c5e0f583f924fa0444929868708e6083c227866d046e0d8416d81c9021e592211bc66d089e5954107800d1dc2552455841eba56a136c01985e90256051c239844f046e19cc0f5868f123e0c5a11bccf31b1e08dc6e1433f942e00ca18fc68708e6083c076925b067e107218bcce123e236420f5c6730d1e252c4398949124e21f44a3914321a2116c18b8cf507da1ddc0b8967b0b8a07c40f58413005206548ce80ef0afe160418f86451c6213c42dc431788b619cc347894b107a252443e894721a20b14222973b0436033c06181670eee0fb46fe83170e9a1d5c3a881ff144a1e8c3e187e689d3196c2d0423787da08da1e1c2632de50bd6274868708e6083c1e1874b05e9168633489830bc915c62b289192159159607e857e8ab712548f845598bd61d1c4ab4555928e2524497887d29b614549fc8d0a8a2b03f496e44e98d0e11cc107927d24a659541e79525130e13a405c8357089e4aa40ec80330cda5a92282c473041e03b492d948f0e3a0b344b544e98e96270a17cc7b92d360be4b0644d581fa21848564237888a47c4bb3887d032a252411b866f0d1d12fe3bb8dfc848b091425f84d52b26129468b44d5848a12fc6058d1f0ce62d8225fc24509aa3a5cac98457050e12fa26ac245050e10fc22b8e69184512fe6c18d5f0ce20fa61f58a78806f130425f8036850f19cc5dc4245850e2b5c1f4843f048a08b4239868724fa595408881810d2625244a9887d11de087400f80bf1a56034c5cd8cc2848b083c01983f91832304ca62894912a621f44778745003e1134606847304890fa61f484730d0e49f49299655022206dc06f818117360fa4116957524fa04449298521012a2ce401381951d2e10fc0ef812b0a0a251c4a48953125e21f4477821d2156007c6988d2d150a330c6978b25018605ac26a8f4f21763a321f4c43f07d214144a4895310fa23bc10e90ab003e02fc0b2851514fa19b42278687041e13a416d92a924a655240e496488a2b113c3dc8b5f09d3530c60643e989b6051c28a83e910fa42acb3e84e9181a19cc780451593de305a0a3c685041e051cb4d85532309141634794c50ce6353a274ce6718290fa64738949215a30548518d2c828f113c3438473041e1ee4b4d8f07230a13a4b3681470eba14ec0c386090d9e0fa2274c66d09d108b6a0783fd037e28bc11644e98f725a6c2d18557228d0cfe8c28539067d13862c38115147e037c53744df8ce2261226dc3fb0b7d051e343820f230a14ec29c85a30f761b3c53581571e52061c0a344cb8eee238c3c444bb859644321f4ca8306ea18742d58a3e850f2b5c1438b8d07d233044f686710e961a1c1078689087e53144a3894912a621f4477856321565a0cbb18d1d02ca02fc68b866d22261da468f82db23425c7c4f7841b07c2302c0df919d01de261c57c8079041a108469085ad2bda3bba210c62f1cc10fa656b8287171a0f2ea028d1e850f2b5c14383cb087e113c5cb867323422d5c1f2c36107fa0fa2143cad7050e1a4c4a988ef1292249c43e894708e6) (q (ReplayFast.packedGroup 6 0x97e07e8d23005231ac33a868b129221f4a6c8a5d1a39094e01480fd04775e24635421f81fa00a46358b8d043e33044f6823b1a3209ec4a390c11c6e0d3c68b423b81fa2e340148c6b08b2097a10fc0fd0795083651c8d16802f028c00b40fd80be5aa407e41c7830208320dac447104a119c12e895706c2101c2488a472dfa1f4c1418291255e0e7c0c082d3061505fe222973b0186086c01881b481fb00a402f81c702fe5e2402f8d3d298a251c4a490c110fa22ac4938e371a4e0d841fe86e31a76166c11d80fc842b21f42a28541043a105443140fd80be349c3718d3b07fa2a2c227867503be331412984452e76086c10f80bf0062030c0b2824d23e61e8c2db84a70cda19d410a841908360b8c07e92b0842b0594a1f96db032a000c14b88d307ed05fe6378c79089e19c410a843f298a25244a9887d1156249c47790ab2d06007c0b280bf18da47cc5cd84090dc61e8c62b92af18ee539c436824d0b36106420d8c7305c616dc958866d02fd08563388b672e3e0f841f58c6d06c21b8c63b823b2806315a0e3c05f0052071c10a42539a6e125c66241c780be077c38689e904a6071c33a868f12a623bc4a4887d06560b9c112c40901421cf41a886512726535c11287b11c750cae69c805f0e1a094c4f48d2708ba50fc33a8d3703be071c02f8497198a1c3469d868f129a25b4485894910fa0cac69a86290e7a0d44827432b8e5e12a43c5857709ed071e33a868f12a623bc3a581c708ba50fcb6d805b034a254c477801f129a21744a4891111562a2c69d8b91198a34dc06680f10eb2573c1728137005a20c2161c43f1545094e4f4867504a60b0c69c8d2d05eb11641f442c38d26254c47782f51a4e117416142f5942e0b9e00f81c6858719d43498947218208ac0808229129a25b44a4887d0e1a34ec69381a50586331439e86f485872a2c02d887d088a5cec10d80cf000620dc42382a91a6a0b0639795d70f161d443ab877310d6236a154c12b03be13b405186290b0e020475c425393d21d2c1298d39094a34b2129c693128e254c86088ef038e47445c88a0b16f5085663789e918da11541f5821480bf017c1548d2300be302c0148c6b2eaa345c0cf82530cea112c4128d1f11ea0d145c642a980be302c1da8a5d04a5097e9ff8d1e84a7017c60589ef1a3102ce05996ce848b42b463a42159df629e20e3c1c71a4d031e0d7975280bf072c02f40b3910e42b202fc02900be02cc01980c707f230645f286710d22254c25088ef035e085460683fb1f120b0a059ca17089e02cc12287b904a631bc6078cc50cea1114baa868f1a4e25241b0887d2bd6529a059c2450f725a6c3ae8e170166094ebc48ef68167113c6378c0f198a19d4222868f2eaa2524693887d06c24aa410d80b32a3205940a483a5055223e2122c693128e25244a990c110fa23bc1228ef7215239d410a4245981e33148f88d3a842b282c5fb41c79416330a02fc02900be27b43a586891dd6056406383f92f122f920acc25b05ae14fc50787690c6e3f9c7be86e504a6225c4b0875b0e6e1ce410a8a031fd21c7c0eb880901830dec7e6405f8052017c34483570bd2243422787b92d363e94344802906ae17a448685af0ce23e74060863b07f213b429f84b91e0e1d747cb86e7095e23dc4bd87ad0f1e1f0405780350e2e1f4c7cf81d70fc23d440a3d71f1c4d017e0ae83571f3600cc3448f9d005f14fc09285951e0a13b428f85070a3a14447478f991f3e3e5c0298705005d00a602f8147048a00a40ac81c71a31056695a8158845b1e8cbb5415988e61a1cb2a927d0222060474b8d3d045a349c3e4867124a6065469c868b128e24bca6d85f5266234ec2cc8d350f7219ac31785e0828f00a4122805f028e34640ac825e84f742b468f425f848a00a402f8147076634620a3d6a91722097c69b80cb028e27b4338868f128e2524497887d0432059409a8d270f924ff4077919d032a536c17c8d3a828f051c662425f938e051c66289ed2226283c34987a31a76252c13d883d02ca04d4aba8d270f92560c3f183e10e521cbc12d955b1a69051eb5d8b9080bf00a412282c1028e302c02f8029048a0b040a389c71a31051e0a3825f018d051e95a8147142e33120a3c687181e083c3448445028e34f43388693128e25244a5892f10fa21cc41e91f1043634ec0b287b905ce2a446934147828e34e42ad8d3a858300a417a8c0b0582017e02f8d1c8583271c16042e78cd22cac7048f110b3205943d184e90cc10b06014824517223464160815d0ce2500c1958cc485832e44349894910fa1d2c9fc8cc4818f303c02f8d3681832d4ca018bf68053091401480c1018e071e41282e6818f494c0ca927d01de564c74b8d6f1ab235ac33883de8183030406381c704bf00cc4128e64838f271c06340fd8a5e0e02063c473018200a41228c1f01fa031c0708d6b215a252c41e8351038e35bc22891130ed226ac3d18a7b060a10c416682cb1e22097c6ac849f039a2c441ec41c786a2038422891130ed226ac53d8305059a0b2c12f8375038e1b3c53440c781fa334c6b587770d2612fc4a4894d0e9a21f44b6973b0f1602fc16f872f018e2cda07ecc1f00be35a2063c5871acd0306014824501820f9406381591741031e1f280c1005209144f680c70892564c92981b708e61a1cb2a927d041e) (ReplayFast.packedGroup 6 0x19c40a7868f128e254c86088ef00fe38dc195414f97d612945f440d988b2117461440a997da53645f14093888a55c4b9d40158126005434491b3160d005604980150b0e3f8a049c36f00260ba4049836f00260054238844f0f723c1c17083e3069600340eb925106de02a400940bd859e044c29d80d9017901ae2c3806b029e054408b80de830f161c8d54147822e0bca054c4271ff6037c01284c1030e025cb80409f8ce224c2049c015073e1a241b780130696243200ac2d5236600341cf836f00261a241af809305d2075c16a87b9147a0c2c4ea85af09da12e47aa80a91e9a0a8c15380151ea5024e16a969b0eba113c78387b906de004c238800d1c2e024c49192a90f660f8c16780af05162bfc887833a81273e741b780130d12113c16a8f070f720f8c1cf800d03ae494423885af0c7612e413f8093028e0aac144850b06e9024e04f8092828f09fc1f082d5073e1a2431d84b906de004c1af844f1e0e1ee4b4d83e3147a385c3ae800d0502051c349894712a64304477847f00fd0a0625c8669050250dc05785270f66154c40585d2828f0f8433882d50cd200341b7801305760e4c2f285990caa0f4c34987bf128e24bc0a385f484ff0e7c344863b06de004c22782d51e0e1ee4b4d83e3001a075c9288e170eba11c41d3809304fe0a247cd40938126147c01282cf0a7601bc8d5427f857e0e0413f80af004a0b3ca9b439f86de0b840094399acda0e5cb4842d58d12003416a836f00260d2417082e90c6e075c7ad815d06171a4c4a38953218223bc18591c12986389a185c671061601fcbc4940317c50c2e4f78e2685ab0dbc009868905c22432132c44f04ca10da149c50d129107961fc803305520a0c4368c0683b3078c0f240159ebe1f847ae400d802a0dbc009868924fa0464006950e80e71cc439980ae802b0b542f4836f00260054227868708de083c86688f124a6046c19188a913410056006868905aa17a41b7801306be005408c9678802b113c237820f233a0e647c39261086e0c2c13283fb052625dc1d281d92c820054039954b05764a0cb4d42938616098c149876b06765c8c404877d0a1e193c59e4265889e3ba4132439988620d84557400d85aa17a41b7801308de083c227839905d249f408d811d06462ac400692528733494c1b780130d120ba434382d50bd211bc006952324fa128c008839912190c2e3db87b10616143cb3943398a1e0ce21ccc6690f7213a4880438185021cc415f437b8862160a1bace931f7e3f2c7bd84f1015100de2d1820f0cd25e5429c803685ab0b541afc36f21fa004a1a7c4470d610d161a382c9089a515203ac07502710b9e167910c85ab0b541b7979d00250b560ae836f00260b8401940f981f22d72148c9470d25004e16985e91086004a123c447158d087e23384470cda209412e93d70ab2248c40d407f97d638dc61440138052017c169801307223b52016c9751875004e00982d30bd200a434483f902b21bd2009c029089e0b4c2f4805f043e0b541b0846d00260d5c09583fb048e0fec23683610bd21a2431b8e29255200b401c91b11d124abc153829107ae127c3a387432c8d00b61fd8fb11eb62e3c148829b053a3df474a8fe5005a1b8403f401380260b5609d845f2db619c40d78bb91851087e014844f05a617a402f834506c211b4009835707f6087c123c66b2d361ee41d394a7073e0a44b7e83d7048e1b2449188591dd24aa210fc67105ce1a3c4a4895310fa23bc10f8c5d23e23282009c46d06c2113c2f48689121a385c335969b25521d0ca8c82d51e0a004c00d81d516021b2449183cd078e3ba21a2c05f00521a2416985e903ae0d3c1af83f9068a3d6c31d85871eb10d7e3388bb917d50d3e2f481d70d120d5c4868f512d361d341a28be32b762d3a1a2c6711772389a195ca0b17f50b9e5f58be308ae1272169c1cb005d0aa61fc8c48852f46946e1423b87f22fca017c05f047600bc11289751b890a0e1fc8c3e805f08ecbc4802e84a72cbc7ba422588be159a017c05f047600bc129822500bd086612f973914ce3a740d290ba82eb03440ba821884bf39746d84225806619d4347894910fa25d46dd82251e11094e33a868f129a25b44ba82531b865a6c1af874d2bae36ca129c97515ea19d4347894d12da242c4a4887d08be50fc07f96db00b6094c61d89e91b1e097c0ba8003108e2bd40d28839120a04ac15482ed1b661374397853309f5097e10d8219088a02fc5098cf284a71a0c33a868f129221f44a390d108be5b6c0ca967b2eaa104c6c7836109c908ee014805f0476328c1438cb88477017c56b802900be00bc11d82530d26252443e822484a71c346508c5d088a28c47718c9f0d1e12fc20e8949129a1d443ab8103021221f44b689e92e76086c1768c8d019e05ac7f6859c847700cc50b823b2e8e087a11dcbeb18ba11144cd967b19425a6c3a684bf193d087e22b94e708fe0fd45f1402f8052017c017815d13d2087c22f86750e9658fca1f82531455087e3a5823b043e3e8462e42538d2246844a9843d11de007c5bf423b96da0e645b2421f8d265c7c4a98eed2c7100be2a1868902ba1d2c1ab8f9d005e3e6a02fc21f04760e2c02f423b81fa3464014823a841b4d34bb1405f81fa094c68c8cc1005203f4635805f04be1a4c4a390c11c6e083213dc66b0e0d))))) (q (q (q (ReplayFast.packedGroup 6 0x21f4477814728062a045b6821f2e0502061b7806705a619c407e845f010205ac75b82c52c7e43a45e0416b80460dbc03380fd08be0034b6d8195036902061b7806701fa117c01182d30ce20034b1f96db032a06d475b8b808047113c1b7806705a619c401480fd010253144a4887d028e008ca018b6d2e062094249874d097e2dca0a3c36f00ce0b4c01480fd001a077c5b2808518c50206338845f0102031ca01943f02162ed2040c45f2c7e5b6c0d78b7e80cf0034040816b00cd045e633963918b619c47a140238ce21a4ca01895300462daa033c00d010210243718147022e019c3448b0d0d2616544a489531f5e21f4477963927f22cec5b541478102051c0b5800c828f051c08b808100ce46cc51e8671030a500c8338b6c830b419c62e417f845608a402d815302f221944158ac9035e2c1208bc00d0102045c0b5c34b081206143dc969b29920e9cb0683a108560d941b182630a1e495c2138ffe828f00343868080822f02048d987b90cea00340c28409299258341d0842b04c61a4c4a3811721821164854822b032a0f8c0778203067a0a6c1a04117822e0204006870d236628f43718947218238dc83381c7175d045e148800d01021c3437190c120ce0a9a074cce1018e33da040c0e900ce0204632800d21fa317408b8c670d26251c4a9892f11de007c1448c5a822f019c00689e9094a316a074c6750b6219d43478947125e020400690fd19ea03a467b8ab705123382074c00d08121a2400682e1010233c40a389e919c21174b6d86750d1e251c860822b129221f467a8175129620f44a6890b122203a43df8116828f04ac06580eb1dba2b6c76d4117834a065402d817514ce37fc08b83bb19dd045e3978e9d09521fa47e28535018a1522074c081001a27a4670845d2db619d43478947218208ac02d82e119e21a0c67a894d1216252443e81df07a60564679876d0202186431482188103020403380e9001a05ac08b89e90bb61a4c00683fd128e2524497887d29b232cc0f28cb0822f11140068689192a21b464882e10cda027c64b94030d1e3adc2cd8b6b1292254c20c841b256202f443e88ab11de14bcb9d847f017e0f84050834b02fe161c0e78147209215b408b8acf086505fe6498c970c66323c48095da82d711142cf408181d2019c00690fd1942267c64e82e11946027c3499403128e252443e973b193e033c06180630bb63232031c92f16da166c51881df0f9258b42fa8063099e06a464d882f0b0e028c42480811d86380476288091dde15cc75f40e9af1219d40749403001a05ac85e8675001a1a3c4a4887d29b236f417085db1b92031c6c8416ba1fa2f0a074c675280619d434582bb04be252443e972502d65cec06180cf29b2252c41e894d1216251c497800d217a03a422e828b0356106c33a800d217a1174145859b2562077c2ed8ac91b1e088cb7c81ad02fe20bc27680a30b0e21240408e92851736fc2ed8d9281d3251c8608675045208ac4a4887d2e4a5cec05f94d9129620f44a6890b125e003485e80e9156e06ac0bf80a301de161c1a5814c82ff42f4344863302fe06ae1448d8c82ff06540b290bd0bb6362c71e872f09ee13ec2da80792e1a1faa074c947218219d4114822b00b603bc4a4887d2e4a05acb9d80cf017e536418681df1b7e2c14074817f03561e846db425f929221f4b92816b02ca5cec06794d9128e430400682bb217a19d418689e905c23634576845d045208ac0ca80e90356097c3148996835706ac14542bb8cea500400690fd00220b842ed806d156e2eba153cb5b19ed088e11185750be50a2e4a4887d2e76033c061972502d620dc4a6896d05810a261fe81e586c23b3c0f294c684c35aa4006423b8cea500a0e3d4051b1d05666708a6119e5019ebce800d02b20604033846f041e1a2493e811b089e029c04d859515620c8c81e418183f2494a0acc00d081200340ac927d023604740e34159801a49f408e811b03021a1c23795dd041e113c0ac823b04c20e741d183c506ca1edc287950907a21b0c72482bc84c30034130863484770d841974159a4fa047408d818105c203ac20483890c520564b85970082b34b0c303414784c22f6206cd4c50b364a52008cdff177d0036008836f00260364433801106de004c06c827f028e00cc26f815906be00441b7801301b20d1c13f82c9001a1a444a38949218221f403f908f2d050566019835f04fe003411d828305ea30ca06cc36f00260044344815901b20bec8784281806a3d642f78fca81b309fc00889ed001a0d7c3388693128e254c86088ef00fe2bbc06c8eb682b300441b780130ac20044344800d06de27b43a58158828f11c4ad7844d068e051c70b8086828f1134164834701c202f41a283070c02051c012427f80220dbc00983f905921da44fd83430415099661694d917f507960ca84d6829f2fb424b8be281535c946704015a15a32da008c015029e0dbc00980a904ca0fec3dc836108d2113c0f288f92c3a09f45c783c3042610d400c80110681099605480150066053c1b780130d1218dc71483fb03cb0d842278327209611a419096fd149a1edc13240a986be00540a7836106de004c234844f0152385c75d904a815300540f2867107f20dbc009846900660034146868f128e2524860887d01520fec483414f801a00541af83f903ca) (q (ReplayFast.packedGroup 6 0x6d40bf814100ce19a42398687041e06fc0de81b70d8654cc0cb865b0ba60bf40e084b90a5249f408d8090838306d40548be0836b05fc03380a90046494c93e811b028206fc2909533098206a20d9d09d0ff257320d8d5cd22a906ae36194bf1ca1037e33484730d0e083c4b195250ba61c7406f80ec835311cc3438689030218bcaee85951f5e44a457b9776834b44a457b417f80ce02a4011868902fd065e33486610a7607ea0bfd25b2a1211cc34392532b2606dc0bf952524fe0db406f417fa4b6542433486350efa1dec0c184c103261694a8885e50ff2165471541758c46168c34281c10c2a4924391820f230a14e40c9966d213a27342ab94e5084607fa08bc3e70f92569a06fc53b041e4334aca80b7249604ba054c0df24fa03bcbce959300ce045c0548d311b5233ac3398287032e364c4e38da281535e74014806701be49f408b80ef2b260f9c0bf83b3015233dc1438d0c8153116c1ad80a90c8619cc45a81751b8902a65dc80a882ff019c06f81172f3a353c34e83b31a79037e06f959302fe06941d9867103522ee467041a98ce22ee44578d8c834b05fcbce80df2b26330c696942f1a5505febce9253005206540d5979d01be00a41d9867102fe26a4662417f8ce20694521817e81bf564c92981b70ce25e7493e80df03522ee41d9867101de363c3bb868b2696251c4b891430f12462c3a684e11b1506a60148d2d138e358c69340dfaf3a494c0ca8029034a037c0d481ab88b60d6c33883e70f9206141de41a9938e331206fd79d24a6065401480df08b60d6c33883e70f9208bc1de86472279037e03395932f3a11cc343965524fa03bc9298195036e00a4088852106e2008c04a84c101be013c0d2824d076600a4221835b0ce22c8c69c87c90d16251c4a4894b11924b74455883d077a1fa420c878105c5069633889a8822f08d408a811106e207043118997022d06169a588ce82ff34dc69c80d31fa505d64738a72822f168c71c406780ce045c0bf817503560614a6a82371a750616033811702ea06ac0d28185036105d60bf8029022e019c0ef8175035206cc56590ad1a1506ce46e8028835349f407785e9005208845c389cf17320fc422b8a81058a5cdc78188e5019e030c0b490d106360c543b6950917921efc5db82ef04de06ca0bfc117035205fc0d8c3b319e905fe0338117035206ac0d881a529aa05fa0d8c067022e06a40c281ab87662f0a0d4c11700ce008c0ba81c1035606c466d8d0b215a254c4778a73035233a20d8d4052a020fc46c041ab80462ea46b18bd682eb045c0338023034a05d40c2830f19b50616338940282eb008c5d48acb2989045e0338117030a39640ba4185830a39640144185822e0704033927d030a39640d541af887e1b2a0d5c43f01de25bc0118cd90ce64684b8f845507c237e46684185887e07040c290d710fe21f446188e707e211ec20b8512830b008c5d386730d1e254c4779763030a2e7a0d4c7d501e5061623f83e11bf1045e0338185034a19c4a62894910fa435c1d98116834b0ecc0ae4185830a1a1c033820f004611d40ae86710b3653144a4895310fa23bc86b95e1087e500c0148cd7003e334433681bf284603cc9e091a10cc2106ca6f418580ce008c03694c5129221f40c283b317b90616033806d298a252443e818521ae00a20c2c06700da53144a988ef129221f42cd86710d0e083c0118fb721ae08745be80d3174a5d8c5cf81bf0cda539c20d8863284603cc2978a6282ff50146e14175804653540a3c1dd1741045e0118ba12806334a079c40327d9019e1d9979d01e63a5c033810f9bd6354c1438dc880cf03cc93e9253032a03bcbce80291d2e564c08780671a75043e338979d0052110cac983ab041a34ba079c3b32f3a00a486b887d11ce564c74b8949298a03cc8568dc481e729cc6988a8119d5039e069835b07ce03ca033c0670ce2297a033c0a900ce370c1ef8d908153364c6e2845b269622e43cd8cf680cf5d5c52a406386b60f9c14a402381ce008cb4d874d06de0034054806705a619c401480fd0d1e25244a6895310fa25b4477806315025bfc64e96072bae326a073c36f001a008c37180a900ce0b4c2f48029022e0612054c36f001a008c03186e300ce03f422f85af05a619c42f481df287e1a3cb6d80ff128e25244a981af218221f44778147150202a4b9d80cf02fd018e833802386de019c169802901ce53144a988ef129222ac43e8947004603f4006844f02ea0b1422294d92e765c9454080bf019e030c0b28261194232740318c8d06c20ff423688f9255e1e8c12680d905c6129c3a6810e80c704ac3388063193d043e89a865f021d05d61b7806705a619c401480fd001a5aa45dc8c5c81cf113c1b7800d01ce0ff40a3806705a653144a4887d2e4a0594957824d11f21e8c1b080fd08be5b6c0ca973b019e252c41e88ab128e069ca1f810501fe042c22282c50ce2077c23683d90f7e094c2cd82e3036205ae3c087e281cf051c1b7806701fa117c01182d30bd20034344943f298a5b6c085894912a606540d7887d11de5c9454081651b1e101c073414786de003403382d301fa117ca1f810b2d5219c475b8cf2810324bc338859b0be205d4163882f107223fc3aa82ed0d6e13643d284a901b1008e1b7806705a619c401480fd00460204a62894912a6) (ReplayFast.packedGroup 6 0x100c6fa80f280d703bca1f845d03ca3564089806a80ab00540338ee3000e03bc0ef802318fe28c462e809f193e04ac24b8691193a251c4a4894d125e21f44858bd32e765c9405f80cf018605940b48223043e31bc64d81c519461cbc267916109f6191402a85f280d702841a58403284609f403588c70efa056200ad78900ce05e400a8067004606a200ac007002a03bc175401580ce0054011817f00ce358c0bb4073837205f200ac091036a019c00a8073269a171a0dac067004606ca048d7470046019c2e3809082b31f4c44c4091887e321434e867307c2468422a82b718f9001e0338007012206d4008cee30d22252443e801127f2037c7058cf081bf008c0ee409180ce1a240038023036a027c06f8b8119a633cc0ac963f215a03ec2218cc512923c34b7c887d0b2a065486b821d043633d405f81650c5e05f417380910409037e0338ee301be1114033809f0a7e077c0119405174226ec42a90ad1722252443e90d72e76086c5e180c3019e0714036822f144e23ec0de84ed097218bc2588fc0837b50144dd90ad129221f4b9d80c3019e111410d8169045e20ac423894d12161a242ca8bbd1e1a1cbc2678b4709f506d6003978900ce008c0da81a983522dcc46e8c84835350146b18b6881bf500c5e0409f98ba327ca028b6c80e7190c339809f1ef2318c63a884d1925001e06f80730352001c0de8cf1198a20646794235abae1cbc2a284f70bde134451687e2837b19d424b8d3710aa36ea06fc53f00e606a4003812b01be19d4347894910fa008c5338cd3198a2aacabc845f006250fcb6d80ff0bcd037e0d486750d1e252443e80df00e6001c09580232e4a5cec0b280bf043e0794074c6750d1e252443e972502ca252c41e8947218219a40ef80e913ea188c2d18f790bc21e8c0de845f12ea5b6c6d98d8f0e5e0ec20deca8b1a6a349c69c872f00b503a633a868f129221f4b9d80c32e4a252c41e894d12da03a422f897505da50fc57a8db3020a1cbc513878b0f1a1dc43ab8a2d0d6e1f043f140e98cea1a3c4a4887d2e4a05a4b9d80c3006225344858a8b1a6a08d469c407384a606a433a868f129221f400380df004601cc6788cd32af2059433580e91ef233dc05486750d1e252443e802319a62aac062957902d205cc5338947218204ac0ef822f217602841a581bd1d5503a60118cd319e219d4347894b107a252443e80e92e72188c2d1868307ce5d4c2f0819504bd01ce33a868f129620f44a4887d128e43044cf97251ad2059433582611b1a3de46df899f0256077c6dd807304c708bc4cf86750d1e252443e972502d22bb4b9d80c3019e25344858db1048b1cbc267824484c3117471b83e7045236fc0ca86230b461a0c2f0825fa396185a129c1a90cea1a3c4a390c1000e037c12981c78cea07140e380e884a706a400380df004608da11ac4cf0469091685d84fa846f19d4347894910fa5c940b2973b017e087c4a390c1038a08ac11b8db71b8a2c14397805b038e364a02dc6750d1e252443e972502d25cec06180cf129620f44a6896d08ba5d4c1f3943f00b60ec43f48a27106e1ea43d387c70ede236c3a88782846f19d4347894910fa5c940b481652e7602fc10f80c3019e251c860812b03be071c33a868f128e430471b894d1216363c6c58e3d159208d639784fb217608be08381ad2df108ae0e286751ade38dc0e38d5880e7028c1a584eb04fa100ca1982d12dc601ca0e3c083037b11c41a581c68353019c00380df035206f4637822380ce31740118c9f208612fc3bb8949129a1d3443e896d2e761e2c05f82df0e5e2cdc2c38c9a837b019c62e802318fe410c4a4894b10fa20f4b92973b02ca02fc0de821f193506f60e28ca3022e3234041834b03790866051858714e9065e1098196836b019c0bcc219036905d68568c84800f037c0ba85af0cea1a3c4a988ef129221f422c96db05d6077c505814100b6008c52c90ab2d0600c40a981790156001a10fc62f151905d634981750433254c47780670046171c62c41758d26254c477847f07e205d2106c9751b85079602f81cf92ea35aa0e3c403120d070671184951b6506f6201833082ef32bc4368c62802b019c56581bd1e0605dc00a41bd88ae09120dad0ad18c506ce02f8287190906ae0d58cf521ae334a0d5d4d92e4a36f40bb8d68835331744cf8c9c82ff31644368c8281bf05fc033802301be19d434789471292430443e81a921ae06ac14b8d3a835705fc011806701be19d4347894910fa06a47238aaa835319d434789472182008c0d4805f234a35aa0d4c6750d1e252443e802319a6391cb9d40df98fe037c43e8949208505fe187978900ce008c62c869302eb25244a9887d11de5a0c54080bf083e017a0a0c43b244d037e86b8ca080cf0ecc03340a99e1236ea033c0a901be1a242c98fd700ce1a2405480df0c5e163c73880670152037c0c0927d0c5e1a1c23995dd0c46050408d866b041e05d42e085d10cc214f43618741100e10943ba417580ce188c93e811d027202a401186232b2654cc0d44141aa120cd4ae9877881bf0ecc033817502fe019c05480230d1205041ab81b5037a12e406f919d130e567c90c81ab1246573489a82410a72127a0d5c473041e0c7c0d587f50365037e0df94fb0d8654cc06f41bd8d12165481e41b58c5e16547cd4141a4a6))) (q (ReplayFast.packedGroup 6 0x55e405f81651c2e087c69b804b1a7a168c7bc97950bc2349c5918ee50f464d04b6a404ba15a252443e8aab2af208bc0818ea8802f001c8a7802f0146001c00b804b1cb202740558ca3193e328410c90ad193a25247a5887d01de2aac05f83688157005c025809d08ae5d1cb9f409d98de358c63a404f8d160274289404b805e001c93e92531d2e044408a852100ea03740258e59021d005e00383510ce2110c01780a3009e1a2c4a4895310fa23bc55580bf0292005c07780ab012a327c7a58c9c8157171c637404f8ce217a4221802f000e49f492995930222045407781950a4201d406e80170d1625244938a55009e012c04a8dbd1e96370a04ac45700a9012e1b8804a809f19c43458949124e295443e800701ba00bcabc8165009634ec0c28d2e8097028c31784bd06fa3524155804e805f012c01780950cea001c164834708a202ec0ee89ab1c9e1a444a4895310fa23bc9bd9777287a07046b38d8b2af2031c0b2840b1b6d02560038233195242b44a988ef04660d1c05d8c8f003e4dec64d402f800e0e2c017804b012a017cbc480d4812b00bc025812b012a02ac06ac9751b6502ae0a0802e812b110c33a8a931a6a11645a583f111ce23b478b97372cbe21f44959579215a4022017c007229e012c003809501b2017c6408c9b08ae1b1c017409586de012c05580951a6a326c93e811301de36cc7a58db0812b110c8738055012a3a5c6a282871bad02aeac98c9b012b31c41438ca88097001c02582c9068e1a244d5858d0e5e534c6e987351fb1012e003914f00960dbc01781c701fa001c3448095018e25d422f96db032a5e243978d8f089a11b41b083fd0dc64b8431987d307721aecae387351ce50256003836f01b253144a988ef071e327ca62894d12da08c2025c04b2f120794055804b2f121cbc72c86750d1e252c41e80d512ea117c6c78dc32db6031c1f381951b8a02543f440d58cea1a3c4a5883d129221f44a390c11a4e2c8c04880c72ea61fa44fa8195012b1efc3419248809702ac0038451012a1a4c4a4894b12a621f441e88ef01aa31fc5e98c8d0e5e0f9c04f87eb19461e8c2d186232226012a06ac01f0b8e31f2055c0e92f12079409586750d1e252443e9579155600c472c894b107a25344b6890b128e43040da811712ea117c57a8dc3287e5b6c7bc80ab020a000c4fa8a2710a203541638234822f19d4347894910fa55e40b48aab006202fc4a6890b128e450c860800703be2a2c69c80910e5e3de44fa84cf045e13dc27d84a7020634dc3b491350a5e15ec05590ba820705a401880c5217503a6003809503be04ac0748c6f146231fc72c872f19421a4c7bc89471292253464f8ca3228621f44858777099e2aacabc91a309f600c40b48103021242ea074c43f061e2b4c02f40958d1249f49298115022206dc29082d9012a03a42c681fa81d349f408892530a421da488980e9022e38ba0fdc35102a1012e33585e1009617720eec34708e20774ad7820b20021d9418e8e1721d506163e481851279065e0cb81fa8433188410c424580660a0a0fac66903e908de36283c0845700cc15442238d7a3faa108c43b217d077606e8344838f17a416941c5885209720dec1df0b6506e61078254836b0b5c00341ad83be09fa009c36f002506ae1b782d282c3058418b40db81b612ea07ec36f01f906a60ef83f882ff04ac4ef417d8d122afa0bcc44d12c905de1088aea82b314442ae41558ce223d20a3c8231065045e0aa8a7a8227001c3b480e108a2300488980e924fa494c08881150a420dc42608095289903a697a847328263a5cac986870efe45ec41040d9846600a2054d0c309f9027e338898f022d01ae33a82930d1d001ea9a800680cf19c433a8ca280ab19c47da4015a1725b2a008cd6f018e3562003c015000e03bc03380231dc60154035943f0d225be420d845d128e25248a1887d015206ac0088cf119c214c442b8f7910c617b467b4011804600540358055000e03bca1f840f00ce3b8c348894910fa087404f81ab0436059405496f9032a1174008812b03be53646c68f791b7e098c20188de813f35a40698cd280d70054035809f000e019cacc9219024a03bc19f866d00aa077c856943f1292103c43e821d0436059486b80d9038a03a4a8884b90c5e1ed43d781b10bbe143c3f8865527c503a6077833f2df205740d6943f081e42b44a4887d043a086c01881530d1216540748cef099e1cbc7e592df1fb103a6856894d1216501406189bb048a2ef206ccbc3019233d204fc023028d01ae3368055002a019c771800701de008ca1f86912df2114c207845d08be25240ca887d043a086c05f816500d6161c10f809101b2027c66940d98146435c6c8834b04fa100ca1996e303861ccc19c409f800e03bca1f840f002a019c7718691129221f410e80c3043600c4b7c8153017e251c8a1819508ba106c0118aa51ad635b46ac809f1ade1a0c2dd409f804608bc77788370a5e226c2b484a704d60364a558f7a8123017c86b8d3a80d7015400380ef287e00540338ee30d22252443e89472182117c011806b19a6331486b81c719e901ae02a801500ce3b8c3488947218204ac011806b012208dc074409184560792035c055000e03bca1f801500ce3b8c348894910fa5be40ca845f08ba008c03590d71a763644050834b04fa) (q (ReplayFast.packedGroup 6 0x30fa04cc36719990246412844b2796024200cd6d304fa0062048c44b104a0264014805f0156000c00780130e4e1bd424986830e9a02f405d8c890122337205dc13b017502f65fc8c2310aa2f9a055c099005202aa05dc4bf190902ae05581bd0e4e0494412844b09261d3434181df279a4dec1bf8f19051a0a8c27684b90b5e3e041588299055e3f24a578ff31f263a6c479889f25da37f204cc099037a1c9c33794cc81330dbc4128467038a112c05589d1138e496c007871d279a4dec929927d01320f24a7d874b22f61f5c178975881573e9c412846701561ab400340ab81f212aa052c71b07b5028e0658cf0813f5cb4b264071a4fa1bf4038409d86de38943d58ca0812b2c54330409190aa360a040c7630eba1b3a02ac45d111d013e3388c0f299a017a018c949006221f46b590d71b85012e42a8d8e8063251c4a490c110fa46940484017801e271c1b785e900061a241878c3b0886531472c8949129a252c61e887d118225b441e8aab2af202fc0b28017181e00bc5878c29013e1f2461b87e70b0e12e4116402f8232467405e802e802f02fc001800f138e1ddc00b83510ed20c148898031049a1e8c9da8c28802f02fc001836f001e005c6fe964b0e9a0b7c61b8587166d00c651784730d0e0d443b48a7b135627fc21881c90b4e058a017c24f145e07340e484c103ea06c42c3863a804303843b484511801005e04a8bfc801f000c006800f104a005c33a8033035200bc1158c251cb2125c6288c070cd60084018402f8096000c006800f104a005c0d48693128e2524860887d1c6e099460e8e59186219ac010802f12ea3032025c697001d00be0638c2e801f000c0d4800f1872005c33a8221048a1a444a390c100fe00bc60780bb092e2ff2017c0030352003c0168016801f00bc00b84590006003433a80330352012c612869117e250fc4a38bf901de43040078e371839012e0a08016805f000c00b8033035200bc018cc1912ea3132017c017000600340d4802f00be25d4611402f8876005c22c8054802f3e9c001800d006606a400b8bf317d62f9c338802f17ca053c348895311de29cc05d8be8805f000c0d4803317e600340278be6802f000c00680330352083c017846f023200c460f8c2110da005c5fc4031823211bc001803303520c3c61c82450ce2125c5fe800f03720d1c1bd919c802f0d1c00b919c805f06a40018011005e2a540178003006606a40188c19139608aa018c003087600bc33883ab0352304c24b8bf6805f0d4400181a9009630e4122867108861a444a4887d043a086c01880c502d2000c00686710d22251c4649143181e27c40958c3b005e1ddc29880ef021237ec2bc919d217620dc61b8195114a0294040845b10d24382040c0031876134c22886710d0e30a413c8a2f05b6072479e87d3050a3a8c6fb92b2809710ec00180330352137c348894912a621f4477821d0436435c05f81650096084460c404b800600cc0d484df0d22254c47789491222251c027804b1825013e21d80948097114401984df0d0e083c60a8c172e7e14c4335841b117a278456a402f957630ea00bc2c9001e2652008c01300522f9a001c007002e26bc0258007002e0b24017845108e2077405d8003009e3564008845d2ea61a0c3148ff50e1242cca1f404f809619d400b8007005e0d1c16489ab00061a444a6896d12922444460887d128e232405d81dd08e211442218e59155655e405f81651c2e0c046008087049a1d341ac8161009e11741f393b5287e03bc9cc83370eda09b4b278782809f363c6c68d9126fe18bc33584a70bbd000e0038017017600bc1a381dd08e20b244d58451009619d405184ed03be11640a082c307d6357c5508d5d215a14c46e989471292253417590c1228621f4488896d01de041c08090a92d0642ac9cc80bf01a2054c3b6850f1c2e300400188310af21e3cb1880870e9a23cc4ae94bf25fe4dfc3c197791d91012e0038017135e001c00b82330096013c0bd8c7e809f012c0038017046602ec0ee81751e2631f2025c04b06de001c00b8233068e00bc22880bb1dc632341f3835b009e3284317866b00421a444a4887d20ea197497c8086804302ec2388451059207144028803010e00843b28ecb1d0e076a025c007002e08cc1648347135602ec02586d509362b92025ce590d26005c003802f046602ec228894912a621f448888ef2d0642ac00f80bf02ca324c64a8c010a6218bca69874d0ebe151c0c985e2802f001c1c5800706a2012c00b805f010206ac0f297890095020633a845f287e042c04e8693129a25b44a4887d2db6069c0ca80ff020a251c06380072f122bd46c7846d07fa1b8c970820d0f7e0ee404082cd135636ea04eceb71ad5012e003914f000e0d44017801700be001c06c80a308a2012c63f8c9f1dc606ac3bb90ad1292253404e887d124e25b4650859b0812535c3288c470e521e8c37a87830b6e085464e409d85f2001a025c05f000e03641c881ab0365005e003914f002e012c017800706a239640a0820d0c5e028c0a0845f0cea1a44a1f8947129203bc08590c110fa08a45559579032a02fc0b2814d0412100c6c780c71b8a1a0c9ab84ff1bbd012e003838b00960d44003404b800e114401780171cb2110c1b780a303be04ac0a08d39151634ec856862f0cd6252443e88c11556) (ReplayFast.packedGroup 6 0x2d52010c013002200a400080210d265c7c4a483e107d621f400c95e11ab900a60008021012200cc0ae867103522d54348895311de007c5cf8403003100860d4800717f22d543208c2080270004048801318fe0044bce80010122004c63f80111742008406f87690372444ca7987990052534c05740298ed211441284021800202445d0801318fe1a1c10780110d1206a40198d69183e35bc00386710d2211444a389491ad6164c065887d12220484bad93ad235e35b40b2874d094e08543358599100e177c33087b524fa06043178b15023a359c8ba81a52a11004e33a8091000200440098003001e307c0108d6b19a61a4c4a38949218221f455e973b2e4a033c06181670052066c0838226805302440008d59154a0c3441b88a504e60d2c13e8f82802719d400080911742004c014940319a627b40598d6a805300040488ba1183e001c22887690d26252443e8d6b27fe103c529821c802702440008ba10cea00cc6b48d6f0d22251c4a49143017635aa008c001002600b4001802913de0042016c01313de00b201bc3f5090900b600080290022004c02f83d5000d00a6000805f044a004e000805f0052024401680030026073c63f402d8002017c0148091005a06b463f963f174100b601b800100be00a4048802d00222db40da8085193d00b6000805f2c7e02440164037800202440d589ed000e307a018c0db01621cea016cb27172100061878000802f1a1c10785a3230a090429c853b0d9e00dca8492792d3e1c7c0c94001902a00c4000800f005a000c33585af0d0e083c1b78091002e30ec61f80ab0ce6461458786910a7625244a5803710fa20f4abc8165283a451c24c8c36800300b4192830f006200b4048805b00ce000400396bb17f900068898769137e27b488987a30ed2024400083e107ce01ac0278d2680d727b416b8091009e02146c7404f8d26253442e874b08a23c1c3b4868924fa03bcacf8133017e04bc29c853b009e127c0e6942702450006349894b107a253442e894910fa251c86880910fce1fac3df87c90f8a1cbca84876d00d656fc000406b981e34d4abc8aab0c5e12e40b280bf0361000657c81330632049c8f1800080cf00c402d80910d122d6400389ed0ed2444c33880d10d262e444a38949228621f4abc8aab02ca02fc210812f178206c42978777097215e42678bbc80b700c4016805b012200cc0ae8693129221f405e894d10ba1a1c344808707ce019c93e81bf00e603bc2c9807100fe01e40354087812200cc0ae8693129221f405e894b107a253442e866b0ce2031456a84510d0e083c1b78689013a01ac043859300e202a403381610f9219843f387a3100e3e3c70640a9812200cc0ae868724fa06fc03980ef00f3047449f81392b862be40998079297218bc1cd409d8d26252443e809100e201fe33880c505ae0212038ce0b1b7501ae221933280cf382c6c6405b812200cc0ae8031005a2efc5ac8693000e251c4a4894b228621f4488883d00ce2ebc1f3805a80cf19c4048927d00ce03bc5e08ab31721016e0488bbf2af205948a1866b15aa1144221803302ba083c1b7805b2666021c5e08067175e05843e489bd1e15019e0488bc10ce216f202dd1430ce2024493e80ef03d100c601883f303be00b41b780910d1206340b78f2f1e6e49542064031812200c4001830f00b500c6187803080b7396461e4031812200c44f6800717fa3e845ac4031812219c41b78693129221f404e80c508a217a4016820f0062444c97a9413009e021c3cc8dd30f79013e889876908a211cc343877f2a1245ec038849e806302441b78066805b00b407b802d01223b8ca66402d8062000c01683f102821a745f7402d8062003c3368003025602445f589f1005a2ff4220804f187e396461e85a3187621548568c0f1292253443e890b2af208740b2817302d2030cb488c370e5e016c0548c29094e46a45e485e50fea1692027c0910062000c0168bfd17d601fc048800317fa1104a62894910fa087405f806b02ca396461e80c71852003c1b78c3b10aa013c04187f90fea5a5c1a5840080ff1104a62894910fa087406180bf00d605a40b981650122000c72c8c3d018e30a423685e913e2003c3448f0718762154117804f105e169474088a11042195c0c3863b04e609f47c6402d80062fac007845101c21da4600802c8033374c00c4031861e0dbc048807f0062019e349894910fa027472c8e0b1b7900c6048807f00621a4c4a4887d017a00cc0ae86890b263f5c3178066817b382c61c40678d26252443e8443043a382ca5c97451b7500c6048807f00660574018806716b22db45df8007018e53145e08baf128e450c2de403380661d2c003407f812201fc3a5800717fa2fac11d8b5880ff02f41b7809100ce01fc349894910fa027406284510ed20b24221821d01ab02fc1a18306818b001ca018bfc80ff02f4048815d01a21a2434989471292430443e80c500fe110c9fc9579043a2ff40b280bf08a21da42d2812f1e0e53cc32b86ae81a302445ac80c59392001a05ec09100621d2c0038bfd17d62d646078675149502765ee8bc2806302440ae836f0d2602f4018809c817b049404886890d26251c86080bd17123c3c0bf85950c5e2fac016c02d181d02f65bb8b6c817719c407d93ff02aa14c442b841b0bda218a055cc3d1cda)))) (q (q (ReplayFast.packedGroup 6 0x1ee41ab83a7018d01c600f813b02063a5c03687c924a606dc0ca927d08e61a1c07f84550006083c0389509016e239447488c9107a4e2c1de80d106b2113c21b83332b06584456e40b781fe428408140719d2e11cc3438003090254cc0818e9700da1f2492981b7032a49f423980ff08aa083c03888e511d2232441e938b077a03441ac844f086e02dcac19721146501c623980ff0206115421f820f14fe4f8408080bd0372534c53694be803f1a1c0ba8103027603fc21f800300e21024058925324fa0654077976701e605b43b6801f02f223948a1817d101200d43e4815d0b4618841cc80b30c2603f426685310af905f609d80ff00e210fc00184090162494c0ca976702f746cc0794179816202a43b680ff087e000c92981952ece03cc081801f11d625b43978fc30f0505b69298195016203fc0818455087e000ca8487bf003e23a4439816d143a02a452b89eb152e07ba0b6c10324a6065400195090f7e03fc22a801f11ca23241de835d06b223a441e887311ce21f4058843f1fe25d9c079927d06de13b40bc806d1e2238244f581ef02da1b7402b884a82f311cc107839901fa536405e844d21d608fa038c13b02ea103474b80ff0206034400f88e5119201c40364175827603fc20183fb016203449298195070621cc47483ee8277072c0fb80b101a205bc34389c7104a27f40c685931e8d00c601895248237214c5d590d881c705bc0648f2d253e3b4a04cc11b059206e422887690132038c184911904d20cb43b0813a82d70d34231933882cf3d5c0f08f3282c7199c01541618192034c07e41558e164a420a9cbcb0bb22ef2051c0c90145053e26196e51605053634d924c828f592c41841418c9e4b0209fd23103fa132209dc46d163104e67ae81e11e7104be79b8e9503c23d6a096c6fb107d049e91592a70c09048e6d88d351b664c7c64d4121886a0daa08fc3f32be1044e34089f9022627642c8411d8d02140a08cd32100d9045e3338ec6822b04f493e40d981b200aa089c46529621a0499c813f13f1036606c8823264e198c93e84730d02083c8ee881f2a261a9c58a873f14310446340899881b30364035810fa7064f7c2c5863881b311cc9938681041e505406c4105887e40b206cc6671046397c9c140cd8cc6274a063c20f0646591425140ad82620d541a48029020100be12c8e8503ce3c9a001c0c70006033406c4003805e0f84082810f00060d8400880fd087e21b405e844d04b602b4957810102ca115c3c3410f80060414087802f0022036c17481010b9e02ca017c029005d043eac98105820a043c00880fe821f04141f580110205033605883f100220332063c3f507e6031c008802b07ea03fa084c51b00821322002c5a30cce19f4217812d20ca19843a080050d9e172c302871f1fc100060008488820f00043a9410580025afa081c001177504060008b9c81ff00045e340fd80022f5207cc0011b3903d60008dda81e700045ef40e9800232f2070c0011b95037e0008cac81b700045bc40d98002310206ac0011b7103460008bac819b000461340c7800235c2062c001188502f60008b8a8177000468440b380022f6a058c00116c502be0008dd8815700046ea40a980022f3204ec0011a8d02460008d00810f046c0e6407f8fa2578a03cc6250cfa26c2039c679033e393449487dd1ee5017e2389306805700040154015800200ac039805f06e64f7c9c185890c5a01e403f845919720054659407f87e25b2c473887d299e435c6f240799b0650bc6be4073800200ac1b9805f00e6380c09483f100f24f7c2c5807f0e5e021452a8921142902166588015196d01fe4fb8caa80f30fc459689f710da368441184031f7901ce0948e0300e6320c64380d30eb24e0c31886cd190101ce22c854d10da539c9ef88231af6357447388eb11d2162c0a3922910fa25b441e8d731f921efcb92964b2bae16d40b54015887a034c3ac85310a96245c47788b1002901c692987c923a9017e02f80010056380c037c00108a200ac4d384510cce208c40288030ebe504c08f92670c09017e000802b0cce017c9c193df104618b4318858902b2336c66a89f319ad017e000802b0252017c035c00106e600aa033c001270600aa02fc0010056199c02f8c6127064f7c411862d0c6205646328c5f0f5612a4397806a80bf00040158e03000200ac9c1863100ce341c67f805f1a21019e411806680d741f470a907a80cf0fc422c843b165a27dc6748cfd24521efc17b405fa7be208c0a3912e80b719ec4ed404f8eb23272022c55f25f500ce75c9713212100be0008bad07e22f1a016c0011b720fc46bb4029800203d2011c0ef032a11a413e80f303862542010c0cd0eb20b92008c0010089003e000804516f22adc5dd400d88ae51e4ad240078cf257da001c00101ea2f1a000c0110002008c23882c9089a003c00080110046003400182c9089a11c412d8343220a001cb42806f146e54da009c409068605e2007c20f2a6e001e226825b29a62b0cb424001800e00440099789001e000c00080910d12394c01681190ce61a444a4895310fa23bc855968308fe059405f83e1161e458c1a5802f066205f2003c0130042001c0008029005a50144f78bf88053001c01440218022004c01084510ed20b24349894910fa0354b41402d93de308a014c00113de) (q (ReplayFast.packedGroup 6 0x4200cc5f90c7e17da009c8452cf50046008801301aa208c01391b31ace014c316861f186e36dc1f9840519ce184400c8c9b032a09248ce8cef2d7201d2013c011002603544118db5004e00b46b3402780a60044009802701aa28a4238846d08e6006464d8ab71b6e189c61b819d0245014e008801327060352016c011002605144fb8019235236da013c011002603549c1801100260354013861f1b6e18b461b88232366359c37a8cef0cfe2c6c5de840501c600640418356804f00440098db301aa208c37a8cef0cfe36d458d8bbd1dfa03245148d672652220442e80c90022004c06a896f0dd203bc4c08c9a804705bc08f40138262004a00bc0cb2759004600888230cfe005c06c802700462c6c6a08ca70b9e373a011c01701b2009c011886d18be331c2e78cfa8047005c1a881910021005e00b8457087e11f4473887d0022208c029845127021e8c12480190dea00b423a83eb13221f240ae861f0c4e008c00040538022208c01384752a3500b69c18010802f009c5c9801718e25e8447290c12bb2350a00bc0271726004400b8c110cfe083c23993472812494c87381b72ade35043328a1f12c618b433093c1090d005e0138b93002e31c423980270022199c4118ad51452331c52d8d1a802f0044013801708ea208c7094027805a021c04880c9002211c401384591452014c74f8d7480a711c4008867f1046207c3b68087005a0244064802708b210f444a83f127c2239447388eb218221f442e896d2bb2085c09b8133162e05cc0b4805301e2051a048c471002219fc0138459005a208c514881f103a2e8c3b6871d0ef65b2c47388eb10fa25b486b87890c062f2a043c08708e200440138459005a162404880d31046199c5148d732d8600049a980148123009c0168aad2e75021e9ef8010804f00b4008867f004e021c411886d1636329a043c02716de00b4008802708e219fc4118a29103e2074640876d0e3a1dec0d783f1195608e423f402d88e2004433f802710460b745148c5f19aa11645a588e710fa435c67e93252d862ffa013c01110464f3a00bcb93004e3502008c02b0152004423a802d002e03240578a4910be56fc06f4017812200ac054801108ea024c04c809d010e037c01691e501561da4889802b020e02a421d8e5b11ce21f486b80f511ca450c343820f08ea5b0cb4180c5017e41ac21085d7002e14bc057815d0cee5b02043c0910126026404e802b0152041c21d80872bed02660158107087602a40088475005a11dcab788e7015621f43b4911321ae53cc49c80f48127024401580a908aa115c22c8019013a037c343927d01de02644f280aa810f19ec057407f8bfe18e203ac0d9177901c606580c91a0900c60978000805f09640ec802e804f1164ab7402388ae176423a81532bc2374200cc0f91046006406c8c8f01f2366433f8b1b1b2e206469489a708a250bc67140198032362c09880f8803f1a0410786672ec217f408e897f10521aa40a685530225006607c882301f2007c67186670dea365c00c8ad5191d007e5d880f9004603240138d5b27d606bc25a847f1b3630ac47294d12182007c6474027819203e4333844f100a1d3485a84190125008e41180f8803f57646cc4019803250bc6cc401981f2338c6cc8819135a34a2009c029005602a2007c0110007000c00993bf0006003c00c810301a2051413d80f28033003c00991a8801f01b40098019003e0344011800f02f5007e036801901b6000c2338013003e0f840598491015a1ab442a80bc8047000c0098246803f006406d80030026112c1c381031eca007cab380b08007004c00c80db01fe000c011806d087e3ef4bcd854d0162100c081402381fe10fc00c80db08b2000c0098fbd08f6239447390c110fa02cc8d48103087e19ec8d2810d020202c4a9484710ef61c0c83280f321ae102406840138032036c41280ff0006116421f80310046034441280030032036c07f8459087e11ec473887d004e03ccb3e9737043602c400980bd02c20b842ed800f00d9004e0b28012804f034400180ff08b210fc23d88e710fa009c0ae868300fe0b8407e94d9017a1ee4b4d875f04462b0a013c0d108b210fc23d88e521825ccc71b80b10dc6040a011c8250006006406d80ff08b210fc23d88e710fa435c0798023020615340ae8027020201c407e821b02ca05bc3f78623016101c607f843f08f6239c43e90d701e6168ca6c96c3017a02c4311834320e9009e22c843f004d008e41280030032036c07f8459087e008c018c101004f51ec0594023904a000c00c80db01fe116421f847b11ce21f486b80f311ca4304013806d2e6653aca7e80230161009e7bc96c30161007e08080ad2669006601380bd00e2007c00c813b01fe040422b8027017a01c4235843f000611dc47288e7228621f4343927d01de01d40798e6d00da02cc33b8ab301fa1da40184075887e59f486b821b016203440b28134804f007c09d800305ae5824038813b016e5054001801f00da3ec431d84ed0c6e16bc929927d07520c3404380b300ea009c25e942f1f5a3eac26984b11f2a23cc194889f04ea3e1205bd59300e304ec07f8103003e10fc0019253032a01c4058976701e6428c4748873016e031c1c180d0818f283cb0940b781fe10fc92981952ece03cc93e8473017a052c0688f95089e) (ReplayFast.packedGroup 6 0x1812074c8230055013e0278c5c81cf1b1435c94570039038e7bd967f00763aba06fd3df1046162c06ec09d1fe502de05b8e9281b702743f440d7a05e40ec0458eaa810f3f2c7df80871fb10356762808b2115034609880c7805600a2062c02b000502fe2a885c8817b108c93b40bb806a3ec43ef8fe4817341c4844808b1d8502de7ec80911f7d02bea999128815b166c50440959046017a044c09d00ea3f3a03bc67d230901ae35c84e680b701dc1ed40098012132200ac01518c211cc035806901ee335a00ac06b07ea005402d8b8280d701ac1f583f119ca335c042c46d00d101ae00a8b8300d6318402dc05b1a0501ae0008475002a02ec03588e5119211cc9a38e9724a633940ae8195271601a466b406b817611fc1fa83eb000233949a3843f2dea318200ac015010a000200ac01500d6332200ac01508e201a200ac0bb002a4e0a035c085000202240358c6081130e3c47290c1234a340a042c3f5087e0214473808907ea0214473887d2cfa3414475896d087e02ec04a8c610222340c04e90a4812b115c1fa947b1a05022643e967d1a0a02ec66480d918c255fc683861f10462ca40444085a87a0364630407d8d0e01f2040c00b01023282005c00b01d20214658886d015a319422982dc810b03a421f892d015e3194042897311de2a0423f976318ee0fc464a82e9190d0216411809d1345020609880e8801703a441180e90cfe2c6c658800b02623282005c00b18ca1d640428c770102321c1f880d30b510216074882301d219fc0408c87001631940b58b1b010a3282040c0e9012a02046504095905252da040c44f01d202044d38c768103002c632844f01d2199c33f8823134a201464a874d07d616a40698b1b196101560018823012a010c05b8bbf0dea2e04040953f134e26945b68b91175e01545e04081816e2efc00180950086020441186670b5e19fc211844f243e1ff440e8ba125ea504c3b6850114aa074c05f8925243a15bc8a18bc10a5e19dc03a8578816f000c04a8043016e113c2288ba11e922e0205bc003012a010c36089a7134a11cc5c88baf16da28ac24140958006208c8d48baf0cce19fc04a86f517021114353935304962d641a98b6c812b000c41191a90102199c33f8bbf0d4e000c33385af0c4e189400080531372009c0b88fab1c0a3cc2040c0031046199c33f87ff001e200c5d0842308a220745c0809502ba46a40408baf01ce2efa04ac0030cce208c4018451170219fc211881d001e2e843ff850100c6034c5d78923177d01f692980ed24b649f403e8094802b189c00a40899046199c152805f0a1e02243ca87fe816342bc89440af8b0a4f7a056cb752ade32c2055c0cb193902a67f28fcd010e3f02049c6630965004627e8010812313d4008408d89e60042045c4f10021021e2778010807f188c01f40059046001202ec05d02a901f6307815e80df1bc4084400f822e003a034ca29001d012631581412d1d010e098815c803b201400e87fe807f168c0ab92470376065a018c5870b0a000a017c07d0021006e903813e801700ac9c1802b0132162c005801b09ce1ae4362911d06a2050c70b858902c6114435092ef0c3e200c77291050f79006e00580a108a2058c04c802b00ce1a8440186950016050c2c483510036175401f401b88a2058c01580990b12002c0a180670d2a1a8440188050ebe024c000858b00620d4470b813d0022010c2e185cd0c3e048429e80a9003600bc024806910a5012601580990b160272021c45102c600ac04c85890016050c03386950d42200c402875f0126162c008863900861cbc000804900d33ce40f18f5c808700ac04c858902c6114403386a1100a1d7c34a81770016010c1249650809305dc02480a90596025c04580248093046c008404381320454005403f807e0242018c041010d00be034964113160752005c02b270600c4005802b013216240b1835108a21a8434a880510061d7c70b80ab0cc217348dc91e10b5a056c101802f000100c6005802b013216240b1835108a219f403386a10c4e187c402880300021d7c70b817701560534017818f031603740188301085a3b32005c02b02c611449be802b0cfe002a018c35100920234021400b815a02bc01887b900de00ac04c858b0b12058c1a884510242393c2ef80b10ebe1fc470b93250cc214f4005801b031102c60b1802b08a24dba057c02b013216240b1835108a21d9437e880506061a64090403182c600ac04c858b08a216240a7806f015e19f40589413072e00c4059d793002102c6008873509c63ac2057c163005602642c480ad00de048405786610d4e00ac04c858906a211443f883070606035c1ca92f50a7902be1a88e1680634c341028030815b00ac0b1845126de1954037802b02c61fc4353406f805602642c4816306a211443508695100a1d7c70b80ab00de1982055cafb0a7a02e40a4406f80560264350816308a220141a8858b0b861e5c0378ac3072a08dca3686390bfe5db47c540a986a2050c8ef409d8e5e004204cd3df0055024e1a88e170a460ab404b808b060227fc77281770b9a18e2048c18d2e2e0484882408d86a203748c0808c806700cc2968010810f264c09684c6801f00ac007404d802201347e440838dee146203ac4cf0021014e5a08b44805b14acb738010805300a400140278952))) (q (q (ReplayFast.packedGroup 6 0x31a06ac827018d033e2c280c6818b1aa406340c38d4e031a05ec6a1018d02e634f80c6814b1a6c06340998d32031a04bc667018d022e33280c6810b19fc063407ba7be031a00ec01d1f51011e00e8097008d017607088231b86038433386f500ba2b54040405d9b7a038422889a7103234ea00fc4030052007a011c627018d007e00280a50e69001601491288007000c03d8bbe8007000c5d2801f16e201a42388b950b9e2f3a001c003000a2f444fb814500da02145d940058006007c5b8807b177e11645a588e511d643044b6867f1046008c000800500da0e1ca7e8bb32452259c3e9876d0f121d3402e877b0a2d008e00188230046046200fc08b177e007c001408b88e6000c04582dd1705022e239808b00d22e92045c08b08e6000c41193070f7e122c00096cb11d220f41f88003104610f44e288951cae05bc06180cf17a24c8402186110332036c7d181a11211022e001845517664d1c07b8000808f011c0a840318062208c001403181162e04018806d01322e1c05c8b51020a46a45bf819d028a2d940318b7c8173000c333935281334c84001408b806201b4233844b000620a433e848f0a06123431282b101b900c6018807b170101960148a20806300c45be8003089e01944d28b7e80cb00c45be854d16ca018e23980688063018c0188b5080c70fc4032403180f62e04001803116fe018c7018b8680f704c4001403187e200c45a8806582de0ffc1338b6480630fc42218003268e2d9433c89f7170e199c33f88230c5a48a44b386a30f7e1db45a58f1711ca23a44779143107a036c0188b83170a14c42bc85ed1cf2192a030c0cb0192340a02ecbcf02162e52008c5b50021015e03a908c80a31c5401dc735005303143788733005245a4150829d01e900ae0788fbe805300a437980c51ef600ac37886ed0dde1ccc35c805120b241b484b901500764b94449889f00ae139c9198ebd1e4249ac02e88091fed015e01580c50dda014482c86ef212e1bcc7bd86f120da00ec9728893113e1ccc05e82b30205014601480c500561bcc37886ef0e66015c93d8809061a0144032806101fd019680e905120aa0acc074406180c2019415980f90172224c1d7870f2ad101963ee904680c34114159809880a3015c93d830d0052202437980c51ef600ac37886ef0e661ae436c84e72e8645cc97480e30bd2014406c80611142228c8be893b04ae019482e8f6920be1c3c3c883b70f95018613982770e1e417c1d68f7080af1bcc0628f7b00561bc437787330d721b6402b84e724664ba4071806100f6017478e8f232f323bfa03dd00d202e404c91580d480bb017475f905b24d64264915909280c322848be825700ca4174806905b1e3a3da439c831300c2415c915905e80cb0de47ef40578de63dec01586f10dde1ccc02b88a122fa03e415980fd2055015e01586f10e66040c159806500ae03b2032c07b1d41015e06b80651d6a421402b926b0e1609e405c92cb075204047b7406581ae01944a2925d23ee0ea405c95330c163a2c0458f6c82074074805903100ca251492e903d23ee3d9c1d490470203182ca9940d9a01a405c06ac7dd203100a60628029003a4122014c0c50de21ccc01480d9054245a406a40f581ea40aa06ac0d520e50366062802b0e66036207fd00b00f60acc75040fd80764074972904481f33dec071809925ca03b6828905501d3022c75640d98de63dec37886ef0db241cc80d90610076095c449889f01d2036493d830d2616422c915909481b30a94076909b024a017479240c58dde1bb406c80d3018903ce0fc803925a1036609587330dda03642ca40d7a0d23ae4045907e817b03cc836407ba01e022c808402b853e0ac415a86f30de21bb437787330db23ddc015902b208a40f48058ea701ea48f47b39041205608f491590470f221c3c17f807b0ea207aa015cae70e6602f4350802a817b1ccc37786ed01ae02f493d922b1f165d0a05ed2d9053e0ac407c80bd01f9035e15882b50de21ccc07f86a101ad03fe399802b8056165207ec02b03fe165a07cc6a12456017a07acea7011640c2079d08301163af2078ce9301163f2a074c60500be49ea073c01519e1036637780d390464a92027c0870d4202a200ec0e9009e0d4400e835519ee371406c8ca310aa0d2c69e401d8056208c0158667003a4f64015401d8056189400e80d30562039c04e804a81cf00ac3508fbc81a700ac31280d301bf02747ec40d380561a8406e4085904646a2025cfaf05623f6200ec01d01b20d541a883f507e60d2c0258c7f19a6346442a8d6a80970d2c042801d07da0d541fa8d2706a2338406c804b191902c60cf8679088a004c8f887bf10f64c1c86089b6809f00742f4804f033e00ac4118667003a077c06c938301e23d8c31581d7245202c406f404f8056208c33f80e901b20d541a88c5d01e62c6c4cc804f193a027464f80d301cd03ce2f480f1803a077c087802a81d300741fa802b10463ef415880de801f1ee400740e7a75a13e43c6401d805604a400e4099a10e3b04045906e80b70f7402d401d80564e0c015800101ce03a491487cf0cfe259c992834b01321a6c946927b0039039e015800100ce18b4313834b00560d449ef882301cd03be95393431041039e333869501ce108c2148e5e81cf199c07388052702499c9d387b10fb2) (ReplayFast.packedGroup 6 0x39ac7fe90808093021408a87d32e7a0354230808b026a042c06784e300ca1d9c026842900b5007e00f80850e4d007e086808700da01a45b68baf08ba007c0eb8b59034652f444588731266014c7048f350f9205945e18f5b03de00d4024922b000a044a034c10d175e007c5ac83ed08e6021c03681a301b201a47b18ba1081a07b40b78f44810f041408680f1007d007e042810d0116007c5b68473010e3a5c86680cf00da2d3403280891781007e0868baf0132033c050801f007f01545e1401f810a033c04e8041001200fc063801f1c5a02fc04840a1821a2f040368075015a2f0c086800f070e2e8204cc0090221023e067807a811b025c56a401f803e0812043c00901f9020e08680a31cfe000a03fc509027d01ce083815c80e3043406c812f08a203ac0518ee680cf002431c405f821a0492008c3f508fe23ac474890b10e620f4017809d03e200443f540138cf2067c0b88073081e013cbb387dd0025016e2a880a501ea00247fe807f0cc10146028872901b901460288ff2803b049c00e404f93c659ba01dc04f00760132027c067009a00e4047815c803b037c0048639009a007407a80bd1c7e3ff42c8404d8152021c05e804c808f03e404e80051fb1008629280d680170074005802100062e1ca1a8b9901aa0d3c080402180160074075807101aa3b9a005c00b1b7a33d4a178dc28017011c038843f0016220c23f400b887e011c038800b0ac6085c0278d7b06ee0082027c563089e0fac08d8da08043011c038804f0886008470583f11b79008644088ad001636f40108cf4801721f4473888110ba5bd423e81330016114cade4047803a000c0238b86809f35b46bd886d19b5011e4368bc2808b5e848859682805300247ce4025820a002606c80088047036402840098012008c06d802501b60142004c00901b65dba004c00901b604fc0148005004603b40228051017a017a022c01d008e00aa004c02301b6011405e804f0176036c004404f808a02f401180db004b009474d404581b6037a011c1f9004500fe022818301ee00fa012cff3011a3f5200fc0a7003e1334012911c803f007c01180a12a6a016c04c80b90b2201040ae80af0182013c40494511c52020c10382af1cf502be050805b0b220104a9a815d0046023e00280c08107154433080bf2785016e7eb802381b60284011911d003e02f402d8087000a017ea9a80230502057202dc02301b6028400f80bd040203b492180831eb24474037953502ba3f6c02d8035101226cc7ee405b8bde277200fc0a71fc6007c02d808f00be02bc07680f50186146405b95328187016c002911d009902de5479423278204f2057c08f0116048a02fc05f003d023e7f180a10b21007e050801f00b7008c012812d099a367a00fc0a7011e100c02d808f014e007c05b8403040e02a48938958811f02dca9a815d011e029c04280c301c2022c4e080c5015e0f7405440c5823a4a7406040b7814e04dca9a815d021e029c02880ed018a54cc05b40c5814e3f8c02880f501da259c026927b0a3102de28c804c80a30014028811c80d70214062402b805604fc05b403b80d600ea022c02301ee377c260803f808a00fa091c085018501260678048821f043c01a411382ce023409c410f871a3d8a023c01d008e1322086c01d00f5039600e85908013008c076810f22ea1ae4004401d803a02f403340919d2a3f940488fc081773fcc74d80911f91026e04b81588127025c40240398072470a016c28f0986270426286b9295200b2035c7170229010601284cd004603dc04581230082168c5848a77008a044a020c02300820acc7ce40418046010401284cd0151010601284cd01ee008c020806f13824e3404580c300d6466415788091cf501ae011804121b201bc4ac404581ee2b64307813c804b03dc01180450116030c06a8024808b02ec053809b0046131c262806b0125009604780bb070a029c04d8023014204a403790d9004a0abc4ac402581ee008c0508e970136023c05d80a7070a04a403789c1271a132435c84e7011604340228551178a009409280c30dfe0394404833523320ae2012c02515e20b9c1ab927b01c904a607f81070b4616442a8812881cb40e481a8781206d02ee07280a702824c640118143014e139c05d8f610812504a0a1c0a7004603dc2d186b303e62a7a0a0c0e5014e008c05440e5814e00a439a871900460acc81940b581ca03ac05a9704827f1c6401d401b8de2006a09ec08b0426445209dc0f70076001473140c780760014528409394ee168c0f98092816302c406340d381a6031a04ac095018d013e02780c6826f5dc406340938126031a03bc077018d04d69e880c6826324b406340498092031a03cc079018d04be9c080c68087010c0634127824e031a00dc01b018d033606680c6825b4d4c063405f80be031a095c2dd018d04a655480c682472a9c063412193ce031a08fc42f018d047630280c6823726940634119934e031a08bc9b1018d04567e880c682272c7c06341118d56031a087d481018d043635280c682174a1c06341098492031a083d321018d04169c180c68207485406341019da2031a07fd231018d03f690080c681f3488c06340f78cfa031a07ac695018d03c630f80c681db18b406340e98c56031a071c625018d038633180c681b718c406340d99046)) (q (ReplayFast.packedGroup 5 0x5c3c037805b009100b600e80611db500ae01580650ad601840174021800a003401680350ad60134036803d004100d600e80611de500b6081808b01c200b2002c10500a202f43f8809d01be3f7c00280350fba012c7cd4007817a002402b806700e610fc003957f182a011c04a402f9dce3b6c000802f017a3b7474a8053129d010e02e801300ad003603a802500b2114408c800107ea10fc06c810500f603940718063008600340098d4c80b3088422880d101b2046402f80591e3101d606c807080e717a40048221187600bcbc580731d2501c60458051019e01aa01cc03119e5005e0388017087e245c02e88850b8900ce43e80388043008444e803280e300e498d8016800701c400140118022000a023c085008d01ce08680f280db043405a40698156000a030c06100050196086809e805f00bc0014043821a010a00bc0170005018e04280cc800f001c001400d801a000a02dc10d2b3101665c4800280af04340ae40558dd2000a029c10d24250136086972c80935b74001403f9d3e000a01cc563000500c60648002804f03ec001401f8196000a00ec10d01d5003e086800f02b90066059807f0121003e001810d005e08840cf8e9500723d6a001c0d1021a006402a80d9178601cc086801900aa2f0c06c8bc1003e000c046808301d6041407480e51de9000e086801916da043400c80551786003c5d0801f000650bc1c38b8102122eba00cc10d003a006400f8003004e2edc0848030803b041407880e901b2008c00e4019821a11d400c815d007e03c4082403f821a007c001803f006321b4018403f821a009c22a801f004a000401f80812d86018c5d4403f821a1144013801f000604645cc881917ad006601f810d08aa006401387c9003e009400081a305de0fd40018e1d077e1044121835d04e229fc47288e9058e20f478887e90e5a12da01fc01f004a000446688e92145006600f80250002068c3e482ef004e007c012800103461f2422a83f5087e11e447288e9119224bc41e8e1d077e006478887e906ba4c2c39681d0804f00942d7801f0002043400f800300f603640828e410136048401384ad0a3e147428380e31d363fcc7ea806d00b2523442391c7062214c47778a0c807711cc095401f803e0412014c085223a0134032810d08e211cc1ab80290075007e00f808508e2047c04a807b019e016c032922b0099007e086801f026211d41ab80d91f51007e00f803f009202142368065013a46a47f280bd1fb1012603c803f810a0434036801f009200fc2368bc1022e021404e806501de015a01fc10d00da007c024846d178200fc04280e9013a01940778075009a) (ReplayFast.packedGroup 4 0x20a002403a800101a20014006800700ae0364047800b00c60204007874d000610fc2228c9f193a01a400b8c5c8007001406c800d00c6020400380572cf6013c43e87a311ce530c001400f81b2034c04987a30872013a005c00d011e036401d801d001e002c0748ef88017036408f809700f9001e003800b000e008a007c01f00620054041400d8046002a002c0d900a2034406c8097001e00340028fe30246018c06780e31b7a004405880568023025c007800d000a039c091806301c6010a007c0d9004a01c40004005800a007c02a803f10b6103c019400d800a009c33d8036801702747f9809d1fca02f406f400781c60412002c0d1004a0014006800700f6033c030800b00ae038c76e400b800a01ec0678001001a018400380131dba03a40054007801a0014047801c800b003400380e5000a01342af800f129e006c00c400f81ca157c0048019008200a2002c00701ca022c002800901b2048a002c00701ca003400d80050aa200840078edd1c5201dc01880390022342a010c00d180630ec0188044800b001c072800d00360014ae6809d0042300c0188edc8043003c09d8fe4803702f40284007800a00341108021001200ac016808b00d6001c07f80df0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43722 : (runProg 6 (evenMask 217) (s43722,get4 s43722 0) p43722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [51, 53] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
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
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h24 h40 h44 h46 h56 h60 h64 h80 h84 h103 h120 h124 h126 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s43722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 (R Z3206 u125 125) 126),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨Z611,(R Z4090 u103 103),Z611,Z611⟩,⟨Z1445,Z4957,Z1445,Z1445⟩,⟨Z2219,(R Z5999 u40 40),Z2219,Z2219⟩⟩,⟨⟨Z163,Z3455,(R Z7770 u40 40),Z163⟩,⟨(R u84 Z969 84),Z4352,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5237,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2412 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z315,Z3645,Z315,Z315⟩,⟨Z1142,Z4527,Z1142,Z1142⟩,⟨Z1846,Z5468,Z1846,Z1846⟩,⟨Z2575,(R (R Z7068 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z499,Z3856,Z499,Z499⟩,⟨Z1330,Z4802,Z1330,Z1330⟩,⟨(R Z2002 u40 40),(R Z5625 u103 103),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u56 Z2841 56),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R Z3263 u125 125) 127),(R Z7637 u24 24),(R u65 Z31 65)⟩,⟨Z724,Z4199,Z724,Z724⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4982,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2270,(R (R Z6314 u16 16) u80 80),Z2270,Z2270⟩⟩,⟨⟨(R u84 Z184 84),Z3500,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1025 84),Z4421,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5261,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2478,(R Z6810 u40 40),Z2478,Z2478⟩⟩,⟨⟨(R Z348 u103 103),Z3686,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1175,Z4567,Z1175,Z1175⟩,⟨Z1863,Z5514,Z1863,Z1863⟩,⟨(R u113 Z2614 113),(R Z7147 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z521,Z3954,Z521,Z521⟩,⟨Z1356,Z4827,Z1356,Z1356⟩,⟨(R u45 Z2095 45),Z5673,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2942 u125 125),(R (R (R Z7429 u16 16) u24 24) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3337,(R (R Z7662 u24 24) u40 40),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4220,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1505 29),Z5007,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2303 45),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u14 Z249 14),Z3564,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u84 Z1041 84),Z4449,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1756,Z5418,Z1756,Z1756⟩,⟨(R u113 Z2510 113),(R Z6860 u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z391,Z3739,Z391,Z391⟩,⟨Z1200,Z4651,Z1200,Z1200⟩,⟨Z1930,Z5542,Z1930,Z1930⟩,⟨(R u113 Z2713 113),(R Z7227 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z545,Z4008,Z545,Z545⟩,⟨Z1385,(R Z4851 u103 103),Z1385,Z1385⟩,⟨Z2164,Z5720,Z2164,Z2164⟩,⟨(R u60 Z3002 60),(R (R (R Z7446 u16 16) u44 44) u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3399,(R (R Z7711 u40 40) u64 64),(R u1 Z102 1)⟩,⟨(R u84 Z923 84),Z4322,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1580 93),Z5213,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6563,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨Z289,Z3596,Z289,Z289⟩,⟨(R Z1116 u24 24),Z4493,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1800,Z5443,Z1800,Z1800⟩,⟨(R u49 Z2526 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3813,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1281 93),Z4745,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,Z5591,Z1966,Z1966⟩,⟨Z2770,(R (R Z7305 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z567,Z4064,Z567,Z567⟩,⟨Z1413,Z4889,Z1413,Z1413⟩,⟨Z2185,(R Z5790 u103 103),Z2185,Z2185⟩,⟨(R u60 Z3067 60),(R (R (R Z7466 u16 16) u40 40) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3242 127),(R Z7538 u64 64),(R u65 Z19 65)⟩,⟨Z615,Z4095,Z615,Z615⟩,⟨(R u84 Z1453 84),Z4961,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2224,(R (R Z6110 u16 16) u80 80),Z2224,Z2224⟩⟩,⟨⟨(R Z167 u20 20),Z3462,(R Z7774 u40 40),(R Z167 u20 20)⟩,⟨Z979,Z4376,Z979,Z979⟩,⟨(R Z1653 u80 80),Z5241,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2435,Z6770,Z2435,Z2435⟩⟩,⟨⟨Z319,Z3654,Z319,Z319⟩,⟨Z1146,Z4531,Z1146,Z1146⟩,⟨Z1850,Z5476,Z1850,Z1850⟩,⟨(R u49 Z2587 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3860,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1336,Z4807,Z1336,Z1336⟩,⟨Z2071,Z5638,Z2071,Z2071⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R Z7414 u16 16) u80 80),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z3306 126),(R (R Z7642 u24 24) u64 64),(R u1 Z36 1)⟩,⟨(R (R Z747 u13 13) u16 16),Z4204,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),Z4991,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2277,(R (R (R Z6322 u16 16) u44 44) u80 80),Z2277,Z2277⟩⟩,⟨⟨Z189,Z3527,Z189,Z189⟩,⟨(R u84 Z1029 84),Z4427,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1723,(R Z5269 u103 103),Z1723,Z1723⟩,⟨(R Z2485 u80 80),(R (R Z6822 u24 24) u44 44),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z352 u103 103),Z3710,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1180,Z4596,Z1180,Z1180⟩,⟨Z1868,Z5522,Z1868,Z1868⟩,⟨Z2628,(R Z7180 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z528,Z3984,Z528,Z528⟩,⟨Z1360,Z4831,Z1360,Z1360⟩,⟨(R u109 Z2121 109),(R Z5681 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2961 60),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3352,(R (R (R Z7666 u24 24) u40 40) u64 64),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4227,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),Z5023,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2309 45),(R Z6471 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u14 Z261 14),Z3572,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1070 93),Z4469,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,Z5422,Z1762,Z1762⟩,⟨(R u113 Z2514 113),Z6881,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3759,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u84 Z1232 84),Z4673,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5553,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u113 Z2726 113),(R (R Z7277 u44 44) u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z550,Z4016,Z550,Z550⟩,⟨Z1396,(R Z4860 u103 103),Z1396,Z1396⟩,⟨Z2171,Z5732,Z2171,Z2171⟩,⟨(R u60 Z3009 60),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3422,(R (R Z7741 u40 40) u44 44),(R u65 Z116 65)⟩,⟨Z928,Z4326,Z928,Z928⟩,⟨(R u93 Z1590 93),Z5217,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2360 109),(R Z6575 u44 44),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z296,Z3616,Z296,Z296⟩,⟨Z1120,Z4515,Z1120,Z1120⟩,⟨Z1815,Z5447,Z1815,Z1815⟩,⟨(R u49 Z2531 49),(R (R Z6981 u24 24) u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 Z465 14),Z3827,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1293 93),Z4771,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1972,Z5599,Z1972,Z1972⟩,⟨(R u126 Z2780 126),(R Z7345 u40 40),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4072,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1419,Z4925,Z1419,Z1419⟩,⟨Z2189,Z5802,Z2189,Z2189⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R (R Z7470 u16 16) u44 44) u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3246 127),(R Z7597 u40 40),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4101,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),Z4969,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2235,(R (R Z6294 u16 16) u80 80),Z2235,Z2235⟩⟩,⟨⟨Z176,Z3467,(R (R Z7797 u40 40) u44 44),Z176⟩,⟨(R u84 Z1016 84),Z4380,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1657 u80 80),Z5249,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R Z6782 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z328,Z3672,Z328,Z328⟩,⟨Z1165,Z4535,Z1165,Z1165⟩,⟨Z1855,Z5488,Z1855,Z1855⟩,⟨(R u49 Z2591 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3864,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1343,Z4815,Z1343,Z1343⟩,⟨(R (R Z2079 u103 103) u120 120),Z5656,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u49 Z2895 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,(R (R Z7652 u24 24) u40 40),(R u1 Z40 1)⟩,⟨Z768,Z4209,Z768,Z768⟩,⟨(R u93 Z1493 93),Z4995,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2286,(R (R Z6330 u16 16) u80 80),Z2286,Z2286⟩⟩,⟨⟨(R u65 Z221 65),Z3534,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1033 84),Z4436,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1734,Z5278,Z1734,Z1734⟩,⟨(R u49 Z2492 49),(R Z6841 u44 44),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3718,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1187,(R Z4623 u103 103),Z1187,Z1187⟩,⟨(R u45 Z1873 45),Z5526,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2664 84),(R (R Z7192 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z532,Z3994,Z532,Z532⟩,⟨Z1370,Z4839,Z1370,Z1370⟩,⟨Z2144,Z5708,Z2144,Z2144⟩,⟨(R u126 Z2979 126),(R (R (R Z7437 u16 16) u44 44) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩,⟨⟨⟨Z88,Z3372,(R Z7689 u40 40),Z88⟩,⟨(R Z904 u20 20),Z4234,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5036,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2315 109),Z6534,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u14 Z265 14),Z3579,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1083 93),Z4475,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1773,Z5431,Z1773,Z1773⟩,⟨(R u113 Z2518 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3763,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u84 Z1239 84),Z4736,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z1951,(R Z5561 u103 103),Z1951,Z1951⟩,⟨(R u56 Z2738 56),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z557,Z4024,Z557,Z557⟩,⟨Z1404,Z4869,Z1404,Z1404⟩,⟨Z2176,Z5754,Z2176,Z2176⟩,⟨(R u127 Z3042 127),(R (R Z7458 u16 16) u80 80),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,(R Z7746 u40 40),(R u65 Z127 65)⟩,⟨Z954,Z4331,Z954,Z954⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5225,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2383 45),(R (R Z6603 u40 40) u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z302,Z3620,Z302,Z302⟩,⟨Z1125,Z4519,Z1125,Z1125⟩,⟨Z1822,Z5455,Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R Z7008 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z472 14),Z3831,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1309,Z4775,Z1309,Z1309⟩,⟨Z1976,Z5603,Z1976,Z1976⟩,⟨(R u56 Z2791 56),(R Z7375 u40 40),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4077,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u60 Z1426 60),Z4930,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2210 u44 44),Z5838,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3195 126),(R (R Z7477 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 (R Z3258 u125 125) 127),(R Z7610 u40 40),(R u65 Z27 65)⟩,⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4194,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1474 29),Z4973,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2239,(R (R Z6306 u16 16) u80 80),Z2239,Z2239⟩⟩,⟨⟨Z180,Z3493,(R Z7813 u40 40),Z180⟩,⟨(R u84 Z1020 84),Z4401,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5253,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2469,(R (R Z6791 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z334,Z3680,Z334,Z334⟩,⟨(R Z1171 u24 24),(R Z4558 u103 103),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1859,Z5510,Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z516,Z3881,Z516,Z516⟩,⟨Z1350,Z4819,Z1350,Z1350⟩,⟨Z2083,(R Z5664 u103 103),Z2083,Z2083⟩,⟨(R u113 Z2928 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3327,(R Z7656 u24 24),(R u1 Z44 1)⟩,⟨(R Z774 u80 80),Z4215,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1500,Z5003,Z1500,Z1500⟩,⟨(R Z2292 u124 124),(R (R Z6339 u16 16) u80 80),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3542,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1037 84),Z4443,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1749,(R Z5286 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2506 113),(R (R Z6856 u40 40) u44 44),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z382,Z3724,Z382,Z382⟩,⟨Z1196,(R Z4629 u103 103),Z1196,Z1196⟩,⟨(R u109 Z1905 109),(R Z5534 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z541,Z4004,Z541,Z541⟩,⟨Z1381,Z4843,Z1381,Z1381⟩,⟨(R (R Z2158 u44 44) u46 46),Z5712,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u126 Z2991 126),(R (R Z7441 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3392,(R Z7707 u40 40),(R u1 Z92 1)⟩,⟨Z908,Z4317,Z908,Z908⟩,⟨(R u29 Z1556 29),Z5209,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2321 109),(R Z6543 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z277,Z3591,Z277,Z277⟩,⟨Z1101,(R Z4484 u103 103),Z1101,Z1101⟩,⟨Z1788,(R Z5435 u103 103),Z1788,Z1788⟩,⟨Z2522,(R (R Z6937 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3774,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,Z4740,Z1254,Z1254⟩,⟨Z1960,Z5587,Z1960,Z1960⟩,⟨(R u56 Z2750 56),(R (R (R Z7299 u16 16) u40 40) u80 80),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z562,Z4054,Z562,Z562⟩,⟨Z1409,(R Z4877 u103 103),Z1409,Z1409⟩,⟨Z2180,(R Z5763 u103 103),Z2180,Z2180⟩,⟨(R Z3049 u124 124),(R (R (R Z7462 u16 16) u40 40) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨Z141,Z3439,(R (R Z7753 u44 44) u64 64),Z141⟩,⟨(R Z960 u20 20),Z4346,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5229,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2395 45),(R (R Z6651 u44 44) u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z308,Z3639,Z308,Z308⟩,⟨Z1134,(R Z4523 u103 103),Z1134,Z1134⟩,⟨(R (R Z1840 u40 40) u44 44),Z5459,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2555 113),(R (R Z7021 u44 44) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z483,Z3842,Z483,Z483⟩,⟨Z1322,Z4779,Z1322,Z1322⟩,⟨(R Z1998 u40 40),(R Z5617 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2813 u63 63),(R (R Z7400 u16 16) u80 80),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z600,Z4083,Z600,Z600⟩,⟨Z1440,Z4953,Z1440,Z1440⟩,⟨(R Z2214 u44 44),Z5987,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3199 126),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u126 (R Z3207 u125 125) 126),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z11 1)⟩,⟨(R Z612 u80 80),(R Z4091 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u84 Z1447 84),(R Z4958 u103 103),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2220,Z6006,Z2220,Z2220⟩⟩,⟨⟨(R Z164 u20 20),Z3456,(R Z7771 u40 40),(R Z164 u20 20)⟩,⟨(R u84 Z970 84),Z4370,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1641,Z5238,Z1641,Z1641⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6756 u40 40),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨Z316,Z3649,Z316,Z316⟩,⟨Z1143,Z4528,Z1143,Z1143⟩,⟨Z1847,(R Z5473 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2576 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z500,Z3857,Z500,Z500⟩,⟨Z1332,Z4804,Z1332,Z1332⟩,⟨Z2003,(R Z5626 u103 103),Z2003,Z2003⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R (R Z7411 u16 16) u24 24) u80 80),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 (R u126 Z3293 126) 127),(R Z7638 u24 24),(R u65 Z32 65)⟩,⟨Z741,Z4200,Z741,Z741⟩,⟨(R u93 Z1484 93),(R Z4983 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2272,(R (R Z6315 u16 16) u80 80),Z2272,Z2272⟩⟩,⟨⟨Z185,Z3503,Z185,Z185⟩,⟨(R u84 Z1026 84),Z4422,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5262,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2482,Z6816,Z2482,Z2482⟩⟩,⟨⟨(R Z349 u103 103),Z3688,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1177,Z4571,Z1177,Z1177⟩,⟨Z1864,Z5515,Z1864,Z1864⟩,⟨(R u113 Z2615 113),(R Z7148 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z522,Z3976,Z522,Z522⟩,⟨Z1357,Z4828,Z1357,Z1357⟩,⟨(R u109 Z2110 109),Z5674,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,(R (R (R Z7430 u16 16) u24 24) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3339,(R (R Z7663 u24 24) u40 40),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4222 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5016,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2304 45),(R Z6450 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩⟩,⟨⟨(R u14 Z255 14),Z3566,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1042,Z4450,Z1042,Z1042⟩,⟨Z1759,Z5419,Z1759,Z1759⟩,⟨(R u113 Z2511 113),(R Z6861 u40 40),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z392,Z3741,Z392,Z392⟩,⟨(R u84 Z1228 84),Z4653,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1931,(R Z5543 u103 103),Z1931,Z1931⟩,⟨(R u113 Z2714 113),(R Z7240 u40 40),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z546,Z4012,Z546,Z546⟩,⟨Z1389,Z4852,Z1389,Z1389⟩,⟨Z2165,(R Z5725 u103 103),Z2165,Z2165⟩,⟨(R u60 Z3003 60),(R (R Z7447 u16 16) u80 80),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3401,(R Z7733 u40 40),(R u1 Z103 1)⟩,⟨(R u84 Z924 84),Z4323,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1581 93),(R Z5214 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2356 109),(R Z6567 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z292,Z3613,Z292,Z292⟩,⟨(R Z1117 u24 24),Z4494,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1812 u103 103),Z5444,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2528 49),(R (R Z6943 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z455,Z3817,Z455,Z455⟩,⟨(R u93 Z1286 93),Z4746,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z5592,Z1967,Z1967⟩,⟨(R u126 Z2777 126),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z568,Z4066,Z568,Z568⟩,⟨Z1414,Z4922,Z1414,Z1414⟩,⟨Z2186,(R Z5791 u103 103),Z2186,Z2186⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3243 127),(R (R Z7570 u24 24) u40 40),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),Z4096,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u84 Z1456 84),Z4966,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨Z2225,(R (R Z6111 u16 16) u80 80),Z2225,Z2225⟩⟩,⟨⟨(R u84 Z173 84),Z3463,(R (R Z7775 u40 40) u64 64),(R u84 Z173 84)⟩,⟨Z980,Z4377,Z980,Z980⟩,⟨Z1654,Z5242,Z1654,Z1654⟩,⟨(R (R (R (R Z2456 u40 40) u44 44) u46 46) u64 64),(R Z6771 u40 40),(R (R (R (R Z2456 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2456 u40 40) u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z320,Z3656,Z320,Z320⟩,⟨Z1147,Z4532,Z1147,Z1147⟩,⟨Z1852,(R Z5481 u103 103),Z1852,Z1852⟩,⟨(R u49 Z2588 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3861,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1337,Z4808,Z1337,Z1337⟩,⟨Z2074,Z5653,Z2074,Z2074⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R (R Z7415 u16 16) u40 40) u80 80),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,(R (R Z7644 u24 24) u40 40),(R u1 Z37 1)⟩,⟨(R (R Z748 u13 13) u16 16),Z4206,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),Z4992,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2279,(R (R (R Z6323 u16 16) u44 44) u80 80),Z2279,Z2279⟩⟩,⟨⟨(R u1 Z195 1),Z3528,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1030 84),Z4428,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1729,Z5270,Z1729,Z1729⟩,⟨(R Z2486 u80 80),(R (R Z6828 u24 24) u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z353,Z3713,Z353,Z353⟩,⟨Z1181,Z4603,Z1181,Z1181⟩,⟨Z1869,Z5523,Z1869,Z1869⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z7188 u16 16) u80 80),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z529,Z3990,Z529,Z529⟩,⟨Z1365,Z4832,Z1365,Z1365⟩,⟨(R u109 Z2122 109),(R Z5682 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),(R (R Z7434 u16 16) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3355,(R (R Z7667 u24 24) u44 44),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4231,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5024,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R Z6490 u24 24) u64 64),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩⟩,⟨⟨(R u14 Z262 14),Z3574,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u93 Z1076 93),Z4470,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R Z5423 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2515 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3760,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u84 Z1233 84),Z4675,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5554,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R Z2731 u125 125),Z7283,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z551,(R Z4019 u103 103),Z551,Z551⟩,⟨Z1400,Z4861,Z1400,Z1400⟩,⟨Z2173,Z5733,Z2173,Z2173⟩,⟨(R Z3025 u63 63),(R (R (R Z7453 u16 16) u40 40) u80 80),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3427,(R Z7742 u40 40),(R u65 Z118 65)⟩,⟨Z934,Z4327,Z934,Z934⟩,⟨(R u93 Z1591 93),Z5222,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6578,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z297 u78 78),Z3617,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1121 u24 24),Z4516,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1817 u103 103),Z5448,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2532 49),(R Z6991 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z466 14),Z3828,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u93 Z1299 93),Z4772,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1973,(R Z5600 u103 103),Z1973,Z1973⟩,⟨(R Z2783 u120 120),Z7351,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4074,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u60 Z1420 60),Z4926,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2203,(R Z5817 u103 103),Z2203,Z2203⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R (R Z7471 u16 16) u44 44) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3247 127),(R (R Z7605 u40 40) u44 44),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4102,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z4970,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2236,(R (R Z6298 u16 16) u80 80),Z2236,Z2236⟩⟩,⟨⟨(R u84 Z177 84),Z3488,(R (R Z7799 u40 40) u44 44),(R u84 Z177 84)⟩,⟨(R u84 Z1017 84),Z4381,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1658 u80 80),(R Z5250 u103 103),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46) u64 64),(R (R (R Z6785 u16 16) u40 40) u80 80),(R (R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46) u64 64),(R (R (R (R (R Z2461 u16 16) u40 40) u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z329,Z3675,Z329,Z329⟩,⟨Z1167,Z4536,Z1167,Z1167⟩,⟨Z1856,Z5489,Z1856,Z1856⟩,⟨Z2600,(R (R Z7077 u16 16) u80 80),Z2600,Z2600⟩⟩,⟨⟨(R Z511 u78 78),Z3866,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1347,Z4816,Z1347,Z1347⟩,⟨(R (R Z2080 u103 103) u120 120),Z5657,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2916,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3321,(R (R Z7653 u24 24) u44 44),(R u1 Z41 1)⟩,⟨(R Z771 u80 80),Z4210,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1494 93),Z4996,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2289 u124 124),(R (R Z6334 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3536,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1034 84),(R Z4438 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1735,Z5279,Z1735,Z1735⟩,⟨(R u49 Z2496 49),(R Z6847 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3719,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1190,(R Z4624 u103 103),Z1190,Z1190⟩,⟨(R u45 Z1879 45),Z5527,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2670 84),(R (R Z7193 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z534,Z3998,Z534,Z534⟩,⟨Z1374,Z4840,Z1374,Z1374⟩,⟨Z2145,(R Z5709 u103 103),Z2145,Z2145⟩,⟨Z2982,(R (R Z7438 u16 16) u80 80),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3375,(R Z7690 u44 44),(R u1 Z89 1)⟩,⟨(R Z905 u20 20),Z4235,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1553,Z5037,Z1553,Z1553⟩,⟨(R u109 Z2317 109),Z6535,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u14 Z267 14),Z3581,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1088 93),Z4479,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1782,Z5432,Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3764,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1241,Z4737,Z1241,Z1241⟩,⟨Z1953,Z5566,Z1953,Z1953⟩,⟨Z2744,(R (R Z7296 u16 16) u80 80),Z2744,Z2744⟩⟩,⟨⟨Z559,Z4030,Z559,Z559⟩,⟨Z1406,Z4870,Z1406,Z1406⟩,⟨Z2177,Z5755,Z2177,Z2177⟩,⟨(R u127 Z3043 127),(R (R Z7459 u16 16) u80 80),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3434,(R (R Z7747 u40 40) u64 64),(R u65 Z128 65)⟩,⟨(R Z957 u20 20),Z4335,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5226,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2384 45),(R Z6630 u44 44),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z303,Z3632,Z303,Z303⟩,⟨Z1128,Z4520,Z1128,Z1128⟩,⟨Z1828,(R Z5456 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2552 113),(R (R Z7009 u40 40) u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z476 14),Z3832,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1316,(R Z4776 u103 103),Z1316,Z1316⟩,⟨Z1989,Z5608,Z1989,Z1989⟩,⟨(R u56 Z2793 56),(R Z7381 u44 44),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z593,Z4078,Z593,Z593⟩,⟨(R u60 Z1429 60),Z4931,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2211 u44 44),(R (R Z5970 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u126 Z3196 126),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 (R Z3259 u125 125) 127),(R (R Z7611 u40 40) u64 64),(R u65 Z28 65)⟩,⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4195,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1476 29),Z4974,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2240,(R (R Z6307 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨(R u84 Z181 84),Z3495,(R (R Z7814 u40 40) u64 64),(R u84 Z181 84)⟩,⟨(R u84 Z1021 84),Z4402,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5258,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2472,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z340,Z3682,Z340,Z340⟩,⟨(R Z1172 u24 24),(R Z4560 u103 103),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1860,Z5511,Z1860,Z1860⟩,⟨(R u113 Z2605 113),(R (R Z7117 u24 24) u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z517,Z3898,Z517,Z517⟩,⟨Z1353,Z4820,Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z5665,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),(R (R (R (R Z7426 u16 16) u24 24) u40 40) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3328,(R (R Z7659 u24 24) u64 64),(R u1 Z45 1)⟩,⟨Z776,Z4216,Z776,Z776⟩,⟨(R u29 Z1501 29),(R Z5004 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2293 u124 124),(R (R Z6342 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3543,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1038 84),Z4444,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1751,(R Z5287 u103 103),Z1751,Z1751⟩,⟨(R u113 Z2507 113),(R Z6857 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z383,Z3733,Z383,Z383⟩,⟨Z1197,(R Z4630 u103 103),Z1197,Z1197⟩,⟨(R u109 Z1906 109),Z5535,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2688 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z542,Z4005,Z542,Z542⟩,⟨Z1382,Z4844,Z1382,Z1382⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5717 u103 103),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2992,(R (R Z7442 u16 16) u80 80),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3393,(R Z7708 u40 40),(R u1 Z99 1)⟩,⟨(R u84 Z920 84),Z4318,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u29 Z1564 29),Z5210,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2322 109),Z6546,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z283,Z3593,Z283,Z283⟩,⟨Z1102,Z4487,Z1102,Z1102⟩,⟨Z1789,Z5436,Z1789,Z1789⟩,⟨(R u49 Z2523 49),(R (R (R Z6938 u16 16) u40 40) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3787,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1255 29),Z4742,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1961,Z5588,Z1961,Z1961⟩,⟨(R Z2759 u62 62),(R (R (R Z7300 u16 16) u44 44) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z563,Z4055,Z563,Z563⟩,⟨Z1410,(R Z4878 u103 103),Z1410,Z1410⟩,⟨Z2182,Z5769,Z2182,Z2182⟩,⟨(R u60 Z3054 60),(R (R (R Z7463 u16 16) u40 40) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨Z146,Z3451,(R Z7758 u64 64),Z146⟩,⟨Z962,Z4349,Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),Z5230,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2397 45),Z6655,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z309,Z3641,Z309,Z309⟩,⟨Z1135,(R Z4524 u103 103),Z1135,Z1135⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5465 u103 103),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2556 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z488,Z3847,Z488,Z488⟩,⟨Z1327,Z4799,Z1327,Z1327⟩,⟨(R Z1999 u40 40),Z5618,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2828 127),(R (R (R Z7403 u16 16) u40 40) u80 80),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z601,Z4084,Z601,Z601⟩,⟨(R u84 Z1441 84),Z4954,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2215,Z5990,Z2215,Z2215⟩,⟨(R u126 Z3200 126),(R (R Z7484 u16 16) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u126 (R Z3208 u125 125) 126),(R Z7501 u24 24),(R u1 Z16 1)⟩,⟨(R Z613 u80 80),(R Z4092 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u84 Z1450 84),Z4959,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2222,(R (R Z6042 u16 16) u80 80),Z2222,Z2222⟩⟩,⟨⟨(R Z165 u20 20),Z3458,(R Z7772 u40 40),(R Z165 u20 20)⟩,⟨(R u84 Z971 84),Z4373,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1647,(R Z5239 u103 103),Z1647,Z1647⟩,⟨(R u109 Z2421 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z317,Z3651,Z317,Z317⟩,⟨Z1144,Z4529,Z1144,Z1144⟩,⟨Z1848,Z5474,Z1848,Z1848⟩,⟨(R u49 Z2578 49),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z501,Z3858,Z501,Z501⟩,⟨Z1333,(R Z4805 u103 103),Z1333,Z1333⟩,⟨Z2067,(R Z5627 u103 103),Z2067,Z2067⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z7412 u16 16) u80 80),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 (R u126 Z3294 126) 127),(R Z7639 u24 24),(R u65 Z34 65)⟩,⟨(R (R Z745 u13 13) u16 16),Z4202,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),Z4985,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2273,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2273,Z2273⟩⟩,⟨⟨(R u84 Z186 84),Z3505,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1027 84),Z4425,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5263,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2483 u80 80),(R Z6818 u24 24),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z350 u103 103),Z3707,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1178,Z4572,Z1178,Z1178⟩,⟨Z1866,Z5516,Z1866,Z1866⟩,⟨(R u113 Z2616 113),(R (R Z7151 u40 40) u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z524,Z3982,Z524,Z524⟩,⟨Z1358,Z4829,Z1358,Z1358⟩,⟨(R u109 Z2115 109),Z5675,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2949 60),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3341,(R (R Z7664 u24 24) u40 40),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4223 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5021 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2306 45),(R Z6451 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u14 Z256 14),Z3569,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1044 29),Z4451,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1760,Z5420,Z1760,Z1760⟩,⟨(R u113 Z2512 113),(R (R Z6862 u40 40) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z395,Z3756,Z395,Z395⟩,⟨Z1229,Z4655,Z1229,Z1229⟩,⟨Z1943,Z5545,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R Z7247 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z547,Z4013,Z547,Z547⟩,⟨Z1392,Z4853,Z1392,Z1392⟩,⟨Z2166,(R Z5726 u103 103),Z2166,Z2166⟩,⟨(R u60 Z3007 60),(R (R Z7450 u16 16) u80 80),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3412,(R Z7734 u44 44),(R u1 Z104 1)⟩,⟨Z926,Z4324,Z926,Z926⟩,⟨(R u93 Z1582 93),Z5215,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2357 109),(R Z6571 u40 40),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3614,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1118 u24 24),Z4495,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1813 u103 103),Z5445,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2529 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,Z3821,Z459,Z459⟩,⟨(R u93 Z1287 93),Z4769,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1969,Z5593,Z1969,Z1969⟩,⟨(R u126 Z2778 126),Z7323,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z573,Z4070,Z573,Z573⟩,⟨Z1416,Z4923,Z1416,Z1416⟩,⟨Z2187,Z5796,Z2187,Z2187⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7468 u16 16) u44 44) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3244 127),(R Z7580 u40 40),(R u65 Z21 65)⟩,⟨(R Z617 u80 80),Z4099,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1462 u124 124),Z4967,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2230,(R (R Z6174 u16 16) u80 80),Z2230,Z2230⟩⟩,⟨⟨Z174,Z3464,(R Z7776 u44 44),Z174⟩,⟨Z982,Z4378,Z982,Z982⟩,⟨(R Z1655 u80 80),Z5247,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46),(R (R Z6780 u16 16) u80 80),(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46),(R (R (R (R Z2457 u16 16) u40 40) u44 44) u46 46)⟩⟩,⟨⟨Z323,Z3660,Z323,Z323⟩,⟨Z1148,Z4533,Z1148,Z1148⟩,⟨Z1853,(R Z5482 u103 103),Z1853,Z1853⟩,⟨(R u49 Z2589 49),(R (R (R Z7074 u16 16) u40 40) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3862,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1341,Z4813,Z1341,Z1341⟩,⟨(R (R Z2077 u103 103) u120 120),Z5654,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R (R Z7416 u16 16) u44 44) u80 80),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,(R (R Z7645 u24 24) u44 44),(R u1 Z38 1)⟩,⟨(R Z750 u13 13),Z4207,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1490 93),Z4993,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2281,(R (R Z6326 u16 16) u80 80),Z2281,Z2281⟩⟩,⟨⟨(R u1 Z207 1),Z3531,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z1031 84),Z4431,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1730,Z5272,Z1730,Z1730⟩,⟨(R Z2487 u80 80),(R Z6831 u40 40),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z354,Z3715,Z354,Z354⟩,⟨Z1184,Z4604,Z1184,Z1184⟩,⟨Z1870,(R Z5524 u103 103),Z1870,Z1870⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z530,Z3991,Z530,Z530⟩,⟨Z1368,Z4833,Z1368,Z1368⟩,⟨Z2133,Z5688,Z2133,Z2133⟩,⟨(R Z2971 u62 62),(R (R Z7435 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3357,(R (R Z7671 u24 24) u44 44),(R u65 Z71 65)⟩,⟨Z883,Z4232,Z883,Z883⟩,⟨(R u93 Z1531 93),(R Z5030 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),Z6495,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z263,Z3575,Z263,Z263⟩,⟨(R u93 Z1077 93),Z4471,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5425,Z1765,Z1765⟩,⟨(R u113 Z2516 113),Z6907,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z402,Z3761,Z402,Z402⟩,⟨Z1235,Z4676,Z1235,Z1235⟩,⟨(R Z1949 u46 46),(R Z5559 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2734,(R (R Z7293 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z555,(R Z4020 u103 103),Z555,Z555⟩,⟨Z1401,Z4863,Z1401,Z1401⟩,⟨Z2174,Z5738,Z2174,Z2174⟩,⟨(R u127 Z3037 127),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3430,(R Z7743 u40 40),(R u65 Z125 65)⟩,⟨Z936,Z4328,Z936,Z936⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5223,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6591,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z299 u78 78),Z3618,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1122,Z4517,Z1122,Z1122⟩,⟨Z1818,Z5449,Z1818,Z1818⟩,⟨(R u113 Z2549 113),(R Z6994 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 Z470 14),Z3829,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1304,Z4773,Z1304,Z1304⟩,⟨Z1974,Z5601,Z1974,Z1974⟩,⟨Z2787,(R Z7354 u40 40),Z2787,Z2787⟩⟩,⟨⟨(R Z589 u44 44),Z4075,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u60 Z1423 60),Z4928,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2204,(R Z5818 u103 103),Z2204,Z2204⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7472 u16 16) u44 44) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3254 127),(R Z7607 u40 40),(R u65 Z25 65)⟩,⟨(R u14 Z688 14),Z4103,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1472 29),(R Z4971 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2237,(R (R Z6299 u16 16) u80 80),Z2237,Z2237⟩⟩,⟨⟨Z178,Z3489,(R (R (R Z7802 u40 40) u44 44) u64 64),Z178⟩,⟨(R u84 Z1018 84),(R Z4390 u103 103),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1659,Z5251,Z1659,Z1659⟩,⟨Z2466,(R (R (R Z6786 u16 16) u44 44) u80 80),Z2466,Z2466⟩⟩,⟨⟨Z331,Z3677,Z331,Z331⟩,⟨(R Z1169 u24 24),Z4555,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1857,Z5494,Z1857,Z1857⟩,⟨(R u113 Z2602 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨Z1348,Z4817,Z1348,Z1348⟩,⟨(R (R Z2081 u103 103) u120 120),Z5658,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u113 Z2921 113),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,(R Z7654 u24 24),(R u1 Z42 1)⟩,⟨(R Z772 u80 80),Z4211,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1496 93),Z4997,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2290,(R (R Z6335 u16 16) u80 80),Z2290,Z2290⟩⟩,⟨⟨(R u65 Z227 65),Z3538,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1035 84),(R Z4439 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1736,Z5280,Z1736,Z1736⟩,⟨(R u49 Z2497 49),(R Z6848 u40 40),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3721,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1193,(R Z4627 u103 103),Z1193,Z1193⟩,⟨(R u45 Z1880 45),Z5532,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R Z7194 u16 16) u40 40) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z536,Z4000,Z536,Z536⟩,⟨Z1375,(R Z4841 u103 103),Z1375,Z1375⟩,⟨Z2156,Z5710,Z2156,Z2156⟩,⟨(R u126 Z2989 126),(R (R Z7439 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3382,(R Z7697 u40 40),(R u1 Z90 1)⟩,⟨(R Z906 u20 20),Z4236,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1554 29),Z5042,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2318 109),(R Z6538 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z270,Z3582,Z270,Z270⟩,⟨Z1091,(R Z4482 u103 103),Z1091,Z1091⟩,⟨Z1783,Z5433,Z1783,Z1783⟩,⟨(R u113 Z2520 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3765,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u84 Z1244 84),Z4738,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z1954,Z5567,Z1954,Z1954⟩,⟨(R u56 Z2746 56),(R (R Z7297 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z560,Z4031,Z560,Z560⟩,⟨Z1407,Z4871,Z1407,Z1407⟩,⟨Z2178,Z5756,Z2178,Z2178⟩,⟨(R u127 Z3044 127),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3436,(R Z7748 u44 44),(R u65 Z129 65)⟩,⟨(R Z958 u20 20),(R Z4338 u103 103),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1606,(R Z5227 u103 103),Z1606,Z1606⟩,⟨(R u45 Z2386 45),(R Z6635 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z304,Z3633,Z304,Z304⟩,⟨Z1131,(R Z4521 u103 103),Z1131,Z1131⟩,⟨Z1834,Z5457,Z1834,Z1834⟩,⟨(R u113 Z2553 113),(R (R Z7015 u40 40) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u14 Z477 14),Z3835,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1318,Z4777,Z1318,Z1318⟩,⟨Z1990,(R Z5609 u103 103),Z1990,Z1990⟩,⟨(R u56 Z2794 56),(R (R Z7382 u44 44) u64 64),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z594,Z4079,Z594,Z594⟩,⟨(R u60 Z1432 60),Z4932,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2212 u44 44),(R (R Z5971 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3197 126),(R (R Z7480 u16 16) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 (R Z3260 u125 125) 127),(R (R Z7635 u24 24) u40 40),(R u65 Z29 65)⟩,⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4196,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1477 29),Z4979,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2241,(R (R Z6310 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨Z182,Z3496,(R (R Z7816 u40 40) u64 64),Z182⟩,⟨(R u84 Z1022 84),Z4403,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5259,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2473,(R Z6805 u64 64),Z2473,Z2473⟩⟩,⟨⟨Z343,Z3683,Z343,Z343⟩,⟨(R Z1173 u24 24),Z4563,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1861,Z5512,Z1861,Z1861⟩,⟨(R u113 Z2612 113),(R Z7120 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z518,Z3930,Z518,Z518⟩,⟨Z1354,Z4821,Z1354,Z1354⟩,⟨(R u45 Z2089 45),Z5667,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2934 113),(R (R (R (R Z7427 u16 16) u24 24) u44 44) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3333,(R (R (R Z7660 u24 24) u40 40) u44 44),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4218,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1502 29),Z5005,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2294 u124 124),(R (R Z6343 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z244,Z3560,Z244,Z244⟩,⟨(R u84 Z1039 84),Z4446,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1753,Z5293,Z1753,Z1753⟩,⟨(R u113 Z2508 113),(R Z6858 u40 40),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z386,Z3735,Z386,Z386⟩,⟨Z1198,(R Z4631 u103 103),Z1198,Z1198⟩,⟨(R Z1920 u103 103),Z5536,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2705,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2705,Z2705⟩⟩,⟨⟨Z543,Z4006,Z543,Z543⟩,⟨Z1383,Z4849,Z1383,Z1383⟩,⟨(R Z2161 u46 46),Z5718,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2996 u124 124),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3395,(R Z7709 u40 40),(R u1 Z100 1)⟩,⟨(R u84 Z921 84),Z4319,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u29 Z1565 29),Z5211,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2324 109),Z6547,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z285,Z3594,Z285,Z285⟩,⟨Z1105,Z4491,Z1105,Z1105⟩,⟨Z1791,Z5437,Z1791,Z1791⟩,⟨(R u49 Z2524 49),(R (R (R Z6939 u16 16) u44 44) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3801,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1267 29),(R Z4743 u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1962,Z5589,Z1962,Z1962⟩,⟨(R u126 Z2768 126),(R (R Z7301 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z564,Z4056,Z564,Z564⟩,⟨Z1411,Z4883,Z1411,Z1411⟩,⟨Z2183,Z5774,Z2183,Z2183⟩,⟨(R u60 Z3056 60),(R (R (R Z7464 u16 16) u40 40) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨Z159,Z3452,(R Z7767 u64 64),Z159⟩,⟨(R u84 Z967 84),Z4350,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5235,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2409 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z310,Z3642,Z310,Z310⟩,⟨Z1137,Z4525,Z1137,Z1137⟩,⟨(R (R Z1844 u40 40) u44 44),Z5466,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2557 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z489,Z3854,Z489,Z489⟩,⟨Z1328,Z4800,Z1328,Z1328⟩,⟨(R Z2000 u40 40),Z5619,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u127 Z2831 127),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z606,Z4087,Z606,Z606⟩,⟨Z1442,Z4955,Z1442,Z1442⟩,⟨Z2217,Z5994,Z2217,Z2217⟩,⟨(R u126 Z3202 126),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u126 (R Z3209 u125 125) 126),(R Z7521 u64 64),(R u1 Z18 1)⟩,⟨(R Z614 u80 80),Z4094,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1451,Z4960,Z1451,Z1451⟩,⟨Z2223,(R Z6055 u24 24),Z2223,Z2223⟩⟩,⟨⟨(R Z166 u20 20),Z3460,(R Z7773 u40 40),(R Z166 u20 20)⟩,⟨(R u84 Z972 84),Z4374,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1650,Z5240,Z1650,Z1650⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6766,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨Z318,Z3652,Z318,Z318⟩,⟨Z1145,Z4530,Z1145,Z1145⟩,⟨Z1849,Z5475,Z1849,Z1849⟩,⟨(R u49 Z2579 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z505,Z3859,Z505,Z505⟩,⟨Z1335,Z4806,Z1335,Z1335⟩,⟨Z2069,Z5633,Z2069,Z2069⟩,⟨(R u56 (R (R Z2863 u24 24) u40 40) 56),(R (R Z7413 u16 16) u80 80),(R u56 (R (R Z2863 u24 24) u40 40) 56),(R u56 (R (R Z2863 u24 24) u40 40) 56)⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3300 127),(R Z7640 u24 24),Z35⟩,⟨(R (R Z746 u13 13) u16 16),Z4203,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),Z4986,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2275,(R (R (R Z6319 u16 16) u40 40) u80 80),Z2275,Z2275⟩⟩,⟨⟨(R u84 Z187 84),Z3506,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1028 84),Z4426,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1712,Z5268,Z1712,Z1712⟩,⟨(R Z2484 u80 80),(R (R Z6821 u24 24) u40 40),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z351 u103 103),Z3708,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1179,(R Z4592 u103 103),Z1179,Z1179⟩,⟨Z1867,Z5521,Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z525,Z3983,Z525,Z525⟩,⟨Z1359,(R Z4830 u103 103),Z1359,Z1359⟩,⟨(R u109 Z2116 109),(R Z5680 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2950 60),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3351,(R (R Z7665 u24 24) u40 40),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4224 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),Z5022,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2307 45),(R (R Z6467 u24 24) u44 44),(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u14 Z258 14),Z3570,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u29 Z1057 29),Z4452,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1761,Z5421,Z1761,Z1761⟩,⟨(R u113 Z2513 113),(R Z6863 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z398,Z3758,Z398,Z398⟩,⟨Z1230,Z4656,Z1230,Z1230⟩,⟨(R (R Z1945 u40 40) u46 46),Z5546,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u113 Z2720 113),(R (R Z7271 u40 40) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z548,Z4015,Z548,Z548⟩,⟨Z1395,Z4854,Z1395,Z1395⟩,⟨Z2170,(R Z5727 u103 103),Z2170,Z2170⟩,⟨(R u60 Z3008 60),(R (R Z7451 u16 16) u80 80),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,(R Z7740 u64 64),(R u65 Z115 65)⟩,⟨Z927,Z4325,Z927,Z927⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5216,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z6574 u44 44),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨(R Z295 u78 78),Z3615,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1119 u24 24),Z4496,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1814 u103 103),(R Z5446 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2530 49),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u14 Z460 14),Z3823,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u93 Z1292 93),Z4770,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1971,Z5598,Z1971,Z1971⟩,⟨Z2779,(R (R Z7335 u24 24) u40 40),Z2779,Z2779⟩⟩,⟨⟨Z579,Z4071,Z579,Z579⟩,⟨(R u60 Z1417 60),Z4924,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2188,Z5797,Z2188,Z2188⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R (R Z7469 u16 16) u44 44) u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3245 127),(R Z7589 u40 40),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4100,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1468 29),Z4968,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2231,(R (R Z6234 u16 16) u80 80),Z2231,Z2231⟩⟩,⟨⟨(R u84 Z175 84),Z3465,Z7785,(R u84 Z175 84)⟩,⟨Z988,Z4379,Z988,Z988⟩,⟨(R Z1656 u80 80),Z5248,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R Z6781 u16 16) u24 24) u80 80),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z326,Z3671,Z326,Z326⟩,⟨Z1160,Z4534,Z1160,Z1160⟩,⟨Z1854,(R Z5483 u103 103),Z1854,Z1854⟩,⟨(R u49 Z2590 49),(R (R (R Z7075 u16 16) u44 44) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z509,Z3863,Z509,Z509⟩,⟨Z1342,Z4814,Z1342,Z1342⟩,⟨(R Z2078 u103 103),(R Z5655 u103 103),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2893,(R (R Z7419 u16 16) u80 80),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,(R (R Z7651 u24 24) u64 64),(R u1 Z39 1)⟩,⟨Z767,Z4208,Z767,Z767⟩,⟨(R u93 Z1491 93),(R Z4994 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2283,(R (R Z6327 u16 16) u80 80),Z2283,Z2283⟩⟩,⟨⟨(R Z218 u13 13),Z3533,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u84 Z1032 84),Z4432,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1733,(R Z5277 u103 103),Z1733,Z1733⟩,⟨(R u49 Z2490 49),(R Z6840 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3716,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1186,(R Z4621 u103 103),Z1186,Z1186⟩,⟨Z1871,Z5525,Z1871,Z1871⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7191 u16 16) u80 80),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z531,Z3992,Z531,Z531⟩,⟨Z1369,Z4838,Z1369,Z1369⟩,⟨Z2136,Z5693,Z2136,Z2136⟩,⟨(R u126 Z2978 126),(R (R (R Z7436 u16 16) u40 40) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩,⟨⟨⟨Z87,Z3361,(R (R (R Z7672 u24 24) u44 44) u64 64),Z87⟩,⟨Z901,Z4233,Z901,Z901⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5031 u103 103),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2314 109),Z6499,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u14 Z264 14),Z3578,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1082 93),Z4472,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,Z5426,Z1770,Z1770⟩,⟨(R u113 Z2517 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3762,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u84 Z1238 84),Z4734,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5560 u103 103),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u56 Z2737 56),(R (R Z7294 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z556,Z4021,Z556,Z556⟩,⟨Z1402,(R Z4868 u103 103),Z1402,Z1402⟩,⟨Z2175,(R Z5753 u103 103),Z2175,Z2175⟩,⟨(R u127 Z3038 127),(R (R Z7455 u16 16) u80 80),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,(R Z7745 u40 40),(R u65 Z126 65)⟩,⟨Z953,Z4330,Z953,Z953⟩,⟨(R u93 Z1593 93),Z5224,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2382,(R Z6599 u64 64),Z2382,Z2382⟩⟩,⟨⟨Z300,Z3619,Z300,Z300⟩,⟨Z1124,Z4518,Z1124,Z1124⟩,⟨Z1821,Z5454,Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R Z7000 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z471 14),Z3830,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1307,Z4774,Z1307,Z1307⟩,⟨Z1975,Z5602,Z1975,Z1975⟩,⟨(R u56 Z2790 56),(R Z7362 u40 40),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4076,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1425,(R Z4929 u103 103),Z1425,Z1425⟩,⟨Z2209,(R Z5823 u103 103),Z2209,Z2209⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3255 127),(R Z7609 u40 40),(R u65 Z26 65)⟩,⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4104,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1473 29),Z4972,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2238,(R (R (R Z6302 u16 16) u24 24) u80 80),Z2238,Z2238⟩⟩,⟨⟨(R u84 Z179 84),Z3491,(R Z7809 u40 40),(R u84 Z179 84)⟩,⟨(R u84 Z1019 84),(R Z4392 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5252,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2467,(R (R Z6790 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨Z332,Z3679,Z332,Z332⟩,⟨(R Z1170 u24 24),(R Z4557 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1858,Z5509,Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z513,Z3875,Z513,Z513⟩,⟨Z1349,(R Z4818 u103 103),Z1349,Z1349⟩,⟨(R Z2082 u120 120),Z5663,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u113 Z2927 113),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3325,(R Z7655 u24 24),(R u1 Z43 1)⟩,⟨(R Z773 u80 80),Z4212,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5002,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2291 u124 124),(R (R Z6338 u16 16) u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3540,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1036 84),Z4442,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1737,(R Z5285 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2505 49),(R Z6849 u44 44),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),Z3722,(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1195,(R Z4628 u103 103),Z1195,Z1195⟩,⟨(R u45 Z1885 45),Z5533,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2681,(R (R (R Z7195 u16 16) u44 44) u80 80),Z2681,Z2681⟩⟩,⟨⟨Z539,Z4002,Z539,Z539⟩,⟨Z1380,Z4842,Z1380,Z1380⟩,⟨(R (R Z2157 u44 44) u46 46),Z5711,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z2990 126),(R (R Z7440 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3385,(R (R Z7705 u40 40) u44 44),(R u1 Z91 1)⟩,⟨(R Z907 u20 20),Z4314,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1555 29),Z5208,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2319 109),(R Z6542 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z276,Z3589,Z276,Z276⟩,⟨Z1095,(R Z4483 u103 103),Z1095,Z1095⟩,⟨Z1787,Z5434,Z1787,Z1787⟩,⟨(R u113 Z2521 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3773,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1251 u120 120),Z4739,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1956,Z5572,Z1956,Z1956⟩,⟨(R u56 Z2747 56),(R (R Z7298 u16 16) u80 80),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z561,Z4032,Z561,Z561⟩,⟨Z1408,(R Z4876 u103 103),Z1408,Z1408⟩,⟨Z2179,(R Z5762 u103 103),Z2179,Z2179⟩,⟨Z3045,(R (R (R (R Z7461 u16 16) u40 40) u44 44) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3437,(R Z7751 u44 44),(R u65 Z130 65)⟩,⟨(R Z959 u20 20),Z4344,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5228,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2393 45),(R Z6643 u44 44),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z307,Z3637,Z307,Z307⟩,⟨Z1133,(R Z4522 u103 103),Z1133,Z1133⟩,⟨(R (R Z1839 u40 40) u44 44),Z5458,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2554 113),(R Z7019 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z478 14),Z3841,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1321,Z4778,Z1321,Z1321⟩,⟨Z1996,Z5612,Z1996,Z1996⟩,⟨(R u56 Z2797 56),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z599,Z4080,Z599,Z599⟩,⟨(R Z1434 u20 20),Z4952,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2213 u44 44),Z5979,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 Z3198 126),(R (R Z7481 u16 16) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u127 (R Z3261 u125 125) 127),(R (R Z7636 u24 24) u44 44),(R u65 Z30 65)⟩,⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4198,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u29 Z1481 29),Z4980,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2269,(R (R Z6311 u16 16) u80 80),Z2269,Z2269⟩⟩,⟨⟨(R u84 Z183 84),Z3498,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1024 84),Z4404,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5260 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2475,Z6809,Z2475,Z2475⟩⟩,⟨⟨Z347,Z3684,Z347,Z347⟩,⟨Z1174,Z4564,Z1174,Z1174⟩,⟨Z1862,(R Z5513 u103 103),Z1862,Z1862⟩,⟨(R u113 Z2613 113),(R Z7127 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z519,Z3946,Z519,Z519⟩,⟨Z1355,Z4826,Z1355,Z1355⟩,⟨(R u45 Z2090 45),(R Z5672 u103 103),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u113 Z2939 113),(R (R (R Z7428 u16 16) u24 24) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3335,(R (R Z7661 u24 24) u40 40),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4219,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5006,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2302 45),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z247,Z3563,Z247,Z247⟩,⟨(R u84 Z1040 84),Z4447,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1755,Z5298,Z1755,Z1755⟩,⟨(R u113 Z2509 113),(R Z6859 u40 40),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z389,Z3738,Z389,Z389⟩,⟨Z1199,(R Z4632 u103 103),Z1199,Z1199⟩,⟨Z1924,Z5537,Z1924,Z1924⟩,⟨(R u113 Z2708 113),Z7211,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z544,Z4007,Z544,Z544⟩,⟨Z1384,Z4850,Z1384,Z1384⟩,⟨(R (R Z2162 u44 44) u46 46),Z5719,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z2999,(R (R (R Z7445 u16 16) u40 40) u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3397,(R Z7710 u40 40),(R u1 Z101 1)⟩,⟨(R u84 Z922 84),Z4320,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u29 Z1567 29),Z5212,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2326 109),Z6559,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z286,Z3595,Z286,Z286⟩,⟨Z1114,Z4492,Z1114,Z1114⟩,⟨Z1799,Z5438,Z1799,Z1799⟩,⟨(R u49 Z2525 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3811,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1278,Z4744,Z1278,Z1278⟩,⟨Z1963,(R Z5590 u103 103),Z1963,Z1963⟩,⟨(R u126 Z2769 126),(R (R Z7304 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z565,Z4062,Z565,Z565⟩,⟨Z1412,Z4884,Z1412,Z1412⟩,⟨Z2184,(R Z5789 u103 103),Z2184,Z2184⟩,⟨(R u60 Z3061 60),(R (R (R Z7465 u16 16) u40 40) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3454,(R (R Z7769 u40 40) u44 44),(R Z162 u20 20)⟩,⟨(R u84 Z968 84),Z4351,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5236,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z6733 u16 16) u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨Z314,Z3644,Z314,Z314⟩,⟨Z1139,Z4526,Z1139,Z1139⟩,⟨Z1845,Z5467,Z1845,Z1845⟩,⟨(R u113 Z2558 113),(R Z7060 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z495,Z3855,Z495,Z495⟩,⟨Z1329,Z4801,Z1329,Z1329⟩,⟨(R Z2001 u40 40),Z5620,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7409 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z607,Z4088,Z607,Z607⟩,⟨(R u84 Z1444 84),Z4956,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2218,(R Z5998 u40 40),Z2218,Z2218⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7486 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43722 ok43722)
