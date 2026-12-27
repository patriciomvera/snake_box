import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s42600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 9076843009546522525732) (lf 57349)) (node (lf 88859811120685952419553314) (lf 864791188308672547) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 175926223028284) (lf 6715425585324827770924) (lf 175926223028284) (lf 175926223028284)) (node (lf 1843423) (lf 747672308692598792) (lf 1843423) (lf 1843423))) (node (node (lf 7305658333200028598407) (lf 3457357) (lf 1107994371796418630) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 918821190502694928) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101532535098123534344) (lf 7084369478396991160372) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1908841) (lf 1062926485121859596) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3539325) (lf 1071965570348023878) (lf 96217938911371)) (node (lf 1466419) (lf 1008922871206674448) (lf 1466419) (lf 1466419)) (node (lf 123159329734856) (lf 9298122900026426048596) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662547) (lf 9076897040647423164430) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551422750854) (lf 783718705078321192) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953542185) (lf 7896161313535881281566) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287332425) (lf 91269867700262) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675347516) (lf 1107967979624529942) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1204363) (lf 3424553) (lf 1098969576328593446) (lf 1204363)) (node (lf 8486322021408760414342) (lf 954870336271843392) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663171) (lf 7527136367765052981292) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 7305793433487435923464) (lf 1990887) (lf 1990887))) (node (node (lf 13490004101) (lf 3211609) (lf 114362363183160) (lf 13490004101)) (node (lf 130304812916909) (lf 810742494416699408) (lf 130304812916909) (lf 130304812916909)) (node (lf 1044949476249747592) (lf 8265096207105371308084) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 109412288176133265261412394) (lf 936838891976294414) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10134659219) (lf 105557411520528) (lf 1108015264664830060) (lf 10134659219)) (node (lf 31339638464533) (lf 6420241643651337650206) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369477) (lf 96767426265100) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329169461) (lf 891794094777892884) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1288081172555022350) (lf 810742501865848876) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1548459) (lf 6641611585233067819048) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 107762541953080) (lf 1827037) (lf 1827037)) (node (lf 2072801) (lf 1071939182068957206) (lf 2072801) (lf 2072801)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 1071971071664439334) (lf 4630814725)) (node (lf 97318121824421) (lf 954875276826345539) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747289221) (lf 9298167914032467279916) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 1107999866670202888) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140957195) (lf 3195235) (lf 135247849783352) (lf 1140957195)) (node (lf 11142328850567594852390) (lf 1135002771930857488) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12249124504285601153036) (lf 8265096208204882935862) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016824868412175078228012) (lf 114361021612046) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117110136283283) (lf 123158389325840) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098981675319459988) (lf 7895990176750040891422) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 990909030104334484) (lf 738675560972320788) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986896951) (lf 9003056024455457079316) (lf 7986896951) (lf 7986896951))) (node (node (lf 417827) (lf 1008900885470511148) (lf 417827) (lf 417827)) (node (lf 8389107765) (lf 7379517376979811090472) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1044943975603830854) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 96768029556772) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 130853695766584) (lf 4764803079)) (node (lf 1400875) (lf 1135023667417153620) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 7379562416274619760686) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 96766418944012) (lf 7047274535) (lf 7047274535))) (node (node (lf 112161729912970) (lf 3252619) (lf 1107999870696734788) (lf 112161729912970)) (node (lf 131404458745999) (lf 900825483422728208) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886822541) (lf 9298113881832055013440) (lf 130305886822541) (lf 130305886822541)) (node (lf 909415) (lf 8560172033800502018062) (lf 909415) (lf 909415))) (node (node (lf 10671546515) (lf 900827138461597726) (lf 10671546515) (lf 10671546515)) (node (lf 135801968418967) (lf 9297978755151535980574) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 1071941933532561430) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986815065) (lf 8781397859094644441110) (lf 7986815065) (lf 7986815065))) (node (node (lf 125906229469349) (lf 819754091852234787) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309023) (lf 8265060171711282511912) (lf 4228309023) (lf 4228309023)) (node (lf 778327) (lf 936825697433911304) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 1107975676205924388) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 548871) (lf 3490079) (lf 891809494383247398) (lf 548871)) (node (lf 100617059377319) (lf 963870386754863158) (lf 100617059377319) (lf 100617059377319)) (node (lf 1581247) (lf 7822230229749414133804) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 8707610875103090622472) (lf 843877) (lf 843877))) (node (node (lf 40133315338245) (lf 3408207) (lf 130855843790958) (lf 40133315338245)) (node (lf 11068532865973856059404) (lf 1134993975837704208) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 110514274869385) (lf 8264961099116549947444) (lf 110514274869385) (lf 110514274869385)) (node (lf 860201) (lf 7305577264003856629774) (lf 860201) (lf 860201))) (node (node (lf 95667109314694) (lf 89620801110032) (lf 9076861042636729712710) (lf 95667109314694)) (node (lf 7717969971) (lf 1135030259721961488) (lf 7717969971) (lf 7717969971)) (node (lf 123159329734856) (lf 747682759421771784) (lf 123159329734856) (lf 123159329734856)) (node (lf 16309182643) (lf 738671708655091732) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220745) (lf 864783498371137576) (lf 1220745) (lf 1220745)) (node (lf 516157) (lf 9298122870339612098590) (lf 516157) (lf 516157)) (node (lf 12691792317210438565960) (lf 1107976778201088038) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16980549869) (lf 8560172038198548529174) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1597587) (lf 3391789) (lf 8560172046994641551398) (lf 1597587)) (node (lf 22542605918217) (lf 1008911880586788928) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336097181701) (lf 9298023798844391161900) (lf 42336097181701) (lf 42336097181701)) (node (lf 1925315) (lf 8707745983091911983112) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3473755) (lf 108857557303352) (lf 1006739467)) (node (lf 6936768500368374268044) (lf 918828887084204048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181279307) (lf 7379562420672666271798) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 747675607227482126) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161207443) (lf 109955994902544) (lf 1071984262045827160) (lf 14161207443)) (node (lf 93091568025198314593337380) (lf 7379472335485979164702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610133) (lf 85221547114508) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664461525) (lf 936856484565254164) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546511) (lf 864785697394393132) (lf 10671546511) (lf 10671546511)) (node (lf 1564827) (lf 7527055300772736909352) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 127553751547960) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 9003056025554968707094) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 1062940778773020710) (lf 13221568645)) (node (lf 128104984289447) (lf 1008918473160097827) (lf 128104984289447) (lf 128104984289447)) (node (lf 7822338331541218279556) (lf 7527082325669036064814) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 8707908112678497615880) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020038157) (lf 3195245) (lf 1108015258624950328) (lf 3020038157)) (node (lf 97318524510375) (lf 918833285130780688) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 9298167919530025418806) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590605) (lf 1098975075632054286) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283269) (lf 138551552344080) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772698647) (lf 7084360459103108497438) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653250196) (lf 891797948303196180) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798700558169410289718) (lf 738672806019235862) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1466531) (lf 1135014320024813612) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 9297978760649094119464) (lf 12953559221) (lf 12953559221)) (node (lf 761933) (lf 129756331991148) (lf 761933) (lf 761933)) (node (lf 3178761) (lf 96768029818916) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 114362364067908) (lf 4764917767)) (node (lf 7181033515) (lf 1135024764781297750) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 8265006131814288850990) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 882782497342423052) (lf 7986798631) (lf 7986798631))) (node (node (lf 17043571204107) (lf 3424633) (lf 1107993268392230980) (lf 17043571204107)) (node (lf 8781505959783715651726) (lf 1008911876090232848) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898132620) (lf 7822338331533634011208) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943791) (lf 9076689875064563744782) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282224791) (lf 954849988058832926) (lf 12282224791) (lf 12282224791)) (node (lf 855784546461073558) (lf 7896071241543333707806) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 135804116066455) (lf 90170355810340) (lf 135804116066455) (lf 135804116066455)) (node (lf 7852597305) (lf 891809493309505558) (lf 7852597305) (lf 7852597305))) (node (node (lf 125905692565637) (lf 900818892459933748) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575583) (lf 9298113868637915480104) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 7231799291609604079624) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 891802892078989348) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1098975077242667046) (lf 1138821)) (node (lf 127005875314855) (lf 1008906378532118582) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581233) (lf 7084369473998944649260) (lf 1581233) (lf 1581233)) (node (lf 843811) (lf 114361021562888) (lf 843811) (lf 843811))) (node (node (lf 79791760605864921497911300) (lf 3539279) (lf 129754184122456) (lf 79791760605864921497911300)) (node (lf 130304007577771) (lf 864783491727163408) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 7822284277342989189172) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108474212521) (lf 792716007318929422) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9346855575561) (lf 92369915805712) (lf 130855843250264) (lf 9346855575561)) (node (lf 16308936883) (lf 6715371534432717832222) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 891797947497889800) (lf 14430150867) (lf 14430150867)) (node (lf 7852679253) (lf 747678907909849108) (lf 7852679253) (lf 7852679253))) (node (node (lf 1269899) (lf 954870334661230632) (lf 1269899) (lf 1269899)) (node (lf 516147) (lf 6715389554328785485864) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 108863463579718) (lf 1007709) (lf 1007709)) (node (lf 16980484285) (lf 8560181045397803286550) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1409359877) (lf 3408175) (lf 891803991590617126) (lf 1409359877)) (node (lf 57727112241161) (lf 1135012667535679552) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 7822338316140471222316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 891787498916200456) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3375457) (lf 13959364664) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 1135001672419213328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772246155) (lf 8265006136212335362102) (lf 15772246155) (lf 15772246155)) (node (lf 8389501035) (lf 747675609374965774) (lf 8389501035) (lf 8389501035))) (node (node (lf 3556941843) (lf 112155286855696) (lf 1108019656671527000) (lf 3556941843)) (node (lf 134702322573461) (lf 8264916051025648255006) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 747682759824424974) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980628) (lf 114359142121492) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1581215) (lf 918828887084392492) (lf 1581215) (lf 1581215)) (node (lf 855787295240175770) (lf 9297942731852075089960) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728667) (lf 891820488761327684) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 792724804888477732) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 9076843010646034153510) (lf 11074183301)) (node (lf 128104447385737) (lf 1135019264605519939) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 9297969756748374245422) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 792714907673067532) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167489029) (lf 3375473) (lf 8560181070686570725444) (lf 5167489029)) (node (lf 131403519221927) (lf 1135006070465789968) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301381) (lf 8265042170506912530496) (lf 121510062301381) (lf 121510062301381)) (node (lf 1135037413930598604) (lf 114358739206158) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47830836371475) (lf 878297595452440606) (lf 47830836371475) (lf 47830836371475)) (node (lf 65424633159703) (lf 7896017198347805163550) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 747682760361295894) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781975) (lf 792724803948953622) (lf 16577781975) (lf 16577781975))) (node (node (lf 88253503491431971867082756) (lf 918829986596020270) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091061) (lf 7896071247040891846696) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 130852286480472) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 1098975077108449316) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3211591) (lf 1071964475265761348) (lf 11208302727)) (node (lf 15772000427) (lf 1135030264486920288) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745223) (lf 7896125293534955274286) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 882782498684698636) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 3187075) (lf 9076861041537218084932) (lf 25840603766799)) (node (lf 106114751783085) (lf 963880277192015888) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449665551) (lf 8265105225299742343240) (lf 7449665551) (lf 7449665551)) (node (lf 202317522370664) (lf 1071971070053826574) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 14429905047) (lf 1008895937332641822) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220062870) (lf 7822320294045380313118) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1108003719927611542) (lf 90170356072484) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1693418338862825528) (lf 1062946279149895702) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 8412526037914533249156) (lf 954862087988478004) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564855) (lf 6641611587432091074604) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 6125057697579801018376) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 1062963872275464228) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 114360349818918) (lf 1138823)) (node (lf 127005875298439) (lf 918839888039215168) (lf 127005875298439) (lf 127005875298439)) (node (lf 614467) (lf 7896026213243641315372) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1098975075229401096) (lf 1990885) (lf 1990885))) (node (node (lf 11342520455) (lf 3539285) (lf 1108013063494090856) (lf 11342520455)) (node (lf 103915728511141) (lf 963862685005709328) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249747652) (lf 8265042163909842763828) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1049465172316979368) (lf 936831195394785294) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 149534722326536) (lf 107214061027344) (lf 1071984268622545000) (lf 149534722326536)) (node (lf 8929043885775664726162) (lf 7822176178857304195102) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 1062934733338279944) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 114361021661204) (lf 8389566517) (lf 8389566517))) (node (node (lf 156136825651220) (lf 1008913530189774888) (lf 156136825651220) (lf 156136825651220)) (node (lf 1007659) (lf 7822194198753371848744) (lf 1007659) (lf 1007659)) (node (lf 680011) (lf 129754184507500) (lf 680011) (lf 680011)) (node (lf 2023615) (lf 1044949472826425366) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 9002902911963730853926) (lf 2483134469)) (node (lf 57728185999369) (lf 963880284506996808) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377215173) (lf 8265096202707324796972) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 1044949471886901256) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624270987) (lf 3490145) (lf 135253889826872) (lf 13624270987)) (node (lf 61026049810471) (lf 900815587817930768) (lf 61026049810471) (lf 61026049810471)) (node (lf 42336231399437) (lf 7822338321638029361206) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 9076545759876487626766) (lf 8389501005) (lf 8389501005))) (node (node (lf 5704687637) (lf 117660831105040) (lf 9076870070726705397868) (lf 5704687637)) (node (lf 1098981675319574692) (lf 7084333437505344225310) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134705007206597) (lf 85221681332238) (lf 134705007206597) (lf 134705007206597)) (node (lf 9298262528114529304756) (lf 1062930883168370708) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1335331) (lf 954870334929666092) (lf 1335331) (lf 1335331)) (node (lf 532541) (lf 7822230227550390878248) (lf 532541) (lf 532541)) (node (lf 6510321749) (lf 1062957274601717828) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 747687704002871332) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3440961) (lf 13960085560) (lf 1105927)) (node (lf 8560081976655523119240) (lf 1008922875703066708) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127008023060679) (lf 7822239238048180518958) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041038983332) (lf 792723703766220812) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 3539313) (lf 1044949475913433156) (lf 112711552835717)) (node (lf 131403384971431) (lf 954863182198259728) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301325) (lf 8265060184905422045248) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413527748780) (lf 1107963581578018830) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 47832447049751) (lf 819741998096760862) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407757334) (lf 7379517371482252951582) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103366625961301253300994070) (lf 114359612391446) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1112522164304265398) (lf 936839992024809494) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517413531813) (lf 1008901984982138926) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592311) (lf 7896107275837910876200) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1099008061853302892) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 114360215601188) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 1044943977013116998) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 810734797835190288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 9298113871936450363438) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 1044949472155336716) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750407) (lf 3416479) (lf 1071971073811923014) (lf 25840603750407)) (node (lf 97318457409704) (lf 963882476215304208) (lf 97318457409704) (lf 97318457409704)) (node (lf 1504262754990112782) (lf 8265105227498765598796) (lf 1504262754990112782) (lf 1504262754990112782)) (node (lf 1990771) (lf 1062927584633487374) (lf 1990771) (lf 1990771))) (node (node (lf 100615985488007) (lf 1134996726899245086) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655861) (lf 7822338308443889827870) (lf 3825655861) (lf 3825655861)) (node (lf 5973401685) (lf 96768164585510) (lf 5973401685) (lf 5973401685)) (node (lf 1024123) (lf 891795194289520662) (lf 1024123) (lf 1024123))) (node (node (lf 30239724199943) (lf 1008905283517022260) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581121) (lf 7822203208151649861676) (lf 1581121) (lf 1581121)) (node (lf 193520556818524) (lf 738665111585325064) (lf 193520556818524) (lf 193520556818524)) (node (lf 3440925) (lf 1044925280483475492) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 9076861023945032040484) (lf 155653)) (node (lf 88859811084653856798556166) (lf 864791194952532022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223028280) (lf 7084360466799689891884) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305041) (lf 936839991085285384) (lf 15101305041) (lf 15101305041))) (node (node (lf 1122313) (lf 3490125) (lf 13960085592) (lf 1122313)) (node (lf 11068316684945203691532) (lf 954849988058529808) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12101532535098123517960) (lf 7379517383576880857140) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 860263) (lf 1098955282677694476) (lf 860263) (lf 860263))) (node (node (lf 96217938911367) (lf 3383707) (lf 1098987168514900038) (lf 96217938911367)) (node (lf 3691421747) (lf 1135023662652096528) (lf 3691421747) (lf 3691421747)) (node (lf 14027423944) (lf 9298167936022699835476) (lf 14027423944) (lf 14027423944)) (node (lf 16443662515) (lf 7305586274501646270484) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237141) (lf 810740302842593320) (lf 1237141) (lf 1237141)) (node (lf 4362543157) (lf 8265096195010743402526) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 1044926383417786406) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050675216444) (lf 7305793441184017317910) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1335435) (lf 3457321) (lf 1107976775717552166) (lf 1335435)) (node (lf 8486322024707295297670) (lf 963875879145439267) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 7822284272944942678060) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 936856483759947784) (lf 1892547) (lf 1892547))) (node (node (lf 13490266249) (lf 3277145) (lf 1071964470836232248) (lf 13490266249)) (node (lf 130304007577741) (lf 819749693805658128) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249731208) (lf 8265105214304626065460) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960235) (lf 738668410120208398) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 105564055535632) (lf 1108016364176457838) (lf 12013707411)) (node (lf 64325255864357) (lf 6641602572536254922782) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 96766419492876) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576213) (lf 114359141859348) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1288081174635470870) (lf 878300894926897196) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1548443) (lf 6715398561528040243240) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 108862053597240) (lf 1810643) (lf 1810643)) (node (lf 2072769) (lf 1098960780235833366) (lf 2072769) (lf 2072769)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 1098992669428711462) (lf 9463472261)) (node (lf 92919941079177) (lf 954875284275494988) (lf 92919941079177) (lf 92919941079177)) (node (lf 125907840311429) (lf 6715425586424339398702) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 1044909887320686600) (lf 6778560549) (lf 6778560549))) (node (node (lf 3020005387) (lf 3309923) (lf 1062977062656868408) (lf 3020005387)) (node (lf 11142328842320922066958) (lf 819754091852234768) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344827939107644646129676) (lf 9298113876334496874550) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639757) (lf 96766553423886) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12147925125) (lf 138546786885648) (lf 12147925125) (lf 12147925125)) (node (lf 1499191) (lf 8264925058224903012382) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364884) (lf 747682760227078164) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986798679) (lf 9076861015148939018260) (lf 7986798679) (lf 7986798679))) (node (node (lf 1351843) (lf 1008900880973979692) (lf 1351843) (lf 1351843)) (node (lf 499757) (lf 7527091329569755938856) (lf 499757) (lf 499757)) (node (lf 8389369941) (lf 1062958374113345606) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 882802294994272292) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 3178821) (lf 134152230699064) (lf 1543626759)) (node (lf 3154485291) (lf 1008923970718318627) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 7527136368864564609070) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 114361021595660) (lf 7449927751) (lf 7449927751))) (node (node (lf 918828891447050372) (lf 3277175) (lf 1044942872669519940) (lf 918828891447050372)) (node (lf 7010555477762724118670) (lf 918839882200645648) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898132676) (lf 8265105220901695832128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449927727) (lf 936857583674245134) (lf 7449927727) (lf 7449927727))) (node (node (lf 12282159251) (lf 918821190502998046) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 7379562407478526738462) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116164759) (lf 1107970730551590934) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986815033) (lf 9002758787979561713686) (lf 7986815033) (lf 7986815033))) (node (node (lf 125905424130181) (lf 819754099167117364) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228243487) (lf 9298077839840896450600) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 792711608869699592) (lf 6376054815) (lf 6376054815)) (node (lf 3424531) (lf 936856485638996004) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 286739) (lf 3522847) (lf 114361021808678) (lf 286739)) (node (lf 96218610196615) (lf 963870381587324982) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559217) (lf 7896017206044386557996) (lf 12953559217) (lf 12953559217)) (node (lf 827459) (lf 96766150508552) (lf 827459) (lf 827459))) (node (node (lf 40134926016521) (lf 3440975) (lf 134154378674292) (lf 40134926016521)) (node (lf 11068532865973856010252) (lf 783718697226534928) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107132035271) (lf 9297978767246163886132) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047028777) (lf 666610816082149390) (lf 7047028777) (lf 7047028777))) (node (node (lf 95668115988618) (lf 86865915133968) (lf 9076897071433748742214) (lf 95668115988618)) (node (lf 7717937171) (lf 6346436652957855711262) (lf 7717937171) (lf 7717937171)) (node (lf 1728595) (lf 96767426232328) (lf 1728595) (lf 1728595)) (node (lf 1108019665060905138) (lf 8560027921910960783380) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10067542152) (lf 918826693899681832) (lf 10067542152) (lf 10067542152)) (node (lf 499763) (lf 9298167906335885885470) (lf 499763) (lf 499763)) (node (lf 778333) (lf 11812429880) (lf 778333) (lf 778333)) (node (lf 16980549853) (lf 9076680872263355498518) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 8707745999584586399782) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 1008911876090257472) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926090784102505085681668) (lf 7822320301741961707564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 9002893888271801679880) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3490139) (lf 1044943972181000248) (lf 2885787659)) (node (lf 8707709976289488486564) (lf 954857684640038928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 876619) (lf 7527136373262611120182) (lf 876619) (lf 876619)) (node (lf 16040943787) (lf 7231871352502177021966) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161436819) (lf 109962102112272) (lf 1099005860212703320) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 7527046288075924013086) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 1044920335097200652) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 936857584076898324) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12819095695) (lf 900814494413422636) (lf 12819095695) (lf 12819095695)) (node (lf 1466539) (lf 7822203205952626606120) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 129752774836280) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 9076843001849941131286) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 1107976775717814310) (lf 10000375941)) (node (lf 128104447402121) (lf 1008918477656555596) (lf 128104447402121) (lf 128104447402121)) (node (lf 8412634141899923931268) (lf 7822230230848925761582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 9076842994153359736840) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167521805) (lf 3244397) (lf 1108019656671526968) (lf 5167521805)) (node (lf 97318524510351) (lf 954862082686615568) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871749) (lf 7527172407557188288576) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1107982274886811662) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954862087049461892) (lf 756694358199435294) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65424767508519) (lf 7379508364282998194206) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 1044920335634071572) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 7305649325995941199894) (lf 16577880279) (lf 16577880279))) (node (node (lf 1351717) (lf 810743601377476654) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 7379562412976084877352) (lf 12953559213) (lf 12953559213)) (node (lf 1024093) (lf 135253890130038) (lf 1024093) (lf 1024093)) (node (lf 3211529) (lf 1044931881579905060) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 107763951403076) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 1135024766928781398) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933166964805) (lf 9298023799943902789678) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 891789696731381772) (lf 6912794663) (lf 6912794663))) (node (node (lf 1140973579) (lf 3449251) (lf 8707908145663846449220) (lf 1140973579)) (node (lf 8781505959783715618958) (lf 1135012667535654928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854107422429315212) (lf 8265060189303468556360) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 114358739468302) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429708439) (lf 954870333990141982) (lf 14429708439) (lf 14429708439)) (node (lf 1107989974220161190) (lf 8265006123018195828766) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568553951430) (lf 882795697320525860) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7852466233) (lf 114361021677590) (lf 7852466233) (lf 7852466233))) (node (node (lf 6641602578041397330052) (lf 918833290969448500) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1581247) (lf 8265105207707556298792) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 675614716802023432) (lf 1827031) (lf 1827031)) (node (lf 3293461) (lf 8560181053094384680996) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1107982276497424422) (lf 1204357)) (node (lf 127004935774343) (lf 1008913531129298998) (lf 127004935774343) (lf 127004935774343)) (node (lf 1597507) (lf 7379517379178834346028) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 96766150770696) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9740205152082650513412) (lf 3375445) (lf 130853695766616) (lf 9740205152082650513412)) (node (lf 95119232770189) (lf 900812289282998288) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 7896071253637961613364) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108541542600) (lf 675618013189423118) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1224988445433233416) (lf 94560953065488) (lf 134154378182744) (lf 1224988445433233416)) (node (lf 12282388627) (lf 7084306415907579953182) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 114359612276744) (lf 16309199059) (lf 16309199059)) (node (lf 7852679221) (lf 8560036929110215540756) (lf 7852679221) (lf 7852679221))) (node (node (lf 4093812749) (lf 963862690173468712) (lf 4093812749) (lf 4093812749)) (node (lf 516139) (lf 7084324435803647606824) (lf 516139) (lf 516139)) (node (lf 778323) (lf 13960085659) (lf 778323) (lf 778323)) (node (lf 16980353213) (lf 9002902903167637831702) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 8560181054193896308774) (lf 2483101701)) (node (lf 31338833158153) (lf 1135014321366990912) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 8265060173910305767468) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 8560181037701221892104) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3408225) (lf 127557308317752) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 810743593928343568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1053954476615417994) (lf 9298023804341949300790) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7315742797) (lf 8560036925811680657422) (lf 7315742797) (lf 7315742797))) (node (node (lf 5704425491) (lf 112163272884240) (lf 9003074085033454960744) (lf 5704425491)) (node (lf 103915996881045) (lf 9297933719155262193694) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726246480931749908) (lf 96767426281486) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1135041812513980596) (lf 1044949472692207636) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1843359) (lf 918841537910636588) (lf 1843359) (lf 1843359)) (node (lf 1548349) (lf 6715425583125804515368) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 114362363895876) (lf 1663131) (lf 1663131)) (node (lf 3285391) (lf 747687701855387684) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 9076861025044543668262) (lf 13221666949)) (node (lf 128104984289417) (lf 963886879429279828) (lf 128104984289417) (lf 128104984289417)) (node (lf 5839069255) (lf 7084369475098456277038) (lf 5839069255) (lf 5839069255)) (node (lf 16443547845) (lf 666609716570521612) (lf 16443547845) (lf 16443547845))) (node (node (lf 5167751181) (lf 3408241) (lf 9002902928456405270596) (lf 5167751181)) (node (lf 105015240155279) (lf 864791188308672528) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323589) (lf 9298059838636526469184) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598572) (lf 78071231610894) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47832446984211) (lf 810737553727979550) (lf 47832446984211) (lf 47832446984211)) (node (lf 93696104730989123407855654) (lf 8264952079822667284510) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 96767426347030) (lf 65426915254295) (lf 65426915254295)) (node (lf 16577781943) (lf 747680005273993238) (lf 16577781943) (lf 16577781943))) (node (node (lf 88255274378863047984037892) (lf 954870335063883822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091053) (lf 8265006128515753967656) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 135250333057112) (lf 16980353237) (lf 16980353237)) (node (lf 3178765) (lf 1107982276363206692) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 1107993272284790852) (lf 13355786375)) (node (lf 11745452171) (lf 756691601501437968) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 8265060175009817395246) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 8560172032700990390284) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080514063) (lf 3219847) (lf 114362497564742) (lf 2080514063)) (node (lf 106114751783081) (lf 1008916274136809488) (lf 106114751783081) (lf 106114751783081)) (node (lf 1504262754990112838) (lf 9298122893429356281928) (lf 1504262754990112838) (lf 1504262754990112838)) (node (lf 24696963180) (lf 1098992667818098702) (lf 24696963180) (lf 24696963180))) (node (node (lf 100615985488019) (lf 1008893184392585246) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653868811560468630) (lf 7896107270340352737310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 1044925283906158628) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1693418338862694456) (lf 1071953478404653078) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 8412526040113556504708) (lf 954870335466537012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819226783) (lf 6715398563727063498796) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348696) (lf 792723703497785352) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3293463) (lf 1071971071530221604) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 91265371144230) (lf 1204359)) (node (lf 6715398561535624495238) (lf 918841539252813888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 680003) (lf 8264961094718503436332) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 114358336552968) (lf 1876163) (lf 1876163))) (node (node (lf 13490004103) (lf 3359063) (lf 1108015262517346412) (lf 13490004103)) (node (lf 97318390243469) (lf 1008898681950502928) (lf 97318390243469) (lf 97318390243469)) (node (lf 936859236700815496) (lf 7896125296833490157620) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108541313192) (lf 675618015336906766) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1543675923) (lf 98966985670672) (lf 1099005866386817128) (lf 1543675923)) (node (lf 1482805) (lf 7895963155152276619294) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 1107970729612066824) (lf 16309182611) (lf 16309182611)) (node (lf 7852564533) (lf 1044931880506163220) (lf 7852564533) (lf 7852564533))) (node (node (lf 156136825651212) (lf 1134999476013858856) (lf 156136825651212) (lf 156136825651212)) (node (lf 11585104751533025017898) (lf 7895981175048344272936) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1007699) (lf 130853696135278) (lf 1007699) (lf 1007699)) (node (lf 1958111) (lf 1107999867609726998) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 114360350081062) (lf 4630618117)) (node (lf 10920940896786378440740) (lf 1008916274136809539) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 117111478853765) (lf 9298113870836938735660) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1062963870396416008) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3514795) (lf 127550328864824) (lf 13624500363)) (node (lf 34637770711055) (lf 954858784151683088) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 7896125297933001785398) (lf 59928551661581) (lf 59928551661581)) (node (lf 8389500973) (lf 96766553161742) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182981059645083369476) (lf 123151745048592) (lf 9076897092324469669996) (lf 10182981059645083369476)) (node (lf 1098981675319574676) (lf 7379481342685233922078) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510330671253) (lf 1044920335231418382) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041811574325428) (lf 1071938082557329428) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 303139) (lf 963864884028997667) (lf 303139) (lf 303139)) (node (lf 8389140541) (lf 8264952085320225423400) (lf 8389140541) (lf 8389140541)) (node (lf 6510321741) (lf 114362498113606) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 8560036937906308562980) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3473729) (lf 11811881016) (lf 1006706695)) (node (lf 1044928033423917192) (lf 1008922871206674499) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118210990497927) (lf 7896026214343152943150) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892455) (lf 936838891842076684) (lf 1892455) (lf 1892455))) (node (node (lf 94567463469188) (lf 3359091) (lf 1062963874422947908) (lf 94567463469188)) (node (lf 131403384971407) (lf 963870381587218448) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323533) (lf 9298077853035035983936) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 7305793436785970806798) (lf 1957999) (lf 1957999))) (node (node (lf 47832446984199) (lf 878301993499017246) (lf 47832446984199) (lf 47832446984199)) (node (lf 93696104730988573316399126) (lf 7527091324072197799966) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 85222218203158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913385) (lf 747680007421476886) (lf 7986913385) (lf 7986913385))) (node (node (lf 95119098552453) (lf 1008901980485607470) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 8265042157312772997160) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 1108015261108060268) (lf 6510338135) (lf 6510338135)) (node (lf 3408145) (lf 90165859516452) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 1062958375522631750) (lf 11208417415)) (node (lf 1417261) (lf 819741997224149008) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 8265105211006091182126) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1062963870664851468) (lf 16577781959) (lf 16577781959))) (node (node (lf 2080497671) (lf 3441021) (lf 1098992671576195142) (lf 2080497671)) (node (lf 105564995961004) (lf 1008918473160097808) (lf 105564995961004) (lf 105564995961004)) (node (lf 1504262754990080014) (lf 9298122895628379537484) (lf 1504262754990080014) (lf 1504262754990080014)) (node (lf 7986913395) (lf 1098956382189322254) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532423) (lf 1134993975838007326) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558569) (lf 7896125284738862252062) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348809) (lf 91269867438118) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007731) (lf 114359276077078) (lf 1007731) (lf 1007731))) (node (node (lf 56628540203047) (lf 1008905279020490804) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 7895990184446622285868) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818520) (lf 8560027915313891016712) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473693) (lf 1062939679261392932) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 155655) (lf 3440927) (lf 96768163774502) (lf 155655)) (node (lf 88859811120682653817520134) (lf 918834384642531382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223011896) (lf 7379508371979579588652) (lf 175926223011896) (lf 175926223011896)) (node (lf 1843421) (lf 747672310840082440) (lf 1843421) (lf 1843421))) (node (node (lf 22541129293831) (lf 3539277) (lf 127557308907624) (lf 22541129293831)) (node (lf 11068532865973856059428) (lf 963857187447488528) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 114912455614661) (lf 7527091336166825705524) (lf 114912455614661) (lf 114912455614661)) (node (lf 860261) (lf 9076861010750892507148) (lf 860261) (lf 860261))) (node (node (lf 783713206178758790) (lf 98966985793588) (lf 9003056051943247773766) (lf 783713206178758790)) (node (lf 7717953587) (lf 1008923970718318608) (lf 7717953587) (lf 7717953587)) (node (lf 15034097868) (lf 9298167937122211463254) (lf 15034097868) (lf 15034097868)) (node (lf 16577880275) (lf 8559964871516177481748) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659209) (lf 819747494782369827) (lf 10134659209) (lf 10134659209)) (node (lf 3825639465) (lf 9298113863140357341214) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 1062940781927301158) (lf 5973385289) (lf 5973385289)) (node (lf 14020088513050138345532) (lf 936856484699471894) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597579) (lf 3162411) (lf 7305793449980110340134) (lf 1597579)) (node (lf 1384489) (lf 963875879145463872) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 7896071249239915102252) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 882780299661443080) (lf 1892515) (lf 1892515))) (node (node (lf 900812293645844612) (lf 3359067) (lf 1107993268392067128) (lf 900812293645844612)) (node (lf 130304812884133) (lf 864785690750451728) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 9298122882434240004148) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 8560027918612425900046) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161191059) (lf 105557613084688) (lf 1108019662711341172) (lf 14161191059)) (node (lf 64325255864341) (lf 6715389548831227346974) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 85221546852364) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576181) (lf 81369766494228) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1288081174635470862) (lf 819749701120606252) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1564851) (lf 7084333443002902364200) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 13959913528) (lf 1810635) (lf 1810635)) (node (lf 1843393) (lf 1107967979624792086) (lf 1843393) (lf 1843393)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 1107999868683468838) (lf 10000343173)) (node (lf 128104447402149) (lf 963882476215304259) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377182341) (lf 7084360467899201519662) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906709733) (lf 1062924286098604040) (lf 15906709733) (lf 15906709733))) (node (node (lf 5167489035) (lf 3342691) (lf 1099005860212703288) (lf 5167489035)) (node (lf 11142328850567594852366) (lf 864790088797028368) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082885) (lf 8265105215404137693238) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639725) (lf 1044931880103510030) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14295408773) (lf 138549404860432) (lf 14295408773) (lf 14295408773)) (node (lf 31339772796967) (lf 9297942726354516951070) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098995421161226388) (lf 96767426330644) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986798647) (lf 6125057705276382412822) (lf 7986798647) (lf 7986798647))) (node (node (lf 1368227) (lf 1008913530458210348) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 7822239234749645635624) (lf 8389107757) (lf 8389107757)) (node (lf 761941) (lf 13959913560) (lf 761941) (lf 761941)) (node (lf 3547567) (lf 891809494249029668) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617368583) (lf 3195205) (lf 135251742343224) (lf 2617368583)) (node (lf 7181017131) (lf 1008923975214694486) (lf 7181017131) (lf 7181017131)) (node (lf 8486466154191170060422) (lf 7822284274044454305838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 96766419206156) (lf 7449927719) (lf 7449927719))) (node (node (lf 112161729912964) (lf 3375481) (lf 1062957271447437380) (lf 112161729912964)) (node (lf 8781505959783715651750) (lf 954868679756480528) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8117504253868195217548) (lf 9298122889031309770816) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909359) (lf 891790797451083790) (lf 909359) (lf 909359))) (node (node (lf 14429642899) (lf 918841536971112478) (lf 14429642899) (lf 14429642899)) (node (lf 135802505322663) (lf 7527136360068471586846) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 747687708499165220) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986683961) (lf 96767090032662) (lf 7986683961) (lf 7986683961))) (node (node (lf 99517413499013) (lf 864790088797028387) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 7896161319033439420456) (lf 12953575607) (lf 12953575607)) (node (lf 778271) (lf 936826796945555464) (lf 778271) (lf 778271)) (node (lf 3178773) (lf 8560172045895129923620) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 96768164036646) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 963877534855512118) (lf 127005338443943) (lf 127005338443943)) (node (lf 12953559217) (lf 8264952087519248678956) (lf 12953559217) (lf 12953559217)) (node (lf 827427) (lf 882802293115224072) (lf 827427) (lf 827427))) (node (node (lf 9740061023700435124228) (lf 3457359) (lf 135253890302070) (lf 9740061023700435124228)) (node (lf 97318390292645) (lf 810740295393411088) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 7379562419573154644020) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047028777) (lf 8559955861018387841038) (lf 7047028777) (lf 7047028777))) (node (node (lf 95668115988614) (lf 107212987154448) (lf 127557308317784) (lf 95668115988614)) (node (lf 12282405043) (lf 6420223629252828135454) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 85221278416904) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 7305658332095684329492) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 918841537642201128) (lf 1302683) (lf 1302683)) (node (lf 499755) (lf 6420241649148895789096) (lf 499755) (lf 499755)) (node (lf 761939) (lf 11812167736) (lf 761939) (lf 761939)) (node (lf 16980549821) (lf 936857584211116054) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1089541) (lf 3506477) (lf 8781532975879558823974) (lf 1089541)) (node (lf 31338833174537) (lf 1008913531800387648) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 8265042159511796252716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 9076680864566774104072) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3539291) (lf 1098987168514752568) (lf 2885804043)) (node (lf 8707655931444491223180) (lf 963864884028997648) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15772262603) (lf 7822284278442500816950) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469458493610) (lf 7305658328797149446158) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7748434236364146507923) (lf 109955995164688) (lf 1108013059601662040) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 7822194193255813709854) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 1062934733606715404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 891794095985967124) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14966579343) (lf 900827139401121836) (lf 14966579343) (lf 14966579343)) (node (lf 1466523) (lf 7895990182247599030312) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 130852286480440) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 9076861016248450646038) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 8707908129171172032550) (lf 11074117765)) (node (lf 97318121808009) (lf 1008918473160097859) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 7896017207143898185774) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 9003074032256896827400) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 3342701) (lf 936857587298123844) (lf 42334217707533)) (node (lf 105015240155303) (lf 963869282075574288) (lf 105015240155303) (lf 105015240155303)) (node (lf 112713566560397) (lf 7822320312737077985344) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 882783596854050830) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 774708756708950046) (lf 1237015) (lf 1237015)) (node (lf 65424767508503) (lf 7527082316872943042590) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106587207) (lf 1062934734143586324) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 936838892513165334) (lf 16577880247) (lf 16577880247))) (node (node (lf 29140078370853) (lf 864786796906020910) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980123837) (lf 7527136365566029725736) (lf 16980123837) (lf 16980123837)) (node (lf 15101305045) (lf 127553751547992) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 1062946280089419812) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 1044942877501489220) (lf 9597689991)) (node (lf 11745468587) (lf 1135030262339436640) (lf 11745468587) (lf 11745468587)) (node (lf 57729259987013) (lf 8265042160611307880494) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 114358604988428) (lf 16040927463) (lf 16040927463))) (node (node (lf 17043571204103) (lf 3473785) (lf 9003056050843736145988) (lf 17043571204103)) (node (lf 8781505959233624260750) (lf 918844280247222288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 7896161336625625464904) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407344877742) (lf 1044949472289554446) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 12282159239) (lf 963857187447791646) (lf 12282159239) (lf 12282159239)) (node (lf 1107989974220161174) (lf 9298023791147809767454) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 999917328870719638) (lf 891802896575283236) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7047159865) (lf 96767090294806) (lf 7047159865) (lf 7047159865))) (node (node (lf 8412526040113757855906) (lf 918833285130903604) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292335) (lf 9298122875837170237480) (lf 12819292335) (lf 12819292335)) (node (lf 14967038111) (lf 8559964864919107715080) (lf 14967038111) (lf 14967038111)) (node (lf 3162391) (lf 114360215863332) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 882796790993584166) (lf 1335429)) (node (lf 100617059360903) (lf 1135007172595253302) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 7527091331768779194412) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1044931879700856840) (lf 1892581) (lf 1892581))) (node (node (lf 9740205152083120300038) (lf 3391829) (lf 134152230699096) (lf 9740205152083120300038)) (node (lf 130303739125925) (lf 918826688060915728) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 8265006135112823734324) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108541542568) (lf 7231799294908138962958) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 149534722342924) (lf 94568939094032) (lf 135253889826904) (lf 149534722342924)) (node (lf 16308953267) (lf 7379454321087469649950) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 85221278679048) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415221) (lf 96766955814932) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 156134677839884) (lf 1008898686447255592) (lf 156134677839884) (lf 156134677839884)) (node (lf 1007679) (lf 7379472340983537303592) (lf 1007679) (lf 1007679)) (node (lf 778315) (lf 11812429912) (lf 778315) (lf 778315)) (node (lf 1139544861982818492) (lf 9076689879462610255894) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 8707755006783841157158) (lf 4630585349)) (node (lf 57728185999397) (lf 918844288233209928) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 9298077842039919706156) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 9002902895471056437256) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3440993) (lf 129756331606072) (lf 13624254603)) (node (lf 1433647) (lf 819750793317302288) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 8265042165009354391606) (lf 1679437) (lf 1679437)) (node (lf 7315742765) (lf 8707610878401625505806) (lf 7315742765) (lf 7315742765))) (node (node (lf 3556941829) (lf 116561319460880) (lf 9076861061328427384936) (lf 3556941829)) (node (lf 134702859460773) (lf 6641611579735509680158) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 85221681070094) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513849524) (lf 1098992668220751892) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1843393) (lf 954857684640038947) (lf 1843393) (lf 1843393)) (node (lf 4362575925) (lf 7084360464600666636328) (lf 4362575925) (lf 4362575925)) (node (lf 999920077649821850) (lf 107762542116932) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3293443) (lf 7305658340891777351716) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 107763951239224) (lf 13221798021)) (node (lf 792726454291169416) (lf 963886881576763476) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5839052807) (lf 7379517380278345973806) (lf 5839052807) (lf 5839052807)) (node (lf 16443547813) (lf 792716007184711692) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 9076689904751377694788) (lf 81000834017446539126980612)) (node (lf 131403519221903) (lf 900819985864507408) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724033677) (lf 7822338327135587500096) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 1044913185855307790) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238650327047) (lf 810734798842003486) (lf 30238650327047) (lf 30238650327047)) (node (lf 93696104730989123407855638) (lf 9297969747952281223198) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 85222217941014) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577650871) (lf 7231871356900223533078) (lf 16577650871) (lf 16577650871))) (node (node (lf 88255274414891845003001860) (lf 963865983540641827) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1135012671898681516) (lf 9298023796645367906344) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980353229) (lf 1062977065811017832) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 882795691481956388) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3293511) (lf 114362498285638) (lf 10134610055)) (node (lf 15772016811) (lf 774706000279355408) (lf 15772016811) (lf 15772016811)) (node (lf 57729259986953) (lf 9298077843139431333934) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 936857583540027404) (lf 16577847527) (lf 16577847527))) (node (node (lf 3154255887) (lf 3375485) (lf 1044949476047650886) (lf 3154255887)) (node (lf 106114751766697) (lf 1135017065582231568) (lf 106114751766697) (lf 106114751766697)) (node (lf 1504253957554880526) (lf 9298167929425630068808) (lf 1504253957554880526) (lf 1504253957554880526)) (node (lf 24696963176) (lf 1107999867072856078) (lf 24696963176) (lf 24696963176))) (node (node (lf 118208171532435) (lf 1008913529518686238) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558581) (lf 8265042151815214858270) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 1062939682415673380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1693418338057388088) (lf 1107982275423682582) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1368103) (lf 963869287243235380) (lf 1368103) (lf 1368103)) (node (lf 1564847) (lf 7084333445201925619756) (lf 1564847) (lf 1564847)) (node (lf 1585320401457348696) (lf 738665109437841416) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375389) (lf 1098992669294493732) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 1044926379994841126) (lf 1335431)) (node (lf 8486322024707362447522) (lf 954868679756480547) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1614019) (lf 9297978762848117375020) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1044909887320424456) (lf 1876131) (lf 1876131))) (node (node (lf 110512261111943) (lf 3424599) (lf 1108019660563857524) (lf 110512261111943)) (node (lf 130304007577765) (lf 1134999473395925008) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 8265060178308352278580) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108407095464) (lf 8559964868217642598414) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3422740499) (lf 100059182293008) (lf 1108013065641574504) (lf 3422740499)) (node (lf 29140480991253) (lf 8264898036627138740254) (lf 29140480991253) (lf 29140480991253)) (node (lf 8929188018558074372242) (lf 698140415009931276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852433461) (lf 1098975076034707476) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 783720896249823267) (lf 1302559) (lf 1302559)) (node (lf 1564861) (lf 8264916056523206393896) (lf 1564861) (lf 1564861)) (node (lf 1007691) (lf 134152231018612) (lf 1007691) (lf 1007691)) (node (lf 1958079) (lf 1044917583902081046) (lf 1958079) (lf 1958079)))) (node (node (node (lf 2483200005) (lf 3473717) (lf 1044949473900167206) (lf 2483200005)) (node (lf 10920940896786378440712) (lf 1008916280780783688) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 125907571875973) (lf 8265105209906579554348) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693605) (lf 1071971069651173384) (lf 7315693605) (lf 7315693605))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 130849266401336) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 963865983540641808) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285601153092) (lf 8265060179407863906358) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315497005) (lf 882802293517877262) (lf 7315497005) (lf 7315497005))) (node (node (lf 12147925139) (lf 123156241842192) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 7527055295275178770462) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704470204565) (lf 1062934733740933134) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 1098959680724205588) (lf 2023543) (lf 2023543))) (node (node (lf 319523) (lf 963864889196724268) (lf 319523) (lf 319523)) (node (lf 4094074925) (lf 9297969753449839362088) (lf 4094074925) (lf 4094074925)) (node (lf 8389402717) (lf 114362497851462) (lf 8389402717) (lf 8389402717)) (node (lf 3416479) (lf 8707610890496253411364) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1543577607) (lf 3506497) (lf 127555160834104) (lf 1543577607)) (node (lf 1044931881915957384) (lf 1008922877850550356) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 127008023044231) (lf 8264961095818015064110) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449944167) (lf 792724803277864972) (lf 7449944167) (lf 7449944167))) (node (node (lf 112159649513604) (lf 3391859) (lf 1071971073677705284) (lf 112159649513604)) (node (lf 105015105872015) (lf 1008906378532012048) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 7896161332227578953792) (lf 130306960629957) (lf 130306960629957)) (node (lf 909419) (lf 936856484162600974) (lf 909419) (lf 909419))) (node (node (lf 10256777031044682629126) (lf 864777994370547742) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 100617327796375) (lf 7896026205547059920926) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038389123694614) (lf 1044920335768289302) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913369) (lf 8560036930209727168534) (lf 7986913369) (lf 7986913369))) (node (node (lf 125905692598437) (lf 1008913530592428078) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 9298059825442386935848) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 1108015258960576620) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 1044925280483213348) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3375437) (lf 1071965574777389126) (lf 13355901063)) (node (lf 24741897609229) (lf 864777994168942608) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333745161) (lf 9298122879135705120814) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 1098992667683880972) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154370575) (lf 3473789) (lf 1107999870830952518) (lf 3154370575)) (node (lf 105564995961000) (lf 1135019264605519888) (lf 105564995961000) (lf 105564995961000)) (node (lf 12322920488879004368910) (lf 9298167931624653324364) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 111830139851395719213236274) (lf 1107963581578280974) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 118209782210711) (lf 1135014319085289502) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543159) (lf 8265060166213724373022) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 882796796832153638) (lf 6510288983) (lf 6510288983)) (node (lf 1007723) (lf 82469278122006) (lf 1007723) (lf 1007723))) (node (node (lf 56628003266567) (lf 1008913530995081268) (lf 56628003266567) (lf 56628003266567)) (node (lf 1441187619047702584) (lf 8264925065921484406828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802136) (lf 8707601867903835865096) (lf 193520556802136) (lf 193520556802136)) (node (lf 3490077) (lf 8707908128071660404772) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 286727) (lf 3473695) (lf 882802295128490022) (lf 286727)) (node (lf 88859811120685952352403462) (lf 954863187500105782) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575601) (lf 7527082324569524437036) (lf 12953575601) (lf 12953575601)) (node (lf 1843409) (lf 8560036922513145774088) (lf 1843409) (lf 1843409))) (node (node (lf 40133315338247) (lf 3359055) (lf 129756332163180) (lf 40133315338247)) (node (lf 11068532857727317475340) (lf 1008893184392282128) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 7822239241346715402292) (lf 128106595147973) (lf 128106595147973)) (node (lf 860233) (lf 792714907807285262) (lf 860233) (lf 860233))) (node (node (lf 86871016292486) (lf 116561319460899) (lf 9076843028238220197958) (lf 86871016292486)) (node (lf 3691405331) (lf 1135024762163740688) (lf 3691405331) (lf 3691405331)) (node (lf 15034097864) (lf 738675560167014408) (lf 15034097864) (lf 15034097864)) (node (lf 16577880243) (lf 936838892378947604) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237129) (lf 819747502097350696) (lf 1237129) (lf 1237129)) (node (lf 4362543145) (lf 8265105202209998159902) (lf 4362543145) (lf 4362543145)) (node (lf 6510288969) (lf 1071947981182058534) (lf 6510288969) (lf 6510288969)) (node (lf 114852565098911132447113276) (lf 882787996242837526) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1335443) (lf 3375405) (lf 936856485773213734) (lf 1335443)) (node (lf 31338833174565) (lf 1008911876090232867) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 8265006130714777223212) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 8560172030501967134728) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3391835) (lf 114362497417272) (lf 1138699)) (node (lf 130303739076749) (lf 900814488306286608) (lf 130303739076749) (lf 130303739076749)) (node (lf 630859) (lf 9298167918430513791028) (lf 630859) (lf 630859)) (node (lf 15906726059) (lf 792724803412082702) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013723795) (lf 107215269134352) (lf 1062977062656868440) (lf 12013723795)) (node (lf 64324987297813) (lf 7084324430306089467934) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 114359612309516) (lf 48933972254741) (lf 48933972254741)) (node (lf 134706483601589) (lf 1044916484390191124) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777367054) (lf 864785690750451747) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564843) (lf 7379481348182792060968) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 10402594872) (lf 1810587) (lf 1810587)) (node (lf 16913268928) (lf 8707908120375079010326) (lf 16913268928) (lf 16913268928)))) (node (node (node (lf 11074084997) (lf 3506487) (lf 1044926379995103270) (lf 11074084997)) (node (lf 97318121824393) (lf 963882483530252364) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172896167502018) (lf 7379508373079091216430) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 1098953083654438920) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140957189) (lf 3359083) (lf 1108013059601662008) (lf 1140957189)) (node (lf 11142328850567594819598) (lf 900818886352863248) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130306155323595) (lf 9298122883533751631926) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 1071953477867782158) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295670933) (lf 138546787147792) (lf 14295670933) (lf 14295670933)) (node (lf 65425170178103) (lf 6715425577628246376478) (lf 65425170178103) (lf 65425170178103)) (node (lf 9003002017000365523092) (lf 85222083723284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 792723704437309462) (lf 7986667575) (lf 7986667575))) (node (node (lf 1400995) (lf 1135001675037114412) (lf 1400995) (lf 1400995)) (node (lf 1024061) (lf 8264961092519480180776) (lf 1024061) (lf 1024061)) (node (lf 8389369933) (lf 127557308735592) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 114361021792292) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 891820490170613828) (lf 2617434119)) (node (lf 3154468875) (lf 1008923970718318659) (lf 3154468875) (lf 3154468875)) (node (lf 1035945575395639430) (lf 7896071250339426730030) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 1044931879969292300) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171471) (lf 3408249) (lf 1098986069003272260) (lf 1171471)) (node (lf 8781442908838841073806) (lf 963875879145439248) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707800064226900869260) (lf 9298167925027583557696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960495) (lf 8560181040999756775438) (lf 7449960495) (lf 7449960495))) (node (node (lf 10671546503) (lf 954852741804097566) (lf 10671546503) (lf 10671546503)) (node (lf 135801968320663) (lf 7822284265248361283614) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976533143) (lf 96768030367780) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852597337) (lf 882802294054748182) (lf 7852597337) (lf 7852597337))) (node (node (lf 125906229502117) (lf 864790095440904244) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 8265096200508301541416) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 8707529810309797806088) (lf 15101321431) (lf 15101321431)) (node (lf 3195157) (lf 936857585150640164) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1044931881714122790) (lf 1106053)) (node (lf 100616656707719) (lf 1008906383028650038) (lf 100616656707719) (lf 100616656707719)) (node (lf 1581245) (lf 9297969755648862617644) (lf 1581245) (lf 1581245)) (node (lf 843843) (lf 891809492369981448) (lf 843843) (lf 843843))) (node (node (lf 9740205138888510980100) (lf 3490127) (lf 127555160834136) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 819747494782369808) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595147913) (lf 7527136372163099492404) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 6124994650483552600078) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 783713206178758790) (lf 92361661374480) (lf 129756331606104) (lf 783713206178758790)) (node (lf 12148170899) (lf 6641584558137745408030) (lf 12148170899) (lf 12148170899)) (node (lf 7718215763) (lf 882790748243132424) (lf 7718215763) (lf 7718215763)) (node (lf 8389566579) (lf 936839991890591764) (lf 8389566579) (lf 8389566579))) (node (node (lf 1269907) (lf 954855490918711336) (lf 1269907) (lf 1269907)) (node (lf 1007677) (lf 6641602578033813061672) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 107763951951940) (lf 761931) (lf 761931)) (node (lf 16980484317) (lf 891795195497594902) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 872488965) (lf 3359023) (lf 936857585284857894) (lf 872488965)) (node (lf 57728185999399) (lf 1135012670153392192) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 9298059827641410191404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 936857583271591944) (lf 1990819) (lf 1990819))) (node (node (lf 5033287691) (lf 3318163) (lf 1107994367903711288) (lf 5033287691)) (node (lf 8707709976289488486540) (lf 1008900880973791248) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980235) (lf 7896071254737473241142) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 936839991487938574) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 109964249595920) (lf 1108015258624950360) (lf 1220629)) (node (lf 134702322573477) (lf 7895981169550786134046) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762089264516544363790356) (lf 738675560569667598) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 134705544077493) (lf 8560181044298291658772) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8191210140077751713934) (lf 918828892922937388) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1400987) (lf 8264925063722461151272) (lf 1400987) (lf 1400987)) (node (lf 1728715) (lf 135250333057080) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 9076897045045469675542) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 9003056034351061729318) (lf 13221601413)) (node (lf 128104984289445) (lf 1008918479804039244) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670172895966150788) (lf 8264952088618760306734) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 9076861008551869251592) (lf 15906676933) (lf 15906676933))) (node (node (lf 3020005381) (lf 3285391) (lf 891820484265033796) (lf 3020005381)) (node (lf 97318524477583) (lf 1008905279020367888) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871693) (lf 7896107289032050409536) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 891790796243009550) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 30238650327059) (lf 878296495940796446) (lf 30238650327059) (lf 30238650327059)) (node (lf 30239992635415) (lf 7822230222052832739358) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254343) (lf 738675561106538518) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805995245751) (lf 8560027923010472411158) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 55528894341157) (lf 878307492130979886) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 7822284270745919422504) (lf 12685058221) (lf 12685058221)) (node (lf 15101305037) (lf 129752774836312) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 1071953479344177188) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 1062957276011003972) (lf 10134560903)) (node (lf 11611234443) (lf 1135030259721961539) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 9298059828740921819182) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 936856484028383244) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140973575) (lf 3506553) (lf 9076843027138708570180) (lf 1140973575)) (node (lf 97318524526761) (lf 954873077803057168) (lf 97318524526761) (lf 97318524526761)) (node (lf 7449698375) (lf 8265096218100487585864) (lf 7449698375) (lf 7449698375)) (node (lf 7449976937) (lf 1062963870799069198) (lf 7449976937) (lf 7449976937))) (node (node (lf 14429642887) (lf 963877533244899358) (lf 14429642887) (lf 14429642887)) (node (lf 1107986125593821334) (lf 7527172388865490616350) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553951382) (lf 114360216412196) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1693418338862825560) (lf 1044931880640380950) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 8412490009117514285188) (lf 918841538447507508) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 9298167911833444024360) (lf 12819292319) (lf 12819292319)) (node (lf 1826975) (lf 8707538817509052563464) (lf 1826975) (lf 1826975)) (node (lf 3211543) (lf 1044949473765949476) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 891803990382542886) (lf 1597573)) (node (lf 127005875364007) (lf 1135014320695902262) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 7822239236948668891180) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 1071953477465128968) (lf 1925349) (lf 1925349))) (node (node (lf 9740205152083120300036) (lf 3424597) (lf 135251742343256) (lf 9740205152083120300036)) (node (lf 130303739125901) (lf 954855485616750608) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 9298023803242437673012) (lf 128107132035209) (lf 128107132035209)) (node (lf 1049465172316979368) (lf 7305586271203111387150) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 149534722342920) (lf 95668450738192) (lf 1062977069367787624) (lf 149534722342920)) (node (lf 16308920467) (lf 7527028273677414498334) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 1044920334828765192) (lf 16309215443) (lf 16309215443)) (node (lf 8389566549) (lf 891809493175287828) (lf 8389566549) (lf 8389566549))) (node (node (lf 156136825323532) (lf 1008898681950724136) (lf 156136825323532) (lf 156136825323532)) (node (lf 417835) (lf 7527046293573482151976) (lf 417835) (lf 417835)) (node (lf 1007711) (lf 127555161251944) (lf 1007711) (lf 1007711)) (node (lf 2023663) (lf 114359276339222) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 8781541983078813581350) (lf 1409392645)) (node (lf 57727112224777) (lf 954873085252239432) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 7896161321232462676012) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258181) (lf 114358336815112) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476787339) (lf 3473761) (lf 134154378182712) (lf 11476787339)) (node (lf 25841409253391) (lf 864786790262095888) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551710789) (lf 9298059833138968330294) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693613) (lf 8781397854696597929998) (lf 7315693613) (lf 7315693613))) (node (node (lf 5704425477) (lf 117653515821072) (lf 9076897090125446414440) (lf 5704425477)) (node (lf 846776247694688404) (lf 6715398556030482104350) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 117112149942421) (lf 114359612325902) (lf 117112149942421) (lf 117112149942421)) (node (lf 1103514964915290292) (lf 1044916484390453268) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 15033958558) (lf 954857689941966892) (lf 15033958558) (lf 15033958558)) (node (lf 4362575917) (lf 7527082322370501181480) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 1044942876092203076) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 936839992964333604) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 108863462883384) (lf 7231862348606289805445)) (node (lf 1044931881915957412) (lf 1008922871206674467) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 98531217821732469624815622) (lf 7527091332868290822190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 936831195260567564) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835723) (lf 3482023) (lf 114362363347012) (lf 112711552835723)) (node (lf 96218744414351) (lf 918834384642424848) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960662733) (lf 7896125303430559924288) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135037413930401964) (lf 1098956382189060110) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47830836371463) (lf 819744752982736926) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104703966975552176150) (lf 7084369466302363254814) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511432038939215151174) (lf 882790749182656534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135805189939383) (lf 7305658333195195957270) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274414894044026257412) (lf 1008901980485435427) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1564735) (lf 7822320299542938452008) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 1071986464089030764) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3162383) (lf 891802890870915108) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 108863463030854) (lf 11208351879)) (node (lf 15771984011) (lf 783713199668314128) (lf 15771984011) (lf 15771984011)) (node (lf 57730333745221) (lf 8265096203806836424750) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 114358605250572) (lf 16040911047) (lf 16040911047))) (node (node (lf 2080497675) (lf 3391869) (lf 1062963874557165638) (lf 2080497675)) (node (lf 864788446912544936) (lf 954875276826345488) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1504262753647902734) (lf 8265096220299510841420) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 24696946792) (lf 1044913185855569934) (lf 24696946792) (lf 24696946792))) (node (node (lf 118209782145171) (lf 1134993975837745182) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813353) (lf 9298059819944828796958) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348821) (lf 1071946881670430756) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693417238545760312) (lf 882787994900561942) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 30239724216359) (lf 1008905279020367907) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564831) (lf 7527055302971760164908) (lf 1564831) (lf 1564831)) (node (lf 1585320401457348696) (lf 936838891573641224) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3391773) (lf 1107999868549251108) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 1062940778772758566) (lf 1597575)) (node (lf 8486285992611741450374) (lf 954868685058244672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630403) (lf 7379562415175108132908) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1062924286098341896) (lf 1925351) (lf 1925351))) (node (node (lf 11342520453) (lf 3490135) (lf 891820483057057848) (lf 11342520453)) (node (lf 103915728511117) (lf 783720896249823248) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044945627757707400) (lf 9298077846437966217268) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 792723703900438542) (lf 7449976939) (lf 7449976939))) (node (node (lf 10109185075051545919507) (lf 100066497314832) (lf 1099008065410072684) (lf 10109185075051545919507)) (node (lf 64324987412501) (lf 9297915704756752678942) (lf 64324987412501) (lf 64324987412501)) (node (lf 1744981) (lf 738675560435449868) (lf 1744981) (lf 1744981)) (node (lf 68727329300533) (lf 882786895388934164) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1288063580368977934) (lf 783720904101576748) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1548467) (lf 9297933724652820332584) (lf 1548467) (lf 1548467)) (node (lf 12765696389844770111562) (lf 135251742646390) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 135255903944894) (lf 1062931982679998486) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 4630683653) (lf 3522869) (lf 1062963872409681958) (lf 4630683653)) (node (lf 10920940896786378424328) (lf 1135017070347386952) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 125908377247941) (lf 9298122878036193493036) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 1098992667415445512) (lf 7852564549) (lf 7852564549))) (node (node (lf 1155085) (lf 3162467) (lf 134148203937848) (lf 1155085)) (node (lf 11142112669538808283150) (lf 1008901980485435408) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249052438445024641036) (lf 9298077847537477845046) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792233005) (lf 891809492772634638) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295408787) (lf 123151745310736) (lf 14295408787) (lf 14295408787)) (node (lf 9002857884217955877012) (lf 7822203200455068467230) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269653364932) (lf 698140415546802196) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896983) (lf 8707908119275567382548) (lf 7986896983) (lf 7986896983))) (node (node (lf 352291) (lf 1008900880973791267) (lf 352291) (lf 352291)) (node (lf 499765) (lf 7084369471799921393704) (lf 499765) (lf 499765)) (node (lf 794717) (lf 108862053744710) (lf 794717) (lf 794717)) (node (lf 3449251) (lf 9002758795676143108132) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 129754184122424) (lf 2617319431)) (node (lf 1044931881915941000) (lf 1135023665269669972) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1035945575462789314) (lf 9297978763947629002798) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 936839991353720844) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828891447050372) (lf 3506547) (lf 1098992671441977412) (lf 918828891447050372)) (node (lf 131403384938639) (lf 1135007169977434128) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 8265096213702441074752) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960495) (lf 882783598196326414) (lf 7449960495) (lf 7449960495))) (node (node (lf 10256777044238822162438) (lf 900806791725080606) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135801968418983) (lf 8264961087021922041886) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164807) (lf 1062934734277804054) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913337) (lf 8707610882799672016918) (lf 7986913337) (lf 7986913337))) (node (node (lf 99517145063557) (lf 1135014320159031342) (lf 99517145063557) (lf 99517145063557)) (node (lf 4228309039) (lf 7822338313941447966760) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 792710509358055432) (lf 6510338079) (lf 6510338079)) (node (lf 3490065) (lf 1098968476816965668) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 1098987172541661254) (lf 13356032135)) (node (lf 59926403964941) (lf 900806791724777488) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101532535098123534404) (lf 9298167915131978907694) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15503777959) (lf 1107999866938638348) (lf 15503777959) (lf 15503777959))) (node (node (lf 81604190059559036492267526) (lf 3506557) (lf 1044943972181147718) (lf 81604190059559036492267526)) (node (lf 105564995944616) (lf 963886874261880848) (lf 105564995944616) (lf 105564995944616)) (node (lf 123709085556937) (lf 8265105231896812109908) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 9076861011850404134926) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145159) (lf 774711505823563816) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655849) (lf 9298077834343338311710) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 891803996086911014) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 1044917583901818902) (lf 2072701) (lf 2072701))) (node (node (lf 88858040197222780681601030) (lf 1135006073083625524) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1441187619047702584) (lf 9297942734051098345516) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101321425) (lf 792724803009429512) (lf 15101321425) (lf 15101321425)) (node (lf 3522845) (lf 9003056033251550101540) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p42600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x222676084af020d1eae13682ef05d114864b881b712e21eac21283df07b20e541c4806100b63dc463485dd0a4213d463288871112032c2df87c70f7a318c3fa88a70ba248927b8c0c912e21eac1ec8085010e017402f806100b601640659221242628b46688cd9184e3dc47488ebf1d4e05ac8dc4f7183523dac7b48f5109160b7c7b78f730dde1e9c3678f70a44b06642cf812f2447142c2a05221a4262f4c1778c26a43f221c90ec9031161486e25780bca43304fc0a2802a92e306d44b852178c4e1cca904c26d05d125c602c805b00c2017c04287ab12e114861ca85dd0b7213d444388890f8e1ef445888a70bea14842cf497181920f841ef80bf019606c44b89213168525c61f083d70686482c9098b7d12ea2c744b88b31079609b48db919d2412362c802905920ae19fc26384670bd6483290ac5d10a81484e2ee85bf09ea47e44435211883e119a907d1f50bf1483613691b70762135c2da870902560c62905c2f105e62c2a8eec41f237319fc233489b838a20fe33f82228f5712e4252842507c20f641c48085017e0174030805b0f5620fc8dc91dd0f4a226c0d98b64a3bb0f641ef83e123ba2dac5e98c2718d20bbc903cf6d03523b0a8eec3e123ba06c458e51dd87c2481c8ee82f5036248261f083df168609b41bc919d16a547761f091dca40f477417a905aa3bb06c459851db8b9e13fc272514d8362339a445c6af0de51fa636791e88f67002400280010dc245cc3e1852b085a453443487150f661fa241fc59500b601842c787ab0bea22c43e3888709f622dc3e088d511661ef43fb88db108212e425585990b1e0e541c88389010e017402f8009000a000437081990f8610b441f914d10d20d5c37e87b306f21c443f4c7e902751f0e31b91dc8f5712ac25c85990b2a163c04387ab0f860e541c8838900ba017c903888b0f0a23d447b87c70f7a210446991db0ded481e1ca83910712018402d876d0eca1dac3c188f511ee1f1c3de888711b6234c27d86fd0dee1b8431d914ca40b240c4435203827621a48f0c8cf0fd1227e122822090731bfc39847c38f5612e43e1876d0eca0de441c489b8c0e219e2e784e4908f1e8c3678c26907312ac1c4808700c2016c0048001237220e437b863b10ce1b0241cc5990b2a163c1c4805d00c2001400088d111a61f1c3de889b0fee15748f081988f871eac25584b90b3216542c78391010e222c1c8838900ba017c0308009000220e41ab8841108e1f1c3e187f5113e06642ae8527085648068f1858890730e441c4800500021d743b08747107e1bdc32188d30f7a1fdc41c819906524786293813b0b1247843f3488b80ba017c030805b0012000431d842d10ca1ebc450883f06ae210442288470f8e1efc3e188e51116227c27d855d0dde16242928770907f1d043a2914c8f8b1f1441f48e191e62192465c67f0441219e21688cb11c2219a8ffc903113547f68d188b2a3f71f04446482991f220a28fcc7c723ef22c42fc51f5a2ba22ca8f9c90311e922763df889ca3e3227c45d8846a3df1b2431851ed916e1012003c009000e0004321842d03aa47ae43588af10251eae04384b90b1e16542cc84ab0f5547a62ea84eaa3cf0f2c8db51e58d5e1bda8f1c86523c323cc45051df907623ac3fc514d8012001c000842d0c26453443151dd8c761bda45fc8b30f7a1fdc0cc47ab872a0e4402e805f00c2016c00480070002160c2fc842b116222dc43187c70f821eac420888711b6235445f84fb0dc2476c37b863b0c261d0437e876b06ad476e3b6876106ad47660c691d78322041a8dcc0c9228e04542c5858f0fc246e427a51d58e320f043c151d38d461b4a8e8c83b11d623ea8e7c26d05c9473633786928d3b09b436681dd05551a6e34d86150d39472e3fe88fea39302fc35791b6a38f234c37b51c58de6470e3e088d4a3130f0c8c451c1a2ba46ae1df91aaa37f0dcc8dec3ab05d946ee0e381c9076146e63e28890a36f09b415751b5895e16d28d9c3d30d9e1e528d8c6890de945ce3bc9172a35f01b40528011020d46b603a8106a3571de42e587190f0545d61ec9174a353039c8d3c7c10fba04528d2c857234723e43fb51a1a2fa0ff28cfc85d022a1f7e3e187de904b0f3c13682ef03b2467426d82aa84d71eac412826aa33b07641e782a8a337215c8ccc8f91071465e21084230b6924ae497892b005546563a385790bc2464e286855aa32303640f282b0a31b2a9c594918d2305457e8af86f6a31f04bc3868542a31b03cc594518b8d760a228c4c5cb0d761e128c3c30d2301461607991838bca45628c0c26d079e0ec28bfc5cb033145f68ae8856a2f703f453f51798f8e226c2ad5177855e076417e517586060d528b9c5cb0f0545c6329844ca2df20348b6c8f1102d45ae05f81148217042c00c810ca2d321541fe485f8f8a217a41bc7c5106d459e3d588bf0c2520ce46b8832905f240c41751658a22150a8b1c1df04b54586379878522bf234c8aec8f911ed456e0368106a2b30f748abc40122ab06948a9c85522a3240c4004809917620228a7c3cf0555453647888bea2970f6c8a4c3b90802032442e819b0ffb1f0c3fe51478192066c8a2c11522871fdc47c87da880b17742fc4403880a0e2420151418b7e0ee40cc513f8bbe0f740d1513d8dca1bd22fec4ad09c517ee2fe858b0bf5) (q (ReplayFast.packedGroup 6 0x19cc3b690f4a43b017c02d805911363abc81d90190352041490dc021030215a43b29044a1330d1c1a1805d00be018402c909924363d5c7cac1c5044619f43398f951f221d8c7bc521b86860d1c84c805d00be016444d8ed5241b3d747ad876d1ea5482e041818aa13342647b1920a901f23cc407520b80be018402d80591d5a3b9476781c50446480e33991f38eda3b9a84cc0591136017c02d80591daa3d8c758920b1d513d8e0d4810a9e331bfc3ac4ed589163a8e338918c9d37048c1d848158eda3a6a3ddc7bb102902f60c880bc859b0b3416483b09d1f190c1909203085d0d1e1a183471d463a3c0d985049d47017402f806100b63a8c8dc8ed51e323b8c167902e9e33016420f8461231a15a433f8671208a40ec3b0903c9dab109402f808300b2128c24d8671083e119c2b48f19203241143b2903a9d47017402f806100b241d47b5900b083e19fc82c908308ce15a446ac76521190d6e065824106b63d8c7698e8b11aa3a8a1adc35b1daa23547464f638ec21db476c4edb8c0e06da451c8cf11453a3e3038eda910f02e40834801a3e6200241fd05d211e1d9484c4347868e10941a1805d00be018402d808300b220fc7478f63237206a40b588871dc6481e20f8460a3733a641678f58910f06a40b588871d5d3d8e8dc8f6a9d1f06cc28381b3084a017402f806100b6020c02c9207241a486c7478f5705aa122c7b08f5b1eba1d9c7b187a70f121bbc7af521b87e6063416781af0bda221a906c42500be018402d808300b206a40b588871d5a3aa4758848b24171db47594887910e08341249211093d481e02e805f00c2016c02c91b91ed2122c9038f6f23f31db47b251b9835205ac75f91dd1d4d20fe064883ea31b107c231483f868e0d0c05f883f1db53c661248886907f173c2128085010e017c030805b0106016441f8f1909ca108425781071dc63abc0e2867f0442118c12484a29e3313fc78c82ef17962c541dc9182907f109402f806100b6016441f860720ea3a9480550738ac216d27b8c6770cfe0b9278ccc1f0772463276dc347036d221e0e288869d4b107c915435b859e09041248ea4868f06c405f8087010a0d1c06480cb06b523561908006913f4764699488d865e195438187388a43076c015435b80b6018402e81b51e3210941a1805f010601641ad8521079609b415481c30a0a2232290c1b516563b6c619435b80b6018402e81b51e320f9c212834300be020c02c835b079609b415481c30a42223683a900b083e19fc44f84628a43109402e805f00c2020c02c8507111a14847b48f6509163db43b68f6e8a4309b415481c30a42221a446d1b7098e1b1c366826d0552070c6bc900905ca0ec420f86770f3618c4188920c910f0884339867f093d14868db84c704da0aa40e188250a42076c1068245093e107c23381650ace00ac0c8920c86b7016c030805d036a3c641f3805f00b20d6c76090751ed6402c16f841f0cfe1f0623385670ad21e7a1adc06100ba016c0da835b0f811fde2e585bf18811f063fb819f100e1f0444685e509e91fde9098b308f6700840c0435b80b2018402e805b036a3c641ad850704e6041c75f8ebb09163b0c3b68ec486b7163c02d805d1e32141c1ad87b3173a067c20287c7a43a20021adc59507ce017402f806100b6020c02c8521041a1ecc0cf8805100e1efc3e08845111a0d6c27d86db05d11ece2ca858f00c2016c598840509561e8c45888b3116e2ccc3e387bd0f820f1c44387f711ee23540cc87b309f53c66178920b05e62e7476dc19f0b7e177c444489f913e128a74ac4f512e347ec4034889a3f2200241fd1db09fe22221adc3e7068647640838021004a09cc16f835b0bd6119c0c08f6886b71e7c207873d07620c041ad452184ba122c8044347810a021c02e805f00c2016c02c8521068e0f841ef83d907ae0d0c05f883f16c62c4c59c80c9164e09b4177919d12e241cc5a48183036e032c5b284ff08663c6409c8b66939f0b3c74a483f817e032476d8c61139a273c5fa85ef0196318c41f84371ee2489c7b9c2230cf219f43cf4f71831a06a40b0802b04de486a41fd1b91eaa20fc7c14edb9db63dcc7b8841d244a3da47a8922b8cfe118a912c1a902d6118475f4edb817e17bc06581b3244a3b6a914c67d0441489620e85ef031a489413682ef17962f4c4c48bcd086e48a490981a902c2129405e802aa44b10740c68c1f1352309c61084372452484c0d48161094a00ac13980bc9db748940d48edb083e46e2914c18d035e0b3c913cf59090a3d5a912c18d035e0b3c7aa51b9835205ac76d91b91d5548860e28222868f03241f083df03620d1c5908b3b161a06d417a80cb168625c459e8433167e160c841848520ed0d1e06481b1017e032c1f0920b12e248841e5826d236e0aa432781c3068e2c5c8ce8b4d0f462dfc368862706f21c643999062868f193c20e83d70d8e134c6c9907520160ec433f863120b21c1c1a3908ca44306d41f0838916562cc45948433165a17742df87a30bf22ccc45987170f7a23dc8b94971a0ce107c4b84f719ee641cc0d48f70a0e73dac2428f689ee73af40d48f669ee33b042428ebe92e3419c8038f6720aa19fc1a384670ad241ca290c3e107be0f64042808700b6016421289710a42032405f80cb03662d8c5898b39164e2d9427f82ef23b6) (ReplayFast.packedGroup 6 0x18e40e94005800a0174003806100b2017c7ab8f6900b63a5c16782dd1f223de43b68f8e835b104417e4007800a017402f805b0106016420f80071ed63a647ac91b90cfe226c086810908ce00440108e99035a06ac26847b78f6e1faa003c059000a001c76a8e929d3b181c2834e9380ba017c90644d183161d5440a40078cfe001402e8059000e134444d82dd083e119c7498f7f1f3a1d943aa8faa9d273a4c7be87610eaa3e02749c76d0ec61d547d2481586da15bc186851102951346003800500ba016c02c82cf102a08242688e8f89161a6a40ac67f038a088412484d19d3a20547494007800a017402c8ed51ede47e47b6400580be018402d8059000a001c7719075205e06a47474007800a017c030805b000e3ab480481a908223b6a1adc5350a7216d217bc5f1036d001e002806100b6001c17b83671d9e3ba43b28ee485ef0014030805b000e3afc0e28eb6800f01640d48e8f000d0b760e286730492087a043c24105320bda042c3671e31001e0308005000e364402c81a906b63d8c08382dd004206041ae83b1081e3b6a003c05903523a3c0e28005010a021c0308059030605c478b905720ee1db43b5907920fe19cc303864704421a4c12284911f8a419c19084d1000d3a3e167810c86b702dc16b8104868f191c34a40098042041a002c35b083e021c02f80590012001400081831d6a0d1c787901920761d943b6876b208a40f482185690cf6191c2328695090e093c8138fb70a4e3a3a75cc31507613aa62e884e8868f0d6c02f805b00b20d1c7548eb10eca1db475c8eb30ad2107c245867108c90d1e75a835b083e0d1c042805d00be016c041805903523d8c08388871daa476416980110042008c75e8f5508ce19ec7b3901d20361d848114f679ece411c3b290509ecf1db43b1904a9eab05c47aa8b110b6e180c2f28bc71ec322240d04ebd9daa107c12d82f305de3af47aa84670302185433d81f31ebf0c341b54f558ace41ca75ec603036d3ad61ad805f00b2402c802900d1daa1db4807483f877610021adc35b0cfe20fa3e0c7c1216242cc3b090b88f831f04886876522391f063b6876322290d6e3e0835b0cfe071402d805911360884167922a8f8319fc41f835b00b63b0433f805911360b7c16e841f0f813aae13d82fa907f107c02c883e86b701641ad867f139f107c41fc17108cd0d6e41f867f00b20714110824906b6273c02d8059231a3af4913435b8cfe107c02c84670ad220fc4e7867f00b23b541ad817111350d6e042808700b605c40e280590442060c1ad49cf859e3d8a44fc3f9036d20fe02c867f083e119c2b480591daa118641f846120b61d8c84b44618ec21182268c4b50a0911863b69064868f0d0c02e805f00c2016c02c834708c2134474b8f691eae0b3c7ca44d18686017402f805b00b213447b58f592372226a268c34300ba017c02c84d11eaa12148c686771ec240b47af805f00ba016476a86ef1eb9134602e805b00b219fc44d9071139e3d9a230c34300be018402d805908c213447719075205e0b3c91244d188c2017c030805b1d563ab47b1805f00c211847559009068e13448124501883a070c02a802a89a3017c030805b1d5a0b5481b84d10bfe3ad481a86ef2066124428344d18686016402f806100b63ab40d4810700420604008888705aa40dc20e8d7f0a0240cc26885110dde227c81a4501883a12443248501089a3b9e28885b4866b0cbc19a83b09d5711841a1806100b601640e28eab044619f43398f631dd23b9c3b18ece9d571184030805b1d563afc0e283431d6f018402d80591d9e3b9475b920304413ade030805b049247ca755c2cf05be0b5c030846120ae060c78b834720ce107483e81a9038a0d0c04380bf00b2041c44380110042060475584910c9219cc280844b089a088426985110a86091483d86ad1f8a0ab4318832105021c9c6024eab80c2364483c8eab09a217fc377907b1d6b134c28244d189a216d2755c41d0a221bbc83d889f8c9e134c22744d18c0613442824461868e0d0c02f805b00b2227c44d84611ec63aba230c34311363d8c7558d31090a107c8c684610c2a187c2b385610a0216d426284b30022112a280c60309a2140244fc89f068e017c02d8eb51d5e406481d81a90686016490d81069d6b017c02d8059245a40ac755848500be016c02c8ed5231a3acc33b8eb70dde3ad4816c4d30a0540ae20f834300b206a416a8107110e3b548ec8011004206042b38561205612148c68615089613442da502ba05a40a42da86ef0c064264815522d883e401c6bc8ea7090a06a40838887231a118400886150ace1584225844d0ba216d2913c4851dc1227e1a18059038a19fc110834700b6227c9138ec124573bac76882490eda3bb2913c0590cfe0b3c8349083244e4214243918c8fcf23cc3f35227859e48763b690589dbf0f240db489f868601640e2867f04420d1c02d889f059e092476f90711dc13b7e33f8347113e0b3c02d8ebd80b246342428edf0eda3b3244fc0590cfe016c44f8ebd20e312148c6506f8cae0154225489f80b219fc20f805b03520b7c44f8ed5110e463423384850ace1584838906d0b6a180c377906f2133135c282486b915e21aa1a3c3470686017402f806100b2426490e8f8d11363d6290ec05f00c2016490e902f244b429c87981c50446))) (q (ReplayFast.packedGroup 6 0x191402784871fe3138422542cd859a3edc7f88fe725ca49f620f866f1ade00b401a927d1fc6192424384650896157c2b284df89be13342da52e59fb24af67f6805f257a024a963cfe3257719249635289806a4aea7f9c55f0b693fc61668fb700be3fc47f68ff31fb2017c94452a7a47a3d32944c093000648f49498f4ca47b19ac02f83490aa2057c0ae87f1119e4a227f9c7cf254e22bc1a18ff2859b19bc6b781c525ca3f9c7f6928b043e088496b835f06ce3f8c7a68415006a017404987cb11e6219491e928d085e3fd428f8fc70c8e1bfc39883d105994b960e2866f2516087c9588fc6a5c7012c06e52e180c2199a96fc20506963f62964c67125914b761af836507614b26319928b0d294a8e7f792c925454b6e47988c10c254b6632282250d294b4e3378694a5a3071411052c9a59219c41128fed25ae3f8c01a92d31f6e017c34a864725a23fd2969d2c91fda19c496952d78ce2121c96ac6490d314b4e0e28225043e3f1c1678ea100b64abc32486471fc63fd401a92d1a51a4b3e88e808ea59b3edc1168fd8a5934b247ec52cb81620422964cfe7044a08b47db8fc7038a19cc958821ea44f06f402f80978cd2489a04ac3f50761000604a8001012d4b1e2438692a58b105401a842ea5871a8c3764ff3903a4aaa37cc66d0dd91b9e33581bd04060ad420b866f2552189c37c86130dce1bb47f9528fa51e1b4295ac6ff0f121cc2951cfef25464ad47db8fd91fda017c04a92bd8f9623cc43287cf115e207402f87651fee4a941a18349257a15a47a652a5837a081433292a4a56b4ad47ec52c1a346200a95fc27507614af6338841f08ca1d6424386ff1fc64adc7fa52bb9fc6121c231511da23a219295cc31b02954ade01a928ca47b00d4217928d0a3e3fd4323923ca56b3fb43b58ff50c8e4abc7e352b3837a19a41a88204a5474a8c7f752b1a5420b3c7f984f11d414abe33992ad84921a52955c1bd0cd60812953c66f254d4aa620b81bd0cd6081422b83430a961d62953c66b037a105c3e587d10f9e23cc42988af118221dc40e84570406152c15a92a90eb14a8e7f392a3254d4aa631386f90dda184c34f8ff2a54f3edc7f68061082e19ac04a87d110a621dc22b85511e9a06f43e788af103a080c3338ff7056a3d8c75084f1254b1e5c7f952a39fce01847f680950fa2214c43b86671fee19cc0e292a31e9a0d9c9458220a547105c2a884570cc63fcc9508fc68ccf105c333854f08ad4a8616882dca53f014c0c5525d837a497294ec7c901254a6e0c18f4c851f0a7c14783b0a53322bc40e52978b56138a94ac4f11fe54a4e01881831e0d4a46369928f8c4e1cc2946c4150c7e1494217528b84923f1a944c19d0f9a024c04a80f324fa48b4750457386361cda2b8c5710b5215ca752c07f1d494a1e288856ea50b1bfc3298630a507062478352818a4e10ba93dd27b02bd45c620e9170a4ff012c919527d806600bc72d415d882e115c0ae927ba4d221ca93cc6670aaa115a93bc8af0f9d0dc633d807308c90dbe1b783a506e118e60dd8638a4eb1cc418886d8a4e706f4116820324e346e4049526f8cc2019c102445f883e117a936c1bd02360d24102815f24d7206c934c8cf0fe10d0603c8462867b0d041cf833c919701fc465526782d617b42b75265892219243495263a4c6325c1e28c02a4c70eec1da83b7181d1cee1ee85df1db51cd607980f516191b6639d86190e691b5e36c86170dad498627f85cf09d920ae46b882aa4bf1c6438e8ce0a4bb205c07a8202a4b7098c16252598cae07ca92bc5370b69495605880daa4a71bfc39952518dfe194c399524f87da0da2925c62f0055490e921924f24964432927d2432165493632784e10db1492e3b5911aa49303d43728ef0a48f444488686ef221d491632791d283a706ec01c828103a5490e92191130ed242c2921c76d24831d9c85b523f8162041291ec6ff0e6d48ee84390890dde421291cc1c5044719f41114ebd87ce3af291bc10904de02c4158485187362184428484591d6211291ac2ab056609bc06e523381620372918c19101b948be289870aa45b02c40835071a0e24212915c1c704de00aa913c34b0409489600e8630a197432c3b487672181432e865876d2261486e16a82fca41b105c0358456a4070c341d851f98ebe1d7485d51f3838a19e431851b9a2da1f228b0d16115a21c5c56551618e321c74581511d91e61f2a84cc09110df21bc47887c88013006c004507f84da0b8a83ec52d20f723ec44bc8eb112d41ce3bc9160a0e3422c3ad908ca0af18c438285b4a09719b434a503788a643d247bc1bb23d6075a474c3db07f91ef647b87bd116617da3dfc7bf11d140d620a842ca05b23c4437502b8b4e16cc27250258376074a811c32f0e651e063bc8780a01319b43494fa58dda09b41d847018e0216d231cc3210c7200f40ea4f9584da02dc0824f67894e16ec25f40e582d617b40d740e181c200440724edb9db617da7acc5d1086613927aac3e301fa069241fc3db107d3c5e39487230c613c3e1dd85bd0bb63ba62fc8edb88023b3e45c88bb10b93af613682f105d13ade2ad889d10093ad62fb852903313ab602984488f5f1f2c3d6c00d0f5e1eb274bc6a90965119e03e841f0ad219ec23340858ad20212749c3f50f3d1fae324844689a3192c1228696800f) (q (ReplayFast.packedGroup 6 0x213e452859e909b22ac2cf484b914e167a1cdc84d07351f8e427839a8f63212c1cd411f8fc6047a006c7b100191ea63d4800c8f6b1ed400647b98f720032948c7890c9a4a42981c6270da54c0633b845ea55701ac9554371883e0dc2970c47325c10d0620f8340a4b3070c92c41d38c7a074a072c18d01c93a5e2108e969eab17947aa4639846a18e2756c41d1d591fae20e87ea89a319cc268412d831e04b213cc1c704f1087e0e2821e843b071410e44b3884212ca0f9c1c303e507c60e181f083db070c0f641ef838607ba10dc1c50435112620e8448889f10742274465883e119218cc1c906311476211851c83d7070c0f541af831a06ba8b9c3c722e5112e20e844a888f1074223522980f648a26fbc67b1bed0b7603b82dc913701fc44d506f883a41ba8d9c5d523654bfe26a844aa5fb0eac1d3836aa5f700ac311821ea5f314442b552f782c200aa97ac24701494bce3f3813a856701c40e28247059e087a156c2ad07420aca978c489231949be03381bd1ade49ac937528188ee4a02977c67b23194bb6039918ca5d700fc94052e980e64b7e33b918ca5ab1a8c36848658c9e2192966c2fd23020bfa8c3c3ed230d207e429881e9e0f08bc78352c9895e13a2216c03b019a10b2963c0b7021148a60e2836724514af63d68870a57722cc44ac8f911294a0620a863725014ad60ce81b6a4af46941fd4fef882e3fba7f6c1250b693f6629d9256821b3fb47ec876d02194a960de82bd040510be20a842e840b06f41024f07837a1984783529587a20ec2936c1110121088e03d81c506ce088a7fbc64d25693fce01880929fdf154422b4fe7816a16d27f1c07924213f1e35285b49e9b01fc8ee4ea1a37202322b2c5651fe537de20f807d0ad2119240bc06724d9118e2e88542821b205c7f78671021a11a420f8df700e6118a6fbcdf7021a3fbc75086491fc611e47f64ea1902e3fbc338810d08d21a4a40bcfe7102e3d346fb806d1d423fbc7e3866d25293f1e7a68df71fce04342348fef1fda11ac7f18fc70c923ede12986969e9b3f9c08684731fd923263e5884991e6232240bcfe7021a11a47f78fed08e611ac6fb8fe300923f1c12980a48fe3092c34b47d791e21f5a3e7c90310920e6a086cfef021a1fc403f80731bee01f402c8fb71fb208b47a68349102e19a47fb92b11fc600d404987cf115e207495252b18ce24aea40bc22d069206f43388205102e23c43e48093006a4b1a3f8c10d0fe23fba953c11b2547149c01f813a91830f3c19f47f19fce23040388fb70cd63f640378f4d0692105c02c87f09fe315447f84ff5864a14ac09d48c19fce230403d816f02da3edc7ec8df7045a3fb41668ff70cde1d6437f876b1fe94a2e31386ec918337dc7ec8fe700b23d349458fed0aa223047f8c4171fe123067db867311814a4e1e883369fe308b47f8528b9e9a3f6420b8059044a3fb42a8928b1f6e3fc633592a31cb70d24955410d9fde04346fb88cb021a37dc7f78fe71fe23f6472d92931fd9396e0348e5a9197107c338848f08c515260e288ca8a8b15142d18548859b01ac166528387960aa23f8cfed0aa2115c43988cf0fe2057c08d9282889b107422652a390ea115a94dc6170dd94a4e3b587651fea3fdc944c64725a549762d785ab0ad548f61d582e29cb7105c112824b1f6e06f433583491cb608127f8c1871e99396e40f885310ee115c2a88fec8fdb125496a47b382be218c373c8f10fd904367f7810d254518363d98104821b04347ec42218096052a086c10d2512088491e86e71cb6001495e80931f6e1f3c457881d1fe2025c7a6860d1fed48f6116923c8dcf49747a6929300b61b9a949c221021a49747a6860d1fee4a2404987cf115e207404b923c8dcf1b9c750460da51219c420f860d0c1215a423284871fc618fc7fa86ff0eb20d0c1b38fb700be4ba292ec221021a4a2402e80930f9e22bc40e8ff1247b4b247db4ff18c1a1824783c3490409219620e804f1fe1043608692cd021a21947e3410d9fce3f1c7ec925d044218cc086800300623c1c7f6927d1f6e48f494d527d8ce61a52086c2210c1a1824086927d1f6d4976110860d0c1209247db8fd9254e0432166c66710ea025a086c061012649cc3e787c9056a22bc478881d24ba08147508349059a043204bc1bd012d49c614782fe859b06a47a64221859a088472d92bd259908861668221259935be08d815e84430b347e38fed04423fdc3b28fd8844319cc0e28225043e0b241108d6f25ba0a7c20582fe90cb19cc0e28225043e4ac47f342cd859a017402d80051e9a3a843738e5a859b21947db92931fce0b347fb928924e219a40de92dea5d349c41024865a5263f9c43292898ce2107c94452bd82223f1c16e8ea090cb4a4c7f38fc70126092496b8fe30ce21f2c4798fed10ca4a341a38ff485bb0b3c16e52998c461894015529380c20b347fb92bd1f6e4a647a69293059a01849748092a533105c1a89279255621d694c8874a5d33fdc3e8885310ee4b847f652bd9f8e49f695882dc91831a5434d864909351b9e0d4922c859b19bc16686451f8e4ab47db8fd90dce3f9c93e92bc8dcf3f1c33782cd0c8a3f649568fb700be1b9c46092a780064a4c9538fec9183017c04946e78f961f443e788f310a622bc4608877103a1b9a973c86511e61f2c04952e5883e) (ReplayFast.packedGroup 6 0x4dc404887c909e245b477f82dd20a61b94101538789221a5a9bdc14706754db6325937aa69712b435652cb861a0db2747d30b1c9e00bc049808d08d211bc0889109270e3bfa14fd30b1c9e4b2c14f802d00664db4801429fa2424b2c9c5937122724c2c7278e8f20a6199414f87c9012611a49a591090ce20d0434b8eff0c960af4801938904050a7e89c866521924b2c9c5937122da4d941018fad056a0af417c8eff05360a7c03a92369d1f4484965913905ba3bfc2788e8f22114e2e9858e4f00be016c82982dd1dfd4e169bd847927092046408813aa59744e412490530cca4c2c727805f049e400c864912126e24e241019365056a0af47d68eff00ea4b2a9c4d30b1c9e00cc40e9277012611a49a4d12f08f243c40279348a6974c2c727934b08de013c8784eab9d5607429c3c0791d454e1632490f0a7070af40489381a372080a9bfd0f12616393c23c912ea6fb122c1a05371a6e244e29bdd12f08d24c2c7278473221219c434b5379a616393c9b9c473225d4dc69858e4f26e244249b9930b1c9e4de4801822920a601fc76a9120a6f319c4112864b2242122c34b5377890e112a9bac67f043d4dc69858e4f09e23bfc9b89373a26a08e48645371a616393c84d82dd20a64dbe11690c8a6974c2c727846908de4d2a9b6c29b26a54dae3d493698fa603529b3c03f064207529b2c067069208129b1c65503e14d8618683ed06d94d7e2d0856ea6bb18548c6535b879e46da9acc14722c94d5e0b2812ca6ab09440238071268d4d4e32581eea6a30104321934d06424d3e43687bb03a94d36293842ea6174c2c84d534ba24243c49a4c64911b94d1e339864b267f4b4410f81f1230e07ba99ec65703e14cee1d382aea6174cf482992eb22724c2c77f933b267d4d1632b81eea6774cf4829824700e24d147428043267602929a2d33d20a6091c2a4834300e206247a1930b1dfe02a401b9121091a3ad4052854b0092011c0b890f120063eb420a81bb00c649ce08d927302bd4d0e14d81eea67b061c99c91351f5a4cf488488cb80e6232a99ec1891e8644bc99e930b1dfe01943358fef0aa221cc9348d6f0692432295ec11b015200dc20b92bd1fdd4cf6234930b1dfe01940c48f43225e4cf489a84710cc211dc88490f100e601240528225049a43248018639101a45b410182bd25be44e299ed12f08d24c2c77f8065037a06247a18253268643c4235910900e619c40528697008e010c32390031d0a44ec19380a9267a00fc20a811b1ee64a9a9a1c25308d24c2c77f86492682236c0399139267f13c4884530ba1924c2c112806d1bb64cfc8018047268644d4117905305660b3c30a821b03de07c41868299051a0ec41f7810aa6874d0c24b9120a6874c2c112806d014a011c80190c9267f08d4113913505ba414a985d30b2192094c99f913490234784408530b80da44bc0c48f43267244d49a090f1007e4c2c02390030c86432419081d510224784953933ca683012424a80a4a61701b499c913505ba094c82980a5091e4424897866b030e06248648fad26163d0a99fc76d225d4cf60c38faca67712348905339a25e1db486440dfa04a40d413d80dea437426c208921a90871984118820289db210c1aa44e789ce1694276531f807e4c7a99bc2df0cf248827f8c2df1fe14cd620881b69fdf01a47f74f498aa23d22999c5f7109622ca998c1871e8d4cbe1868336a65b19f410f532b862a48ba994c2750c614c9e30f86d0a64b1aac0598278a64719b4990c6450d293d162a88f4482bb19ac20b8065037a046c01f87ad01d2057298fc52708554c761f883b0a637193c22753198cee484298bc0671e0d4c562e6854081bf12d406f53138b9e138a988cfc90aa63f4a987c049261b1924225530b8aa2205a984c24b00e20292983c313025945d68ba8fc0a60b174497fc5410b5e1392975c24700e2451a29ec53d22e14ab603992069cb701cc72d52a98bde06ba942c4af017949e66b685b4a4e749a400651bf87da46fa8fcc7a910c521d643a92aaa3ab1914349518ba2ba22e28c4c81f040545d67e5822f1f61451e1688ff18cf2087a7b9d1e100193ad633f84649cb719c4232490380d64aa247cc5bf1d690576034815c91e7017c93948478f42211a478c3c3228d10b620a842c91d701ac7f848e3838a3dca46fc3c52315237620e92fe91b719b47db48d78c8a4ab2467c41d2509231e20b9278918b01ac72d48c38eb647e2003c1bb000d1e1e3bc878683af06ec0eb41d1837607420eac1bb03a910ae20a842a8863105421848bb86ea45d2103c1bd040d07fe0de81fe88af105c22b4203837a080a100c1bd04011a76177869c91731de48c448af8ef247523c1c7790f051e163bc878490c311dc975480b90c2202a3ffc8610ffd1f8643087e0909b22ec426488f917622e2441c8bb111d214e45d88828f73214c3dc47d190a61f423dac8af0f691fce45787f29103235c440487b91ae21ea411c8d710451f7646b87dc823f23ac08f487991d621e241dc8eb107520864758820915323e4454484b91f2212a3d8c8f90f6121fe47c887e9157240c45546a192061a82427c903109d21064818840915b233c47147d591e61f523d4c8f10f511bf646f86fc9157236c37e48a991ba1bf2350c8c70d41184e4628612914f230c309459f915a167a452c8a90b3d)))) (q (q (ReplayFast.packedGroup 6 0x4c2c72793732722153480190c92616393c14f811f006214ec884824520a619ac09089cf05763bfc47987c9056a45b4816860c806311a44e782bb2616393c018809302434e442a6930b1c9e00cc801824f213500c69c88573090e44242a682bb023e4c2c72787c922da14e40198031005e400c7a18e85219209140589053118a3eb403a81210a0114e69c88573090e44243e4916d21e214e486450f1939e0aec08f829f056a0b7c829866b040514e69c8857322421f24816916d090e44242a68469139e0a7c33682bb023e1bb431386a90d5614e4801824521e2414a29cd30b272215cc3e5880f0a9a1a4415d811f053e376c0e5913904aa44ec78383f1225e14e429a879b0b6944be39b8731061a4a52890c7c9205a45b49c88573090e442423489cf0576047c14f82dd05aa414c86490f18cd6183646292ab08ae18347d64573a72215343488469053e19b415d811f2616393c878803521360b5412790c92006190c376862722421f2c470880f085e44e40ea851f0ae644ea890c9cf1dfd18361a1854b0c19273e14f93910cda047c9858e4f00b2017402f80611f5a414c88482df139e226a7f8c12306313c1e03b93368c1b06a403a860c9dff0aec98580931c9d377616f81089087204c93b860ba736024a2a6c29f2436047a29ec7b110620b1229dc07925bd14de01a92e7251910b60188ff3223a4a0219ac011016e0cd40f841d180ee3fc208fc2bb2242181c897930b1c9e3bfc89081d1085a047c87880352672414c02d80930f9245b40c190c91f5a23ac7839109226a122c283442da6fe047e15d811f225d0aee99c905326164dbc727411f823e3a1415d842d22690aee15d811f1d0a4c2c7278eff00b611f484d912109aa038414d93a0857714dc15d91348a6f047c742842da6e2448215dc7c922da4ce4829930b1c9e3bfc02d86610575047e0e88053023e44d4216853d271d10b699c90532616393c08f91350cc23bfc118846924da1f248b6805b0577081415d90c88737188494542bba672414c0e8834903063eb208fc11f0922448208fc1d1225e4c2c727842d221211cc99c90530cd6105c324829f0cda3bfc08880a9005e014c09781bd00b6377422584b50d2e089493687cb0f921f543d6916d205a035410192ab1fde115c1e182b705760c1c2a6811f073510b632481d1053e19b40298487089a14dc21685ab1d46117c03e856e885b07443248053090e113429d9377053e19b405f8ddb09d23f6422f85e70a0d0d160188479269907460e884112135074689088430c1618247a1930b1c9e432499c9053045a00c40de8eff00b6377484d842d012623cc3e587c9056a0adc15d880f22da0bf417d820504f60d140e890030536076474280a902221eb40c981310f9e2b14755c8550801074619081d0885b426c7a188430c664c2c72790c92672414c11680311dfe0a7c2349397226a19b421686970f961f24127880f22da400c9d98321056a3aaa421cf432616393c864933920a608b40188eff00b64d2489a88432726024a421d33920a64d2489a866121363d0c9858e4f219208b477f805b053e1b6c6ee87cb0f92203c8b686391086081480182b5056e0aec1a282fb05363a140c991c50fc54d26890909b1e864c2c72790c92672414c11680311dfe10b43e587c9101e45b49d882b5276510b69858e4f00b610b4049811108d24d2474253b3a672414c9858e4f045a3bfc02d820303fe19ac1a491091f5a122c9c453b185fa0bec127827b204a400a9ccc657273147c68f8855aa75f09140f853ad8e060c629d5c65700aa4cfa9d4c21f230e4b429d3c04f08914ce699c909aa74b195c02a844e9d2f02d474b53a38d5609e298ec30d26394ce614f82d10cf24ce489a824920964a6c14f53a1a00600cc049539f8c4e185c39b539d859e0be2936c02f00b649b29cdc00500014e6602a844ca72f4c2c9c98e4ea72b13142da539388fa44ba408c81103a90a7e14f9391a67244d29c7d12f0ece44ea14fc29f21354dc6324849126e14e2e02a9346a70b014c29e5371809e23729a3c245268d4db63249376a53b1f24046513986464db2750c6470d2510b6985808d1c9d0a7e9b891392616393c9c5829f1d0a00bc216824920a6199494e93851dfe044415e8ea104054e2603e8ea2a70b4de4884938522414a7689c842d0492414c33290c92616393c14f8e85005e4e2c9b893831dfe4e2494e538d8c8640d29c4d16d04064d949c653858ce24df29c1c665005e04449c1442d885a44829b6c64103a910b6897930b1c9e4e149858e4f053e3a14017938b26e244e421690f10c924e1c32d86710ce6442482984f127223bfa216d30b1c9e0a7c742802f27164dc4973842c9d1f1f44049442da6da400c321938f2616393c14f8e85005e4e2c9b8928d1d1e44ec3e58647101e1a5c8128671085a4e24884538fa24244bc234936d20064c2c727829f1d0a00bc9c593712272124424590f12212190c331938902223bfc16e9053271e2034431842d20494db69858e4f053e3a14017937122724db49c9865b0ce219cc884905309e23bfc9c5930b1c9e4e4489753938c961a5c890936d2616393c14f8e85005e4e2c9b89139091644bc88486632712044477f82dd20a64e4694e938fa2da40b41018fef271b0ad47b18faca71344e4331930b1c9e0a7c742802f2716) (q (ReplayFast.packedGroup 6 0x199c6858047008a0aa46b38d450daa190c29384b5086221b43dd93671b15199e1a2866d10d6191400a80170d4618c46ca89b31b1e00b469084791b263b546c8860b0c13018423c87cb0f92238481692b70cce367437f8d9e868b364c4d98d8f1b2a1fc46858479005a21ac69083af07460d1402882a91ace190c30587cb11c24adc81a8d9d096a1e2436b434590d626cc6c78d950fe2342c23c8d9b005a191469083af0752169c2d88d4500ae1504293860b0f9623841a2931f0c1212d4a3d824503b6362c6bc82e50daa23cca34861f057a36449be8d32a8f7032c54b547989e234ca3f8cd951366363c43586451a420ebc1d185a70b62011c02282a91a8a15042938d93092e51e433987f0a8f3366c1d783a91af20b94a358d33057a2fe40648abaa8d301ac0c8818d08de4e0ca3449b380aa01246b38d0b28f60124685802d1b2a26cc33986710cde35e46c88d9f0a9e14e24d9d2651b2521ae4d98d991a4221ac6c780491a163654a3f846908e611f4a3c547f8092342c02a8d67005a51ec421c84303a551ee1198d8a90d734846cc89b3005a16cc2d385b1084a18ec25d84eb10d60a046b3804700a2342c6a28d950a8211e41a2852710da33a43e880c90c16023c112806100be01746c88d791aa6477422c817125a151e6a3f8d9690d7169c2d9842509d634846cc84bb13660e8c1d782af10d601446a284250b4e16c4a3c8d94972f11e46ca486b8b4e16cc21284eb1a42366425d89b3005a0e8c1d782af28f6342c6b384bb0c76362c11981d3172e204c12f886b206a11a4237947f9d463642a3dcd67008a3514a3d83211b1551ee1d183ad28f551f62358dcea8f70cdc60354798a82149c61854778bbe50caa3ac05d1add51c6339821ea8d706440c6810ea8d3043c69949b387460ebc15785b3031e169c0c8818d1b3234844d98d67050251ac27484eb083a00ac0e28625129a35e4a38822528d2074c6c8880d0cd601ac8b68203056a043ca39c0fd1a6551c60e28d790c4a18744bf822b270e365aa35cd670502063c0c8946b0976364c6c7841d0056071430e8d790896124c2488d0b04b208a44bf49b39a4236641d183af055e16cc0c785a70322070c280802b09d6363c25d89b3019224caa37c18f032207bc0e1861b005551b61ee83fea8d7063c0c889af136600aaa34d18d0912121c12c54678cfe01fc9d5546581a6066aa31c20904b95186211841f0ad9517e327864d0a7d51761ff945b908a2162a2cc6a90b6905d60ba817b0055515e2888540a8ab09cc1745453883a108427154518b761302a27c7250e5618c2a26c6210c2a1cdaa25c4a3093619c490854498b7e50c2a23c5bf286251168fe85f6a8871774a20c5bf286250fe8fe85f8a87b03cc0d2943b8f8e17eaa1cc5fb022a50de3f088bca86b16bc2d5856ea8670694145c7c70bed0a1e145838d050d50c61e180c9033550be28384e6a85b436471c846f21e9509e107836e9f7b1de4a134dfda3720812175cdfd1ffa08c47de42e785d60e9c173542b8a1a213aa14c20906dd509e4268784a8231d54a084c8387060df4641542591a61bd2a11c20925fa0b929bcc38326f1508639e8e92a83f457489a53ff8e320f1435d878111f623f441d882b27fd507633e821ca83716f445754198a3204b2a0bc1cd070a1a247ee541580ee086aa09c26301fa0b12a08c17106d9503e82f878920c5503632881ee906f0b1441b84f8a6ef04bc9bb540b8b8e1e12a04c7050a39501e3838ff0a807500c16254058dca0b12a01c809106950060fb82bea7ff073414293fd872e0ca29fdc73d0ee94fe61d0839d073e0824172879706d54fde181837906514fd647e882b27d94fce41782c4a7e316e42c185f2a7df160c29853ed84c60a228e8c72123a1130625384c0a7d705349f4c50d0af2156a9f3c5e90f3d4f9610a924ea7c71ed445353e18e1a45ca9efc90122694f761e087210f0523be2f9888f11dd4f6e0ec8336a7b319cc34953d7861a0cea9eac5ab09d14f4e44b84a50a5a4f4621284e4a79f193c226484d909a23fa3e2c32b0f8a22629e6c20f06d10ff61fe93cba2fa1e129e4c543278f16bc27453c58f0a214e42984bca787129c25e53c18d121dd28e8c3c123a21e0a0d3c3e10bc605643a381a706aa4efe4228804a77b194c22553bb8cf208729dcc51502594ede114900ea76b1ffc44c53b385524ec632881f0a7431a2437b539b878e172c3578784a72f07649c893938f120aaa9c8c1d906714e3e8e186f4a6ff14442b653798e3a1dca9bbc70d06754dce0fb8352a6df129c27c534980ee00aa99cc6191cb54cde2be85faa61719ec22f52958d5e0aba8e8d1d106554a361d582aaa517144429f521b874e0aaa89dc5c30e2e1e0a89ac71722e544861f382e8a213220c27c50c986061f3a25fd0c9097d43c6339821c906f20dc44850c991021fea84dc67b25d9214e42988fea0a719540f650038f7e1dda7d6c4b30b693d0e1548eff84e21b42742c64d0e66396e31386d09c9f082417149cfa3f613d2306c64b03d915ce03e92068a9b1f74403453980be11cc335809310de115a15dc64b053f011c0f74121891e396a08fc647209500c6864811f0a72048414f8031139e4e4433682bb2616393c04987cb101e44e4750913a823f0a7c08f80310a764de48844539853e047c018853b2212) (ReplayFast.packedGroup 6 0x37542688d7490d718dc04b8d85006a1eec02c80930f9240b46e7863700f6357c03f8dc30b5a16c42a88fef0ada197c5ec82491ba9025e01a87bb0c6e01646e78dab10d608b46ce8d5f0f961f2403e88e122da40b46e192b7012e1db46ec8ddb1baa19bc37f890290d705343dd8dcf10d607d41d483ad1b560da4116834917821db41278dd490d71eec31b8d750452190c01a8059001e063c6e780930f962384407842f269a075428f92b91a991eee3dd8d1908f2373a3ddc63700e651f46e146379daa37549b38db90c6e11dc6e746378f7634b476a8dd526ce36e443591d91a7a02a431b803b082a169c2d984eb075e0e8c4958d190222521449482b100a207946a68ac7027204c4217805b23f124ae43593671b72169c2d987bb09d634b41d783a30b6201140238dcf0a823534158852719d2034c615486ba3b24d9c6dc87bb1a5a3b546ea83af031e0e8c0c88d3d10d611b423d8dc31a32107c96f802b29060ac4a3d486ba6ce36e43dd886b1a5a063c0c8892b022234640528225049a06246e78dab1aea4d446a653678f7634b476a8dd5075e063c1d18191083a14041589367005647646e7947b25be370c238892b019226aaa3dcd3d038a36141d783a91bae0bb415e89170192267a9b3c7bb1a5a06440c785011aea3b546ea804900a634646a6823728f611048ec8d3d26ce016c08880a9007206ec936892d15de1f2c09987aca8f7012468c83af0f760e8c0c8818f0a020ac46968ed51baa476469e8111290a4d9e23e8dce9d1f2a840698ac88f773b546ea8dc9296e36e4747802d008601340258d191aea353411b87bb2502373a3ddcdc9296e36e443687bb26ce36aa747ced51baa37247478dc325be375c32e841f296e36e431b818f0322199c06d94b500560d0413d8d85038634f46ba8065057a0104115947aa97345bc8124e8f9daa37546e494b71b7218dc0c88d99297652f425a8e8f01b609ec14d8d7500824e3443687bb204a089411b94b91a313a3ea5d8dc9296e36e431b802d0086013481a8d191aea21b403082371d1d52f6a5d8dc9296e36e40c880dd008601340258d191aea35340308237085a373aa5bc04f296d52ee6e4847508da34646dc8043296f13549185371875e0e8c0c880dd01c201341554ed59b923b54a5e8dc31a3252eca5b93711b7211bc01a8503096a36646e493711b7208941278d751b564e348f59366a96f52ec1128dc9297a346476a8dc300c20634696886b0492361433591d91a7a52dc9c0c11122f64e02a5dcdc91daa370c0c8818d298252ec6dc8649270e19b46eb84f1020e34f2a5dcdc90b66169c21294baa9833724a5e8d191daa370c2d385b126e236e423791d91a7a13c46eb866d0d2e191c3258dd91aea373c29f85251b5608cc5eb53678c860644812936704f6353402580daa96f52fc68c94b7268251f46dc54bf88e6373a17cc2ed05f152f62d985a7296e52e49a094bb89d6140aa5cc043014952de1d783a30322094412982cd0556010c06d54b5831e06440e2807f005552ce6ba82331b5551eea3d9024a9630b5408554af8b66169c0c880e101b6013c27154ad849e3662000c239000152ae8ec8d3ca907063c0c89482a7034e0493654a99b0a08b46d554a788d2023a307c1bd0fae45b410181ff01fe183c0a787a8a94b36141188dd4a8df0144a37410f80ee043aa51c22b021952862e583c70f09527e6cb84751b2136d623d847d1b69527603f9374a937172c3c243fd8b960ff2693cd371a4e04446895499831a06daa4bcd790462365a8b4c3dd1eaa45448b45473a8e62a2a7b9cf73027523ae23988ea8a73154429c54958cd6205aa47c2cd075e16b41d485b11a42523c69981111a1601bc03880731aa60b8c6c88d950ada1544a48549381ea2d02a48cd791aa60ea41d6818d1b160da41a48b5d01e2316aa47c06d00f201dc03a8d0b1b2235e46a98d9508e623ac6c55489a91e522423684771b7d523e6d88db708e236d2a44d4891b810d16327804909260d12a46c41f0b5a169c2d88189030e15046a3856d1aaa36846d18da70a4e522e2a88a54a91311ac6e646f98d461be2a43c18f03221074024802aa90b2bb40698aa6a907070c023802aa903293c3185217a42e1b4aa3fc2450d2951ee8b78202a8d751ac239846f1b6951ae6d884791b7d51a6019802f1a3d4266030909925c14df63e5808c8c1700bc305524b8d4647ca166c2cd1b2e36543b68d8a9367363c6c989ad8c9e0d1236ac18f032218b4925434589a6112a166cd931a4206440c78345136600ac20e8d8f0076107c6c886290cce21ac32283af0746365423582cd0552359c36a8643096a40d443687d1135a342c94c8d8a935b063c0c88497135a0324495529980c208cc04942cd883e364420e8d8f1b2a11ac01d862d0d26125c68580610d2a08941228d8b1af2367416687c91b3e45b481689029b3b08b404949b39b2a34840e18d6700720e8c1d782a90c560d14333886b0c8a475436a84b51b2611a40e18d670922122c6c78d910c8626cc4319034936707146bc806b0cd6070c6b3818f031a45b48168fef08ae354c2a581810686362c11392aa8ccf063c0c89298868b21ac1a282250c8a199c34a47f19a6613c46cd4667875e0ea433686730ce2366c1728d9128d651e21a2c9b31b1e00b44358645075e0e8c6ca83450d46))) (q (ReplayFast.packedGroup 6 0x4b3a615c3a3075a2f063c4833a90d721ac68b8d09045e3432506cd3b047234d2504ca091a0e34241138d0c8f6f06443db492b8eaa0dca435c86b125528265048233045a3592504cd7b045235a249ccda9046e35a23f6c2390fd924ae6d482311af521ae11c822d1b05204611a82391a0d1fb668b82331ae51ede15180da8cbb194415381ee85bb061c0c482dd0cb9190633787ec85bb1edc112818f0b5a16c40c888111782125c24a848f0ada21ac0e28071005624ac16e85b10b4e15041128d3f1ab6355c2938d5307460eb4320492b8b62169c2a0822507460eb46a48dbf1b62149c6c886418c8224ac19b832113e50b762d885a70a8224e46ca92eb05ba37442788d38927306440c78071038a00ac0c6855114aa24e44b78a0905ba03cc69b4a099a8a149c6c7492b8c820432435c5ad0b6215b411283a9075a0da4495886b0692089c5068c2b0aa2026c5044c2b8b6616b42d385b11b22190493c4a0d9b2a19046b84a09831e06445048a0d005521ae2d885a70a82063c0c88d431b0235fc4358d7c978308943db88110c8a4c24052806d00e62f046988d7f1af2236c2788d86978324ac2d685b10ada0eb41d48369044a0ebc1a4822717820b8c6ca8d911a661544a488ada9783191432088db1ada34bc2788d76925708946a882271aa619046a748119022369c6a38d55031e16b42d385b10322125424785411b4215b46d1886b8a4e154452a8a53013600aa408cd551b4e16b42d880a500e615b46d1855110220d146d248119b4e351c2d385b10a823684293846b19d91ede11280a10d35197640880470cba1b9c6d48d73044e360a373c6e7046a08bc6b246e79ad208ac6bd465d8086011c024802d044a1edc4358d551a8e369c0078043059a4bac6d6865d00923684016928108ee218c81686e71fde368c9ba854923ba0b3c1a1854b1a6a23760318d6e90d7011c11a876d1ae11ede1d183ad066e35746a58da91ae634ac08d83211b6e190c6a585a70b6215046e692a30a4e1edc56588130192075a408c225031e0e8c2d383ad0b6206444088d4b1b52365c32083371ae6089c1908d83038a01c4a43802b1b6e15046e6852713e52046112881110d635e41178d8a90d7063c0c881c500e2521c01582cd083e1eec24c80a4902308940c781910c82204411a822b1af607140389487291a00aa408c5b3031e16b42d385b10322353c6a08d69045e35940e28071290e00ac2a08d6b083e51846b88527291649e23ddc4db2461190602380968c6f063c0c886290c5600aa0aec6750dd9025e14e940c811302246e480971a32125c0ae40979b9e19046e186371b72025c6ba8041011211a43dd8d5f10224a646d54811811219046e184690f9240b49708fef1bb6198c3cb8dd68f771eec04b94b28f7719046e180610c6e36e404b8d750c8601040448469030635349a6911d1fe5190631b8db9012e35d4020808908d237242458dd5046e190404987bb1a9a025c6ba8dc90112122c6ea82370c6e36e4321804108d2063c3e588e1101e10bc81a81d5000e147c18d822101a634b23ddc0971aea3724044848b1baa08dc6e786371b7211a4216864180b2016ca554097812e3754a5680971baa373c3258dab0eca4b4c6ed46379b920224248815d9baa025e6e7876d1b55022631b815d011234f403c806d012d183e3208327102102260ae86370112357c037807d012f3464a5f8dc28113025c6dc8637001e372430780891a3200cc0178d751a5a195c46e40898c1e2f040ae80971b72372404494b71a3234b401b886a8c1f057404b8db90c6e3724495860f296e34b4a4781111a3201cc1298dc31b9e11c46ea460f925618dc04c8dc9012e36e4a5b8d2d015224ac112814d01ce1eec6c2815d0c6e016468c808118561f2430782bd1bae19dc6e7847d24ca3752615c63700b202325e0c63700e61eec6e1814d1b0a16b41d483ad0b62373c2b68dab06d215441a48ada925718dc4958d1900e6370c20b87bb1b0a06f404b8db900b23724a5b8d2d015206246e78dab1a9a15441a492729257025c6dc8dc912560444a5b8d2c92571eec0a6863701ce020c04080971b7224ac96b94a492571eec31b8d85012e36e402c8dc9296e34b4054892b0c1e4a72495c18d01fa29ca3ddc15d012e36e431b8dc900fe01c46e18d1908ea37543248673270e09246cc415d8c6e24ac03f8dc3082e01ec6af80771a7a1eec68c815d012e36e402c8dc9031a52dc696802f022249b40548a7f12522a4c3e5820f0f5a053c56a492b8f7634640ae80971b7218dc6e48d85125634f403c8075296e370c6af8d2d005e14e46e7492b9b0a1eec68c815d031a025c6dc863700b237244958d5f00fa370c33594b7270234b2495cd850f7634640ae80971b7218dc02c8dc9031a52dc696802f022249b405487c922f6183a3ddc15d031a18dc02c85ad0b6201b4038807300de34f46c28dc31abe373c2b6866b0aa23fbc5b98af110ee03c48c4415d812e36e431b80591b92057468c806d00e201cc0378d3d1b0a370c6af94b71b9e06240de866b1a5a4af46a6415d8f7605746ea47bb847236aa0aec225012e36e46e48649270e19cca5440979b321eec31b85ad0b62025c68c806d00e201cc0378d3d1b0a370c6af8dcf0ada19ac2a88fef15e221c40ae886b8312353204bcdab012e361443582390466) (q (ReplayFast.packedGroup 6 0x1b6c1604659886a19626c1c4330a89360645c85cb239650c26bfc85722ba526a6bec3ab056135ee19682b09aef0ab4158826d05f935d60e582869ae703341444d71905e21526b6c4a5109535ae0ec825e866b064419a47d584861f52421c5dd287900e601c88429ad316e49f74d258bb634926b2c3f1282135861c293fe91570f3c9c8477d8ef622aa350c77d0d411bf63bd86fc91531dec454426b837e09aa6a4c2ef1a91357e1e18d4299db0f1c6764d5d80824e326abc5c327b9355623c92b691af192c9d747638ce6235a3add0cb0eb61d8c3b090be930b19444c248c78662231a6a9c41f2969354602a93448577094415d4d4f892a4c3a6a6c07f1d69352e02a92589a930fd4375820d239d351e9c2942e9a8b16ec2fc4d438b9251926a0c5c907fe4694a324d3f878e172c8d1915d03324ddc8b94d3d87a2051c396833a9a7708249274d39876e0fea69bc5c528612bc62e48af09a6b176c698c5bf0bed34be75b81a29a5b0dec2014d2b834a153408b4d29815200dc7b94d258aee464a690c3ed1c9d347e0b483ef06d134761d5839f03b20aaa68cc2e505d202c49a44d0d879e4a3419c4d07877644ea676c5cb033533a63039248972f032c6654af18196066a4d9c3f7255126b603892f4930b013415381f289bb132c26e85b486b31934925435786b20e441ab41ab83560fd408549038bca3a540d048c782464eb2432c34306920d347538ecb0cfa4b423ebc0410c8610ba3eac0710cfa4eaa16ec18f03220b723ddc64d251d1ede007918c8a7310cc25140918002022402587b6800300040488d0a81c736ec6d9846b1b8902463eb808901c611a429c82cd24621f5427080908a73026c071c0890b5a16c43dd82cd291e01cc037856d01c636446a98d950a7215445784539a9120d146c940e38f760b3404480e300e614e23ddc7d701121eec6c947f1830e15ba3ebc00f00860b323eac191054e036a048cd671b1e010404846098082190c81245399b22366c0369478885b007c91240e38c8a402206fc20b05c500060008d928123023c044819101ba036c25a827b054e359c321903523d64092000c089085a037c6c880e30002191404785391b1e1eec6ca80351b2201842d685b1059a523c04890990f9218246cf916d205a19bc48186951af2083c03d856d0eb114e624889ac81c711a423789b281bf10b404480df1b2a11e46c98d0d1b1d037e06f80791a660ea420f842d296a0ebc1718d7900be0004338808f0112038c69093830a71038e06f83a9083e10b4a5a83af00f20b8c6bc805f000219c4044808f01c6024c3e4916d19da14e69618d9a81bf107c21694b51af2017c000808f0112063c0c882cd0056038c97281c31b1e359c3218b9701261f2c470880f01bd10b600782cd009e363c5cb800f059a012c6a2804d1ace013c6c7808f1b164d446ca40ff8f2e03fa0aec6d101b21b4a000c0890002057423488651a0d05760ae8d9685bb070c026802a82bb00040ae800f009e012c0478d8f1a8a0b74699805b085a365216ec18d2459057600082dd02ba022216ed2310001057626d8d9281c706440714151801e4762071c02d006a00cc6c78d6709c20a9c0714001859a000403b8d7900020b740ae82cd00ea023c6c88d530a723652000c2dd0002364207fc3ad0b621e24385400181fe0b3402c948f011e365c23a815100f6000401780910f961f243ea902d1a660b3403d80890ca20074007801f291e0eb42d880a909e21f5c6b086a30cf247cc376820b03e207bc13d80d5096a1b44a2787970e151f5e32f8059118e3fbc6e887971ba5000632f84751a3a00043e4902d1fde34a2000c0011a4905460a8815d805e34820a8cd3308ea523c04783a9075e0b8c04484f11b361a8c0ae8d9f2132365207fc2dd059a0ebc1d4949f1b221fc415a82e3042a01ec1058d97082e523c1668059011e51a404887c90fae40b432f845719d234bc68f8d4f015203fc0a88159130a1ea2674d48f059a016404780910f9240b432f8457082e1f5c3e581bb1a6634846a980a90f5a054407f47f1859a33a4041825904260b743f892c301111fc63f88d909a131d542ba4ce9a91e023c0c6947314e50b766c982cd00fe0b741d48079075e0b8c007808f011233a46868d091af1343624289ac9a13366ca3482cd00b2523c676881d24ee0244683cd9708f6363a676c66504060af469942dd87520b3403c83af00fe0b8c02c808f0112364c67482dd1b36363c6bc8d331b2e348423d938285bb121416e4ce98d4619dc37647eda41e1e1216ec4d320dd023e044808f0fda30ac16e8d0a9857365c11c8d8a8fdb1fb496c4a0d8cba342a3f6c2dd1a1619cc32ecd79045a362a17cc04d0cb9023e044808f141a0be416e8a0885f31fb436d8a0d044a0a7404b800f075e0ea48ec82f88fdb283416e82250fda282433686a30c8a0e8c1d681c3012e0a74028801703da1b4ca27833a8fdb28343f68d87045a36b2506c645044a49f249cc1710add204602a80968fdb0b7468a8645044a4b4c68687651a35023e04482dd011e20443f68938902334344088d16811f0b7443582250ca2025c14e8051009a00b402a81ed273a023c6868d170eda3452047ca0d00b633a46e68d2b1b6e352c23c8111011e1f44436931f096a30ac36b4ce980b636d411c8d471a4a36846d388610222) (ReplayFast.packedGroup 6 0x40146c680c92aae41741288e0b02223aec37a81a90db63d941a794c4aaaf1a04343825d014630b2a34d2810772100442b91a310aa1e9c1e882fb297636340db9557200a556ca3480c91a6e50c40ca8e61025e557c396833d05f216dc3ca555f98ee07dc660555d8e5a360aaadcbaf173a098c69b87cf17ce55661808d3caaaf0fdc2f793bb29463dcaaaac0cb2289554e13486df05895016a0281b6a8fb0ac43c4833ca80b4a041dc840110b61f7442b91a310aa20bc3d3947d03b25014aa9819b032a171409792730e5a0cf2aa9c3b90802215c8d194cb03b2089442d91c30fba141407a86e5227a045c08686f30d0e00e2a02c3cf07ee06348dd85ef0baa46cc36791970e5a50141d882b1061e02fc06b80d900564ddc0738114a80b0fdc13083ab066e04bc9a8819901ce1714a028c76a8fb0ee4940840110ae468c57888550f4e52ec17e955317c251f43449554aaa752ec17e85ef031a0ee42ea91b3232e1cb4aa980bf0336171463b8cc117ce07dc34490052aab43c482e55538d9e0bf46c6882f079e4a0415782ad04c207943e7955501ce554ca028c5caaab0fdc9bb89b302c248aaaa9d4152aa306a4802834f1ec9553e1d382b0aa9b524442a554b8412347aaa4cc7f188235941ed82631a0a100442a9151105e551ea6c8b8b02d2347c4d981f501ce0afa6a0c3b91a8155161dc927315e234dc619554387722bc2aa0cbef03ee31faa9fc5c5033554f636d873d1ee554ee0c0818aaa730f7484c55379b022cc2a9ac3bb2309518e0c39462aa6705bc22d8570aa63216c1fd552f90aa54b68a89098aa57168c2d784eaaa53051c1879500aa4f072c19e5525830e26cc0db552383924e0a0c2c18504a9548625d90a0aa3f02fca8ec7852a37472c6765519a2ba468c2e58ced0f0a02fc357935aa7ab16849ea551784e20ec29a2d151105e4d143e75309a612045aa8ac3bb1d55544e0b392f6aa2301b405248df91be2cc2a87c68104b9543635d82630509542e3bf87a6aa13215c2005507879e0ec419b81e52455469e8d38806aa0b364c59855039b262ff2a80c161277153fe22984f4a9fb053494354fb82b2178ca7cc3fb29ef454c0d154cf908220bc0fb837b299d53d60ec8256a9e72c74a6c8beaa9e302fc75454ef86021f3a15cc39705720d4aa76c3e3034953ae8ae8784a9d31a0437a54e7831e0c3c8c054e58b960f1ca6a8198a9c720d4404819ea81b040ca0654e183ca050c19e54df8eaa0db2a6ecebb282a40129a1c0f30bca4d0aa6dc0f50b9623c2a6cc0f107c6373aa4fcd1f02d2527c10f54d780ee0422a6ad1cb22e5534e41587faa57310041be885522a24ae2a68c0e7136552ee1c394baa99f4dcc1cb82bea99b2bc465e54cb95e231caa64c1e52465531e3868782a98b418480282b90f9d220e441885ca98734fc40154c180f6087aa5fc731067552f608489b2a57b039c95e52b996be17945af92b9034952ee1be8bc6a96b0eac17254b38e1a1dcaa56d1a50801432e2e890caa2af03cc2f291569d57454475554ab867a35442a254a98d460aaaa52c3cf07560cb4154546997fa51a460d54a38446238ca4fc077136552468a88f54a537185494d4f079e0e238c03d81aea91b36045fe5485a90a522e1d58d3ea90b3744157547d997a31cca348be0a8f703d427c5479861a34faa39c2610761460e0789182a8d307dc1bd90049fe73fcc1d85177a2ee0cf2a32d16d040150f61d583a1075e4b3aa08c3ab07420ce2a06c1010055502e0f080a304bd500e30e861b07560e84139833b0672014409e802aa7ff1284269849ea7df3dcc0db53dd86221c2a9d7c0a304b54eae19c833b00a207ba9cec3d908014e464e089c50c614e3e0738116a71b1e149c3cdb712014e0e187802aa7034e3c42d53778bde059c0d753758dd21bac1fa818d0bde465c9b353518bde4d429b3c3cf230246ec1888630a6a3060c0d7534d8ba210cc6cc853ea6933d541f19402a68b0afc1a7819ea687364c1f0931f0fe94ca644084c0a63f45440d246bf878a171c35f878511fe1ff46a1530f8e1a0cfa75bc7531d6d4c263ef885ca5eb0b9494e82e884f312b425782788e0b3a4c2da867b0e0a157c3ac52e584e60bb2970c5a70b6652bc27452d987ea1d4c3a692cfa3764ca41d852bd86020eac1a981f505d94ae60798b5ea56f0f741ec8b5ea55301349a9528187b64a02951cd51093d4a7603b92d0a5334694201528f9f2a48fc8ce528187b23172904c3f5241149e618883b0a4e72bc467b526d8c3218543ac52599afa0cfa912c3b1237609c431851f980f6238a8f9c0f501e62d0a88dd0432946446a8eec04f089d464e26d8504a31301b44d9517b894612640399210a23b01c410d42c1872e0b02865c43309c542fe05b8278a13303cc2f281a49fe709c43764fef8db63dce2f783f70f3d3b5637586309d6f1d343184eb585de0824727c0a304b9376e289853e9bb309c49a54d7f877635fc2014dd787b246826ead173025e1c342a24dd1817e33b26e7c5e3034937261ee81a49b870ffc42b91a315e136ee07991589b731ba49a54db790be10026dac3ef076136b613886ac9b5701349a14da5861a347a6d0c1591b3b178c0d14d9b8d72457c6cb4d998b5e138a6cbc6b92815365621981470a89364e2e594309b230c346c7c16906d9361e136914e9b0b))))) (q (q (q (ReplayFast.packedGroup 6 0x461ca7381910002523c01586af01b24dc2087c3e5171631fc078810f07c607d41d88261057e359441a8d0510125362087c191021e34caab1c359061a552467383e506d2557c53883cf0306058c0b683372aca0b74a474d8b9b16558c75d5565879e0ec4a8381432455558e1d880751f29532e0f282ab02ba0aa21acd55f2a92339c1ac914d1716532c6648bef06fe0f9c1368a710d12362c82e956325ea19cc1725563a68a047c99181e71a19532e6648bef18fe532c078956186fe5372aafd5490822339aa71c07126594ae617482e30cf24a3e03892d086b3552467382f506b2076495c825504120d6418688ab03b2552467382f514e245341f283cf2572097c3238255041e07d45c58a6d18fe0f8c078928f1a66545c1d88eb704c20db415f814d29c54ae60ec83cf061a062419b4359a29a2e2c0ec954919ce0bd453883cf07d60d6412a825f0ce64ae4136820b05564674357864500024d149168ebca573332463f9221257203c403b807b1d220d3476587972ab71b9476352b998fe488407892b886b307645388a6d079e0d640c4809f0132028c19e83370c8e3a841d5830f1a3a187c8ce95518056035c368435983b229c453683cf04ae062404f833d066e0eac188830f1a3a46741ac8d192aa211828a6d549229955667328e1302223b0aaabd1a3032d55460389238aa930fe415b53cd82f24f329a2c3f52689551e2948782aa8b05344d9554187e64602a85d19d07560cdaa79d41d1136086c03d8570a61f45fc8b9812f261d528e09794a282f705ec2b853c98ba24f22a77c5d122c953362f783f7069d532eaa08cc8a98b0eec3c154bb8eaa1e7aa51c0bf0329370e1dc8dc2a93f051c19e5469879e35f419b540f876e4e729bac6eb1d254d1637586e926cd4b06a568198a57301dc75d52b7a13203cc8d3527382163aea8f7c6870eed0c1e8a880f1268a165c0d242b7856e0c3418387a707a206dc5e0c3ed031a05a468f83b105ae26ca183c2b717820c1a8acc3b907b635d6a568af09ae74b045784d3d8bc645625e0c1b707e20c341e8818d02d2347c1d889b3016e535a509d4f3175d196e1f883d1061a06340b48d1f0bde46ec1d8836d0cfa09c4a4f88ab0f16465ca274307856e0c34a858c7f07e235941dc83db1a0a5264aa48401079e21541d89151105e0984aa342b7856e49cc3d3830707a22f0432d8d3d29320ee41fa91bb076209846b9885708020f6495b8a13183651a406487fb10560a0c0e58337027a050ca0693509ae7468c1be946897830ee45e0837d29992f061dc87fb234620ac42b840107260f6465e8c1b0d7a35ca32dc3b92976175432d86c30d9235d45e04f0783be0cf26bac30f06220eb41d581c90bde465c31886eb041a3dcc9f7866f013e458a32dc5d5075a52ec32d8bc1a56e4ae2183c40310ae468c42a87a707a20fd4a4c91bb07723c1ca028d75178236340db830723de34f41d8833728d2098413981df07b24bdc3e782d72aa147be2f7919707a20fd48dd83ab0622520432d86c323dd196e18783ab07a21e546dc832f26e90c1e2f791971b1a100c42b91a30772501442a83d107ea46eca518d3d07620cec19b946904c209d4386872b1aa207bc1ec944f281e4154016804d008e1f3c32d86eb082a18ec7308e0b03820c1c18490610182001434f93e2a9470f441fa83ab0622520497a86e90c62513c3648794a9030fd437582e5272f19f47b94bc18f4e100c42b91a3077250146ba83d105fe4e5ca408bc09aeb468c78383b915e220a41e8954518661cb40648d74a903100c42b91a30772501478383d107ea52648dd93970f121b0c3649481067950160978147280952061878311075652640ef8241036e4fbe1fa85ef232e18c4a0686eb05d94e5e78383b907a20fd4a4c91bb0f2a1cb49cb83b104e60b2c9f78337025e50160cc81950b8a032461c53efa932077c0db92f78bde4ddc4d9919725ed4e5e1e8879529320eac187832f1b7206dc9bac3d107ea46ec2f79197289e1bac1068f7305da19bca06809f04b549ce15b87a704da0f3c9f79273297635248ce93971a3a072418886cf0d8a1e24365863129c2009406e527387720fd4a7387a7079e100c6c58857036e46048dd91a306222bc49ba92731a92347436786c50d9652029bac5ef079e0fd48dd94e70e5a051c2e994e1067a465ca0681e726ea48229f7c3f529ce1e9c1e782ef297652648c091bb24e61cb40a385d329c20cf404b8794a4e70ee4201885723462bc442c87bf10b6208c13693ef17c2293c93986890b8a066c0cc80bf025e51f4a0281b6a8fb0f3ca3e54058396079419793a5047e50340888ed70a563b329f7c26d079e46cc367870d065e36e415880bf033617145f38a5d0d12513c3b886eb0e7a4fba15bd405056d51a660d8d3719813c1e2ea85d32a890ade3d392810772100442b91a310520adca6585d529450adea3492810772100442c87bf10b6470c42b91a310aa1e9c15b837d183634dca1882631982164478342b78f4e0bec6c681b70bde0fdc1a782b7183634dc1318f071981528e1e88bfd019234dc0ca8c77025e1cb46bac795067a1abc6ba42b787a20ada783d5590f9d0d3ea518f071ee50ade80282b704ae09543408189030e0cf47b2870d06a21dc215bd0051b1636340ef834f1cc2036c92a80b31d760ec415b94ee869f) (q (ReplayFast.packedGroup 6 0x1a3c6a34359808a0f3c3ef911d036e087415b8a2d0cb60fdc2f7834f18d21b3c2ea818d1452076419b9469061e02fc06b80d900564bdc04c80e70dca096c08a868106b11f7e0228789223a0adc66c80cb043a01143968cdf0b8a07641e787df066e04bc0a18ea7246a1fec17787dd1d3e31a23efc0cb223a0adc10e830d1a3a32c41778c6907be450c578838d01ea1b9408a87df0589450e3fd87dd1d3f03d408a4e91a2860462473c3b92a7d23964728fcb276e3852472d14d046208dc7d848658ee214a43ba421d843a447474888e5061a06dc0c68d1f23022192472d11d043a0adc7488bd32312447415b804529ce09b45148a2d079e06dc47294e1281a4d449bb833d1d3e0a7414d80bd0b4a1e52472c045031a460488e826d196228b4386872d0e560cc41978cdf06fe1a242e293450bde1e7ca3e873d017e1dc447288e711da21048d187dd033604541c492bca313447417e821c9d2306dc1f982fc9c2f01b403882e2942705b49f2421da23a0adc5148a2d043a385ca73826d1426087470b911d04da01141e7949923020cbc9c94a13a9c206dca068a1305c5385e10e911d1d211cd61d5832f0555087670b911d056e2f4c634821d0e6a55d46584e17a23a385a8bfc1d9079e34741558d0d066e09c4392872b0312095412f8673085a48828a6cdf3045637fa88ec7a300893a9e06581969d230fcc0db4e87878e2bc2022c04507d6385e1fb81b69bc70cdc6c7cc2b0ffe24049f04c2b825e27661e3917e92eb05ac2b84809a4523dca0cfc7dd0225011602287a6822703cc08b410f8d5e4712022c19f021e011417889d8808b067c0228d8f042a06c417881c5021e461c404948f23b2186c4cc8975017e48248258c2b01e6044a6c7c10f033e0bc40d88de3008a09b46c792d125ea007c0388e17268a412c5d74d8f833e0f3c17894e7008a0714136810f0c461bac7438d19236e1abc6c78689238d284e0c6826d2902461c9d4929d14253a1e30f8615079e532a6d2c46d1c5d01160cf82f1008a067c17881b1033e473c13682e31b4a043c37486eb04da0b8c03a8d8b00da007c8e78de31c2e412c43593669c2f003c00c83cf03ce0aac15486cd01b9378e58e8bc707c20f1c84c95191005369613683cf020e476491680250552079c9a24d8f878e54626c5c30d06d12776037918891b30f1c98747e1817e236219ac3c70b96547210dc9010f0d067e3f09549033e086c10e8d8b042206dc1e7830d031a545c45581d92a9228a4516833502d2097c4ee836c9b17067c0db94cd043508766c5821d036e21964328077142701ec4d94865861a087c33e8d8e843b31a45e9821d282a19cc07a8a12843755240cf821b19621cd66d281b684371f8410d81d904aa0cd60ec810f079e062419a8336843755240cf8c690fc25524aba8bd2833f1f8408789d9033e1f8408781b1079e362c10d830d0e6a0db4432867d043e01dc6f18695079e55c26f1d1f31427378c5098eba90cb0c343aa8864975f30ac6854735861a0f3c03d818302c6087c19b862303ca48acab7421b83ea0874a0e821b282a19cc03d8baf178e1cd474894dd069a3b2a5d7d1f3175d362e88e8071061a45326bcc73106712ebe6f194dd142708e4762419f8fc2067c022c1d904aa011412b49dd8dfe191c31849d983b20f3c1e3833511560cdc386812f22e6472c8bf43358b960f1c1d58d1d233a1abca8f4045808a07641e780990146062419b833d03920eac1878d1d0c8e467434986230c3e55420cfc19f061a0da419a89dd13b20c341e7816d0306058c19b81e500560644a834335833e1f8408781b1061a0da40c3836b079e05b40c1817102c60cdc19d879710ca0cd48029061057a362a19ac1e7066a284c6bc8ea72aca03c44ba4a13845a378c15e8e16866b0cd40824865a986284a0cfc7e1021e3a1c0d8819f18ba2ebc1bf91f324e5067e0d88865033e2f1c5af80f1021648faabbd04b0d2a4bce337879e833f55dc0cf81f71bfe40147538239046601d48078fb11ea2079c1a692d32025067e1ef8b1d02163aec7538349033e3b0c401876b22ba45ca432c1b1079e21945e38b5f01e24bcc7ca923f9d4e378c1168eba9f2b3e5491f82aea5e7172c1e383e301e21abc3c288f511fe45443fe819f22fe3afe0a68d3290cb06c4abb886503ee042c7534865aaee49cc2e583c7163a0f7c0858865033e200c761915d0ed61e0a74fc3cf067a0cec0f293829d0f043c3f081b101060c6c0c381891d3e0164036807301363a1c6368c5d175e0dfc346869b20b93a1eabb8ebb1d223a9c7618e871d7e0d2408d8551196a057c08985850fde00dc9794e9f830e1f840d88e9f18ba042c8f98ebb10ca3a4274fc1870fc206c4a8595771d763a447538ec310ca2f1c113822f0eca3a7c7628ecb03ce4b4aabbc73501e22d7cabac1f706fe4012a85c1b1021501160ec83cf008a010ca854b6b81e22daaab9c6450c8e4962ab8c1e70c8e0ce2ab7c667076155b633e8077043d4f7e1e3917f0ffe4f7aab5c06d014a004408255698d0e1bd2ab3c51d0b691f8620887e0822733b48a18112aac714a469447df8fbe20d2aafc32d0761453610f867d030e0db23f0c7e105f934ce097818a91b31ff467647e185ea1e9a1acc6f50fc22362087d14d14e229b4aa48ce7079e0d6418683e52abe558c08782151013) (ReplayFast.packedGroup 6 0x4447684185876e0a120bcc6e91da90116a83817907a2086c02281b7031a0fcc15b91bb184e28b4064818516d632c433a8f0727c60eac187940d01ca338c3a389b326a24ddc0a6802b0bc245e466f85d329d615142a185af017a138407051799a6e15e428691790fe919d615b80451962309c10d83f302f21cb466f85ef0b8a34dc3fa91ff11e2039c07281af19c605348ca4185808a541c15b8c27019228b410d81b707e605e41e8818d23760bfc33a9507008a0bfc15b8bd3184e032410d81b707e605e465885ef0d120dfc82e8e61043a061439586948ceb0c3433a92bf289e4f8a24ed22d00f201b424e551f9dd639dc0888e36aa3b0cec02883388ceb0c3410b8d8b06d606a433a82e69cab39741a48e54aa33144c2da55078f4605e2a82c0c91b35540e012801701b553ae1e8872d0ba61e52a6fc18929b505262208149242953762e884eb0b5e151aa6dce01008e0cda6aec4691ab953563108694a987360461e546f8c4619d4972802aa8ab116425047f787b20fea0bcc7f7082205e2a01c64b0c8e0cf29f2c6270c3e1d629d5c511268710cc90a530f8cfa1d6216cc79705b1493e0e381c505c947ce2f5879ea3af417c7e082811cc1453617482e500ee48b2733c2371c15380619b917f03dd364e036922c82f305e43fbc2b7008a309c6c08ce682f306c40bc42d985b20daa16bc2d7249d05e63fb830d04360f9c1e481790f2e0db41b581830412118408f833a82f3086c1f383c902f21fdc6c980451c0229c4186914d04c20ebc13991d71cce47ca8ebc30d041234ec1b5818322fe4b62733ca71061a2fbc3448e6725b20dac93e84609ccf45fc323814301b6399a8a6c30d07ce0f2417282e9076208548eb4d938fee0c340bc821b07ce0f240228d9306760ce40c193e51a76493c1b693ab28de500c96e47f783621fda85fc5110ba210cc29f47f7808a42fc3fb8cc91c02366e07991a71059271630f86d28fef01148a68179268642fa0c2d4c328a905e60d8818482e705e40b9802a830b011410d87f7030a2e741f383c918820c344e290bf0d124c3c19b917f03de0044007804d291e4b641b5810724fa03cc76247f78362011460d8c41078e086c1e490bf261e535419e833b0622366c0f087f70dd21bac9c847f7808a086c1f383c9217e535462083c718364c3c6cd833d03c20cec18883ad07560b94174820d0416039c9c888870fee1b5c3564d9b973a1a241bf8d9b20ba418c619869b0e2e360c61c54d5808a310460d870d22e6532e47a94c7a2a220b25b5c30d2a9506161f3830d04120dac69d83c9138a1e5c3a6875305ca50f40f0818522fd20b61f090988fef011462083c70fee306c4e2821b07ce0f248dd81b1261e42fc1f08b6b06760cf41d5831103c20b9410686311b724264357882c96d7306c1f08b6b1881530e025804d06795236a4682e8a8ab495406d801904e65154a46c2e30cf24b42773c5d11dcd4e8e05b93a2a8fb384476081111cc551ce0a694d0a80b0fdc0be94dea79b14642da531f876e10026c2c1f51b094bdea63833ca5e7292c527802aa2ff0cdc32a833a9d970fbc9e64db5861a36d2691c2631a8d20b6a758802904f171c35c87868fc7095c12f8071244109e613c83b08513020c08b421b9d960f4410d8045280a4bdc17d92f307860324131882722fe0c0469187950d5e0a24416882b0ffa50c42c8931f07b61f8a691c26301920f0c2db85d522960384691931ea5e7501497952f7a5ee50163d18ecaa7c751cc8bf53b7a9a60a22994d3290ff54ea60fa836a9e0f050c7834ecbaa923b2a9a4c1fb03f24f8a413c3c30fea209c0ca9349050545fe1e183390676072c097917f03294d260979526a41317b40d74ecb808a3b2c904531f86020c343e783df196148fe2f0920523fe13e42cc855a9d97011491f81b1217e03c4208821b02161b9475d8ec91d8e1d7c3cb8ecaa61f04bc0a393df187148fea468c7ea3e703241e1804506720cec0e5917f2809086e10d923f25e60adc634872d19be17148f952f7856e31a2979c045056e309a91fc21b247d4af68be9172a47f011415b920999ce31a4a6d8c26a3e703d447851c58d0e1bda8c4c5ed02fa06ba10dc7a30435351e372934891bf52443fa47e58e8e14342bc81590ab5086e0d8821a860f1f9409d421b8e1a011410d918904c60c1c5c58d472a0a534c46f4307808a1c3410d826301e20f8c6c98e01078647148a8830729b2332468291c7861a35928e2c7d90229364e3868d92a3130114620804516620f8c0788b6b8e1a2daa3d7c7af01252dae8b98b6b11e9364ea6a8d92a2ff534c141514d9b02306a8a1c1f72ac1447611a900e843731fc5fe95030b960f1c35d87ff043542fea9b8b8a9c0f42fc1d84e01819231026f8ce011be208d47034d4781922cc2697c5a10a812dae2f2931e869f17bc8cb421d8cda4bca022c21d03b2447402282b7069e46cc19e8cd9025e17240658ea70ff622045b586af09812dae88e82b7008a0d3c8d98cd90b9208740ec833d025e3a9c3fd87dd019622ac1d2941129c20f3c68682b105de48cc08a8c6926a22daa3efc7470a1a196e2f18d2e869f08740ec8045079e1f7c367834f06b309b417782aa869f01143ef86cf079e44740db818d056e28a4516821d03b20fdc32d85ef069e45fc1ac83310312545c147825b289e))) (q (ReplayFast.packedGroup 6 0x3ab4329833cad3f3844116900aad3b191c3258338ad3719242265699a2a64c7ab4bc57d0b062e0239ac3cf0e695a561e8944f0f295a4e7e4900d0452384ab48c5d509c55a3e18783112acd5a361dc946cad170534b2f56898386071412d4f618bbe3d820efc1df00ad5a1e186968587e20da2b41c3e317495a06328829ea6af0c3c9ab428b8bbe0a2c0d0567f87ba1002914d22905cd59f655a8da1157959ee3978338acf3318c5788ab6acef1c9c91756758022003c0825673879e0ceab38c33d06760f3c0f75225879e4892b37c7270a8559b628b874b0add5486a9090b4acd7468c6af5669a1e6443423a8e36accf0fc43cf51dd8c9e4772b1cd639070e0df4588566587e21d34ae3566380e6011c05256618f8e068ab2fc5df0516068a8aac3dd22a9387675b879e9bf7011ca884df59822511c5694df19bf638746fa822b046e37c270ecdfb047208bc6f84df59bea08c47d94dfb9bf6387411382331be1387680e82291c3937ee7ee8fbb045a37ea702c1a9031537e6b2f8df9045608dc7024df99bf208c47dc565f9ff2390c1149046acbb194c398565b87560e8419f565983ce191c686500facb2401480782391bfd5966b2c8e15045e382ab2cc231045a4172b2bc57d0b063372b2ac30f027a04b2b29c16b0ad9395672a8e60a70701d403b8d8a8d1b46ec9c183b089031a342405651a2fa100a577c5830b0e2bbab27c37f2175593615e9092ac97188430a87309af3070c0e48d78ac9301d4036818aac8f160c5c2538787764e1ca62564583b209526bcc62f0c3a35e28d0cd0707764682b21d0911cca0a047e456418bbe0f74b1fc5f92c7b1f1c0d2563b87c651dab1ccb1306fe2d5ab1bd00d06923db29b9c3df26e550ce2ef83dd286558d619d86ff297f45fca5f5633911e17eab18c3b707762ac2984d309080558be2ed8556ac5b18b43118758ac57006c007814aa34b357c8d2931e9a87034c35e8d42abab01ec2b6549b878e468c8ae8ced293602fcaea51798e3a45e2afcc70d2bf158a69c08402ac4f05b410a836eac4b501c1d856098c8a474aaf2c6550e65575eaf295d7194d579638c9608885b5794216863083e719440f956179de61da4776436186c2585aa2ec3d928b9588e0219232a9a70044a6956218022003c0835057a32e415a216c42d004a0412b0fc3190761587624f8506ab7f095cadf82549e3b0c8c1908f1cac370324b0cc3dd256d585e09396158e0e0c629a8c3e126a1086610c836eac2707345e942c183ee0dfc1609372ab13058cac45611811608fa935d26b040d583e0658e9115e158369d19342ac1708ac71c56098e2e3282b03c30322f158161da832a9177053445d560385460beab00c3bb0f0957fe33d9056abfb1cf43b955fb84c60ef43d8478787821e1a3f1c6150ca21f8aafcc12f065557de401919906554ea640188070f6220cc18093a9057d57d61dc9184a8b70c0c1ec87f728b60d4aae7c1db2b9d35ce6b99098abe70f4c1d855f188c616bcaec55ef81725762a2ec37528b957662e884eb2bb213a2af6c2a90d4657ae32886d0a2f30efc8bc55e98ca644ba8bcd1792a4d579e06b82b0abcb008c00e8104abc71b8caf0c6830de9577e3a385790ee5577605c84b2abb7008400d810885130a240c548cd903e2332aecc4330a0d575e38e8d02abab1abc15650c987be4322ae9c7030e6557463aa9286a97b0f1ca5e55cf81b20aa2a97c3dd2a5e0ffaae6c7090a320c62ae5c3d30d9e19d48d955c9ab9232541be8c88ab930e0c1bc8cb0ab8f0c541b555c585de0824ae1c3ed239d570628d870aab7f028c34955bd862e0ec2addc02100260372adcc3b9080154b6a9688f4a52b098494a4d75877235d295ec30306ea4af2adbd5272396355a6b8cd71058556d60ed809f04bd45e609c9178ab67076c06c82acab63010c06e55af86260db2ad6c38307fd56ae3a388baab5317b49434283822a0a0c3ed55a78146062a8cfd19f080556960b494d0ab47027c0c548f388e619ac47955a188d2141aacfc6db05d956760b489b2ab371abc3868794ab33172426055978f4606daa5dc3f12975565606492b6ab271c4c38d8612ab2303d4ac7c6e509f10a0e8d18829032a0c8414153798af24de2a69c00f02114fb60b494d1022946261f791889a874fb4a698d42863b0c7414142d98412348417383ab05b152d60d0814d285234ec3cb94b4ab1b200c7aa5463a8c634eaac5c26307b60afc3d881f50602347aac4c3131a7534e61ed8d38ab0f0b5417d53a38a2a144c18c42db85b64e8aac2d063242e417aac1c131026a1ee290bc64d242d0b1e32882c6ab030854171557f84da46dc155957d809a55ee32581f0aaf303cc08a52fd831204b2164c2c925f955c611b905c858f011c0f842c3858e0e4c161556f8c8e1a543108732aacb192c1565561a28a33b2aa8c50702195176a2e88baaa9319242a2553fa31e45caa9bd1c9100620b2a93c3bf0b8a04e40cc51d18b9604e48e8550790ae1fda8e4c3c70b96468c8ae91c8a97b3a1c8e58d969b430f846d053e38c2a1cca8e4cced23921e129dfc16106314dde0938318a67b015499e535182b2178c1aa93bf03454af61fd919b0651477e1dd9195a57a0fea8bcd1df06553b56010801b297919d615782ab009a4d8a15bc423083a14fa142c04d00960cda10dce6d1c36) (q (ReplayFast.packedGroup 6 0x11ec6d24a3d883a214c86b4933882611a400f8017014a24ca51ac69721e924ce4298413083e10744998e371333388c2358e2e9267214c2098999126622cc2fd898d88f25cf2499c413083a468c8ae8a3519da528405f86af09ce263404589329333104c4cc808b128128d6209841d147a5cf486b49f3ae8e276249ac30d079e4f6a483c3e32e2d214ead084128c7f172c42994a08bb3470c37844138076104c15b8a5d2b6e27f22c0c523109d0ade30282b70b025d04a3086071b8916062c08a550826290ca5e893488275bbc209803b0ba227ca209c41d084628d201dc5cb080a291c2ec82b7083a22cc45b91a322ba5d148e189d919da45cca50812f017e00ec386863f0d5e218ca6e86b1120e104c38791670dc25782523c2b712c222cc51ed1a322ba33b425d94a092c3172c20245d98b96176415b841d11665d144b049f38052007c00b8025147a4bca25fc0cb097d274e051849e92c3258452142b7856e36cc61585cb2dee33b22ecc5f90bb2291a15bcdb318560f1c2e5841d056e17742fc88b3234645744ec9173227604bc3868545126926e638b945e856f02fc6d98c2b1372032c06482b69373172c35794a111fe26464478404856f36cc615877f0c3618b415b94530ba21cc43d385cb080a0f1c2e588b3116e468c8ae91c313b244ec457812f137227ccb8696e513a62644b9fc6e52361514e6d98c2b056e16842e5877f083a175c52389611165291e20f84230bf24cdc2ef8a472ca6259215bc421083a13aca29812f27be276452187ff120245cc38682b6a8a71074211945311fe223c2fd85830a82290aa29c3c7083a108c8b9913b0e1a151c5214db38c0e10746d98a389857172c3bf861b0c5a10744a089fd008a56dc457873314ba23fc2a287fd1855295627f8a54a32f17742fb4dd581461a5252ac5cf28a528f6a5e894093fb250402289fc947318043029196946f15f452a4961a34645746ea89d8925f17b4b294581925e28f42e5841f2e7e17ec2fc85810bb2177c2ed8a3712c228e40b5937eae7f24bc20e88b323464574b9f89d922e604bc3868545146e5d1428390d6946b28d429f5747a3965282ba2d1a322ba27642959172addf107421185cd2dde28d66c78540925f24bc51a85cf0c0e514a497d4bd125d5bbe20e84232ddd51862f491968b03147c2de973f0b0222cc2fc85d90bbe51840b58960a8a7108420e945309ca1abcba1c0bf06695d06292852729c95cfe8ae91a3083a45cc4ec870d025e14a42a28a36ae7b107c20e847321995cee84b85551ed95ce624b869aae6f1a8c35382e8811b04440464d2f8a2234bc9bf57358e5a4deab99c3c50d7616f43c2570d85e25c32b98c64d0f12494ab97c04922e100ee31d803aa77b15049de8542ae5b421411a905891b7125432488daae571a243438bdaae5319ec4675727808a2a6a1fec3c707f957fe0c3812c807700ecb935227845a489a906ca8f01e62c42641cc8319520de4646487590ea4832973c41f2bfd4b1697392c4ae4f12ec81a5725a73213fc9d25723a2de1822b90c071008e090c052571f8ca64592b8ec6b90fd95c6e35e86bb15f95c66336867904b13fc61968ff083db192c127829d03d95c5e0789710ae2b0f742ef8ee89a4703f46915713878a1aec3f657118bbe16f4b1f570f8bbe1fb2b86c3cb239138761f68e1c91f3215c42e91a322ba223c47c917291ef190c47b4ff3879e46047f9570b86462ee62948bb8ae1312b42745707930e26241ba8982a553093c954570585363542954c29b25515c0e2f88504ae03125c7db520d8cd64832b7fc32321bd5bf602081d6adf7418c2929054adf352b48a056f7a3465bd64598404ade715dc69a56f1a3462762b77c5cd0a7d5bb61138e02add716bc2d2853eadd3174429f48f791ee10c2b73c5bf288a065a8b2c5cd22c95b961e781d924b1517e2e585f323ea45ca7e3d45f1f8e1b42b71c68906fe1dda9bdc30d26f54f2e1dd86bb27964c7ab70c4052dbf1bccb6ed1c3116d5b6e338845eadb31b0c9a556b1ad624cdab6bc6c90e521e52b6ac3b52b595b4e2f892b4ada3176c2be85f6ad9f03f46a356cd877e06623f2c5e30fc93a9e2e48ea6aabb051caae56ad87725ab2a80c13f2a0136e613a8db8ab830c5cae056cb875e000435783a3055d493e019810c9a33493c68c4fbd87763ef23f6c5bd0fd9495e1dc9256ab7b063cade564dac9a4032b64c3c50f055b1e1e1819aad8b0e741b656ad87865ab22c0c581147215dc51b45818af6160452a52fb838a4bea92bd25703354d5e09e9356ad4b1924b5256c38ca6113ab1dc0f12c75522ea4582aeacfb59f453b54ed81e253b2b60c8b30bf15afe00c800f01b55986b3085f8a3bb13848ee4e43846e08a481e4bd984ee1ab25ebce4317ae15dc5ec4e438b0215ec5f24e25a1c63892718c3b91dd138967128e311c855af62d785a50a855aee1e18198ad730f443ca56b7a0b242343af908aad6b0e941ce8338ad6717ecb58cecf080553261e782ab29920abaa0ac07728295abe1d5830d25e95ab61e38c28ad57004c18781411c014a3606e81e5251a0a12b3bc3112ced5aa623d90d69b6b06346da56a78b7e23c2b52c04f08995a8e1dc819aa1c75a8c871846f21fd38c62368e30ad4711d423d90cea6af14649ab5415a82a4cb49654d8b82e2362ab50d06f088e) (ReplayFast.packedGroup 6 0x461ca7381912d960a1401593832b0110761f591f288270eac1d08336869f005c328924a856f005c16e82cc81c7005cb32817880772c4c5878b19070645e200fd10f1cee12ec86b4017803e104c48682b70b6e007c20985bf002e00ec1c488b32346066c05f897d08421074065943112ca1fa44a7401781c6007c209896f002e0adc69a85b68077104c00f803b056e16dc071896f0bb60d3a209c2b70b6e177c01d83dd069f005c2df861a81c717ac4f78017056e16dc00f803b083e108c2b5856d0e7a05341a780e312b60f641be85fb116222f4420885f06aa0e2c1ff40e3802e0adc2db803b07ba597a00bc2b70b6e007c20f8423002e15f42c1896f12d617ac2b6897d0306288200bc2b70b6e188c51b85df007616fc2098017025e50fc8a04017856e16dc00b8a331442038a311c2b70b6e177c01d841f084617ac2b6814d227e4544458834f0bf1186e1dc8eda8c070e1c201434f856e16fc2db401fa3ce007c2f88628804b0ee42df8ee8803f107c21185ef2ca606cc4e48f732c5a05a44d980170f4e0d3c3c7801f004a285c08486030b6e28dc4e492468c0706cc2db85bf146e465c45a87bf1166468c4e48f732c5a1cf400b87a7069e175401d86230c361a0434a8b6b2b8a268c1c187748077005c301803b1ba9180e3d080170c0518a600b834f0ba61e9a00bc01708261e8c4a4402987ca4b2a00bcdb3139218a4311861b0052007c00b862d004a24640d8895125f610b44ef82f50f4625f4078955a923310440d889c91b664aac4ef86230c5218b430d89c91b664aac21686e512323b1a955c3e705e2473a4efc7a313bd25466d989c9003e00944a88ebca2eb10447e58e150466417212fc41104bd44768ba92ab044e4472519c61b0c5a10745194a378b0628da6d9c7a3036a16dc0d8897d0bbe16fc209943f1b654c5e2df85f8a10f0a0484352f38196398a4a8c1b1020d2466979891901e62542979c0fd01ea2432955d005045641728f3c2b70b6d45f61ee931ea2df03ccb5351538f461b42871d6df0bf537561a781b693930adc6ea89c90f4d37564e48dd5056e285a848d43f1abd285e0db85050baa0d3a4e4d0911baa0adc2db86290c4616fc20987a312921bb42029443116227248a8920507960bc450b834f09b2135c8db4a17856e16dc2ee89490db6007c012897d020e03cc41684fb1ec2285c2aa85510f2e3bf26a1c3c31a85424615b85051bab3754311861b0d2641fe3cb87c0a08316fc2024dd5883e10746ea500da34e0692123c2f1048d375624d86230c36107c20e8dd509313ede1ee95b89f470eec6cb4e718b7e39c2741c577288a549a738c3b92e29277e20989de9ccb11d47114e33910222da713cecf07fd36ce4a4944913913646b3588b29a130f6c20049ef8bd6107c21189ee94d70df42014a17883e108c5358a170bd627be0b88d08869f06341a749a393de357c4d14a7181ea5a9a52ec803149f468ca24497d882625f2523c3ef1b2128b6a9389fda76a14c24a0c383080516de52e86290c46186c210862d083a291c51683b9082629c44fe89410706100c42b91a30332065457885b7017e032452784eb0d9e4e42523c7a3148d36968be946c9a5f0f249eb4d1d86060de43a3935094c315547d14a5d825e186c316841d128227f4022813914ba28ce2a28733144310742118a1b8ba61502493cd1d115514ae8fe85fa81c728cc071858314c1038e20f841d0afa29ac0a38d2f02d605c40a6897d142e0ee489f9153273900ee15b8a2d01c600ec51985d31442160c2ea8a1b002e1074012892701ba032c2fd8e7111661e2c8d18e830a563a9a52ad04109e23aba15bc2b70c46186c20f841d0c0e1a4c34a80a3093528fe17891e6856f107420f82b70c0e126215bc0e30f420adc51f4a35ae7641da4c6c5e70ad9180e2098a32848f0f9c83f40e3848e28d40718603083a11a44c68da520d128d612384690c46186c20f846b08ee038c52a8a3481c7038cad04da58c46186c7db4a47882629c2301c41f083a433423890d8848f263420e8db3048e180c5238da48c0736cc4c686030496094c123822520b64034713880d22da4aac0c396369c4f10746d9898d0c06094c83582511f92389c84882250c12074c13d95031cc9180e20e841f2912180a713cdb30d5e389c301c4690c05389e4c6841f083a52241298000848f107c4c68db31c4e40c412390769c4f107c854841f1c4e3fa46d98e331319434633293649c6741dc12990ff030e06247c78f2d262e45bc31c42d987e20b62301c6030a0d389e20f8db3131a093483b4db3802e007c23480a51319369686b846d22192666b1988fe931b11a44cc898c9a1f438c239847d08f2434251ec5eb0b6928e623584711c4d26364c68a3891ef010447b49998a0e10744cc898d147a11ac2398d0f0c0530ae23b8e32947b26644c6841f147a34443014a3d9332263420e841f28d6180a4ccc9991472180e21084230c0528e671b841f083a435c23790f29333107c20e946b1a2924ce35c803090a7177c1f096608827104c42980e3883e107451c860701c5180e30185ff0b69214e4298933147a26642098a55931a107c20e90cd08ee43d412990749333104c4c6841d08d611c486c825320d126364c6841f083a266251eca3d1266214c209841f21e611bc2368e37221a291e12990829487)))) (q (q (ReplayFast.packedGroup 6 0x7144e5899f137a26844d283db107e5a1c0d98855029a25348a88d9c93970ee4a5c89f5123606cc4e58d3d12a545d68ba94f72cc2260ca5cc3cf29715986312861d038a070c17795bea9ef07144de89a1134a25fcb438b6b029a25341ee85e329ee3eda8bac5cb279636041ee9174aca70f749e54a69aca222e250ac3b92c9e27fc1c18a69036625e41ee8d1d0bc653e450a814d1b3d593eb2783cf1af1593e4e381b312f2586c4a252d98e1a215c96c833cac7b1c340e181b312ce527ca635637828e0cdab19c3751baf0eec6eb8782ac5b215c9ce56078bbe53e2af0c5bd1b4b0eec1c18da5115d56e68fa96d0ab4316f4a625013831a404a3efc1590fbd24ae1f781c5039205f4495495787ba0f644ab558187b63502aadc5bd0bed299653289f514d216f438c94c4aa772764a98c12f22c9548e15e900aaa270ed41db89a0aa0f10ccb75506581920652809c3f72375293e2018a4f10ad26464c8885c9ecb189430e81c5038656fa7a8d06520263d447b2501386a2404c8025065a0ca404c7ba55039fa63f043b28fc8a8c30faca3054c78e32254a4f5c71913d535e60e481c3066e051c6bc54b98392070c6f1cde3067151160e281c3288951862079460a94b1aec50a4ddf838a070c72e8ddf04523962a30c1c7039251841d85011a02227fc38e8a5ea0231c6438b89f09c333f4480882291c31519e7e08e0b04524012a30c015003a008c06d82cca8a7251438c891a87d30fa41e691ba89b7136c154535b87ba0feca638854a6b30dd4201528d86ea526ca835175836624228aac30323a1280e1bb83811405385ea5e89ea88430bbc2104d9f838a0724b4249cb92a603c44e54bed93421c644e34be5a2aa100a5d7c3752c0d1e9604f81db04a9107e3969358865b08247af42ddae362aa435c8ab0850b1414283849109d505760ae96cb07ce539c13683c9075a0a144d1832d06760cdc0ec811f05ba385c94681c3083e1e5c6cf8baf22fe06340d387a30f4a05e4b93872722ea2c6c5f68be524ff177c4dcc583137145d62ed874717922f142be89b8834f16b42d8856a82bb0f9ca73826d034e05748a781e724fd05761f383c9065a069c153833d04da49e4326935b02ba45d40d8922c82bb02c4153833d0c9a1e2413686a302ba5924346535b85d225f4171527f809a514a0d3d18707ce09b41e4927923764d6c8ce82a90ca249fca3081a703ca19441f3934725561a8c3368a20a8c302342a492aa834f0f9c8c0826d233a519ca3081870ae2069aa33c3e70f2e4aac33e96ae834f0f9c1e4826d055246740f2918124fe461ca4681b52376539c51b80e706025294a5c94672e4e2b740d38b04a8cf16fca3341a786fe069aa33d5030afa519c1458159151d540e2ef8adb080a0f84b1e54b994e62a1453d8a870afa1a24b2754a587ce461c136919d24fe52340739461010606d402285dd2913045c3ee88b7262d519e344857d211d51861f383c9237609b415481e529ce46748c3927f291a28dc9ad865124f20cb4a30897d253a19f4a335483808a2bcaa33c41d2a7551861e4826d05524d6c3288a33255549fe1e4826d07ce49e419691752c920d3a8bacebd00ee4aaa196c26d07920f9c19694a52d960ec2196c3e729ce09b402589a322ea453c0f381d920960f9c1369175229e0f2419683b105ba4a3470b927f0c0e52dcb0e528d80f201fc171527f84da45d48a783c907ce0cb41d882dd0b4e49fc2d984e31c2e079c02584a1028e113293fc3e704da45d48a783c9065a0ec40c8928ca2eb1abc000918707ce09b4a3086150d9a49fc1719175287a4b42710ca391c4145d6a308645031235aa733d17528ce08d473354679be608e47e0546187ce1abc000826d0096539ca29ca331345513e318808d0cda1262a22c257223a25faa1ec019001e03723efc5790fbd50362e6843323b616bc2a053db828e45929dac3dd1d5653b29c8c45309f509d613a96d8a71b191c41c5367a86e045a9b2c7510e9618c29a2c5df29d94bee06493b728914aee1dd938c8beb15dc28685f5257614c21a7c26d05c646dc1a782a8a5e31abca7552d9825e5bc28c7d1a322ba27648c7878293fb27f40cc4a2d8b8a04e45164033806608a402f94b904090a9614a82a507614b3e33787070c61404e1a6834920253d467ba834b1ea14a661d1828f01b5492e050809b0055377603b8ddca4570cf46a894dca44b4a64a18521980f2481a046c6a30cee18c202dc05b005e02328f3c3bb2cfd3c5e47a88ff22a21ff40d28d2993b234a46764ec78bce4be275bd31d0eb1387635280b50965005e00b8e1c9bab005c9124db3802e5a5268cc0172a451a3600b868c82e7005c0b94bb3802e544a0bcc01702f128de00b940c9467005c9a24a21802e4d9a50bc017259d27be00b943c93bf005c75b49c9802e4b624d1c0171a310b7600b82dc92fb005c925496f802e520a0bac01702e925ae00b921892cb005ca27495b802e48aa4a8c0171e2d18c600b86308057005c015494fa31a187c259494987b620cca98491980e64bc2120c24128cd24360248448902f0dd43fb47e98cc2205a316c6d924a21502314c6450da5188e339824b251d186eafd88568b6f2ecc1be8bb48a4352b40cd4423802e0abc15580b10a4110861368d2107da0ec469d800100ea1abc15b82aa883f005c1f6826d061a) (q (ReplayFast.packedGroup 6 0xf544e594bd05de0a3c1508981141e292c20183d90ba2576442b91950b5e468c38689d9025e150a315c411085a1b9c312861d0c560bbc34a83ff145e52e420886e707fe28bc21682ef1312181c30e81c50c5e070c399890512371c6488d462b88221b9c315491781e617945f2462b87fe26a44918d81145d10b648b86e707fe06d44e6891703661b9c48b83ff036a248c31586250c3a18bc216862b0c4a1bb4674491788221b9c3d34407831a1b9c5178407081646ea48ac3cf2639242643f88d30de51b9e37383f7003a1b9c48483f1123d24263738407003a24241eb892307720df41fd885522a20fd47aa89168dcf1b9c00e89150816248c201885d111e1e84820893c922b46ec0c687a126691b9e00e86e71236248c17983e905ea245c4848d231229246e00e81c503920fe448d89eb03060da41be891e9237248c1c1891a8dcf0074312861d038a070c48892d90822248c1c392e923761b9c34a8da8a5d310441fa82fca5b3102c1e982fea59f0fccaf952c583ba0d6295ecd5100a21512949c5d50f294a36345808b09054a2e0f28d1886c701c40238655267d0d761b1835d0761475e08d80630f51469e3c487baa2eb0c4ca0c514380fe4d1a307c11b0c1d421ea519342a02300d4962453788f214da78bc6b9066939d6b96810c9cb317ac72c4e63a10e398a527c3b5149d28561da8a149cc30f7ca6747df87c21f7a72ec18d2a8128e62398a3893032604b834e5982e2574272ac691281539460e492ce9c4f0f947af4e1d8b9a4a2a70bc3d12e69377e12997389bb31754b6b4d9f8c865bf26bfc64724a527be1d389ee9af3133c70e4d478d8e37625f6c48d25d129960c693ee94bf06f49a44a59844a450a160c3df0581294e33e946e949f0dd4a2d4a1587b24af2503c3ad2d1d280e1d296ae93ff0ed4a2e47e38c8a1f8a4fcc5e129fd27d61e2950c85730f7c15c49f18c8a59624f1c5eb1d2609d49b249c1862a1c2a448c5150a8120de1ed858b0b1e13e441b8891071a36da4dece270bed26be1ee968293435244458494d81960cd2479c3b925190f362f294f88767172492b40cd86ea0c0cb0240278db6508200ec7a3003a0f4c80989ae803b005401180db019a23cc06683cd0f42526400e86250c3a071400a81c7004e25344d091bb07660f443c8878d1382100442d87dd2386272c4de89e305fe0bec4f896890d021a4c37a86db05da38140a595072bb127c6041938f2a49278e312861d03863d9434a91d7288927060e281c907b2347c4de8a4f134926861fb83cc929b0f341fb87a1008a544c4e080cd003a1e84064949923761e343c8804513f20e0c201922510ae17148d18a59032a576409796bc91e71e84514944313510f364d780cd88220f3200ec0cd08221e844d79013129a0f441fb80cd0c4a071400e81c31342046408a80e701ca0bec15a8505242239b473b8e5f249e23cc73a49af8f4206da4d0c94d0f421f6c8d189af13c627e4a2489a0935f292c4d785bf2d8d278e3ed91a313070efc57849819406279c1bd89e2819b3d944c0818913d603344a681c50386396472e82271cc103360e1897f1316260c0668e591ca20c8473049eb8392070c94949819eca51843d081c5038e070c4f5894d036e394472c8ddf132a26244bf898b2d4e039c809839d07a20b8c4c18981064256024f5c9eb1eca07140c189f1130e25fc4c580cd1ca927c64a68dde93d751843d081c50392347c0db49abaaaa550a1e6c1c703860f34154946087d306341f4496781e2469a4a9cf5501fa454442a8401071a351a495c3b90b920662482c1b913cd1cee1e783368e7315ec69a41b987fe27e44ff85bf0e72147c1dc892b0372278c1ec8a6b10ae2174b7c915d111e04bcb688a650a221874317873313fe118c70b94528373272c39c851f07fe27e44ff892b0b7e531c1ee81b90ed65a2c6cf41b987fe27e439c851f13fe24aca6385df07ba16fc48283b90372581c92b96f90e762f9408d80632ac524ae2df8905077206e4a7295a111ea23fc4809151111e217cb68939d13ea278c495895307ba177c0d2913f00c6046c78b473987fe0ee4808873913f227fc4f885bf2b4223fc480888f10be5b449f8939d13ea177c4f1892b12a51ce6013801502960ffc39c89ab14d91ce6808861d0c5e1ce44f583830b7e0ee452f91ab2bc2465447f896707b2223c50396d11256294a4f5c1390b063cf24f4c3b907ba177c47c8400939707140e48d1e936f0ffc53689f9135756dc52c49578e1a54c21ffc9ab07fe07240d989cb136e35944ab49cb877227fc4bc8945070654ba4dec38306fa278a4dbc5cb0c3a18bc39983b908024e1c42b9011234654ea4d5c1c507fe35e41ce8d8b0366255c0e1964f133f172c1dc840125b24e1a4a6c0c9019626ba1ffc3ff142911961dc8eaa87ff267c1ff846507ba35fc35d81b3129911962e583b90c4a187400e919507fa4f2c38686b9137a2fb44d791a1136e48446ca869322ea26aa1ffc99f0b960ee4312861d038e00740e189cb2342465492b83fd07fe1c3438c80bf0d5e1ae442b82b123460f3c4ec89f513e227ac0978d8308ca27a434991758afe1a1c22990fe9397267c2e583b907ba100c42b915d226a58f43c1499f8b960df41c3838322ea267c13d89cb13020f6c9e549cb87f2189430e81c503860becadf499fa2ea) (ReplayFast.packedGroup 6 0x16143448a3b2b4e265a7c0c8a51f0225cc4528755142236a453787a3145633a449f83b926b53e064528da914de17ac3d18a2b0eaa28441ec8ce90ba614443a8818d136616d449f8dc3149a24642568079231a0ffc85f4da9914a24fc4528da9145601144b189fa9ecb1b941f194129b5322946d48a670b961de420d8419036225cc2f1884f11ea24fc02288af13f53d6620a841b027214ca6d4c8a51b52296c72c8a11036225cc1f0893f008a27eca9691aa9b532294adb8da913f53c3e04f9589013200aa74ac55321a905d62f68175035d375e8cd80cc9b77160c4b44db7add613926d9c9b3123201e405c885d021114be20a841b0b7214ba6d4c045127d33a6452837d070628448e389fa98630e0cb594bb387764e72536c3f701c929962ee84f494a7039c27a4a0f883610642fb8a0f11620e3c4274a518b7a56e44574a1f8e1a46ca507c41b083226f41ca933293cf125487f49cf80924f3a1abc1f706ad22964528a0e92bf0d449374957895a0fa2496c6af017e28fa485c21d0d252296452890b125a229448581b32bea257a498d15d234627644ab9172921706cc20a84170d0e181c49889cf0f4225ec2c2857f12d225b472c890b143e172c1be8dd712c61c349ed8954939f279c2f289cf0f42251a525c5e7250d2916312802b08821502520c72d2365287e4f38958940b117c9038615001e112a4f6c44b1c3926c64d8897a93cf0f744d849df8cf60d024e8c449088e003c9ae49b181e6277a498d10d21e64ac486b48a593ce13fc50784150832229449887a1128e0eec2e38a04914b1e8450788a5031a279c27f8a4114a236044d8896313da287c41f8a6b13a1287e2e587790836106442a8857109e468c8ae85e113b245cc522812f0e1a459450f4963a3560e0cb2848a593ce13fc452890b12c6290625f8a0e93cf279c45281b30f4225ea51bc17d0eaa56a2516c71d145928a68d18dd0940b1ae49e249e793ce06cc51449d1940a461c4e849e7941e279c45281b312d2341cadb890112aa217c53591c712b1279e50788a5036625b44f38a29914a1f8451489628fc310cc3f0870d269a5bac35797431eb1279e4b4857913cd28c61be91a0941f06d45074a2f8e2e41f2514c415083218fa507c8a503662572452c7a1114912fe20a84192a86172425f49df882e10642f28e9503492496b5f944a914b277c50785e5036a1de420d8417083224942e588a4943f580438b86b9148128663aa857093bf17944ef4a0f8b96106c20c87790bca167c42f91e6939f0f741dd8779083610642e58db70b3d229607989cf114927ae35c94a08c7f1ae431f49e7882a106c4f1c7170b8641f4683465b8e8e0f840ac865a93bf06d44a38a31077236ea48cc5ed26fd20de33d8918871b03d41ed85dd106e3ba4202838d27e622c24e6c179002d272e42e81ae938f011457449678196259ca7649b781e606843e3933693530f7ca0049a58832106c42547ed878e1fb23f0c5d129ca45cc09788ff0fc24bfa4cfc6c307d1266e6188c072b6e30d24cac2ef1a41264e16f80b129ad071602081c493230f6c774498f8aa6153c7bc498ba90632624c4c2730179261e186967293030144abd497f84da0bb24bcc3a52379254e1ee8952880f1ae4203496b9ef23e042a78f7c92cb193435283e8802b00544f14951802a492a046c0150119252e00a9364928b0054a274423802a108a071c01501c524f600a9728802f005400b4923802a36ca488c01520ad241600a92e682e700540b948f9802a2eca467c01514a505e600a817890bb005451b47d7802a277a3dec01514c918c600a948682eb00540ba4625802a25aa30ec01512c9183e00a88ce87ff00544a843e9802a18c2015c015005507163eb8643269d070e03392b2803b129c4fc4015802a071400e81c3223a0894312861d0d290726294803d0c1d071e2f39210803b007400a8f64837316f42c385dd0f7a22ba00ec1c71312007447c899b038a07240dc890507b2347c4c341b9838e262400e83ff132a06e44bf41c783860054a3083cb038e0aac35788f907d2266cba1885c91f323e400ec01d122123e64a5892313120f744cd83ff132a177c2e5890512fe1afc4c583bb270e100478796f90e1a23e44c9812f29de263a491c99b002a071c0e1946110ba0f2c05f82ab0d5e0cd2482c3bb002a070c200949b10ad217600a81c703864a0ca3042eb85d6217482682291c91217611b822b1c111b9eaa6883e8c5f1aec205462b880210b642e888f2081102e2de9072880f171c95d41b9a886244200ac0150dce10b43158945080e17c4a4c840b05de266c51781c907ea4b340dc83810b7e2644201440ba886271a203c0150dce10b417889c707f218ac4a2840722de25e200ac62f0c5610b448290130816005417789a900471774b8940158c5e2414809840b124618ac0c6842d07ea17c400a81c900464b3494c82ff13ce0a84a5e95b712c2286450f88b30ba257648d1915d0b5e54fc4ec491f8bbe5c4a482c62b0be24cd2317c3bb0c560fe42f8842d0dce07240e181b70c5e0bfcaa5901307aa267c1c983d9123e2694a5292fa8c5f10b4177862b0be20fe40db83f32932189430e81c50c5e07246ea8d1f07f22604201885d111e2582315c42d0dce189430e862f039210443159499145224f4536804507ea0eec50b81b7136e))) (q (q (ReplayFast.packedGroup 6 0x5c4c5fd493fae262cba49bc8af1899242680e821d0d2a191432386490c96407c81090151f661ae438c871711ed15662f286e501fa3d544b8936e8833156454281b3083123a6009851c914b0f3cb7282fd2915130e1e781d9061a378a20cc4190bba2c1220cc4c3160a156420c489984da571469086db01ce4dba441d13b23ea4fc2261c559150a06342df84c30f462b9c1dc8405117a217c5358adb11062ab44c88abd230e250456648838ab22a1498f840307b60e1c1c18abd15322dac56644c38b7e1564542818d160e22645568883080a2b3445988b7117a1fb48d1915d2386217c35789d919da45cc09780bf0e1a5b9454c88a515ce20fc69684c31579229651f973f15792266b898b06910716fc20288b322ba45cc38691a319da02fc4ec812f0fda1abc1e3971d15f217c4adb95f115fd15662ac87a1256a1e8c2acc5e5160e220c2ac8b049117215c8f34559836a2b9c1ee95150ab20f741e3827b126e06940d180f701f61d34a84488391062c1a3a6d1a322ba1d32441c5bd0ab209ec49b87f7157a10143f688b111661abc8a891a322ba33b405f8a3f15ce590489f80fb01521d323fbc3e301fa5c422acc7f715ce156473887a116091fde3d18559955a2c1c2ac8ae70f8b172cb294559955a2c1c01185588e9b043c1e385cb13b2066c6cb811b006e4daa0f5c1eb20a64af22acc1b51609130e8c38ada883736446a2415d85e2057220cc1b31509105e21b944a882b10eca25410f821e039c20b410f8986043c20d857d0f8a28941dc84150b7e26cc0b48a0b0fee101220bc10f082e106490944c3882a0fdc08784170832130a27ec67b0e99106e20a83f70f8a043c2df8417083215642fb88b1083613f451284c38986039220dc55908351fde767939c88370ee408785bf0836106444193328ab3177408744c381ce484a216c5bf23ed10563fb810f082a10b42be896c885b10543fb87c512ba043c21684c31b7510b6216810e882b1fdc08785bf083610642ac896d082a25ec3bc888a8ab31fdc3e2895d0772043c2df841b082e10642ed8d352666283c45888bd072a47fc42f85592c5e053439e834d12b20fc496595ad12a9105608785bf082a465c3fb87c512ba22f442f84c394d639644ac44158fee1f144ae810f0b7e105420d8969098625541e885fb116622f48d1889510be45042968a6b025e1c349eb89588f8b1f143fb81b10f4625ea445c5dd26651f163bc810f0b7e17743e24883872a3b6a3fbc883033a1fdc3bc83951362251a3fbc10f0bbe1fda441c19d114a565a3fbc5bf0f8b2694b6047938ca6111a3a6d21108ce14be03c89b28987043ca9381390ff2225c297410f914a130c52d810f14ce106c2bc893f008a28b44fd4533862a05e2261c8a51b5229bc29988a51b5229bc261874d14220f64452810f14ce1d1c25f89730f8a1e4c42a47c587721fda3c9c8a5021e299c2f0841b082e106490291ff0aba053452989b28e9b22946d48a6f09860ee43c9897307ba51b442a91510e991e4e452810f14ce178420b841902d226cc0738403110613d23a6d099127d13f62f0841b082e106490291ff0ab205344d9855701ce1cf47f784fc898722941c1837d13f6385c50844bf877253ea1e6c3f10e9a1e7a087c8a51b5229bc2f583cd0f4628ac67483b9021e3dcc749897322d2276a198c1f70475043e4528da914de043c38683310e521cac25f4331821e130c19888a51b5229bc3d18a2b077233a41e6817907d2276c33b88e910aa45447aa897512e5130e38688a51b5229bc3918725097f296c4fd85c51eb222643ff9526821f1b6c4528da914de1e8c51583b919d20f343c984bf021e145c51d870b13f60c5450887c514b6222c3fb44bf914a1e4c36d8da914de1e8c51584bf114a105420c86af0d961b244e18a4d0b92034c48484c2821f22943c986db1b5229bc3d18a2b077233a40bc89db11d212fc087885a9477145c9ee488b90b6470c4528da914de174c44587948f271b6c4528da914de1e8c515841708320f4c4e1879312e645f442a92050bca13ca3c9c8a5079a1e4c52d816b2b511e4e4528da914de0f444fd839f0f8a50145084331914a36a453787a314560ee467485eb0d461ba44ed88e910aa215c8a888951eaa25cc0c68331097e1e4c1e8945913f6144452d85c50e3a3d6225fc8a52526293425f893e866322946d48a6f0f4628ac37489db077233a4474885522a23d544b9818d10ae225435586170c4e1e741e685eb082a106c386878b0f1a0ec4a2c851114b61cdc89785c506622844a66852d0b0a05ac0c58a3b1ea2028c0d643cd879a22946d48a6f077214ce3d18a2a879b14cc0a688a50eaa28446d48a6f0f4628ac6748d4107b20f326a0c16b12e514ce3cb85328f8b17141df83030e3a0de409c87c51eb1265e181837922f114ce4528f8114b617143aa8a111b5229bc3d18a2b077233a41ec85330b4a17545268a6b24ae350442b80bf1386468ca93819913f604bc4cb82710d8a1ab24cbc3d30ea2252c30e86cb03ce4962299c8a51b5229bc3d18a2b19d23e0452d875514221d4439e853312960f644528a6b10ae468ca9389fb12461b2436589968a670f644528da914de29ac42b91a32a4e27ec1e885330e1a1e5436286c3132f270c6a08a4c8a67171445284150836215c42c88950f7e14cc2968771025e) (ReplayFast.packedGroup 6 0x22f48d1885f2892100c5358c1907060e1c6058b6b173525d649f8711036e16fc136840b07a610641fa818d076225d436791b32dee1c0c2df826d2d46450405f812f236e0ac41778655065e4cf439b8a0b285d25d62df8405116622f48d1885f2a86100c1c1837d193636d465d493f88322ab4388840b07a616fc5118419080a22c445988b722a2468c8cc887f0fba24fc66b86cf236625d45b480f3213220b4abc81131ec20e2406080c7000a066408d8b0692eb09b41fa818d076225d405f80d701b2045447c94d092eb0c04386826d236e0ac417781cb065e2f446498385077e0ca249fc5dd0b7e032c57889831d4e51447b384a7071e324c357884f29d6148c66e48a98caa0ac2388c711083222a4a21897a91531c4420c840b16a222a449f897496a316fc1dc86cf071a101445988bd2346217cb518199080602fc0978383070e31345d68b4183b251a258dc433141754ac9a1493f9aea26acad2893e9153282c7388d7516f521be00287ae8f731a249d0959b0ee11c462df8c670832177407a86e5080a22c445b882f240a1f748e182c309f6045408b95e30dea08c402f847508ae21bc305450f82661ee430987110a1e1d044544b0782be2c16934800c95ff39c45974af98dca496a573c1290a392af636586c507d12296372936e8e0f4b74383930e88172af420588a5036a3392452c4190816229461f80c915ce58645c44ae783662af620588a508323414a218c3e914b22940da840b19ca102c20c8abd2bea2e2255ec1b311492a1634387ae94df0efc0cd4967a3fa550a452c40b1a0a10644528967079616fc54283e704da0bc40ae8ca5077e29bc5c485df0bf222cc45b91a32386066cb669527017e04bc6808a3f0552523c35786cd054a1bdcae986871b0633ca542c40b1a0a10642df8c7d14de22245c44a6f8362259e2058d0519ca259c5378e71171129be0c685bf077217742028ee9117a0f6442f8cc70806461c1c18ca492cf102c682840b083233941c68c7c914b102c682841919f622945378b8912ce31f40ae8ca50196260c3fd87dd2af1259e2ef896694df10642058cfb036222966828ce50b765bdcaa1440b881606d44524a258c324c0a4e1d43d245926ee357952a93233a1433a495988821512452c40b114a10640d9899113763604542826d12c6270c1ee895916a20c341e78d3f0842215c3018b1a9387258c2e583bb270e4aec200870d0e2e1abc42a885710b645448d1915d104633b44ec80bf025e42645a88b811b2a0f3cb728b73157a0ac4b1c8b1b0d0e072cb0849bb93860f74537499183662da407985e51322324c4d2d1ab0e3223d447e94e522a21f7409781a10226053490549919b023094a5e8cd713220f8465780f32ac202fc2e7826d079e245418685b31a7e10843ed88d317a2044c9d0808b0d5e2694667499181e6558405f85e5297a335c6c08c25213234ac40191a322ba27648b994a1226a46ac097870d0d5e337464996e5281a2f440458cce92e31bd4a9e8770914b102c4b883bb083206cc505840110ae468c8ae85cb1b025a8c0cc9173017e04bc38c8991189a22945fd4991877606cc505840110ae45748b987192346172c0cc812f2d4602fc4c888a50dce2cba4c8c6e716a122968ae94a10d5e45cc38688a492e3106463383c712e2309406488b90d764fd24b8cc67081606cc5b48971128e324a4b8c40b083206cc5b483c70b96319c1e783e31eaa1b94b6792b7100e41cc13080bf23861abc8d882b103b22f42205c7a707f2102a49fc3db13210d4e51283528817102c3d38419127e530c0228ca30e320f9c1e5826d05e24724a5e91ab2b6e53944698cf911fe33fc09787fd19da02fc51f82a9291e1abc36682a52ba6360c8e28cf0927f25c420c81b1127e177c6c08b2e927f16f449f85f911660f1ca2091a322ba1e0c44188af137627643868c0b025e34bc60c83e110a6053c0aa8a5b2e212b6ea0485b492e30f2c17891c912e12b363da88a6955b510c61249db880a1f1e3e3882c93ab0bbc99e4969a3465212205c9db0f4e06c420c840b008a31ec6518b87128f46ac4008f54926f1a241c287768817106420589470bba24fa205c419079624dc20c8aad2ac202fc1e385bd1682177420286e50816220c45886af170248144b4493793aa16f42ef89070bf222cc8ae9479126d2af68b9913523561c345c0937b16a127561e385bd0bbe241c44185f913aa316c45983e110a6468c8ae971102aa053c8d58a5a955b03cca4948898bbe22249a249db88322ab40d889db297a33e24edc9db120e270a556d4bd19ad2a6627f934c950b0eec8c28b2e94df0eec200885510ae45448ae8d9714dd25661ee895894df42645bd4a678f52203252fc3cf22ed23a6474844c821f043c8eb4a5b821e34a23d7c10f0f5d293608795929457043cac14a25821e297a006c10f00191ee608787b88f53043c3d448a7821e229a508c10f25b5184e0878612941f043c8b347b5821e1ed23d6c10f0f59282e1ee83db168127ee343877493b752f463849c3a97a2dea3c3c5c30e421e1a4d8c4990cf645ea4d2c4ff09d126461ec8c5a92f70e345fd497598e20e36372838c92e70c0c9b9497191662582317c3c50c5d25b605f95d892d3576425284f892bb49e475b495987b22d724aad1c911650b6610482d901ce52d24a3c5df120e)) (q (ReplayFast.packedGroup 6 0x27862ea892289eb1c5c9c344bd9a8e252a0c9d013032616fc27a8ac5077e24bc5728511080a22c44599151240a468c43f915d2d9a066c09780bf27562b8c25391ab15d60f4c2e9854328ae109421d84bd0d5e299453e8da904da46dc15882ef26c524beb7b952689eb17c40db901313c2144427a85d3208222cc8d19141025e515c0b5892f0912062a27aca1d13c214440c985bf2026101445888b3240a468c8a08a6d025e039c9d5892f08a213d464b8afc89eb177425384f4992f465438c9633146e2b5a50ec5f1036e064c4f085bf0bba17e445e885f14d628dc56149e18326278450e9041116622f48d1885f2a4e3bfa50ec1930bba27842f6816b208222c445988bd240a468c42f95271cfe29b4073918693c30bdc0c98acb0bba17b40b593f1116222f4902885f14d62b0c53680e70bba461a0c9d01313c2064c50e8c970b7e101445888b322a2468c4c196cd025e4eac5b2882d1cb232aa64bd013143a14440c989e1031a17b42df84051166468c8ae89832d9a04bc9d5892f08a246ac66d85d30b6a129490980e714d928760c989e1143a17742df8405116222cc8a892052346549c8bb80f3105a3d847538cac943b064c4f0901308d217b42ee85bf077e101445888b3116e48148d1919922ba1f74b6695271f4a066c09a8131143a02fc06091ab02d633841e991b30d9e1c3453680e7230e32b418183790652072c6bb82252505064e4f090130bba16fc2fc88b11166454490291a30326499c64b85d324be14440c685ed0b6a12945324d6981ce466c48c4a658a2229b40738a64832727842df85dd0bf222c490291511922497c53680e70bda27842df85dd0bf222c49028193190205f48c3419393c2475c64b85bf0bba17e445888b3234621fc2c08c8f14da039c8d9870d0b0622d43df88b70fba225490289e5202611a4b719299032635a42cc850b14cb2994228892e8327064c08a52998336066406080c702664a0e4378116a4cf46547438c8ea4bf2d24079882d03423204753c14d0bd6461a2c0c5bf0bba2bc406584a71d4e0e3c2c08f6693c317c44f081b6a49705e400a49e18b7e101445e885f1166468caa189e12026450409793ab128229ac51b8c8493c32784912c5bf23ef10148fac8bd10be25024f0c5bf080a22cc8d191412d4622f442f88b70fba22c490285dd0bda404c2348a6d01ce29ac0b59187018e03044f08c870b0604ccb598117070e21ba8c3c755230e52ea8f3c0a31c09475e89a8583133146f69d68094a3771d541b7519b88a229928cad0bf1b1e4eaa8c3c5710db6114427d517796ce549c5a450138be2404c0db5169a45a459e06c8c0aa23715bc2b5816f25bd4356af282aca0fb16bcb484b8197022efa809d0130a2229b44efc16b0bda499c4ef856ca0273fbc8098a6ca0af192c34950539906100a809c3d302d617b40c68d290e961d443aa8341157a15b42d185190f2a585439b8655012a48dcb1596489fdf17c43d34fb384da4b3a026c04d24653e964c196cd027233527c0cac515ca56dc5754f598876127a77fcae51db72b2c1c08a829d9f05940b78b8912b6579a75bd527158939fe5728a6b15b139960c793cc89af135c2da4de394f22a0cadb8a889817302c06b802a9b774e649e782b09b533d5455b4d97a0760d248584d9195aa109c56b4b7384e20aba04ac26d01290e061ee96d486f70dec5b98a8c86f70e041bd8ac29af7545c4a54d738c2a186430b83191f4935062ef963e920f2eac58c890717d134b673f8d2b9c82044477a4d298ae234167b9853b1365340635495dc998f1d2c3a88abd1246331ca8b4cff82fe05dc0154cc581e62d120e8c1d1198933ee92f8c970e2e324267cc58315b133ce56c8ac3241e355a678c951031533a62d1935e99cb1ab41f44cd78b062a0a663c3ab1af53316186837299770594a1a4caf8d9a1b1c1f44c0b981600aa651c5bd0b722c0a64dd57b267a127a63dc26d05de0aa2638d4f30101316e9b385fa989b1c5c2984a43a85a290c73290cc987f256c05e49cb87e6272a61ec5fb286e0462263c94f0b690a46263829128f930dea2c8d46983310fcb744c0b92b64a125fdc1f52b3d2fae752853b239d2f9628b870a971305bc5c44bd1862657ca5d6d3bb283a10725cdc75502e200a25c4c16500552e1e4ad83b097030de4afe4b7b85520ab43228efe96e70dd45474b6b877e35ca5b4c1b1050d2d7620587a3050d2d46209939306792bfe0ec919d055a1e24a084aad898e1412531c2092b8d288e27f84330935285e10b8a16850f0a1c505c7a1081525ee2c18c3692eb0ee4290493f9a8e0fa2388c37d17c90a1e388841908160a1c61e80c919c6011465183b514c60e0c201922510aa215c42d8591234620a43ee8195039e04d40989579022a2e1c07380ef01d626cc3da814d02d233141ec830313fe1f3c3a2874104ca229a18ec829076a0f6c131831d2bf50a1e67183d3008a328c1c1840310aa215c42c915123461efcaa1952719f233fc36791b31bb21c34391828718f636e40bc83ff1a922fac34487710e7a3dcca9c8b86850f011465183830806215c8d1954319f246cc38683db0706100c42d91c30fba215c8cc8855105e0ed407a86e5227a3a7c3798117058a1a24343803927f9073e35b81cf050d1c463888419127e25d44bd944315fd25ee2df84051166) (ReplayFast.packedGroup 6 0x475602791758be2141a77fc3ab04e20db43a783e89383145c4e04e9bae06013a111c2230ad936ee12f82550d1e48826b5c36f06da0c4c1078c0a96a307645a84d0d8bd6102417a83cb04be09746b581dd11c612f410981a7267d1e9644d935c81bb50f417a936b0c420374337866d0839037620482f5079656d412f8d6b2462037414980212c3d16aeb0b8ed089af02649ad435dab66035c5c4818b0b5658ac0ec8d6b2c8a343444d938d0ae1013e0c9840905ea0f2c1ae804f09ae036406b80a317121e946dd845b041e02026ddc7a50146035c06c8b890316302c0918d648f4b028c06b80d91712062c2d5845b2a6658ac24d8d910f2e07648ee8d470c1e34322d5c0d9181647b412a82931d35135e1ae819305ea028ca3e404f86ba028c1ae819305ea17c4a3e80bf009e16fc20288b32346065c097818b0ac2159c0b8889b0f4a1e8c7f3404f893612840278691089d05de0bb917486bb064c17a835d09ae16ac0218099030e302c28c935f25b916ae1e5935f013e02640c3818918161464a0c856d075616842d58dbb09c9135ea3e80bf01b2035c2df8b89080a062c459812f2aad0d769b2835d09ae061c50c44d786ba02641ae93650326102417a83cb09ae010cad89231004209bc0c38189076215c48f6961503b22d44a7a89f110720cf226bd36506ba135c0c387510ae1135e0c982f5291e4d941ae84090796488426b8187031247548d387e324723bfc96ec5eb0ad9475615682af03b207741d5895b1dfe04b226bc1db25b24754156435da6ca064c20482f5079651f41ae943d09ae05c49a785710d5e0a9c14b800125ba095226bc40905ea0f2c9b5936f0ce6135c12f536f8c42097412a866f03b20adc149857126ee0ec29b5d22120ad0d769a685eb0f2e19e42b881a70dda01ec138835d11c54d960c982f51d4a4d749afd09b00e64b7c20e535da0ae19c412e535b831245d460549c18e9e27028a9c7e30d46454a82bc25d20ae09529a7c2f5079605c40c5804b25c648d401081d902954d3612e82550c9640229a4c62d0a854d1e28c895b1fe53f9e2eb80dd24623f9a9a2c5eb11c6226caea404d947e0134155533f9dfe15d2999c61703e14c9e01080132bb605d2987d69f20b14c0e84590691d82402c70880650a6d4bfe08692ff1c3608a480c52ff84665bb279ad2ff0a4a149c0c48f34a5ff437c0c485291e514bee2d88efea5d30124b6152e7a5ce08d4113903ca5cf42cc1159018a5b74e242b552d983b6095a967c2f104da0f2c9d98a3ea59b042c95ec1b10325135e153923a85230aa4156829109ad10f6027843d1e854ad62d085ab09d54ace30a9326a53316c47f9528384da31ec1a7928503b656f4015526787ce09b41e58a3f23225cdc368525fa492331274dc18f1d353d0e7a182aca4730764a08919ca3db226c91c85709aaf47b4b1d8b19161e355c58f51ed97562ec46ab8ba0a33710440c95191855e194415451879d7232ba8bbc26d020e48b400882a9055e4ec432886d10d46508a7f9d5cd07613bfe28b95cd2a2e0fa250ec17712b60d72144c47d08ee388a0c9c289032617c43c5c41f0f4d0a261448ff315ca1e2c0c985f10f4e160c2fd88b50f7e06dc50e85eb04da06348e38a6d1dfe2b4ca6482ef05aa2a44749868906fe4fea809c5ed02d6272a7f9c78b0be21e9c0c98a1d0b7e0fd4a73826d079e17c40db949914da3bfc073885d299207941778d77017e04543ee91ec94cb042c605434d8ede0d343bb49a19342101220fc5d3083d297e07980f516711e2e2f881b72932064c3d38a6d0f1646cc39584bd14c91e2e2f881930f1617c40c981b714da52643d38a6513be1d2c3a885a314be2af413889229f4b0f3c8c84eff8bd61b143658a3312963a4a6ccc5a31b3105fe0bf817718153a9e0a393aa9cff33a4a1a85710ade399422d8459181632bc06c84372a5537561ec83db156934a62588564851317c40db8d2907e6064c13683cf02d64d5c2f689cb03ca0a2406c949924f20ac4657875107e603941368193079e05ac9ab85ed1396079415482d51ee534a62f88193051206dc536949914ca1d2c3a88caf0f4e1e5c6a389e094cb0fdc0b58d2914ca1e9a144c5f1036e05ac0c993570bda0a242888147250e15b433d8dd507e6272c072801119e20d026eac2890be2064c0db816b0bda4a1c288856d0cf61e2c1a08a6c9b2319ec33784a0851317c42828289032617c40db816b26ae17b44e5814307e603941e7949904da49e43d38a5f198f02840c54a5f82d6277c69485a30b5e1e5c3a88abd0d5a248a144c5f103260a243c5c1b702d64d5c2f69499079e1e9c1fb8a6d14ca1d2c3a88abd29a648cc52f878b0e56331c6ea832f28d1297ea6983cf2d72168c2b6845b246e256caaf8a5e94cb05ac1e78f7319d215c4a99867725863fcc53296b8851317c40db816b0512064c5778f970bf622f48e394cd10be39fcb508d971b22435a0a0c141268512f63cb84bc9b531cbc60c45938a2215ac03e9286851317c414481b6871b164c9f842898b7e101445b87dd071a0a240c9438d877216fc20288bd10be22cc8d19141025e5a8c05f9543032617c48e387a7071a1b3c684840107b251a430181d917450e361c6939d18ad325e338857094cb0cbc91b4a1da3661cac392924a85130fcc9ab816b01ca217407381430511)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97434781d925f6076c1498fe681bb01342f88505257a1e94576889b03260bd412f8c3f0fc6077406e82ac987f112c9ec8a4295db2bb455c855914fd1e960c982f504ba09540ee91cd03b61e9406e857102ca05bc5c4925d187d31c6b268eea974358844e1815d259d0c961928529190d1fa611787e89737061c0c480992832302a47bc4bb11ed299e2d086949323193419f45d984e252a2074c3e51d71015e07680e90f69001e5338006809f060c0c38057171101360c9804f009a08540d882f104da0f2c2ec92ab00ee48b48c8878f897a10722ecc04f0326013410a82df02ba06c41f3826d079617ac3cb96210bb24b3c06b8b890ade16c41b78ff28bb3064c027804d042a06c400487970bd60b7c36d82f104da0f2c34e81790a2e15bc0b784230d5e061ca8785bf080a176445b4215848e3af41f382f107961e3c10a8d65062a0c4c8b3834e8f1f0f2c17883e71d7a091c3ab867904da1e3c6578517291a15240b785748eaf09b4ae787568f1f0bc475e824702ba0f9c13683cb147e0aac06c80d717121d5ca46854903e2006c2ba85b11ae51d5e136869d041605e4ade8c0a809b064c027815d03620f9c178826d07962ab43c781711d721d5c4c8804d157a1d54b139176932317c4282804f03263af41e582f104da1e3c690815d0f4626445cd932324852e6e3c781930f46013c17883cb02ba09b469089910be21414abf92428aeb17ac3cb85748f1f064c02782f1155a05740d8826d07961e8c04a878f009a270c00491911cb60c623c7c1930f46013c1788aad079602542f5815d04da0f9c7f985f11d7a499c28287971d2e28f42eb928702ca4eb49ae92428eaf085c3ab404d85e209b41e5804c8d8b1e3c3628fac96e70b7c1b74aad8002523c39ac6af26e116ae38e8b84838b1e5c1cd8e7e809f07142d5804f032617c439a84c98362042c28284c9091a061c04d80a11816286e28c92dc899306c4085840908220f2c2648a19a93a53cc26cc171143113262f58505201e122c10e86950d9a192c2d284c909b203647328c0b1d9e0202483d635005113262828aad09920ab239ac1932a16013c0c985ab038a17c428285eb0e6a12340c3809b014215b428c8c0a8e6b16fc3d184110e6a4eac09f81450306302c22d935a8e6b06c42f58907080a160c459955922ba132426c80d901ae355c7328c0b17122e6c22d8c708da3144450d41c5a59a07122d2c6452ac9168622c866f0ae10a562d09296825b0eac096895a838b448c0c381890b56026c050819308220714605851928320c5c2f5856d0ade11642478797195e48ea0e2d1230326013c2d581c5052a56c41378021014248c40c3840908220f2c2f587a3076216942b8937f0eaa1d44b0a843d093227c434a45a5891e39d4153907f24750a560c3809b014216942048411079617ac3d182950ad9169604d80a10b5e14648ba4295a91e11642478e75065e48ec9d882a5052a194494586d1096202f2197d2c316e5071689185ab009e064c0d880a1013606242df87a3038a302c9d59357120e2e8436c85830e3a444a0e2c04f032617ac8918187031216ac04d80a10812104423483cb0b4a56c4918802104de02d41d881c5091e08742b886950eaa27c4b0a41c58bd6152c3e092430eaa4cb4b0a908306360cbc39a8583021a469c0e2835b204e3ca47c290a10fd243622d2c4112106160c0c38189013602840d885eb0f46241c9bf9287091e12243a5924328ae169486a935722eb30fc4a850d59d0a4352891c193082216ac027912320b24c3c9a2949d210a126c324927ca2a717aca5d512383261044a3e85ab009e416484187650eda4214891949d28e249f424d84352879448e8a9869520961164337912321fa13c477a51538c8e192498146998942126c324904a887b4e9421e931b246916ae0c9950b22ea064c027869b0f4617ac34c81b12336061c8a98e752cc615b42b8937f0a2e1d443cb85bf080a22cc8ae923b0d5e528492f8caf234e16aa34cc5f10a0e064c8cd804f0362454c34c9058a2a716fc8a9858721051a669879345210a19cc34c864b021a08cc7084ba1974222245875345847238428a9cba711122c52027c1932a16013a3abc75706dd36ee0ec841323390a4613780bc809f0a4402785eb0146061c943909b26fd35ae17a83cb08b215a420e915316e72dcc376406f80de01cc9bf42918326102417a8dbb1ad6013c6dd81930be2144420482f507964d94a3e948f0a0e42fc2199343118e545c14883ff08b21a3c24f4291a91e51f42f59345052209740ec848b1afe15aa9b2c2f501b2035c5c4818b0c4a4d6c22d87a4a6b717ac9bf4dbb809e396402781930be24d6c6dd840905ea0f2c282947d24621e8c149c5110bd64d1412e82550d22076414983b12ba64d749bf92872562501c2a2535d8a22060c1b08545256215aa9adc19305ea17c428480dd28f9097e17a800f03b64dac12f933f8ce6095274dc21d20ad013e74d804f267e135e0b8809f09ad4cfe0278e9b23ab064c8c9c40905ea35ae2f594bb0eaa464c0bf8d6aa327076cad997192585013e02780a323a9013e74d804f032610248ea933f031604bc3d1819303620bd41e585f10b7e101445888b322a2468c9ad955923260d729adc5bf033227641c490992c8d36ee17a800f03b636ea99fc2f502de05946dd81db1815) (q (ReplayFast.packedGroup 6 0x11e471c4e9787a61b2c9624e7fa43239fa5e8c26d07da2f42710ce251a1e388273fc6771d4a0b9a733c4a30ce2126a72dc719070a418a4c8cf4307562642341c6830d0e115a52dc11b14b5378e38c838323bd2f661e78bd89b0b16f4b004d7d87e21e7c6c2837291b30c340e883cf11b135ee56b80c9182935ce61a943115f935ae139802a9ad3357c60f4c7182e6272a5d5c3d31ad10cfe1fb818d07a60c340e89517067e31c43968baa9a1b174c35787891a1a4f0a6b4c30d2a2e31c26abc3cf1b6934861c48af09a1b10942a34cf39b423042651c3eb05e60b62643c28d082531c618683f118e123668ae91a311b107460ec83cf1b6a09bc1f8830d031a545c0f381e50fae05cc7b981d1136531c6455861d0ea608447af4c3f84e628621d0c3ab07420cea5ecc1d918f522661778898974308241764b9b8d5e53ac6564b879abe2a925bdc21725552dce6b489b295db0f641ee8b5a94c74574b9943938d7a0e4a4b7c50b109d0ede1db83b515410e4e1db91a5072625ba52cc37d2d652876104825a94330fb490149f18d7e2a224f3c0d314e918be372862e93335b742f949959cca00aa4b7cd5f01a64eda4b4c9992e650f161e28882928b4224a918ec08cf319e4a6048e38d721af45994223844615aa3f1c5dd1a8912fe1f084be8f4b00fc7fa44d78bb6135a199c3332abd1e3e1f68a628e6b05144ac43638912279a121c24306c51a8e0148b5c8beb09b44ca45d99aa6450a196c3ed0659175e1db958a8aeb0ad452c44d78b7217d2268c4111ccd1326351894488c70f74a7c443d87b60f7459e4409a9661e521b0c5bf077226f21aec33f0d5e35f21a7c3db263d08565388c22832712c45ec412da8061a52026c3bf24c500a60c98029025a05c40268215034f17aca5d875516e50136026819300520bc409685bf02e205740d883e7079617ac3d194bb0eaa35942ee9429062a17e45d0834f116602fc8d18ced034d09165c480790ad904b60c987a3005206c41f382f104da04b410a9621048a06442d896cb23b22e248a680790ae909160c981b10012039c02685bf0bd600a40ae83e704da0f2c7f980952c2a15bc0a693ad0306118c7b08de2825b064c01482f1079604b41538094825b064c014815d0f4601340d885dd0b7e17e4459915d048a04b42f5835d01ce00247b0961529f90d760c9802902ba1e8c2f8804d036217742df85f911664574122812d0a0a17ac1788ebd24ce1e5cadd9287275a4d743e0412d809a16fc0c9802907ce0bc413683cb0be2175c09683e11a82039c75e92671d2e0cbc39a8000865f3fcc51e42a780021cd4b654213a2ba084a122ca7928362a2210fc6710ad504b66518cf315bd03763ad912a8053064c02680290bd61e8c06e8a1907d614440d883cb0be24cd4122821f223a403c0238187031201bc096928726fe02944b783b10e9612242a28655204507169ab89508053064c0d884090be24cd406e804d079617ac3d18029054e0d74197809b030e02840e2848f043a15b412f86950b6227c49a341c5809a03740c985f103624cd420485eb0f4600a4153835d065e061c26483cb223a071424c8571087a195c25e41c5809a03740c985f103624cd401487a3054e0d7420485eb065e026c88e896f0142061c264810b04be0d8460581c526ae0b1c91d4361809a03740c981b10f460a9c014911d0be2175c8418cf91ea21e5c2b2923b0d4a57aa1aec5f115de141c841432fa01e087434a89f10c8e192c8b08e18854f2a7454b927f14e50a4e79b822f1e2109162f5869b043a1a5432585a50c8a10e432382ab0a8a42fc13792e2843f0f2c54e85bf080a22cc8ae941b151a084e9cd896880530f2c2f58bad29761d5433c94c1043e17643768029001e4cca0bfd615170d03760c9950b01ba05fc26b80dd23aa05fe0bf80a301ba05fc0c982930812226c17a83cb0bd647e44718d0d04261a4412285d90f1d0a4e06e817f03260bd412a825d03ba1a3c20482f507961e8c25e841d065e4b0c9b2835c82ff03740c9817f09ae464a0bfc17f06c2064c204817f1136037417a804d0bd61e8ca6691f911c6343410984d10d2627c42d280bf26ca328c5778de30bbe17dc45991a32936069e5378ad082ff03740c982f5034e135c12a825d03ba076c8e6817f06dd069e06e8193054e102417a83cb0bd61e9430a821d0ea2095c96c841d03b219dc0d38099268e0a4a3d2c2f507961e9412b86930d9a56cc15583ab17351e962f58409079607740ec84bd25f6142688d841c854f064c20482f50bd63a6c12e40dda57a042c153819305ea0f2c06e85090422090c3d242a783260bd41e580dd0a12084415387a5a2a617662ec86ec854f083c10882f507960f940ee81db056e287477f80e907620fa4189802b096202f41538e59269d142606e825f8eaa05c41b740dda57a042c06e825f06c301c40c391ec84bf037405180dd03260bd42f8850904be061c2b8804d0bd61e5c9bf8aef18e23e5c6cb8ab484bf4d7c0c940dd81ba097c44d85f10a0a064c17a83cb094219cc1229221287a1e8c5bd425f81ba064c17a825d0d1e09540ec81db03ba0f2c20492fb04be0a4e2f5856b0ada252c0b7863706c235ea12fc19301ba17c417a825508b60adc12e84090d1e07741e585eb0f46097c1978d6b083a062c3a5894b1fe2545a12fc25503ba) (ReplayFast.packedGroup 6 0x2904b2b96d10e1a319445a84d70f7e04bc15c94cd18a61d1cb71876f174a1a0434381d9275e31822cccab70b7e510447885db01ce29b463344ab8c424f8a10ac215004a21d42f98215004a1a8c0d8827b13ca0c2e2df85db0bf222dc8e195e30afa1f744589205111e03d437288a51d3e23648d886f50de613e49c880c1018e0014049886f0c6a166425587cb10922844360870f0e7e0c2c37e41fd83fa0b0a2f9c215004a17cc43ac1b1158917ce10a8025036217ca3c5c70906311a0e06580c9180d17ce5388c028aaf511c607433f88a643ca137c4fd26323dca10ac1b1042a009413742c1828e0f3c4b08b5085730f3c19f426f84de3fbca7586af0b7e1b94b70426f85820a1c2be85db079e0ae4a66826f15a62b943a386e50a1a4fc445888b723fe470c2ab91b108a62a4457081d9014653a412d426f8be21e9c2df80f50afa34d445b91c30fba22c4902877f0bb609ec08b943901961b948718b8d23621bd49c884ab0d0a182c46486c0842b06c401282c1050e176c7f783d105720854a7586af0b7e15f41374215850e595c10a42b9831a0c340b48a47263a347c4d980b72ada083c0844215842a16fc2ed82b9154a2b4c1ef87470be622c441791ff15f251cc9f442b98b7e176c538919701ea236437289a7182250e4458802f0e8e030490289a92722054c15c886e858317c40d8878b005206c453680e70a960b0410a877f0dca17742c193f1116222dc41792052386229427d90e3058646c437a84f900d61a143438683095621d443883df10922be436042c1ad5a08542ee888305822baa10ac21515c92eae1bf93c0945316f43f685f90d5e22cc514952a97530784b3d49bb99da528405f89ba971b51ec90f9196935322c407a923e858329c461442b9908220bc1bf82c1057226a254fcc110b06511a52cc577288d26666cb8f9692c31cb4a75829d293d236607a9367232d18ae8ae91a3078e33b44ec8785017e04bc357922a8a5714aca2444eb86fa321219fc1d1265d09be37289990de5021e1379284804b18ac0128ab3010e2fc4351857d077234d445988bd2346217c8a0939d025e310c0b489b301ce316c0418e04810f18ac0129443156500960128087077216fc1fb83d10bba3ba46ea830d02d2347c6da89b3282a083c96340878c56009456080870052102c2be8d35116622f446c885f14d62ad2043c0250c562b040118a9e804b18ac04389610d464cdc45e885f0c0622cc44a91a311620fdc2be818d0b7e550c8a096a314d604bc05f84eb0b7e1a8c2ed85d523661b3c386872d004a0cfc62c44eb98ae2eac5d440258a1a14b421284eb094a3d841ca802492c30f441fc94430bba2584012828707b25ac45f98387061a36d40b48b8d1d964b1c4d94961883e471c5fc8bf30b062962043c62b010e1a8c2be85db12c20eecaad88b3117a217c301939d22ba56843868d850d5e468c2de88d922825a8c5d1812f017e5b924b0c57d079e0ee469a88b3117a468c42f91410c064e740978bb118be07649974087a3220ee4a2185dd12c222cc45e91a310be2bc43018bf7171a475c5fc814722ba56843868d850d5e16f48d196a3017e53741fc818d1dd20f645f98403061a347c3b4876b1a7e083ca4f938b010e423a8cdc45308fd464e1ec8024a323510c5ff462b87b60ee4315518f83b20f3c19b88ab025e1c3426b44ed86060f7cafd84ec948b174452250c382c656ba80fc6af29e13aa607b80630e99255e2738ea9087e255a70fc2891c6d2026009800f030108e6168880884630f541d8422d846208b411782391c1108b6826822d1c910a261448e9a8463430c70f8231203d45de71c966908e238ba8bac0530895459e7229127046241228a1c3a707560da2891d153238e3964a26939f0dd94356189813f2771183634483850c19389e186969d0d2a49f43378e26a047512c03e849a93fb144451e43398b8a0c349978339025e1c344fe40158a2230642f5801524961d2c39190228c1b41743068fc093f7399c1ff461b8b22186a361c57f13f5143e2f786c30d92268c00b81790f124caa184c3090a1d42261cd83cc863b468cb6381950b220c72811d0bf223528ee81186c30d92492c4a587251475408e2ea96b91b72278439586eb002930663948c18960f04cc5834ff5ad32068a2a3cdd90baa1ba4375879702f20ffc289922f0f364a4c2a383ad09b93eb62f281a2959b1e5c13a87d694cf0e0c7d649a38d861b243eb46138d922782182ca2b0c262934182832892eb0c34b1b49238b9225d2413ca670d351d161e9826d055646dc1fa94e703ce268c37586e91466169c491467987e23d7c96586790f3d1d0623f80610f5a4df209ec13d028600aa36ec6e10dba2932390c3c70e42549c8e588268dbf172c9e546a1929628ea254c7410e8a2b32134c4a90dbe1acc13486a09fe70df425f4ff1843a1b2c34a4fe78a1a15e45164fad870e2eea0e0c7770aa61dc20dfc1bf03821f3a50cc3d1143131362868c4c909b1434426913a9f0b07940154f618bc250aa7a8c5cd0a85363e1e3918e882707648ce92391b1e104a73fce7f08bd3af675e914d2c424b3a30dc3db06ea0c0c30d8d389e87172435e80d32652357a79bc7d70f3d3bfe0a6885b235226ca767c5c92d453b0630390b28d970f4c36586470f293ae62258011001e253a74dd0d9221a))) (q (ReplayFast.packedGroup 6 0x17ac0c084d1140615c230ec1810816187480793530afa5a4a30ec54909a249f4936857d1469134646492a309a1060639291d713c901ee0c5868d059217c41098edf07ea187420888752d5601ec5fb816f14e24b44a01900e80f720240c08e012c9201ec91e487585921a3430e85f104263b7c1fa89bd201e13444648549254518762f882130e4a475c4f2861d0816144443a841114e121d639794031b521414921461d8afa21d2164c5f10426565c2f88213061a284c76f872b027a45fc99793d705ee0b243938107082205e41fa82b7142e0b9a164ce27238e102c2ed830d14261cac09e932f1aa24f5c164964b2422127c51c861d119317c428388c890eb176c2df85f7116222cc8a8915d10e9232662388c8937b500c34a927d0c422cd4a5f489b93722b6243ac89b1b422f2445c8b9085930c341e4917f07da58d4a5f8f5f0592189c07482d10b5a005a395c191187d1a362f88213036d0b2e43a8aea8427084c4ee83f3036206342f895250202315409e83d117821cac051809f0a0e31243468287059625762be90828e570f4408089dd07e6296ca6d82ff1a322cd4023872b06791c965cf94431539084e0d8821318a918765eb8a93288e2e52109c3d11896084c62889b302c2059c0c1872512ba3dcc37586e90c3a2c3419e8311176125764d9818307a249b49f28b0712ba3c1c4de861c92bb059c0b083f3031a23e4467827312b92c1e1e885ef07e608747288b0c8e4b26cc1e883f305fe2ea4395872502f22c1a62ac1b11fdd31460808103027a3812625c30d02d2284c4d98e05020204f25e0c30d1781084e0b582131891139628384e498934d5c8094b87970e2b8a623d34521092e4e5c98a6b1721310e2c18c229857032c6bd4bf195be510460e41418a2a0502538cbf717e259dc5384bff8a924a3c5fcc67d0ae12fc61fa87970e962fc25fbc6eb0ea21072309c6150c2e184a538c1790839280e3cb8a0314e118be3178a889137226c5854bf589be0ac2260c6b9098128e67128e211a1e28e46154bf38b464f1a5f8c9ef25e92fa633e82ec976307840bc4ba9a91a2ea41d5951c975335aca464ba59f2e15548794ba387562ea44f74b8d878616fc0cc409d84160274040468f8d1e1a441f44b51a34616fc5314b3587560c440bc82e4964343a42aa8f86961b0fcc0c692bf0c3a0cea583d2291ee529c6b4e957694c733b4b638ab094b70b7c9cb929c93cb2fa40118b98937b08348b149a980fa09ba4d3c273250905262888148934316f4344857d0bb61d1c1bf88ef0ee9222e25293d081f703ec5ae42158d7e357c4458b0281f717cc07d85bb134208524cec4b505ba468c8ae8d5f29422ac210ac21501f617cc01280290f4626746a194bd166526766a18a7491b3160c58147e3871e068a07dc7e3042a17cc01280fa8c5f29d454185dd078903ee01480fb150229c459540fb8f4623642df80290bba18bc07d85f892eb363c45940fb9166144407d4961951214ac599462f8bba18bc4dc8b2c91b300a4544944316652326208905891375ccc58f42239136088a453cafd11062bda447c3c70bbe51dcb2f85f723fa0e3a445d1fd27e121d655283c515c90cc60e5833090df160c55548538b062cb2424c8f511fe45443fe81a31d7e27623f1c70f0be51cfe6b48cca8e1f16fc4d046b7a8763d52184ca6b154503ee2e88d8e81ef0ee42df83dd0bbe160c9f89433137a597c45980fb01ee0df48d18309033517ce0d68025166a177c55985f317e21a8c2be86b7188a16fcb6888b3116e468c8ae887b0f463144a2f94bd19da276489a94a10e1a312405f812f18961abca6e8d83084a311c37ec68723351ade0d68ab30be62fc4351857d004a2cd41ee88428be706b4012916f16691206a8a913f090206922ccc3e10bbe16f42fb965f28ee22cc0aa91a30e9a02a467642138286062a0d6c025035a08542cc85f30d6e051c35185bd2da222c48a88da1116e21ec459915d234615f41e483c7042634fc0cd94a122e60bd418680bf0d5e1c345d18ab5297a315c6ca94dd18aa109494646b78d4616f4b6888b122a2368445983c922ba44d469f830d18b117ce01281ad042a16642ef83c90b7a17cc28f8023133a0f1c2fc88b1116645448d18d3f061a2fcc1f08853071e069235ac5f714c622ca2f9d71323ae2fe22ccca77079216f46c08b210d4615f4b6888b3116a1efc1098d3f05ea0c345868b3709af1a243a3837f0ee912de44787e289030e3c8d1888a871f018c52d8198835b009410a838f0f46177c0d6857d0b0e160c63e8c6f18f23a9c63a841b0d462ffa0d6c38f0f46177c1e48ac10bf622c48a8944717fe1a8c6d08c5f061a06b48c781d912ea31e20d6c3c91762389c3448ac1021603cc0d68ec4871f1e8c5a24309833200dc58342c1a34612ec25b819b071e212a10ac02505ed065e34391c50dea1ad435b86e10612229a012c215004a065c0d88c44832f06c455b848118c6032c2dd84d70d46176c2be8d31116222cc42091ff23463a1c0cd819718d60e241c5812f0572314c3a3943901ce26cc0a68d2506aa31941bf82c11749135e2cc8bf4890306c426b8c6b078e2adc2df944317ea1a8c2ed857d2da2220c45988b718ca468c8ae887b028e33b48b994a1017e1c343578d952dca31845d2808b08a6120226bc5bf0b322fd401486a32366) (q (ReplayFast.packedGroup 6 0x51c28885eb07424854268c6af00021372216c8b3234622c48a8807b060e177c2168ca3060e22cc8d1842d0dae22c48a8807b01ee084c1d08b5d1b4230745518e87182910b66148aa51d0e30821d0c14707922fdc1d0842d293e0cecb5e81e1062205e4672442d85e60fd4397872702f20fa417291210d5a082c44343a197461c9c1d043078bbe084c2f89317113e0c1c07b841f16ba385c45891511b421e8ca218ad2860f177c21680f7083e385c8a887a3060d12de1ec8b6080472c9c0118b6c8903187455243618b7a16e461d427f861a34ea0cfc57d12f503de07b87a30d19065e1f6819e81ef03dc0cb827f042629d2183ccf3184909fe13f85df032e16fc18d83c7060e0f744f489b509010c3e1e391a322ba551c0cc4307832e03dc437827f078e177c0cb80f70b7e17dc45991a322ba06643c1812f0e1a244c55285991a5e2a8a13fc19701ee2ac210ac603163d065e011819701ee084c5444197860e09fc2df85df0bee22f442f88b3234622c48ff915101ee5b1cb5d8d5f017e04bc581894315fa45f4575821519462b7c1f087e52cbe51dc20c814d00c6039c9ab89a7032e33c457a41979166468cb6380cf01865aec09987b5116e470c0cb430784fe16fc2ef86b484ff09fc07b821300462a2213fc0f704fd0a2e0118b0284ff18ac8e385df15de33e425b80a307c2236442488b881ef03dc2df827f0bbe17dc45991a3108603cc1c4828b18b606640a680831a6509fe07b85bf04fe510c2be830708160f9c0cf830e81ef084c07b944310a503de4de85df288e03da0cfc2091b1503de07b89bd0b7e177c2fb88b122a222cc8ae807b105a177c6518a5b17e1044e59691d7166503de2df89bd0bbe17dc45988bd22ba217c07b917d142e2a7a07bc5bf0bbe17dc459915d1ce2280c54f407b80f612dc07b814729d61cb4b40833c81ef12dc089821301ee335c2ef886f0afa160c20c841b14762bda07bc4b70f46044c2df807b096e0f445388213033e0d842a584d10a96177c2fb88bd10be22cc8d18d5f01ee29ac51d8ae281ef2b4c56c891d01ed13465528aab122603da1b0c5bf0bbe17dc45e885f1162454420c84d11b4245f4569419f822601ec25b83d114e2084c53a8a7d2c7229ec1b083d9050e469451d8a808227044c03d84b707a229c4295819e860f39c4621419f822601ec041821310a6032474894488227067c2ef8d31116e1f7403d80830225067e0cf807b096e020c1098c3d14761c920cfc30700f6020c5ae8d35033e22da268c28706c234d42ef88b1117a454442f8da117260e1c6fa430780f6020c2df8307019230f2183c213165e2c2cb6888b5117a1efc42f8603164e0c1c26b8b24896f134410a82130b7e18bc0a384b70f8e102c35f85df1012161c57a93ab21222bf2404c62f028e085426887c7081652ac3868213096e1afc2ef85bf241e5b2235fca890d7e161c5408ea714fd1f1e2be8214896f18bc0a384d10b7e085455883c70afa161ca55840b154e1c347538783155212dc47f462f89a20854437802311b118ae2be840a89a3510c13f862b0d1a0c1c2df84d113b63072268c4d1080a0f8458688b28c5709fc10985bf16662e44b7a427f842a09fc34683070a57510c2df830f93b6160c60b43078792279403d427f842a084cb23802310a50856295887500f6084c18d85bf042a147c0a3830f0bbe17dc45991a304fe0f24a6d830d0c56250c5588adf14c62e341f080c3019e597ca3b814f021e0c1a315c31b028e0f24a6d830d0b7e177c2fb88b322ba147c40485bf1546244c1f0888e84ff16fc2ef85f7116645748d18aeb04fe2e1a187c5bf151229d435f8a81061e22cc8cb430fa2ba09fe9f0862a842b14ac2df887500f6084c3e383c90c5e177c2fb88b3116e22f48d191c314c602fc13f894315622c0c10a83c3171a030c0678133114e04bca6d830d061e2b7c1f0965f28ee055407387b5134e25440cb8af484ff177c2df91a314c645743bc83c71a7e5284180830d152609fc42883e111352a4e89a8aaa8c5f084c295862e8f8f0b2c2ef8a7c8a572a4c0a3887500f6084c29583c929b60c345ca85df173e511c3e38c1c90132024b644b9f8bbe16f42fb88b322ba051c9f094aa961b45748d18ced22e62c346154b958426258410985bf15262e4445985fa9723468c8ae8ced22e62c34392452b8b7e14ac2ef8a9f288e177c2fb88b322ba468c743917318422c36386862a8a5714ac5934a93937a177ca238875137a177c5498a9f00f60f24a6f89bd0bbe2a4c2df85f7116245441868b07905a307254fd44718512a4e4de85df0b7e17dc459915d10ea01ec50b8a930f8f16fc2ef87c70bed2a4e1e485df0b7e17dc459915d288e296c538c30d0302536a52dd135182d285ea238a03a26a308a4dec21312c2084c4de49e5861a537a4dec96923ae2cb2464c57d050d21d61fc868c90131c34a55472581960324595461d93b630421b0c5db0c3a0d842df85f7116245446d08cad153e2b4a1b0c5db07ba0d8230ec5bf0bee22f442f8403164e511c53e458d87c2056432d858d2cbd13460798d4089171524968867309410b262a48bf925a106061868a130e5604f203dc2130be2565c346841100f6051c0c08143059213442a4900f0d364d4c24592fe89a31a3410982c900f6051c0a1818307ea17c476f861d17ee) (ReplayFast.packedGroup 6 0x1c8c0bc827507fe087401182792e62039c27e819f16d217c428383191a961104086885d2a020eaca4082ff044a0edc2be8083221e59a401c9438876f176ca444319a0fa485216dc27909fa03ec2e883f70bde06342f8816902ce05849f2926d09da16bc488821d05b610cc24f95250202254216dc2790bde063407d85d102d249b49f2816702c213b42d789110cfa0fdc10e851302f2008c2f885070352060c0c382e7119e0bfc220825b260a2614b4842798be2008c07d8f7316d20fdc0c684e505f60e6c2f689b3076e576ca6982db0866495413c839f0632376431591e9095e37741b7462b92fa0dba13cc27907621876b7487912a5517b62f88f7307360fdc0c681830aee09e46c18507071909e63c6878904f1139627280fa8b3754ac90a4599a7ca5854703458d8ba2150c2a285150882272a2c1d5d909c6010cb0e419f833e3fba2bbc169277d09e61d88279264a57622adc167030e512a272cf730bde13942a3c183028a04fc4e5419f81f616fc5b485db0046067c2a389b301ce17e445888b7117a20bc90291c310be156c01282fb12822adc37282c323621bd49c881f515221a047278ae08ab726cc2f78103020218942ad90d50a1e1d4c4e58db907fe25622adc5db0b7e17e445e885f1366040c080862509fa0fdc2f793e50aae4d0c6c1851507fe272c4a8821d1eb1155e2f8857d0a0e43cc2298ae1158e4d6456a454796d2067c39e80fb0b7e176c2f7818d029a059c0b085f9116247fc276850b0afa156a295d1cd1485067e2df85db1ee61b6c2fc88b1240a067c4d980e72b0e13ec2be973a876f34142839075211a15547b5419f9ee603ec2df85db029a05a40c184e5004a0edc5528ab7033e2b4a1dbc023076e375477444ed8ba216d42578a4489cb1bac374854707fe0e7c2a2922f087e05e214fc29f090214442f6816b0ada277c03c8109217e12bc05892172bb10a7e28885ed02d615b41f980e513be01e4080829e890314442f6816b0ada4a1c33d818d1dce12b41ff90bf2dd2277c26e9209073a4a4a216c5d10022003c0a28441148a062c2d7804301421392202d3a3118e48521cac3790e8e1b0a1c6d08311aa41621a7cf6b2106154483a429f8c4a4d0a0f0cf9b222a154487e419f87be0c0c2ed83790afa1d1c27683550b3647c207dc0fb033e0d3c07d81e1033f067c9128024833f03ec0cf829f069f06c4611429f81f6067c0f0d443053d067e07d8023033e05ac0f085bf2886302420288bd10be4d643018c1705962e620f0c0230b7e47dc565419f81f6008c5b481e1288630240cf8c3083c30fe40118acb119247d469a40fb81f60c440f040fb8b7203ec49780248623549c8d188b30b060e3207dc0fb02d629b42dc8311125e0d3a1c6c38d14590d3e1dc80e72d4e16e401185dd1dd20f640d38c00862305ac18895272346215c4a043118b72008c55085dd0b0617dc45e885f281e069c56142cb8eaa50a207dc2cb16d2176cb7988b32346549c07d40f78e3a03da165c2cb0b7217bc0c6802307f20a1c2ed85770a1a5bcc45988bd2346217ca9395430772511c0128c07110629ac301855718022e3c2ea81692b1250a4a048ee90b6a0e546b642cb80461064b7988b323460b2c0d88eb685971064b7988b323460b2ca93802485971064b7988bd10be22cc8d1850d0bb616e42f7818d00460edca93819b1542034c564940f158605a44418ad10baa4c7c3018395151a212cac49429094a2b6a14fc1b115c9078601181b1158a044ea218c0281f706c40118287158a296460140f786f2577a03dc29f0679008e18d8023004a078408980fb01ee0c6c011802503c2044c2df80fb16665b44459915d22e61c3408981e10636008c0128b3301f65b44459915d29421abc1e391a3033602fc45b887b0afa01ec0a389eb1656360ca6e8b290427109437e41138636008c07d857d0225083640094d882270c6c01186b7035901ee18d802301f6176c2a5802503c201ecb4b81130786511c54188831511044e18d8023004a044a03dc1e10b7e0c6c01180fb0bb6152c0d683e300f60c3410682130c5634d4b2f88b3117a05348d1885f2d760d3c09782cb0792241a109ca5d29b108362df854b033e34d4b1d88b31556507c558407b87c616fc2a5807b288618ac69a965f116605648ae8adf226a2b620f0c31b004600940cbc5f12b2d01ee1f1854b033e58ecb2f81591545008e43a8023032e084c106840b00f603de2df857d2da225848c588b280f7008c106840b0b7e01ec0cb80f704262ccc5938a75078e5b441e483e705e622cc8d1915d1a7e3a1c3c1878506222cac38681e0841b008c0cb821316ba176c10694410f4629f2106c7a3164d008e07b841f00f6065c109820d00450e861f08caa871f23d447f91510ffa068c8a88779034a06fc1c743078afa16320cbc1970bbe4c5a106c3a10a561b5a0cbc2130be2227c458915100f6177c10985f1032e328c0db4197832e22c48a888b300f60c1c2ef80f7028e08341f08da10346102c0a685110bd6062c2b7856d014602643a8918c841b457445c8bf0832f22c48a8807b060e177c106830d032e34ec205814d194626dc552420d885a0c1c2df807b01ee084c24083f511664574458915107920bcc295840b1b4230748b98d3f29421c3418881e18d5e527c6dc81e107d2083459a452b85e6)))) (q (q (ReplayFast.packedGroup 6 0x294456f45f38d4600e20d6c7a3036206b22dec98317c506b601c81ad0b7a00a42058a510be516f601c81ad0c5e16f4014840b0bb617e4458882f0d7f09ec07a86e5061606f4161462f8b7a00a420585db078e1fdc3f685f90d5e22cc8d1915d19da06648b980bf025e1c343178a791a5e5b9453d89a114e518be01486b5081506b601c802908161afc2f98ac10b7e18bc63c810b198a16fc2f985db158217e445991a3130631d40d685f10ab615f42838eea8d7f00e4014840b04f61afc2df888912ee0c2a35fc70f15111ade07a8cc48d6b294454441eb83d625e2359c5bb28a238cc8cb46ad831620dc2a040fd81fa2b0232cc5050a0e32bc32c46a181ea2cfa2a6c1150a9a0682346d14514dd18be2ed8e828c57348c560461d86ee25ca2f6c39f2d89058e0b193068bbf3fc485945b99a8a2d322cccc8b060e32922c6c30d22fd161e72c8cce8af71e5c88d427584ea2912187c5cb061d15d62e18c4c8a57186435044f5831e2f4220dc18d1f650f162f98c4e86a704ac3c5408781ae021a0d6c31b03590c661ef835285b30fd416c42dd85be1d5a145c2ef2505084e2e184f483d70eac38341b9868615d201cc03903d614ac0dc80230426177c16e8d451166468c4ce8e8705150b760f58039037214ac10985df0b7e008c61a8c070bf24704459428b9306303a109cb33165652f453a41b98a560c64205821305ba06e42df828b03d6008c72c83c5232a42fc9d58c0f183a1c3409783bf08350f164ed8c12863314ac2df828b0ba207ac01183c50866410445991a322ba156c18c8c0e8ab710ccb668a6f025e02fc27e8d830c9a166a1e2c52b037207ac0118c0514a230ba109c2dd0bbe14ac0dc85bf051617440f58ab1154e10cc10942dd8a5606e42df828b0ba200e40f58b3316524654219840b0bb6084e2fc8a2912e906e62df828b0ba200e40f582130a56102c28881b90bbe39642c385f7116222cc8a88d8f160e2ac20dcc023164606e459942138516174401c81eb004614ac1e28739116e21ec45991a3116248142bd8469004617c428382dd078e5c3c67686af017e084c27342dd88d217c4283857b0b7e2ac416e8c0e878b2c8c5288b3285bb29bc07984530d0e02fc4fc888b08fd07ae1e285df03d614ac1e185bf288217e416e88b3234645744ce87851ae513f66c193430a261cca0f5c52b03d60a2c21983c50b7e177c01194410bf222cc8d18b51171a02fc097859b242e360a20dc379060657dc41643199376363a0f5c3c5063207ac2ef87a32e26510c57a41eb83d6247c1e241eb878a177ca2083c30b7e008c2f8852b12862b4420d86870b0e2bf42fc84fd116622dc09a813116a221ec8e180bf018607ac112855a83d70f142ef94410a56008c568828b0d362a740f594168ab7156c21291e5285d156e3a08482888b398c08643c5851600e429583c50ab6176c205944315124654222455ba8825c4c54443c58a5600e41e28b771b0229fa1e2c0390b0e25a44b043618b0e176c477839485170a2c01c83c5165a177c011852b06c217e44598c091876457445743c5878a16342ef85b90ab5163614583c50bbe008c4dc852b181d156ea1f95268aaf0efc2ab43c5851600e4011831116450a2ea218319078a1e8c14543c58ab6177ca20852b0046156c2ef8311078a2b422adc023007214aca218a892b6e29e22abc5b9027213f2295c7a30631122e03b848a89fb177c45f85f689cb375c40b44bb87b62d12258d11721b212ec73c444593e22a021dbc8af16c10dce0b190d4863300e417b41138046044a16dcde316050a7e4b78d8e84f31a241c287750eee1d0c36e8a4d0d661bc213ac19109d9067e66a8139191d03ee1f88372816f052c0c78fec807306c40cf83f70bde03ec0c68023007229b40b58e590a2215b499394d32b5201e46d99615021228f405b85d3046100e65b4819f007217c428282fb12b9067e2f887a7007203842f780fb031a17c42e98505033e09e421d827502020a7c42e81a91ee6435428a85b5094a12cc9f29041116248145b942758bde09d41fb8a6d2a4a26cc4d488f9094209cc10e80bd2d7a12c41ff427981f609e416d851113bd0b6e07d80390ba6067c13c829f1ee6040c080862505b60124a88885d0896562493642db9c0a09e214fc5ef031a34042da85150a262174222817884f300e42f8850501c2008c536952513662da40b489a90bb64c5c45e885f0aae547c10d857b1905067e01c85f10a0a03ec2e98279053e040408186250da215040cf944a853f29b42ad89b284f303ec01c85f10a0a174c01182790202040c31285450a821ca4391851502f221747b99731239a381404f82ff247509e607d80390be214140118a6d2a4a26cc5b48169030626a42ed8545262e1ca439188b3117a05e48d1885f1ee649b429590530e7d00e60d880fb004617c401c829f14d900e601c8fee84eb04fc0c189ca807309e407d8b69004600e417d827508660b6c4d995db29a6495418c89a32a5647a460c84ad0fad0c661fb818d0b321e3430e42db886613f42e883f70bde06340b4816702c24f9493684ed0b5e061c488821d093d09d62f8850712b900e613c84fd07ee17bc07d82db1366040408186250b1a1ca4391817904ea0ffc10e803908664d0c24f819f8a2a254201cc3f70bde03ec16d89b302060404312858d0e52) (q (ReplayFast.packedGroup 6 0x36e47d287450f7a08e44e541eb917a217c0f59193117a217c45991a30c06550c5e141eb8b7e07ac1ec8e3083d7180c547402981ee17c43d38017004a008c13683cf07ea0bdc0c692791cba539c00e80f70052044c16086cf0c263e940bc885d03d63dca160c0230d464cdc45888b3116e22d48d1887f23861efc160831100461a8c2be874717562f3406585810d664bc45e74311952215f426b42c195a632ac5df858117364e82089c3cf03b2352455e835880730f3c0ec8d49195e0d6200ec3cf0e560604186932f14263e1200bc3130072009400b81130d4600741e986cf058239c4b589337070e0df445b87dd062246cc20d87030bde15dc4d980e7067e045c39b80830a8e3812188cb0f0b7a2d1a160c26d0d4616fcb6888b3117a468c42f96a30c0602fc54682ef055d044e07b8599050e176c00b8025003a39c408982c10226007401c80f70b320a1c99b96b1116622dc1c3837d23461f74188954319090c46ace80e7022a032c2de8bb685832d344b385b88227007401c80f70b320a1c2ed8ac91a8a22f442f860314d62a342de8ac2802f0c4c00e80f706222d242f78025158a0b042ee85bf022617e435183d30d9e106c8d988b7116a15f46dc87030e1a1f743df8017258a0cfc5da80e72dc65674640401782f20fa400b8d4919025b8c5da433fa3661b3c1e9826d0caa45ac15842c1803a03dc5628599191e324c2dd85db0bf222c445980cb234621fc2be85812dce51447b38c91025e109416085d324450c4607b96d2861712947b04025803a009417b42798d422a0a134ca8901ea2d1207ec0f301f9086604380b12bdd05fe256894a803b489418882f7062600740bf80390d464cdc45a87bf23661c8c386857d07a6376436785ef01ee24dc10c8db902f20ffc7b980171a922e0210cc6a323661c34367831b01ee09a41bc82790432314a13cc6a304f603dc10c8a01061508663519337116e1f7401483d31bb21b3c2f8959d01ce534c08a80bf2bb212b425784b70fae05cc10c810884d315f499b88b50f7e24dc45b87dd1166468c458882f01ee1dcc3bb873d0e8e1d0c3438f730db609e407a826884f331842df96cd14de10cc09780bf0b3509a662d8115058600146fe860a82ff0c44189801d01ee17c42df80390d461b3c2ed84bb2da22adc45888b3240a468cb668a6f025e02fcaec859b094a1b9421984f308a62b8200ec31105ee0c4c13480f70b320a1c99b88b3234622dc3ee88b1240a20bc2be80390bde17c40bf8379070a09e4ace816906e6039c28284550812040c4e5826f082a00742298bcd05de41d20bfc0f70b320a1c99b88b3234622d43df88b70fba174c2be803907a60fdc2f7818d063617c42ab8409012a141419f827906a61d1c2da87730e1a1e543628d790022006401080b902fe5494696433f81ee166414385ef2b3a05a41b980e70206272c137833f082b316c08a8083082a2e5a2abd337116220bc22ac6bf007110261df967884f3260c655426981ee1664143857d06220bdc1898ae30b7e5b4401c88b1116622dc45a9205234621fc8e187bf2d9a29bc062827915a61d1c1bc87730e3609a213cc5db01ee567413c80e7114a2ada134c0f715c616fc53780c52d9a04c409a812f240a174c1e983bf0b320a1c2be818d063609a4b3c809504f22b4c1a987471a1a102213cc0f7094e24842be85db2b3a22640738a91242609e422a8a2a84d32104902857d0bb603dc134855715a6567407388a48aaf0c0c3a383190e261dca188c5f30afa34d48fa85f3062603dc2be831b266e22cc8d1803907a622d43df854b0b7e0bdc18886cf23661c349cf944d0aae12de8d986cf0baa0f4c07b86ed1ee63c643eb959d0d96195491b89dd00ee347c12d83ab05fa572a188c0f706364cdc45991a3062212da299d1bf0a6603ea2dece970bf50bde07b82f686230c444c18cd48b3300a401c455784da0efc188819b017e24dc15782ef179d12ee2be831301ee00e469a86cf236622d46dc870d0f7e24dc1ff8d49152112de75b8ae4876f0f7425b436187ba12ea189c0f71fdd06b61f5862f0dd62dea07bc1b1007206b40ae87a3035a03dc01c83130052102c2ed85bf0bf222ccb8680390052102c2ed80f70b7e17e445991a3116245440d683eb16aa15f42cc884319460e243688af10dd61e5c36e8c9e862700a420582f107962b444aa9336860f0c4c63840f783621e8c07b85bf00721a8cb6888b1116622dc8a891c306c2468c2ed81ad00720bc41e585bf239229bc4c180bf16fe28fc18386af197e4e8416c85bc86c300e435186b50afa17da07bc31b00721a8c2ed85570b7e17e445988b5234645743df86f1076e294407b8361170a156c5bb46f18b7e00e435185db035a17e445b91c307960d0c378869d0bf5155e01c86a30afa155a2fdd5c50412038a2abc1ad00720f2c17886a30bb617ec45888b722a2470c6d086f11a921a7416c80390d4617ec45891511b4222cc8d18029063617c452885bf0aae330c2ad8e7f0a0e32dc34986fd8d0e40da378c1ad00721a8c18d83eb0da21b6c37587970dba29448d88bc88dbb589c86191690c5f09b417883cb147e5b2c8c345f7807206b417886a30bb60c6c1f585bf0bee22c445988b722a2468c8e18da10c5e0b6436886db0b7e1a8c5288a9d0d1229bc49686f08da309b41788ebc8c5f) (ReplayFast.packedGroup 6 0x147c21084551a2236c431d901088ab11546e98d1b1ac623ac6c444558aaa1d946ad44219b46369c2a78dae8443104400086af0322063c0a8802b2d7e05740c689c30b66432c110964885bf525c6854245831e16b42d88191048a00aa11cca0926a621aa104c6b30d72223a0f1c2f10f6a01143d186a10f7a0f9c1e591ab11fe1ff40f187c71ba206b20f1d1ab11f620ec38c83bf04da0c0c1bc93f723a2072c41b82a9055617448a686af099e1b343cd817900025462081c7a30f7a1a8438c88b522e6172cadb88fd11fe20dc8e187fd0ab61f943729568802f232411c810305be115400b83b90842032c57891590ff6241c3ee820904be4fb40f1442187061d1216fc8c9020608e41868045111e0ee41c383930b92233c39683cf03b2108499788bb025e09de1ed92c083c70a1c11c88c908aa005c0f183dd0bc64ed4483840110aa45446e781a301ce05341884103820606da0f1c3830f79040e11c83b9119205a4ace80e70206291c7b9836f0db607d416f89071ae23422081c8c92b3a08e43a987a7134609dc08081031b721f5c4f080172b12552c787802b073e078c9498647143909de46482392b3a0ee43d389a30efe1d541438753031a0d0c13b8455120e0f6c200828390aa216c41792052386065a13bc3f1270627841e8931d04ee042211cc8c9047212dc39f81b702d2244c3f68fe710120a0caa594290f4e0e7c2de87131e861ddc6ec8acc850713b43cb88c909da1d4c35182390e7e06dc25b959d12261fb47f3880901ce0efc44d87a70d1a1ddc41883ff23661c4c064826305051a3606585c90d1920c61b9816913465b640c983ab1d9600ac31295a289db1a8c46482390e7e06dc25b959d12261fb47f3880906e617bc0b4818d077e0fc47b9836f06da083c1cf831503ea1b6c073889b0f4e0b0c41891a315e21ddc2768dd90b5e25f44c995d8922705a4165873f1cb2359412f91530eaa20241cf82112b6e1e2c67492c322461e52464c8c9047223241be80451179241e1c183c491f322f435f95751175182e1e795728b5719542d5860a91ef27643ff890113d5125624a804908990ace33f82b291df0a0447b486188ee21848f18588802f005c53348d9802e575a46ac0171315233e00b9726919b005cb9548c9802e5722463c0172501211e00b88469187005c4df48bf802e24ea45ec01715b922ee00b8abe916f005c5fe48b5802e2d0a459c01718fd22c600b89d6914f005c67e489b802e2ba244cc0171491223e00b8afa8b13005c2c4488b802e295a444c01718b9220e00b8c8890ff005c65e4875802e32d2437c0171961214e00b8cc8909b005c677484b802e2c02421c01719ed20de00b8b82902f005c6604809802e337a400c01718ed1fde00b8d028fdb005c67147e5802e2dd23e9c01716f91f1e00b8b5e8f7b005c5a947b5802e2a1a3c8c017144d1e2e00b8ce68eef005c66c4773802e33423adc01713ed1d5e00b8c0c8e8b005c64e4743802e2b3a3a0c01719411cfe00b8c948e73005c653472d802e2aba395c01718351c9e00b8c408e3f005c5984715802e30ca389c017184d1c3e00b8c388e0f005c5dd4703802e2e72378c01716391b8e00b8bc68d97005c5f746c5802e2f9a360c01717c11afe00b8a9a8d6b005c5ed46b3802e2c22358c01718e51a8e00b8c688d43005c5c54655802e33d2317c01719d5184e00b8af28c17005c64c45f9802e31b22fbc01718590f0e1e190648bbb0bbc07185fb27f21a722d2d64b1d41108e21185a50bba08ac7bf8551215517ce11a822f1f7d17c68278fff044e43122eed0170aa23d4a2d2d0bb0456406a211cfdb1e923f5a0edc6070945038e10481db2b8a0bbc2118eb50b4a038a211c2ef03b6571421185a52011108e0ed95c505de176c1cf946284b31b645f241db83b60e7c2fa954b1385076e17795c50bea082413680b1287a56ec91995b10846076c96a864504b1176e13695ed236d16fe69090988b7715b4977856e80471d54011431f8ea24dd2135c64525a907f6325947e81f30e7499d40d5802e2f845f794bd153502ae2e583bb0ef25a3492b91df07fa215442b87150e3e1ac435c882f037e468c4ec8131026a0c7c3e780ab01aa1f4c3d4826b141e03e437181fc8b733aa40d145ab802e56dc677459992c62dda2c0c747117515f621990cb0f1214fa2bbc7970326252a2bac575169e1c5c5aa45758e3216aa2abd0630eca427206ec55701ba1d6c8628765226d155e38688c30eb644b43b590c689e71e643aa962489cb13549d342899c3e0a24b548e9a89af005c6139613192912ee82d905d20aa11dc00b905b20ba415478a88610a4e480225bc01714ce32541c28bd288ab005c567838315d1105600b8cd107063262204c40920ba1dac84744098ed21d9c82d4359876a139219fc5e306271de42e1884c86230fb4104942922861e5c17642f78146512a160c57920f615d2022c017008908e600b89c6812711a404941eb8afe47ba0cbc5e10dca03d457c88a50de60b0c8d886f52aa613ecaf186350d8201ac466820482db13d400e4113a75657e485f40f788ba15c2014d2052b1d00960b69426804733fc2b7401781ee17c43d38029004a005c01183f529ce007435185db04da0f3c0cb818d24f2044c11c81eb266d08e613683cf07ea063493c81130bde539c2ea86cf0c26))) (q (q (ReplayFast.packedGroup 6 0x56740c681a7060e0b5c20c8fe714321d0a104c3db04c634e442a8857105e468c15f952703ea5a1c3a141a984f606140d8889b002e0e4c201888f10aa215cace882f01ce06a445d82fb1b1a175a0d4c37302d210b442e41858362226c45e8a6b10b21efc42b915d2332468c42a88410bde06a439683931172223c35981850e86265c4258209058e184c1ca8481050d0b1e9d58d8308321c343a395ab12265512104c3b9025e151c0cc861b117506160d8889b117a29ac42b915d03521cb445c86b30726223c2ea88590f7e20a48d188550bde005c2c083d1041210643a386c30c26557442585c52bbe1c34949833d06761abc0e58a07030a12941cc8f60841306c444d88bd14d6215c8ae81a90e5a22e43598393111e215441783d914da28ec0738af9117506a60d8889b117a29ac42c87bf10ae468c42a83d9002e0b1c1aa81a90b02190414393570412212c00b96491c0a107c30985070b0a42c220fccc70146404c16482fd11f1082620f95a91232144435996490ea246349a182088c83039c3a386c30c26190442595291c0a028c05086bf10ba398445d46418e8e577c2bc870d17560cf40ec86be8b03226c1dc812f028e06642e2884a86ab0f3c0d8889b117a29ac42a884107ee0f6400b818d14da26cc20c814d02ce060c0b0874706aa0c041d8833703ca256a163c1b1113622f4535885510821d0c1638a6d1366160420c42c7913622f41ec87431bc61acc1e989971096174c53588590f7e215c8cc91a30bde005c0c681a9107a293c0fa86ad08321b0c30989130e1a46cc3ca888f125604bc1938e052d7a151405182c70d7e3f8493693e50c8224142114913819a183409791e70d7d1ab62e9818d2b5224642888a3d00f202e431286ac907b1cf43a39287050d1e1e13d82f50d7e07dc41e43fdaa4e472c3c3420991361dfc10483fc862b01e498c425982e21d3c18a928704b122a61df83b90e7d150e3bb83b50e8913d6a9c86f0883703cc07a88b487e74d6477f89fe87571a8445980f124e502ee05d83b0863b0ed418e417d82fa069c8c4431d81920c7216bc3ab05ad0c1e0d887a683d304043d3816d84da106c1e986cf23660c541838db901d603644548736824f0404136841b07a61b3c18380d9056246dc0f482d51a8e1972091c02911361c4c3d3841b0602048c2f78017024e05b40b4959d0e7e272c07391791012151c346877701b22472093c7a7113600a438981230bde106c022878b275a0d4c2e985470a85048e2f783f300521c4c3d3841b024e06bc07394e70e7e048c27a889b0f16244c48e868d0eed24761e9826d108e0abc2cd89d50561244e1f980290e26106c09381af0256048c009818d2466137c90a478b808a1e2a484c5c524ad241e93e92aa8c1b1a241c28770839b0734306459187b24d641ba830324ae21542c887ce90c321844f648ed8cca4a92430ce1d00a6459241ec6891211104e2098aff0d651ebe1e2952710011e4629388608d931b242e288428f171cfc437899710111b261dc954303321d1409c884289f31b244cf44d780924a7a13bc3b904ed0ef6219849e81d7376439189cc8053226c06480eb0d4603d408a88f10fb2163c2c5802881d7241c143889b1b021e2c06485e11e861ddc48988090bde151c075959d0a1e039c6dc811511e21f642c7920509f227e436d87730cba1ca46c140eb9136360400b8913101217bc2a38f430eee241c143878b0192011439f83bd04f61e440c6886f06061d1c26b80eb032a1fe441d87bf06561b0c3868d830ee5135e43787470baa1cfc41e88ed0d861dcc2198d8326861c3439487230b5e4fdc3b881790e0a135c34089d281d704c409a8f4301921f7441591c3022a04640e780e701de03ac4d98a2b135221b421887af09e2429c73584d5213d1ebeab486f50d121eba489c907050e226c0228fe70e7d241e1f9889b1b021e2c022873f01ca039c346877711e212042e2880891d70f3c15689910551238e2e38fa311fa220435c93c3094e23fc3fe892b0a463ef21aec3cf270e4aec386835c919f1a54733869a91931b3421a926090630434721960b1c050dae3eb836a8fc745dcb34847d08e643d2373cbcb174e2f743738b148d7b263c857465d87e23cda2d6c54f0aa23eaa2d3d021045617c2276c39d2a9d133e63283e316cd12de96b807d289511564d78212853f172c3bc8855053e215a0e8c1d12cb6355a210c5e30fc50e2e1cb838b12920b120f5c7270eae56dc38785cb070a1c648d581eb11fe17dc3fe855a8747060499742f3a2be5282142c615138909765ea8bb52b6e2f3a110c8e316561aec5bf4151836a0544283822123b1095616682b704730ebc1d180010d5e0aaca57422180da01e403b81510b660ebc1d185a7031a0f9c11089c32d7e057417891cf00021abc27182ab269a4cf2110c3ad1426003c110825505e208e40da818d0d7e1b8c38195050de10956a478d0b036a197435f422185e6097412a81b50002523cb658d0b0c961abc30992e1089651aa0a8c5b3031e169c0c889510822000435781b502a200ac03b8221147e523c685872d0cba1afc12e82850d7a4b84447422187ce0ebc2088191031e0e8c0a8802b00ee0b9403c80010d5e2544b5f815d05560884a5b8c9b0322063c0a8802b00f201dc03a80590002254423482252c920914b158b5d0f2e) (ReplayFast.packedGroup 6 0x1d5c45b94bd2b6e46ac38a870f11ea23ec72c91510f7e2d742f181eb05b21c0a061c0450eae030c39540cf8e3e36043504001800206c4067806d001a0f2c3d1933501d203540768385044a1a2482e90f12ade55d472d885281db22cc096888881ab03a41c2822501aa1a2482e40e98f460f2c3de8739110603a4a9b83c481d3220c07881b8800306c4067806d0f460004074915316ba4cd400680ed0222040c344838520b9040e00682250f7a0f14a5e80f10d1253643a28ec5100659d48d1915d29364ec44ec8ced22e64cf49b1812f017e040a088c2252ade396c3de83c5297a53643a2880322ba526ca509173267a55f44c086af0207537446c40ed801a1a8439c88b301e20e1493940e98002033c1f281b10f360034112810b08364a6cabb93350d123b12000c0cf07ca06c4112806d07960bc413680d501da1bac3cb80010dba19d4282907080031bac13682f107961abc00080e902f2194432686591ce903b61f286d081ab0bc41e5957f2646191448340cf820603b40d887a307d601b408880cf0da2035437587970db9044617887a3001a0f2c2ee8111239252f4401887f105a1f4a088c7a30bba0bc4036800d0796078c0888113239256dc401882d1105044ea9b881682230f2c34e81e30f4617746a4826d05e201b40888b5d022639fc34985072392200c6d086fd10e9044e13683cb05e2573c34e83eb014610cc27e813f0226453495591b718f63d3446b93fe82270f2c34e82f107d605e416e8513048e5ba40a891bc82230fac03683cb0bd64a6425e841d250e446c0c193aa820703b413681b10f460fac036800d07961a8439c86cb077e177442983e11a3a0c0c1bc899716ba1fdc2f59299105a2dac40188a723321a7408984bd0a1103b60d887a301da1a844598f5501da1e8c0aa800d03621a8445980f10d1a0f8c09d83431006201c8d1883323f6470ca93815d032e2d72076c1b100da0034a5e80ed02061f4a076c1552b6e0034a5e87a300da05745ae814f0bc656dc2e594bd1162200435887192356539447a88fb11fa23fc09a813122a221e43df91c30ffa29bc2ad80c10bf21a1c2bf876f02e6068407681110f5205b4241417382ae15543d4847f02db218c3e1843082bb04ec0d887a300da00341e585eb1cb2097c12c86d90d8a200446c8843041e084417a80f1195e3e547644155827606c43d183eb00da00341e587bd0e0e1ce41e280f105ea0f8c7aa85cb078e1de440191a322ba526c0cd878503ba02fc35782af04c209c43eb93a8827706c43d1806d0796033c17a813a829f08348d5413b82761f1c4418889128e214a09dc00d02761ef439c83c50b960f1c6cd86e52d9e02fc94a9072827700341bc83ab025b1c641e0877906f20c0c8d585cb11ea23ec47f883b0ffa0ca453781cb017e0aa413087cf21920f8445a40cf801a1c1c36586f10dc6030ea6591aa80db0114006c00d00da06da006c06d0f6a003445e80c31176104409687430bca033a096c0c3082222ec00688bd061a284c1e483e503020e8c8bf82b7257e27241b5821703fa1182067c7b506360f943d186b3235623d447f91510ffa0b6467686bf017e3584396840f035a176c36840c380da1ed406187430f46251c35940c3801a22f418683c900da1ed43d186b31a7e5632006c00d0f461aca006c06d0f6a003415a83430ef20f1c1f580c30e8634744cb83790e3246ac20c884b11ea23ec47f85eb0a22432441d87fd0446098413193f719da1cb40e580bf07961e1c15440c380da1ed400688df00da1ed41e3800d056a0f841a18ced13b202fc09780c310961f7c89d841911fa240441580cf0d7e2eb41bf81f70259033e1e483c70ef204ea061c9d9025e33b405f83c9078e1de41f080c311ea23ec47e890122a220844158da10832033c09dc13b0e5a098c4fa885103960c0419b413b85ea104a096c06d266a4012067c5eb07d60ad41a186bf175a0dfc34481f70476072c19e901d0e5e55da061c9d9025e33b405f83c9078e172c45c878329421cb438686af2dca1afc1bf868903ee3d5440388230476072c92c400d91760f9c208834300da1ed43d186b3001a1afc1bf80c3025e033c3a18d1d132e46ac6b08419109623fc39685eb17ee14443fe83cb04da4bd42bd8ced232a02fc2ed40cf8d7e1a2435984111176057439686bb20be4174142812c81871acc06188ba801b01b43da87a30d6622ec00680c393e6539435d87190e5a05743a1400d8f461acc1e3877911760f840b6800d0e860c0c1bc8719235623d447d88ff0f9e20ec3fe832919da072c05f827d18f61cb2006c6b311760f8418d815d0e5a22e435d88f511f60cd48a887bf0186033c7d6812f117e05340a781552b4e003430991e10d0e04ec38b8585069905b63bf83cb0792103439687430d760de438c958480db069c396818507de06c400b818d00da09b42f7959d060e05f448a81010b7a10643a1816d0d7e3f9c28286891096174c2ef406d8362226c45d83db034e1cb40c283b9002e0fec42a8857240a468c8cc959d0352039c0e8884b146e1064a6985e10dca22941c5888f148246cc36782190e861c340b98109065601b469941d187721714a9381990e8604bc15c41a9802e226c3598de323be27643a1870d025e07420d3c1a9109606140b481b1002e226cace80e7034e082445d41a7830a)) (q (ReplayFast.packedGroup 6 0xe52207c10f0f92529a206c2172219101e324900887f710cc2be82750a7e12b404d89fa87df1e8400643eb8e3a1c5c56282a915d50f9e5178d06876b0ed4530913087cb29f45b294bd16d90f460c8818f12a10f260248112878343ec86f82dd22250efe2e693bc855f0f3c15742598bce09649bf43b58aa2153c7d743ab9642433a1b8c55126220dc47e243a388d216221ccc469085d0e56234842a871f11a481a438b88d2115a00ac47f00290e1623c801486f31a2c00a436b88f600521aac4770029022e0458014869b161400a433b88520052195c57f00290ca623a8014863f11cc00a430788e20052182c46f00290bc6236801485bb11ac00a42d788fa005210bc6870029083610b820c835f3dc40d740238bd6008a165c64b0c150b1e0b882ca83d7174c0f5406580ca23b215fc6270a550ae63248494856f17ac18f42a98f4201b2145c3bf06090a262e5838e84fb172c6c7427185161eaa134c00f082d098e95696db03a109662e685e7149614448b2867b0a82463400780ec848f03f4134424189f6165427b423ba50e144496d4239a70220fa118c5110b264a1c0b28274844728d42a8854f1ee9085e2d68f9d0aaa44b2108d10b22063e4c2b885531415083e7b48a350aa64202106cf9121fe154c883420993821d3c3809435095e33fa0fec5610ace13720e3c67f00fe071a0fbc0551aa60904752848520b2420c2ec876d210907ae3918dda83c7233c0e841dd988a2d242ac8c8e83a30a2425180148397094434d41b9a0de4e642628ee6835f3d347f182e2835b114c00a41a99a4622ca0b3c01b001e059c4e541a789421f8c00a418580fa4c620b9c18d0b6a02e40d7415d947200520a7c427002904b62e885cb078e468c8ae8d8f033652842d7901e802b053c00a8185029e00540ae8ccf035a334c0b9812d034e3334adb91c71919069e00a814f02e604b40ae858682e7053c00a81ad19a61dcc1e381b316c620b4401915d02e644ec6664173829e00540ae8ccf035a334c498877282bb053c00a81ad19a6172c1e3815d034e2bc406587fb110213020aec14f002a06b4669877302ba33b43fa87ff22a224040b9812d1b4206a20b9c14f002a06b4669877307e206cc5b18f5518c246ac45c817282bb00540a78ccb0bc206b46698773017e06e40d98b6302ba03240798c1f03960dcc0e889a5191907460a780150ee606cc5b181ad19a60c341e7801d1a7e563463041cb829e00540d68cd30ee6173c2e583c70ef2333438b85792276181c07441b9825a00540a781b90e8e332c2f087730b9e06b466985cb078e1de40d98b631b421f7c1f081591006201c402880b199a0e3c6c791c3113a45cc285859f0cb615743b384ef0de906e600a814f0ee634740d441ad802a053c3d08772835306cc5b141a7802a053c0c2c15d0ee505f60659598829f06d40a786131b021e8c32a414f800217da093c5111f8d00e61ee86df10aa215c8a8817c802b00540d9812707b60ee4200885522a23d5409383db029e0ee401c840110ae468c42d91c322ba0fe40c2859914fe2ddc5a58d8119da45cca508147165202fc38686af2e7e5b94373412780722ae409395f5167506165bb821316e1060620088550ef206fc2e5896310ae468c8a884211a7900e601c8185030200543d08af4830300e43e28180830b586c0c0c039024e29fc0a78d8116ed053e3d080148073049c00a8039029e1e84617414f829e2ca201cc01507ea1e841368181024e06145bb94bd16de069c1e781a9162a0bbc8ce81d90072209411c92788353061409380150f422ddc0c094bd16de180c42b91a322ba33b44ec94a122e6341c05f812f0d5e1c345b886072791069e5bb896316950616afa8181802a1e841dc81270302215cb3f8a7e83032bd409383b9125229fc1ee8eab02fb17941ee85b91b91049e0d980158c26049c06488d5030205f432a83b507f2100442b8d7522920c7431785c50bf221340c2812d002a586c14387e503471d1c1f941858c2601141fc8415024e0324b0d919f2b4a1f920c0c613024e032402283f907b20f7409687e52b3a1054073919e824f05f432a85f711aa0ed4309804507f2049c0c085f9030a1f9420a8dc31a1218bc42a86cf236648140d1858f0b1656420d1c8d50c260ed468488572346549c4268855240a17bc0c683f92d4602fca17835b0902129414385e12b2106162fb817d0caa049c0c085f90c2623541da918283030f4c46a83b50c2601141fc841507f635d442a885710b218bc8a891a30f7e1b3c8d995271b721c3442683ff1bb21c8c6a486eb24961ad446682870c1a070439e8d9d1ee61f92093c17d0caa17dc30983d907b60f7409685f90fca17bcace80e7024e26ac317417d8efe05f41ee83070fc905f646a85cb0efe0ed43098045080e16ac31792bb0802174435788571b1e468c2d7896d19d905ce6468c1f02db539c00e415d836a2b820abc6831d1d055639289e7150105461a98230829f1f141ee83bb22ae2a9a09dc5e307ba0eec3bc8d3d0802215442b9151037e468c0d18ced02ae02a4079874c825b04b465481b510e904b656a812d2bea2d62096c1b310e9044e225971f089104465698ae515d64554562410387ea4f9a076d1710ca6183c1ad84ad089503a628688f511f64f4c7b040d581aa1e8c00081b1019d035620887a30002) (ReplayFast.packedGroup 6 0x3403687a7002e100c42b91a3021217bcace80e7233e02fc06487572a4e1c3c28785471635005603b8017050e100c42c87bf10b6470c43d83f10a0e06b410b81f9082a0cac37a873d0d5e005436d8425052a1e7a091c5a9210e4ad2084c00d0f4e048c8d99123050e1dfc00b8077068604241ed8168821300343d381232366448c38686cf002e01dc20188590f7e216c8e18857234601b43d78917043222d4ace826f12e20424340821713ba0ef20b4c2830805048e00b8077001a100c42d91c30fba215c8cc8855240a20bc036834302460f6c07a823d233e045c13b80050dca554c37a86f30c6a496c16182c511861d5c330826700660a2a091c077002e003403689170806216c3ee8857116e0f14006807701920c7408a95a5116901de0fd87a700da1cfc00681b72b3a048c014816901ce0bec34683d30eee211c8d991230fda0dc46ec8219021201dc1b787971a8e1f5a075c3d30d9e46cc6dc80ea83f701b439f801703f61fb40b887550bd63964404952722f21fd41cb8301072220bc6be83738d46048c0db41fb8f4e01b439f837106e6003400b81b72b3a048c014816901ce534c35187130d1a1b943bb8847043200ac03b836f0f2e41820fcc21706561dd2017c0f526b2216c8e187dd10aa481441783d92aa61b94161913d022e0454379824103f207ec31a802f0652024c3e587d1101e29348128a1484df26a4297826e88d3181c0d344578d1225c2229cd3b0e7a4faa218ce13060a41aa217c31f05ba3832216c5d11b6d05ae0b5877688571a7c508442986b65972096c12d1005109e440817c883f107c77541e183c22e942a9854f1f1910865e7871717a9107e77185511d31107673b8de105ae39e21f6c3ed0eca1d7476b43ed9e021dac76c43bb9cde39e41aa8e76818700043d180c30e4d0dc67f3880886cf438487e83051c810d163d086d910720f3c2c6431984e609b406d41c18666052a042ce11063e41d2030cfc9068a37cc02f82d7063e0e147e5810d1f8a3f0c338926480bf07047e083451be6017c7d880611f8a19fc02e8f471f921dac3b28fd1010a3f4a0e0cfc906ce0d146f9831907760dc47e583ed068a37cc7e484871f8600d429b80931fa21f3432388a30746147c9c687a103810eee11283451be60c641b88fcb07da0d146f98fc9090e3f0c1dd8fd11aaa14941f3c86911460e8a1ddc37125123f2a1b8c3bb1f910c6618c8fc4868b04347e48345092e0f9a1a2d5511f920d147e283071f960b747e18d4f057204342628d67082e0dc45ae44178bce3b9a1b8c37126610d16976810d17da3f3c7e486711f960d547e18345083d0dc62a583711f910fb67e483e707da3f241959503082e3d1c2a88fc5091e37cc20e8fc10ed63f443d0938d028e35fa1f6cfc906ce3f241f68fc10ed601b47e88d7f0f46005a20fc6ef1f99105e0c384171be51076905841786323f1420b8df686333f2418c831e882f0c642338fc48633043418c8fc309220fb67e483e79f960eee3b68fc083831bfc0e043199f920c641b3cfd30eca3f0218cc4510106109424f866f006a01847e48319044a1a4429b80931fa21f2437f902d06ce0e2c33187971f9d0d9e7e4854b0aa21d647a383672b7d0c662288083084a127c7e492891fa21dac7e041c180da1cda0cbc00f089905ae045896300da1d12045c3b507f2229c0368017001a100c42a885710b620bc90291a323861b242e9816b06860fc428289170fa617bcace8a3701ce0a1c984808302e61ac40b3826f0b7a1b047f884a1011505ce1ed819682d7227c1fb818d00da1d1443f830307b200341fc80170806215c8d186c910b21efc42a8841105e150c1e9816b050e1d1cad5814d02a626cc073817306a602541d886b104c2554c86485910ef6031c06083190d0a1c6c0e04173936617bc1fb818d0ba616d40b98d010f3e4f94259416b94da05ac35643b58e2a0ed442b915d07f20ee41dd837d0706305460381b3238e2cac154828707ba30d489d818087772aa41dd891716550eee0d98714876b1c540d983b92cfe2caa1bcc96b06f242a42aa90c086f3154435e4211876a08421aec1b5001909e66a8931305f2219a09bc1a5026e2d9a11ec58f0b16563a0d2c837034a2a0c2e5823d167e09e48a58b2c84f308f459f83db077252b411e8b3f07b6172c1dc81bf13b2066c09780bf1bc62d3c0ec835c847b2a0c2e583b9037e360459682ef04da08f40cd80bf233a258c5a7423d837e1dfc5418d81165a0bbc2e583b90ffe24043c294c50d5e1c344938574837f20dc3d08a83163204dc5b383b90776583c5bc81bf165a0e1c5c285cb0806215c42d91a322ba208c8e1819b298a02fc98480e704f2021c13683f507ce0de437a8bfb04790f9e1fa88370bd206fc5968b1909fe23242ba95770d12539c4a88e3887772c6409b8b67037e2cb41c388370bd20ee4541808301160eec5c285cb080652f442b885b16f2468c8ae91c30b9e13fc0cd94a1298a02fc35785752e7e23248d884e9167e1b6c2d984ad07ea3a4c6c88a2087771e8441b41bf826e2d9c41b8b19070e29a40d2c7a1170904de0da88368043004c0108519004502be2f185cb07ba0eec3bc913505820cfc286857911ea23fc09b83e722a206fc3fe8d9d034a33b4057810f09724da20b6c3ed02d90b06160913a882b085c37b441391c2))))) (q (q (q (ReplayFast.packedGroup 6 0x5400283d9118e220ca938817090204045ae400580da0fe400b840310b21efc42d91c30fba215c8cc91a3113e0fdc4548015005e0a1c072848101ce045408b80c9018e030400281192a4e205c445870f23661c340668a1512e2115c0988006823301b43ad8741060a17148d981990e1a04cc4b88457150900be2ea806d07f2005c20188590f7e216c8e187dd10ae468c44f83f70bde00540c6854b04de00bc441874703f2054c21981eb02b61d5c06483c3022a046409780f5010622446c183c5093e4eb4394878d257e1a3cabb415b886607ac2ea806d07a646cc3dc84050e0e545c051868f093d054e0368741060a287caef402f8baa00bc03683f9002e100c42b91a32a4e21643df885b23861f7442a8841113e005440b888b0e8e56ac0fc83f3029a054c0ad80c9018e03044d987ad06e2039c3e583d3022e1ee4049402f913e152c137806d07f2005c20188551082481442b83f7115200540c6810102c2059c0b991b30346032445b802f0e8e18720b9c303233201b438687890f1a4eb41d88261019a16443d8812f017e57642cd84c5086606b46de416787f2005c201885b23862154902882f113e06743bf8173083505860b08ed48203152c13785e10baa0fdc2f7818d02ce09dc11187890e461ca46dc817907d23a4c33e821d0202128c28a95010b6a4d0c4bc84a5035a294a251c275005616bc29a8582844709dc03691b3044509de2f785468447152c1378d830a8a141c0d68d4b04ee04320edc079110d02e6749817f0ac9014605c80b123b500868a9825f09b2116437686ab25861d54a998223238e396436c83f10042179c0d98171237617b4a4e95a70146181c085881509ae012c02881db24c20ac4950947d094645842ab4223802a471c72c87a70db2236420882228947590c00f899a841f083c2f985f089430b5c708425f84be136224ad0ab0572427a12fcea504bd120e1ee8a9d01562a3223fc69b00824732076c1d101da11ce6e28dc705ae344a154cad915860ff456f413b82760d74571413b892a11fc56482a915fa11cc54087c51552130c54a8387090604ec20c449588fe2b242398a8115ae0df425f841909060aa457e4483877211cc540946d10ae0f7400691a112622bda23fc00d08e62a041ae8ae307ba378c3d08afc88fb0f747fa447b952a053c54b4257ab7e010412b447589d22fcc2739435095a24f44c64309801a11d420c835d154a0ee423d8aab0f422ac489d95b712022a8442f91c7061111ee23a841906ba2a941dc800d0f4239645588aa3126258b223cc3d9146111de48580410d3511d623a835d154911d61f78ab12c6211cc53a83dd015e0602239c1b3001911c6064800c88d71f4c00a887e883722d400a8888882b09b45f582e2820304049724015836200521b8c75726f21c3a014c0290e250dbe17e81fa86cf477491d43058e8234dc3ab424b835a43fa111c00d0216106c764420f8b4e3f7a017c06d0eae1c4c4618015005e1caa101c69b008240220ffc5ef0b6907ee111820e83ab094c12582e483a7173c96441099dfa1d7c77d40418c921a4423580410492092c75283708083192c235810d0c92191432386910c2a089408490b521b6447c81f8041227220348b681d325da0d0471d8eef244e11f43cb803083a711ac32281090c921a441b7825308e90426235864b0c92191c348847325361e5c15a810903aa074c20a41d5a0b2428485382530609074e0e9822503aa094c2388367101a0d2c334946483ab1d7c84641d3a116094c0fd410988e64a6c15a87970c9611ac08686490c8e1a4430a8633044a4bb4b6d918d2712042482b854b00b20bbc10181ff1032206c40788ad03a6075423c90b71ef642e433486fb06a21d22101d01920861d7c82241ff83fe080c33490b906923e6a239c64b08d6043432486470d221854319822508ee4bb41a0918d27120424239847b08fe11f47688ef121a23a6223fce03070a40ea23ec0651c7a0e14888447ba04e43740328edc88e7206440781d508e62064407902504f607540e984791c360e14858447986465afc73e44778c921a4423a8253086111d6834907505ba420a239d6ff21410dc61b89068882b402c20a82531c0511c6086810903f644e485090a7060b0c1470d446f873a486a236c46f08d9069635b8a5f234203cc0d2446f88de38ac16e8e3488df0c7c1c290d288db439c88183051c8d11ae3488e9c886310c486b8e23063e4332218c431070a0c1487944319c5e0b7471b436f86de436a20ad027060a40ba1dec43120ed0e5e2b2930a86e33844182907486df43dc1828e3a863b546c89a42c3876a3082145d1751fb20a0e30a807780ee00648c6426783a2099c27342779e560c9c87d426790ce1a9431442418c0e074210ccf4f1bda08a47ae41fba1f638fc18290de83d34c04985879e82d746e402d416982d2439416b90ea82d30dac1c29126817702ec2da4123a21e445c18390f68213043492780411c4503aea908e6c80ef185c21f84b2802b003400b8077002a06dcace80e71356467c064816a802b01dc00680170806215442d9151240a470c084801522a60b1c36d86f509b2114434482412b4a13d200ac109002e01dc006840310ae468c3d3806d0772245c00a81690b7a03ac2f781e92b3903ae36787bd2a4e06fc0758433024505a600a81b700ee) (q (ReplayFast.packedGroup 6 0x56c921812702ba179435792b304d6336c990808b2942028c42491530741049e0ad804f0122490c09385590bca3d0c55b830904da057415b83f504d62bac99081d522a627ac56983e11091049e02786af02fa21f444291510ffe16fa07fc7891d0a1b5c0938147079e0eb4153829d066d024604895f5009d024609d804f0ab217940ae92b30dae1abc0488ac107ea03fc09391a72486191413593210bf61eac56f80e70e21049e0b3812681ff0a9c04782ef1539024625385e50b920ee41ee816713e652847de88e30c7e04bc424850b051210943f8831b07be1d54154404f82a6056c357804f012229f409d815d094e1014544863f13e6109409783df026e469c1fe4091809e054c0ad86af02ba0f94048840b16fd024620585cb12c64aec5a691c715d9013e0a9815b0d5e013c53e842f02ba1a041798b6c809f10a40a986af009e057454487e113e604dc09c847914f2471c53d404f8852045c19a815b02ce10bc3228457048a116422d92b1264202442b7804f0b6a08f41d483af23b209543b1960305460bb404680ff2c11013e0c18153095e35e44438b89009e51f40ef81ec812310bc19a84290c8a115c12292b1022e1abc0b38467031602440bf85b4812302448154245822e059c24d84cb09c210dc12285b488af059c0c388cb0ad910be2148167066a054c0ad854b079211642178189030e1fc40518489078a1d54b1c8caf05fe12ea217c16703a2138421b84dd048b0914693442982ce0cd410f83c9084e11cc26e81d0884f059c84d87f087934b740c381a6843f059c045847f043d0cd60a9815b0d5e059c28585af0b62144428b84270792097c0ae8137066a2db41a682170e2e44342d2911287e711e453d4335826e0cd41f98b60866b04dc2e1960111f6225c19a89f3017e04bc11e8425273210a419e8575069a14b2213c1530a2204dc0ad86af234e10140ae83e507fb106c20583fd16fd102e065840a87fb17144f9894d07fa4aec0978b4d130e2bb220dca8913e60ff423c812f14f2261c53d440b9d9e0cd43fd8427151110160ae86d687930f2422c815b0a2e13e42888caf2522157c2d885a302ce0374322960901720becb5b43c98a32145c0a983c90936069c2708437080a05bc2b18b890816105e6578c0b056e042a205c5af02ba18a492286a723e606ac05e44058792054c28881370a2e056c0c583bd025e32bc27c84d9080a4f7c54444058b8a4f7c5b683b722922cca1e4c5110b6216bc0ad8189030e028c2b883c91fee1264327815d0f32136425e894b04f21a9c19e815085b72b2c53c8ad1158a0f7410942a9a2c20aa45d783d905b50fce1be834d21610f7e28882648793191441343c582ce59b21e1c1a703a2193c046811702ce132c73284e1077a116c21b83e9005618dc35380bd0e0a042a1dfc48314e50ef62d094548763022c23f8c96824f058409343738276251455d8ab30e422b021b8c0e10166453a1b5c1310f3d0d160b3835a862b42c485082dd214d0c1688c9111060e43e2178d0d721e60bc48864051979e33741bf825f19590006028800084830904000430388ea0002171ca990001074e0e9800084cf099c00042d98792000213cc27900010b161a28000842308440004277877e0002132d3150001098620b8000838f071c000425984b2000211ec8670001088e9898000839f3d440004113822600020e6c861000106de4648000836b3b0400041b3926200020d8d3db000106a67638000834738740004199a2ca00020bad725000105ce930800082cf179c00041618b9a00020aec7a10001056e0da800082a706cc000413589fe0002099c605000104c63008000823317fc00041178b9e000208ac34d19a90406080906b06d6384a081c6070001040616b83551c1903c6081800081df0fd423b40e58002173c33686f90bfa1bb206ac6150899033e5468bbd297a2eda066c0732631031e24f815c81870b9418a82e28183108c11a82271eb902b62348000801b288c000c0010019022e34d80410d2502161de8085085e419a022c061008a519a042c3bd085e0e14707406da5664c82022c227046637fa017c94b046100a6708908305ae0214b6d9084802f003c9864015a00e08a47064007810e05d2002c2d720f1000600287a3000a10440028017002a000400380cf005e3604adb870f00523964205402f802e00540028001019e001c18d8727019206a4abc85e50fb2454416c81cd0d9500a60028017000e0c6c6c0802901a9005e00b87a30009005e00280010362005c06783e12b2a030a014c5e3000a000400383e301e25364401915d23561c9c238900c802f214c6c0872a800b00141b981b707ee1e9c00a802f0ba6001401483d310de0f7c0038303031a0ad418d88a901ea1b940b080170de61abc3ca93ad2be60984162853d106a16742cb9108802f1b9407a8015005e001400b87a710de0f7c0038029031a0c6c45488d111a620bc90291a3058a08f40cc826115e204bcaf9960d0eed005e00b85ef08ee085c28390b2805f00143c54007800a011439f80070f461ce2003c045000a1cfc0008d810ead00161fc87a700da0fe445480170806215c8d18af110b61f74414889f033a1dfc00287450116226423580c90786073c2c8811507e604d409880ad04ca03bc254400580da0fe400b840310ae468c42a9205113e) (ReplayFast.packedGroup 6 0x19434d8103013f02dc07690d880cb019408180ba80cb040c04c863100ca028c12f809f030e06240ad804b017a4d6c2b892dd14364e648b88bf300560cf405980d702ba1e640a840bd81460264318809f030e06248c6825901a902ee02580650146061c0b38d99084e15b204ec13701e62b2a032c0650146140a032c1890146027c08983df04be061c0ad80bb00ca03dc04e840d022a0d3465c837d017a428207bc3df021242c479880f7033d04261ef811501ee42841d880bc81ef0e0c27540bb8312028c04f8113027606241ef80a304be056c05d90a121ae0d3407b8ad881a72d3409b8b65175e2d6a05dc065014612d4486825f029e2b6405d8253017a034c17a80f786fa2b92069c4b501c22aac06983ba81770194051814f096a243402580bb01c22aac22280d305760eea05dc0a304be2b6402580f7055a02ecad840f784a2076456580bd06ea0d7457240bda1660d5485840bb8166012c1b882ab15960f2c1e98ae511e62c0a032c0a3096a243404f8225009601941298251155a04340dd9069067602ec13d82ad0c1256ecad89623016602d41b8880d014e0aac0a583d3017a3b447918187021e3dea05ed0830eca1dac36c9125078204cc2b240bb896a019412980e125e50196051809900ca12d448680bb25be02da05dc0a3096a24340328099221a436416e92df21e9019605184b5121a012c032962301960eea032c0a3096a243411280bb021a02f40328ea505e202dc076c2dd21e9019625a80ed06aa12c488c903d00ca3bb2076c4b52222007c81d8eeb00cb0384032827b2e4502f686e90db0dde436205dc24d247502de178830706aa4332055c17126c2008204ec077012319c4045407780ee500c03dc077005e012c0b3815d00f615c42b581870a2e1cc419e809d0d364e64048409d82ba059c2b585170e62126c9d28bf325525ada03dc15d26ae19bc23f86952b4e028c0b7807b09350246127808480f7059c2b1938d067a4e9407f850080ef00bc0a1804b02ce06240c192dd0ae2168c2d785b10cde1e5c1d8849b0c9215dc488844f027a36b4b5f8bf2809f06240e8404d82c209dc2398011098d00be288816102ce00bc026818903060514943935b0cf6013c10f847301da15940e880770399013e026818326b6059c9438145028e0624017804b08b6189402781d1087215da027c1910cf605849b681a31afe34a41ff404d805e1444025819904ca194c026843b009e4db40d4935b0aee2e22027c51104ca01341e484890f8215a40c5404d8a2209940cc802f02ce087c16c8277079211cc008800f129e0d6a017c51102ce00bc9d5819904ca087c2208231079219ec97680ec805f14440b081670312060c0a3813f250e00bc85f843307f635fc0e8402f82ce0624288821f08e60744130843f095a00ba025c167012202ec0258511217e5ba40cc821f09ba0624239404b82ba0066025815b0122006436680bb0c8a193c0e88189030e185497695a705fe1024845404b82b6024400c86cd01761944322864f03a2062419e804d009e12641e08cfb230a458200cc091003212f4025879d00f6036404e925d0ae208f40c38437080e069a04ec1532c42024406c800f0026004436380bb0cee02348c686ed17ca254421b839f04e2078a03dc09102ce12f405d807b011a145cae0812680f702440b38117097a054c92e856b0ae2399428b81d51711012e0488167022e006425e80bb02a603c48f9810b074a021c5f28caf00f639940258c0b171203da03dc09102ce16bc265925d0fe219c40e8404b8032024406c815b02ce045c25e80bb23e60f5c1d4815301e2042c8a9827b00f6013c2da823d09ae01242b0804b048e027410d811101560b6a04ec04b013a1d943b59124813b444427890f280970fb40848ed2803301ec0ad809107aa1b4c8e984ad0d4e454c00c800f016e027405e805309e6012c81540bd8122045c05b800f02b6454c1ea81532c4202743cc832f2532095417f82fb013e0bb40c582490ad20f2204ec28501e20bec910809c816f011c4c28d4b04cd0276142809c8033056c0b38091022e12b473291530d4e0f5414280b702fa07cc94c83f50f320bec00c8b89005615c40c5953325d9006614280192442027612b932108c101ee0ad8167012202ec02781530d5e4d5c8e382bf029205f404e801903aa0a148e981df017a039c0858e930ac605fc0c480a300f505fe0c5812f02fd02f636986a723a60a142d885af02b602f492681e505f607b42af838c83db126c24c80a3264107960b38091022e02e41fa82e905da1d8c24c41df8176022c8c693cf062a0bc43b583c083ab006420b409d812202ec0a482bf26ae2e24015809d195e12f407b409d812202ec0a4935700562e240ad817d0b5e0afc8e3804f02a61abc06d823d279e54cc4a8845b03160f0c09792d3013a039c0bfc17f13e657d46599505185105fe4f98aeb15be1794388409d813a0beca3e830913e618aa0bec09102ce049e07f81268293050c78394e1067a1b4c2568278824f059c5c4802b0ada116c213821f279e074207fc117032246d205dc1670122045c326878901fe4a4436c92750e624d5c1e78517078a060c0b7833703ca302c01586d5035602ea07fc16701221e24326851104621d4492993571d4e052413a821f00de03b2048c09101fe469a048c091009e))) (q (ReplayFast.packedGroup 6 0xfc02f849320761db481e40639e221db4789405f830e019400180510ae21d545ff403f806e000c0c3806500a24d6c15c81890a9600fc02f901b1e4a3df485490bb17fe046c034865f068602d202fc18700ca000c0288a1b007e2544053803725ba16c49ad82b90ae210940c4854b00be125480e8f271efe1f545ff811b00d23f741a18d6f037600f4582405f830e01940018051143600fc4a8803725ba145c2d8857126b6017c80b8bff29c60d9413995e90ece42b202fc18700ca000c028803f0926012c50d8951006e4b7428b85b10b5e168c2b8935b00be2ffc03192e92481018ea71827306ca19f40b38435122244bc0c992eb0ece418a02fc4930ece4084974830301621e5c52a403f806e000c0c3806500a24d6c15c825f17fe406c80b8307203900de0c38065000601449ad82b9006e00fc02f8063060e06d2031c05f030e0194001805126b6286c0ad849312a2012c24982b900c64ba4921406383a6035c17f905880bf00fc335806b006e061c032800300a24b742d1935b0572286c0c4815b0a96017c24989510716012c439887724d2207c3b5876d00c60d244628d6f044e3c6c7a08f0b25d25c1418140638926014496e85a326b60ae47d492e90606035c17f8f6e80bf00fc01b8003030e0194028935b057201240c481530a96097c1839511273245c419e805f1e0a3d3c7d48321044e2ee202fc33d03ea0d2402f8227041e0c94785405f869252545478b1101e63a3201fc0370006061c032805126b60ae4024818902a6152c01f805f04be54449cc9171067a018c0338f2f1fd6441411381c880cf0d24117926f151e2c440798e8880c73c0c7c88f4b1f2608bcb85405f807e00dc001818700ca01449ad82b91436062424989510096017c3b68f9080bf029c24981bd25ba168c9ad82b90a96019c1a4876d1e5e046c6b787ef0ed61eb4882803d25d20c0c7f580d71aa100fe01b818700ca000c028935b009210940c48f211ef2125401f8493214d00fe9cc91711fae42b411581c8806f01940018051030e062401b803f2151014602480730912029201fc04902ce152c01f80a500de01cc15c917121fe1da4881403f89120d8c7c787e91e5900de0c3803702063e5a01bc003030e11449ad82b90cd601ac0fa804900ca06240a9854b006e0d2401f838b04be54449cc805f292a01441138ff880bf0a4c9068e8a807f0d240fa887310ee49a440f815f040a046c1494037820642c2001c1030006017c01b81870312054c2a5804b00c602cc887903b1e623e5c4cc80a90c76019c6c9801f007e046c3d9838e8167018c0018037031201940c381530a9646bc054d03b22223cc47cb89991dd6019c332811b057a49ac0af4063830e41fc46580a880171e5ca1a4003831201940c38bff04be000c26c848f07be05748e387970db20372001c189030e01945ff817704be254405383d10686017c01b854b00063cec85e8fa1222212342b891010cfa01a40594003830e01945ff825f006e000c247848d0096491a001c18700ca2ffc0c4817704be25441e8834300be00dc1ef815b0a9615c496e873d29c619f41b2835f0e9e142c2d780630016000c8548f2500d2198c08d80b5a4f60e2a031c273131249c4174400b859e3db2001c273014e000c03180691dca0b3c83b4003868602cc7968663071621c443988e1101e49a40af800b0006047405a8f090c8635741cc84b50b8202dc79e8531225e224c326877d08563ce205bcf090e1a0c8c19e81d704f603840ab8e52816b4d5405d40b3807e046c0af87ef24d21f9c3d688730f4a18440dd838b1fd2090c88140a98f2e15c202fc0370206435a028c22f292900de03281870312054c2a5805f006e097c2a480b300a23c7c7bb901501520d4484d90a48153019cb318fd50376046c03980a5008639a40168d6f0fde1fcc3d6881d01523b34ab5853b056a428c332820680a3056c0c4806507be00dc12f854b069a0142059c05f00e6019401b80a50086097c2a49663030e062405980b7020602d2028c051070e0df45e240b586aa097c1ef804b09ce043405a8f32816f232c02f40b58a4e0c8405a8e5f11de40fa05ac22708f62f7c5e280cb0692395a059c05f119600dc1aa81b4806f017c03281870312152c24780a1091a012c01b80b501663c8a05ac03700be1234850403780be12341e880a1091e01940c381890a9602dc794876d1f12046c05e9029037a0d240338d6f0fde1dac3b290ed21de04cc2af8565019e1eb401b803d1ce63f9405a81c526c5033e0998189014e25449ab815d0c5902f62a58189030e017c247848d016e3ca403283d10eda3e2408d845900e60b241a1817712a2029c05e8ee111ba018c3f7876b21da090c7f281bb007a1eb205ec48f056641b205bc05f0eda152c0c38065091e0284246804b0166062479940b38a4e1e4401f83a3114223843f383990c66190c31d8fa701663ff202fc0b700be02ee081849881674a9c18d81f080bf136405b80a100ca125c0ad81870ae24b742d180772af616c450d89510b5e4a2402584e303120f7c0a98bff0f2e0d4c0ae87990176588c07080b3051e4ae41b9805f017a3c74067838703b902f675d96fb01e606fa05dc15302b602ec075813b017a245c2ba80d2817b056c79a8cd4817702ec05e8227021902f62db838304b902ee3b59042816f) (q (ReplayFast.packedGroup 6 0x366408d88cb095e18cc06d854b096a089401682ff00c25a4c70c80150a4a0f9c1c7411b844a3d342a487551271008e0238089026a089406c80d7023604743388caf1b32052c7a680230a91052e465813525fd052617e814587ea015a08ec11b01ae03640238089026a089408e80730056056c0c4800302a63d34066849d223a015c15183a51b3257fa08ec11b023a022208dc22500a2011c0448487022e036406b84cd02323d346f8411982ce116c4ca4097822e0fa46579708808f08940448047026a045c33884870c960fa425685fd05f208f2023c089026a089404b80730912011c00192110c2a07bc089811a812f056c0448135022e08940e881f7086a10dc6a8886b201e36ac04b8bf327aa30dc1f486770cf6052a089c29d053605ca046c3e91a8e07ba044c2250112598c08940898112024404680030227022404fc0910481023675292ad261615cc0ad8287013e37e4089855306aa0b5c7164089844a4b5c1128089023219dc04681450292195c9cc8dab12ad05169808167044a0144752814510d606e208cc119028b3a9411280511be104660a284c5011208940ba865700aa4cf40f78d4707d219ec08c816704c2164c333411982b648641128ea505fa015c4bc83a9023208942628fd906b659c20a2c089044a05140a48657273236ac4ab867b029f10440a5c0f105f9052611280511d4a20c20a2c22500a23a944088df0828707f42b94089844a014404484d302450226044810324750226752822500a2022432b88e481134b7c007801b2602059c752822500a2113404482df1dcd0236327808c8247048c842413d827a018411982351c2904f603095711c1504ce24d8430824f054c5b241238942420a090c11724220fa400d84ad2acd047609a81d080cb0194081811a80cb056c08e81230a96048403241238a96048424b8187069d047600182868237420c90e9084822737e410c85531c9641441149000806f085c195803682230cac849410f8dae05541108e7a82131864a6a401783a2005c0d341058cda022c0c384b70d3104061fa86e90c8a18a4046829705460f140d740f787b62cda076c4dd089d03861ee80e081d705840a3966e81c3084c0c040dd82c209f206ac15314f9034e0c38422813f37e404f82d70431033e08b84e8817b059c2dd40bb86f62b4c5488377158902de09b8a8907e629f205ac5790a1a278a054c0a9221902ce09183050dde491c054d0f50aa23e6204fcdeb1bd20d546f6409d85f60132044c4ad095e0fa422e802a80b735748f58d9e80af0bfc4bf82fc80a710d40b940118022040c029831f221d0046008810321ed014e0818e3a802300440818e3b070a443a008c01100a6015c752805b013a08b4752904d022e02248939117098a027c01880a90ae62d742a98fa6815302242a581670b6a15847d383510386206c93494750eba3cfc9c29132813b4ac402dc053012243aa008c0890022140c86d4011940a059c02d81130022003c8c6894f0c2a111c1ad81cc80af014c7148e490c9219c402b87b70895015e32480892db63a8c007844d04c2131471d405381121a040298e291c8a38ec02b8e4d270a379c0538117098a027c75280311c1202742a58167037216d4175856112be37ba053c6530f26112c008800f140a253c1a2409f822e13141cb409d96ba15cc2a98dee80af1d9c722405380a6015a02dc28b1d59014e16b8681221e014c6a691671a9a41242b9930b140a48647cf803109aa3be40e1816b1d01014e16b910f0112059c0dc8ffb046e014c0b085110b6a13141418eb880a72744752904909ca3a040b3854b0112045c26285b50aca15840188f9f06a2070c40d881d24d249dca3a805b1e723be402980d5068101be903845f0c2a065a02bc68102d10016002805680d73a9420a400580d60c7c002406b9c1e0c1c70a4057a11e384c1949076809b0404836908f070a3852019c3ab0066153c2a88f8a80673a547c1401f8206013400f8033015a0124225865324850136026806b00ae040c841406b809a040c03480490896194c0819242809b040c21881a720de4c34008800f0276040c73b810d221e420ca8f828108220b0c34d815305de0412019c6491a9e41bc10181031c6e43cc73b810d2222443c140863d0cc6013415692af08fe40ec88a8033069642c2026c0cb0611005e02680171d4501360358a050a22059c0b084730b6a0a0c2259175001e0132035c7eb088e243422486150f6e069a034c09f05e1019e0fd828680cb1a6c02091cd030e07ea031c1030cde445487e831f1c82015e129869a807f061c1bc403d826203ba01bd04722520af477b4003830e0194001805126b615c496e8a1b0b62145c01b803f007a015c4a8806320620d8c5ff94e306ca09cc3b495e92205018e0328003030e01449ad80571436254401e803f006e4b7428b85b1057215c40318bff29c60d9413995e90eda1dac88240638eda40ca02fcd51274a035c0e94057807a00fc01b8003030e0194028935b057201240c4825f273245c45ff8fb520723d5c81890331e1a08d40e4403d807e00dc001818700ca01449ad82b9009206240a9805f00c6019ca88939922e20cf401e83071d663eec82783210a52027201ecf5b208e3ac47dc811b037600f41908639046a204c5468057161d019e0c3800300ca01449ad82b9006e) (ReplayFast.packedGroup 6 0x16bc4488077002e360461081d1010625449c7829080c702245ae8067003e147c09d8cdb1b0230841e385cb02a62d942f18063195634741f0807b191e0a240468bcc80c702245ae801f0206054c5b285e300c62f34344813b002e10e403b8cdb1b02308409880f3210a3bb417e82cf296205b41e68c8f267a1ccc48d4089803e336c09d8e59036632ac4018153105a2d9203bc067002e007c03b802f09220f7a03bc0771956019c00f851f0276336c6c08c21078e172c5ae808902a62d9468e83e10bc6323c144808d83b24bda044c07719562f34093807b86fe1d1c00f81610276336c6c08c211a3a05646d09351191e200c4028301079e09f442285b106ae0254631407780ce007c098815307e239645b2821d16ba178c03183472a921a52033c01f19b604bc0a394e50e32323a031c15316ca005c09d8cdb1b02308426180a301c6323c63191ab07c6212200bc01f0262005c23f808b0406024400e92f919562d743a3832b00c6425a00bc21700e20cac5ae8003002d007e66d83c70b96335489a88ff0ffa066c05f8067042e045400f80718206443200fc08b01224acc00f40678276336c2e583c719aa44d447f87fd033602fcadb8c8f27be04bc6c08c210262019c165807119560fc4261957680e3054c5b2813b19b63354a65913480cf054c5b2813b19b636046108cd52b6e323c1e7913511ea45449ef812f00ce4f5c4168caa80cf04ec66d85cb078e335489a88ff0ffa066c05f95b7191e4f7c0978d8118421eec5a087bb0276336c2e583c719aa44d447f87fd033602fc6c08c212b6e323c1e78bcd1aee079c446883908c20bf41fa918101e20f44168886a80c32f3c3f08bcc80bf29cc54e8a9108aa2a5a00bc503002d016e09a802280ab05346dc82b7078a0fa2028c1d1019a1262024d38d1de5011e0248047060e0ca468a40499b9a345c18f8dc0808f36fc16b8d10808b040c034402d82722b12011c0150c32089408481a703c610dc011802d11ca045c0e38f4d0a92354c104402d802a186411281e3086e045c11282fd002a04240d38619026237c47a68d5305a202e2011c0150c3208940f18d51005a0bf414683f5004500b600a8619044a078c08481a703ee403a011c619022e044c6d5881105324cf427485b324f100760989666802b00541128023005a04d40a9801d093204cc32582bb07a200fc9aa80470226412c173401d805a04d40118015044a015499e8d51079e00740438045034e026c1e88d19012a011e0ad822505fa0192022c01502b6008c32b8055044a35440168433003a011409a8097267a01dc14386730cde19b41128131043a05241d480f903f62b9c0764045805a10cc0118225267a195c08b813502b600542668dab00ca069c02283a9026201ec2da828725a6147409481fa808b00b409a8015044a008c32b8dab00ca069c019c1312aed00760168433004608946a8933d00aa195c09a815302b60054004810b003a09b401981a70916011402f8107235a011c954804905c202346c885a100cd01260c58a0d0381011e136811709d20abc2d982d306665922022c02d026a054c0858023044a354499e8009003a00cc2458015034e2044657866d07ea473a019c117005a04d40a98023044a026c6c9888709d22044032402d80460054112802d1bf61a6c056402d802a0894081802d0d3601a2016c1030046056c00a82250cae4e6434d802f015a0a1cb908187005a05e43cb836e805b056c112814900c9008e11280230d3600b401180330c46054c1128071268219cc0c4815b026a028401f804505fe32bc6058d9902c50116032802c806700b40198064807f00048ad4033805a008c00a8225020600cc01f866f02b6000c1438043830e078201fc15302b60bfc01f82fd07d232bc32484e71b260512019c15b05fe09ec0018287096a1a6c33688db021a0d1c3cb8187006608441bc832300b500fe30b861f095a351c363970111b6088a016c015005a008c08182250d3200fc0998649044a4b4c0a7403f82661924112927d008900b60118015020604cc32482250d2e19cc97f4023802a008c01681a709aa031a016c18702b6000c143802300860054112802d00e2029409a8499021a10d4270803f06f219f4a7189ef07d24d2c8a38064807f01c40ad8003050e0054112823500ca083417f91470cfa24fa016c423008e00b2011c15b002a02b40018287004600fc0c38423008f08d41178fb91e8a3ed201fc0ad0006056c14380d302b602b40018287030e00b601680c1044e411c2a89032805b3fe47f585511e9d008e00a80ad00ca008c00a8135093210d4056815b00060a1c11282ff012e043433e802d046a00fa016c15b00060a1c0c3820c80470054056810300d20434024972d135a4b9a00ac061008e19fc112802d00a2022400a80231be101860ad8089005a10d41128051002a008c0238135022e0fa404b84ad01b60184274402d844a022400a8023008e00b433b867b0cfe053c88e402d811200541128023026a00b208dc41105fd00b60e8800322f5008e3388487264205ca00ac015008e008c0ad802d044a0bfc09e40db844a0bfc472402d844a0bfc0018f4d223900560ad8089090e19c40118047026a045c112801507d217f417f802d00c3012c7a6402d9196011200ac487119604d449281350c8e191424382950446)))) (q (q (ReplayFast.packedGroup 6 0xb41dc85e10802215402b915106b2368453c405780c62b7a028c0570e6600e60a08950804b04d40038433001601a43ce805101ca047c136817905de144c0d793430312003200dc433026a057400d8797004a00e402f80698c2a191c8bd405f82621ccc0bc8147126a19e201cc62107361e3c1a3917a804b10cc09a82e326561b34264401b82620fc421981351a8e1e7c1e6865d0ea626c4657864705c5002e0038135005d001e0988117000e006c7328cbb097a10d4098801b005a0fe4003800b022e39948a98cbb0e9600546a3813502ba09ec0a9800326ae074434780bb077d006e0988025036e04d400d80970016351c32e8419000e057401683f902a6002405b803907ea09b45f480f08037001c00d81350c42146c18b921100be069c0c392fc80bf04c4003800b1a8e00940db865d0832057401683f90212054c00480b700720fd43d540258262001c00d818f026a0094310851b2422137c034813300af028c0844025826200b40ae83b90832001c00d818f026a045c00a80250b6a137c25282f7152e2a742f08312804b04c420c800b1a8e001c0ae802d07f204ac02b86150cba00941fa83f701d50096098800b000e063c3cf828f043a009202bc13507d232bc21a8d98804b04d41b389b08017001c00d818f02ba045c3cb879d004a015c00584192632017c03a812b051e07ea03ac131000e006c08b81350f2e015c005931902ba1e74012818f28b2137c034821d01ca1a3ca73834722c201d202fc13100364c640c78135022e017a005c1311cca0594005407582621e5c00d818f026a045c20c93190422017e094945909be01a4347810480af04c40ae80070f2e1e740128135036e1cc404b821d0cee12640d3805717e615ac20c805f22c2061c108405f830e595202bc131031e057408b84cb09ba399409281290256106410882a511824582012c39b2b82539c36c4007805a057409a800700ae054c01284e7036e40ac35784c9073628cc00c80af083100960a980570f3a1e5c003802d02ba0fe409a80d901ae0ee401589512a66016c0e88133083200940c28f4d04da0404061822305de12945398a97067e2a7202bc1530262020c07f8007026a057401683f912a2016c0e88133011e1e6404a802b00ea116c03c807f008249b402f80572b85025609a80a501b2012c273408f8262001c09a808301fe00b41fc895103a2016c6a3815d1d261e7c012805f074a0e9ca25802b0d1e1c2c0258fa50db1020e00381350b5e366411e86cd01b2035c058802b1ee601d2003c131086a10dc047800701623a4c7b9807514c9001e098808f000e132c21b8435022e020c07f80750055023e098802d02ba0ee400384cb0d5e04d408b80ed012a020c26e84d1011e0bbc00c8a73153a038420c4095886a03b40bc826d0f3a001c36386af086e00b40ae85b10e12145c519809508320a840d780df10ba02ba076c797000e132c36381170dda0e6c33b80df1ec6042c2b8851d010502c625e9408800f10dc21a8135000e054c03a802b181602c40e94075805a0fe404d805b00ea03c40124075826200b41fc809b00b605741dc8d470cba02dc3cc84bd083200e403a80e1153901d6136820b05de0b9201cc15d0071001e21b8435026a045c3cb80070c4e187c3548db9002a025c06b802b00ea0094041817b0a3900960ae802d07f2017ca998419004a03ae05b8039805a0ee401c4075826200b40ae8435026a0ee404b80d7086e0fe408b811900fa01fc20c826f02420eb407d80b7007334f407080fc800f1e7421b813500ea19dc37680070072076c03c922d019d00e603a8489005a0fe421b879d0cee1bb4003805b04da1e5c21a815d1816116c03e807f035e14cc17780b7121e2a7401c8fb6800f09bc42e800680eb037c0a9807481bf1e7421b8135010e302c4a88131034e1a6410e86ed04da0bbc06f4075826a52c403a922d110e033a03ac7972a6601d40fd8418815f02bc5818fe715a102be8b086d907721e04480885f1db609ec057841a81ab04c408b8135086636641fd813f04c9031e5448a770dca08e2016c0c7005a097c063815b005a05745758755018202ac7c0402d8832031c0ad83f1005a057406a8aea81d304c410b8477065607a412540d58262030410b8477065601c2016c419018e056c2f080d515ca0fbc575815314fa44d41e388f5058220bc8ff812f005a24d418683091eca2adc229832c81ab04c40ad8a91002a05745758779021218843448419022e035409a917b084a10cc57285790a1a0fac2e18dcd225614b4380830b11250356195845f0495031e0ad80d4808f031c023939481ab03540818ad307c2057457580e908321f7c0ac8d9d025a2b92074c15d15d62b4c1f08003005e2b9489a85e51091036e0108b5d02a60fe417d80650612016c06d8b030f8a04da06dc13107f2017c17d857920b60e0c16d9089021639543988ec3212a1c5c12340d3826e0f7426740cd82c24d22060c1350fc1029e24280a6817305742ee40a5826a09a2050c1350a7101a624c8068811b144c075408982c227f2041c18d03fd01ee08b85fc802f056c00b407782c214fa033c11701d100e6a9a803880c7058414f401f83b20f3c1d296b509da0cdc0a387ba802f0574081813b19b6172c1e38067003e018c2a2870d22e623fc3fe819b017e23f43ee81610a82) (q (ReplayFast.packedGroup 6 0x79c510408b83c215c414340059a560012044c1a50009021e0988476810b15340024083826219e2040cd2d000901fe52f800480fb547c002407593560012039d159000901beabc800480d745240024065aa86001202fd4bd0009015e416800480ab4adc00240519d0e0012026c1310e09011e84c8004808b2bc400240439b020012020d249000900f6098856e80730324002403781e60012016c0f5000900a60658004804f23c40024013abea0012007cd75000b056c007802708321784002813b02ba2bac2e38779094e0f1c4f5863f062623d42128ae5109e142c0098264804f001409d800f02ba2bac2e38779094e27ac31f88f511ee1094002813b094e003c09783df15ca148c42781530bca29f2009c12f11ed003e0a9815d000a04ec1c98309004e0fe40148a89005a0f3c01b8287238e2b7c1be8a6b10ae216c42c91a31046470c3df892b025e004c54e868900721bd48f286db236e03c4007873d16061dc438681b0802707646dd94690e760cf40099339256625941d6808880732b0400282fd153a23ac3448330806f0f74002813b07260c241dc8ff315be0c341f8816d0802215442b915123463674495814d025e0da41b6818b126a538a016c029151200b44a98ac0805b00a45688a890702215c8d195271606001409d892b025e0f741c183b3018a034442c87bf10b6470c411885522a2250c1c98309077200b41df86890dea1b6c078873d019a1dc42888327083208fc69e8d9d03f20174207402d95a20e0c1fc800501c60bbc56f82a7097e0a1c0cc83df011200bc92880a724b900a6002813b07260c242e480271f46240442f8603176620fc014802d006e369456180e3151900de0028a7301c629ea016c00502763e8c480885f107e29dc6d28ab2805300a40b684c3151500a65478bd91569009e01383dd000a02fc491813a804f001405f813b02ba3c5c0a98a8880270f3c0ec833d190e1eec158400f82620fe454e82fd070e1a2443280270de9001e05f8066800b00b4003830902ba004c20c802907ba1b7c0028ff315bd0016002815d000e00b4184801107f2016c01483dd001e10cc36f8a9d002610642f0847d029a58c469e80e70622036a014c01308320014016815d02a6003c2198425151202d409b4013800a001c016801107f2054c02d800f0866057400980b714e60b1c0104013800a04d4025802d02ba001c184800f086a0f742f286df08fa0154315400f805a001c0028309026a0574b1883f9001e004c13380bf02a600bc0258223005202dc1ee967f10ae1b7c8d188e7160500a63aa81712869004e001800f800e001400780118146046c032400f800e001409a815d0017249413340058206054c002802f083200b400383f902ba58c400583f50f3a0bec08886e51582038453b400b81d21062002c00b001e00141d88241005a001c00583090026003c00283b107f24e64081804b0246043400882fb05020adc20e96bf2319004e005800f000a0ec4056400f8006002e20c800b07ea03a2005c02d07f2001c00582fb00c9002e0988007005a0fe4005800f03d20fd4037809c801f00b41fc8007015a002e09896db001d00160988007005a0fe40028573030e002c007c013001e03bc17d8084801f04c408b86492d365a9401e88e9001e0bec16693950051004e310808a801700142b98187015900160018131005a0fe4003800b022e001423f8563008e069a002c005040602b2002c131005a001c1fc8e9305f60014042869b01164e6499f400b8262045c233807d271215848c692df056e1e7c17d83a90006048c2da84c50099001e0988007001600dc04880390026119c2b985610f3e0e741d383a9000609049cc814317e9004e00980410006004c003809f006d010601b80070206098a009c0370016001c03781310016001c9cc80390082004c00780d9088602f4058879f09da134c02540418016001c9cc8039006e00b41fc80911d4a11349e7861506824bb4081923b04b6052201cc131000e00dc016815d00161e5c3ce930125be003c03e83c50ade00542858039084a113494d806b05de2a5c54e834d13c500e601b800725be01cc04f40378262002c003815d006e1a6c23b808b0b4a01041d2839d074e1884455916100720f042368ddf0396136c237403982620ea49cc96a509da1374269804b11d100de0568007001600dcb9789cf2732057408181870006062420c833d22c208443cb80b2806f001c022400b8262057401b8007011600b434d800b04063dcc23b83a5007212ac11d84190d02352406385e30206042c04386732db60ee439a8043039e145401580990316053423181ad21fa1d7c87d4043830618940c48080807307640a3873a806f04c40168007001600e402180ad1d4a486413781e926020f5c1f883f508ca106401b967c808710649568103008500e609882308017002c012c103005d002e003847f08324c2c08181a7030e085c0544007826204d400384330016006c01287991362087478c87590a2601da012c007086604d401282e300ee10b436386cd0a26145406c80d707d200ac04d8e66804b04c40058007086604d40ae80250f3e06ac043805122f6074401c84aa80a304c4012879f0356021c1eb83a91ee6351c09a80070866002c034870d003610640ae811700a2399c1f485132cee1c049a184a5025e) (ReplayFast.packedGroup 5 0xa6000822102b6000435c8b6d00e642341778b44804700040368b1f12662c5a00bc15b00120894011908d05fa03c416a86eb0d320204a1e92108027056c00481870116123c3e0400582a62d7400980011b9600240ae8017056e03c41fa86e9005e012ca998005005252c4083922d011e074c0874005800200bc0018137000a00a4055802582b60004012831d16d9009601283d906fa2422014c0010aea1b64892402580022d84a8d8d06802f056c000810b1dea01fc123802f004204dc23c80f70425004e5ae876500261b6c0ae80f106d60f5c0ad810b005e022476840138002056c3b287612c5205740178b6d026e0c3ca12400982a6002423f8091002606a45ae832b035a43ca009c15b0012024423f808b030e000409b834d00120244099969b2d4a588403e4009802600bc00440138002054c09b834d081900265ae832b081900060098029002e056c01b85e5033a05740128135008a2d740008425086610d4004802b0af233840218c23007e45cca7288f511f604bc8a887bf008e015c0d080d3195a154c04180b919221834030403f8af200dc3ae8cfb0ece1dac01f841f25623bb201fc19d021606ac0b68cad26a205641808d59230100ae01b819d1dd63e5c08581ab02b200fc889802b044a1a240198070805733ec210802b04fe32b201fc8392c963f8c045402b99f6108438b827f196500260148017026a00dc2f2814d0306061c0d0805b100620148d1889522ba227400485c50af2143429693e90ebe42c2004cce1179e010c67691732942308c05f870d19f61abcb724001826a00dc00080870082061c8114001826a06740049621000200fc0158079026501062bc8135005200dc76e8e99083e05642a98f4d1dea3abc3cb89b100823bc446586e100b63794100803508262062022c029002e009409a815d02b600dc0ce8003009600bc02d804503a2088c09984a508a2076c48180871dba37940a6805d0a6e0124a1a4045826a012c0018037033a10d402a83c5077a01141f48eeb1b72042a02ac135086a10dc01e80bf006e17940a68084808b10d40ce8003026a00bc0258037078a0ef4b2e83e91b72042c779876b1da100f602581d3019e2fcc5c484ad129600f2012c15d0052005c0ad8103004a0cac1a68b5d04be012c0178ce1195a0f1c2e5804300ae308c40191a322ba066c4ec88af017e04bc64884e7273251a2014c02900de01543ed83890089021e0818eea804b00dc775840d0356021a005c135004a10cc00581350866035473381eb09f1025e0818e7681070f3c26193d702da0b14041407b826a1a3c657807a812b1d943ae91de808b468c022408f9b0e))) (q (q (ReplayFast.packedGroup 4 0x9940978147009e06545aa92530d021fe41c180052005000e0ad8001003a04d40ae8137000e000c00c805b002202fc0128013238e05c43aa8021072250a401d4011826a014c0b984370079001e0ad8001026e007409a815d050e15e400385750db2444a003c15b000204dc143850d0af2171400e8135000e004400f8779226a1c5c4f18067084a249200fc15b0002007400880a500b6057400f8b33163e0fc401c806b004e025c1b080e706320cb43cb8ba0800f000409b850d0af2007409a83b9079e001c6e29083003e24541468338803f000400e813502ba2d841be90b0800f000409b85790b8a007409a8779226a1c5c47f87fd000e33b200ec1030011003e0008b7f0726019403a800f1666468c0738361076e215c2fa8214802f00045ad805f16c1004e1dc85c50a41003688a800582b6000400480050af2054c09b815d001a1d843ae87650e8e004c36d801722e6030447f89010ffa217c028840316c9005e0ad80012c522db2009c15b00020dac00e83d716ae02545b0400d80020574002857902a604dc004854b002639043e08017003e12d4219800d1cce438401a839510da1f4404980592421007e0118029006209ac1b5908d0dae0a8c85c801f0ed63a14892402982b60004110802916fe2d942e5908d05de42e421e876b270d) (ReplayFast.packedGroup 3 0xc1dc8009005e0a1c021805f0016258c1da8439169a0f3c2f08147001e215c42d80632346457406e91c3094a33b43c285b10a6a02fc357937b2dca005c58b87470d125cfc8d8800d167a1b6c27792d3009a43d2007c001000e017c0018963169a010c1da860314d62c5c49a80168017000400385cb0006010c02f8963076a2d340a385450e1a4e1c21e816d15d9001e00780038002007409a815d000600bc21980c1000e002c289808d144a099403b8b55003604bc386835916c1002e0008433026a057400a8b1f014602840058e6700f5001e000801d026a057400180c1086600bc1dc82e309ce36643868069017e)) (q (ReplayFast.packedGroup 2 0x2db400581030012030409b95b7169205b401280bf036e2f64589963900661a240da400b8002056c001815d16da010c593400782b60004001815d07c900160ad800100062ce4372802d0216021c0818ef10f2e0012001c15d0002001c0018137226a4f7c480812f10be003a001c10302b600040b080070b96) (ReplayFast.packedGroup 0 0x54c000815b000e00141fa800302ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42600 : (runProg 6 (evenMask 217) (s42600,get4 s42600 0) p42600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h60 h64 h72 h76 h80 h92 h103 h108 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s42600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,Z7555,(R u1 Z3 1)⟩,⟨Z958,Z4469,Z958,Z958⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5431,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6807 u92 92),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩⟩,⟨⟨Z139,Z3675,(R Z7658 u24 24),Z139⟩,⟨Z1114,(R Z4775 u72 72),Z1114,Z1114⟩,⟨(R Z1843 u40 40),Z5587,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2628,(R Z7017 u108 108),Z2628,Z2628⟩⟩,⟨⟨Z340,Z3879,(R Z7778 u108 108),Z340⟩,⟨Z1254,(R Z4884 u72 72),Z1254,Z1254⟩,⟨(R (R Z2078 u72 72) u103 103),Z5841,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),Z7170,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z564,Z4258,Z564,Z564⟩,⟨Z1424,Z5292,Z1424,Z1424⟩,⟨Z2253,(R Z6422 u108 108),Z2253,Z2253⟩,⟨(R Z3180 u64 64),(R Z7351 u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3510,(R Z7585 u92 92),(R u65 Z28 65)⟩,⟨Z986,Z4528,Z986,Z986⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5455,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z6839,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3726,(R (R Z7689 u40 40) u92 92),(R u76 Z182 76)⟩,⟨Z1136,(R Z4800 u72 72),Z1136,Z1136⟩,⟨(R Z1869 u108 108),Z5633,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2705,(R Z7087 u40 40),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z434 65),(R Z4005 u72 72),(R Z7810 u40 40),(R u65 Z434 65)⟩,⟨Z1321,Z5208,Z1321,Z1321⟩,⟨Z2138,(R Z6054 u24 24),Z2138,Z2138⟩,⟨Z2965,(R Z7239 u92 92),Z2965,Z2965⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4318,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),Z5327,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R Z6494 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 (R u127 Z3293 127) 128),(R Z7379 u108 108),(R u128 (R u127 Z3293 127) 128),(R u128 (R u127 Z3293 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R Z7608 u40 40),(R u1 Z45 1)⟩,⟨Z1016,Z4595,Z1016,Z1016⟩,⟨Z1756,Z5501,Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R Z6861 u40 40),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3767,(R (R Z7716 u92 92) u108 108),(R u14 Z249 14)⟩,⟨(R Z1170 u24 24),(R Z4824 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1948 u40 40),Z5688,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2759,(R (R Z7110 u24 24) u40 40),Z2759,Z2759⟩⟩,⟨⟨Z495,(R Z4032 u72 72),Z495,Z495⟩,⟨(R Z1359 u92 92),Z5229,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2184 u108 108),Z6178,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3003 60),Z7280,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4350,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1507 29),Z5353,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),Z6578,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3335,(R (R Z7501 u24 24) u92 92),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R (R Z7639 u24 24) u92 92),(R u1 Z92 1)⟩,⟨Z1042,Z4668,Z1042,Z1042⟩,⟨(R Z1813 u103 103),Z5532,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z6971 u24 24) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3854,(R Z7746 u40 40),(R (R Z297 u72 72) u78 78)⟩,⟨Z1194,(R Z4849 u72 72),Z1194,Z1194⟩,⟨Z1969,Z5736,Z1969,Z1969⟩,⟨(R u56 (R u39 Z2793 39) 56),Z7131,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨(R u76 Z539 76),Z4216,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1402,Z5256,Z1402,Z1402⟩,⟨Z2230,Z6278,Z2230,Z2230⟩,⟨(R u60 Z3060 60),Z7328,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z924,Z4421,Z924,Z924⟩,⟨(R u29 Z1565 29),Z5385,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6723 u40 40),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3399,(R Z7520 u92 92),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3465,(R Z7569 u24 24),(R u1 Z11 1)⟩,⟨Z967,Z4490,Z967,Z967⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5436,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2490 49),Z6813,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z154,Z3682,(R (R Z7663 u24 24) u40 40),Z154⟩,⟨(R Z1119 u24 24),(R Z4782 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1848,Z5593,Z1848,Z1848⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7044,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z3982 u72 72),Z7789,(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1267 29),(R Z4896 u72 72),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5978,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u113 Z2939 113),(R Z7208 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4270,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1468 29),Z5301,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2264 u12 12),Z6442,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u128 Z3195 128),Z7356,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,Z7591,(R u65 Z32 65)⟩,⟨Z992,Z4534,Z992,Z992⟩,⟨Z1725,Z5462,Z1725,Z1725⟩,⟨(R u113 Z2516 113),Z6843,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3738,(R (R Z7698 u92 92) u108 108),(R u1 Z195 1)⟩,⟨Z1142,(R Z4804 u72 72),Z1142,Z1142⟩,⟨(R u45 Z1879 45),Z5653,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2719 113),(R Z7096 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4009 u72 72),(R Z7819 u108 108),(R u65 Z447 65)⟩,⟨Z1329,Z5212,Z1329,Z1329⟩,⟨Z2152,(R Z6074 u108 108),Z2152,Z2152⟩,⟨Z2989,(R Z7249 u40 40),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z755 80),Z4326,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1491 93),Z5331,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R Z6510 u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,Z7385,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R Z7613 u108 108),(R u65 Z65 65)⟩,⟨Z1022,Z4601,Z1022,Z1022⟩,⟨Z1760,Z5512,Z1760,Z1760⟩,⟨(R u113 Z2551 113),Z6869,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3811,(R Z7725 u92 92),(R u14 Z261 14)⟩,⟨Z1175,(R Z4829 u72 72),Z1175,Z1175⟩,⟨Z1954,Z5700,Z1954,Z1954⟩,⟨Z2777,(R Z7115 u24 24),Z2777,Z2777⟩⟩,⟨⟨Z505,(R Z4044 u72 72),Z505,Z505⟩,⟨Z1368,Z5236,Z1368,Z1368⟩,⟨(R Z2188 u108 108),Z6198,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3025 u63 63),(R Z7309 u92 92),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4364,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),Z5361,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6610 u40 40),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3351,(R (R Z7505 u24 24) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,(R (R Z7644 u24 24) u40 40),(R u1 Z103 1)⟩,⟨(R u29 Z1057 29),Z4686,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,Z5537,Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z6982 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z302,Z3860,(R Z7752 u108 108),Z302⟩,⟨Z1198,(R Z4854 u72 72),Z1198,Z1198⟩,⟨Z1974,Z5754,Z1974,Z1974⟩,⟨(R u127 Z2828 127),Z7143,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u76 Z544 76),Z4227,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R Z1407 u92 92),Z5262,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2235,(R Z6358 u92 92),Z2235,Z2235⟩,⟨(R u60 Z3067 60),(R Z7334 u24 24),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z928,Z4430,Z928,Z928⟩,⟨(R u93 Z1582 93),Z5401,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z6769,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3417,(R Z7532 u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R Z7575 u24 24),(R u65 Z20 65)⟩,⟨Z971,Z4495,Z971,Z971⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5443,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2498 49),(R (R Z6821 u24 24) u40 40),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z164,Z3688,(R (R Z7668 u24 24) u108 108),Z164⟩,⟨Z1125,(R Z4788 u72 72),Z1125,Z1125⟩,⟨Z1856,Z5601,Z1856,Z1856⟩,⟨Z2670,(R Z7056 u24 24),Z2670,Z2670⟩⟩,⟨⟨Z354,(R Z3986 u72 72),(R (R Z7799 u40 40) u108 108),Z354⟩,⟨(R u93 Z1287 93),Z5196,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z5994,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z2949 60),(R Z7220 u108 108),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4288,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1473 29),Z5315,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),(R Z6458 u24 24),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3199 128),Z7364,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3538,(R Z7598 u108 108),(R u1 Z37 1)⟩,⟨Z999,Z4547,Z999,Z999⟩,⟨Z1737,Z5474,Z1737,Z1737⟩,⟨(R u113 Z2521 113),(R Z6849 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3758,(R (R (R Z7705 u40 40) u92 92) u108 108),(R u65 Z221 65)⟩,⟨Z1146,(R Z4811 u72 72),Z1146,Z1146⟩,⟨(R u109 Z1917 109),Z5658,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2736 56),(R Z7100 u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4015 u72 72),(R Z7830 u108 108),(R u14 Z465 14)⟩,⟨Z1343,Z5217,Z1343,Z1343⟩,⟨Z2159,Z6118,Z2159,Z2159⟩,⟨(R Z2993 u124 124),(R (R Z7265 u40 40) u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4335,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5338,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2324 109),Z6534,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,(R Z7489 u24 24),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,Z7621,(R u65 Z69 65)⟩,⟨Z1031,Z4615,Z1031,Z1031⟩,⟨Z1765,Z5519,Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R Z6905 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3826,Z7735,(R u14 Z265 14)⟩,⟨Z1181,(R Z4836 u72 72),Z1181,Z1181⟩,⟨Z1961,Z5712,Z1961,Z1961⟩,⟨(R Z2781 u120 120),(R (R Z7120 u40 40) u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z525,Z4200,Z525,Z525⟩,⟨Z1380,Z5241,Z1380,Z1380⟩,⟨Z2198,Z6242,Z2198,Z2198⟩,⟨(R u127 Z3042 127),(R Z7320 u24 24),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z904,Z4387,Z904,Z904⟩,⟨(R u93 Z1533 93),Z5367,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),(R Z6638 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3359,(R Z7509 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R Z7648 u24 24),(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z4704,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1826,Z5553,Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R Z6994 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,Z3866,Z7761,Z308⟩,⟨Z1229,(R Z4862 u72 72),Z1229,Z1229⟩,⟨(R u39 Z1996 39),Z5774,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7148 u40 40),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R u76 Z548 76),Z4234,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1411 u92 92),Z5270,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2239 u108 108),(R Z6374 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7338 u24 24),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z933,Z4442,Z933,Z933⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5418,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2435,Z6793,Z2435,Z2435⟩,⟨Z3427,(R Z7541 u40 40),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R (R Z7580 u40 40) u92 92),(R u65 Z24 65)⟩,⟨Z982,Z4518,Z982,Z982⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5448,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6826 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3715,(R Z7676 u24 24),(R u76 Z175 76)⟩,⟨Z1132,(R Z4793 u72 72),Z1132,Z1132⟩,⟨(R Z1865 u108 108),Z5612,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2678 u124 124),(R Z7060 u40 40),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z3996 u72 72),(R Z7804 u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1304,Z5201,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z6010,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2959 60),(R (R Z7230 u24 24) u40 40),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4296,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1481 29),Z5320,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2306 45),(R Z6474 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 (R u127 Z3244 127) 128),(R Z7371 u40 40),(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,Z7602,(R u1 Z41 1)⟩,⟨Z1009,Z4568,Z1009,Z1009⟩,⟨Z1752,Z5489,Z1752,Z1752⟩,⟨(R u49 Z2526 49),(R Z6857 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3762,(R (R Z7710 u40 40) u92 92),(R u65 Z233 65)⟩,⟨Z1161,(R Z4816 u72 72),Z1161,Z1161⟩,⟨Z1931,Z5673,Z1931,Z1931⟩,⟨(R u56 Z2748 56),Z7105,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4028 u72 72),Z7844,(R u14 Z478 14)⟩,⟨(R Z1355 u92 92),Z5224,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2179,(R Z6142 u108 108),Z2179,Z2179⟩,⟨Z2997,(R Z7273 u108 108),Z2997,Z2997⟩⟩,⟨⟨Z830,Z4344,Z830,Z830⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5345,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2330 45),Z6550,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3327,(R Z7494 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3616,(R (R (R Z7635 u24 24) u40 40) u92 92),Z88⟩,⟨Z1038,Z4654,Z1038,Z1038⟩,⟨Z1799,Z5525,Z1799,Z1799⟩,⟨Z2574,(R Z6947 u24 24),Z2574,Z2574⟩⟩,⟨⟨Z292,Z3832,(R Z7742 u40 40),Z292⟩,⟨Z1187,(R Z4842 u72 72),Z1187,Z1187⟩,⟨Z1965,Z5720,Z1965,Z1965⟩,⟨(R Z2786 u120 120),(R Z7126 u92 92),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z531,Z4207,Z531,Z531⟩,⟨Z1385,Z5248,Z1385,Z1385⟩,⟨Z2211,(R Z6262 u40 40),Z2211,Z2211⟩,⟨(R Z3049 u124 124),(R Z7324 u40 40),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z920,Z4402,Z920,Z920⟩,⟨(R u29 Z1554 29),Z5376,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z6678,Z2382,Z2382⟩,⟨Z3392,(R (R Z7514 u40 40) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R Z7654 u24 24),(R u65 Z127 65)⟩,⟨Z1091,(R Z4771 u72 72),Z1091,Z1091⟩,⟨Z1833,Z5570,Z1833,Z1833⟩,⟨(R u113 Z2614 113),(R Z7010 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z317,Z3875,(R Z7772 u40 40),Z317⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z4870 u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R (R u39 Z2001 39) u40 40),Z5802,(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,⟨Z2893,(R Z7153 u108 108),Z2893,Z2893⟩⟩,⟨⟨Z555,Z4246,Z555,Z555⟩,⟨(R u60 Z1417 60),Z5278,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2245 60),(R Z6402 u24 24),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7344 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z953,Z4450,Z953,Z953⟩,⟨Z1606,Z5424,Z1606,Z1606⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z6799 u108 108),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3454,(R Z7546 u108 108),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,Z7559,(R u1 Z5 1)⟩,⟨Z959,Z4470,Z959,Z959⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5432,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2476 80),(R Z6810 u40 40),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z141,Z3677,(R (R (R Z7660 u24 24) u40 40) u108 108),Z141⟩,⟨(R Z1116 u24 24),(R Z4777 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1844 u40 40),Z5588,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7019 u108 108),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z343,Z3881,(R Z7779 u108 108),Z343⟩,⟨(R u29 Z1255 29),(R Z4887 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5845,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2928 113),Z7179,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4262,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u60 Z1426 60),Z5293,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2254 60),Z6426,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3181 u64 64),Z7353,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3512,(R Z7586 u92 92),(R u65 Z29 65)⟩,⟨Z988,Z4529,Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5457,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6840 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3729,(R Z7693 u92 92),(R u76 Z187 76)⟩,⟨Z1137,(R Z4801 u72 72),Z1137,Z1137⟩,⟨(R Z1870 u108 108),Z5638,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2708 113),(R Z7088 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4006 u72 72),(R Z7813 u40 40),(R u65 Z440 65)⟩,⟨Z1322,Z5209,Z1322,Z1322⟩,⟨Z2145,(R Z6055 u24 24),Z2145,Z2145⟩,⟨Z2978,(R (R Z7240 u40 40) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4320,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1487 93),Z5328,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),(R Z6498 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u127 Z3294 127) 128),(R Z7380 u108 108),(R u128 (R u127 Z3294 127) 128),(R u128 (R u127 Z3294 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R Z7609 u40 40),(R u65 Z62 65)⟩,⟨Z1018,Z4596,Z1018,Z1018⟩,⟨Z1757,Z5509,Z1757,Z1757⟩,⟨(R u49 Z2532 49),(R Z6863 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3773,(R Z7718 u92 92),(R u14 Z255 14)⟩,⟨(R Z1171 u24 24),(R Z4826 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1949,Z5691,Z1949,Z1949⟩,⟨Z2768,(R (R Z7111 u24 24) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u76 Z499 76),(R Z4041 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1360,Z5230,Z1360,Z1360⟩,⟨(R Z2185 u108 108),Z6182,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z3007 60),Z7285,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4351,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5354,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2335 45),Z6582,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3337,(R Z7502 u24 24),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3632,(R (R Z7640 u24 24) u92 92),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),Z4673,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1814 u103 103),Z5533,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),(R (R Z6974 u24 24) u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3855,(R Z7748 u108 108),(R Z298 u78 78)⟩,⟨Z1195,(R Z4850 u72 72),Z1195,Z1195⟩,⟨Z1971,Z5738,Z1971,Z1971⟩,⟨(R u56 Z2794 56),(R Z7137 u40 40),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u76 Z541 76),Z4219,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1403,Z5258,Z1403,Z1403⟩,⟨Z2231,Z6286,Z2231,Z2231⟩,⟨(R u60 Z3061 60),Z7329,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z925,Z4422,Z925,Z925⟩,⟨(R u29 Z1567 29),Z5388,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R Z6736 u24 24),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3405,(R Z7523 u40 40),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3467,(R (R Z7570 u24 24) u40 40),(R u1 Z15 1)⟩,⟨Z968,Z4491,Z968,Z968⟩,⟨(R u80 Z1646 80),Z5437,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2493 49),(R (R Z6818 u24 24) u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z160,Z3683,(R (R Z7664 u24 24) u40 40),Z160⟩,⟨(R Z1121 u24 24),(R Z4785 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1850,Z5596,Z1850,Z1850⟩,⟨(R u56 Z2647 56),(R Z7046 u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z3983 u72 72),Z7794,(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1273 29),Z5193,(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2083,(R Z5982 u24 24),Z2083,Z2083⟩,⟨(R Z2942 u125 125),Z7209,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4278,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1469 29),Z5305,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),(R (R Z6450 u24 24) u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 Z3196 128),Z7360,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,Z7592,(R u65 Z34 65)⟩,⟨Z993,Z4535,Z993,Z993⟩,⟨Z1734,Z5466,Z1734,Z1734⟩,⟨(R u113 Z2517 113),Z6845,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R Z7699 u92 92),(R u1 Z200 1)⟩,⟨Z1143,(R Z4806 u72 72),Z1143,Z1143⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5654,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2720 113),Z7097,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4010 u72 72),(R Z7820 u108 108),(R u65 Z452 65)⟩,⟨Z1330,Z5213,Z1330,Z1330⟩,⟨Z2156,Z6078,Z2156,Z2156⟩,⟨Z2990,(R Z7257 u40 40),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z758 80),Z4330,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1493 93),Z5333,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),(R Z6514 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,Z7386,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R Z7616 u108 108),(R u65 Z66 65)⟩,⟨Z1025,Z4602,Z1025,Z1025⟩,⟨Z1761,Z5514,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6872,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3813,(R Z7730 u92 92),(R u14 Z262 14)⟩,⟨Z1177,(R Z4831 u72 72),Z1177,Z1177⟩,⟨Z1956,Z5708,Z1956,Z1956⟩,⟨Z2778,(R Z7116 u24 24),Z2778,Z2778⟩⟩,⟨⟨(R Z510 u78 78),Z4190,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1369,Z5237,Z1369,Z1369⟩,⟨Z2189,Z6210,Z2189,Z2189⟩,⟨(R u127 Z3037 127),Z7311,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z883,Z4370,Z883,Z883⟩,⟨(R u93 Z1528 93),Z5363,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6622 u40 40),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3352,(R Z7506 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R (R Z7645 u24 24) u108 108),(R u1 Z104 1)⟩,⟨Z1065,Z4688,Z1065,Z1065⟩,⟨Z1820,Z5540,Z1820,Z1820⟩,⟨(R u49 Z2591 49),(R Z6983 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u39 Z304 39),Z3861,Z7754,(R u39 Z304 39)⟩,⟨Z1199,(R Z4857 u72 72),Z1199,Z1199⟩,⟨Z1975,Z5756,Z1975,Z1975⟩,⟨(R u127 Z2831 127),(R (R Z7145 u40 40) u108 108),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R u76 Z545 76),Z4228,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R Z1408 u92 92),Z5263,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2236 u108 108),Z6362,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3068 60),(R (R Z7335 u24 24) u40 40),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z930,Z4434,Z930,Z930⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5403,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6772 u108 108),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3418,Z7533,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R Z7576 u24 24),(R u65 Z21 65)⟩,⟨Z972,Z4496,Z972,Z972⟩,⟨Z1659,Z5444,Z1659,Z1659⟩,⟨(R u49 Z2505 49),(R (R Z6822 u24 24) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3707,(R (R Z7669 u24 24) u108 108),(R Z165 u12 12)⟩,⟨Z1127,(R Z4789 u72 72),Z1127,Z1127⟩,⟨Z1857,Z5602,Z1857,Z1857⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7057 u92 92),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3989 u72 72),(R (R Z7800 u40 40) u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1292 93),Z5197,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R Z5998 u40 40),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2950 60),Z7221,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u14 Z688 14),Z4290,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1474 29),Z5316,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),(R (R Z6462 u24 24) u40 40),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u128 Z3200 128),Z7367,(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,Z7599,(R u1 Z38 1)⟩,⟨Z1003,Z4548,Z1003,Z1003⟩,⟨Z1749,Z5476,Z1749,Z1749⟩,⟨Z2522,Z6850,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z3759,(R (R Z7706 u40 40) u92 92),(R u65 Z226 65)⟩,⟨Z1147,(R Z4813 u72 72),Z1147,Z1147⟩,⟨(R Z1920 u103 103),Z5661,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2737 56),Z7101,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u14 Z466 14),(R Z4016 u72 72),Z7834,(R u14 Z466 14)⟩,⟨Z1350,Z5220,Z1350,Z1350⟩,⟨Z2161,(R Z6122 u24 24),Z2161,Z2161⟩,⟨(R Z2994 u124 124),(R Z7266 u40 40),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4336,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1500,Z5340,Z1500,Z1500⟩,⟨(R u109 Z2326 109),(R Z6538 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3324,(R Z7490 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,Z7625,(R u65 Z70 65)⟩,⟨Z1034,Z4650,Z1034,Z1034⟩,⟨(R u39 Z1770 39),Z5521,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2556 113),(R Z6910 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3827,Z7738,(R u14 Z267 14)⟩,⟨Z1182,(R Z4838 u72 72),Z1182,Z1182⟩,⟨Z1962,Z5715,Z1962,Z1962⟩,⟨(R Z2782 u120 120),(R (R Z7121 u92 92) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z528,Z4202,Z528,Z528⟩,⟨Z1382,Z5242,Z1382,Z1382⟩,⟨Z2199,(R Z6246 u24 24),Z2199,Z2199⟩,⟨(R u127 Z3043 127),(R Z7321 u92 92),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z906,Z4396,Z906,Z906⟩,⟨(R u93 Z1535 93),Z5368,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2361 109),(R Z6646 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3372,(R Z7510 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R Z7650 u24 24),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),(R Z4768 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z5554,Z1827,Z1827⟩,⟨(R u113 Z2605 113),Z6995,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3868,(R (R Z7769 u40 40) u108 108),(R u39 Z309 39)⟩,⟨Z1232,(R Z4863 u72 72),Z1232,Z1232⟩,⟨(R (R u39 Z1998 39) u40 40),Z5777,(R (R u39 Z1998 39) u40 40),(R (R u39 Z1998 39) u40 40)⟩,⟨(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z7149 u40 40),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z550,Z4235,Z550,Z550⟩,⟨Z1412,Z5271,Z1412,Z1412⟩,⟨(R Z2240 u108 108),Z6378,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7339 u24 24),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z934,Z4444,Z934,Z934⟩,⟨(R u93 Z1593 93),Z5419,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6794 u24 24),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3428,(R Z7542 u40 40),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,(R (R Z7581 u92 92) u108 108),(R u65 Z25 65)⟩,⟨Z983,Z4520,Z983,Z983⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5449,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),(R (R Z6831 u40 40) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3716,(R Z7680 u24 24),(R u76 Z176 76)⟩,⟨Z1133,(R Z4794 u72 72),Z1133,Z1133⟩,⟨(R Z1866 u108 108),Z5619,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7061 u108 108),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3998 u72 72),(R Z7805 u40 40),(R u1 Z408 1)⟩,⟨Z1307,Z5202,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z6022,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z2961 60),(R Z7232 u24 24),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4306,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5321,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2307 45),(R Z6478 u24 24),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 (R u127 Z3245 127) 128),(R Z7375 u40 40),(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,(R (R Z7605 u40 40) u108 108),(R u1 Z42 1)⟩,⟨(R Z1011 u24 24),Z4571,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1753,Z5492,Z1753,Z1753⟩,⟨(R u49 Z2528 49),(R Z6858 u40 40),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R (R Z7712 u92 92) u108 108),(R u65 Z239 65)⟩,⟨Z1165,(R Z4819 u72 72),Z1165,Z1165⟩,⟨Z1943,Z5674,Z1943,Z1943⟩,⟨(R u56 Z2749 56),(R (R Z7107 u24 24) u92 92),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4029 u72 72),Z7846,(R Z483 u12 12)⟩,⟨(R Z1356 u92 92),Z5225,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2180,Z6146,Z2180,Z2180⟩,⟨(R Z2998 u124 124),(R Z7274 u108 108),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4345,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1504 29),Z5347,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2331 45),(R Z6570 u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,Z7495,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3617,(R (R (R Z7636 u24 24) u92 92) u108 108),(R u1 Z89 1)⟩,⟨(R Z1039 u92 92),Z4655,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1800,Z5526,Z1800,Z1800⟩,⟨Z2575,(R Z6951 u40 40),Z2575,Z2575⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3833,(R Z7743 u40 40),(R (R Z294 u72 72) u78 78)⟩,⟨Z1190,(R Z4843 u72 72),Z1190,Z1190⟩,⟨Z1966,Z5723,Z1966,Z1966⟩,⟨Z2787,Z7128,Z2787,Z2787⟩⟩,⟨⟨Z532,Z4208,Z532,Z532⟩,⟨Z1386,Z5249,Z1386,Z1386⟩,⟨Z2212,(R Z6266 u108 108),Z2212,Z2212⟩,⟨(R u60 Z3054 60),(R Z7325 u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z921,Z4403,Z921,Z921⟩,⟨(R u29 Z1555 29),Z5377,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6682,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3393,(R (R Z7515 u92 92) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R Z7655 u24 24),(R u65 Z128 65)⟩,⟨Z1095,(R Z4772 u72 72),Z1095,Z1095⟩,⟨Z1834,Z5572,Z1834,Z1834⟩,⟨(R u113 Z2615 113),(R Z7011 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3876,(R Z7773 u40 40),(R u39 Z318 39)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4871 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R (R u39 Z2002 39) u40 40),Z5805,(R (R u39 Z2002 39) u40 40),(R (R u39 Z2002 39) u40 40)⟩,⟨(R u49 Z2895 49),(R Z7155 u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z556,Z4247,Z556,Z556⟩,⟨Z1418,Z5279,Z1418,Z1418⟩,⟨Z2247,(R Z6406 u92 92),Z2247,Z2247⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7345 u40 40) u92 92),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z954,Z4451,Z954,Z954⟩,⟨(R (R Z1627 u16 16) u24 24),Z5425,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6800,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3455,(R Z7547 u108 108),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R (R Z7567 u24 24) u92 92),(R u1 Z9 1)⟩,⟨Z960,Z4479,Z960,Z960⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5433,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6811 u108 108),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z147,Z3679,(R (R Z7661 u24 24) u40 40),Z147⟩,⟨(R Z1117 u24 24),(R Z4778 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1845,Z5589,Z1845,Z1845⟩,⟨(R u60 (R u56 Z2639 56) 60),Z7029,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R Z347 u72 72),Z3923,Z7784,(R Z347 u72 72)⟩,⟨(R u29 Z1261 29),(R Z4889 u72 72),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5855,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),Z7182,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z593 76),Z4265,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u60 Z1428 60),Z5296,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u60 Z2256 60),Z6430,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3182 u64 64),(R Z7354 u40 40),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,Z7588,(R u65 Z30 65)⟩,⟨Z989,Z4531,Z989,Z989⟩,⟨Z1712,Z5458,Z1712,Z1712⟩,⟨(R u113 Z2514 113),(R Z6841 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3733,(R Z7695 u92 92),(R Z190 u72 72)⟩,⟨Z1139,(R Z4802 u72 72),Z1139,Z1139⟩,⟨Z1871,Z5641,Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z7089,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4007 u72 72),(R Z7815 u40 40),(R u65 Z441 65)⟩,⟨Z1323,Z5210,Z1323,Z1323⟩,⟨Z2150,(R Z6058 u92 92),Z2150,Z2150⟩,⟨Z2979,(R (R Z7241 u92 92) u108 108),Z2979,Z2979⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4322,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),Z5329,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),(R (R Z6502 u40 40) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 (R u127 Z3300 127) 128),(R Z7381 u108 108),(R u128 (R u127 Z3300 127) 128),(R u128 (R u127 Z3300 127) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R Z7610 u40 40),(R u65 Z63 65)⟩,⟨Z1019,Z4599,Z1019,Z1019⟩,⟨Z1758,Z5510,Z1758,Z1758⟩,⟨(R u113 Z2549 113),(R Z6864 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3774,(R Z7720 u92 92),(R u14 Z256 14)⟩,⟨(R Z1172 u24 24),(R Z4827 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1951,Z5693,Z1951,Z1951⟩,⟨Z2769,(R Z7112 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u76 Z500 76),(R Z4042 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1362,Z5233,Z1362,Z1362⟩,⟨(R Z2186 u108 108),(R Z6186 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3008 60),Z7307,(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4352,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1509 29),Z5356,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z6602 u40 40) u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3339,(R Z7503 u24 24),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R (R Z7641 u24 24) u92 92),(R u1 Z100 1)⟩,⟨(R u29 Z1051 29),Z4674,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1815,Z5535,Z1815,Z1815⟩,⟨(R u49 Z2588 49),(R (R Z6975 u24 24) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3858,(R Z7749 u108 108),(R (R Z299 u72 72) u78 78)⟩,⟨Z1196,(R Z4852 u72 72),Z1196,Z1196⟩,⟨Z1972,Z5741,Z1972,Z1972⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z7138 u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u76 Z542 76),Z4220,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1404,Z5259,Z1404,Z1404⟩,⟨Z2232,Z6350,Z2232,Z2232⟩,⟨(R u60 Z3062 60),(R (R Z7332 u24 24) u92 92),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z926,Z4425,Z926,Z926⟩,⟨(R u93 Z1580 93),Z5397,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6740 u40 40),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3412,Z7525,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R (R Z7571 u24 24) u108 108),(R u1 Z18 1)⟩,⟨Z969,Z4492,Z969,Z969⟩,⟨(R u128 Z1647 128),Z5438,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u49 Z2494 49),(R Z6819 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3684,(R (R Z7665 u24 24) u40 40),(R Z162 u12 12)⟩,⟨Z1122,(R Z4786 u72 72),Z1122,Z1122⟩,⟨Z1851,Z5598,Z1851,Z1851⟩,⟨(R u60 Z2648 60),Z7047,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z3984 u72 72),(R (R Z7797 u40 40) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),Z5194,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),(R Z5986 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,Z7218,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4280,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),Z5313,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),(R (R Z6451 u24 24) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 Z3197 128),(R Z7362 u40 40),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨Z35,Z3533,Z7593,Z35⟩,⟨Z997,Z4536,Z997,Z997⟩,⟨Z1735,Z5468,Z1735,Z1735⟩,⟨(R u113 Z2518 113),Z6846,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3741,(R Z7702 u92 92),(R u1 Z206 1)⟩,⟨Z1144,(R Z4807 u72 72),Z1144,Z1144⟩,⟨(R u109 Z1905 109),Z5656,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2731 u125 125),Z7098,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z455,(R Z4011 u72 72),(R Z7821 u108 108),Z455⟩,⟨Z1341,Z5215,Z1341,Z1341⟩,⟨Z2157,Z6082,Z2157,Z2157⟩,⟨Z2991,(R Z7258 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z759 80),Z4332,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1494 93),Z5334,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),(R Z6518 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,Z7390,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,Z7618,(R u65 Z67 65)⟩,⟨Z1027,Z4603,Z1027,Z1027⟩,⟨Z1762,Z5515,Z1762,Z1762⟩,⟨(R u113 Z2553 113),Z6875,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z3817,(R Z7733 u40 40),Z263⟩,⟨Z1179,(R Z4832 u72 72),Z1179,Z1179⟩,⟨Z1957,Z5710,Z1957,Z1957⟩,⟨Z2779,(R Z7118 u92 92),Z2779,Z2779⟩⟩,⟨⟨Z512,Z4194,Z512,Z512⟩,⟨Z1370,Z5238,Z1370,Z1370⟩,⟨Z2191,Z6214,Z2191,Z2191⟩,⟨(R u127 Z3038 127),(R Z7312 u40 40),(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z894,Z4378,Z894,Z894⟩,⟨(R u93 Z1530 93),Z5364,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2356 109),(R Z6630 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3355,(R Z7507 u24 24),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R Z7646 u24 24),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z4702,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1821,Z5546,Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R (R Z6984 u40 40) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z305,Z3862,Z7756,Z305⟩,⟨Z1200,(R Z4859 u72 72),Z1200,Z1200⟩,⟨Z1976,Z5768,Z1976,Z1976⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7146 u40 40),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u76 Z546 76),Z4231,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R Z1409 u92 92),Z5266,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2237 u108 108),Z6366,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 Z3072 60),(R (R Z7336 u24 24) u108 108),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z931,Z4435,Z931,Z931⟩,⟨(R u93 Z1590 93),Z5406,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2421 109),Z6773,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3422,(R (R Z7539 u40 40) u108 108),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R Z7578 u92 92),(R u65 Z22 65)⟩,⟨Z979,Z4506,Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5445,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6823 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3708,(R (R Z7670 u24 24) u108 108),(R Z166 u12 12)⟩,⟨Z1128,(R Z4790 u72 72),Z1128,Z1128⟩,⟨Z1860,Z5603,Z1860,Z1860⟩,⟨(R (R Z2676 u120 120) u124 124),Z7058,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z3990 u72 72),(R (R Z7801 u40 40) u108 108),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1293 93),Z5198,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),(R Z6002 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2953,(R (R Z7227 u24 24) u92 92),Z2953,Z2953⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4294,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1476 29),Z5317,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2303 45),(R (R Z6466 u24 24) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3209 u125 125),Z7368,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,Z7600,(R u1 Z39 1)⟩,⟨Z1004,Z4556,Z1004,Z1004⟩,⟨Z1750,Z5479,Z1750,Z1750⟩,⟨(R u49 Z2523 49),Z6853,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,(R (R Z7707 u40 40) u92 92),(R u65 Z227 65)⟩,⟨Z1148,(R Z4814 u72 72),Z1148,Z1148⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨(R u56 Z2738 56),Z7102,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨(R u14 Z476 14),(R Z4024 u72 72),Z7835,(R u14 Z476 14)⟩,⟨Z1351,Z5222,Z1351,Z1351⟩,⟨Z2170,(R Z6126 u92 92),Z2170,Z2170⟩,⟨(R Z2995 u124 124),(R Z7269 u40 40),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4341,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1501 29),Z5341,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6542 u108 108),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3325,Z7492,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R (R Z7633 u24 24) u92 92),(R u65 Z71 65)⟩,⟨(R Z1036 u92 92),Z4652,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u39 Z1783 39),Z5522,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2557 113),(R Z6920 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z270,Z3829,Z7739,Z270⟩,⟨Z1184,(R Z4839 u72 72),Z1184,Z1184⟩,⟨Z1963,Z5718,Z1963,Z1963⟩,⟨(R Z2783 u120 120),(R Z7122 u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z529,Z4203,Z529,Z529⟩,⟨Z1383,Z5245,Z1383,Z1383⟩,⟨Z2209,(R Z6250 u92 92),Z2209,Z2209⟩,⟨(R u127 Z3044 127),Z7322,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z907,Z4397,Z907,Z907⟩,⟨(R Z1552 u78 78),Z5371,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2363 109),Z6654,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3373,(R Z7512 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R (R Z7652 u24 24) u40 40),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),(R Z4769 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1828,Z5557,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R Z7001 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u39 Z310 39),Z3873,(R Z7770 u40 40),(R u39 Z310 39)⟩,⟨Z1238,(R Z4866 u72 72),Z1238,Z1238⟩,⟨(R (R u39 Z1999 39) u40 40),Z5781,(R (R u39 Z1999 39) u40 40),(R (R u39 Z1999 39) u40 40)⟩,⟨(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z7150 u40 40),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z551,Z4236,Z551,Z551⟩,⟨Z1414,Z5272,Z1414,Z1414⟩,⟨Z2241,Z6382,Z2241,Z2241⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7341 u24 24),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z936,Z4446,Z936,Z936⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5420,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6795 u92 92),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3451,(R Z7543 u40 40),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,(R Z7582 u92 92),(R u65 Z26 65)⟩,⟨Z984,Z4525,Z984,Z984⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5452,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6833 u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z177,Z3719,(R Z7685 u24 24),Z177⟩,⟨Z1134,(R Z4797 u72 72),Z1134,Z1134⟩,⟨Z1867,Z5620,Z1867,Z1867⟩,⟨(R (R Z2680 u120 120) u124 124),Z7062,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4001 u72 72),(R Z7806 u40 40),(R u1 Z420 1)⟩,⟨Z1315,Z5203,Z1315,Z1315⟩,⟨Z2133,Z6038,Z2133,Z2133⟩,⟨(R u60 Z2962 60),(R Z7235 u24 24),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z724,Z4313,Z724,Z724⟩,⟨(R u93 Z1484 93),Z5322,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2309 45),(R Z6482 u24 24),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u128 (R u127 Z3246 127) 128),(R Z7377 u108 108),(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3568,(R Z7606 u40 40),(R u1 Z43 1)⟩,⟨(R Z1014 u24 24),Z4572,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1754,Z5494,Z1754,Z1754⟩,⟨(R u49 Z2529 49),(R Z6859 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z244,Z3764,(R (R Z7714 u92 92) u108 108),Z244⟩,⟨Z1167,(R Z4820 u72 72),Z1167,Z1167⟩,⟨(R Z1945 u40 40),Z5675,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u56 Z2750 56),(R Z7108 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u76 Z488 76),(R Z4030 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1357 u92 92),Z5226,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2182,Z6150,Z2182,Z2182⟩,⟨Z2999,(R Z7275 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4346,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),Z5350,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2332 45),(R Z6571 u40 40),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3331,Z7496,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R (R Z7637 u24 24) u92 92),(R u1 Z90 1)⟩,⟨(R Z1040 u92 92),Z4656,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1811,Z5527,Z1811,Z1811⟩,⟨(R u49 Z2576 49),(R Z6959 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3835,(R Z7744 u40 40),(R (R Z295 u72 72) u78 78)⟩,⟨Z1191,(R Z4844 u72 72),Z1191,Z1191⟩,⟨Z1967,Z5732,Z1967,Z1967⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z7129 u40 40),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R Z534 u12 12),Z4211,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1400,Z5252,Z1400,Z1400⟩,⟨Z2215,Z6270,Z2215,Z2215⟩,⟨(R u60 Z3055 60),Z7326,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z922,Z4404,Z922,Z922⟩,⟨(R u29 Z1556 29),Z5380,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6683,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3395,(R Z7516 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3671,(R Z7656 u24 24),(R u65 Z129 65)⟩,⟨Z1101,(R Z4773 u72 72),Z1101,Z1101⟩,⟨Z1838,Z5575,Z1838,Z1838⟩,⟨(R u113 Z2616 113),(R Z7013 u40 40),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3877,(R Z7774 u40 40),(R u39 Z320 39)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z4874 u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u39 Z2003 39),Z5809,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2916,(R Z7156 u108 108),Z2916,Z2916⟩⟩,⟨⟨Z557,Z4248,Z557,Z557⟩,⟨(R u60 Z1420 60),Z5280,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2248 60),Z6410,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7346 u92 92) u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z955,Z4452,Z955,Z955⟩,⟨(R (R Z1628 u24 24) u64 64),Z5426,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z6801,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3456,Z7552,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3464,(R Z7568 u24 24),(R u1 Z10 1)⟩,⟨Z962,Z4486,Z962,Z962⟩,⟨(R u80 Z1640 80),Z5434,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6812,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z148,Z3680,(R (R Z7662 u24 24) u40 40),Z148⟩,⟨(R Z1118 u24 24),(R Z4779 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1847,Z5591,Z1847,Z1847⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7041 u24 24),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3946,Z7785,(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1266 29),(R Z4892 u72 72),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5974,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2934 113),(R Z7207 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4266,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u60 Z1431 60),Z5298,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 Z2259 60),Z6434,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3183,(R Z7355 u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,(R Z7589 u40 40),(R u65 Z31 65)⟩,⟨Z991,Z4533,Z991,Z991⟩,⟨Z1723,Z5459,Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z6842,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3735,(R (R Z7697 u40 40) u92 92),Z194⟩,⟨Z1140,(R Z4803 u72 72),Z1140,Z1140⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5645,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2714 113),(R Z7095 u24 24),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4008 u72 72),(R Z7818 u108 108),(R u65 Z446 65)⟩,⟨Z1327,Z5211,Z1327,Z1327⟩,⟨Z2151,(R Z6070 u40 40),Z2151,Z2151⟩,⟨Z2982,(R Z7242 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R Z750 u13 13),Z4325,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1490 93),Z5330,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R (R Z6506 u92 92) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R (R Z3316 u120 120) u124 124) 128),Z7383,(R u128 (R (R Z3316 u120 120) u124 124) 128),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,(R Z7612 u108 108),(R u65 Z64 65)⟩,⟨Z1021,Z4600,Z1021,Z1021⟩,⟨Z1759,Z5511,Z1759,Z1759⟩,⟨(R u113 Z2550 113),(R Z6866 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3801,(R Z7721 u92 92),(R u14 Z258 14)⟩,⟨(R Z1173 u24 24),(R Z4828 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1953,Z5696,Z1953,Z1953⟩,⟨Z2770,(R Z7114 u24 24),Z2770,Z2770⟩⟩,⟨⟨(R u76 Z501 76),(R Z4043 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1367,Z5235,Z1367,Z1367⟩,⟨Z2187,(R Z6190 u92 92),Z2187,Z2187⟩,⟨(R u60 Z3009 60),(R Z7308 u24 24),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4362,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5358,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2337 45),(R Z6606 u40 40),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3341,(R (R Z7504 u24 24) u40 40),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R Z7643 u24 24),(R u1 Z102 1)⟩,⟨(R u29 Z1056 29),Z4675,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1817 u103 103),Z5536,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R Z6976 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z300,Z3859,(R Z7751 u108 108),Z300⟩,⟨Z1197,(R Z4853 u72 72),Z1197,Z1197⟩,⟨Z1973,Z5745,Z1973,Z1973⟩,⟨(R u39 Z2803 39),Z7139,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u76 Z543 76),Z4226,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1406,Z5261,Z1406,Z1406⟩,⟨Z2233,(R Z6354 u24 24),Z2233,Z2233⟩,⟨(R u60 Z3066 60),(R Z7333 u24 24),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z927,Z4426,Z927,Z927⟩,⟨(R u93 Z1581 93),Z5398,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6759,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3413,(R Z7531 u40 40),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R Z7572 u24 24),(R u65 Z19 65)⟩,⟨Z970,Z4494,Z970,Z970⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5441,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2497 49),(R Z6820 u24 24),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3686,(R (R Z7667 u24 24) u108 108),(R Z163 u12 12)⟩,⟨Z1124,(R Z4787 u72 72),Z1124,Z1124⟩,⟨Z1854,Z5599,Z1854,Z1854⟩,⟨Z2664,Z7055,Z2664,Z2664⟩⟩,⟨⟨(R Z352 u103 103),(R Z3985 u72 72),(R (R Z7798 u40 40) u108 108),(R Z352 u103 103)⟩,⟨(R u93 Z1286 93),Z5195,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),Z5990,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u60 Z2947 60),(R Z7219 u40 40),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4286,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1472 29),Z5314,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),(R Z6454 u24 24),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3198 128),(R Z7363 u108 108),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R Z7597 u40 40),(R u1 Z36 1)⟩,⟨Z998,Z4546,Z998,Z998⟩,⟨Z1736,Z5471,Z1736,Z1736⟩,⟨(R u113 Z2519 113),(R Z6848 u40 40),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3756,(R Z7703 u92 92),(R u1 Z207 1)⟩,⟨Z1145,(R Z4808 u72 72),Z1145,Z1145⟩,⟨(R u109 Z1906 109),Z5657,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R Z7099 u40 40),Z2734,Z2734⟩⟩,⟨⟨Z459,(R Z4012 u72 72),(R Z7825 u108 108),Z459⟩,⟨Z1342,Z5216,Z1342,Z1342⟩,⟨Z2158,Z6114,Z2158,Z2158⟩,⟨Z2992,Z7259,Z2992,Z2992⟩⟩,⟨⟨Z776,Z4334,Z776,Z776⟩,⟨(R u93 Z1496 93),Z5335,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2322 109),(R Z6526 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,Z7395,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,Z7620,(R u65 Z68 65)⟩,⟨Z1028,Z4604,Z1028,Z1028⟩,⟨Z1763,Z5516,Z1763,Z1763⟩,⟨(R u113 Z2554 113),Z6876,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3823,(R Z7734 u108 108),(R u14 Z264 14)⟩,⟨Z1180,(R Z4833 u72 72),Z1180,Z1180⟩,⟨Z1960,Z5711,Z1960,Z1960⟩,⟨Z2780,(R Z7119 u92 92),Z2780,Z2780⟩⟩,⟨⟨Z524,Z4196,Z524,Z524⟩,⟨Z1374,Z5240,Z1374,Z1374⟩,⟨Z2197,Z6238,Z2197,Z2197⟩,⟨Z3041,Z7314,Z3041,Z3041⟩⟩,⟨⟨Z901,Z4380,Z901,Z901⟩,⟨(R u93 Z1531 93),Z5366,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2357 109),(R Z6634 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3357,(R Z7508 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R Z7647 u24 24),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z4703,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,Z5549,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R Z6993 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z307 39),Z3863,Z7757,(R u39 Z307 39)⟩,⟨Z1228,(R Z4861 u72 72),Z1228,Z1228⟩,⟨(R u39 Z1989 39),Z5769,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2841 56),(R Z7147 u40 40),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u76 Z547 76),Z4232,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1410 u92 92),Z5268,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2238 u108 108),(R Z6370 u40 40),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7337 u24 24),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z932,Z4436,Z932,Z932⟩,⟨(R u93 Z1591 93),Z5410,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6774,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3424,(R Z7540 u40 40),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R Z7579 u92 92),(R u65 Z23 65)⟩,⟨Z980,Z4508,Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5447,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),(R Z6825 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3710,(R (R Z7671 u24 24) u108 108),(R Z167 u12 12)⟩,⟨Z1131,(R Z4792 u72 72),Z1131,Z1131⟩,⟨Z1863,Z5606,Z1863,Z1863⟩,⟨(R Z2677 u120 120),Z7059,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z3994 u72 72),(R Z7803 u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1299 93),Z5199,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z6006,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2958 60),(R Z7229 u24 24),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4295,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1477 29),Z5318,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2304 45),(R Z6470 u24 24),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u128 (R u127 Z3242 127) 128),(R (R Z7370 u40 40) u108 108),(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,Z7601,(R u1 Z40 1)⟩,⟨Z1005,Z4564,Z1005,Z1005⟩,⟨Z1751,Z5488,Z1751,Z1751⟩,⟨(R u49 Z2525 49),(R (R Z6856 u40 40) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3761,(R (R Z7709 u40 40) u92 92),(R u65 Z232 65)⟩,⟨Z1160,(R Z4815 u72 72),Z1160,Z1160⟩,⟨Z1930,Z5670,Z1930,Z1930⟩,⟨(R u56 Z2747 56),Z7103,(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨(R u14 Z477 14),(R Z4025 u72 72),Z7840,(R u14 Z477 14)⟩,⟨(R Z1354 u92 92),Z5223,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2171,(R Z6138 u40 40),Z2171,Z2171⟩,⟨(R Z2996 u124 124),(R Z7272 u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4342,(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u29 Z1502 29),Z5343,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z6546,Z2329,Z2329⟩,⟨Z3326,(R Z7493 u40 40),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3615,(R (R Z7634 u24 24) u92 92),Z87⟩,⟨(R Z1037 u92 92),Z4653,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1789,Z5523,Z1789,Z1789⟩,⟨(R u113 Z2558 113),(R Z6924 u40 40),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z283,Z3830,(R (R Z7741 u40 40) u108 108),Z283⟩,⟨Z1186,(R Z4840 u72 72),Z1186,Z1186⟩,⟨Z1964,Z5719,Z1964,Z1964⟩,⟨(R Z2784 u120 120),(R Z7125 u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z530,Z4206,Z530,Z530⟩,⟨Z1384,Z5247,Z1384,Z1384⟩,⟨Z2210,Z6254,Z2210,Z2210⟩,⟨Z3045,Z7323,Z3045,Z3045⟩⟩,⟨⟨Z908,Z4401,Z908,Z908⟩,⟨Z1553,Z5375,Z1553,Z1553⟩,⟨(R Z2381 u78 78),Z6674,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3382,(R Z7513 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R (R Z7653 u24 24) u108 108),(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),(R Z4770 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1832,Z5567,Z1832,Z1832⟩,⟨(R u113 Z2613 113),(R (R Z7009 u40 40) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3874,(R Z7771 u40 40),(R u39 Z315 39)⟩,⟨(R Z1248 u72 72),(R Z4869 u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R u39 Z2000 39) u40 40),Z5797,(R (R u39 Z2000 39) u40 40),(R (R u39 Z2000 39) u40 40)⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R Z7152 u108 108),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z554,Z4245,Z554,Z554⟩,⟨Z1415,Z5275,Z1415,Z1415⟩,⟨Z2243,Z6386,Z2243,Z2243⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7343 u92 92),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z941,Z4449,Z941,Z941⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5422,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6798 u40 40),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3452,(R Z7544 u40 40),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,(R Z7583 u92 92),(R u65 Z27 65)⟩,⟨Z985,Z4526,Z985,Z985⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5454,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6834 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3722,(R Z7688 u92 92),(R u76 Z181 76)⟩,⟨Z1135,(R Z4799 u72 72),Z1135,Z1135⟩,⟨(R Z1868 u108 108),Z5623,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),(R Z7083 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4002 u72 72),(R Z7809 u40 40),(R Z429 u13 13)⟩,⟨Z1317,Z5206,Z1317,Z1317⟩,⟨Z2136,Z6046,Z2136,Z2136⟩,⟨Z2964,(R Z7238 u92 92),Z2964,Z2964⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4314,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),Z5325,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6486 u24 24),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7378 u108 108),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R Z7607 u40 40),(R u1 Z44 1)⟩,⟨(R Z1015 u24 24),Z4584,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1755,Z5497,Z1755,Z1755⟩,⟨(R u49 Z2530 49),(R Z6860 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z247,Z3765,(R (R Z7715 u92 92) u108 108),Z247⟩,⟨(R Z1169 u24 24),(R Z4821 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1946 u40 40),Z5678,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2754,(R Z7109 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z489 76),(R Z4031 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1358,Z5228,Z1358,Z1358⟩,⟨(R Z2183 u108 108),Z6170,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3002 60),Z7278,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4349,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5352,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6574 u108 108),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3333,Z7498,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R (R Z7638 u24 24) u92 92),(R u1 Z91 1)⟩,⟨(R Z1041 u92 92),Z4666,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1812 u103 103),Z5530,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6963 u40 40),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3840,(R Z7745 u40 40),(R Z296 u72 72)⟩,⟨Z1193,(R Z4847 u72 72),Z1193,Z1193⟩,⟨Z1968,Z5733,Z1968,Z1968⟩,⟨(R u56 Z2791 56),(R Z7130 u108 108),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z536 u12 12),Z4215,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1401,Z5253,Z1401,Z1401⟩,⟨Z2229,Z6274,Z2229,Z2229⟩,⟨(R u60 Z3056 60),Z7327,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z923,Z4416,Z923,Z923⟩,⟨(R u29 Z1564 29),Z5383,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),(R Z6719 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3397,(R Z7519 u92 92),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R Z7657 u24 24),(R u65 Z130 65)⟩,⟨Z1105,(R Z4774 u72 72),Z1105,Z1105⟩,⟨(R Z1839 u40 40),Z5579,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u113 Z2617 113),(R Z7014 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z321,Z3878,(R Z7776 u108 108),Z321⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z4883 u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2067,Z5838,Z2067,Z2067⟩,⟨(R u113 Z2921 113),Z7165,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z558,Z4254,Z558,Z558⟩,⟨(R u60 Z1422 60),Z5283,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2250 60),Z6414,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3158,(R Z7347 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z957,Z4462,Z957,Z957⟩,⟨(R (R Z1629 u16 16) u64 64),Z5429,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2470 80),(R Z6806 u24 24),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3458,Z7554,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42600 ok42600)
