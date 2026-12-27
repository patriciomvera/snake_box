import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s31024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 105014031999119) (lf 1130504670667014152) (lf 105014031999119) (lf 105014031999119)) (node (lf 1153027620231151800) (lf 747672310303211528) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 13153992772) (lf 7315693605) (lf 7315693605))) (node (node (lf 900799099506311300) (lf 7527046284777389129752) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915460010125) (lf 972862741596012564) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874296242312) (lf 107761535320076) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1080994218401956012) (lf 7969885242734605287460) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 26939175854093) (lf 95668115193886) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973740197) (lf 1130512369261789222) (lf 101716973740197) (lf 101716973740197)) (node (lf 7852466197) (lf 8707908115977032499214) (lf 7852466197) (lf 7852466197)) (node (lf 7986683961) (lf 135247849717808) (lf 7986683961) (lf 7986683961))) (node (node (lf 118209782145171) (lf 100067638165556) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897460) (lf 138005084799056) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056413) (lf 1071939182068629526) (lf 2056413) (lf 2056413)) (node (lf 3522869) (lf 1153049061109858372) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 7526983229984559317008) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 1130481581190922252) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 7231952413996934955016) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 15570108496) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217707533) (lf 7896107267041817853976) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971431) (lf 16845684774) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 972854491231944716) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856946281) (lf 91264834207782) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731948684) (lf 117658348077086) (lf 9731948684) (lf 9731948684)) (node (lf 1499191) (lf 138001997414448) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 135249863294996) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303352131776) (lf 7305793459875714990136) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 48929945346057) (lf 112162400469046) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564851) (lf 1130538762775740532) (lf 1564851) (lf 1564851)) (node (lf 761933) (lf 1153040261929697302) (lf 761933) (lf 761933)) (node (lf 3211591) (lf 1153049061244076102) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 7527082309176361648144) (lf 4764803079) (lf 4764803079)) (node (lf 7046832167) (lf 1130511268005314572) (lf 7046832167) (lf 7046832167)) (node (lf 57729259987013) (lf 7969885227341442498568) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 134156257230956) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 6715389547731715719196) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719377) (lf 16846258284) (lf 3288719377) (lf 3288719377)) (node (lf 16040648847) (lf 972854491232206860) (lf 16040648847) (lf 16040648847)) (node (lf 140753663541484) (lf 1062940778772955174) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3557007381) (lf 100067101294636) (lf 3557007381) (lf 3557007381)) (node (lf 135801968418967) (lf 138001057972280) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348761) (lf 1153022669609173012) (lf 53332287348761) (lf 53332287348761)) (node (lf 3211535) (lf 1098979471933440056) (lf 3211535) (lf 3211535))) (node (node (lf 101715094446217) (lf 1572928) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074909) (lf 675614714117668872) (lf 4094074909) (lf 4094074909)) (node (lf 1826975) (lf 135250937036836) (lf 1826975) (lf 1826975)) (node (lf 3391835) (lf 1108016358136594512) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 109960827043856) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 1130494775464869902) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 8707908112678497615880) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 972867685371478052) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365063) (lf 105563585773596) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691421747) (lf 1130512369127571492) (lf 3691421747) (lf 3691421747)) (node (lf 62127843385361) (lf 9530114062) (lf 62127843385361) (lf 62127843385361)) (node (lf 134706416615604) (lf 107757508788272) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 30238650343447) (lf 8855301942174068244526) (lf 30238650343447) (lf 30238650343447)) (node (lf 466999) (lf 1130537660042870852) (lf 466999) (lf 466999)) (node (lf 123159866687640) (lf 107762206408726) (lf 123159866687640) (lf 123159866687640)) (node (lf 3522845) (lf 9002902928456405270596) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 1753174) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 9127460872) (lf 12953575599) (lf 12953575599)) (node (lf 140752589652184) (lf 15570108464) (lf 140752589652184) (lf 140752589652184)) (node (lf 3195245) (lf 1153055660595642472) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1106053) (lf 83572547584016) (lf 1106053) (lf 1106053)) (node (lf 999903581552459918) (lf 85221278613512) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441906360) (lf 9002758780282980319240) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906709733) (lf 130855037943876) (lf 15906709733) (lf 15906709733))) (node (node (lf 1006739467) (lf 94568200896536) (lf 1006739467) (lf 1006739467)) (node (lf 846771849111306380) (lf 1107970730417373204) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980235) (lf 127552744914956) (lf 13758980235) (lf 13758980235)) (node (lf 62129856929839) (lf 9076689887159191650340) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 44533509398543) (lf 7379517371482252951582) (lf 44533509398543) (lf 44533509398543)) (node (lf 103916265447573) (lf 1130522264866586662) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 6789077440436839301140) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 1071975465952673840) (lf 7047159865) (lf 7047159865))) (node (node (lf 118209782145159) (lf 7527172400960118521908) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532881048) (lf 1044953871208480856) (lf 105565532881048) (lf 105565532881048)) (node (lf 2056415) (lf 7305739397988488773654) (lf 2056415) (lf 2056415)) (node (lf 3350935) (lf 1153056757691367492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 6641602564839673528336) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 9395462156) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468229559387742214) (lf 8560117987306438590472) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7986798631) (lf 16509747280) (lf 7986798631) (lf 7986798631))) (node (node (lf 95117487743115) (lf 8265105198911463276568) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384938639) (lf 12349300792) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 828739302619283468) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856913457) (lf 1098969576328527910) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 7084333445201925619756) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 127553751547952) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116066455) (lf 8707601874500905631764) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 8707746009480191049784) (lf 3219847) (lf 3219847))) (node (node (lf 48932092846101) (lf 1490998) (lf 48932092846101) (lf 48932092846101)) (node (lf 1466539) (lf 7969624018563054534664) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 9076897045045469675542) (lf 15101304989) (lf 15101304989)) (node (lf 3342663) (lf 1044953867785797712) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 7527091316375616405520) (lf 2617434119) (lf 2617434119)) (node (lf 3825606693) (lf 1130522263121756172) (lf 3825606693) (lf 3825606693)) (node (lf 44535120453641) (lf 9076689871766028861448) (lf 44535120453641) (lf 44535120453641)) (node (lf 860233) (lf 17181818990) (lf 860233) (lf 860233))) (node (node (lf 7527046280383705464964) (lf 94568469331996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695688721) (lf 16510050422) (lf 62125695688721) (lf 62125695688721)) (node (lf 130855441318030) (lf 140746884251660) (lf 130855441318030) (lf 130855441318030)) (node (lf 7986913395) (lf 9002983976757023670310) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 105564659515436) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925158) (lf 1130537659237564472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 1098959680724140052) (lf 6510288921) (lf 6510288921)) (node (lf 3457297) (lf 9002983986652628320312) (lf 3457297) (lf 3457297))) (node (node (lf 828746454143238280) (lf 8855401035659521736776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 675614716265152520) (lf 12953559197) (lf 12953559197)) (node (lf 12986944728738600517712) (lf 107763280150566) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375457) (lf 8707908156658962727000) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4899086345) (lf 112159850332176) (lf 4899086345) (lf 4899086345)) (node (lf 1053937981860438154) (lf 1044920335231418382) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 110514274869385) (lf 1153049057083326472) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429734148749317144652) (lf 140748494602276) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671497359) (lf 112160655638556) (lf 10671497359) (lf 10671497359)) (node (lf 12282388627) (lf 1062939682415673380) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226405969936) (lf 135249460641806) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7986667575) (lf 1098986069003108400) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 7896107279136445759534) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3825639449) (lf 108862053679174) (lf 3825639449) (lf 3825639449)) (node (lf 778333) (lf 127553416003606) (lf 778333) (lf 778333)) (node (lf 3473695) (lf 1044942872669454404) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663780156267462668) (lf 698134917183275016) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 134149546344456) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 16509747248) (lf 1892581) (lf 1892581)) (lf 3244399)))) (node (node (node (node (lf 1204359) (lf 6715317483540607893520) (lf 1204359) (lf 1204359)) (node (lf 10773348927599370608644) (lf 1044920334828765192) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125907840344261) (lf 891787497708060680) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 13288210502) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 6715425574329711493144) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 85222217875478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388921925) (lf 135249326424076) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194347) (lf 9002983975657512042532) (lf 16175194347) (lf 16175194347))) (node (node (lf 44533509398537) (lf 105563719991326) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025301) (lf 1130534359494672422) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232641372183) (lf 9932505108) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056435) (lf 1071984262045827120) (lf 2056435) (lf 2056435))) (node (node (lf 7896026202252887867526) (lf 131953475846196) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1007677) (lf 1130538760896692312) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 7305793441184017317910) (lf 1728667) (lf 1728667)) (node (lf 3506497) (lf 1071965570347958342) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 8855211853688846254096) (lf 11074117765) (lf 11074117765)) (node (lf 126456052375686) (lf 738675560435449868) (lf 126456052375686) (lf 126456052375686)) (node (lf 127008023060679) (lf 882780299124572168) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 134154915053656) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321394720901) (lf 131951596797976) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071952929991475342) (lf 16845946950) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062962225558880396) (lf 9002839847275296391180) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129722499121) (lf 8560118003799113007142) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161207443) (lf 95669054717996) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 138005084799024) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076770979996205891734) (lf 81369229557780) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 7969885253729721565240) (lf 3547567) (lf 3547567))) (node (node (lf 10330573028832560988168) (lf 112163071557696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056363) (lf 81372987424776) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 107763145932836) (lf 6510338135) (lf 6510338135)) (node (lf 3211601) (lf 1062977062656868432) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 8855301925681393827856) (lf 10134560903) (lf 10134560903)) (node (lf 7046897701) (lf 1130533258238197772) (lf 7046897701) (lf 7046897701)) (node (lf 48933703852101) (lf 1062924286098538504) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957033582820) (lf 7969741127546529169444) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1171471) (lf 7527082315773431414812) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 747687708499165220) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 9003056020057410568204) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 882806686598234160) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 112161729380396) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 107762542051396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 8707908119275567382548) (lf 6510288969) (lf 6510288969)) (node (lf 3277079) (lf 9003056044246666379320) (lf 3277079) (lf 3277079))) (node (node (lf 972878684850667656) (lf 1638472) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 9076473698983914684424) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098192) (lf 127554489745446) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490145) (lf 1153049062452035672) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110510650499207) (lf 131951059927056) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926672416781) (lf 1130493676355878932) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906181) (lf 7969660049559096819724) (lf 128107668906181) (lf 128107668906181)) (node (lf 130307900154029) (lf 8707691955289546227748) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222795) (lf 1277980) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 1130537657895387172) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 8707691943194918322190) (lf 1728595) (lf 1728595)) (node (lf 135805928128694) (lf 1044943972181000240) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 87421443301511) (lf 112161863598126) (lf 87421443301511) (lf 87421443301511)) (node (lf 532537) (lf 1130531063107223622) (lf 532537) (lf 532537)) (node (lf 778315) (lf 17181098006) (lf 778315) (lf 778315)) (node (lf 3162407) (lf 1107993268392165444) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651873428) (lf 16845438984) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806208975238779568176) (lf 7231862342004387381256) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 12348686392) (lf 1990887) (lf 1990887)) (lf 3252619)))) (node (node (node (node (lf 872488965) (lf 6346391609265000529936) (lf 872488965) (lf 872488965)) (node (lf 125356406571173) (lf 1130537656016338952) (lf 125356406571173) (lf 125356406571173)) (node (lf 112163609419908) (lf 1062924286098276360) (lf 112163609419908) (lf 112163609419908)) (node (lf 16443547813) (lf 134153707094086) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559947) (lf 7084369463003828371480) (lf 15944059559947) (lf 15944059559947)) (node (lf 61026184060967) (lf 1107970730551590934) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 7969732107153134878732) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 9003056033251550101540) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724190736521) (lf 8855355976573503766558) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759956) (lf 101165472088112) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 9932767252) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248944320) (lf 1099008059235991600) (lf 17248944320) (lf 17248944320))) (node (node (lf 13745439023113) (lf 105565330604086) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 1130537662458789992) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 972859988790345750) (lf 1810525) (lf 1810525)) (node (lf 3195205) (lf 8560262136579375169606) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 7527055287578597376016) (lf 13221798021) (lf 13221798021)) (node (lf 2617548809) (lf 85221546786828) (lf 2617548809) (lf 2617548809)) (node (lf 1035945575462789254) (lf 9002893888271801679880) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040911015) (lf 130857453863016) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 7084261378811794538524) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416622125) (lf 16846094424) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040681671) (lf 891789697402585100) (lf 16040681671) (lf 16040681671)) (node (lf 141303419363565) (lf 1153029267886997542) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1946329107) (lf 98967589650476) (lf 1946329107) (lf 1946329107)) (node (lf 101717107859607) (lf 882806692436803640) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 1098959680723877908) (lf 6510288983) (lf 6510288983)) (node (lf 3326217) (lf 1153030368606601272) (lf 3326217) (lf 3326217))) (node (node (lf 119307280507029) (lf 8855446067257749012544) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575925) (lf 666607517010395144) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 127554355527716) (lf 1843423) (lf 1843423)) (node (lf 3539285) (lf 140753058463824) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208351879) (lf 7896107262643771342864) (lf 11208351879) (lf 11208351879)) (node (lf 7046832137) (lf 1107970729880502284) (lf 7046832137) (lf 7046832137)) (node (lf 48933166948361) (lf 140746615816200) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957033566408) (lf 1153012775078117412) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 9961448981879765196806) (lf 100066027552796) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 7583834161) (lf 1130504672546062372) (lf 7583834161) (lf 7583834161)) (node (lf 53331750395921) (lf 90169483231246) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 1062950674377408560) (lf 2007157) (lf 2007157))) (node (node (lf 810731505810817156) (lf 1409068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543159) (lf 1044942876092203076) (lf 4362543159) (lf 4362543159)) (node (lf 119311441666201) (lf 90170020102166) (lf 119311441666201) (lf 119311441666201)) (node (lf 3375389) (lf 1153055657374416952) (lf 3375389) (lf 3375389))) (node (node (lf 1286299) (lf 1671244) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 9127198728) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095064) (lf 13153894448) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195235) (lf 8781713156148537688168) (lf 3195235) (lf 3195235)))) (node (node (node (lf 110511187370117) (lf 85772107743256) (lf 110511187370117) (lf 110511187370117)) (node (lf 90673421238059478307651596) (lf 137998641790996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874296258756) (lf 90169349013516) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307497500845) (lf 7969876235535350530084) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745353871) (lf 94568603549726) (lf 11745353871) (lf 11745353871)) (node (lf 64324987297813) (lf 828753601303609382) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309182611) (lf 8560181040999756775438) (lf 16309182611) (lf 16309182611)) (node (lf 7986913369) (lf 127550328799280) (lf 7986913369) (lf 7986913369))) (node (node (lf 118207768879239) (lf 131953073193006) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 138004279394384) (lf 101717107974297) (lf 101717107974297)) (node (lf 104576584825608356753915930) (lf 891795194289455126) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3457325) (lf 9002983993249698086980) (lf 3457325) (lf 3457325))) (node (node (lf 10551816850382935736334) (lf 1130494775062216712) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187618913452080) (lf 1153011673687425032) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 134152767569976) (lf 7315726437) (lf 7315726437)) (lf 3539321))))) (node (node (node (node (node (lf 90117) (lf 5756068777307456864272) (lf 90117) (lf 90117)) (node (lf 855771350710796430) (lf 882790748243132424) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 7969741112153366380552) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852564549) (lf 118760409858116) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803497552822404) (lf 7895981166252251250712) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812884133) (lf 1044920335634071572) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 108861046964236) (lf 1663051) (lf 1663051)) (node (lf 1067481769849749676) (lf 8560181053094384680996) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44531361898509) (lf 98966650126366) (lf 44531361898509) (lf 44531361898509)) (node (lf 101716973740181) (lf 91269867634726) (lf 101716973740181) (lf 101716973740181)) (node (lf 7852302357) (lf 9003074035555431710734) (lf 7852302357) (lf 7852302357)) (node (lf 7852597337) (lf 17180524592) (lf 7852597337) (lf 7852597337))) (node (node (lf 100615985488007) (lf 8265006135112823734324) (lf 100615985488007) (lf 100615985488007)) (node (lf 864792845495992472) (lf 135250333057104) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810587) (lf 1098960780235505686) (lf 1810587) (lf 1810587)) (node (lf 3359031) (lf 9003074065242245660740) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 86871082516496) (lf 4630683653) (lf 4630683653)) (node (lf 3691372583) (lf 698139315498287116) (lf 3691372583) (lf 3691372583)) (node (lf 1468220762355195910) (lf 7305739390291907379208) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7986864231) (lf 15838576720) (lf 7986864231) (lf 7986864231))) (node (node (lf 42334217805837) (lf 109961363914776) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403384971407) (lf 1269808) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 1062926485121531916) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946257) (lf 972868784883105830) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9731948680) (lf 131951999451166) (lf 9731948680) (lf 9731948680)) (node (lf 31339772698647) (lf 10402529328) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 17181081620) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162371) (lf 882806687403638840) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846103) (lf 117659958689846) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564843) (lf 5460866824533992112136) (lf 1564843) (lf 1564843)) (node (lf 761885) (lf 8707908120375079010326) (lf 761885) (lf 761885)) (node (lf 3227975) (lf 9003074066341757288518) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543626759) (lf 98965710602256) (lf 1543626759) (lf 1543626759)) (node (lf 3825524745) (lf 85221547048972) (lf 3825524745) (lf 3825524745)) (node (lf 40136939708425) (lf 8560181037701221892104) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 135255768875116) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 7084324429206577840156) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703087) (lf 15973179502) (lf 7583703087) (lf 7583703087)) (node (lf 16040845455) (lf 1044912086343876620) (lf 16040845455) (lf 16040845455)) (node (lf 140753663541480) (lf 1107976775717748774) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 83417800140907063963435012) (lf 7527136367765052981292) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015642742935) (lf 1044936279022436408) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973401673) (lf 9002893894868871446548) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 1107986671322398776) (lf 3244303) (lf 3244303))) (node (node (lf 119307280490633) (lf 8855355999663247949896) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094009373) (lf 6789077433839769534472) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 17181212708) (lf 1843297) (lf 1843297)) (node (lf 3440987) (lf 1108019656671526992) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7305658333200028598407) (lf 7896125277042280857616) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 137998239137806) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 8781695088973470040072) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 1044925280483147812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96216999387271) (lf 7527172387765978988572) (lf 96216999387271) (lf 96216999387271)) (node (lf 12282405043) (lf 1130522264732368932) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192721) (lf 127552879132686) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443654324) (lf 972885277557686320) (lf 16443654324) (lf 16443654324))) (node (node (lf 47830836387863) (lf 105564793733166) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655833) (lf 1107993270875504708) (lf 3825655833) (lf 3825655833)) (node (lf 119311374549144) (lf 108861718052886) (lf 119311374549144) (lf 119311374549144)) (node (lf 3359007) (lf 9076689904751377694788) (lf 3359007) (lf 3359007))) (node (node (lf 10478164980977407000588) (lf 131956428636256) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 118756383326216) (lf 12953575583) (lf 12953575583)) (node (lf 843877) (lf 15838576688) (lf 843877) (lf 843877)) (node (lf 3309933) (lf 1153056760107286632) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1138821) (lf 5829873768000938803216) (lf 1138821) (lf 1138821)) (node (lf 8191210140077751713934) (lf 137997836746760) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 1153012773199069192) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 134153572876356) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 7527055291976643887128) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674276) (lf 10403102742) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1925323) (lf 129751768203276) (lf 1925323) (lf 1925323)) (node (lf 62129856897071) (lf 1153030367264423972) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 26939175837705) (lf 7527091324072197799966) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702859493557) (lf 1044926383417786406) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426915254343) (lf 675621313334919188) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862694456) (lf 1098997064119550000) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 6715326495144419672198) (lf 112162266251316) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 1130531064315183192) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 7969822184643240591382) (lf 1826971) (lf 1826971)) (node (lf 3375425) (lf 972886377069412422) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 7084324422609508073488) (lf 11074084997) (lf 11074084997)) (node (lf 100067236438150) (lf 10403020812) (lf 100067236438150) (lf 100067236438150)) (node (lf 14430052551) (lf 8707691939896383438856) (lf 14430052551) (lf 14430052551)) (node (lf 6912794663) (lf 2097232) (lf 6912794663) (lf 6912794663))) (node (node (lf 112709673787531) (lf 8855401009271242670104) (lf 112709673787531) (lf 112709673787531)) (node (lf 131404458745999) (lf 16845832248) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629901) (lf 7969822179145682452492) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856716849) (lf 140748628820006) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 7527055302971760164908) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 138004279394352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 9002749779680795328532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3350935) (lf 9002893914660080746552) (lf 3350935) (lf 3350935))) (node (node (lf 48932092846089) (lf 7896107289032050409536) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466523) (lf 1152998479547695112) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 91270471270436) (lf 14832738461) (lf 14832738461)) (node (lf 3293515) (lf 1062968266563715152) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764917767) (lf 100065222246416) (lf 4764917767) (lf 4764917767)) (node (lf 3288637449) (lf 1044920335097200652) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745223) (lf 1153030365385375752) (lf 57730333745223) (lf 57730333745223)) (node (lf 132506789404873) (lf 135256305746036) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046286980976582794) (lf 94568469331996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477613) (lf 16846340214) (lf 4362477613) (lf 4362477613)) (node (lf 130856783528078) (lf 8560262104693537964044) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577896691) (lf 8707908129171172032550) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 7527172396562072010796) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 140749837656120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729161) (lf 140747421122580) (lf 729161) (lf 729161)) (node (lf 3522833) (lf 9076770962947600744504) (lf 3522833) (lf 3522833))) (node (node (lf 972861642219094152) (lf 117661166649416) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 7969669054559328321544) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457348696) (lf 108862791794726) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408225) (lf 8781695132953935151192) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4899151881) (lf 8855401004873196158992) (lf 4899151881) (lf 4899151881)) (node (lf 1417261) (lf 1130531059349127182) (lf 1417261) (lf 1417261)) (node (lf 128107668906183) (lf 78074720927756) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016382146554406048989228) (lf 7305739405685070168100) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745239183) (lf 117658213859356) (lf 11745239183) (lf 11745239183)) (node (lf 16308953267) (lf 1130533259848810532) (lf 16308953267) (lf 16308953267)) (node (lf 12396716473473078755344) (lf 17181032462) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 135805995245751) (lf 140750642249776) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 87421443301523) (lf 109962840309806) (lf 87421443301523) (lf 87421443301523)) (node (lf 466997) (lf 138001997496390) (lf 466997) (lf 466997)) (node (lf 761939) (lf 129752439291926) (lf 761939) (lf 761939)) (node (lf 3522847) (lf 1062957271447371844) (lf 3522847) (lf 3522847))) (node (node (lf 103914386137229) (lf 698139315229851656) (lf 103914386137229) (lf 103914386137229)) (node (lf 864796144030826654) (lf 135249057988616) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925349) (lf 2097200) (lf 1925349) (lf 1925349)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 7084252365015470014480) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 1130531058946473992) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 74772159791112) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 118760544075846) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 7084360455804573614104) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 882790749182656534) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162635) (lf 17181016076) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507192090799) (lf 9076770951952484466724) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10035244958226898321416) (lf 7527172388865490616350) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 134702322458773) (lf 1098969578946330662) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426780905495) (lf 101165002326036) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056427) (lf 1099005860212703280) (lf 2056427) (lf 2056427))) (node (node (lf 7896026205551489900678) (lf 131953475846196) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 1130533264412213352) (lf 516147) (lf 516147)) (node (lf 2056395) (lf 882787995705966614) (lf 2056395) (lf 2056395)) (node (lf 3522881) (lf 1098987168514834502) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 94567664025616) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652230) (lf 1130493675819008012) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503909063) (lf 7969876220142187741192) (lf 15503909063) (lf 15503909063)) (node (lf 15638257831) (lf 135254426697816) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 1245208) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 1269840) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464460) (lf 7305793435686459179020) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129454063665) (lf 8707691956389057855526) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161436819) (lf 95669054717996) (lf 14161436819) (lf 14161436819)) (node (lf 105015777091751) (lf 138005219033136) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061472918) (lf 972858889278455828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 8560181064089500958776) (lf 3178761) (lf 3178761))) (node (node (lf 10330573028832560971784) (lf 112163071557696) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056347) (lf 666607514862911496) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 108862657576996) (lf 6510338079) (lf 6510338079)) (node (lf 3244369) (lf 1071984262045827152) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208302727) (lf 105562780467216) (lf 11208302727) (lf 11208302727)) (node (lf 7046733833) (lf 1071941932861472780) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874309) (lf 1071931485487497224) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080992019110461640) (lf 8707610890496253411364) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 17043571204107) (lf 98966515908636) (lf 17043571204107) (lf 17043571204107)) (node (lf 62126769446957) (lf 90170355744804) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 9076842996352382992396) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880243) (lf 101160438923312) (lf 16577880243) (lf 16577880243))) (node (node (lf 6641530511650192507012) (lf 112161729380396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 138001863278660) (lf 1515577) (lf 1515577)) (node (lf 6510288921) (lf 9003056024455457079316) (lf 6510288921) (lf 6510288921)) (node (lf 3375385) (lf 9076843020541638803512) (lf 3375385) (lf 3375385))) (node (node (lf 972878684850651272) (lf 117661435084876) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 1153003977105915912) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490649) (lf 135251071254566) (lf 141302345490649) (lf 141302345490649)) (node (lf 3514795) (lf 8781713147352444665944) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370119) (lf 131951059927056) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926403915789) (lf 747682760227078164) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 82472767504396) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057823949) (lf 9002839860469435924516) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 96217938911367) (lf 7084324430306089467934) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 140748495478820) (lf 31339638464533) (lf 31339638464533)) (node (lf 712787) (lf 1153029266276384782) (lf 712787) (lf 712787)) (node (lf 1112522164304265398) (lf 1062958370958917680) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985504407) (lf 117659421818926) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362543129) (lf 140750777180230) (lf 4362543129) (lf 4362543129)) (node (lf 1007711) (lf 9002749780780306956310) (lf 1007711) (lf 1007711)) (node (lf 3211559) (lf 140750642348100) (lf 3211559) (lf 3211559))) (node (node (lf 990895282651873420) (lf 738675560167014408) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 7969732104954111623176) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 118759604551736) (lf 1990891) (lf 1990891)) (lf 3375481)))) (node (node (node (node (lf 1409359877) (lf 6420178585559972954128) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642884) (lf 1107970729612066824) (lf 125355869642884) (lf 125355869642884)) (node (lf 1026932878649892996) (lf 1071931485487235080) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15369543845) (lf 135253218738246) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957888523) (lf 100065759117336) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026184060943) (lf 11007123492) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 828739301008605196) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911023) (lf 1153049058962374692) (lf 16040911023) (lf 16040911023))) (node (node (lf 79724123619464) (lf 112160789856286) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002839869819446395028) (lf 138001057775664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 118757188632596) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248813248) (lf 140753326932016) (lf 17248813248) (lf 17248813248))) (node (node (lf 31337759301653) (lf 7527172402059630149686) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 140753058881640) (lf 1548459) (lf 1548459)) (node (lf 794717) (lf 140747555340310) (lf 794717) (lf 794717)) (node (lf 3227973) (lf 9002983994349209714758) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 8855220860888101011472) (lf 1105927) (lf 1105927)) (node (lf 7046750245) (lf 137998104920076) (lf 7046750245) (lf 7046750245)) (node (lf 1646665) (lf 9076680864566774104072) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 134155988795496) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552868493) (lf 7526983236581629083676) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189365777) (lf 15570526312) (lf 26941189365777) (lf 26941189365777)) (node (lf 13624729743) (lf 7969885229540465754124) (lf 13624729743) (lf 13624729743)) (node (lf 141303419363561) (lf 891803991053746214) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 29139004497941) (lf 7527091331768779194412) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 1130511270958104632) (lf 135802102669479) (lf 135802102669479)) (node (lf 729175) (lf 828743700665794580) (lf 729175) (lf 729175)) (node (lf 3195149) (lf 972878680488017976) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462601) (lf 123158187999296) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575917) (lf 7969660047360073564168) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 129753378816036) (lf 15101321375) (lf 15101321375)) (node (lf 3359063) (lf 1071986461069115472) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355835527) (lf 8265042144118633463824) (lf 13355835527) (lf 13355835527)) (node (lf 7046897673) (lf 1130538755796418572) (lf 7046897673) (lf 7046897673)) (node (lf 57729259970569) (lf 8560262102494514708488) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 828752495148138532) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 100066027552796) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703057) (lf 882795697320525860) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418129) (lf 9529851918) (lf 62127843418129) (lf 62127843418129)) (node (lf 958579) (lf 1098979471933243440) (lf 958579) (lf 958579))) (node (node (lf 810733704834072708) (lf 98967723868206) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558553) (lf 1130531062973005892) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622395033) (lf 91269531746326) (lf 123709622395033) (lf 123709622395033)) (node (lf 3391773) (lf 1153056756886061112) (lf 3391773) (lf 3391773))) (node (node (lf 1302683) (lf 123159664394326) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 101164197019656) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942040) (lf 13288128560) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309923) (lf 9003074085033454960744) (lf 3309923) (lf 3309923)))) (node (node (node (lf 110511187435657) (lf 7379409281792660979736) (lf 110511187435657) (lf 110511187435657)) (node (lf 90673421238059478307602444) (lf 828747553519894548) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 972888033719779464) (lf 91268860657676) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080994218402152652) (lf 8560172045895129923620) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 6420178585566483398790) (lf 94568603549726) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337364) (lf 1130504672680280102) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 133055269986450) (lf 972855590743834638) (lf 133055269986450) (lf 133055269986450)) (node (lf 7986913337) (lf 129749620490288) (lf 7986913337) (lf 7986913337))) (node (node (lf 118209782161559) (lf 1425454) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 138004547862608) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827037) (lf 82468741185558) (lf 1827037) (lf 1827037)) (node (lf 3359023) (lf 1153040265016705092) (lf 3359023) (lf 3359023))) (node (node (lf 10551960965571011592206) (lf 85221278351368) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 141300197744825) (lf 747672308155727880) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 135252279214136) (lf 7047258181) (lf 7047258181)) (lf 3187075))))) (node (node (node (node (node (lf 90119) (lf 6641512492847125954576) (lf 90119) (lf 90119)) (node (lf 999886538786652302) (lf 1130511267736879112) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922748) (lf 8560036922513145774088) (lf 140750441922748) (lf 140750441922748)) (node (lf 7852564517) (lf 127556503011396) (lf 7852564517) (lf 7852564517))) (node (node (lf 900803498022609030) (lf 8264916047727113371672) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 130303739076749) (lf 1130531059751780372) (lf 130303739076749) (lf 130303739076749)) (node (lf 1486246156249423882) (lf 9395896332) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 1080994217999302828) (lf 8707755005684329529380) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 26939175854089) (lf 98966650126366) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025331) (lf 137999850012710) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544200349672228290580) (lf 82473304375316) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 7852597305) (lf 1044953867785797680) (lf 7852597305) (lf 7852597305))) (node (node (lf 118208171532423) (lf 105565196386356) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717040857240) (lf 138005219033168) (lf 101717040857240) (lf 101717040857240)) (node (lf 1827027) (lf 1107967979624464406) (lf 1827027) (lf 1827027)) (node (lf 3424567) (lf 9076897070334237114436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 86871082516496) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 1130484879725854732) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1468229558448218118) (lf 828737103596027912) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7449927751) (lf 15972810832) (lf 7449927751) (lf 7449927751))) (node (node (lf 81000834017446539126980612) (lf 7896125281440327368728) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 1007664) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 1107962482066325516) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946225) (lf 1044926379994775590) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 9731932296) (lf 131951999451166) (lf 9731932296) (lf 9731932296)) (node (lf 65424767508503) (lf 16844980272) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 738671705970737172) (lf 135804250415255) (lf 135804250415255)) (node (lf 3187075) (lf 7969876246530466807864) (lf 3187075) (lf 3187075))) (node (node (lf 31337759285257) (lf 123157516910646) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564827) (lf 5534653800828964536328) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 1153049058022850582) (lf 6241755165) (lf 6241755165)) (node (lf 3260743) (lf 9076897071433748742214) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617368583) (lf 98965710602256) (lf 2617368583) (lf 2617368583)) (node (lf 7046897703) (lf 137998105182220) (lf 7046897703) (lf 7046897703)) (node (lf 48933703852103) (lf 8707754990291166740488) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584161865) (lf 17181802604) (lf 7584161865) (lf 7584161865))) (node (node (lf 6346382602072256233604) (lf 7527046286976412385308) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622097) (lf 16846274670) (lf 35737416622097) (lf 35737416622097)) (node (lf 130856783528134) (lf 1062926485121794060) (lf 130856783528134) (lf 130856783528134)) (node (lf 140753663525096) (lf 140748629082150) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 86321931657363) (lf 8855301941074556616748) (lf 86321931657363) (lf 86321931657363)) (node (lf 135801968320663) (lf 1130531062167699512) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401625) (lf 9002902902068126203924) (lf 5973401625) (lf 5973401625)) (node (lf 3408145) (lf 140749837041720) (lf 3408145) (lf 3408145))) (node (node (lf 119309428007061) (lf 112163608428616) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559221) (lf 7231799291609604079624) (lf 12953559221) (lf 12953559221)) (node (lf 53332555800657) (lf 11140464678) (lf 53332555800657) (lf 53332555800657)) (node (lf 3539291) (lf 140753863868496) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 8855355968876922372112) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 828747553117241358) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125765) (lf 9003056017858387312648) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 1062939679261065252) (lf 1941613) (lf 1941613))) (node (node (lf 9731956871) (lf 109961632350236) (lf 9731956871) (lf 9731956871)) (node (lf 12148170899) (lf 1044925283906158628) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078755400) (lf 129751902421006) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443539636) (lf 1044942872669356080) (lf 16443539636) (lf 16443539636))) (node (node (lf 47832447000599) (lf 105564793733166) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 1130538759554515012) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008925627905540248) (lf 10066984982) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3408159) (lf 1153030369411907652) (lf 3408159) (lf 3408159))) (node (node (lf 10478164998020038606868) (lf 1835104) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 127552476479496) (lf 12819292335) (lf 12819292335)) (node (lf 876647) (lf 15972810800) (lf 876647) (lf 876647)) (node (lf 3342701) (lf 1153056760912593012) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204357) (lf 6420169578360718196752) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 972862740790706184) (lf 1351717) (lf 1351717)) (node (lf 5167980613) (lf 828737101985349640) (lf 5167980613) (lf 5167980613)) (node (lf 15638241477) (lf 135253084520516) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 95667712540696) (lf 11476770955) (lf 11476770955)) (node (lf 1062944631225090188) (lf 16845553686) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663115) (lf 130851279847436) (lf 1663115) (lf 1663115)) (node (lf 1648379043718709350) (lf 8560262117887677497380) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 44531361882121) (lf 100066161770526) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973625493) (lf 1130531060959739942) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 7969669061156398088212) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338057388088) (lf 1108004263508508720) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 7895918115861830975622) (lf 117659824472116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 1130533263338471512) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 9076626829067826954262) (lf 1728715) (lf 1728715)) (node (lf 3408193) (lf 1044943972181082182) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 7527046280379342618640) (lf 13221568645) (lf 13221568645)) (node (lf 126456052433063) (lf 9396248588) (lf 126456052433063) (lf 126456052433063)) (node (lf 15503794375) (lf 9076626821371245559816) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 127557845188696) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 117657945423896) (lf 95118293049483) (lf 95118293049483)) (node (lf 855780147877691534) (lf 13154607172) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1062970472097464516) (lf 8560117989505461846028) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129722695761) (lf 7231952430489609371686) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161191059) (lf 8264925065921484406828) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 138004547862576) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 9002758786880050085908) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3449251) (lf 1153029269094957112) (lf 3449251) (lf 3449251))) (node (node (lf 10330573011789929414664) (lf 109964048269376) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2056371) (lf 78074452492296) (lf 2056371) (lf 2056371)) (node (lf 123160135041180) (lf 11006246948) (lf 123160135041180) (lf 123160135041180)) (node (lf 3391821) (lf 1098997064119550032) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4765048839) (lf 100065222246416) (lf 4765048839) (lf 4765048839)) (node (lf 7046832165) (lf 1130531059214909452) (lf 7046832165) (lf 7046832165)) (node (lf 48933166964745) (lf 972852292208951304) (lf 48933166964745) (lf 48933166964745)) (node (lf 132506789388489) (lf 17181868148) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7527046286980775231620) (lf 7084333436405832597532) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288702993) (lf 2097307) (lf 3288702993) (lf 3288702993)) (node (lf 130856783495310) (lf 8707836057283482812428) (lf 130856783495310) (lf 130856783495310)) (node (lf 16443662547) (lf 9003056034351061729318) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 7896125292435443646508) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076626847213796245654) (lf 891820488761327684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973286937) (lf 9002983966861419020308) (lf 5973286937) (lf 5973286937)) (node (lf 3178773) (lf 1153040264211398712) (lf 3178773) (lf 3178773))) (node (node (lf 972878684850667668) (lf 8855446071655795523656) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12685058205) (lf 8559964864919107715080) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401457348688) (lf 11140726822) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440993) (lf 9003056061838852423768) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760533807327459983364) (lf 117657408552976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 10403086356) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125705) (lf 5534689831825006821388) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057873101) (lf 7969822192339821985828) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 96217938911371) (lf 117658213859356) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308920467) (lf 1071946881670430756) (lf 16308920467) (lf 16308920467)) (node (lf 12396716473473078722576) (lf 828740400520232974) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 135805928259798) (lf 108857020432432) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615582834835) (lf 7896125293534955274286) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825639449) (lf 1130522267014070342) (lf 3825639449) (lf 3825639449)) (node (lf 761931) (lf 134150485868566) (lf 761931) (lf 761931)) (node (lf 3309861) (lf 1071964470836330564) (lf 3309861) (lf 3309861))) (node (node (lf 846763051944411276) (lf 698140414741495816) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 17180983304) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 107764488110136) (lf 1990885) (lf 1990885)) (lf 3457393)))) (node (node (node (node (lf 80273610948740) (lf 85771570872336) (lf 80273610948740) (lf 80273610948740)) (node (lf 125906229502117) (lf 1130533257969762312) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 972852292208689160) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676901) (lf 127556637229126) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 8264952076524132401176) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 1044920335768289302) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 6789140486433576091660) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 8707908128071660404772) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389090457605750796) (lf 7896107270340352737310) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 6936804533563976614036) (lf 1130537658029604902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 107762072190996) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303419248833) (lf 1108013059601662000) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 7896026205551422750854) (lf 1474612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 94905178124558540946620442) (lf 1071984265065775208) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 891795194960723990) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 1107994367903793222) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 94567664025616) (lf 11074183301) (lf 11074183301)) (node (lf 3288653861) (lf 747682759690207244) (lf 3288653861) (lf 3288653861)) (node (lf 14430036103) (lf 8560172030501967134728) (lf 14430036103) (lf 14430036103)) (node (lf 16577847527) (lf 17181638744) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 6346391615862070296604) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176664227982) (lf 2056272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707854107422429315212) (lf 7969876222341210996748) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510795824) (lf 882796791798988838) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7748434236364146507923) (lf 7527082324569524437036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 17181138992) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798001593970114710) (lf 1044916484390125588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 8707755016679445807160) (lf 3211529) (lf 3211529))) (node (node (lf 84122774184073) (lf 117660629778496) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 6789068426640514777096) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6376054815) (lf 11006509092) (lf 6376054815) (lf 6376054815)) (node (lf 3391829) (lf 1099005860212703312) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355786375) (lf 105562780467216) (lf 13355786375) (lf 13355786375)) (node (lf 3825606665) (lf 1098963530625744908) (lf 3825606665) (lf 3825606665)) (node (lf 44535120437257) (lf 1098953083654373384) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108541542600) (lf 9002758795676143108132) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 25840603766799) (lf 98966515908636) (lf 25840603766799) (lf 25840603766799)) (node (lf 62125695672337) (lf 137999715532836) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535388905489) (lf 9003074034455920082956) (lf 44535388905489) (lf 44535388905489)) (node (lf 16309182643) (lf 972878680487821360) (lf 16309182643) (lf 16309182643))) (node (node (lf 702645114753925252) (lf 117659287601196) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953558581) (lf 972885282054144068) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 1153049057888632852) (lf 123709622509769) (lf 123709622509769)) (node (lf 3424537) (lf 1153049060304551992) (lf 3424537) (lf 3424537))) (node (node (lf 237595) (lf 123158993305676) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 90169080578056) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474265) (lf 17181229094) (lf 141302345474265) (lf 141302345474265)) (node (lf 3539297) (lf 9076870059731589120088) (lf 3539297) (lf 3539297)))) (node (node (node (lf 84122371432581) (lf 1179664) (lf 84122371432581) (lf 84122371432581)) (node (lf 90671650296583557193433100) (lf 1130494775867523092) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595131529) (lf 675616913140924428) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823917) (lf 9076626836764408348708) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671480967) (lf 7527046288075924013086) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 91269867372582) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 891790796914212878) (lf 16309215443) (lf 16309215443)) (node (lf 135805122822326) (lf 1107994367903711280) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118208171548823) (lf 8855446057362144362542) (lf 118208171548823) (lf 118208171548823)) (node (lf 466969) (lf 138003205521488) (lf 466969) (lf 466969)) (node (lf 778267) (lf 747680004737122326) (lf 778267) (lf 778267)) (node (lf 3309863) (lf 8560262135479863541828) (lf 3309863) (lf 3309863))) (node (node (lf 8117414155484147122316) (lf 1130493675550572552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702576) (lf 8707601867903835865096) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 133056612319460) (lf 127555697705016) (lf 133056612319460) (lf 133056612319460)) (lf 3449251)))) (node (node (node (node (lf 4630585349) (lf 6715326490739862650896) (lf 4630585349) (lf 4630585349)) (node (lf 125356406513796) (lf 1130538755527983112) (lf 125356406513796) (lf 125356406513796)) (node (lf 125357748953220) (lf 1098953083654111240) (lf 125357748953220) (lf 125357748953220)) (node (lf 1892455) (lf 17181491270) (lf 1892455) (lf 1892455))) (node (node (lf 24740957921293) (lf 7896071238244798824472) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169870) (lf 16845668388) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 891789696731316236) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796782) (lf 828753594659766310) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 79724123619464) (lf 112160789856286) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 138001863180336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 129752305074196) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303352131776) (lf 1108016358136594480) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 48929945346069) (lf 7896107283534492270646) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548443) (lf 1130537662727225452) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 9002983967960930648086) (lf 6510321741) (lf 6510321741)) (node (lf 3293509) (lf 1153040265150922822) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 95667175669776) (lf 1543577607) (lf 1543577607)) (node (lf 3825606695) (lf 828747552983023628) (lf 3825606695) (lf 3825606695)) (node (lf 44535120453701) (lf 1153029265873731592) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781927) (lf 135255500439656) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 86871887822876) (lf 95118293049477) (lf 95118293049477)) (node (lf 62125695688749) (lf 16846225512) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040681615) (lf 8560181039900245147660) (lf 16040681615) (lf 16040681615)) (node (lf 141303419347177) (lf 9076689888258703278118) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1946361877) (lf 8855256905078282829868) (lf 1946361877) (lf 1946361877)) (node (lf 135802102669463) (lf 1130512370469748792) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 7969822183543728963604) (lf 5973401625) (lf 5973401625)) (node (lf 3244301) (lf 1044936275599687736) (lf 3244301) (lf 3244301))) (node (node (lf 119307280507017) (lf 131954281152576) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575901) (lf 1153002877594271752) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 130852890460196) (lf 1827031) (lf 1827031)) (node (lf 3424599) (lf 1099008059235991632) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11208417415) (lf 8855337954478412857360) (lf 11208417415) (lf 11208417415)) (node (lf 3154485291) (lf 140747891376140) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 8707836055084459556872) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040960235) (lf 882795691481890852) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387275) (lf 7527136358968959959068) (lf 96216999387275) (lf 96216999387275)) (node (lf 62126769446929) (lf 1130511269615927332) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 101164599672846) (lf 62128917192777) (lf 62128917192777)) (node (lf 958517) (lf 1107986671322202160) (lf 958517) (lf 958517))) (node (node (lf 810733705035423876) (lf 100067235512366) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 4362543159) (lf 1130533261996294212) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687688) (lf 10066722838) (lf 123159866687688) (lf 123159866687688)) (node (lf 3440925) (lf 7969885260326791331908) (lf 3440925) (lf 3440925))) (node (node (lf 1269907) (lf 131955757547606) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 107761266884616) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 655408) (lf 140752589668572) (lf 140752589668572)) (node (lf 3342691) (lf 1153051262549065832) (lf 3342691) (lf 3342691)))) (node (node (node (lf 684626317392527492) (lf 86871619387416) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 1130504671472320532) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 9395634188) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080994218402152620) (lf 9002893903664964468772) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1187857) (lf 7084333437505344225310) (lf 1187857) (lf 1187857)) (node (lf 93091568007182266614972436) (lf 882796796832153638) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 7852466245) (lf 1044913185855504398) (lf 7852466245) (lf 7852466245)) (node (lf 7986815065) (lf 130849266335792) (lf 7986815065) (lf 7986815065))) (node (node (lf 100615985488019) (lf 7084369478396991160372) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 138004682096720) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 972859988790083606) (lf 1810643) (lf 1810643)) (node (lf 3391797) (lf 8707908145663846449220) (lf 3391797) (lf 3391797))) (node (node (lf 10551960982613777399830) (lf 137997836484616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197728441) (lf 6789149491433807593480) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 17181376568) (lf 7852630117) (lf 7852630117)) (lf 3219847))))) (node (node (node (node (node (lf 1161938600137375748) (lf 7379382255796850196496) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 999903581552459926) (lf 1130512367248523272) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 8707610875103090622472) (lf 140750441922744) (lf 140750441922744)) (node (lf 6778560549) (lf 129755526299716) (lf 6778560549) (lf 6778560549))) (node (node (lf 900803498022609028) (lf 94568200896536) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130304812884109) (lf 1130537656821645332) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679563) (lf 118756651761676) (lf 1679563) (lf 1679563)) (node (lf 1957999) (lf 9002902910864219226148) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898505) (lf 7084369466302363254814) (lf 44531361898505) (lf 44531361898505)) (node (lf 103916265447589) (lf 972868789379727398) (lf 103916265447589) (lf 103916265447589)) (node (lf 12544308438262711205908) (lf 675621311187435540) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 7852466233) (lf 1062968266563715120) (lf 7852466233) (lf 7852466233))) (node (node (lf 118209782210711) (lf 105565196386356) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532897432) (lf 17181139024) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827019) (lf 7231952421693516349462) (lf 1827019) (lf 1827019)) (node (lf 3391803) (lf 1153055658179723332) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 6420241635954756255760) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 698140415009931276) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504451858438) (lf 7969822176946659196936) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7986798663) (lf 16375513168) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321394720907) (lf 112160387203096) (lf 86321394720907) (lf 86321394720907)) (node (lf 131404458746023) (lf 2056240) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 7231952416195958210572) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 1062940778772693030) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1543675923) (lf 1294366) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 138003205521456) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 7969732111551181389844) (lf 135804116164759) (lf 135804116164759)) (node (lf 3195139) (lf 8560172056890246201400) (lf 3195139) (lf 3195139))) (node (node (lf 48929945329673) (lf 131953610063926) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056383) (lf 76974940848136) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 8781713111068560949270) (lf 15101305037) (lf 15101305037)) (node (lf 3293511) (lf 1153055658313941062) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 7084369458605781860368) (lf 4764852231) (lf 4764852231)) (node (lf 7046750217) (lf 972862741059141644) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874311) (lf 9002902895471056437256) (lf 57729796874311) (lf 57729796874311)) (node (lf 925801) (lf 135255903092846) (lf 925801) (lf 925801))) (node (node (lf 7526974222789667537028) (lf 7895981168451274506268) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446959) (lf 16846323828) (lf 62126769446959) (lf 62126769446959)) (node (lf 122059348295822) (lf 1098955282677628940) (lf 122059348295822) (lf 122059348295822)) (node (lf 1990771) (lf 8560262118987189125158) (lf 1990771) (lf 1990771))) (node (node (lf 99516071190675) (lf 105564659515436) (lf 99516071190675) (lf 99516071190675)) (node (lf 7010591510958326464662) (lf 1071957876786708536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794713) (lf 972858889278717972) (lf 794713) (lf 794713)) (node (lf 3440913) (lf 8560262128882793775160) (lf 3440913) (lf 3440913))) (node (node (lf 119309428007049) (lf 8265105225299742343240) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559213) (lf 7305586267904576503816) (lf 12953559213) (lf 12953559213)) (node (lf 12986944728738600517712) (lf 101166210285606) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3318163) (lf 140753998102608) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1677860873) (lf 112159850332176) (lf 1677860873) (lf 1677860873)) (node (lf 15772016811) (lf 85221681266702) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 9076842994153359736840) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129722466349) (lf 1098968476816900132) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938927759) (lf 112160655638556) (lf 96217938927759) (lf 96217938927759)) (node (lf 16308936883) (lf 1130531060825522212) (lf 16308936883) (lf 16308936883)) (node (lf 12396644407632368042000) (lf 134149948997646) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023543) (lf 1062957271447273520) (lf 2023543) (lf 2023543))) (node (node (lf 47832447049751) (lf 7527172397661583638574) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 140750642962500) (lf 4362543157) (lf 4362543157)) (node (lf 123159866572952) (lf 118757322850326) (lf 123159866572952) (lf 123159866572952)) (node (lf 3440927) (lf 972885277557784644) (lf 3440927) (lf 3440927))) (node (node (lf 10478164998020038606860) (lf 1966192) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292319) (lf 129751499767816) (lf 12819292319) (lf 12819292319)) (node (lf 1594336947366314084) (lf 16375513136) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3162479)))) (node (node (node (node (lf 1138823) (lf 6641530507245635469328) (lf 1138823) (lf 1138823)) (node (lf 3557138469) (lf 1130522262853320712) (lf 3557138469) (lf 3557138469)) (node (lf 11953940561512800755716) (lf 882780298319101960) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638241445) (lf 17181474884) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 95667712540696) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674252) (lf 738675561106538518) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679437) (lf 134149814779916) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995246) (lf 8707836070477622345764) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 44533509398541) (lf 105563719991326) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702591025317) (lf 1130533259983028262) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 90169885884436) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693417238545760312) (lf 1062977062656868400) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 7896026205551489900690) (lf 123157382692916) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 1130537661385048152) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 1153022669743390742) (lf 2056403) (lf 2056403)) (node (lf 3473729) (lf 1062958370958999622) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 7895981161854204739600) (lf 10000375941) (lf 10000375941)) (node (lf 126455515504774) (lf 16845471756) (lf 126455515504774) (lf 126455515504774)) (node (lf 13490512007) (lf 1153022668803866632) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 129756868477016) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479093899) (lf 8855446045267516456984) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176664260774) (lf 16845930564) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 990904631520952460) (lf 8707691942095406694412) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722695729) (lf 7305739406784581795878) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013723795) (lf 8855220876281263800364) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 138004682096688) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 882786895388868628) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3482023) (lf 891813886658396216) (lf 3482023) (lf 3482023))) (node (node (lf 10330573028832560988180) (lf 109964048269376) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1400987) (lf 5534689829625983565832) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 101166076067876) (lf 1826911) (lf 1826911)) (node (lf 3178833) (lf 140751984590928) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9597689991) (lf 7527136352371890192400) (lf 9597689991) (lf 9597689991)) (node (lf 3825508361) (lf 1062934733606715404) (lf 3825508361) (lf 3825508361)) (node (lf 57729259986953) (lf 1044909887320621064) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110461640) (lf 747687701318516772) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7527046286980976582788) (lf 95667980976156) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 7583703085) (lf 2097403) (lf 7583703085) (lf 7583703085)) (node (lf 1071978770662473870) (lf 9002983962463372509196) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16443662515) (lf 1153049059096592422) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 8855355984270085161004) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 1130512371275055172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 729113) (lf 1153040261795479572) (lf 729113) (lf 729113)) (node (lf 3195157) (lf 8707908139066776682552) (lf 3195157) (lf 3195157))) (node (node (lf 7969822186296669536392) (lf 131954818023496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12684992669) (lf 9002686722688942260232) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457315920) (lf 118758396592166) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473761) (lf 9076843038133824847960) (lf 3473761) (lf 3473761)))) (node (node (node (lf 84122371432583) (lf 123154966773776) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416805) (lf 738675560972320788) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595147913) (lf 81373255860236) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507057873069) (lf 8560118002699601379364) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480971) (lf 131951865233436) (lf 10671480971) (lf 10671480971)) (node (lf 1089971177462849682) (lf 1130534359360454692) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 101553901350691461164236816) (lf 1062927584633159694) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 135805928259766) (lf 972886377069330480) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118207768879251) (lf 8855355985369596788782) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543129) (lf 1044943975603830854) (lf 4362543129) (lf 4362543129)) (node (lf 778323) (lf 135249997512726) (lf 778323) (lf 778323)) (node (lf 3326245) (lf 1098986069003206724) (lf 3326245) (lf 3326245))) (node (node (lf 990878240020267148) (lf 10402988040) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806208975238779568176) (lf 738665108900970504) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925351) (lf 108863999754296) (lf 1925351) (lf 1925351)) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 85771570872336) (lf 1089541) (lf 1089541)) (node (lf 98967590576260) (lf 1130534357481406472) (lf 98967590576260) (lf 98967590576260)) (node (lf 125358017413317) (lf 1044909887320358920) (lf 125358017413317) (lf 125358017413317)) (node (lf 16443547845) (lf 129755660517446) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 98966247473176) (lf 1155085) (lf 1155085)) (node (lf 26941189316623) (lf 1130533258909286422) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 7305649320498383061004) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192058031) (lf 8781695104366632828964) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10035389090457605734408) (lf 109961766567966) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 9002857885867424759972) (lf 140754334040102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 108861583835156) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248944352) (lf 140753058463792) (lf 17248944352) (lf 17248944352))) (node (node (lf 1253401) (lf 105565330604086) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 1130534363923857512) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 9002902903167637831702) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178821) (lf 140750776565830) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 7084333429808762830864) (lf 13221666949) (lf 13221666949)) (node (lf 3825524773) (lf 1130494775330652172) (lf 3825524773) (lf 3825524773)) (node (lf 15503777927) (lf 8707745983091911983112) (lf 15503777927) (lf 15503777927)) (node (lf 16040911047) (lf 129757942218856) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 6641539521041959993372) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719405) (lf 14496784472) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472097415308) (lf 8560172032700990390284) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107241) (lf 8560172046994641551398) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (node (lf 135802505339063) (lf 17181925424) (lf 135802505339063) (lf 135802505339063)) (node (lf 1777753) (lf 1062930883168043028) (lf 1777753) (lf 1777753)) (node (lf 3227913) (lf 9076689898154307928120) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462613) (lf 117660629778496) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 7305577260705321746440) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 118758262374436) (lf 15101321431) (lf 15101321431)) (node (lf 3424597) (lf 1108013059601662032) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134610055) (lf 7527172381168909221904) (lf 10134610055) (lf 10134610055)) (node (lf 7046897713) (lf 1130537656284774412) (lf 7046897713) (lf 7046897713)) (node (lf 57730333745221) (lf 1107960283043332104) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957033582792) (lf 9076545771971115532324) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9961448974183116652550) (lf 7527091322972686172188) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 4362477585) (lf 828752501791981604) (lf 4362477585) (lf 4362477585)) (node (lf 62128917192781) (lf 1153051256375050252) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056519836713138) (lf 1044936275599491120) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733705035423890) (lf 117659287601196) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825655861) (lf 1130522266879852612) (lf 3825655861) (lf 3825655861)) (node (lf 123709622509721) (lf 9003074038853966594068) (lf 123709622509721) (lf 123709622509721)) (node (lf 3490073) (lf 9076897063737167347768) (lf 3490073) (lf 3490073))) (node (node (lf 253979) (lf 131955086458956) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 91268592222216) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942040) (lf 12348489776) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162467) (lf 9076897081329353392216) (lf 3162467) (lf 3162467)))) (node (node (node (lf 110510650499205) (lf 5829873772398985314328) (lf 110510650499205) (lf 110510650499205)) (node (lf 90673421184014633310388236) (lf 85222083657748) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107668906121) (lf 7969669056758351577100) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057627309) (lf 7305793448880598712356) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745222791) (lf 8855211861385427648542) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 137999849750566) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 7969885230639977381902) (lf 14430134419) (lf 14430134419)) (node (lf 7986913385) (lf 118753162035248) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615582834823) (lf 131953073193006) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 127553751547984) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 747680006884605974) (lf 680011) (lf 680011)) (node (lf 3326247) (lf 8707836088069808390212) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 747682759421771784) (lf 1302559) (lf 1302559)) (node (lf 1441187619047669808) (lf 9002749773083725561864) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 129754720993336) (lf 1876069) (lf 1876069)) (lf 3506553)))) (node (node (node (node (lf 2483134469) (lf 7084261372214724771856) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631049348) (lf 140747891343368) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125358017388676) (lf 140746615554056) (lf 125358017388676) (lf 125358017388676)) (node (lf 7449944167) (lf 14496235600) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143965709) (lf 105563317338136) (lf 42333143965709) (lf 42333143965709)) (node (lf 96218744414351) (lf 11141341222) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947084) (lf 76971183046668) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974385) (lf 882796790993518630) (lf 1974385) (lf 1974385))) (node (node (lf 79724123619464) (lf 117658348077086) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 108862053597232) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 134150351650836) (lf 122610110881943) (lf 122610110881943)) (node (lf 141303352131776) (lf 1108019656671526960) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 31337759301641) (lf 109963377180726) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056381) (lf 1108016360619688046) (lf 2056381) (lf 2056381)) (node (lf 6510321693) (lf 9076770944255903072278) (lf 6510321693) (lf 6510321693)) (node (lf 3162439) (lf 8707908146763358076998) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 95667175669776) (lf 2617319431) (lf 2617319431)) (node (lf 3288653833) (lf 882790748511567884) (lf 3288653833) (lf 3288653833)) (node (lf 48933166964805) (lf 891787498379329544) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 17181769832) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 6420241642551826022428) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477615) (lf 15838961772) (lf 4362477615) (lf 4362477615)) (node (lf 14966907023) (lf 8707754992490189996044) (lf 14966907023) (lf 14966907023)) (node (lf 132507124990184) (lf 1044926379995037734) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3556974613) (lf 100067101294636) (lf 3556974613) (lf 3556974613)) (node (lf 100617327796375) (lf 101165472284728) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288983) (lf 9002839851673342902292) (lf 6510288983) (lf 6510288983)) (node (lf 3162383) (lf 1062950674377605176) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007063) (lf 131954281152576) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094074925) (lf 82472499068936) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 134151425392676) (lf 14967038111) (lf 14967038111)) (node (lf 3359067) (lf 140753326932048) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 109960827043856) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 10403037198) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 1153040260990173192) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726091) (lf 891802890870849572) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731956875) (lf 105563585773596) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 891802896575283236) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 107761669537806) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443654372) (lf 891820483057057840) (lf 16443654372) (lf 16443654372))) (node (node (lf 1237015) (lf 8265006131814288850990) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 1071964473856475204) (lf 3825655833) (lf 3825655833)) (node (lf 1008925627905540248) (lf 101165136543766) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3473693) (lf 8707755023276515573828) (lf 3473693) (lf 3473693))) (node (node (lf 1269899) (lf 131955757547606) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 108860778528776) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668568) (lf 14496235568) (lf 140752589668568) (lf 140752589668568)) (node (lf 3178861) (lf 9076897090125446414440) (lf 3178861) (lf 3178861)))) (node (node (node (lf 7379382255801213173892) (lf 86871619387416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125925) (lf 85222083919892) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874296258696) (lf 101164465455116) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8855504637150434525356) (lf 1153029267752779812) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9346855575561) (lf 7527055295275178770462) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593222676) (lf 1130511269750145062) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5973254165) (lf 8560262105793049591822) (lf 5973254165) (lf 5973254165)) (node (lf 7986815033) (lf 134148203872304) (lf 7986815033) (lf 7986815033))) (node (node (lf 118208171532435) (lf 100067638165556) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845495992472) (lf 134150821412944) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 1062931982679670806) (lf 1810635) (lf 1810635)) (node (lf 3424565) (lf 9076843027138708570180) (lf 3424565) (lf 3424565))) (node (node (lf 10551960982613777399822) (lf 828747552714588168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304824) (lf 7231871349203642138632) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315693637) (lf 108864805060676) (lf 7315693637) (lf 7315693637)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p31024 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121c26551378cb619aa89ac6d30ddd081e10390dca1ff18c423590fe865f0cbc1da51338952106a898c4a70946165a891c60d2245419e317846b20cd44be32d86a50c4a1a3a896c62508491f663fe87d90bcd44ae31884672253183432a51278f424312892c0130199448e233864ea2430cec118511fa13e19ea88ec0eb02451d963ad8764a2371304091511983d6056a88ac0372229445e319906aa22b11c420e51138b0e12b2888c635204a147e2f9869c8a37147c28d8596a21719f484fc5f30dbd14ce234909e8a6314c42c28532884f012c2208513084e442c0b4510f8ace10ac2b0510d8c2e4282885c7510f49109e3138513084d44260de910780a2020a882c63b069f015421c434d869a0e841a75103804e046437a51018c1619523a1c7f10e8543fe2918438a1fb0034004818a8fd700240c647518fd61d4218fc47701090c6e18f8399063543ee2de842b0a5540de0309036a1f316e42ee50f787720eec49b50f5804e01f400780c88327064c68981a71be5064e0d281ab1a35063e0c98011031d43ce87990f51b72093c6fa50f584a6096c6d750f397ca2f6c1288bd4a1e300c410b50ef87ae16cc83d50ed86ea0dc444946e5890e131a371c6e31a3637cc0cd8d668dc71b8c68981a31a091b8e0d4819d1abd054e09481528d0b1b942f686e28d03004c05790028bd71a142f586808ef31fbc3bc50eb899a131404980faa1d3186c10f4ccf81160312104c39d072e16ec104433781de0052198c33706620ed2658c3e5068d32b6094818c9957333c6558cb11959439e2f490e58bd61a72871c589098d43860ed80cf040d3346309902e999f3344667870519953346384870719a132c63818cb0a1bf04a40ac50dd811603ea37ac08b01911bc637885f10de93bf677d8efd0d423be2809c1db2026165a86dc5a7210d43661f090488feb15ec3fa50d78b7217643fac57f098917862d3841e840f170410345df8bc215ec2ef47858fea1e1286ac6e91135434e30b841ea1a30a2c1498261018d41161f49044a19f0cf429641f383b207ca866c5bb0bb141be04580c69e2b41bc78a50cb84c20052864c3e107fd431e0728122a18b18ac2124f579eae1c143818f4a9eaf3d5c3848fd6a187013421350c1805a107a85fc2e3076941ce0de90729e8f1bec37c8f46a17b00dc0aa50bb8c7217d285cc1310a3613ea85bc4750c9d42d62dc84c6a16718e4858c053045d42be027908290871b7442150ad821e323a855d0950f5d1e7e3cf87fb0e6542a659890a78dee2cca852cb810dee2e12851c25f05592a1e5a482f3150d1ede3fa87b6a14311cc84fc02d0839427671486f71c4d426e2fa87110da2165a84cc62d0ca11b3e36786de8edb1db4108509787aa0fc284ac7fb0f3d424e84990951ba208d46dc5095849a09046d550939b5a378411d8dc4a123160c2ca84aea11f013c02a84c6a11b18b4327508b8dbe42163889084a11317ec229840ea10f16e42ec50858d9a165a841c25f012203ea840d081021e0404670508198d6042464240cf82520552065c0cb0016033a7fec3e71ff941ee83d85caa0ff075c1ed816103f941f62e6907b87ea41e63e887d30f2141de0ed8206a0eb16d40eb816303f61cb628b815d8e5a1d9a0abc157001a0572204c02b080f1864187821c810f10241cb8406810b021c0048084a0e701440424729806e1062393c0070e521c9a838c7cd0eab1fd43aa4f159e0a3b5c3808f14a0df41bc76a86ff1e1941be38486fd1db941b63068416a0d70ce41185069821a3772833c521087141963058650a0c70bac1da5061806e056282fc0130319417601c8014a0b7184c2528416a0b3184c252841e8e9f1ff43a747e78ff61f9a82bc61b0072106a3cec7c70f39415636586f28edf04ac1da472b8e561dba04ac1df0129412e2d3876b890e12ba398c76b0b9a1cc43ea4763a0961d8a829c63d04614146097818aa09f04a40c543f98b520fe2826c0f90565412e40087c8a093097c159504789823842822c5c103b603e4104503583b240d2821c63f046541061e48404a07f1e6c39ec7f10e7940ce0ec9032a07b1b2c36f503b8b4e12ba3c0c7310f0140e63fe8798a06f18fc11847bb90021eea3dec75b0f951cb639687bca06b16ac819c3c903e51db63ce87c70ed940c61e3901c9fd716ac7f5477f8efe1fd43ae502f8cba19f2816c25f055d40ae317864ea05317a437746598cb21c0c3828df28cb337d43838e2c8caf195c2f48658a04f37e471887091c75409631a86ee8fdb0b6c0338bd88e5f1cbc3f65023878e0ffa810c37d1fdd407e05f81f2a03b097c147501b8df61be46f950198df21bdc7164fff87a63ffa80bc72f0e92045280ac78d0eb71ffc3ad50138262081a3bec7ff0ef9404629d84f30a0d403e2798516a01b03041098290a0170b8c804c25f07960ed2803c3cd029a07c2802c3cb051d400e0f981ef079a0562800c2231b893ffe170832a9ffb076c0b982068faf185c20e47718ff61dc23c9c7310f251c9639287d70bcd3fee0bb81d08ef720043bd4ff9825200527fbc1db04113fd63c58ff390021d8a7f8c39906913fbe1e283fe9fdb0f2c1454feb83b2030c1fcc3cf03e507c60ec81f087ef0fe41c583f68ba307542cf83bd03c9173e0eb85b307ae07f22b4c5d10ad2173a7f4c663075e165a7f3c48b0989) (ReplayFast.packedGroup 6 0x1f7474b40438086071c882885b004e2724693806f138e26aa693c1c7235226aa4e4c1c712d1216634c822e8fe30f240f8465387c6080a021ccd9008644143f88e6d10b201bc32989c78c6608bc73784c88ca7441402189ab0382194a4d5cdab084f36bc11e8dac808733648498e6d0fe24414029885910b625a48c381c1004e065c26491a70c7242cc118869906420cb41bd8d59026a010c8138db31356349c7468e93084e39e24b4cdaf1b72095c6d648599b6a13243ed918510b246ac06a91d312d2271c34c84e3139146d61f38202a357474c48a510580aa44143ee91b5038e46ac6d751d98996121c8ebc08f018d47361728134a36b01543ee9105236939be34c86568fe336d43f88e6ea37b1aec32751a980a602023f8c7f12352216c01384190dca16e42ae51b785d204d23f8d1a910b6009c6da91b10fe146a642d802723793fa62d581ee90b731e46da91cd10b6071c7378fe91b6212646da91a923161dac09088569fd301543ee87ef23a139be7378db3087a36c2737c0550fba36c42298db89a4b161c2ec485b9b6a216c8e68fe91a49216e8e68e6f1b6a46a47f4812110b546b63d9879a9cdf473488291ad038239ba8d6cdb7235a343a7f4cfe900aa1f748db8e7908a63a32692cdb523524714736812110b126ae2868423135627243d282d90ea205a469251d58b76081242cc85923a736cc6db850d1ab147368e391cca3a336ac8e7cdaf048a36e28e6c02d2316107420c91cb8c2646028e4cdb90e1236ba8e3c02d237b01548de51c580aa1f728e1c02d2363183420e51af95be2b842cb51858b8208127a3c499081d178e2f1840e9cdb3d1c8c280511cda1f748d78027236236d28c2c0511cda1f748d7802d001a36d47f481bd031a06441f391851fed39b67368f4780a246bc00687fc9cdb3d1c6da91af001a00b40138e6d236306f403a885b235333640818c7890b721643ed885b0a7236da7a3d1af001a01443fe87e1037606f4737d1a91cdd39b602891b723621fbc3fe81bb037a39b47a38e8ca36346c474184531ced46de22e84511cf546be8d78051236d15962dc8564a38314fc2a988a0a37f18dc21c51bd887217a420e51bb8c421acc21291b9a15613b28dbc083037636ba8dacdb91b6e1bf46e04e979b7211746db4e758d661aac74b4e6f9cda39d437e8e6ea367126484451b1888e10f473d51af80a2020c88481b523521f74329c4c90c5a46bc32986bb1b8546be6878db70c1a46b627f8db0a35736e437f8dc0a35336dc3848db8a34f16142c684c6a34b123400a51a39b6e11146d951a1a32a195a8cfc0a70029465638a8086a31316ec7fb51378b5207ba3f8c7f11d02111c7465027802a02ac20c501f8d76195a801d0870b72464a7ffc639045d3fa67f48e81087a39e27f4c451088a39da7a3c2451ca120062dc86e48fff0c840c747fd831a06441f387fb8b823fda3f8c45d088a3a0a3f7c63f08711f7631884388fb7421c2dc91888fa701748ca47d183b2400a3e3c7131fd1196632c90268f8b1a9489b47c38dee3d1a0f2c1d503c907e60eb81f883ff075c0ff47c18b56407a0f3c1d503cd07a60ea81e883c707540f1479586aa3ffa0fec1d703f907ee0eb81fa8ec31e543b0474b8f2a1d2a3c4c7d30fa11d5e3e987568e731e2439c44858f8e12123d3c7c70f4d1d263f787488e471ffc39143958ffe0e523d6c7ff0f591e1e40087868f0720043c147b38fe21eca39dc7fd0e75001e3fd80068bcf1f742f347bf8fb6179a2bcc7c50af11eae3e185788f0f1efc2bc47238f8215e2242c7ab09090e563c38394800f1c8c003510b8c22442a8cec5f30cf944b6023912ca33716a48665199838e0c7a862c04d2189408e1f0902287f307641fc413583ba04d236bc7110dad07b60ec81ec83df07640f741f583b207d2331c7130cc508160ed82048417076c105420383b6080a1a2c05d06891f8631d87e0a22f017488b504380c2410a8cbc3a907460d228cac18f01ce08aa149c16b0029036e06d8014851b0a341cd8292a32715fc26551918d321afa8c7c0130189463623685212209462e2bd91898afe131a899c613226546162dd8564a0170f9480542a780a642cc31c82a1054e4612184c3fd0611461e02991208eef1e243bb51858462460e19683b4a303121c259517f8c6a1bb28bec02d08e64422829c65d1fcd109e0938426868b0d14829517b8b1a14d28bcc33b22ef18f41165175890e1312340c5ab0d0145ce2918562a2e31f2c3dac7ff0f6945be0968596a2db184481e516b8c4210928b4c0f10029459e0df8562a2cb0ce481b51218c7a44828b1c65d0cf505a6093819d02d145760e0915ca1ff017c87f5161897e165a3f0c05f0a5210e2266c7fd0fc11326264858709991cfe3fd873e8fd31fc43f4513784e217fc24e9136a27b06fc89e515f838645760148082a22b183488a515b806610728acc0eb0109455e0cb8562a24718c489151558b72175a8a9c6cb0dd919fe304865d0d6e19fa2f1c5e3084945460e1914f805201fa8a6c02900f941563179054a297035c3a187a2a29318bc32851478b1a161c295514587520ab2893c6510bea099c34982b28f331e643fe804d224d450e1ef834707320ffa8a0c63308ea44a289fc58d0a5544ce019913286130c241c4513d8a4a0cf40c7513b86120c0e18183b4a273)) (q (ReplayFast.packedGroup 6 0x121c25647f98d3203ac26547818f021fe2946c48d25194a6e1138cb0a53319d433785f4a52f01d409247ff87be1ffa94ac7f30e191fde3c487f6a4eb0f3c05b81ed028a052c03790cb24e94a4e2d385d8a51f02cc947529193920d32947c0a900294a3606f8094a5170b8c18c52898e32177a943c61308391e563c186e90f294a1605d8124a50716a41fc81f1005e02b40a280148f0b1e143b352818c7208b293fc5a903e11f663ec87a0a4ef0f3c93b527d84723a9293dc22701c60ab23dcc7610f7149e63c987f8a4ef16a49245275816e07b41478289029649c2939c28924e3185410e526f878e495a936cd25096549ae2ab9086a4d3016400a52678aae10d40bc8530a48717b492152638b52498a932c67701760a3a931c71521f149862dd8ffca49f0fa4927525f8a7e15a292ec13b03c9496e18e83a9051549661d1828aa4af0f84202525587c20aca929c5a90fe149460b2832a83d30efc2d080a3028207a2927c0e723114936319822ca49700ac0415249816e07ca923c613248b0a24131867aa48717cc33d524187be3fbe1bb8feea47f00d410b523d8c1e086291dc5a9206548e62d481f288070f7c1bd8402a46f06d465652358c1e48ce015821aa38b11bc8e24ff980ae3fe2918c12b05dd343e02c8d0ea45f00c409249c980b22722916c0310435485601a9214a45716fc7fb5119805e4462914c61b007246ca913c22f201608c2835c05d20d50c4e01a861906260872435c85d085621aa912c0330831488e30d8039083d48861ef90208af313cc2bc521f84d20ed2330c66104d1487609684faa437186c01c841ca433147428c8596a42f09f41da51c9807247223ebc0370fad458625d91608e6f1ecc39b52158c1e484e186821ca423181c2074f478c0e3d1a907c2e30695483601991b0a41718342388654a41318c42339100a40f18cc3078654a40b18c4901c46b0ca9480619a8386a3ff18fc117479f8c4a010400c810d0f3e10928fec43b0ca91e7e3cf806c85030c1c14051fb879a07b28fcc04f023206f403f51f788ee00ac88447ab8f6e1eaa8fac619043947ce17183e5069547c62bd852ea3df0f2c80e51ed8c1e11bc8f5c6310ca947a60b78134a3cf01440dd8082a3cb00ac02991c8a3c3183c10d51df8c1a14ca8e9c5850bb10a061408216a37b18b48de51cf80560a328e4c6330c1e46ce118822f043a402c10d514b8c360872897c3c707fe44b61d1828ea0ab186c10d4e8b805a1062744c02b042d3a1e2de91389d0716f42954e8180aa11bc0404e6d8b8241da735c02d08ea02026dec14d1b670f342d581f0896f170c38f44b1896215fc25b4d598c7e03ac1174d298cee1afa687c2a9046718e41194cd98252036c65649c985523ffa43dc4f90da604d23ffc37b07fd010e0218cd88fd30f7c20047a5804212642f147518b961c8c3e545e389d21ec43d79039212a178a3a1c047225a0a6c8a5432185c60c52184c63d045d05a613385f481b316142c684ca808703640298043087636d43ff8421008e21ec8c38a9b153a370431384250f461e943f487510e8611dc31991171b6e08bc11891d31ab21be414a832102d236fc6e18d0f0c1607041848651054e36b435e8dbd225e36ea3a1c047087636e43a18db7038e27246d691df237521ee3ff842101b2010c6d78d2908ee36dc383870110f534a66d78db90dfe1c146e08d291b7d2b8621084c8922b17bc33d47ff81b2010c3ff8e6d1d02102c321891515be2b8423c8db3038e461c74486f71d0e3a2c26482a706160ff41c44db39cd61bfc3828e891d0e34a631e9152811b198404682688fff1ffc6948db29d03415474184771d014156236846f1d19245648a80428e871d0c6dc503f914212648ed4d29808611bc6dc47ff81b2190c3a1d1c90dfa461c6e0442787c6101206cccd91b5636d44e48d29084e010c21d87ff08ee11d46d68db11b6e011c86287a90eee18ac14b822506421e8c3a180d909fa356419390548fff36b41208db881b31ffc06c4e5d8bfe02240108271014a40fc2074d2980864784849491588da36da3fdc3e30ff51ffe0fb87ff0449109e6d58db51392010c21d8427038e070448a846f08ea36cc6db90c50f461ecc6948db0933b18b430486b70ca1245648a91b3239d245621381c71b6e24544ce8e7b048239728f1c5ab0fe134a66da8547235613b424b869f099213fc84c86091a5141566e090551b7d47862378db2a3bf170c2b05089892e42228e7cdb7038e473a8eed08923b746b42744e6da3b611b473651db9d0211a473c4915808614dc20584791b721c0c37e8dc1122a36fa8d9c4211b721bf4381887b90f613224cec04308d23a0c37e8703133a3a228d5d0c52156139a8d4c6090ca145568c59154a3471d6c2e85105873607ca43dc87b1b81409e309841e90f721ec6df4e778da245fa736c4731ced2676743887b0991245631d915290b7169c256404390b6014c0218085010624260138120914300848d9487b8d9645fa42dccd91b5624540218e6d10b6356486287a90eee18ac023887b230a2424190899c90f7228443d8167133b089414b8dac922b424c8e28db29213242448a8161133924260b28163121121ee8c2887a9d2f00b4749c60d0835349e34c84c890b7010c2b1885a939304246d649c78b0e17724d5c62f0ca9216e6da91a300aa) (ReplayFast.packedGroup 6 0xae4163883085a7209c41d82d3106d29962f7864e94ab028c4134a4f954609644f74a3d8be61a0a51ac30f0d09288e2ca858b09891d0e04481010e8525360ee81d9006a0552495c65d217523160ee81db0a46063201fc041007e00f458f8af522ca2a4242cc25b04a62c649098ad28d1f1a3c32847e58b2a162c3d3c62d0c6213123bac5ef0d051db63ba87a708511a3e35e8b34842308445514601887618043b6840e896b043c24c882c8433071c8ac4211957e4bec1ce83af051e16542c1821104321a3c13888590fca00b425a88c500ee24ac5a89301021e20b2495c271093a20b416082db12561a644a748c58b0600b40148595096a1a3c13888c5093a252c4a68a8108a229fa4a6c4ff156d23160168aac8fcb4bec10882190fca1a3a440c089020202923f2c271073a0ebc14785950b0612cc504849b021e1f9242cc39d075e0a3c97d8211043227bc347802d155a160c2ca802d096a00a40158271093a20bc5378a7f0d62253c11a8a730c722162417c02b105e01dc23b882d25fa040408789c914cd20be417802b03b2231497e89c9129a04f4440494d80ea4204416482f805600a4417862d220120be0ec88c5073a0eac18e814112691a3e4f4802d005600a4518824d149618b4347882f08ee4402417ca23147e13fc523468f94461a3c51f472ba3b6103a10cca2b0b2a160c2598219021609c4032839d075e0a3c39587e5824a20b2395c49b04b22dda10cc24b043118060ec814111890866300806525fe4bec1ce83af051e07740ef905d006a183c12a872b043208fc57e8a730a062c4a395c23f15f1180612a82110c5a042c138839d075e0a3c1d289c9045e1cac30786010be6449a3e3c49d1cb91cae4e48065073a0ebc14785950b0612cc08f8db5093620b2300c9c90c5a07740ef905d0c1e42ec3008a65167212748fe8e5c8c030eac2c891210fc908461ce83af051e16542c583a50b060eac2c887c70c020abc108824b04b209544a6872b15da2e544178b46929b0eac2c88a31149628f4417c60f0c664484417472b8b06165497d858b0b221f1c1d783a50c020abc108824b04b2095439584b505660e74147810b260209c4075882c918f1f8c3ce840e905f17d43f2c2190dad1cae1d58591007200dc5188ae515ae29bc319860d224228d42fa86d72202482421d8adf0f3e36d2108c3af074a180415785830b1616542c887c725f60eac108872b08164c141268249142227fc319860d224217d436b920909891cae10889e904e20e741d7828f074a180415985950b0612d4501849d01d64c1c4164211875e0e9430082b301d64bec0158a4f0b06165401684b5073a0ebc14783a50c020abc56181d90b1616441089305147e09341248b591672461c88b919916c62a4c5aa852f0a1e231c4a6809f105d08461d783a50c024bec0158a4f0b06165401684b500520abc14a8017073a0a3c1088a31093a20b40878db484231a94124930104211a3e2818a54842317fc32d81d9118a19ac3ef87e50fce1cac34782110c3a188c0a0823114f60cec544530793d2043c5045305a60a00e401689f2a60b280c0158adaa5f304440858a42951f0ce487e4a3583ba076c0cb81a503322b5c54783390315180651a8a9b0c0228d497f824b049a08bc3198a10960716cc96c46019456160c2ca92fb005a12d41ce83af051e28d45618a4f005a1a943008adb093a24ac4a7829925f22b42300c02d049a08d4300849d16b22ba457e4601846a180401486a50cb6005c0ec892b118a19ac4a782c10fca20b4395807525f20844440813b14e528d651a8ac295d318cc1174a358b0616540ef81dd20ba12d497d802b002e0e741d7828f15d227a411f8a35045e18cc12c8a4a95d31a941388ae9093a17fc3e2892b129e1f8c14c879d081e4be44fb845516054be611786330d7d2ba6501823f15fa08bc319825916b1293e57492f9149d2ba6136827115d14c0e1eb83f2a6034c0424d8497147d4c06521849d16a14bfe97f8235049627da97fcad1047e27ca97ed2fd049a090456852fd95ca08d458552fb83ba077c00a52f984de28c297bc16303f548a631f8061245108661878218a5eb028c0f3466d8cda19cc2fa52f38b3e4972978c17f030a0052977c5670a614bb613282b2822f0b340338116a5d70f9c2df818720ed4ba62d889b682e70f9c0b98202a5cf16fc0ba8204a5cb16fc0ba9076a5c70f9c0c18202a5c3167c96b52df8b3e4b5c3de85ca8e9715a408a874b0fa94b762188478a5b702fc0fa52d983fe09ee3b185ca84ef09ec1c78276a2f716f48bd84cea5af0f0c04e81e6a5ab16cc48852d3887a115461152d181ca10d426452cf8bd217bc966c6830d7d4b2e279853d0a0d0fc63c683f08aef0e6c964427987760ae413c449180b614d215ac57709221412158c2b507460ac2959c3cd25654b260758699056509e612e8278843f183c10f52c78b52401a962c0b903dd4b0e38a85dea58313dc09a52bf886a1b9295ec02901014aee02c822aa57340dc26452b78fc21fbc1a447818f021c3a17fc3bf041e0dac17f52b5891a0252959c14d03d94ac630a821aa55f0f84810451f8be2147a956c5a9210d4aae1138384a5531b4427d52318da648c2194c38d06514a9e30a8218a54b16a487c52a38c6a1a722e3c59b0a8e171a950c0b920694a7e2a38506a53b))) (q (q (ReplayFast.packedGroup 6 0x4152572c4751d2d1fbe03087ee95bf00e48744adb87c64b9256bc59d09ae1732569c5a525e92b462cf83c10aa6172c3de92f29587415c8998288956f168c96b4a118b4a2842556cef7034235ea54dd1cb095d2a661e79282952b013c1584a93816e4aca548c5b10b3e172a547c37307ed061e0c391b49513169c2eb472d8e5a07f2541c3a315030e5c145435986b20fda53fc5b502c607f253bc5410ad129be2e08a6981d23fda533c539201d297615782b3011649a2435c86b0995296602d90dc949700dc9434a438b5607ca51fd21b096128e639881fe9423027c0f3486ba1ba016c26244a5894212942cb4859805e07ac892911890831854141821a905f00dc20f480580a204a40da8190900707740ef82108f53184488f403fa07200fa3d3c05703291d060278a3e8e7320bc5b4844116a11c9e35b869c8d1f1af488546218c42201409e880e8c43050409f8802842300c400a40898c2600cc254841e807f17ec2074019957e1a3c52e821114b227ec04d80610d1e297452c89fb0136084402c8a5d0b2a162c267865d0d1e0eac2c882110c721e9c835803f04b2092c5b78a69152a2b9402081050c2a27ec04d8a4b0012006404490bb043a0c341878a830dae049c8bc829501ae1c9c3a0403f8d1e1e9c4358a91163e2ca401f82530c422b4c212861513f61ea404d80a514721ce4004801900da21640cc8a768f4f1e9c12d825916311e9e5378b288d1f16542c587a714221a3c4fd809b0012478430488410ca2195433b9223085e11ea508c6090b2a162c4ce865508d613124fdc03114851a3e42089f70c661a3c39d8a1e8d1f21044fb868f0c662bcc39dc6090e751a3e319860904961a3a4fbd2ff15ea2b4c11c89fa93e727dc4f98a1094bf29644f74a5d908227ba52cca9b04a62aea4fbc9f7161608e457249f7848e094c56849f393ee08ec4f94a538c26105a471c8e316ed293e0bd81cc948f06d403e4a438c2a0a1410d4a3f8232026a518c02725f5238e4718b6e9457182490248419082289e00480270135210697d85950b16423a414c82901462102511c3af073a07640ef80c7019600c41454a1b804e0202506c1dd03be018400a4a0988ce46f2501c59503b2160c0ef80cb018a00cc25649ff81a2131a4f6c03702b527ae02e8339045527a60868a2a93133fd41f9486b9652113c58f486380c247fa33fc7790f1d180622391ba896b2a8c55d8241153d08461088af504b22c2a108c23f048e2ca2052c09b154628ac080810b14be013c4f7409b84220294300809b133a2dda04dc09b0cfe180455184b504ae2cfc890840917061bdc5bf44b58c0212d4551482f888e114c5a647e5a3b62282300caa30c02026c0ee81df002a00ac1268a9a8c0308442ca8583013627a425780a5133a2a8c51583af03ba0e740ef8b590932008400a802b00520a245728a8304da181c300882f129611445c440a590d6026c55181dd03be02945bb8015005612d61268db4814b026c0ee81df014a2a8c04d867f10d61f942ca858313d212bc1d7839d074a0a2451191ff0566262443180eb0969218e5ac824d15b51f964f587e510c527ae01592fa8fcb27a43f289eb08a6292c1368ae493d727a43f281dd03be005400b8989021e09b424c8ae51cea47724c4ca31049a292a435c595013619fc108858b0c1218cc43584c490c7290c1368db48fcb218c51f40058932001239dc6bd0ca119fe04d8aa304221cec33f8a2325fa18243f2886b88de195233fc67f15461cec4c4886b0b2a162c2c18591098246bc1268b6e8cff026c33f89e983ba077c01680148cff2a8c1d7839d0e760a2410885950b16160c25792fd0cfe132a4c4c4210e762a8c511886b25f9238e21e8b5890d708441ce83af0e760a2404d86090fca19fc35b90b72121218e1368ada8e77077c0ee809b014b00ac00a4005887a008427487a50f62001439d80a48e6f182435b908c81372a8c5278737013608442ca858b133a131209cc6ab09d1026e2ca81dd03b2160c0ef81db149628445bb8b6f00324be4224804110c621ac1368ae520ba12bc23e88e30136005401a8a8302721cd4036823f04aa065c0cc8b0b14ce2d0a09cc1390e4d21ae5258a1116ee2dbc43184490b2a07740ec858303be092c572905d095e11f4471894b002a00d41098a8302822622431c1dd03be12645ac905d04962b9239bca4f157608444ce82110c12077c0ee89eb002a005c31f8aa30b2a0ebc2c583a50b06164489584af13fe45948ff920522420acc29787dd1ab2218c97c87370ca21af45c3473788761cdc5af8b5516c62a4c355850f10d61af45b347378e6e291c24c88688e6f10ec4f48a59173e2a6424c86ab007a0684274873700d927a621d88690932294c51386ab0a1e21ac35e8a5c90c7162c2c8852f0b2a160c25789e91412280c4f69307141a286c24c850f10c527fe551821113fe29fc35e8255169529fe4f5863f235208424ffc2110c1227ac31f89ff0ca129ce1d283ab20ce43fc1a549ff8d7a287a4f5ca7313ee29ec1088609154607740ef823d25fe27fc82e9215240a280c4f584ff141929ce1088a7b0c122a8c0ee81df047e095497f8af920ba48549028afd14e613fc5834a7b949e2a8c508823f161529be12a8b4294cf2a3c54a48518c66194241dc39d074a0ffa169c2d3106220ac15e88509063) (ReplayFast.packedGroup 6 0x4cc69f1933101914f8e007800901914f86325842d08f94f7e9e4802b0629009621d8024a7bb182c36f85f10ca14f6e38d8dfca7b30f1486453d78d3244e29eac5bf085603e437253d38c1e182c18d53d188564c8e2de9322a5734ae415853cf84ca4ad29e1d16927854f3627b818aa7973b6472d827319354f2618a93af043519f62f7867c8307060c0be8014a78f4e3402e82aca78b0ea415953c385624bb4113801497131c445c453c1805e00c418d538da71a0aca9dfc63904614ef65f28bd704762f52330c57f091a4152048c0910cc1276e37489da84f309e49db525d8b560f3492e53bb8d9640a436f52518dd249429dcc4f70b2d4ede1dd83f4a76b1d9c9d9c755035d423e1e681d90b5636f43e08681211d4ec618c93af2115423e8478b4aa45b4ebc9168314a75f0c5430c831896c70b8c5b153ad9fe62cfa9bac5b50a7a4dd29d5c3170c2a447a9d4c02902a94e9e02b818aa74b0dd403381b2a747013c03e53a18066333a9cfd0dd0012333a9cec49700494e6e1f18ff6a73318ec37753978b823ff228bc6e909e614ec0b38516a72718f43774ced87c64082111c22319d93a961288ea4a43f164c049848b243d4ce699c8bdb1b8e091c6fa5015a02a0fca396c5b50e5949f62d193929cc74374004906e9c9f05c48c24bef97de398c93e8c1697df2fbc12382531c9d4e562d183bd272704f40f2539197b604446f8538f809e014c156538d8d3608c4156529b82ee4a6a9b5d25908012fee1e5830126d52fbe5f7823b17f54e2e09e92caa713107c911803305114ca61e5821326514e1e1e5821326654cde31793370ddd4e162c39383815a02529c0c25504b208fc758537f847a2ffa9b6d36d0ecd4df619b9184a6f710b426446638cc617d29bcc487269d4dde38b8086a6eb13cc3964bf998d209345fc53738b022d2a1afc06706be30929b8c6990e2d302e6058c1f048231a29b7c2e3068d4db63aa81b0a6d709fc1da53698b824d9e83b80571fed4d961e58151017a07b29b1c07d26b200a40f653619b8a2f649afc2391b5941a65ec906918f94d760ed820704054d6e35e9092a6b3009c03e535784b6280412b8a1284b727f458d825b16553b763748edca6ab01440c5535396362bdc12189fca6a3420c86e828ea69f10ac9a6c5bd09894d2e1d48288a69304446705347804e01fa9a2c6df063919fe2de867ea67f013c99f807ca68718bc3775341809e020499fc00b01f54cf627d8596a6774cec12782431b554cee5eb823717a94ce699c824504862f9299ccdd104b62f5a99bc5ed0ca14c4e2e0907726263fda6d0cf4d1b42067c62f533580a20642999c027051133b61b08ceca66300340c8532f80a60c22996c2b3055a18e4995c05304613c267848f050d423c1a119c053046529963048a650cf5413612f904ca0130fa48044b438cea2d0a826c3e920994ca605e8288a01f14f4807531fa5024c7a993d1792502410c11592bb264b01748bd40c3818646d2991d1a70a594c868bb904304560174298531fa0864aec264531d87a60d6c1f9531b8e3637aa98cc71b159d4c5e3c583f6a09b1a64826531582ea0732989c16b066d4c4633b828c84cf099c331467fa11a14b213cc67f04f14c3e215847aa61b4774508530ba25612c2984c3bd14214c1e027805703954c160df9076a6031c846f552ff8856132297bc5c10d324bda97ec75b05a24be63c683f4a5ef03e489c52f5845240b296dc49d1e454a7e2cc9006a5071c4c13183b4852705c41495017809e02023b4d0170ed10cde07a8336a4eb0f740ff516981ee45a2934c1dd05ca4022893c0f3224d49760a892da99db33b495d8e9ca49303541ee8b66a46f1de43af5211842641ba904d0dd00121bd28ffc6df063147f60a481510029477680a83f4a3973fd41fa498987ae0dcc4c48a7ea383186436f51bd9fea07fa8ddc46d098d46d62d59180a35f0ea41cd8316a24f03b400a5125828e005288fc3170632442e01a821a8eaf1d5c3c846638916198a874c2e5002942de80482e70be92a560298a94a123121c435508f82920052846c58d0989280e1578e970565160e2c18595140612ca82ac1f11cea07ca0b4c16907693d5e01891e09e9300c46674f4780b2448274bc059046139d601780c89cbb0f346acc1f303e200bc37a4b9fa02a0fda5cad08118fa37740818cda97130b9c1da41f982ce07e2379c5ed0bd21bca148c29106392dbe1e58b6e8fcf0854146468d8fce1a321f7cff507dd2e0e009819096ff014c1154b77812209a25b7c28b16d30c041da4b678b6a07fa5b1c3e707692d7e1b983f296b30dc41fb4b5582ce16d40fe4b5195da086c015848085230ea41484b4d8d221a542fa4b4b879a07c25a3c5bd09952d0e1e5821504be0a2a08bc0a1022d1a5e21585308d271a4c34b85f48f4b2a4c93a4601887a1e922b6c1090c010ad62b682b49537166c94f468180161a02533c487153528262d88a6691c718345044831858a20c239cc73911c52cfe2da92f68f8f04043e34b39878249723cfc4490f3d2cd60308d58803f007c7a34b1f8aa24702569c3c315a52c662dc9138962716e45444b0b8b4e4602012c0252421231602f88c4960f014491b4afd879e492257cc60f04390a06018828095eb0f8c8c44af39eae1bdc37f86fd1e911f060ec87c0905f185c4174aed8072)) (q (ReplayFast.packedGroup 6 0xf2c07a83e32196521aa70c83f28f62092a6dc3dd12b90d7e43f891d121a13641af506b84ce41ac66794dca9b34f240e482e5032941ae13394b10fea170c1e6906b08fe07cc80386f526f21582835c3cd04ce52c43fa85c30c9647840f990070dea121c9a785610a8e4cf49208e971b8d099ea5885c30012099c1e5821329b211f423f8033082a00dc14483a90746420c18e83150b821314982858d0ac21afc8b686df0a6a17c48359092a9b3099c10983cb00121af4325828d051603041d783b1244e21d44ec92cd89b20a7e6da8dcd04722f82133c5c32962099c23e847f0826105401b8039267a4b342f9848b0dbe4d3c18d837d0ac1099e2e194b100121af4325864d29b6099c2fa871b078a0f84a6c8471006600e404d8b89053e151c6e354d98b8652c4325864d29b61c6c1f094d908f640842b0934f090e537e06594dda0d221d2a6dd4b703b617042628fe70bea0b9c38d83c507c6487aa6cc7f502a22d2aa66c3cd02a200cc0f654b1a99a4cf41e2837d29621af43ff9037267152c6215805b0d7e11ac1be83c503a61ffca4c94b0a0d3524c83454d79cc23a8c11c8c1497fb4e04a6b824104ae2ff2a6bd381180a08f461454d582aa4f22601c2e51805534ea1185f4947b17b451e533d8b861c6a395c4970bfe1caa601c3ad05ce4cf25f9d4d3180608d45f954d3849608fc72854d18a8e51d2a67c5ab095953362e1910f0b86151c38d9241206e51d29d6c5b31606172c1ed87c913464eb444d54cb974e4c0aa64c15f2939531e1ee949ca98b0f4c83d48b5813e22d2a61d3e70199530605a80149b8b37846e282451bad47a630a92328eeb0b948f4427b8bd21dd20fdc5b304f607eaa5fcde117b2091c6e254bda7ca04140848be0a977167c2ce88e6a9732064165947ca96f002c00480faa96b217c4e2c4d9138952ce1e58318a6774cec5ed8daf0496375aa58c1d303a2051c0ca52dba5b63cfaa57c02f224952b63ad8ad2a9573e2c7d4844f1899496e1e5925aa27f44fc26254a9857e2d62a53c3a1072e0c72a52c2e50639528e014831c9b8f377c6e782351b6d241e1b8890698d7371c11f8bda91ff378c6ee8dd9092e23fa5d3c3bd07762322083cc6b020e321407f8be0820f040c0838ba6a9430154a4fc02b010133863b181fc98d73384635810d17594f9666d93e51bb952762d9827b03f922ee050809d11752da60159016860f0c1c5b4549b8b62172aa4cc14f028e0cdaa4bc6170dbd0a461e58033006e0a42a4ace211be21c147135493a92632140858be0a927043c0888ba6a6174c2c35f53179fe64c5aa48c4390be213eaa47c2e5028e04d23eccde31b8a379c6f28ddb0c4a431432d85fd0fb1523630789aaa917015c02c936e906f027c4614827904e20daa44c4df1389521e87483b4a8d7074c0e485230ab920dea358929059a20daa42d3e727821b3c308860b0d7d209e16b8826a90717c42f486de921719dc06148fd8c9a107a40dc81b05ae23f240dc81b057e207a47ec2c111f9088e40d8223103923fe47f82231215290e05c8a42a90332841398e60a8ff16cc1eb8a38a8fb23cc166881e96ef0f340ec85f316ee2e22a3dc3dd1605241e1b08906a8f3137c26c8966a8ef02dc09254759b9e2f8c11f8ddea8e715f409a534584364d1296cc5b307ae4b62267c58d099d51c618c86cb23fd51be6be8c15033234ca413c2bf0596209a556caad182551b61dd8832a3ff4ebc8ff484786c6211a5c1c00f170551ae16082b7105551a62be86d6a8cf03a49735465802200240ad546387ce29ba938c28f006a49c2a30c385010d4a9e57692a721e212c2872d0990c5a43923bfc6dd0efd517e0b193b514fd29a62e083e314d15176878923f03d9516e1da832d055951660b1936ca8af0d8c0d846e18c321b823d3d44b0f4d5156a2593a6a8a71ab47815451817a513e0a581eca88f0d04a23544d805601f2a25c013002203eaa24c4c108f1511e09786d305dd0cae1ed832aa88b08ac5bf805d039150de2d5814b286d510e0bc804f03a151061238eaaa87f01748284e6d87c639b2a1ec23b189d50ee1078daca87331fc8788dae85f70ee417d5437817e07ba031c43500c550d601986f49c9f0cdc7278014a86718ec84d46eb8dd614d21dfc13f25950e5612e83bf072950c61e48426a05f40bc32e940ca85f04c42cb542d8c2a19ea3bfc3c10efe4fc2385c6e90a761c2aa15c6851bcd50a636a84f705dd509e1aa93eea32715ec8c9542587ca40b2a11c4f90dad332663f8df1021e375a5d5ccc9021e04445d554219e063326664810b18b1507e6f58ceb99d60424715541d9bd62fb40888e2aa83737ac675810517d95066009800d018d505e00980c6a82b1c5c9375413885611fa986c3bd261950461b2901516711dfe0a0877ea81f009c063540d8bd21a72a05c2e9069550261f19407878e1012a02c6310be9500e1cc834aa23300bc8c79118a7674ecc3ae42a386ce0fca048c2a30121500630a93f6a7ff089c15653fd84be40749fdc28b27f300c457c53f7805608729fac60f05194fce3198e96a7e30f042d1814103c94fbe1e983f296ab0f6c5aa53ed8eb607923c2c03922950cae0b385b506561e140fe53eb8c161b82200c3e108011dfe3bf82faa7d30034008807ca3eb00c48fa53e7806200bc18a451b8a36377a9f2c10717b1) (ReplayFast.packedGroup 6 0x4a0499c534987ae29fa88fd11f045a02442e1910f0991447e2e194d50b861c6c88f809127b213244319338a68b1fbc264527581aa49d288fc22d0122170ca6990ff08d64d249a281c9029e051c88f855ca693170ca6a9345845a0244a69846b234b170c2b3511f968e10d48d2422da68a4cf492093d926921aec34a822d223d53862c485930995447e2a3911ea9ab0df438d54d38d7613228d7c5bd0a59161641791ae899f161426754cf80be10e2a66c00f00120312670cce10b9952f631f85f49b8f184c911841f213e371aa5ac5b30eb21d6c7f987cb03fe04242e654b18066106aa42d3e303e54d262a393489147154c2a888a2a7cb2d1c21c5349812213249a2933d078a0ffc1af94748cc70ea41738662868b0d142954bada7ca52f49a48baca68b4d1434c933d06ee4a04a6853cd84a608e475f53458122132499e8377206e5342985c29108314846a428c33296a316a870c5e90871409e1e181e48cc31984263485f8b8202442e1885e9e9315a45f7d07907ed217e7fb83e30e351b1e009800d0191088e24e8c848123024411186910d2a1a6435d86b9267a1b1c72e4807825a0552363cbef0796130c26085c306fa0fec1bb8d0f1e92512ca5b945502aa1b1c813856710be4c2c4038215096a41a42fa827d1711409e2e1847f01ea158438884f50a6a4eec43a925b096a41a413e83068d8f52dc3634f4986ee41dc813909297df2fbc72ec9c926712fbe0ec83fb06ee5334687909286070f2c1459211051d024604882230d764cf49208d0f267103d623e84110be9024607a822301221a4434a84c1097a1a6435d86b9267a0f141be83fb06ee343c1818583171217d472e939f17de12c272ec5c3299e2bb42088bfd8ace4d12181d20920d20c0c8498bfd12d7488c23e430383b239740f68581060503d607a80ef03b6088c04884c1097a1aec35c85c3267a0f141be83fb06ee2e24687896b279a43842b38f49268b4c2c88f50e188fa104c20890e121d24d129e6d4cf17df2bb4849496b8b86424c911830708fa159c2a394d484cf2fbc1838b2b13fa091c57b425b84ce096a472c8e512d651ec48b53578b12164c26248e58b3e2392985cb1f279a424a403c5510aa6201a813c215204d4a0e22d8f66a04f0f2c07781db04260c0418792f1066e4a0c37894d296c7076c5b14267a6ae095412c8b448447088c1e58267267a52c498594f501ee409a985cd290cee121c2e080ef01ea0f8c83b84c529e2030498550279a5219dc24394b726a2409c02d87f4a99b0f2c180830d169607b42c09216a9634cf413394b129ea015c02d94cd0a6e19fc58f837d03a15336a5894f500b61fd4133805901ee088c99e83cb0b8653cc1ff83a3074a53e435e94e129da398ca668288a9c3170ca7054f9a9e6170c8978e63200e53862b394e0a9e7170c1be94f2a9eb088c99e924104ce170ca7a902307c240b41be90370ace4f3458f885ea9ef47f40f854f58446420c99e92410796099c2e1935121ba1af495d809b0512151ca66d33906fa0fec5fd8567141e533459354b1a67a490413380f907c6408495d94b0a9e7159ca3a54f1a5e21f72a70d4dd189a3cec12a8ef6a9bb2714a6e54b9877a079aa42d4851eea110c7cc54b588823102a42c44f08b63d7245cd2df117151f6a3e82d729714f0630a86829e93486ca678f490961447e5f18e2d048e373a85bd3c10de923363818de08eeb13dc3ba48c3919a230c16288be919b0b4415d88cc97fb151c40b8869106a2b4c3ad87cb0ad21344a5a49c589be2712111d0b704ce170c38d83c506fa53b4810822307420f84a70911f17f9088e2cd837d078a03448109241290a0f441f183e120d2151c5818222a9df4aec184920ea23f016488f54ed86fa401c0a6946b0fe942368468534a9d709bc1368cc4a9d313e48ff511f845e17c488f54e7a0ae105c3948617063553565938a0f04b22e2a88fc059045e4aec2f482e30dbe447a85bd0b70b86539c38d83c507fe0e841f183e1296e512ca6a54e58e360f14a7254e7a16e170c13383cd29ce497424385ab204e07cc35f89fb0e3649041ff83e12576424aa73c3cd29cb1c6c1ff83a129c21afc84f93aaa9c7294c35f5485a90a333a84fc611213e1a0aa70d4e10caa447c2f886dea9c3182c3078316a9bb21842688868a79b16f402c8f47264e14ac29880f92799533611f82591d8d42de85b85bd0b86099c2b394cd098a16342958f4729a152c62e194b0a99b4cf41bb90370b86099ca58c56729a14b36a668418a16f099c58f90b710bf170c2b38e1f1bbe2f8c70981110892217a85bcb1f0b86159c02d87dd0fde41ae6ef8dcf048238b2813c6bd236212b26e3c0370635367e3748d9e92e304f40d747d9906a20fc15c885486bf0f7c1f09042852300e41484267a962099c835835f08fa1afc694902686bf4cf483583cb04ce52c43fa86bd0c960d7c9208e970fb20e8c147808b018e121c256847129a11f662e192411d2e0f2c3fa83ff20421b1c24384b3098a4d3c2c4858b0ac2151c5b7827d1b8d1b1e83794dc86bf193432586bd267a41ac13394b10fea10ec06885c303b2030c803841f0b3611ec29b85610b7a4d3c7f38593091a2d2c920814929c61b1c1e883fb16060d7c41246c7a4823a5c2cd83cb01a20ffc85b85f506220c3436387d929c24b341608970a9c7)))) (q (q (q (ReplayFast.packedGroup 6 0x2c125b0c02b08760eb42c7801516c22db621d802b01021ddc1d8839f16ae2bb482b92650cae2db4a4f8b6b08962de2a4fc45d088a2dc25b6cb6d1716111c5ba4b5796ae527c5b6843d16e9527e228843f16d52d5e5a78b53088a2d5aa3ac3b1073e085c10e8615051d2d86884915f02691dde21d877716c25414a84802b00aa020ca4f94af038e4634a3a549f96c2527ca82510da21a5402a84d4fd293e2d6aa79d4fd0c3652f4a68cb0d16cb08fc5954b6196c253f43bb94d116b52d863bb843b08c6486c3888b57167653cc5b24b3b8dfe1bdc59d86e116c11a8632d86a10cd554163bb94d1140953fe37b8a188eef1c4c38887770bea10dc3bb94ff08a6115c22d843b2a0a282aa83c9f9048227f2a82c3b1075a163c01594a104362dd4884915f026a0054a81d28f251954068af81c706311ddea7f845308b6102c21d8619141652bc5c0802b00aa020c0e387051681179e36483270bce1ddc11254ff957a53f63079404a97b1c4c38894bc8cd3133433451c18e224702a7dc71129f318f437654f78e2253ca9ccc711273153d63598a0aa9e718ec29086ec8dc31c4418786e0a9e311545b554e58a4a1bb2a02c7130e225012a6dc7130b260ecc2c4858116ca50cc5a754d98e0a2e02a6bc7110dbd535624e840ea9a310ec90d54cf853225729a1c711268552bea578b5708a62dd2a61c52d0de152be22b845d16a5527e30d8532a8ef2e1437f8b40a8eb2d9437f8b3aa8d7176438d54238e261c4430d85f4993309bc64c487180a6527a433c8710cce219a9f2c3c903d94f3e21e84970bfe1094000840ea7934ef412982471b554ec683c93eea75b04f49d9927ca757169c87c507d87ae16cc83e537386ba4fba9b5c5bb07c641da8fac3890695353e18791f4977b353c62f81a91779353e0d581a51a9d430e31590c2918f127401088c70f8947766da8f411a770be469d4865a3ba17423f0c39707321f843f7834690bb4dac42e84d110c94dae26f84d913854cf6a3292bc9437533450d52f384aa093c732485789ba138c42b52b7878e4daa90fc5530ad148462cd85b1259645c42e451a582c20f6ca4e472f878e1ffa35ac6b50e5e1f3a89fc3b90545447e2d8853f0b95422e02c8ae899b34f94264408d811a4cf228bc5b50a2d15b6023856c8d0307643404bfd877a53620fcc3db03f12dde1e092f28bc703c49e742ed85da508a134c3af003219941ce828e845b10f42f141fb80ae3362048c05f256d023613481fb045a0244950924107f604940919477014e02c407580e525762ddc35d808d0982422c5fe847d21a639725fed08b0b862ff2845c1d9061a4dcc1834b77824a51dc05380b10246039484580eb16ee1afc7ab911f0c9a1b7c72e511fa11a1fd431891011cb942361e694f6a11727ec84f8e5d879a47f4874831c8cc70ef490f4269a67a151c13445ef849a08d475f4269812207ec0928269017652ec1bb812301d6034453485ef124d09a62a3826889872fcca6b4269812207ec1bb812301d64aec09284c31eae27dc35e86bb01be0394068809707f629a41e2822d28ea397413491a50c9a198c9a745ef96060f741ed895c84d317bc318908d04d24d5c87e94869cbb447c2cd87cb275a1d6c47d91251179130e0fd83770122048c07592bb01be039409283fb078a130c35f808d21260c04576803125f60ed406685812539130e4fd9092895703a409141fb812212aca3b85c30e36151c255809128d6130c05d94bb248203ac0688a69045a22cc49381fb16060584a6d44ab89561aec0488e5d0245371e29194ce963f16f489f48e5a6fe033225fc3d507a62572255d33d01220f14a3580e501be4ec4332801911ca12ec25f812507fe0e849f393c92756184458f84ab21152c7e8fe94c291cb4ec435e809128d603ac0688a691b8e08b42e1847f024a44cca7292a1090e13142de8b1f24222392619cc3308a6316a9d8c0910d7e51ac07280eb1b8e2ba4a6847d7862e1f5c18a537f802605526e3d37f0d7a08b42e1910f0ace158423e934f090e371a9bfc5c30e3608b42e1910f078a0244a3580df01ca08b42e187f509860ffc1d093e70ace4dfca7b80cca24b0f0c0f344c3824a02421d2c397069508b62e194d528d608b426184bd0122037c07286b90b86449438d83cb1526408489783a1074a02ec2d694af27614496a35809101be03942e1871b078a408409283a127ce449491654d98786251aa35c12301214ebe0078009019908b62e1822d0e35487e80a81e68eeb051c3ba46638cc6487a846c5bd0c6218bc846422d81220df409281230116039411694af03a508b61e28091024a0df41ff83a127ce048c07283a30116490453485c3045a121c93293af0b7a156426294af28d54ebea5794d8a6ff121c35f847108d61fd4256511f90be3a7e2cd85ca845b0f14048812506fa0ffc1d093e7045a053454993c8845b14dc1e28091024a0df41ff83a127ce048c07283d10116490453492af297608b406648ff91fe3ab411f8c2091ff09549bf4243981e3a7c1218ed0845b4f9c068808b295e4ebc8ff8315083e17c41428e970459217e2d985b1124108b658188ff18d6095411e8bd68123447c116853710be02442e18bad0e3649042cd94ed104a172c3e48ff3101241fc426547b81aa51eaa76c5b31049447e2e1871b223e1a6435d924106fa) (ReplayFast.packedGroup 6 0x123c58487e388e2415a300c421295e284a2f2d5070c86000c1338784845b0084088810d165a27ec51d40218006508c30d85930b1208b401085e5142627f430c84c50c72180230cc9fd142652f430045e580062bb433283b1073e0a3c30c85e50006508c3c280390b2616241d6858f098e1a6c0278119011603ec03e905d29321a8614981348c33000c576866507620e7c14793570bcb000c5768469294202ec82b44cda9fa52ba1d9c5890b0251aa15bcb2f047e2c42116c22d00ca000ca1182b729e652bc23f80d6856f035c321822d00ca000ca11842d08fd08b60019423045a18e406b84710f0a099c0019423045a18e406b847129a1099e03283b107660e9c12d825904cd08b600180d708ca4d5a06bd21b0007179415b94bd0bee08b4a7e800301ae1ddc2668b5b1656007424b840f02221ac48ed44cd8bca0adca5e8619206e53f4001806504b22cc412d833b214d0ade00185e529fa5344123825915ed091611f8b0c845b08b42f294fd00062cac59682470c2a52f457b422d8bca53f40018b610e22096411f8b93161a50b4116863f2531000e00180218c1e53f49ab87130e220082001c0031562091415b84cd142a1854a5e95068c0309044fc44cd800613343008b610e22470435087030dfa2e745d0942d045a18ec94c46a18e26164c1d985890b022e345c786150dee50cc5c846018056035c5b08777074e0eb4236918d0e7e1804884903709322a344cd8aa1064e2b2a300cac113f628ba15bc24501ae2d843bb871307621c441d38b9316b6284c4fd8615149a52f42fa8b2b09322c3431b810f172e0abc14c8967107211b4218807b171625b429e888a848b0adc3008abd155e00ac1d383ad048a40dc350873f80aa11b48c680832212071c1a546a1848a1a84a5e8619158d1a8627e8ab8848b00ac38987110d4218dc2fa8619048a2c5439f870316111cfe58a805508da457c2818a74848b0154120824516622c6c3818b2708da1b860e380828d432c441208b2e8c030adc38987111426285c31b85f50c3228642fcc6f70e062874a7b8a0e856f0adc4fe80d7056e281424b8a130d461a1c3328b6107620e9c30086bf12de253c157825b00b6448437094ff14390ade06b86a30d0e19945b08777073e160401580550e7e17e435086bf0fc6125c46389c308da253c3f282b7149218643818a56929f1a1c1d883a70566218c4b7829b14c11f8e02a86a30d0e0ec41cf83a70b021f8c3f282b310c6090457f47e58232022c837807d002a05140f847e38cca0ec41cf828f1482126c138894e8d43035c5b087770d42186435186870cca2c7435f8b31092e270c23684fd164d1a8606b86a30d0e19945b087770e261c442fa8b1d0d7e125c21689c2856f000c15b802b043609ac2c485810e26164c1d994330bf2015406b84970d421f8c3ce88a12112296c01186fd169e2894236915e8e7f035c351866516b6125c5958b5b0d0e2d843bb86bf138611b45c5873f0c3213f45cc473f8eee2d844e18687074e52f45a88b0d205a0a644b7466b80a2291a300c2950532218c4fc45e580062ac2266cb5d0c2a0ade59d94da81af000c5b594fd16f2035c0018b6b29fa2de43898593076616242c0861928661b84a3b422d8e264f0206bcb810dee1c0c5c294f716e9000e55a87130e2248b4001860f004318b42fa4003955e000c24b849900422e4c4fd8a4c804348b45578003093227fa001d22d16c210843bb8003285a00845c990e3165627243588b0d138608f423c847d168a013c0e3944d02322c5c526402196c2000ca16922d155e10843bb90e313921f9445087970f3642543d99501218a13a43568b0e800748b4010800313f6293430087e51441000e010869f245a2abc210877714c62e4c5958a4d000629ac4e48b0d047e08f45098b45009e0464a2694ef16d1000e2ff8047021213a411687b10f5e000c2669039212a1cfc9e780d70bca0adc3354a63a45a00844ffc4210b26162426387e5884227243f2803114c62bdc12c825713f227fc57d4a63806210841238241048a27f458d89ff809e0464a78944c8fcb28ec1208a368c0310842c9858913fd00869168aaf150a1f9434f86010eee1c445968b2b14c617fc01089c90f2e2bdc84a8247048a430c4fe8b1b0a1210248bf90a88fcb2a14557869f16c21ddc08787e5162f025c1d8839f051e2e4c1388952950b48b435c8615245a535458b8a85048e2d92542cb17166e09045098241047a2d142048b571732484c5425501821e2a9a300c04702061802530ca6b14c6090453054d58842164c2c494d4a85b1c4ca1650e38b26438aa78c08129df071c23c54d7808e45aaa6ac9c9098d52be3169356a93f1aec9ab5475a1764d5a010c02129a948b6210935696931c0c3848b48a427140c5ad510d8e2218f419d86ee96db4fa40ac4b57806a484a5a7c6f729ae2e3a3bbc43b16ae2db482b8777169e11242218b52969f282c21e8a048eef2d5c21d8b6d20ae1ddc50394f1169d2db621d921b16c3164c2c084af13f612b25abcb57009e16243bb8593098d2d5e21d802b01060e7c1d68b5716da44343c24b57887600ac0408b610026020c3bb839f075a2d5c8af81c728ea4a3c9168216a8eb00ac21d80830eee164c1d8808116c22d5c0e39109074e025406e947529de527c557843d1561527e5928b41047a)) (q (ReplayFast.packedGroup 6 0x2df40018db50cb6188c39287df0f8a291412591031415086622a845113e22e3410c8a1493e3125c4f889518006440c4a8826f146709c4519479d80062c9456a8b2f165a2c745988b330cb6188c36487bf0f3a4e74281845514f213a44fe49f9959e195c35d94e0918f2b3c38983b1074e3f94463863109821aec156869c918f18c4550912b0e7644044638b27163a13f459848c7876218c432a85f700060e7c14585810b2644ac25689f900aa33648818ac5118e36d411a8b04918f000c4638aef046a2c42463c8c7046a2cf2463cb0f15fe28dc22888c6958b000c5718235161127e64fc8b3c95430ec41d394f7055e2a9c1d683a721fe0d445509013158a2b2a809d0ff15192b165628327299d40462c08593095a08d45828b0f15fe09bc7fac49712a53f967f28ace93f308d412589f89fcb527c32b4fe38e220e9c1d68349068e18bca724fe18e22182c36f4fab8bd21bb27bbc12d20260e5c0f84f5b87ae0ef42cf81e70eb652d497c41e3827a078a525c4b314961daa7acc3e504be0b8c805926903be09a49f3801529164ffa7a4c3a907360c52777c03915da47bc8a54277841e09da763c0ab29813ac6058919e9d4b357c5ed81991a25200e401809a8fd700343f54ccd999a3a94660849719693a9624d849d1ecd33367d58ccd09323dda444c54911113a76a5f8e9d17ca08fc6e84e9d84b209045eb4e6785960fda72fc37923e539661b88d9d85ae0fda68ac5131c25343616893b699c30ef49b9417381ce05ca64ec4e305ba3d225f7cbef243d30ae8d187ca9833039c1f4904897430ee41b283f2973b0eec9814b998b7e18025cbc71921f12e462c085890bb92e3e1618de096cb0f7c5b24b8b87c240b25bcc0b705112dd60b0877696e31d6c3e5921e96d70f0c93e4b6586ee483a4a7c94f1cca39c412a8bf4929f253c615824b1db1253e979824918311e1e4a78dc2846f474411b8249049a08d475842378f0e08dc7524b6181d60ac25adc3df28061ffa5a8c5530b952d3e1e487fe969309cc1368efa968b17fc4634b4180f6049259ec00315c62b7427e8af095630ec45584b3b87ce41da59bc1c303e12c8600182888f0f3a7411d8ed6856b13cc09e82b50f0d2c5e1bd90228fd30f143f44b159d36090472c4b0d878e4964a03496792ce2dda580c21d05151806073860095f7025c0904af78932125c64546f795ee1bdc7f186fb1ea91bde37b87051eb52bde7ac8fe50dfe3f8255ac019156a2a8a55cc3d507e92ad63578aba844738041118e228d6b1ad42b44ab180060a2a542c07b024529d638b925694d7151c2b44a6380060ec41cf828a8ed31da40ff4a6187920ffa52dc1a51a19295e9a48ff5260529360b18d709443167c1de907c90bb0f3c510485790ba135c42b47638a821d8c9a44a49a0f20fca523d4ad0f9528be2b08e348ec71d8c2e44a25800646ca510c0b7203928762d186dd2021286636e8d1e8a0f4fc43dc8506942f096c68d41f58b5602e40fa47e986ee1fa24cdc3c51335283e2d592c4941b0c9c79b4a0788862f92195c2e106ae1ba419549ff9cce395411f8bf6939b0df404349c38a2636724cdc2e306ee0c624b7c2e306ee0f7c1a3496d95a6259e3de8568929f2fb411c8dd491ff099c6b3488b849a08d476345018a023bba41cc5b70a591f961f1922a8fc73bcc72f827319391ece1d183fe8f470f84851479f8af607c23ccc26d19991dde2d983db19c118669d885688c030fa47fb45f98b72165a2f2c3c5080914ce24d8e06848723fc12145019e1a144c6be43338666460a274c05322b913360dd9334856f0f2492b426784ce358c2878e1a84cf14342858d6e84b7096c68a84fd1a3d096e28084ff1c1508b61168de104a2375a116c24d049237d209cc43d0f324e7206bc65d281a19ea020c6470c922732010c039000628349144003808200845ba800328461e1409c8b41061e2e0438186f901ad04e6380870901af2e143178b788083035c010804116f1035e001847124350106020802116824704a6c40418042000ca118785061e010431e90a50006508c020863301ad01060108003284601042668b78808301040108003170a1e1418786f71701035e0108b788083000ca11862f00422c94582824116f1008601080030c361c4c388853328ea000c30d80212142010406b8b2704822c2206bc0030c36010406b813906262d5c5a440d78006186c02087110a021b7c06b413994f2090453a40d79662090458a40418042000c06b8475157900860018021008204e4a79800328462dc43198b21047e2c0209cc041004204e412c8b208273000c3c280410c3652f432182668083000c3c28041061e00845038a1929fa17e450940418042000c30d8041140e53f430c40418042000c02094f31642095459e40418c86096a010c4210e26000c388861b28ea000ca118041004227f4a7a86ab142618b450b40218082008435986ab056e000c09c9422804308b4020869f00421ddc596942d091e2bdc34f8b37235609162e187168083008400194230eee1794300822d00822cb45958af713f618b451d8b2f0f3e4d4c86292150f4629e43d981a709d22c9c24787e28083000ca1185e50c02010409cc62d0489010611680410042000ca11861d0eee08fc5868b0f162227ec12a8a37084a2bec3cf87a3242a1ecc53a8139034e) (ReplayFast.packedGroup 6 0x10ec2378e1b0096108c3d09039273a13f47218e4b0e760c441c482b702ad44368629215221342a46e050c58d1a42ec5f5468d959240446e08dfb049237a2189d0c517d60c4c71e868d2282374a346cde90d1a0c4c71e82351b82485411e8dfa86270c4c80acdc1049a37a2189c68d062640548628beb08e61c0a862c68d214e38f48548dc1242a42ee6fd82551bd142a61258de88cd319a46e050a784b237a2381c7031c65405634690151bf6429c6e0825304762fac2748dd2a14f186c5ab501584a2486c6e0468d8d1a37a2399c25721751a368538dc10c364054850868d1c7a405471990a71b821ccc20490a88e671ccc71e50a98e06392a80ad01517d5429e346824d1c7940563468ae184b238f2399d0a71c651a366f4868d1c36477c5f590a904963702346ce290d1a33a40238de90c1a34840848ae10c5a19542108ac9087611d42388beb1c66006c11f81a71ba601b439990950846099c02e9117202a37ec1248dc095c32b84346c68d009e01645f590c39ba608fc6f450bb8dc237ea346c68d1bd142a6233921a8d1b1a346e090a917d62b2480a823f1ba542a623a921a8d1b19a46e9868d1bd242a41258beb005a0202854cde908ea092c5f547979392391a346c0eb211519a611a8de88c3f00b402a8469010117ee24b865b0d4e187c2fd868d279e19a43d043138626392a346c65b0d1a1e5a853c7091bf542961bd86f092970814101857b1295428e00680090321425e0ee928f04d11ef65bb87bd150d21ee2ab81c310f61bb2844ca630e260f94824825f055a1c4485d86790cea0ec61cf83b0a0fb0ef483d4d3d86ce292264fc3bd0f161e347f9875b0b9e06740f24c279a7a06646134b499692327a83cc1eb223141761f293c284f30ae413c428380060a0a257c5ab095d078e2d181e2943b050450e500983b6402280ac003239119ae014866a88030f1c20047c588ee1f12809c44729ad404600191e49fcb183c9fb4ae780062b9a7f1c3e528b52e0e5c1933084f30f5413c4c0394a64c2a1d5c3ab18053f861b1925097f7000c5fd430780060c1a686c3d71a19292652485ca9d5302ec9884b79879e2de2746d1bf0dc939462d286629b77156c2ef4db9846a09347674a21877a0f5c2d98a2107ea040c8de4865877a21926a9c08d13c934e61e08a1098f3155434b4c1d8aaa421a5c6c55726292cbe0df83868ffb03a43fe4b278aaa177a139cb27191609cc5978c78946f0ef451b4a458a8a29125a9c5491d3d1c366508ca50a1e31d21f9c3f324f21c324ffc9ff16a63aa411c8c1c970b34b469c82411aa52e0672882411d192df67388ed904da32ba5bdc1bf15b12d4e125823518112cf62d3926c96674f249de8dd1047236e2522c5b502c62912598c3c128212cbe1378c7c965b068c5f14b2784e636ec1368de284e709cc1388dac964b0e5c1a34b1d8142027c465486790ce20ca495c2b312560ab258dcb0927192c4681b8b8a961f449c1594b09801e00240634b058b7a10ac3724ac1801e00245604aff85c60de418c4af18b4a027c3314aef9bf637cc37e8df495d70f5c16291cb24e92b8e1f4918895bb058c2a0949c95b303a48c24ad587d2039c1014acf87d22942562c2b9212d2b062dd829301c2081255ec60b20792ac62a38e9e955f159c71a4aa18a82172a540c3c90b5248e454081f0953b16c474f4a878a822a42540d36b13e22bd253fc5b324e929f61de809d25fa4492502d2cb140a29fa53cc42b235d29c612f80ad01e24ad23abc1b30eae0fca364cff30b9d0ec60018aa715622a741d886c894a316ec8c48ff920ed29161eb8a41a76a07f251dc3bd06e628de80a927c8a0f168c0a085069467058c9ba4a058f6e1d9a500c33916fd0a0e13f8283076927e603c8073002927d622384e5215645aa4f8c08b005e3fe24a8cff712970e5c0f948c784be2a0481644af882602fc25745f78b4e17722c4c16d02ee3b1a256c4472372535a1d9c02723f1086610c8003154e093454e431786120d2c11542f78b12163c9cc94c2849f262c49b86671321086610c82f7062e000c58d8ad5049e27f218bc003062e280412489f4862f000c125825515b10bde55e821900060e7c1d682f71fc20c5a17bc2f715790ec638982f98c1219ea17bd1c3159e086417b83a7073e0ffc38c86bd0b02164c25686bb0b12131400183b1073e2b3c38c86bd05161aec2c9863100aa336488185f712710bde1d3839f07fe000c1d887110b12163c17893eb05ee0be41d991150f8a070c38c8fe30d7a4d0c14587df118e015402785352022010a463d15f05ed1f7e01490de87670e9c1cf83ff07650be60018b1b15aa0bd459842f780060be456c8af105ee29c217cca8705ea0be453e45f7800617dc56a8a3b04e62cb23e2c05322bd1e76319932a8e4b1c44a4b4395872a1e3210cc219154d1b261268abc8bef000c2fb8a3315d517de137826d14a1086610c8abd049a17da311c259000609344fa45f780062a7224ec0270105086656780030e260ec42c98711073e16044638633221a17d432b873b220217dc30686bb051612b44fc908b0f3a08645578ac100062a74137894b0496125c24e8a0b2206291210cc5810b2612b410c8b5316ba188c881895109362902311c00315ba092c50242198b02164c25687110e2617d42fb910d04322dec5c08b850d92))) (q (q (ReplayFast.packedGroup 6 0x29228e4c185130d47068e08926a38710d4298416f82de005288cd0eb02f219fa0c2c17f26ca4df419b818525e2432c88c51c1a18a46f697283a125ce05d40778e4f1ade4b028dcc3df280d46d61f08a60a0e30044004815896db00a45b64b49a0e22d22454c5470a9e22a23bfd3a125390fc61b38ab70efe1d6c1c983f0a3670dcc5cfcb9f272946ae008843891070fdc1b98882a24f02f400a4e1b8f122ac254dc6dd027e2a6a368c6d1026213ea17dc6dd027e0bea0f5c3e904be0f3c86281eb1c36449c14993851fed07ae0b5814503d5468e1e081e6a33f1d6c9f8519d8bda46728c7c0510329461601681d2a18b0f3ca2846a1815a15f43508e4e8f4319dc3d0828b01822be48c84a7f8b8250dc2d587c5230a43144a847658eca4b82398c5b30e6229fa8c1c14d039945ae0a580bd27c94576062840086231a6436083110d8509e63338278a2b3104494e514b87a6268a831c71120c5450609a8014a24b0f5c4904dd38b52374a746ce8d16314386870841ca2430f3c882510da31e0632197c3e1078e097c197902288032c2c943904a8623199400c8609078e100412f90d9171619bc3198e970bea1c4419942238622088a830c3cd22092fbe830904a9217242c4ab4b0f85a22fba079c3d512e503b612f83cf07d2076c5a18b8926521a4c1598b0f01e603b48869268a23312349c1510d8b0242324edc9db003d3d6e9b4908e94433d6c5108101021e51fa884d47116c91e0623684c88ca74aec115805d0ca50bfe32382ff06d61e02882c5a9247207c401787c787ce1f1c045918884234a6410850e1801a13ea5f7c37317dd43160578292a1870dcc52450bb8eb61f2c55842b78e2a0ada523ca4715ad42a6758944ea14f185c20b501586ee4f62808c0db1fed3dde1eb86629e23023c00a4e578b56076424385bd160a12bc2cb80df01ca13dc00a4dfb87c616fc6fd87e48307060c1014e4b886a46ba070ca0f017216aca1b814501c1391e04581cb260e009c00a4e3d829a1dd49598eb102f201bc0e547c581de1f126fdc9f120ed05fe27b817f029247320bbc16d02ee3ac24a5c0db129503860f9839701b6080c4a881711bf60a4a06dc0e101b538ce16894c49c530f8c9894e1b87d2449c1014e0d81c24b8a6fdc58715911a361f1868d0fe137a689694069ba70f3c1fc80ad03e202f45674dc18de2007a6c4c419082e002487047ab8f56141203fc02d00aa01fa6b7c1451c9d1d5e09f87569a9f0b749864d218aaa4a22283c6dd0a0d13f637884fc99d310ac8d7867f264613d427b86bb28922d3420a8336992315f453c4c818f7249f25fdc715280d2fae2d485d8970301ec08e4b4980ce0da40d9488b91162e025a2c27d060d2bde156882695c30b641fb421184be0e64174828b042240724ead48913a9224e210880086bb0d741b1835711252b2e02d87dc95933ac48828094868b53ac5a4431186220d1251ac1451d6111d6016847523612206017941702a91f1e2dd818320ed1f162e084870b560cdc3e283a7073e41dc7fc81f08f8b07647bb85968f4319dc818479f847e092c72b479ba146479a3cbc50f0a1636223a1c3cf03e51cf62dc91748e6b36246c6850b1b151cce08c93588e071a8c3568f108dc307b40f783970d1b15ec83b466988da462a2fdc19d034e2f02299c5a924d513f6374801e88470f34521434595ee32021a1c0b90b5617040748950862702e48da431184462bdc29942a786d643b2152c55b210d0a0681b83448427084c874406d86860cfc1da401f8626383400f8e3d00da114c71441eb8f3e41da036c1eb00da2faa0f5c01f214e38f2036c01f1c7a40540f58e4300da374c02982811c8e007c71e8ac9159627ec30a802b23d237a4648821d144a210413f82570c7e37ec70d8bfb06661d0c5bf82a519d10a066f4801f1c7a2b2456582590482093412b8beb1ba637046fd802b10820a9a0f5c01f1c7a0c4c7068de904b20904126825717d6374c6e08dfb03d632443e38b450f2e33a20f5c4091c9607ac00f8e3d15922b2c14082a71c8e0c4470d846d0e050c46714801f1c7a0c4c2fd8e0c83d737a40f58beb003e2b820f5c01f1c7a40540368dd300a6007c71e8313005637a412b87331bf638cc20484e904b501b600f8e3d048237a200fc01f1ba619a40368beb062638341888d2103d610242818e4a83d7007c0f58dd28623007c6e9921503d737ec11e8de880db430c00fc31117d638a4036801f217501b67148beb022237a200fc31117d6445c6b7803d0626383422a842303d63484011806d0e6a40e42818e4b003e32446a79108803f0c4c706801f146a3702211c31117d607ac69081a5033237ec88b8d6e86230c4c70681eb1a42008c56490111b820c442118de919d2324471483131c1a1264136888102421cf4124879b1bf6007c8cc84511c65108e1888c91159240446e0805315d207ac69089c91bd2391c714826d0626383408786ab000a386c237915909fe38cc0e382491bf50c4601383131c1a014c0f58d2109fe38cc23b86e10d1907ae3198ac915960c44284910d17d61f14029932b005247147198ae907ca099c09481b50cd62c1c19f801503f63fdc1328587076a02540f580ce8623431490a8dc106222ba402990a917d50c4671483131c1a431490a8dc1222e35bc319910d17d61f1427481c11c66) (ReplayFast.packedGroup 6 0xbae00380c307c2097c1e385c320464114197874d2062298c0608d53076a0bac17491691fc50bae1f0874d14c6097c6a98b6f078e0ed442b858f08560baa6a9c74d2062030412f83e103ba4dc452e4857876a2dbc89a474d8cee1c5a197c0c3208a001c2e180a5065e1c5c34c874d01e24362175c5bd05d603dc82885350da640949838b8a865f001c06180a50b8608641978856814b006405283318cca288a197d02304be0f1c198832f1fc60ccc97784c11715215e061800720460f841e385c310ae3eec6a9838490af001c0618219208a408c1f0825f078e170c42b8ab324a22dbc89d8ac323c949461e3821907c2097c1da91358ace49423a6c42b0b7a0f8412f83c70d321fd49a790d917164d4c2c680f7076a084482893070da61d32175c5bd21b21e8c34d943f226a14d2108c2eb04520842983d051272614d2928c5bd266a163c36994470dde10cc29651e58b86215c2b391e485fb21f4481836d027e1b7417e4d5b9aba08fc6ad5113860e0a22868c60927e910c6218862f0a6142462bd91128dd70ea409a90ca81eb11fc23d860d2131030e061800724a24c1c12280f5009e4344399944d26b60a3207ac007048a494498380c308560f1c2e18d5320d24e74a5b944b21ba015c07a8e631d3a1aec3fa909102b21fc207ac42b0b7a19dc9bc86910d761a5423e847f01ea4d0c2ac84f50dd60e12983c5bd25764bac9cc5251818610ac0038b052666469c3f2824529a62e545d692510fe219ac9e88a790a6e166c9ac8b6d00a6490475188a789b2229c48e91a5134143462de83c715b6224435c9350a12316f456d889093ab42649834585a4461612061cb37000e0f1c2e1938f0e2e354c9ce906921ba0164a5b93b109b216f474e86bd2122030c4ea50918d7a1aec57c828d212243429d8c5c3000e2cdc9c787171aa60f1c8348be11bba4e7486e823f00b237329cec3e315b64bac1c283fea733218c4e4805921d540a62f69028a6471aa47124b37800e0f1c59b8bac92f30b6c1608978966f02142de8b95004e0204007805100aa1b948c59323166e503a9c7d34115b602128bdc63922f54e1627a86ee9a73276469c8994a66710ac8c552a38b7a1324263914709164a8a082cce71bce04145f45325a1ba0a228e4c4e3239149462de8b05098e1234a07418ba1fa2c240c54ea39bba38841208dcc9cc340c4928828a9117222c7308ea304763c12147d3fb051d062ea0b818a9d573aac78b823b1cd119c6388867114c5350601690d2977b2ef46178d411e9947968f28e0109fe3462939c25f078e49cc818419383262ec45ed81a917c524562f48914a50316442c74b1189822c427ddc25f271e02040159332978330540d18bc0942f285c71885031c053bf677e8fb31f621aa47dd4fb38d4a1abc7d9476f83ba1dba922d245051945de58493469a83069c6a0488f90fe1cc44475043a0864aec940822b22ee4c92311c62314254e0e943876a9b33351c62681991b314dd66098c010482313a8e1d0dd00ae470a9b9d44b296e056228fc28f0c2a0a22131c51f0d3a19c413153358b1e16f487d933504320ed22c7c58f28520ed29a9c593269e08629a1c3c707fe0e8c3c2828aa66b50a4295852f086a414253cc55914f12d2609f854916921722618c46308ae30c2827d071209d001e00389c0a66311e4016847ea01b0f2c80653298d324ae298dd21322d1001e0038874a62b2c1406892d8a6232d342199174a61718ec317847e9807105c30b8c02a60f10ac33f4e5987a62432003c0071cb115be2b78ab0800f001c2cf878d0eb652e43c887890b8629ac087931aa5fb170c98052f9881612c2979c4330ca94b362e185671c3d001e00388f095730b1455c52cb8a8e2922510c59f14414b164c393f111c14ad64ca93f111e149e690d828ca4db1c6c34289950dba393292cc2c520f54946018906ea45b4bac1c1835d1bf922462ac8890a45713643985229877a23c225cc4b92431281e914922b0882281a915ce1508b62f7a914cdff1c0a113c5ee4fc78df63f1a909c1dd2771483e0168037039547e61cb8288896f12dc71551f188fe11ec8f7c60d083d098e131828ea27f0f5c89f51e7908637e2423c373108d479642b8e1ea2330f3c0f84a398b6628e21aec35d12f92246215911886bb0d7444851df8312060400a489186e60d9c448497d86ba22641b6897c930b1b744c24a9b8f1a15bc3da8a9aa3b715f48f84007800e21d28e8c2e306a119c633c86710be9472626c89d69b1f3d346c781a1185d47061ad83651301449e2bf80948e9b458429a44cf899e46ba1acc2d706b106161dc942682df1f543c9913e81a705e40b7403b815a449a003c1d90b86061498c91c1000e00ec2cd854725b2035445991a51352402c4bd403b8b364722003c18523823fac0f085c3032e43142cd91d105e2401c0a6877525661c6c2be857b015a348c00a803b02f235c409391db0a6e156496c92cd01a6383c0118143000e1d328edc1790a5a01540e551d1830a47048e4c3d70b66151c2e587d50f2644fc4ca51c19fd626cc26c889f8b86225e38d8e2a8c330f3c2be84f70e8607c405e8158830b249c0c291c1113e4bac7f585c3070618641b993da8c33229c44d889709b2151c1aa83b90c31227e8e08feb1366136497591c9113e26641b182f1070637c28e6c3650a92)) (q (ReplayFast.packedGroup 6 0x4ca235ac7c90f963fcc3ad907f14a9198633089268d0f24944b684d716e1198647881870cc216742a991268cc340542e6c5b315a226522b8c7c90f963fcc3ad907f1672260224fc0971f990d8e1f0825f259105860b0836314810bae41989371692221a14bc3c9016e2de493893e4830f27640c382970537136443a41878ae225ec0c382eb052e1344534826b0b3a0a6c49389d111660f241ee842b0aa6449c58183df248203448208a6128ba469ca69858f21250bae14b84d905d625ec24f8571852e135c4f3449f852e061c268859d14d20a6c4e889591166249c57e855307ba2c0c0689332853722cc47889270aa616cc89394c715a2057c4ca90c30fd10a5e14d85710b9a0a5c050888d12ee0b5433389770b3a154c90f874b0f961ad406887ad0d0e127c2418b46852f15c414b883c8b9b15c414b8007126115c62ce8187052e0a6c43a87310cc20aec05087e510fa16fc9cd80d1022a1d143a487ad0f9e17342b8849f0cce22c243ec55310f91f9605082bb0b3a1cc43a580d10fca249a330c00712b10bae0038832853725ec2a38e1f030e16f414b80070b8614dc175829b07924e6c6ac856725d615fc715934f0d76343c751429b8ad21f2c3ad80070b3a0a6c4ac92d711e10bae1758187079216f414b80070b86159c8878e2b0cc2356490487f527ca1ae49b9822308e60232175c5370ad21f2c3ad8297000e1674175873112d9228e05088b485d70a5c14dc007117d08ce6ee829b04650a5e0c388a3052e29a4493429792f616742d985cd0f923fcc1ee8a3903fa03440af82970a6e4f4214bc59d0b6617343e48ff307ba07f40af8a3901a2387c0918ddd08da01c414b82eb1b99259e4b3887e8fcf19d43f348a391464b32893c8b3222746944d450d991b6469443c423381a208cc6ee50c387be0ddc171936f062e014c0464ebf9df23afc11e8f3c84670a5c11950af8cce23e24b3c8bd12ce241252ac8db15a62502458c549116125b647d8ad3117922fe40b88350a8e25b2406c80d013e028445f480d94aa2032854cb1d102e028c41a491992ba46944804187830e2762489c91909ba244a615c19b18550bee1b982fa961f138c5874d6f801a42a264fc14b1add1e6e0dd879a9253167c64f45e78092179a168c92901fa0b427d9c6b11f650c4638a8310a0a30df48c14a9d8a722a72570c37115c10cfe19f943e9cb30f5c72c50318b520a92812c00713c13f8e23491c680ff11a403f4733809e1cca052c0fd01493f36811825f07c209a41e391128fbf06d43ef45e78c52179a7dfc54124213d661e58f588ec716d43b14fbb877a3a6a0c3c187116627042ce8553124e16cc7a3c5cb12f6352e3ea87931b35227e1ea83d71201061e459889f09b2270443a85c30e36352c0748187097e28ec4784ecf87aa20fa750c3bb1d35239e1de88e69d37154c8614e698b3e0ef45244a8f85b22a3a730c3bd0ba2066c9814233824638941198dcc9057028c4154e4b95a625224b8c36312e139261dd931c9b370afc5474d5387aa0ae49db4d4b82fe48b269dc02902352b161dd8ac499d7048409280e50105252e947812082ff16fc0bf894b0162029c06d92f10409252e2df817f19d6252c97880db106133ae1e6815103d92dbea69933092532dbc4b082d512512dbe16482bb128920c67fb83a3224e2542168c2dd10620b444974b5782162f6a59bc3e104be392c8d78b112719084612f821090af097c42b8a02866300641988268938b00ac4e24ac395e63f324e2c0291e924e1a47ec52b02f64cda453c2531cd1163e82185bd10c645e419c85348613163c6da42eb861245ec1174007800e21d2061d05715860a2a003c007018649bc175488f84b208fc76747a184b2092c74d467184be08a433883328c47188c4fe42eb8186001c1e3888f28120bac027933f0f424d444e6940085d70bac5828b36911f030ca0e474d98b2366c0cc8d4a8e4f1abc7df46f7a9061bda175c0070186021c39382eb1c9237ac1e3840507be0f8c1e885bd264e375414c8ceb01a2166c3a6889128f11d3651c89008e4f030c6f58007078e10141ef83e3010e4c9c6ea8ceb267e08fc5f6465d8d861b04264860908564bca2f7d3850a61109e0698a7885d70bac0618007078e109c56d94b70bde013c85790dd0f42147c4e6821c8bdf001c175842715b652dc26085ef0ab21d3423f88fd261d17be00380c305d6109c56d83c70bde18b44ce865521a2183c1458e63074641022f7c00701860bac21383c70806343c74e45ad8cba18b4393442785d6030c00383c70b5a013c03e8427296d163e2f7858e8b5b030c00391b9010e001c06182eb097a02944e284c10b7a0f1c2e18b6f0d2a10141d183e328aa166c2d6899d0c9a0a2c9c48b57261e14dc4538be1111e35940cc8d188b5b11f436286752532107c38884f5296e165ca1885ac96df0bac26080c321ca439c23e841f00664724a1049c58186271471547a1a1064c923a6c55901e9163e750823b1df10bd61ef906285d7030ca0f422785ea34ea061c007078e030c12f82eb255e163c3d082448423089c10888030769163e061858f000e2c5c175458f800e030c05282eb0b86163c3a64857843a1ae4145458f878e408c957825f07c2163c2de87170d322e2c81b8f470a6a06fc295474da1b21e8c31c932b17590cbe12f83c71cc1) (q (ReplayFast.packedGroup 6 0x366c547883f01da21ca106c5c9041a135a2e4c0b7079e4d943a181ed1c1a16040a490cb16c5135e6cd8900893f0b7c2ce85b10a82172c3e48ff32692127c43a868701ce249a24fc2df0b3a16c42a085cb0f923fcc9a487d50f26127c4228ecf1741127e24f8ba107aa25ea24fd46312090b7e436832916a61f543c98d9b151e25cc16f89de8653518c42f42218366061c11089e109b229dc3e5875b261216743b188bd0a8216c482285c9119d088647881b3030e08844f0859d0b6215042e587cb0eb60fb444342218b3a127c26b85b10a82172c3e487d51fe61e0c3c993490d1a225c40b88bd119e236c12f83e901ce0d6c1e98165055a4fbc1108328912f172c3e5875b27291a362d885410b961f243c183d50d1a0e341de8fe111b51a361ea8e9a89af23b48a589a306b628da24fc49f0d1a135a35ac26920151a3647883bd0b3a16c42a085cb0f961d6c0f380970f923fcc9a482e3124e1a341e5825f16424022346c59d0cc316c42a08f468b93352c2e544d785c621b447685d11242135c4b9900901ce422226bc3d51475127e24f859d13c216c42a085cb0f961d6c2e486b50f923fcc9a488971832198426b868c912f22f459c89048cc3127c2ce85b10a82172c3e5875b0b921f247f993490faa1e4c4b38a8f209a198235ac84516ee205a346c6990cc3264c5bb88ee8b93256c5bb88ce893f16741ea849f0b6215042e587d50f262e847dd88d4893f263459888ec87530dbc6ce436387520e6c18c41b38366170c38d818713c215042e18a2e83670d8c0c3849f13c221d42ce85410b62172c3e6875500ce0dd40d981b102c6249a27ec9e109d313f4426449f90ea127c85484d911e22dc40f1449f8b3a21d4812854109b216c42e487cd0eaa1f2c3ad87c90f06127c27488db02ca225a274ca1107160e347f089a8893f21d4812859d0a8213642d885c90f961d6c24f8377202a25ec1ba82c11da5127e69c88f0836706cc0d8813702be1a321b1c363093e270453481870b8619842ce84e90d6a135c4b88541123224c4493497192422dd44d146b5934e277c4928541234913a62e184e884ef0b3c13b44e987be13a22b8d127124d127e24f85710a8229a44708a870f9a1d54a31899902ca25c22b8c49f030e295224fc363030e2b844e0885f168e127c27e890c893f16742a085cb0f961d6c56e893121b21ad42b8838b1232127c0f34b4790be15045a3892509ae49044b34b478b3a15042e587cb0eb624c4478859d1672265480a897a95c3217c2ce89df136e23b44908ad70f921f2c7f9875b20fe2ce44d1924113191d2e10288050235080e1f38ff7040615ec3a54ad18d2a1b0a495c0e7278e2b523a5ce0d02fa3ac43e8811b005207ba2afc55f1c69047e038811e86c7061c1b1892b13821d2c073860115aa15ec3f8903302523ac4535c05102451d2e1f08a6106a6167442f89e10a82172c3e487cd1fe61d544938163167e06c4068874a9257061c2e1892b0aa61c6c517492b830e29a449589e092ef1ba4486492b8b3a25dc493488d82ca058c486429b81ca0a6a1b1c8f1125616740c3836303b60fa40738a6b25d2154c2e587cb0eb62ce4446898704be41245a183cb17121a4a535ca6906c724ac2ce818710be0d8c2a985cb0f961d6c48889b715ba0e2c93e436394d62a1c3e5875b15a60d8c4ac4a6b830e217c2ce83630aa6172c3e5875b15a6255252aca69136d24ae4958a3994d22702495c92b124d25de4bd893187ba2b72495c1870b3a25ec1ee8add13c124a61eb891c91830eec1dc89348ba30ef42cf85b307ae17442e58a491856527244bc06728ad2066167943a830f276408bc187208a045a3d6c5c328290bae167820f1cc90a6e0388122822f045c4594245841e1eb208bc245116a249c12280070b3a045c14d84d905d51f3e1f290be85d716cc42a883507ae3a8214dc5c3112e045e122829b10321f247f985b320fe091400389a90f9e1d242ce9241022e0baa40cc24510e9202e40580a31031204640880a1118122d645a94ed09b229aa45ac59d0a8e172a43ec0eb1a4d1f9626b892485fb1dbc0ac42df87ca07641e7825f016e407428f906325321a4c97a4245848a249a106c3e503b20f3c12f80b716f2407410680030506402c16f82fc8b9f03740718014848b16742d98b510fca173c12285b30f923fcc83f89a70faa1e4c57042458b9e16cc3e48ff320fe09144cc45cf916a061c2e7887d0b660f5c3e48ff303fe0344343859d10b921f612289c08423000c108485d9d361b261dd89588d0f0f940ec83cf04be02dc42e90630a3e24aa2e8c3bd0ba224a4981875903461b222e8c5d1077a24a40d493028b9f21f43f2868710fa09142e788b490fb09143f2887d1262170c38f896d870e241c6fe49318b6622d43e487d51fe61e4c83f89a7117f2b844cc48b58b6616745a8487d830e09142e193190fca1c7c566900b10791f963f281868b9f1f243e587d51fe61d6c3c9888d0b9e3984465837310f9223672588e0910f2b4c9ca89488fcb03ac34c812302421f94968849c90fb2b4c5ce88e0907b0e246fe87e986d243b23a5c065024519861f084e98e2e4102122c4e9030e0f843308245208113a60c383e10cc22984075869923264bfc09182b109d21fc214bc25f0e960a5a3f2c0eb25fd1eb636e8dbe8e9702dc7e6473181d6) (ReplayFast.packedGroup 6 0x151c16383dd0b662c8447846d5937a151c36a46db81be131a344c42b00f62c1423d80e501be1a2236ac5c30e4225ec1ee88e10b3e5274581815f01a21b540c388970b6626b432285c30e4226c4523840d128e300c32b8f808dab2c144d684dd1c55108e04c86db12f507d636d85b303ea1b542118a9301da2294455889d15ae1d463ea8793295109e62de92be83eb1b6c0fa89b50ea24acc6de809713ba255413c89d28ea327742a383dd0b660b1c2cd8e9f20f61f541dd8793110507d62e1872103ea1dd49598e3d1d6215640378bed0cae37ac12c8e3e8db74bf448882c712451b5654986d483eb0f340c381f50b562404189902f26a51b56211818685a3170c4f0800705a11a2e16590ee82ef0b8c1e6814d256605dc4ed468988260052282c42b261e47bc23f448582ce1dda168c2d12601026604c897a87231b54177438f813e027449a40998132265214ed0df20e24d7204cc09912e60a72164c6e910990a7667689c0813302644b989c1053a22ca0eac1d5030d0a7607683e31eb623c20eac5ab0fe237ec0f941718eb605965b5895881ff1ba44d4409992e628e45b081710eba1704247854713c221d44f388b30592138c54887cd0eaa1f2c3da875b0f921dec2d8859f03aa13cc09e81e324fa3efc2828099071e0e2c1c88751090a0a7406880ff02c91216301868b0d12121436d87be8ebb001c0f0887513ce22cc59884e316e105c60b8875d13c2167c45989590a7e2a1c33b87cb0eb61ed4279813d03c6141404b92f88ebb27842d888751166150496f4171800e151c0f0887511662cc409e875d0eaa4e920b5c0e90b8229bc56c839702d605c47588d6f1062393a51fc0bb0cee28fc754497396c625ea4aec6f1003e2574374897296c70fb42e1871b057e37aa5b0c0ed11652d46a3380e90b822b640b581710dca3b1c89c8b81237d2d1e29f89e09673009c6674b3191e225649708874964b2e9c2cd907a9643167c83e416582ca06b20a9c153005e34ea57ec3c928b92b8603a81c1228109de8ce84fa82db05b4a0541e784ee48dc0f34957a51a24ae495811c848f16ac4ab423b84762fdc74c82471ca929565648a5495bb218c117805909912b560068009032908ee56a823b04a6302256acecd04723192564cac918621a32564c45108ba117c61a4aa19c5e2f9c0d38d1c951f346c68281a1176129de62794ab089630fa52acc331899292e01b841a948b017c0c64a2f80ee01c400a49b9825242f22fdd46f0bf6341c0d08bb292eb201456c495f84c2005218bc317068d0b0e16182d9057e25d2161c95f058626e20d7c50b0a2606ba50ec1cd039201ec2ae40638eea018c037928e80c702a43ba80d32086018c94749dba7be07224eac69916c1269606e92ec93470e645924971a4263b1a4b3d0f11d12046a4adc64706d6256a0c1c3e70305256e76b923d1cb5255e48081f4928316f4909493b8de2276c4d2490d86e62912480c0b9090e395c5254517a28a0d420fcc90d00ea24020aec51702ba07e20b9c25f02e524ae0728014923303ac542490d94de2b641d1816b02e2540c149490195b203a40b58171251e046a47bc9d50cad05ce0b983e912552396037801491331ba428b853b0f764a52031c0e500c5051e0a3814f00290986130928c912f15649e847b989e614ec28341e9943a1ee40f4488788561fd460e485fa51e473c09248498aaa11e241fcacb0995207687c946916991ede38a94088f571b043618a2b0fe91bce31786f30ca91e0e1cd826520a90e561e68b4b02923ac40f942e187aa0d54170839515891df626584c9091a10bc8fe476385c60c723a5c0e902411d0e2aa930e8e5b1aac71c468d9ed23ea422c8c4e8d0f0e243e783868cc3344427f8dde8b931204318847a8b0f0d8444c457184fe3d2226bc03b07f1127e38c8e4486db0db459c44958d8e4f8c0c643a987b61ba439640ed81da27621adc35b0eb10e4e424809d12750db609d836d2765082e01788e482cb057c0b2820b07ce26a21c6c499092a1eaa1adc7bb201d0ad63ac82b50eb90ca634c905c856b1edc0ea82b485f716c455042d3859623da168c2d105a508861ea8ba0841b0ddc19041b382ca058c40e40ed836603b40c389e109b229dc3ea87930751080e44f8ba081db08840d9859d030e03b410189e10b6215042e587c90faa3fcc3c99349041a411447d8e49121908362d885410b961f543c984bf05be0d6c10642df9282354c4ae420d8b6215043648a4884071674101820d05be278442685b10a820d6c2e58a490f920e343c18fe085bf0f3c05b89e10a8215c49b28afd03da15ec0a480db0e95080e10691c1040508361e883d3097e3964426825f1255080e2ce89e10b62150452483b9132903b611081b30b3a061c0768203041a0b7c2d885410b961f243ea8ff30f264d2443a82fb11f60dcc73342df90da255c19482df05f7039c3008e0d15aa15ec2c3817d1592423216fc3bb0b3a449474d420d81da1674330859d10da255c07983291d41080e0c381b3044203b42ce820d0b6215042e587c90f961f547f9877d0f264d2410182fb1089080e16f839301ce080a1c9c90505f72e841c982fa85bf518c47d8d5312010836076886d12ae0834a319124841b0ca41dd859d1d3503b62ce82df0b6215042e587c90f961f547f9877d0f264d2424f820d104a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c29f895905e2006c4bd83dd0286167c031850904c6170c548949d0f961f540af875b0f26409c6a9813713820b461be8a1c82870bc400d80630b6202640a1854705a24b7c41142d185e2006c04c88f88287167c178801b00c614244bd826307ba050c171837905a20b4c5a38a91293a1f2c3ea815f0eb61e4c8138d53026e214c1e2910885a71d9492442d18b3e151ca3d883282870f742cf850902862d1ca4e81671095050e2cf853f28f5049e00183208037049c131801b200e15ec2bf87f904c6049c00d817705a20fb40a190450602241c1fb82d905a50c06131814d141e1e443c483011c7a14dc2ac85690fca244a180c59b0a8e526c48f42d18286411413192af121d0a560e981c90a6e53220a1c547028505de1bc8176828725641ac89c10b360a52093c9590286151c2cd812704c64abc46f829587761a2a093c59b0a8e049c1e1868a8037006c093c3591381006e2a3801b052a098c94f83068037098c14a814d079a0fb400d904528fa0c041fb87910f123a7c2d889e104c61dd41fb87910f12049c92e9169160a0b42180c353120e0b8c9ef42958a8e0a542cd8301060f0dc42a44301a08a209214ac1430b660f5c16b8b2482874114493403d914622ec47a401b8a8e006c131830706f20df41a985c3007a16cc0a190070b32172c2a4871b17da38d42ac830100d2214a0a1c03d0b66098c183837d06a6170c2cd85cb0faa1e4ca65871b0aa637aa01ec263060e0df41a9904528fa00f46de890f024f0fdc3c88789116a247201ec263060e0df4822947d06a600f496a90450b360fdc3c6875b091100f6a3e859b0b961f543c983f70acd006e1788263060e0df44f08379208a0a542e1871b0de22fb400f853f032e38d459781c51ae2348c093803d0a26006c70e90371baa0c9c31482250ee61d3c0a1859f0725159e47988b9103d154e4a482cd10a915262d985cb0faa1e4c1eb8a491b3a51b21c9c5b10726172c3e487d51fe61e4c5aa89970a922d621c9d47d0b36172c3ea879316b2243a1acd2af04c50c3e81b889704610c1e9ec85c30e362fb42e1871b1bfa09546f543018faa1e4c4cf886106b226ba134c09f0725098e05588b2823f0dc42c340dd803e35942898e10815703b406e83cb05e2023412f82630b8602ac9328677204a001c806901d1fda298c08f871b159a1f3c2f7896c823f2d0c12f83e127b240549348307061e0c043788a5d0b221b5c34940ab81ba0f2c178808d04be098c2e1871724de02ac08f9025000e4c642f78acd0f9d047e2a980ab0b860bc404680dd01da1c5c93783cb04be02ec134828900061f3c42e85d10d0e23c408f856706de3d3242ec59b0a8e46944cb411f812a36cc05c91fd01c6047a06ec0dd1165152642582cd127d037605580dd0b3616cc1eb885c81bb03744e04489917a209496b88fa81bb02ac920859b0a92444a055c263124d025613280dd091202ac04a48978c7a14c2447d32d024517be0c78a4d0bdd220e2de8487263521367558b151b723aaa3e6d3ed0f951efe25481208f6b11247cc47a184aa09646fa477b8ef61e845fc477b9e2e229c60f46d58056528a344cc0b111e510478b45ef8a121bc486a801e8b8b348c0d28bec8ad7014c03e45619bba093471043a99e120ea435286a91f910ea67e986af1f950c4e99893a285f717bc296426385e2411404641f3a3fa07b208bc1671b3d023608b9241011a018c2848099031e21fc28485c30ac2151c6b38167113505c65aa81671fe61f2492f911f0ad617141d4416594b62f2a046c06312f602640468926822f22cc031897b0132045c2cd8d4b05f5045e487808d8b3624c2031c9e103e6059424781170132098c493808d139a4884031848f022e0df40b889590b6623c485d8ad2811b25ec2ce8099124e48ac43a40638eea023403a806f00c505960f9816512f61a24131831313b240841d183a106fa27343ba83dd078a1b542cd842301a22c0c29b94431d8e0234946814727bd108e091812100de3b1a189c97b06261a22131c1f302ca0df42e1937682e31dd40a692b3014e02c475880d300de07220b2c6890ea2061c0f98171254225ec1ee8547030e166c58180d1160a108c45985b30b36172c3e5875b02ca23c20b8c97b078a151c0c385bd254216cc3bd80d11d0e1b942cd84330b961f2c47888b302e202ec131477b87ba166c5814777890e16f48ba886b086619b48c0475192f60c4e43a85b324ea3fcc3e48ab0857301d447241f593e20742031c06312bd07ce34489c112f607cc2ce85470b661d442e541f393b207cc34481f512f60ae418983dd0b6623ac2a3875d86e239a2189c5b30b8636f4454859b0b961f543c98d5312150ae60f989b6848f16ac18980b9270507ce34481f512f602644e081f30eba1dd4123854707ba16cc59282b912b11d762e1871b0b36151c2e19315155d1c8604580148dab0e8c1cb926520491a2604c8926884728fc81242d18ad2209426f8916848f409451f85590d1107ce6de854703e6091c189871126a619cc5a641f3890e16f42d583cd03b2170c98c81f30b2e21ac38d84f50d2a38d45a6866d22b2159a123c3cd048d07d636a89df12f60b4404c81f508461b542a389b7058e16cc1ee8b2111d91b564bd842301320b440fa86d50e42151c2d988ef0b3e4b642e580d10f961d6c57d94b88e43) (ReplayFast.packedGroup 6 0x23649382030ae6018c04685cd03f1080e10188f08b0f0ee48e642038ae6018c04684dd03f226542d982030aeb1e443c48b5289bb13744e045738ea2249a2aec1df01f502fe05f87c483db07b400d45519fd6006a29fc12d02b1061e0c380070035141e80c801e89bb4a840f443378c660d320f6c1ed028a327c19b800f007507b6862931307420f3c0f686a103e10cde2e0814b028a327c19b883089a320dc4a1416ba5ce46f40ba816a85b30b644764489a99a4d1a1aac051031909a6134835483df43c491f81ee87b336ac11f8bd483cf0f04051866703cd0e961cc83a4878713cc29f8506877f1ba44cc42c78d322754075934483ff07e40ff80ab81562652119c5b116a6166c36e9171077d07fe0fc87bd03d207fc95088f083ff0bc40fc85c30e36018c41e41f980c622ca0f4c06316c105ce1dc81e882e325941ec899880c705c448c817100f612242cf85730b660494091809701a205cc4bd83dd160614fc031899482e7468c3ac8ff303fe0f744bd417193a207e400d85c302e250540fc801b02e205cc2448551046613742b487d50f260b1c45f8ce113810b1e2a8848903f205c400d8173046613742b487d50f261f2c3ad86450b861c7c10c86570aea2e6c2c3900b130d08ce4df89250b660f5c3ae417183f208cc00d872f058e25ec0b886450cae2e3a0b8c489124a269c0b8806304ba264a163ca69046707e42448551046627042cf83bd12f6249c87782c713cd08ce2e1871f1382154471a801b07860d9c5bd8dfc83f3274400d855d003628fc0fc859d12f6006c39784890b3e154449383dd1606276426882328b3b006c0fc84890aa2249c2d982790eba27022c3c59f2972338404b89a90d6a26522bac01b02e6270489f89268ae7006c0fc89268adf0de47ac4567a10a0bb22aec25f0d3203ac964855387ca4ae22a4c5c314e9109e27b8426891323c400d80b7079e07b40a290c50f4a02a449543f781a614ba134c0fd04d10e462d1938a83ab0f240ea42e18a6e2b2213cc3d705c1098607282788157065c055408d85e20232031c2f100c504ce0998390815302a413040ed832e03b21fac59b16910fc62de8890878705cc04c4345868a36d21ddc9f91ff6005200dc01b12b103ce07990c8872716f417d435784ba20521aac81111ad0c86190948104e23262190ce8f0f323c1a122d23f1d12074a0fac1f503a503ce1cd8354803703cc190835700361a1457e824486b316cc3e685ca86af006c4ca435581d64952195c32b13510c8600d89950603097447842df82e22602123c6bd282503ce07989c082df1a649a640f381e6091c0b7801b05be0c042ce83d70b66151c00d90f71a790b7e46089350b360b7a079c24701e623ea183c24d0496313a123c307048e16741dd82cb0a8e43ba183c01b01e605bc48e83bb0b36262c16fc3d70b660b7a0f4c5b10a7e34f20b7c9c112b2091c0b785b303d234320b7c16f10e9091e079892682df05bc521839b141e0514a1b80b9251a255c4fc824685c30f744b242df86ce4b2a0b7c54702de166c00d80f3060d05be16f816f05c20974180c01b12710b860b7854707ae16cc1658b2082df16cc55882e107ae05ba16fc0f306020b7a183d2d50b961f2c3ad92c4860303cc12e88bc85c3006c46a42df80362412169c15b03ba45ba151c50f1af50a56854886884eb1b747e141859a1e1fd20b5c00d0296391c37040f381e605ac56d89c082d70a540b589e1208a02649cb8875022b16c44ec89a909b206143fb85c681e70a540b580f3003643dc13a89e125ce05d497280d1072e0f446ac857d10ea0b5c1fa878f0e920a8c08a895901422762151ca7929b909d60b585390b62166c9cb8274852b29fc0794275803643dc4ac88751c6626a20b5c16b01e509769f8875b0f96151c2b78506830b1b7416940f381e60614151801b052a1d7c3ad87790f962a7416f83c1208a278456d896510aa252412e82bb013a083c13a42df930e2b6c4c642a3830a03cc822809927e21d6c3c68141077a0a8c55c82d707e224ca151c3ed1d9e1f644324295a7e2211455b8938830b4e5c0c2829515b6238214ac5c1030a23b44708a9d07c61f2483b87bb02be0b6450441858b823ff48228099030a15cc2ba88cb11b60b844674185a08a02640c283b907da03cc40b88c307ea07a670d8790830b0f5446740f3a08a026414a93f107821d6c3c687cb16a207a454e8099030a03cc1514185a5d602640c282de852b29a4822946728c60a5447641e994d207a4a3389b683d3006c4d9894903d2261a16cc6e911b50a5614a8ad902be232c46d88e1119e0d5456287950f150b4e1ab870a823b02d403b811c85a30d8476e4295a08a02620bbc0950846038c0a1cec7252e005200dc2f10036026449382f10036018c2cd853f05a20a54178801b12f60f740a180630b62098c2e5949d0faa059c3c982d302ee265c6a9893e85a723246a989c085a30bc400d80630a12166c5a382f1003625ec03182950b62172ca3d87d510a61e4c6a98832852b0bc400d80630a7e0a5417882630b36006c4bd83dd0286018c28485c3293a057c0b382d1029a488446c429585e2166c00d8063052a14245a3429585e2098c1be801b12f60f740a180630a12170c581947b293a034440a815f029a401c82882950cd215720a1c2f10036026449382f10036)) (q (ReplayFast.packedGroup 6 0x160e1ce90c88adb026c40183af073a0064332856c8ae70e741f083ff01d60df40ee81df13f215cc00a80590aeb27dc57c8a7a8ae7006433283af073a002404d88030adb288c14585828ad307742c5859103be0054069805b0a590c561d680030629157e54080a08ab337dc5f381a51a39154630686130d8915261e583b5290e084c05984ea8a8f520c88045419f6e334c24c8f7e8a73097c07587a3055a0f941c045079f663bf435586b31fb113be10c921289db13dc96086eb07320a2a275c399269513a60dd8ae089cf53a4a4744e580de08ba271c0bb0cee12c2161c4550e55001e00382c289bf001c4fa44ad800e12b2020c00700811376003856c89b3001c44244cf800e24b225bc00709cd121600384ee884f001c2764403800e2252200c00713050fd600388ae87df001c27543dd800e13921eac00713c50f4e99e81d087870bec34a867e878322f4476934910f107e628381f8871b0e34126825313f90e36509824b16550d9e2e28dfc86cb1c64929871686b3022c08c940e86af16a48038186856b1ca401b84008407155410141e3827a168c29e84f30b6a075c15a838d03c50d0e2da81630a7a28cc50286fb14810cae304916286031c4438985f484d303f413442ff8c1e1942177cdd716ae31fa170c39722590b7e5be826f04e2325215dc4bb24310a762d48b4a84eb169c866426784ce345400f426380f6195a12ec9e1132a1ee44784233a51e0492077c08d13c24b9c07792e484431b744814211919a377a101c5b7252507fe0ff8ac315e63d443808fde83ff1b643e18af31f9e1c1c7a941f99c6238ec37e801e82f3295417081790d1a11547ba417988c24a0a0b7c18722d602344f083cf02f2097c1f08b4f250249cc05680d3166e061c0bc926f20462d3c1e783e104be45ac04689e103b2155c2ac81c5043207c438b83b50afe07e41778011271a2c440b741f98bda17c442b4179830e02344f080a10aae16dc2d48a990bb605e438a90310cae10d493381f926424444267804f1d3907e65a7818683db004c21341eb9c4e2fa40888de683d34ce40eac6bd051d061e93681838b5205ce046926b13c1023604692c7014102ae4c8890312fe191c44c408d811a265204cd2ad014102360b9808d01422a0404c9253026e0adc58b89e7015625620b9c9c101420d9c34288750dba14ec6fc8e31038e156c0b3cbe900d301a44e8415d800e24ea046c08d01424b1c4ca414d800e263a08ed1d520ee03be1cb8d58811b023453f808d10ea028493085090de226a44ec86e905e240c44e884d50d0a09d2046c97b011a21d41dc8367124e0b141ea83ef249103b6003886e81cf16d457540d58d9a13ea046c007011a16ac4e083c91fd61fc409b887512b22794493897b01aa039c38a840302ba26a2073c9e7015714ec36e82fe8143001c4f2408d800e02344e0926313c902360468875124e25644bd89d913ce16d415d80a107ba035426d8768811b21d40468b4f01330cac493408d800e0f3c17889bb137a26c491c903109b626b491289850d0a10347b74063872e41da00dc0eb0b7a098424389710241001e04690450156001c1318063011a4abc43a892714422702003c9950a8e001c00d808d0156167c04c8b770eb61f2c2e585af0c02249a04cc01b000e018c046887f03fe2e6445640078036018c00388f10b3e0f041ac813b1165006e00d808d10ea02ac1e189e101324fc42d9875b0f9615a426f892727aa2742055c00711e102662cf85cb233e1f2a00dc007030e52ec4f085b10b961f2c3ad92b5000f001c055801a800f023400d80ed000e4bdc0778926800f001c077808d01322e6449340998036151c00380ef01320ee41b283ed0b36278449385b101ce29241e989a8800f026400d811d000e21d40cb814d11622c3c444414d86ca32744f3411d82ce006a077c099003616cc1b283b90aea4c0a073c01b0a8214240768197011a170c04a80e703061c7408e855e813303bc0a689c1003603b404c848709be27440468699269e059e11989e08133006c0b389e10132249c2d983f482cf08cc00d414d829a0f242a4808c829b03bc4df84e3096d03be26e8874803722cc077808d003607ac49340ef8aa207542cd80ee824f0f3c0ec81f8822b097c1f290630d2607b2077c11507ae03bc09389a902ce14e4a4e4127822a023400d83cf03b205cc4ca814d20160de4093417387ae05cc077411580360f3c0ec808d03d204540fcca710d3207b208ac0ef011a07e4957811505bd07e64d9899909b2121208ac11501dd07b612f83e520c640b4114821125320a2a0f4c08d13821eb400d41d583f221d2077c01b00c64092046c08d12f5026656d81d4811b07a40f680fd01de03b40cb808d01320bc418083e30b560f2481a87f10f820a720f4c0ef011a02644e081e9153608820f6c08d040607b4534808d06ae0262101c0ef011a02640f688f116ee1d6c3c68221138107b607780ed011a0d0c43a41e993820f542cd858681df03bc0f48879011a097404c41e9811a026400d806303d20ee41ea90250b62166c101835683d302344e081e905824e5c0468653200226a20f4c0630036001c812939709d103be077808d14fe22ca077c1e9030e27842d8859b011a026407783b903da0f5440482038a8e4962077c5c113820f8c9cd907701de22cc14990c50035) (ReplayFast.packedGroup 6 0x1a9a3c4c71f13a11dfe0fa81248903351c68581a1177105e60bc848113a103568b082bb01a9199e33389d08ef30aeca4844d389a627423b9c19b0346067c5dd47698d664c8a3b2c27928bd1d8e1b194868ebb126c96d47038446275c3818de30ea3388c3598e368e071d743a8436b9bc60dac6f245078a0e3bf43818de28ebf0aec2b1475d8d5a1abc6ee47519c0a378471086b1092e275a3a7cdf51bde33746f884dd1bad1cb66f0872d1c411c5e8b081228e1701bc86346fd885a4dec31686a689bf518c4ba84aa88ff002400687fd031900fe30990a080030f7426f87b1000200fa107c715041d09c6164886c84db1f8c1368c9704de32fa136c26d04e23a1208fc375023d01ae03589d085bf11fc16f89d08dc319f4653849719511a9e23e8a0713a1103620689d086b70d6c93e46719bba1a9c6f24639a20a0dfc5ed459d8b3e46042ce8b188b8f203c58e88d08b6705041c7c38f105100f601e880b1041161e3a48c70880318a4459436986de0da420045778a1a38622a4d21b0fad133693b835687ab1acc7ee40078672017411880070c7e18f431c8b1e800f459488b800708fe15dc19c85491b81001e88b833900ba06ec266932b1402063c9f493bf0f361f4c60c924f08f2001c1ea86bf0f7e09ea2bbd117067210ec3cd82de8a93272c374899e87630f1c9fe899d0c120ec229cc0791c5108361e2820c8a2f307410c44e98e2a36ea26cc6dd132512d62ab81ca8807425c2a443f59a6a1ab469b40e381c622ca0f3c25f03cd0ec64288b8a873b223486a436b8d463772175c06f09d10b7e370870b0dfa1c5c62042a19c86171c35286a31e010a5e1f084050736079a107c3e1012a17120f3c09507c203ac447413b8bda3eaa071c1570325025604a80e324821a1436e836b1bf1025604a9241067614e44ac80e32482028409d8217041e279c38a8dc282770b7c071924103ce408c09d41e7852e025419d869f01c6490447889d90b4a079c4ac83c70f46010415042df8142025407585b9223a436c8c686e4852f0b7c14b80a107924904a2e92a1056e038c2f58959096a0baa16fc3e1029a41020b4c30102d10b3e2ad8b4100f616cc09140e3a482265204ac0a1012a279c1f085770b0d02569208095042e265440c8958812b0254071869f24820f1c84b82a18a72097c33880f387620cca071c0e314d603ca116c689247a1e1a10bc21721e200ac09241538fd6020a079c09506f6490495580e30a2d025604a80f2829b028438a89e68277256410782cf12b5025604a808682370b7c9e5409585421d441f28a61248243241cc839d073e0f1c1a4834b0552259c3a780950eba046c0a9822d07ea05341b48daf1a26083c09d43f58806136440c83f4845b259c35d81230242009c8ef822d0085046e2c4816d0572046a3aec1211d8e04c42fcc5a7090e17e23a7d24107ca43241cc834905520f1c4b3874f0ebe1d744a78251234211bc23b87da8ebb43241e3875f0e2a15d2128c75d04a2399412b8e9484a309441248f0e8ebf4ddc86483c724820f941cc83490552259c35d87588ebb3b647a7824d1ce11d6611689688ea30f9493d42a18542465a3a7c6b90bd5145e1f285168b0709ac2c182948e931d240d3819d17491d2663681a117451ce631892ce8e5741b4a7144d1a05226aa04ecb1d09a2027446e413b8276232a38fcdf125a637b238ec7f521f10f4e34281570c42210c69f43c38ce64c44336416b82d605d62ab80a082d705ac050817515b634846748b2682d702840b592e724c2519c0ba8adb0b7e174494483c3205240f438e949907020f4a38ed2e5072e0e84930817515b6072c5c694a1063a0e020e7c729083200b40e7428985125004170400794d21a7c822871d000e37aa2e4c6510b92195a38dcda518d206646aa47178e16111c62d47139b6a4f34a1e8c008e171b8437e845d088a310a37ec46108be1ed2370ca772956118c2268f8c8daf15f48e946b587121fa475246a187961d8a349cc1d08391a363cb8f368d1711c432b46878fd63a92302cd6b0c0a2f9a33fc435085e158a303c8c50ae518160cc8d1c8c0718146df86031b61181630386051c1519f67948f3f093232ba334d2192921199e32b81788ca706ac6b34629951e18a40cc81a71acd18a65f1819d177d03d607a87f48c03036c8ea45ef8afe271a2edc57f1a4917468ed926a8b9f04fc4c945cd9e36514c78b45cb80663a4a1dfc3bf136d052e56085bb0b5228d40a580db12a1171e78e86b11f8117162f294608b87294c93c45c187ae472c5b345b3823207d22d8d36d03f916be90c84fa8b3f169c3bf8b0a8b3b53348df88008b3717a433e455d83b615722c5c5a7253906a67528bbf034a34120b2c58b02ca06ac0d48bae8b172f0c6c581a71a11160e854809d11d115d64ac84b593ce199c4ec43afa15e246a020c04103ba0e740ed83e1096a173c071874101360ffc01788b30ae64e9c1bb8339075d15ce53689ef03322a2a25ac56d00b2013c4f78aa3047e2a7a1d7c9f70aea002440140418b060dec1d783e100820abc501805925f618cc4018a2714bd010625a85730d32195c0208aba896b160c1bd8573073a161c32b858b1a1e12d22c5c39d0ae6161c32b8ab5075e0f8415789cf0b0615cc1ce85870cae0dec0ee81df00b240dc00a809b00661ce22c3c71524ad))) (q (q (ReplayFast.packedGroup 6 0x481c5ea416783720b143df81668373028407e8557058a06e42bb88270a1a1a1417183792536520c88084390b721a6435391750e5506e63428557058a05ac07e83cb0372520c880850d05c60de42a49069175a296435341b98aae520c38881bf03720c542b7850c8e23155c286856f1cbe1c4437642c581fa070c0de81c70142155c25f82c50f8a520c3e789c50102405c02a908110022c223e7c0fd104e14348a98e5e8f8b03f418d836316d221c43e2839707962bda3e2d28b0a190b1607e86850f7e1f146739017004e0b123e2c1091c4d1efe16b89848f77382c70c84411c751e662dc8757237e47623abc5b90dca475c85a44b7a31a12da162d0ad1c4d05ae0b58799014249842dd90450aae4c141f182c482d71d5c0509261208a1ee438a816a8f73177c050479981421d5c8ca9261208a05ae0b582c58de2257400f82c5077d1dc616d82c1059a24ba3abd04512f11cd6160895c8d1b1ba44d3457785ae0b6c16689448a2b40b439b828c8a1f1f4c01b91848a1b1bc400f82d7077d142e285845f08a2303a285cc1308b23b82273c4252156109a25bc7ef069910ee855843a844b1dc411243e99c0a1f5471643d1838e06f427343b987721d5a187d19321f10c2e39a830b1e62144c7a5430b8a1a1a32182cbdb1be606846af42eb8fd6533488642e195da216c4fd903a85b315542159154851310ac4244267a6764934879421d85c241220ddc5b502c63fcc3dd8b3f0a2a0344449419d8aae0972055c0a1033a077c274807300f20df40e081bb06f6071c05582670f8a0c3c26c86850ba240a447b821d0f722e1427f84b684cf02840ce81df01564294274837d0376071c4f084d90d0a099c3cc846f03f1099e28589c31fad02ae0ce81df015601ec03c837d03760dec0e38267214a191c4f086850dba0a241388fdf1b523f5c740850d0f310a2616d8e311b06143c78f4267814206740ef807300f20df40dd837b038e0c3c36b85d1107240a4237821d212502ae0ce80a106fa077c274899303be06740dd80a1038e02ac3e590a481571a7c0ce837d037602841bd835326d6174405589e083bf071c0ef865704ca19142a58e2c84cb06741be81df0cae1a1426c86491c75096e1d1828883bf067405081c7258506760ce87d90382071c3f28379033a02840dd825b0a8e4eeca4187d30ba20d3a0cec3e90f9e0bac05081bb038e07041a9807b03be1b5c3df89f904ce067413287e506f20a942c085a704b64eec182830b003e17441da83bf04e20b641e88af112350a9615280a084cf071c05083e90f9e06ec23487c513c2099c37883790d0a15da0cec07b0f9e0fa40e081c703391f96342825a833b206c0ce425b84b6285a0efc1df03ba27e23f1c13b229115de1108e310aee35b23ecc0a1038e436c74547d38fa63854716843f1c091f5e3eb845308ae387a3ebce0308ba38023eac4511c411f3e4e082eb014206ec0e381c106a60f5c3e790870afa16643df88750572037c09080970cc623c23e9c7d30896115c6ff47d39c26110470147cf85d602840e3835307ae23c457890db13b11f3694480a08f97324484347c9a666421a3e2c5b708d21b5c29647c38f861f147b7843f1f591f16222843d1ef11f0e7cd8f6108a23e4a36dc5b90db509b61a28321088a09b23dfd48f236e0e02285c50d0a1636a2175c0a106ae07042d481f1073244dc0e380a70dae0baa1f4c1c1038e06ec05087bf0382071c0dd80a10b7641dc1f4802b00f200b49308b7f072e0e843e1831d0a8e0c223e1c0a124c20e023dfc5bb20ee0e84843947326f91ef609d89aa896f12dc73e824d1dd11ee67488ec9046a3c2a184c88b0612117422884b79d6e3b9411a8e7a887710ec25b448588761212213c43b084d103e21d840e884b10ec21243dd88760f7222cc45913a1116e22d89d088af115c4e844d589aa27422a5c54b13a1138627089d088ab11544e8445388a6274222fc45f13a1150e2a189d0889f113c4e8444d889a2742225c44b13a1112622489d0888f111c4e84445888a2742221c44313a1110622089d0887f10fc4e8443d887a2742231c46313a1118623089d088bb11744e846498c922742322c64513a1160e85485828003111c00045d18aae17423c1c25f0f051db6315876c8f6b11c483643c38b7a0f0a2e1c453207d0b0e91285c283e70f340f9401d803a0b0a3d6c1970fd1052e0a2814a8da3046459c432b8d6e0caa17fc63305fd12fe07e835682e312fc0b845278a4e1b4218ac39f06290fc60b583f08abb06f443d42078aba081a3b6c04d0eda08923d2c5a9226e00a43e844cf8c1a292a228c45113a10b2e16582bf099d15362a689d08923015c248479b8c1e442a280c5010a1a142c6c2426784ce23fa3cccfa51f36365c298850f13c11e5e6bc85010a1e3bd23cac25f078e0f841da479383ba17e21d7c3af12451a4e2f086928b07160c4a947918d4e1304361478f8c62171e15d8438871f0e3c2e3477386e6213a1cec39d17851cb616b872c8ed30b3416b89428e3f27443f48389010a1c7a396c2db058225820a9c05102a506a60e98193116505960b28773035110060e584008ce3047c80587e88cc31cb43b48670886310c496e419d8cc237620b2c165184e06740d08bb48b9317240bc4481978206ac0cf8d7c834f3664240819d034e2f223c5c63f0c66) (ReplayFast.packedGroup 6 0x1ca49128e8b154215344d88e1f0936321a395c54d1c05189637f862501411bfe92080a10b4e10344d84691882e1ca474594e70c2e18a419e81f88ccf38ac22a8bec8c4b169c2d9ce0f1c5641b47458e3f08c22fb2287c50f0142169c0c085150baa163e7078e2b087a3872287c1810a42148c2c791f30a1d163e0c080a10baa073c2be85b300aa492c0418027024213043d580eb0cae163c42645b3830202842d385150baa048c26087ab0aef195c0f2ce0f1c7e114c7154181839e02842d3844b03ca060428a83e90aee377c70f8e0308aa10f45f18e13275247b42198db70b660ce411a8dce8b674f4c32a4577839e15344594515a44a3a2c09241e58142490497585a7039e112c2bf857b0afa14b494487f90a2a130439592412512177c2d388b30b320fa447886bd03ca04dc31481190ad3088c4ec41e59166270444f83bd03ca1d6c3c68b5e8a2b490494485df0b4e400c09186bb1d160fa20e7c0a10b4e155c1bc877502f6073c28a81d10572177c06f9003203e0fa2285c50b1dc63bdc22a8c148a2b02842ab817b0afa15ec1bc852d03a2293c02a92bc87d31f5c1f4450f90c60d321f8c57b0afa0fc21a2c3450a1e381421e8e148a1f114c2238dfe8a1b15ec2be948d0c1e47ac295444b8b5202821f8d0cf0a550f5679e8f2308823cba1b0c5430c8a3c121a2ce111c0211047104309802600348ae42fd80b61e3a17dc5a70246049402b8ec70b72121c179c1dd285d0b3635883d48583097c1f2900b05f90abe3b58a6721420492101c1110d6200720fac6250d56139a0f6c13126a905ae16b82cd1291059e822810985ae0b044b1410187121eb46f840d38aaa1f22029c10901a6047c1c380530a1a37c410181008213034c08f838727b5034e02980fd02d6059c050810903ea034c39694b70b721bc4814856907e212f431a869121361784a2486bb1b75034e0fa81090142059c02986f101e207b4069906885570bcc6a441ed80f207b44fc40d38de210ac2db930b0e860bec01980d283eb0284029810902ce1f2437841098142059c02986d721f61432080c10111660aac0fa80a1097e042466e8359199107d60b38bad03ea0bba155c2d706c22662080c197023e0abc0cb8cc902121ccc66e405385560404029838727210abe0888bda8557014c08f410181fa014c04240c18196097c58d405381820414050816702d603f4155805302020d1426a82af00aa18c4735904b0ed2434432a42af8f3a03f418493410d320abc39e8768868b040405580530182028408284bf01fa112c8958055294218c495e904b0caa182c30490d127a60d143df88cb198e16cc6a4444b82020aac06080a102ce05ac07e908126821a6486b4309a9a64552080c0c12925014e060949300a603f405581010563528411b41018182059c07e81010dfe405c01682b0820304240808cc11972112c66142b182ce1f4a029c16701fa40dc16f80ab00a6143c04042ab81820414155871917550aae082872d0aee0304050816701fa0ac4157830905562e52184c0fd0aee1cb4158825f265a405c5b4802d0a2a0c22158c8712656014c1468081005a412c48a42af84be0ac41578b6923f1115e22b8bdc81831cd407e80a1020a12fc0b580c11cc6032c837803300621dc40b3817927e6177c0b381790cce182435e85c88ccf059c46386990ccd030607e87350ee2041405081670b4e1e4c06080330aee4a7458986bd02f11e4e07e87350ee202840b3816b0f26016c589873d203e0b7a3c9c5a70ee2022c86e80150432220c3c984f90faa2b2c21c81790bd243823eac73d1cde0b7a3b8c027202d1cd60508105097e03f45d6802701022c2402a88008dff1bfc39a8cfd088a33e239ac45d089633d237fccfb19ee111c67f43b197be10fc5ee42f78d0a07fa0f5c02f21b641ba0c1c183199632f421f8cb68307060c65a84411975060e22584571965042ea4181fe820b060c0b381eb003e0ec437f8105048a4f7417b410582ce05ac07e837d01561a143ea8be9020a042c8e18c8e8dff060c39a43b18142059c96141eb8142059c961818302ce40a499b903d03d619641be83fb0faa39320f5c771078e40841ff87d5015607aa17bd01b1bf21c047184245803e2bbc38086ff1c59060e05083e120421a140c19023232a059c12287d51bf209246df4183830602841f0902102ce02ac3ec83c704be2fec1d887e10b6e4a0417b81cb05023a7217bc3c704be0f8494081b728ca14bc9c6923105ee01043ca47d98156060c1f090210d0a1f64050816701fa2fa40858c8f21b6032a3f0c9e10de2007c16d868c8fb302ac050902105b6136438a84e900d22fb20c1c0a101fa060a3eac2db09b1059e0b386e98ab602820b3c16701410d2633084d882cf059c3ea91950aae27848d087e1003e0d2439a902305b60b34374893c869303f404687ff07be0e641e3834906961fbc0de87d88fc3059c3ea91a1232a155c07e808d02761bc43ff83c70fc21f648508a1b209617ac38147d981fa41a45d693a10d4d1f562ab816706f6278485287cf81fe007a046c08d13c10a3ea0383c707460a3a3e2cc3b087a3122388cf711f2a110c62b456f9c42116c700454997ca2f7c2238be0858b311c21e8c54837303f4834939f1759059e16280a10aae059c03481b917b60de428641b984ae08f41248be517ae)) (q (ReplayFast.packedGroup 6 0x1f740048e928793052c8d843b7895606f456c414b805a052a1bfc863211613220d0c43d178d05ce5df8b2d060904460b980a0821b04340888ca1034231d20b9c0fd0b52019c0b988b286d30194182819f0ca50cde21d842484c3169c24385b904c230742778ec6862f184c86042cba4460a3430991628527105c353426789a61354439425588c611746094167982e3be422f8f0482bb02840ae803524d50576050855721b606040bd815d03a2293c99e92bd0b520d5c07783c929090576050855721b605ec05581cb0e5206041bd85d102f20ceca468abd0a1605740b38bf2830302842ab85bd02f61b5c86d85d1107214541048863030202ac2858179291a07565f9829f08be11445f8823517fd059e0b38808830316f4050855702f649ac10481810e162fac2ef81d1149e01d40ad801302560752104c5db012a1fe494441d5a1b614545f58317072e0e8c1ef9289041203340ea83e884130e5c86d851504b6085c10286bd07d108161398818830f0c84666895282ff19544d5833682df44540e4416788be114461c415d8f7e210a0a5c0330249047614688348203066463b40efa58e05ba076c55b116501762ad81e10172049423988b309c6028481d805d0bde0edc36487151486238202ed03b0bde1c544e088f11312017449340e181121e4205fc45517c502de24291ad081d02be43385eb1c85029e3e49449110d00ee01d80a080c714043cb403b8076157c02e80631b7a061a031c03b00ba3fac2d5855f00c61f0491c910503e202bc5678387104e0572031c03b041202fc2dd839720ee0f3401d8fe902522fba02ec0b9148603845078125072e1a040148a508077157c01d80a1099a16ec2d480ef029644dc0f880b1014e0a4c031403b80760282029c9eb167608aa01dc0b7053a03b405b829d02a2052483083cd247222cc080811d00764df441b855f00ba059c029884718d5059e2af815d823e375a08ec101106e02dc14e815120c20f3491c85a91166157c0ec82cb023a03245c18dd7154e2f6404781ab0a35040605b9061106103b60bf84de816f22cc05b810101da019c07e88370b76157c0b3809702ba0f9c8c49077233603440af853702261d1c3aa883d036105761bf884517b503b62af80b701fa0404459836901da0dfc0338bdb0e664d6402882050b7e0572076c8b30abe0da405b80fd020203b412a806717b5095639992e326b103b62af8388816f02dc459855f071220f46eb40b7820202dc133825501d90b2e41386f515c5095604b855f0496095416580bd0f1d0b2e12a824b0f8e0dfc3d08af91b5d099e05b8065095502de0808639016e411413382cb1065099e05b90f1016241142af85a90f8e1f7c1bf82668c7322cc2af80ed106e1fc41e791210c7221161b7897c8fe3157c3f8410182021d2c459855f0d0a0e243d691e6820302843a588371166157c0b38bd902020e243d6810d18fd1f7e399820923aa1f7c0f847f1a08a209a3ebc7d70fe120f62af87ac823b16a42dd811c8f1b0e243c64837906e01443359359226d20de2dd91d520ee013c1cb93629067157c4e048318abe0e1a416cb0928320632414c119098212c435f8702894f129c4b84821904220a47cf843d1f6120a622984411f1d20867be8f5f088e3daa26ac4e109aa275a40fc7071c3120661118952901320247b747e98fd238022b2c56518a51da63b48c008ffb1ff477043b1876211642268dfe9023382c5f484591c61203e6f98bdb08b237b2405caf50e311fc63f88f6a8ed33ad42218eba8acb1da47b6451d8a3a1592404cc5508b23eb23fecc1308863bb23fbce250d4a0daa3f8cf8f088631423f4cbe1088638423f2cbdd089237fa3f0c45517cd1f667d2843d1f091f5e3eb843d089230da3ebcf5f08aa31123eac00315be087c8b086a68f271304353439b87360e5c99682b322fe05b23c7c38928711dce3b98c2f1e8a11242308f3922563d522b7c50f0ade2f742298be48adf11842b7478d8f1e1e3422a845318511e3e7918c2508b63cf23bacbdb0eea37c23c6cc2108c23c9a3bac4551bd91dce6178f2d08aa3d123b8c57305751da622184551f2115be70284550add1d762d483948eb74c5c9a4473588863652396c72d087a112461e472d989611547b242c5858a3e4c62a84431edd1cae1f287ef012232c2370c6dd11a50a062db9037050220e2348c1791b120b7a169cbed1c1e110c70e414783521ca40bc414580b6037c25d8147002a051416942c5858a3d842248c38858b1154162468d825227b233ec4d91a3d18966e085b38d1a277a2bdc44f17c114be33e875d0dc1143e2b78be08a1b04f446943f19fa211847d741cf839e3dec7d7845518bd073e0e78f7308be30f20e7c45108b2316201ac0a10b4e073c28780350baa02141f844579d16163a1f8c6670b6500d605085a7039e22cc01a906d0d2106265f2845717c500d60e7850f010a15f4050850f0c4a0fb42ef844b0b4e073c45983e90fae4bac2bd80350c5214bc44086e720d21c6435e82231252239c3b9854f07e500d6050850f0c4a0fb42ef844b0b4e073c1f4850b25d615fc0c4803507e2143432b901f0c621af466c872b21060c0a395c0cb05ae1bfe1398832806b177c45981931102033c834803525121af41398223051a20b2312c0a10b4e073c45986ff248218942ea872b20b6) (ReplayFast.packedGroup 6 0x372411c8db087b30a7c9b0831708460f62012c485235a0092211c24b046a09bc7fa8bfe862f108c1258235180d053e0ea842b029d07560a7863103aa1952148c28d040907560a781750b520754055805527a601ec95e41d5829e05740ba860d206e183c0ea850a829f07040ba85a90dae175c2958451157a053c23a92230ba2052c0198291036b41a437f414f8b5205d436b852b062e40a42d481750dae14ac55e862f029e0c5c37786d30caa11ec055831b06320f2c919414f82ea16a40a786d70a5a06d42e8864f88f60ec22e8c60d0d250c5e0ba817b0dae46ba104c685130a20420e0c1750f72175c22888190bae0824404817502f207040da85d122da05d432c40a782ea029a104c5d708a205d43dc8819041205d432780ab22da0912104c64f015605d40e685d708a20c5c3dc8819101611e43e182630e0e082240cc6bd0875202e29481fe8c9f05d42eb84510c9e294ca09864f0bae184c2288a5302ea1ee436b85a908ce1af48a4852a8c9f05d43dc85d708a205e435e8609122a4c3c3274809806e41623f8cad5083110fe2b3807a84c71fc421f844504c510fe791843f1e5d20067018e13087a387a085c63b02151fc67988f3b087a3c92104c2091ece3d742238f74841308247c584411f51082621e84531f31028610480a08b17162c0504281850202823efc80b01411d763ae80a085130a2405044b5896a028202ec05d014103b607680a0833b067405040d381a602823e5c7cb01410b8617080a089d313a405041bb837602820f5c1eb01410c2618480a0861f0c3c05047998f3202823abc75701411f263e480a085b30b6405046db8db6028217dc2fb01410d5e1ab80a0841f083c05047a58f4a02822cec59d01411f6e42d80a08f8f2a2405047c1a1ae0282299c53301411ede85a80a08bf317e405042cf859e028238ec71d0141167e2cf80a08ba3174405047a397d60282300c60101411a4e34980a08f432c9c05045ef8bde028236bc6d70141176e2ed80a0853b0a7405047979b76028215ac2b5014109d613a80a0897f12fc050478f972e02823bac88701411d0e3a180a08edf207405047478f6e0282188c31101411cf696180a08e4f348405047158e7a0282381c80101411b2694980a08d3730740504653a4c602822aec55d014118e659e80a08c4331e40504619a75602822fbc5f7014117865c880a08bbf494c05045dd963202822eccb130141175e93580a08bab465405045d3a47202822e6d277014116fe80180a08b7b44dc05045bb8fb602822dcc5e1014116de86680a08b57412c05045a98b6e02822d3c5d3014115562aa80a08acf16e4050455b8b7602822abc715014114fe2ee80a08a6b1764050451b8bae028228bc5d5014111462d380a084c71144790407b8142098c949807b0a2e384c70f8515087a380a28bc0a104c64a4c03d851507ef0fdc708843f1c010fde22284511bfd098e050807b00ea145c8e286310bbe057436b82630d761954801902901be0fda131c2630a2f0284949807b0a2a0fa227bcd651ad21acc6ae44d78b9a0b343938fb88967117c7e443f9a866159a1d3d0db01410cee1c1805506750986050848704c20d721c1c0a121b60abc825833b02320e0a00dc0a1043216e42d380eb00363a321c1d1bf16310d7605085a7183a40ec259814b250d0cee05085a70ed6046440042af8142169c7f1880102320aba160c2c10676315c2298c668677116c22a8fb685833dfc61d84611ee10ade58580a08347028492983770c4104ae258870281e709c405740ef8a7e165a061c0a10b520f3c0f880a101e6068c1e7825f01860f943b784d68187028493b80ef03460f3c9b180c304be08c42f483cf1fd64e243c540f3814249dc07780f30712374c09581a3195a030c1d683a729f60d2c1ae8aaa8347028493b80ef20e20c2a095c0a1079e16a40f880a124ee03bc83880a109ae028406180f324ee03bc1e781d9001a00449f484f7025604a4160823107ca47d419d82b70aaa068a160c0a10b6e18f431f8534856f08c410c82c083d3421c05041a3814249dc07781731165029e05380a08187028493b80ef1166028493b80ef056e03cc1c180c307f2374c0f48bbd209e068a0f4c0a124ee03bc15b80f307060fe41e7825f03d203cc38c41a39b42363c0d581a317a5140693f80a0818702841e785a903e2028493b80ef056e03cc1c1835d1ba604dc061855513c21a144598df9044224344c240c3814249dc07782b701e60e0c1ae83f9079e097c7f580c30ee913be87c80a089c74a9405043f9814249dc07783cf0b522db40f8430b81420f3c93f42c993c2063c378830a83670b240d98d8c86d31a6c32042b781420f3c2d482b703e1099e26a826710d10bd6304940482e70da40b942e987f2028215bc0a1056e02f41fc42b7814249dc07790df014203cc93b80ef071207641f283cf068e0eb416040f381420f3c12f81d924a648ec1f080ad017a138c17a80f3284a1e8c7fc84bd09de45fc1a882e922d103ce05082b7079e3fac12f84e32046076407944ef814249dc07785a903b216dc30c85170b2d138e050902324ee03bc1c244df849a35fa269c3c5063913360b185451af9110e1ef8ff10ffd0ec61d88be31c26110c701443b922a46a2211cbf5047e394a0a1c70b0846037c0a140e18d8a048c0708124884b)))) (q (q (q (ReplayFast.packedGroup 6 0x17340f78221008638dc0b184de87eb13643a88ee71df6140c1fa43178d0a1ba4459855517ce29a472084d9044212142ac8de3062e096471b44858246049455f85170b4e00bc86f89e11c46058c54b8d7f01de1aac25e8da6862f2f9c09181250dd24fe41c2809521160c5c9af8ea6889b03ac8724445890a111422687d6890b11142428c4518a2111c6304485890a11842248f9e890b3ec42278f8e88b3133c0d44445888a11643f08c5088b3111422a8e22888b2afc222845909ca12cc15b858b006613b48d8848489db162c243845124320faa272cb9316ba1834a0244b39c0e362422c8445086612cc6e3872907d241b46a881991b4512ce836848589663ec222cc445186e3184226c60d082e18348ad82b6888b111461b844d18ba1174628444d889a148c22c87290c0a0fa222cc44d0a32285455f85f8889b285455f83eb1b1111162308e22888314642fc43eb856e17e4019841d0bda17a48d584fa87d322cc0ba8d8887a311cc74543b7804e41bc1859102875701541c1439b8c621764243873b22561f6a1b2c71106af1f1422a84491ec50b1e2208ef884133e842308c4a83030e248e88386817f159c05f86c90a2905c60b881811896111462c418188be11347cb41719f5e317c2248f9c817f0fa432b83e90f721aec2ab83f7084211e40f485470b32112c8c980eb017e22cc00581d503021dfc4088125041205c41a980970cc61b8205fc54d0f721af41638e1f017e380a163c5db0f721aec3e087db00aa18c48f68cd901320d640c341898312116422d84631c050aee6b28d63087a3582158c0650e9a118438d4285854e1e3206cc02f0d8e12141ab8158811f0a14264812300aa169c2658121011e009c00a80d904260ac406682bb116605d40e181bd087204d4a4786eb0bd20e6458042bb8992048c02a8121004e065c04142b1850a1324091805522be0d92142c2850cae14541a24285856203942d38517043212ec14291610e82200c15c81750fde20fc84942b98c0e22ca142c2b1050a037c28b82130432164417e85c70bd20ae4006841b06ca033441481248573145c10c859101ca1de2158c0e50b4e145c10c82b10b1a1644096866909890ac639485170426086415c811905610ae639480df01ca0494017801503ba0aea142c0df01ca145c1098219212e0a1c00a82b9050a1ca409682bba2c20e6a142c21301ca0ae4143828501be005484b851704320aec16392230ebe0e6e32b86a6858f13b42b142bb84260ae414381750832195c10985070d4e275c3f7840d057638042308bdc857730d475b823f1dc90ae608c828d24460ac632b812a850f003442f428581ca425c06f85170426086400a813122c20a1432b82c30d4d0a1608c828d23ee488c1a242138a1e024e35e809314a60d120e0cb07100a00a40bec3e702fa4042049c531012645cc35e80930a6207040de81bf14a61a9c0f8c7ef2671024e298850f0d7a294c15d88b3012607c40e081c7068a1fbc15841f18a1e0aec4598a5303821af435387ef1d39024e29882bb1166143c0e086650032155c2d385170432024c3f783b7058e1c2c21c827b290618ec2e680a903e20494091823301660a1c1428145294a09720f8c5cd038e070c03a834d07d609741e58762812714c415d88b30a1e294c35e82190d4e0f4403781c3038e070433280190b4e145c0f886f10276084c376855d0be628f415c894b0126426a109c27b0c7a17344d18aff04b907c603781c3038e070435c86bd0b4e145c1d58213033a50042e685bd03e208dc13d81191d620e6c272421380ea01bc18d91e910824a648ff8aff0c820e8410989a528890eae03781c1147a0bb42e682b91296097404983ab29650f4603a806f0386071c33280190aae18448b686cf0d0a427ca4186df0ae2489c1e58b89069a0f44398860107d50aee40e850f0a62145c35e8a5310160aec1a246939dc23b942238ede8577199400c8219057610cc349481d94a6143c35e8197010a15ba405d1570a6120065e48bc508a62f32287ca530a1d110677684411dc1143e28787c38cae0d1217cd05305f21a9a384cf951f6e11047b8450f922a143a369c6dd081a3dba2e3c05b0b8d143e29885170cca086428780190da61a4e34981228e0f13642e78d488da703942e34693884201541a7800b01060aec484450f8842143c1a7800b0109143e133865714a6143a298ca530a620fa222cc459031118b692283fd07960e0222cce2d08b2381230fc39704b514c635e8a648a5b1af481544d18d7a1ee223cd1c51596048a1fbc3f7100111d63168714855713a40538079001610840ba85a90dae14b40bd82058b5214d436b84790b7240a429540a7801610840ba85a90dae23f4296408182ea0e9a03dc1750fa501ce13585eb0196046a005c1750b5211d436b80ab0016029c237852b157a384c40f8dee801f1aec3ba400b82ea003c23a85a900f60574040802b00e60fa429981750bb607043ed85a900f6002ca0786310409089e11382aa840b176c3ed865521a20812039c6d70b5214ac26887d2801f11d40ba805100aa01cc0ae800f0fa511d623a85a902ea01ec30f80ab1bdd11d623a85a902ea01ec30f8e150e1216a40ba807b0c3e11d47cc86c91a821c147cd4187851a061a242c0c50196023c3ed400f8a6218bc1c9400b8016003c040442397ba) (ReplayFast.packedGroup 6 0x1240ba86e9064a0d5e0de84b706890c960ba86e904871a9c3f78242844b0c9437482250a2a071c09181750cae1a9c02d8439122a083e10789e6864b1ba40e382250a2a05d418b8479064701243f2431782461a9c07084c1059b084c35f42c18dd2145409181750cae1a9c02d8439122a18ec03885b305810a662ab8618844b071c09280b501761ba4112921b2562162a112c1c7024a02ec22881230dd2086411286652266006414c86570d4e166c2e34299844a1ba40e38125226605d414784790d6e1c52147c1c70dd205d435387ef166508960e28a0f02ea162c12e86e9038e049405a841d0bd246c409183791d2e2cca024c40b0092162c374817500920894229843d1c2a0a3c374843d009205d41128261037a358c0e182990c16345c2818e1885331ba40e381bd0caa26ac0bf863313420a6419283231d790a665068eae851f1ba40ba8049044a10f424b8e16844b102c23c870b0b1646fc35f8507081a275a024c6e908a61154205821902ea03f43328019051e123c22882cd024a048c18b84790fde016c8df843922c2305c6028ec718c6187431d829902621aac160880107de0c9c02482250f5d0c5e16686e908aa10f42058317058a0d5c2818bb686af1ba4166840b062e0b141478455087a0714611840b0d4e182430c852d0df60d5a18bc2cd08161a9c147812501761a3c30c42cd851e1ba4205817506750b1e08c87b6855f47148df86c2851f1ba4109845308aa102c0ba828f18d211e4396428f8dd2084c0ba828f055e0d3c5688914855f114c21e8fa0851f1ba4109817508f21cdc38e426188aa2f7a11cc239087a11546084239981e112476f420f888a1ab43588507182e112488d8ef080e301c411c85070246130435380250472141c038869f024614540a5841d21ce039400d4071841e01c455f8025047220842838055237e135c28b8219097108e634f80250cad01c6038820f804a07ee7458261055d07be130856280e3009402e850700e21ac43568b2b1dca135c594843d0a2e07bc7784071804a017410c80710d5e38820f7c055097246fa038c507058e2c8c02a91bf09ae145c25c405d8d3e195a012c071004611dc012868500ba07bc35686af1dfd07be78986b11f69017636e8994804b008c239847700e21ba407689e70d8a145c2ab8995054e0e2434280fd027e1b7469f8f2b1e82055c24b80250b9a07bc73940238dd2008c45980710aaa0494091805d041e055c01781fb089627842e680b9007607bc14782cd1b5a0ebc11c81631aea35ec4e486a31b010b36358824b1b690a3e374815700761a1426c83af02c6360c1258d72841f01743748023116601c407e828f0b9e083c698801d0599083e459824b0d0a083c26c87851b7d0b3669784710f0a34d41298dac851f048c0118071051e1ac4356836b089a3782147c123004601c43fb84c1139211343538785053d01763748023116601c402e83b9024604941668c130fee0a3c18b42cd82461ac41b5844d0599017609181250dd2008c45980710aaa055c01781fb03b2112c4f085cd017200ec02e868509b20ebc0b18bce80bb0fd435886a313fa307c02e8c1a87eb304c50586a518b2017462943b98b9e2ec218bc6af0d62313a166cbb31826305c35685ce841f173c342870709b2080c6a141598246055c0ac812d129a112c2e687d480bb169c25e80ee80471ba4011805d0246083c23886c50d7e155c4e483892701083e02e869f00e21ba407e820f003a0b342ea82a71bd90b3609181250712155c36086c513924fe4211420f8246049410785570d821b14147c9c927f20a7a107c389054e37c20d2cd19034a37c202ec6e9024a048c02e820f0aae1b149fc908b0f0d085e2118bd5092e009205bc2a717b5017607685370d0a2fa44c283730956261411083d707722652011cbd900461ba40ab84e30aae1a7c03880fd00ba11c41c482a71da2007405b405d80461ba40ab8123024a138c2d3802f0aaa278402e844b03b21afc26084bd12d603bc6d682531655008e34f807101fa008c5d98d31003a34bc23284711a6a094c6d6821712d5008e34f807101fa0a3c36284710046376400e8ddc816f0e241538ed2804703f46098c0f092e17fc01180b6851f2f6407685570dd206941c48dd6842f4a1456f40718dd20a3c0ab844b09de0a3c10b8071062e1c6210bc6e902ae138c2ab8389042d0a3e0768071024a0b341fa828f093d0fd614780710aaa1ba418b8a690bbe048c30285e105f6022c0c791b901990a3e03883f50aae177c2f786c5024611c4147808b0fb603321fac0710dd20e242ac42cd80e2155437484ab0fd6181210bc2a71bed01c6374847708e6133c256846d0d0a12cc03880770aaa085c7d88f9f1a02011c1fa869f090a0b321facfb1157e03f426c84e70d8a1874313862b0aae390c76583890276289412842178d0a12cc12b824d0086085c2e6815707ea1364362855707123cfc79a84dd19e10fd634f83f4895b11cc23b846d0aaa1ba407e8f0f1df63bcc67784ad0d3e135c242c5a70a2e1212267c119099e03f47738f0f1df6328c32385c2899f1a142678e3704ae090426f84d90a0e1acc4e48ec089bf1afc36289c90aae0e2475944cf81fa3ef478c8fdb1f06335435985c2890b121434284b39f7a3c647d18fdb09ba340a242c8b30fbe0fd40e0815713c2)) (q (ReplayFast.packedGroup 6 0x10c1fb414f844621a2049c5570d85013e021804f01261f4c1d392248127024c01391b1029e114426890910a69053e0498027001e02fc0468b0906b21e62049c00f009e053c16f80930f71053e1d885cb05bd013e00780bf011a0e9c05f8b0908721f742f494b102f20d640138798801f16a40ba86c9009e003c853906d02ea057420b902903f101d61908834809f003c0ba804f02f201d43e9404f82ea175c299800f017e0754342804f0f720fdc80f84210a52464c00584b51022142c0f594931085013e0ba87b902ea003c05f85d70afa16a4295842100161a1440888430aae1efc285400f8dd2013c00781d3028b10ac16f847b006e1742007c6e90dae1ee403c800b084246bc0bd800f040901d6210800a809f1ba43e580ab0dd205eca0984e9029e0e02021c04f02ea010c04686e9032e01d403780dd20da050e187844681bb06843818715061e38842bd904680eb08642b3807507d20c9c30c8ab313de118455d88e307e901d62b787dd159601d430c8093a03e0fd203ac56f0ace2c2408388690446084c35b85ef099501be13087e8809f05d4021808d0dd20864037851700ea013c02a8fe3012628c43b5404f80ea01bc28b81bd02ea010c04686e901ba00fc90d870323021c542cf804f0d322a0c10340dd80ea1ba4058c1a10689024e02a91bf1fc613b43b585dd0cee1b4203ac175038e1ba403a8093016202d61a791c529065252058c17513c206f406e409387a21ba4049407587a21ba403a8093a31a0d140ba86e90f7901d61e886e902ea071c0de80750126520c8808344812705d437481c7037a01d41e880930fb2278415d85131c31024e0ba86e9038e06f403a83d1003e1bec0fd407593c212dc3e7406f838e1ba40ba806f231a0d3c8e286f680df1ba430c83d10b1d010e37481750162010c11880b50a2a071c024809300de1ef47a28fc707cd01be11287bb0e0a3ee2021c6e9016a145405881c700de070c024817500ea04640a18685028a3f9402182271329050e0588075016a1ba428a81c700de070c0ba809302860516166834482870c6c0bf923505ca4a3a049c6e902ea067203ac0b50dd2024c28a80b1038e01d403781c3009205d40a18145033b520c2a3820e828b0c6c1b190050436478409d82cd044a1c2437d87ba828716f40ce40b5816201bc3748175070502c609280b1016a1ba451f8451024608640ba81bf09822b2c2b38143090e1afc0a281dd0952165c09881c905c20a3a0dfc6e9009206fc90d83c9043f0c1c6da41bf8dd202c435381a18c32407c38a40b18dd205d428a831708f202c42a382c48163068436c86e90a2a05d418b84790472049402482d30d7a097422285cd0162087c6da826f12a61b4c49b41a182ea1ba428a831708f20b4c0ba86e90a2a0c5c23c80490aae407c35e8565088a196c2fe86e902ea11e411c812300921ef41b286fb0f1206fc1bc81a1077e4fcc15f85e70ed1113e299808c87d73e5c7d084531ec90c3e187844908c23852193c45107d612949438327001a00243344307860e304c1298ef8888f38442bd8e20883b30f42308f80881b446406485bc87eb121c2b3883f0e290f9e7c38fa7087a3f121eac13d116d0b1e2f782c6844f089c8ee43b9a1ce1c520bec3e702fa41da1d7c033006e16f20d0c1a11b261cd45e441a18342112422a8d9087570f8c0c743a5827e14321a3c7150e06054c4e48346867718242ab833a81ff03fc4f0433b922a19420a9c3a502a645f419d85230a910e9619d817506e301ac459433b8ac6054c8be81bf06750d5e2b384c48677486c87943278942294a192c15322fa0494191c033083a17b485c92250246086402b92fb0bf107c625185a90246086402b84a682a707c419181bd220e009c3a581bd02a6148c1a24323a0e607c6353852322ce1a9c29181f0834306845e240b7871202da18cc699296d0c3e5f2844717bd082618c8209061e112463443199f723e5c2278c58861f111c1044225844a0f52157cf65088e3e0211cc2390ff90a46091812100aa1272130c7e5087a0982121c52f12a508de32f8682846301541574225864a10f42298f3283f737b421e8dee82ff0c6418d83cb24690386258829080931ba40ba8049044a03840bf83c908f207ec2ea8231037a1e74379801f077e0dc47688d871e423ab415f83270a261db2118c6e902ea0c8c0bf41fb8dd2195c0bfc0e1044a1ba40bf806f03f6486c85085e9046208da0fdc17f00de05d437481fb04860b361d591bf059a0aba121c6e9068907ee0bf804902ea1ba40fd8243023212c4187869310421ac44eb849b196e111c659430f8dd205d40bf81fb1052090e374817502fe01bc1218345237e023c187424382ea1ba419d41fb83f62454107c34f068907ee1d5834482ff089402486e902ea090c374822501c2048c1d785e91d2e4ce2070c17f044a083c0ba86e903f60ebc1ab86e901c2169c28b83a4875f052c20e43a58246049410c83170d4e02d42c48145039107ee0bf820f044a05d437485ed0bd207ec092812301c2145c09d83a5062e19b494e43a58a2a184c2c492910d7d07ee2f4817f0dd205d41a781fb06890c9679384471e4105fe11281750dd20c940e181bd02fe4f4c0ce85010f7a0e92192c6e902ea0c8e23c83c90645083e37486570dd20c940a59287041e1ba40fd4325844a) (ReplayFast.packedGroup 6 0x1ba4005801b06f6018c1f083990e560d1a00dc05f0dd201ea008c06300be1ba40bb80110035018e02f86e90016003c0318049012a0a5c95782130d0a1bc403885b309b23f0a031c05f0dd2002c007826700c62c5c27e81051bb9018e007805f0dd2099c06585831909017e005805f087e023400789e100c601cc03c87ff078e20d443983a710d217ac06588670a76321c78382bd101901e6039800f00be10fc0318873001602ac04389e1011a1bc413883a700f20f1c1ff83e3104a14ec78680911faa035c8979419231e045c42540918d521a947e788191c8501ce02f843f00c602ac81193d90016023400783a70bd6219c74480730fc6094203cc6f101e5018e1d380630ace01e2031c00b00be10fc05589e1011a50640658359078e1fec3ff86f1020a463c03191c51e2901e6053800b00be10fc055808713c2023400780af00f200ac014865704260a340e68091163a275c16d83608123002c02f80ab01f6060c1ef87ff07320242057c00b00be02ac04389e1015e084c89780f50a86321a07ac00b00be10fc046858281b70f1c30f83fe815f017c00580ab015e03d409d86f1020a036a09dc05f0156003c920868519564524428844281f7003c2f581050aea328a07ac00b00be10fc0558087011a003c2c183c7225e1ffc40c87a90de207fa057c05f001610fc05589e1011a04ec057810501b603d4168826881eb0f1c3d9851e81b732946508701193502be005805f015604ec2f483df02da110c1dd85e32161029e005805f015600b457285350b72434c0ce405f81ea017c1bd9241169e074c34681d080bf02bc053805f206e0b7a053c00b0de1017e05782df01ea0e9c02f81cb105e483c05780fb06fa1e14005800f03d23624225880901b6056a02fc0f501f60df43c283a70016003c0db85df00be29a471480330f72362405384150c59017e07d81b70bbe017c07a80af06fa1e141d3800b001e065456a87f103d2416434280db828e130428385b301b5051e3cb83a701ea002c0078a850b7e506416580a681f703d400581d303a200dc094805f1c52065207ac179015f003c07d80f50cad01ce2f580cb106a02bc03a870100e503d607a81e881f7002c007807b08ce03ec09d85c881f701ec3dc800b001e051c0e883a703aa17ac811872f01f5075603d800b028e074402f81d302521ee40ea89e1001e07c43ff924108860f1c83c82ff20d214ec03a41f18016065482280fa828f01ec233800f06f64f742e490370c1e007c4ff86f90985036e15084d913fd029e0798081819641a203dc00f0cad002e005800f0cae003c00580a701b61dd2005c1f1028e0204005842100f5020604082ab1d15051e103814706fa07ec3c2837b02ea1b5c3428281041e210c11d420f82ea07c405f4207828e0df41bd81052856051c1bd810502ea08420fdc17502f1051e0ba83a702ea051c0f8c1750556504a0eac2cf017d06fe0df87cb0a7a27820e3d125146d06fe1d383051d160c1405f819704c601548a786e281f71ba4167808d01f61e9c2ad83e30d920ffc1e380cb01e614e483440f38aae03ca07dc1bf0dd21fec07d81d30252065402f85ba837f1ba4167808d037e017c0e387fb032a04a40e98469074e155ca0c8b9504e221cc43486470a81071e16786e90f4e33b417b41bf859e1ba499885bb1c521e9a07dc18f059e1ba4028918f002603ec23785ba834313d42b14193a11a030a0bfc107043a1bfa08dc563017d02ee14680ba81b7195c84c860d0e8502ee08d8242817302e43748322817302e42aa920d017502e604480b8817715540bf40b9817600cc2b180b90c2e104406d89f10245036e0c7829d0d42033e06693af20bd02ee01981db0ab6048c045805713e2036c874875d017604c489880cd21a6496a05cc18f05c61fac20f80b9019e0bec05dc39f0325000e09281970ac61fac001896b0176086a001c1970ac6000c0c787eb08ca017c4628a450eba32b400981310b16033413e8403066a1c5c28b836683271c9418e417f8ac6148c35381f1244905ee459817b02f20b7c3c2809902ae18a40c99165166505ee092802501121a9c59a89fb16650406236847308ee155429b800f0d3e0a9c0bd89e116da4fa41aa810b01da31fc6f88def0b7a344c6af81030a2604020bdc47308ee1a7c07e810a823b09ec51e86ec821731fc6fa8df10b8637b2080c4f3027a04fc83a88b681cf20ac40940438e92161c0808ba8801f04740bd810b008613a425f9229001e06840bd810b008613a425f88f107ae05ec08580e7261a1704068817e801f003c49341a182f60b5c085417f8ace27649eb897a801f003c9cb815d02f7003c4f0410b90ea042c02182cf06f2003c0aec6f10f9d047602184e91381042e007810b08960972085c2a5008501d61468074809f21a414a8815104627042d28f768087042c021804f0d3e1ee40ae826507620b7c35e863920d2415c08e415d8086042c007869f02f609940ae417b8f722b2c80f85be82bb003c0218179074e362208ec0bf04da0472085c04302f6013c007815d13c2150c0bf817902160d3a0bfc5ab238a18c40e786550426183c0c3415d82ba05ee0bd817f0086003c0d08ae508b1068616f802d0836185c0cec13b03fd05fe0bd804302fe02fc01690170e0505fe021817b05be11d4894417b80860e9c0078d8882bb))) (q (q (ReplayFast.packedGroup 6 0x73c09a83f118bd04d609a85a90a36114483641358bb21092099c00b11650316017937f018901163158045066d043e359810f0b85045ea2c8b3e821b16a42aa87c6820b32041c840d9805a00dc3f586288177018c32740a7827e050443b4061801e046a009d0f3267618cc053837f020a0364030903707ca004c28b846b20ce43fc53982190696171c9e24013814e4cec879837f01b240dc1f2810d020a1af4007809900260a3482480eb03d606a2009d0f322564cec00988b306ea22cc40780bb0856032c066802f08fe0592086c0f125d9036605385670fea14d4879933b014e13249f9837f0fea4d5c43e81050aae1af400780131166036405b8f59019606d205bc2a7016e019c1e940d981ee03e4078887d001e22cc093908d054e04341d7871f01761d0c06c8686821b1bd420691150175029e99d90f30d76272434c8863014d041699d90f30c661b04304871d24061ee207dc55b02f903ce07989c081eb1c8c3a240f3838e23aa063c5cf116502d638c868881170cd41d5838681070e74616406987ca0602031c0490ac500862b3802100d244ac228806308ca14d2039cef705463c02031c063043200840348013090e159c228853500e6158c90d89f3243101ee03d816680e7015405a40698042159c228876b00d2015401380b308da14d2034c069002601cc599406988a2162c01085670c621824901853480431c5403180690b16267401040698c321c541d380690d761a2a034c3a70e06018c03480131d3901a62288733007e4602010c70308a21dac39986a68027022c0308013002f077404d8ec70ad9004e22885670a6a022c0308013016a18fc063802110c6121c228846501ca48640344013811618fc0419037065a218c1f2856708a2162c33280190a6a004ca5e853f002e155c3ca83fd233a05a200bc4510ace14fc045863f0b16005c3368718802f11442b3808b010618fc06385350092162c3328019002652f42fc838910c640dc8058021090e48643f7846d043e123c27c90850c06467434f832907ba005c3d89039081e37645ee82591c09004e2c586790c2219cc2f68665003211443b5808b0c7e020c063886300c240dc196802107ca01240798013001a1cfc07285f9025a03d406280950e321dea07ac5df1cba0e22079c0490b16199400c84510ed6022c31f80c7004201842438ec726b203942d785f881cb0e343118dad04b22b9a063c39b240a482c304858a8107022c041912b0106022c31f858b0c12480c1d34083804243cc228808b00c202d43b5802700be0e9c2368082816b11a401680b380be020a010c08b004201ca045c70313921c5202cc9ff09b201643f6884280b31364005815702460a7c74e865700b2008c550844d0d620daa02cc43b23524a142cd4041878e0d6400e85570116031c5848e63210600cc017803120460cbc0588915016a2e2c02080f5075a0bd430884d306922b1a00ec087003a0e641d08404803b00741e283c710b2348c277844b00160e94459401d80b213bc22583590f72002c04580b30196033410580330062101400e80b10f5617aa00ec00b07be43f4459860501fa0e14a53948301ca1a7c3628547053e108c00e821681cb419474e40b380b213bc225835924de398c072928f016610141d180f30112488c14540f3880a0f7c1d184ef0afa1ee4005838501e613043d580fb026a0c34541843b166503ee291818e81e713bc2be87b90fea1a9c195844d051648543078407026a44f43b7405989de112c1ac808b00b203cca0380cb019a0a5c019878b045d03ce1ef835f03090106020825f078e03ca07ac041060203ce1998e96816b159c17c40b186561e4a057d247051902ae6c2879f17a1010e2fd81a7021e010a053c5ef0f6d024632980cb0622398a047cd2b1a5a355c6a28d4302723522046c10d155901ee12a8c1508c23bda039c58b13f616aa031c049074d017e02f80498dd201ec02486e90432006c0ba81430ade36242b38327156611844f740498dd2003c10c801b02ea388402482671576050c031856e80d31fbc38182a90e29017e007800b0f99006e005800f0e32004600d86190021006e21f80491c55004600787b90dd2099c715400b80d2021c02f86e90016003c039801b011a00440de80dc8023003c005805f0dd201cc00d808d0022023c1dc90a0811f003c005805f0dd201a400d808d02de050a046d21b22461fbc7f18b32803701cc02f85a700360044374800b001e01e40de8e6d011a0d3c24385ab0c6e21aa046c05f0dd202c4039c00b0036017c03486e9001e065c133807300f202d43e140798cae15ba039c7b507a20fa40a1407192ee2482034c37b002201c498f806880e3002c852406980be003c374865703be0dec00d800b003e09c42d9806909c24dd2031c567064d006e008805f0dd2003c024801b06fa0dec0ef82c10cae048c94292a725761c4a00dc01b00be0124374800b001e195c192806322861bc403885b30c8a3afa038cf431d8608f4780406383920044a22932f16b5006e043801100be1ba400781c30246195c99c886313921c54047401180be00442ef81c52369004600d805f0dd20864008806308a20f84005800f0c32408403883fd00e616742c5825f24360a2a039c665003217e40998795061209da038c451204620ec184859d04ee17e200dc7ff00be) (ReplayFast.packedGroup 6 0x9ec858909280b3005c0138123097611f201cc0270536005400385670a6a017c010803900560d5c35f846d085a049402c80cd072a05ea02cc1dd253219d433783f88073159c00387f9004e0a6c00a853f0a6a1a6c00b80210d7200943ae90e9003a018401c80cd0ad100e635c81dd0aae159c02f8a630796165c403813109f239dc8ff8b4d042a2a0c0c0401d804e048c260847c802f001c01080270ace0a6c0a5922321a6107c30692fb0c261afc00b853508e6009409181250eba037c25e8015019a298c8b7925a802f001c0a58021004e107c2a8860d0afe145c00b842b0f961b6c8ef8204802f001c0a58021083e17b42f486ed0aa2145c30690d303f1001e00380270aaa10ac3ba87cb0f921b5c2ed80171d061b6c075807723be444200ccbed1bd6383c1018e44800f009c14d800700361ee427785ef024603ac0108023024a00740138019016a439423583568033218c7ff87f4800f1c6402f8021004e0a6c0118019031e063409783df012a077400385eb122a0a0c11791a92125001e01385670046017c00c818f24821a1414d818d03ba0f7c09787eb0116008445980250a6a160400381250072038c067916507fa0ed413e805880c3218c8598356800f008c02f818f012a490401380250bb601842b385350b020a6c0c681dd07be04bc010800724463a2409583c7242d001e3ac800721250186013846f21ca0d5a00cc08b00be009c2b38061003202cc0ab80250dae176c04d8385014246dc51780a90db63a2423788632125026e0ab86e31165006601380610042159c33285eb0f522454921843b0032079c05490b10dda035c517802b0232026c1729093050618541fd867b20a611b40ff409b878e017c12d80db28020e14275835080c3022c0108123024a018404d808901620cec330409b813602ce92086f101fe007a04dc02700be055c012840080c3022c030868524821892045c021004e0a6c2b3844b0b9a1e8c1ca85eb0049018602f86252482055c063867c80bb006c013846508d61e42011c05d0afe017c822855b004e12ac56c946301d229bc06984c708de11a45bf81c10116008c2368d1320d613fc6f6405d804e017c2db869b09562b64a3180e914de11b423b808b00461d3a01cc05d00be005c3f591f1004d005e01c82df0c9e183400b814b0b71005e00b80610d36009a030c02700ba017c3f591f0802f048c16f864f0c1a009c98583010a4e015c00b85f880bb193c0138275029647c202dc7eb031a16e417940038006387c2a7805a80731b5c741400380062f8401384770072377412b8e208073009c6f884770ac238847518db5230e102484e4023823e1fec0c74003804e0194030805b013600e4091812500ba02cc35380030112076c100802301722d1457640b380ca048c02b812500be445c059803123c24fe44018b4507f64802059c065053d017602e8d64807301746b2806100ca0b7c3278065000e183414f80390042107a04dc06100ba026c0708065024a048c6b28201016603ec018829e8167017c2e283868137026c030805d017e038407680b300be0e1c1c48065066a3b1414f823f16462d147ab40ed80ca35942f0812305f60072070c05d00c2026c88b8d70817f019409240b39af608fc6bb409b9e0609647dc4003804e022401185550172186c001406180be22cc02e8d6500ca048c09289f10349017602e805b033e37c202ecddd00ca092c6da922f0136092c6da806500ba0664030409b849636d40af806500be0b7c90a81a71165018602f8d19061a056202ec0ed004d016e02f88b2808f28f435f402b8246009c3c085be802343fc008402780ba195c023805b0036009c08c94d2804f017432b805b00361af402f802719d600ac070405b804e01bc023c219017e017432b8063008e017c31882912406016c260860901be12ec360851724260bf400a809b0e8200bc15c405d817e017400d85170432018c013805f068a0a4428c874122c101762b78027804e1452023c05f0b52046a013c0bf00be07ba00dc7b91c56006c23682c7003611cc23b8e3f1926383c0878dea80370044090801b081638ac21e802707d5006e71580110242006c09d82ae803704ec00881211c56006c05980fd1eca33cc023805d07de1ebc84a865700c2142429284290c4e3e2200dc01123ee38ac090848f15ca3bac73f81350492006a09ac011091e2b948fb8e7f1dd6445c11a8eb88243017c291811a816700441d9805f0ac617bc1ae8456804f102c3dc84770b1d006e79c843d1e59004609a801b1166009c09a80111ae21ee42c781e500aa46648a88dfd0336348a013c0bf027e009c26080b30d8628ac36040b3802215da013c135027e04840138055016504fe2c78011826a004409dc13b0b5217dc745413b80c602fa008c1350022021409ac135027e190c1048bed0092190c10c845b08c23dcc5c38141009204ea0a0c4410ac504fe09c8c69027e41b43338c3c827f04e46348135143e316410c813f0e5a18340a3413f826a1144024813e827338ac09c814108aa383a0a0c449026a0864306906d02822dcc0a3c0490e2a17e432b81a116990506024906d08a204fe28e853e8273115409a8049083a04e409dc8b30e520ac209cc1350092158c5cd82090432110209ac171039e04d409c813b1f72117c634413b88c6117462c413982e2)) (q (ReplayFast.packedGroup 6 0x21a420f86a70b5a088a022c0270a6e005400788b3004a006c2b381d908960ba488c84e3017a02b409b86bb0d72298c0228353071242340a4867f0d4e050c20f85550bda278427d85970eca12f45d68050808b005427186b90d76009417480ad089644641e78027001e22cc00d8045211a19fc35392230b0a0a2a022c0010036003c34287ad26e62eb48f34027802a006c3dc86bb05be218c74e40158002003c00d8045004e1dd40f487c10b7e112ca5b944b02aa0052023c001070e047c378818f0106019c0d940278036009c01c8add1d39009e00080450aaa278429b80470072003c45980250ace0dfc23584c921d652dc02b804b20de0f3c026805102c6356c013405180022092026c001001e22cc02280470a6e15544f0846b0072009402584c9296e41bc1e7856721d6015c1bf801b00ce01345ec404b808a11ac3fa84710036012a026c81b02c6009a025c00109de41a435e814e808f01142ab80930e7a11ac38e40458002011c0228039004a159c3dc86550426183c14685db10d5011e022837f0072003c012801b00c619543078675008e43fc33f852100962a0c0c08012809700040128557078e4d4432e404780720114894801b00dd0116012801b008a15bc0a98093001e22cc3948c030d69011600d817908320004a5b85be8073006c2f48695008a00e4149843300c61a42022c0010d2a17a400d937b27c252dc20f40398002159c3178631098a1324875858d296e124474980ba804b000400d80250d2a00bc413803904f61ce435f84c90c9652dc749823880730004012802f104e1a542f8801b0ace11448ba87770c6210b4031807a805f1a542f8855701261b04325827b07860fd2012c0250532006c01280010ca6537a012c0010036159c0128021005e084c35e86b9007205e43098237083e52dc26540398002003c45988270036145c022855513c200e40dc8823154a377443481e3102900e60008567053a0f346ac877c805f000400d8827004a008400788b30ace00bc28b803927c6032c1178045211a123443586bb1d3901161c4801c8073000483488691bba378c24d8c7c805f000400788b3104e006c0178047007206e45ec8ddf0356013a01cc00f116647ec0228151029200e44f091f1148a1204025830d0a8a000460a808d00e9012e0df8ed4808f000400783890d0a1eb476d82ef108501168fd81510a0a00e615a850a805f0004015c0990195009630c8001104e006c27180cb03720a5463e40238ace28f430485f52406414a00ec0010d0a1eb476d8c0d00ce210a00dc001001e4cfc042801b0032008c4f0801d08da132485986950f6e12342b386e511660194012940f21ea00ac0b1881b005e0004007808508ee3712017c001001e021499f8567003a11b4372802308ee13243db848d21660094a07800f07120a741869092805700041e78537004e206c6ae402793c2003c45982790b6a009c4f085b503fa1d9c3aa81ad036204dc153811f2516454c1a6402791660d4c2d840258002003c99f8085003a11b42b386e508e60004264918b09de1ae41118b9510d1008e000800f267e021400e846d0ace462c2ab853e803b0004007801d010a10bc9ac933f172a00040078085003a01fc21793590b561ee499f85bf000221a435c8222803b0004007933f0b75006e000800f27d20214028835500fa10ac16c855516dd00662aa93d0802f112c3e84015948a1002006c0010b2616542c691310d8e00cc788400780661c82002c0010109000e2da81630a8a04f42d18343071604149d686fb06b500060008017000e000c00d87b91c56048c3c8801900ba1adc3fa40038006001c000844b0046155c49389c100be22cc47883bd06e6295c0794003802e001c01387a10eea1aec1444001800e159c29a8027000211ac43e802300be0084459869b0a7e155c23b8125012e0a6c35e80250eba270444f8003000a0054326864b0d763f9c2fa86430a6e0dbc00686d905da1b9c91483f2801b22cc4ec889f06de39441b7870f0fe63fcc1e04005800e009c2b38535000211ac14d887d15d214fc35e8477024a005c010828700620f62000c5670a6a000c00380270d36005c02f802111660a6c000800d00ee11fc1198125003a01640238031005e13ec2b980e50b2d000e2b3802701be12348dd81228003001c2b3853f0a6a009c01c805908da21f4002802b0d7242cc003869f004e03f400184270f5e425400b800119c638dc7028dd11c2a125c02240018096000466d90131bb5000600082411b95000626e8001092e3392025cdff1bb2137466f4005800e1a7c01380fd0ace14d401c805908da000c21387b1207221f400b8021097a046435f804b0116520c84f90b104d601340028dd904823722002c0fd000e1a7c00b8003004e109c3d89039009a001463e824118f5013670280051911012e0038039097a1afc2b380590232009c29a846d10fa164c14d801503ba1a6c0108061000e1afc01380fd000621f400b829b04d602546ff8dd91c0a38240fa824d009a012c6d88dc91ac2210413f806d04550256003869f004e03f400184270f6240e414d802300be001463e8c8d190607d4281804b18de32b46394005800a228470a408b800e1a7c01380fd0ace14d42368003002e022c1358e0b1c320014647408b800e159c29a802708da21f40108061a562) (q (ReplayFast.packedGroup 6 0x159c00484510e3214fa025c0491165011e00084948087002403c403d80121e3a01cc0090e4d00d6004933680631554218402f80124392015c55521f5008e0248022804f1b3490e40258012195a00ec001089d006e1ed8160802b08845f4401380020274073886880230bc41d286850016055c50c400f814e0f52006c00127d20d52004c02100121a64006800f0aa64122007c0010012003412f8311001e22cc00a80f101ee00440118013003a1af4181801a803b002400a86990ace1eac29f40138012112c0c940118002002407b80f1001a0cc4188904d001e22cc00a86990d86464428b82130cea155400881930012003c00981150796006e1c4804c80272784007804680230004004825f001e22cc9f4914d00fa4e1c1db87a507120072006c001001e22cc00a853700121a642b380110126003406880f90036032c0128353004e019404293e9002615541aa84c513c2120c08b8823007a51f45168a29190631cc089891d0b4213cc28880f4804f002400a86990022024c0078025070e0e2400680f9003622cc01389e11d3a0004065800f11660ce4834883510d2208c40b8163014631ca013c5550ade054c10c8143006a1ca43b8402580020044007801b019622cc012869f21e62bb48348375021500960008015001e22cc00486990022024c00680f90036032c00e80f7289a453418d909f0d7d0076000800f009a0404042401b8002002400680f701e20044007801d003607cc2de914d247e43ca00dc001003a112c0ec8009001a03c407c86990022024c00788b3002a1ccc37a94351cea1a9c00d80010d8e0c5406a90b6803b112c004800d01ee03c434c80110126003c8468388801b002434c8015001e13240068013800211b4042400d8002002400a9045001e1a64264867f0ace132c2468011012622cc0098e7501960324006829d00370a1401286b48027000400490450d32464c00880930026174c3c183970565004e000800f1166041c1ba804e80230004007801500121a6401180112326132423586310caa183c30492b907ca0acc3c180cb02fd004600a80090d3203c407b801b0026009c00e80110e390076000816b001e008c459851720d2007484680ca804f0004009801b001203dc078800f002a008c34c83870712009c28b908d0101009e2b3853f0e3a11ac01a8aca8027000400a8009003603dc078800f0046190c34c883510d2004c1c480270e3a2fb423590ff0271009e00080090a2e1af484680cb04e63bbc11140138002003c459801506ea21a40118aa9004e145c01586bd002500ae10c906d05fa1e22009c00f002a0dd401184710a5e3d5c0094027801e005401180090d321c742358772804b15543f5402380020c7a00dc55700121a643608015005e008a00ac009208a00043dc8557002a002434c800f0036097c0128a95289a01f49ac9387051a0e2435e92990cb21b2c12240258036009c3dc80250056091c109402b804a002400d869923221f0400087b90aae002401383310d324d4c00788b30ce20054895842b0caa203c5a18388804f002434c85671a5219dc01540258f72002434c8567004a1af4013802b8b1644ac8ba40278f72009435e89e1001e22cc2a280270f72006c2ab8009001e049c1c3818f02e5009e00087b90aae002400d833114c6003c459867104be1a642df8df306060e22012c0090d32003c35f8179116607a406c90588037009400d800f1166009c2a6854528262782013c025003605e45768be31c5a094c6db401b80121a6400d80d10b7d006e000800f010a009400d846900aa4d642d588b30f72155c21589e10a8a4fa41aa80650012464408e802728fa0dd408b40278a8a1c340398ee3099a126448e401b8002002434c800f0035009600486990f820004007802508de0212012c001001e1ee435e912b0b1622cc2ab8015004a19542a684450a16183c0b5883510d209bc6da84971cf10096000800f0f721af4895858b116610ac4f085450056000400788b3199a061c43491e10f361fac02140158f72002434c80150c621f0200ac00100121a6400780150c76006e16f84c90626021200ac557002a002434c8567001e006c1b484c50452451c1c3811f0591006e0008557002a17a42f8856700121a64007863f085a10cc21b8085043205e42df84bb00b6525c0ff8069070d005682280098012156c00780150e8e155c04383e326ce014c3dc85c50bca4bac031822d08ee3a2442640159382009400d810923660052012c009007623c200dc01b0002002401d8815000200547678a3a8037000442a4015801e22ca004c021004a00e400a80090aae0f1c013804b0b5a016400d8de90002194c04880310ead006e000804b004e006c01280390012194c2ab80150b5a016402e806308e2278400788b3256e0a340488881161220b4117941b104a058c02f896f03461a14421808e80bf00043788271015501762aa82c305a501662ab92030c1e2c32025c001004a00242ab86c50cea005400d804b0d4e022420f831900a3041c022404b802a130400485570036506c022c00110e90026012800f003622cc0138045009601341e5801500720022026c001016d012e0228027002a00e4007802500360e241e58009801208bc74e80010ace1aec2d6853f26a2462c008c46b00210026000800f001219fc58490690fce) (ReplayFast.packedGroup 6 0x180b90002012a001c13300030004001855513c2001c0ae4003804a1924035800517c9000600180010bbe001c0cb8009000a18a41d380a3012500261d3800307c64da43fd8005000218a400385df032e024c0508085006606440bc87430049001e00380030002177c0088994800f49040014001800201ac00280070432010c5f089ef222a00dc943872909da0c3a003c00100d615340028be280030014007800300120004920800a8003001c02280010012001434280148013000c0cb855f02ae000c73681290ff6015c0cb800d00120014007c555028900260018e6d02521fec02b855f000a065c00489b9001e009435385230311003e0018197001b49040c840098006157c003c19702ad00160cb80910006003400280070026005c004899b00164d5431040098002001c00680130012088400780230039005e0008007001a004c00480170036008c00c8221003b191c0308f128033004c00b8007001a0064001401b801a000c003800f0033266c005400f8002000c2ef80070a9e00340cb800e802f000400180130bbe001c2a7800d000a065c2aa8017001f08840078d4c802f065c04880070006004c006899b26aa0f140028017005a1b5417380310ddd005e01a8007032e02449aa80050aaa01f402a83930c6a0e9c2a7800901660ea2009c007032e000c002809f013600a405880b512de034c005400d801a00140098abd0d96525c14440138006003437886cb0d0a004ca7c896e8027000c0068685078a1bc4365800706822c1c19e91fe801b001c0cb8013001a000c003801300162d943424013802600142aa8697000e00140cb81ed0055004e00183df1fde1a12005cdc1000201c2002c197000900260008069000f001c001855f0022000a003c0030ff6065c003800501621ccc062400780061fec2af835907c64da47368197000a026c058808f005a00240378007012a02ec645400780061fec0cb80051cda026c05883e326d2023c016820d214641140034009800639b40cb89951f9a08348518007851200bc3ba40038002000c026800900d2000402f80071235000e01d800311e1002600188df089600f2003c07b1bb9000e00189c106e6017c5cf400380b6020c8d9400180f2000422580030012002c00384ef0026478c02c4013803a1a042258487095e058c2a2850903b207dc09b8013151a17e406684f1025a009c954908f037635b400f842f0ea61bec0d78d62802732b47fc842f0e05001e0058509003a07dc00980070616014a003c00702c6177c14e8685130a35b2009c00b02c61514284844b03ee04dc00980170032019401481ad0ea63fcc59f80d103d23594236807f0f6e31cc246806c803307dc00585090026005c0b18045177d005e00e87eb008e04a400b4013801616d42a281370036001c0b18509003a07dc1e78013031e1fac6568b07085e015c3db84c90b26122c0278075014e107c37e4013889607a46b2807b1366268402283df07fe2efc04384f68017112c34d89e08013000400e88b280030004478400380f20094001400786e6017c3ad40038c8a02f47104001801207840008003000e018c1d38002800f0e9c10c848708a22504024800b0086037421a921900a227bc55980070111002e22880bf230200fc2d5400383c201dc06180c91909000600481e10002000c02680768007000401c89e10002000c00082b70b6a2ff40f081d70032002c00989b300f6321200cc05d0b4a02040458c85145a322c3b084930af1002e1eb809d12a6168c04c4003809a01ba000c01900020adc2d580970e2a11941d34001826600840a6895900ce002c0f08001027a000c2a789e10aaa34ca010c019001607840fb810d13c2031c526401993b202040f0807700de02dc66b8cc500f60532004c021001202bc4ec800b116607840fb80810032000c4f08555085601e4054807b011a321200cc5a5001622cc0f081f707c200644f081630a8a0db44ca8fcd27b20ddc02080c0803302941f0825f078e002c215807300320ab4871833f076901ce12f83c701560104056851f00e500260108009015f02bc4e04009801622cc1e381e1019e415c06a80cb0011035603580c917c1033e021800b000902be1f6805907ae28ec459879700920fb402c854b1c69014638183a70086014425480af09d9031620985aa815f0dc44f7400180020312004c009015d01060008040808b044402240cd8ace03ba065c00122ed032600484d50089030600080c0818f000417540c38002160a05fc001091102f62708044817700041c740b980121f3205bc0090ae902d6000856a8167002448a40b180024e8a056c56720a502ae000832e8153002495140a5814a0112053c00921cd028e000818a81430004a0c409f80022db204ecd4f0089026e000866a813329f402240978012334204ac009049d024e8348044812300049f4408f80025132046c0011cc5022e5088044811327a4022408780024662042c00120dd01f6000807c81070b5c0224081813e011203fc103008901ee26d804480f300244f340778002032a03ac0090d3901ce004867a80df00242f5406d80020322034c0091249019e16a804480c30b6c022405f85ba011202ec00913ad016e00489bc80b3002438c404f83b2013a029c0470b79013e80580c2809b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31024 : (runProg 6 (evenMask 217) (s31024,get4 s31024 0) p31024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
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
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h62 h63 h64 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R (R (R Z4729 u62 62) u63 63) u126 126) u127 127)
  have u81 := (R (R (R (R Z4730 u62 62) u63 63) u126 126) u127 127)
  have u33 := (R (R (R (R Z4731 u62 62) u63 63) u126 126) u127 127)
  have u97 := (R (R (R (R Z4732 u62 62) u63 63) u126 126) u127 127)
  have u42 := (R (R (R (R (R Z5852 u62 62) u63 63) u106 106) u126 126) u127 127)
  have good : Claims4 f s31024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z767,Z5988,Z767,Z767⟩,⟨(R Z1654 u88 88),(R Z6810 u104 104),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2529 49),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4957,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1138,Z6206,Z1138,Z1138⟩,⟨(R Z1870 u104 104),(R (R Z6936 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2784 u126 126),Z7532,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z356,(R (R Z5234 u63 63) u127 127),Z356,Z356⟩,⟨Z1335,Z6416,Z1335,Z1335⟩,⟨(R u42 Z2152 42),Z7158,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u60 Z3062 60),(R (R Z7665 u88 88) u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z554,(R (R Z5597 u63 63) u127 127),Z554,Z554⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z6620 u104 104),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),(R Z7339 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3570,(R Z7758 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4775,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z936,Z6032,Z936,Z936⟩,⟨Z1765,Z6829,Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z263,Z5015,Z263,Z263⟩,⟨Z1187,(R (R Z6300 u16 16) u80 80),Z1187,Z1187⟩,⟨Z1956,(R Z6975 u88 88),Z1956,Z1956⟩,⟨Z2841,(R (R Z7570 u88 88) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5302 u63 63) u127 127),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1360,(R Z6460 u88 88),Z1360,Z1360⟩,⟨Z2223,(R (R Z7200 u16 16) u80 80),Z2223,Z2223⟩,⟨(R (R Z3316 u124 124) u126 126),Z7688,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z574,(R (R Z5679 u63 63) u127 127),Z574,Z574⟩,⟨(R u93 Z1489 93),Z6704,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R Z7382 u64 64),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3644,(R Z7786 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z996 20),Z6064,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1821,Z6849,Z1821,Z1821⟩,⟨Z2626,(R (R Z7480 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z292,Z5090,Z292,Z292⟩,⟨(R u20 Z1207 20),(R (R Z6332 u16 16) u80 80),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u103 Z2022 103),(R Z7009 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7607 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z5453 u63 63) u127 127),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1402,(R Z6504 u104 104),Z1402,Z1402⟩,⟨Z2249,(R Z7247 u64 64),Z2249,Z2249⟩,⟨Z3384,(R Z7709 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z605,(R (R (R (R Z5752 u62 62) u63 63) u126 126) u127 127),Z605,Z605⟩,⟨(R u29 Z1506 29),(R Z6767 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7409 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3735,(R Z7813 u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4867 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),Z6120,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,Z6869,Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R Z7505 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z331,(R (R Z5147 u63 63) u127 127),Z331,Z331⟩,⟨(R u29 Z1255 29),Z6368,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2049,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2049,Z2049⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7644 u88 88) u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z518,Z5538,Z518,Z518⟩,⟨(R u60 (R u20 Z1422 20) 60),Z6560,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7297 u16 16) u80 80),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3458,Z7738,Z3458,Z3458⟩⟩,⟨⟨Z671,(R (R (R (R Z5862 u62 62) u63 63) u126 126) u127 127),Z671,Z671⟩,⟨(R u93 Z1581 93),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z7428 u16 16) u80 80) u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3811,(R Z7841 u64 64),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4750 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R Z5998 u104 104),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6815,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2549 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4965 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),Z6226,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1906 109),(R (R Z6940 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2791,Z7537,Z2791,Z2791⟩⟩,⟨⟨Z363,Z5248,Z363,Z363⟩,⟨Z1345,Z6424,Z1345,Z1345⟩,⟨Z2189,Z7177,Z2189,Z2189⟩,⟨(R u60 Z3072 60),(R Z7669 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z558,Z5608,Z558,Z558⟩,⟨(R (R Z1465 u84 84) u124 124),Z6630,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2320 109),Z7344,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3613,(R Z7768 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R (R Z6041 u16 16) u80 80),Z980,Z980⟩,⟨(R (R Z1791 u33 33) u39 39),Z6833,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2590 49),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z276,Z5042,Z276,Z276⟩,⟨Z1193,(R (R Z6306 u16 16) u80 80),Z1193,Z1193⟩,⟨Z1969,(R Z6984 u104 104),Z1969,Z1969⟩,⟨Z2847,(R Z7575 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z434 65),Z5420,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z6470 u88 88),Z1381,Z1381⟩,⟨Z2235,Z7210,Z2235,Z2235⟩,⟨Z3320,Z7692,Z3320,Z3320⟩⟩,⟨⟨Z581,(R (R (R (R Z5707 u62 62) u63 63) u126 126) u127 127),Z581,Z581⟩,⟨(R u93 Z1493 93),Z6724,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z7395,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3651,(R Z7797 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4840,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u20 Z1000 20),Z6076,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1825,Z6854,Z1825,Z1825⟩,⟨(R u60 (R u20 Z2648 20) 60),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z296,(R (R Z5100 u62 62) u126 126),Z296,Z296⟩,⟨Z1211,(R (R Z6342 u16 16) u80 80),Z1211,Z1211⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7015 u64 64) u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u49 Z2895 49),Z7615,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,(R (R Z5463 u63 63) u127 127),Z491,Z491⟩,⟨Z1408,Z6524,Z1408,Z1408⟩,⟨(R u42 Z2255 42),(R Z7269 u104 104),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3395,Z7715,Z3395,Z3395⟩⟩,⟨⟨(R Z612 u80 80),Z5775,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),(R Z6771 u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2457 u16 16),(R (R Z7413 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3758,Z7818,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4875 u63 63) u127 127),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1091 u81 81),Z6146,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1848,(R Z6873 u64 64),Z1848,Z1848⟩,⟨(R Z2755 u62 62),(R (R Z7511 u64 64) u88 88),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z5164 u63 63) u127 127),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1292 93),Z6382,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2053 u39 39),(R (R Z7080 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u60 Z3009 60),(R Z7649 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z536,Z5545,Z536,Z536⟩,⟨(R u20 Z1427 20),(R Z6570 u104 104),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2297 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3464,(R Z7742 u104 104),Z3464,Z3464⟩⟩,⟨⟨Z696,Z5954,Z696,Z696⟩,⟨(R u93 Z1593 93),(R (R Z6790 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4756,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z908 u17 17),Z6006,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1750,(R Z6820 u88 88),Z1750,Z1750⟩,⟨(R u113 Z2553 113),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4979,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,(R Z6246 u88 88),Z1146,Z1146⟩,⟨Z1925,(R (R Z6944 u16 16) u80 80),Z1925,Z1925⟩,⟨(R u103 Z2816 103),Z7549,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z372,(R (R Z5267 u63 63) u127 127),Z372,Z372⟩,⟨Z1349,Z6436,Z1349,Z1349⟩,⟨Z2207,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2207,Z2207⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7674 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z562,(R (R Z5648 u62 62) u126 126),Z562,Z562⟩,⟨(R u29 Z1472 29),Z6648,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),Z7353,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3618,(R Z7772 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4809,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z6046,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1799,(R Z6840 u104 104),Z1799,Z1799⟩,⟨(R u113 Z2604 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z284,(R (R Z5053 u63 63) u127 127),Z284,Z284⟩,⟨(R Z1197 u88 88),(R (R Z6316 u16 16) u80 80),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1973 u104 104),Z6989,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2856,Z7582,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5429 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R Z6484 u88 88),Z1390,Z1390⟩,⟨Z2239,(R (R Z7230 u88 88) u104 104),Z2239,Z2239⟩,⟨Z3339,Z7698,Z3339,Z3339⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z5723 u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3690,(R Z7803 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4855,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1004 20),Z6084,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1829,(R Z6858 u104 104),Z1829,Z1829⟩,⟨(R (R Z2676 u84 84) u124 124),Z7494,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z300,Z5118,Z300,Z300⟩,⟨Z1215,Z6350,Z1215,Z1215⟩,⟨Z2041,Z7024,Z2041,Z2041⟩,⟨(R u113 Z2933 113),(R Z7633 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z502,(R (R Z5479 u62 62) u126 126),Z502,Z502⟩,⟨Z1412,(R Z6538 u104 104),Z1412,Z1412⟩,⟨(R u60 Z2259 60),Z7278,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3427,Z7720,Z3427,Z3427⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R (R Z5788 u62 62) u63 63) u126 126) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1553,Z6777,Z1553,Z1553⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7417 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3762,(R Z7822 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z174,(R (R Z4899 u62 62) u126 126),Z174,Z174⟩,⟨Z1111,Z6180,Z1111,Z1111⟩,⟨Z1858,Z6910,Z1858,Z1858⟩,⟨Z2770,Z7517,Z2770,Z2770⟩⟩,⟨⟨(R u103 Z342 103),(R (R (R (R Z5192 u62 62) u63 63) u126 126) u127 127),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1307,Z6392,Z1307,Z1307⟩,⟨Z2083,Z7123,Z2083,Z2083⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7654 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z543,(R (R Z5558 u63 63) u127 127),Z543,Z543⟩,⟨(R u60 (R u20 Z1431 20) 60),Z6580,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u45 Z2303 45),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3498,(R Z7746 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5972 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1628 u64 64),Z6796,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2512 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z931 u81 81) u84 84),Z6020,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R Z1760 u97 97) u106 106),(R Z6824 u88 88),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2557 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z249,Z4991,Z249,Z249⟩,⟨Z1155,Z6286,Z1155,Z1155⟩,⟨Z1937,Z6952,Z1937,Z1937⟩,⟨(R u103 Z2823 103),Z7554,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z380,Z5281,Z380,Z380⟩,⟨Z1356,(R Z6450 u88 88),Z1356,Z1356⟩,⟨Z2217,(R (R (R Z7194 u16 16) u80 80) u104 104),Z2217,Z2217⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7679 u88 88),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z567,(R (R Z5662 u63 63) u127 127),Z567,Z567⟩,⟨(R u93 Z1485 93),Z6664,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z7370 u104 104),Z2329,Z2329⟩,⟨Z3633,Z7776,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z992 20),(R Z6054 u88 88),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1815 u97 97),Z6845,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2614 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z288,Z5062,Z288,Z288⟩,⟨Z1203,(R (R Z6324 u16 16) u80 80),Z1203,Z1203⟩,⟨(R u103 Z2015 103),(R Z7001 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2868,(R Z7596 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z5442 u63 63) u127 127),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1394,Z6494,Z1394,Z1394⟩,⟨(R u42 Z2243 42),(R Z7235 u88 88),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3359,(R Z7704 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z595,Z5743,Z595,Z595⟩,⟨(R u29 Z1501 29),(R Z6756 u104 104),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7405 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3715,(R (R Z7807 u64 64) u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4862,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u20 Z1008 20),Z6094,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1833,(R (R Z6862 u64 64) u104 104),Z1833,Z1833⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z7500 u64 64),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z5136 u62 62) u126 126),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u20 Z1219 20),Z6360,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2045,(R (R Z7068 u16 16) u80 80),Z2045,Z2045⟩,⟨Z2946,(R Z7638 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z509 u106 106),(R (R (R (R Z5508 u62 62) u63 63) u126 126) u127 127),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u20 Z1418 20),Z6546,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2277,(R (R Z7293 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3451,(R Z7731 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z5816 u62 62) u63 63) u126 126) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3767,Z7833,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4920 u63 63) u127 127),Z182,Z182⟩,⟨Z1119,(R Z6188 u88 88),Z1119,Z1119⟩,⟨(R Z1865 u104 104),(R (R Z6932 u16 16) u80 80),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2779,Z7524,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z5220 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1327,Z6406,Z1327,Z1327⟩,⟨(R u109 Z2128 109),Z7139,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3055 60),(R (R Z7661 u88 88) u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z547,(R (R Z5583 u63 63) u127 127),Z547,Z547⟩,⟨Z1442,(R Z6608 u104 104),Z1442,Z1442⟩,⟨(R u45 Z2312 45),(R Z7334 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3531,Z7751,Z3531,Z3531⟩⟩,⟨⟨(R Z745 u16 16),Z5980,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6805 u64 64),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7441 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z771 u80 80),Z5990,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1655 u80 80),Z6811,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2530 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z191 u84 84),Z4960,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1139,Z6210,Z1139,Z1139⟩,⟨Z1871,(R (R Z6937 u16 16) u80 80),Z1871,Z1871⟩,⟨(R Z2785 u126 126),Z7533,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z357,(R (R Z5245 u62 62) u126 126),Z357,Z357⟩,⟨Z1336,(R Z6418 u104 104),Z1336,Z1336⟩,⟨(R u42 Z2156 42),Z7164,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u60 Z3066 60),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z555,Z5603,Z555,Z555⟩,⟨(R Z1462 u124 124),(R Z6622 u104 104),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2317 109),(R Z7340 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3572,Z7760,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4782 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z941 20),Z6034,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6830,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2586 49),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z267,(R (R Z5020 u63 63) u127 127),Z267,Z267⟩,⟨Z1190,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1190,Z1190⟩,⟨Z1957,(R Z6977 u88 88),Z1957,Z1957⟩,⟨Z2843,(R Z7571 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z5308 u62 62) u126 126),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1368,(R (R Z6462 u88 88) u104 104),Z1368,Z1368⟩,⟨Z2224,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2224,Z2224⟩,⟨Z3317,(R Z7689 u104 104),Z3317,Z3317⟩⟩,⟨⟨Z575,(R (R Z5697 u63 63) u127 127),Z575,Z575⟩,⟨(R u93 Z1490 93),Z6714,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z7383,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨Z3645,Z7788,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4836 u62 62) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z997 20),(R Z6070 u104 104),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1822,Z6850,Z1822,Z1822⟩,⟨Z2628,(R (R Z7481 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z293,Z5091,Z293,Z293⟩,⟨(R u20 Z1208 20),(R (R Z6334 u16 16) u80 80),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u103 Z2023 103),(R Z7010 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7610 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z480,Z5455,Z480,Z480⟩,⟨Z1403,Z6510,Z1403,Z1403⟩,⟨(R u60 Z2250 60),Z7254,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3385,(R Z7710 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z606,Z5757,Z606,Z606⟩,⟨(R u29 Z1508 29),Z6768,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2435,Z2435⟩,⟨Z3737,(R Z7815 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z139,Z4870,Z139,Z139⟩,⟨(R u93 Z1077 93),(R Z6124 u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,Z6870,Z1838,Z1838⟩,⟨Z2731,(R Z7506 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z332,Z5148,Z332,Z332⟩,⟨(R u93 Z1281 93),Z6376,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2050,(R (R Z7076 u16 16) u80 80),Z2050,Z2050⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R Z7645 u88 88),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z519,(R (R Z5540 u62 62) u126 126),Z519,Z519⟩,⟨(R u60 Z1423 60),Z6562,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7298 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3460,Z7739,Z3460,Z3460⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5865 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1582 93),(R (R Z6786 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3816,(R Z7842 u64 64),Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4751,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,(R Z6000 u104 104),Z776,Z776⟩,⟨Z1712,(R Z6817 u64 64),Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4970,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),(R (R Z6234 u16 16) u80 80),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6941 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2794,(R Z7538 u64 64),Z2794,Z2794⟩⟩,⟨⟨Z365,Z5249,Z365,Z365⟩,⟨Z1346,Z6426,Z1346,Z1346⟩,⟨Z2197,(R Z7180 u104 104),Z2197,Z2197⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7670 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z559,(R (R Z5623 u62 62) u126 126),Z559,Z559⟩,⟨(R u29 Z1468 29),Z6632,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z7346,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3614,(R Z7769 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4802,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z983 u81 81) u84 84),(R (R Z6042 u16 16) u80 80),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u103 Z1796 103),Z6834,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2591 49),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z277,Z5043,Z277,Z277⟩,⟨Z1194,(R (R Z6308 u16 16) u80 80),Z1194,Z1194⟩,⟨Z1970,Z6985,Z1970,Z1970⟩,⟨Z2850,(R (R Z7577 u64 64) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z440 65),Z5422,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R Z6472 u88 88),Z1383,Z1383⟩,⟨Z2236,Z7212,Z2236,Z2236⟩,⟨Z3328,Z7694,Z3328,Z3328⟩⟩,⟨⟨Z585,Z5711,Z585,Z585⟩,⟨(R u93 Z1494 93),(R Z6730 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3668,(R Z7798 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4847 u62 62) u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u20 Z1001 20),Z6078,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1826,(R Z6855 u64 64),Z1826,Z1826⟩,⟨Z2660,(R (R Z7486 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z297,(R (R Z5101 u63 63) u127 127),Z297,Z297⟩,⟨(R u20 Z1212 20),(R (R Z6344 u16 16) u80 80),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R (R u103 Z2027 103) u104 104),Z7016,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u113 Z2921 113),Z7618,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z496,Z5464,Z496,Z496⟩,⟨Z1409,(R Z6530 u64 64),Z1409,Z1409⟩,⟨(R u60 (R u42 Z2256 42) 60),(R (R Z7271 u64 64) u104 104),(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3399,Z7716,Z3399,Z3399⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z5778 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),Z6772,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7414 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3759,Z7819,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4890,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1095,Z6148,Z1095,Z1095⟩,⟨Z1852,(R (R Z6886 u16 16) u80 80),Z1852,Z1852⟩,⟨Z2757,Z7513,Z2757,Z2757⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z5181 u62 62) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1293 93),Z6384,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2054 u39 39),(R (R (R Z7081 u16 16) u64 64) u80 80),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z3041,(R (R Z7651 u64 64) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z539,(R (R Z5550 u63 63) u127 127),Z539,Z539⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z6572 u104 104),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u45 Z2298 45),(R (R Z7302 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3467,(R Z7743 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z714,Z5962,Z714,Z714⟩,⟨(R Z1604 u127 127),(R (R Z6791 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2507 113),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,Z6008,Z926,Z926⟩,⟨Z1751,(R (R Z6821 u88 88) u104 104),Z1751,Z1751⟩,⟨(R u113 Z2554 113),(R (R Z7454 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4980,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),Z6254,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1927,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1927,Z1927⟩,⟨Z2817,Z7550,Z2817,Z2817⟩⟩,⟨⟨(R Z374 u16 16),Z5268,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1353,Z6438,Z1353,Z1353⟩,⟨Z2209,(R (R Z7191 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7675 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z563,(R (R Z5649 u63 63) u127 127),Z563,Z563⟩,⟨(R u29 Z1473 29),Z6656,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2325 109),(R Z7354 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3619,(R Z7773 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4811 u62 62) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z988 u81 81),Z6048,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u103 Z1808 103),Z6841,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2605 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,(R (R (R (R Z5056 u62 62) u63 63) u126 126) u127 127),Z285,Z285⟩,⟨(R Z1198 u88 88),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1974 u104 104),Z6992,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2859,Z7583,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z5430 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1391,(R Z6488 u88 88),Z1391,Z1391⟩,⟨Z2240,(R Z7231 u88 88),Z2240,Z2240⟩,⟨Z3351,Z7699,Z3351,Z3351⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z5724 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1498 93),(R Z6752 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3691,(R Z7804 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4857 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1005 20),Z6086,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1830,(R Z6859 u104 104),Z1830,Z1830⟩,⟨(R Z2677 u84 84),Z7496,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z302,(R (R Z5125 u62 62) u126 126),Z302,Z302⟩,⟨Z1216,(R Z6354 u88 88),Z1216,Z1216⟩,⟨Z2042,Z7025,Z2042,Z2042⟩,⟨(R u113 Z2934 113),(R (R Z7635 u88 88) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z506,(R (R Z5480 u63 63) u127 127),Z506,Z506⟩,⟨Z1413,(R Z6540 u104 104),Z1413,Z1413⟩,⟨(R u60 Z2261 60),Z7280,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3432,Z7721,Z3432,Z3432⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z5805 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),(R Z6778 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2467,(R (R Z7421 u16 16) u80 80),Z2467,Z2467⟩,⟨Z3763,Z7823,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z176,(R (R Z4900 u63 63) u127 127),Z176,Z176⟩,⟨Z1114,Z6182,Z1114,Z1114⟩,⟨Z1859,(R (R Z6917 u16 16) u80 80),Z1859,Z1859⟩,⟨Z2772,Z7519,Z2772,Z2772⟩⟩,⟨⟨Z343,Z5211,Z343,Z343⟩,⟨Z1321,(R Z6398 u64 64),Z1321,Z1321⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z7136 u64 64),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R Z3049 u124 124),(R Z7655 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z544,(R (R Z5576 u63 63) u127 127),Z544,Z544⟩,⟨(R u60 Z1432 60),(R Z6598 u64 64),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2304 45),Z7317,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3500,(R (R Z7747 u64 64) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z721 u80 80),Z5974,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6799,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4770,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z932 u81 81) u84 84),Z6022,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R Z1761 u97 97),(R Z6825 u88 88),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2558 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z255,(R (R Z5001 u63 63) u127 127),Z255,Z255⟩,⟨Z1158,(R (R Z6294 u16 16) u80 80),Z1158,Z1158⟩,⟨Z1940,(R Z6971 u88 88),Z1940,Z1940⟩,⟨(R u103 Z2832 103),(R Z7556 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5283 u62 62) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1357,(R Z6452 u88 88),Z1357,Z1357⟩,⟨Z2219,(R (R Z7195 u16 16) u80 80),Z2219,Z2219⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7681 u64 64) u88 88),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z568,Z5663,Z568,Z568⟩,⟨(R u93 Z1486 93),(R Z6670 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R (R Z7376 u64 64) u104 104),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3635,Z7779,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z4822,Z88,Z88⟩,⟨(R u20 Z993 20),(R Z6056 u88 88),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1818,Z6846,Z1818,Z1818⟩,⟨(R u113 Z2615 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z289,Z5064,Z289,Z289⟩,⟨Z1204,(R (R Z6326 u16 16) u80 80),Z1204,Z1204⟩,⟨(R u103 Z2016 103),Z7002,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2871,(R Z7597 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z471,Z5445,Z471,Z471⟩,⟨Z1395,Z6496,Z1395,Z1395⟩,⟨(R u60 (R u42 Z2245 42) 60),(R Z7240 u104 104),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨Z3373,(R Z7705 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z599,(R (R Z5745 u62 62) u126 126),Z599,Z599⟩,⟨(R u29 Z1502 29),Z6757,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3716,(R Z7808 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4863,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1009 20),Z6096,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1834,Z6863,Z1834,Z1834⟩,⟨(R u49 Z2682 49),(R Z7501 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,(R (R Z5137 u63 63) u127 127),Z328,Z328⟩,⟨(R u20 Z1220 20),Z6362,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2046,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2046,Z2046⟩,⟨(R u60 (R u42 Z2949 42) 60),(R Z7640 u88 88),(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5520 u63 63) u127 127),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1419,Z6548,Z1419,Z1419⟩,⟨Z2286,(R (R Z7294 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3452,(R Z7732 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5855 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z6782 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2484 u80 80),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3773,Z7834,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z185,Z4927,Z185,Z185⟩,⟨Z1121,Z6190,Z1121,Z1121⟩,⟨(R Z1866 u104 104),(R (R Z6933 u16 16) u80 80),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2781 u126 126),Z7525,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z347,(R (R Z5221 u63 63) u127 127),Z347,Z347⟩,⟨Z1330,Z6408,Z1330,Z1330⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7145 u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u60 Z3056 60),(R (R Z7662 u88 88) u104 104),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z548,(R (R (R (R Z5586 u62 62) u63 63) u126 126) u127 127),Z548,Z548⟩,⟨Z1445,(R Z6612 u104 104),Z1445,Z1445⟩,⟨(R u109 Z2313 109),(R (R Z7335 u88 88) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3536,(R Z7753 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R Z746 u16 16),(R Z5982 u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1639,(R Z6806 u88 88),Z1639,Z1639⟩,⟨(R u49 Z2525 49),(R (R Z7442 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4738,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z772 u80 80),Z5992,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6812,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4961,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1140,Z6212,Z1140,Z1140⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R Z2786 u126 126),Z7534,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z359,(R (R Z5246 u63 63) u127 127),Z359,Z359⟩,⟨Z1337,(R Z6420 u104 104),Z1337,Z1337⟩,⟨(R u42 Z2158 42),(R (R Z7173 u16 16) u80 80),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u60 Z3067 60),(R Z7667 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z556,(R (R Z5606 u62 62) u126 126),Z556,Z556⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z6624 u104 104),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2318 109),(R Z7341 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3575,Z7766,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4783 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z962 u17 17),Z6036,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6831 u104 104),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2587 49),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z270,Z5023,Z270,Z270⟩,⟨Z1191,(R (R (R Z6303 u16 16) u80 80) u88 88),Z1191,Z1191⟩,⟨Z1967,(R Z6980 u88 88),Z1967,Z1967⟩,⟨Z2844,(R Z7572 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5309 u63 63) u127 127),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1370,(R (R Z6464 u88 88) u104 104),Z1370,Z1370⟩,⟨Z2225,(R Z7203 u88 88),Z2225,Z2225⟩,⟨Z3318,Z7690,Z3318,Z3318⟩⟩,⟨⟨Z579,(R (R Z5701 u63 63) u127 127),Z579,Z579⟩,⟨(R u93 Z1491 93),Z6715,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),(R Z7387 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3647,Z7794,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4837 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z998 20),(R Z6072 u104 104),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1823,Z6851,Z1823,Z1823⟩,⟨(R u60 Z2645 60),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z294,Z5093,Z294,Z294⟩,⟨Z1209,(R (R Z6336 u16 16) u80 80),Z1209,Z1209⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z7011 u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7611 u64 64) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z486,Z5460,Z486,Z486⟩,⟨Z1406,Z6512,Z1406,Z1406⟩,⟨(R u60 Z2252 60),Z7262,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3393,(R (R Z7711 u64 64) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z607,(R (R Z5759 u62 62) u126 126),Z607,Z607⟩,⟨(R u93 Z1527 93),Z6769,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2446,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2446,Z2446⟩,⟨Z3741,(R (R Z7816 u64 64) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,Z4872,Z141,Z141⟩,⟨(R u93 Z1082 93),Z6126,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1846,Z6871,Z1846,Z1846⟩,⟨Z2734,(R Z7507 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z5155 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1286 93),Z6378,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2051 u39 39),(R (R Z7077 u16 16) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7646 u88 88),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z522,(R (R Z5541 u63 63) u127 127),Z522,Z522⟩,⟨Z1425,Z6564,Z1425,Z1425⟩,⟨(R Z2293 u124 124),(R (R (R Z7299 u16 16) u80 80) u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3462,(R Z7740 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R (R Z5868 u62 62) u63 63) u126 126) u127 127),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z6787 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2495 49),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3817,(R Z7852 u64 64),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4754,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z6002,Z883,Z883⟩,⟨(R u42 Z1723 42),(R Z6818 u88 88),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2551 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4977 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1144 u88 88),(R (R Z6236 u16 16) u80 80),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6942 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2808 u39 39) u63 63),Z7546,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z366,(R (R Z5257 u63 63) u127 127),Z366,Z366⟩,⟨Z1347,Z6428,Z1347,Z1347⟩,⟨Z2198,Z7181,Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7671 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z560,(R (R Z5642 u63 63) u127 127),Z560,Z560⟩,⟨(R u29 Z1469 29),Z6636,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z7351,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3615,(R Z7770 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4804,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z984 u81 81) u84 84),(R (R Z6043 u16 16) u80 80),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u103 Z1797 103),Z6837,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2602 113),(R (R Z7468 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,(R (R Z5046 u63 63) u127 127),Z281,Z281⟩,⟨(R Z1195 u88 88),(R (R Z6310 u16 16) u80 80),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1971 u104 104),Z6986,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2852,Z7578,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z441 65),Z5426,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1388,(R Z6476 u88 88),Z1388,Z1388⟩,⟨Z2237,Z7224,Z2237,Z2237⟩,⟨Z3333,(R Z7696 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z5715 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2381 u106 106) u126 126),(R (R (R Z7399 u16 16) u80 80) u88 88),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3672,(R Z7800 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4848 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1002 20),Z6080,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1827,(R Z6856 u104 104),Z1827,Z1827⟩,⟨Z2666,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z298,Z5104,Z298,Z298⟩,⟨(R u20 Z1213 20),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R (R u103 Z2028 103) u104 104),Z7017,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u113 Z2927 113),Z7620,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,Z5475,Z497,Z497⟩,⟨Z1410,Z6534,Z1410,Z1410⟩,⟨(R u42 Z2257 42),Z7275,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3412,(R Z7717 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z614 u80 80),Z5779,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1532 93),Z6773,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7415 u16 16) u80 80) u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3760,Z7820,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4893 u63 63) u127 127),Z163,Z163⟩,⟨Z1107,(R (R Z6174 u16 16) u80 80),Z1107,Z1107⟩,⟨Z1853,Z6901,Z1853,Z1853⟩,⟨Z2763,Z7515,Z2763,Z2763⟩⟩,⟨⟨Z340,(R (R Z5182 u63 63) u127 127),Z340,Z340⟩,⟨(R u93 Z1299 93),Z6386,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2055 u39 39),(R Z7107 u88 88),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7652 u88 88) u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z541,Z5553,Z541,Z541⟩,⟨(R u60 Z1429 60),Z6576,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2299 45),(R (R Z7304 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3495,(R Z7744 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R Z718 u80 80),Z5966,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1606,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4766 u62 62) u126 126),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z927,Z6012,Z927,Z927⟩,⟨Z1754,(R Z6822 u88 88),Z1754,Z1754⟩,⟨(R u113 Z2555 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z4986,Z244,Z244⟩,⟨Z1148,Z6270,Z1148,Z1148⟩,⟨Z1928,Z6948,Z1928,Z1928⟩,⟨(R u103 Z2819 103),Z7552,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z377 u16 16),Z5271,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1354,Z6440,Z1354,Z1354⟩,⟨Z2211,(R (R Z7192 u16 16) u80 80),Z2211,Z2211⟩,⟨Z3310,(R Z7676 u88 88),Z3310,Z3310⟩⟩,⟨⟨Z564,(R (R (R (R Z5652 u62 62) u63 63) u126 126) u127 127),Z564,Z564⟩,⟨(R u29 Z1483 29),Z6658,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),(R Z7362 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3620,(R Z7774 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4812 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z990 20),Z6050,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u103 Z1809 103),Z6842,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2612 113),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z286,Z5058,Z286,Z286⟩,⟨(R Z1199 u88 88),(R (R (R Z6320 u16 16) u80 80) u104 104),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1975,Z6994,Z1975,Z1975⟩,⟨(R Z2864 u64 64),(R Z7589 u104 104),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z455,Z5434,Z455,Z455⟩,⟨Z1392,(R (R Z6490 u64 64) u88 88),Z1392,Z1392⟩,⟨Z2241,(R Z7232 u88 88),Z2241,Z2241⟩,⟨Z3352,Z7700,Z3352,Z3352⟩⟩,⟨⟨Z593,(R (R Z5741 u62 62) u126 126),Z593,Z593⟩,⟨(R u93 Z1499 93),Z6753,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2395 45),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3708,(R Z7805 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4858 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1006 20),Z6090,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1831,(R Z6860 u104 104),Z1831,Z1831⟩,⟨(R (R Z2678 u84 84) u124 124),Z7498,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z308,(R (R Z5126 u63 63) u127 127),Z308,Z308⟩,⟨Z1217,(R Z6356 u88 88),Z1217,Z1217⟩,⟨Z2043,Z7028,Z2043,Z2043⟩,⟨(R u113 Z2939 113),(R Z7636 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z5497 u62 62) u126 126),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1414,Z6542,Z1414,Z1414⟩,⟨Z2273,(R Z7282 u64 64),Z2273,Z2273⟩,⟨Z3434,(R Z7722 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5809 u62 62) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z6779 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2473,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2473,Z2473⟩,⟨Z3764,Z7828,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z178,(R (R (R (R Z4903 u62 62) u63 63) u126 126) u127 127),Z178,Z178⟩,⟨Z1116,Z6184,Z1116,Z1116⟩,⟨Z1860,(R Z6920 u88 88),Z1860,Z1860⟩,⟨Z2773,Z7520,Z2773,Z2773⟩⟩,⟨⟨(R u103 Z344 103),Z5213,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1322,(R Z6402 u88 88),Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R Z7137 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7658 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z545,Z5577,Z545,Z545⟩,⟨(R u60 (R u20 Z1433 20) 60),(R Z6604 u104 104),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2305 45),(R Z7320 u88 88),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3505,Z7748,Z3505,Z3505⟩⟩,⟨⟨Z722,Z5976,Z722,Z722⟩,⟨(R (R Z1630 u16 16) u64 64),Z6801,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7438 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4772,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z933 u81 81) u84 84),Z6024,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1762 u97 97) u106 106),(R Z6826 u88 88),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2575,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z261,Z5006,Z261,Z261⟩,⟨Z1172,(R (R Z6296 u16 16) u80 80),Z1172,Z1172⟩,⟨Z1943,(R Z6973 u88 88),Z1943,Z1943⟩,⟨(R Z2835 u127 127),(R Z7567 u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5284 u63 63) u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1358,(R Z6456 u88 88),Z1358,Z1358⟩,⟨Z2220,(R (R Z7197 u16 16) u80 80),Z2220,Z2220⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7683 u88 88),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z569,Z5666,Z569,Z569⟩,⟨(R u93 Z1487 93),Z6680,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),Z7380,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3639,(R Z7781 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4824 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z994 20),Z6058,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1819,(R Z6847 u64 64),Z1819,Z1819⟩,⟨(R u113 Z2616 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,(R (R Z5072 u63 63) u127 127),Z290,Z290⟩,⟨Z1205,(R (R Z6328 u16 16) u80 80),Z1205,Z1205⟩,⟨(R u103 Z2019 103),Z7003,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2877,Z7603,Z2877,Z2877⟩⟩,⟨⟨(R u42 Z472 42),Z5450,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1396,Z6500,Z1396,Z1396⟩,⟨(R u42 Z2246 42),Z7241,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3375,(R Z7706 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z600,(R (R Z5748 u62 62) u126 126),Z600,Z600⟩,⟨(R u29 Z1503 29),(R Z6763 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7407 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3719,(R Z7809 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4864,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),(R Z6098 u64 64),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z6864,Z1835,Z1835⟩,⟨(R u113 Z2708 113),(R Z7502 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z329,Z5139,Z329,Z329⟩,⟨Z1221,Z6364,Z1221,Z1221⟩,⟨Z2047,(R (R Z7071 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u60 (R u42 Z2962 42) 60),(R Z7641 u88 88),(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z5531 u63 63) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u60 Z1420 60),Z6552,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3454,Z7734,Z3454,Z3454⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5858 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z6783 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3774,(R Z7836 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4935 u62 62) u126 126),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1127,Z6192,Z1127,Z1127⟩,⟨(R Z1867 u104 104),(R (R (R Z6934 u16 16) u80 80) u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2782 u126 126),Z7528,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z353,Z5224,Z353,Z353⟩,⟨Z1331,Z6410,Z1331,Z1331⟩,⟨(R u42 Z2150 42),(R Z7146 u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u60 Z3060 60),(R (R Z7663 u88 88) u104 104),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z550,Z5587,Z550,Z550⟩,⟨Z1451,(R Z6616 u104 104),Z1451,Z1451⟩,⟨(R u109 Z2314 109),(R Z7336 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3564,Z7754,Z3564,Z3564⟩⟩,⟨⟨(R Z747 u16 16),(R Z5984 u88 88),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1645,Z6807,Z1645,Z1645⟩,⟨(R u49 Z2527 49),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4741,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z773 u80 80),Z5996,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6813,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4964 u62 62) u126 126),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1141,Z6224,Z1141,Z1141⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6939 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2787,Z7536,Z2787,Z2787⟩⟩,⟨⟨Z360,Z5247,Z360,Z360⟩,⟨Z1344,Z6422,Z1344,Z1344⟩,⟨(R u42 Z2159 42),(R Z7176 u88 88),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u60 Z3068 60),(R Z7668 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z557,(R (R Z5607 u63 63) u127 127),Z557,Z557⟩,⟨(R (R Z1464 u84 84) u124 124),(R (R Z6626 u64 64) u104 104),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2319 109),Z7343,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3591,(R Z7767 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,Z6038,Z979,Z979⟩,⟨(R Z1789 u33 33),Z6832,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2589 49),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z275,(R (R Z5028 u63 63) u127 127),Z275,Z275⟩,⟨Z1192,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1192,Z1192⟩,⟨Z1968,Z6982,Z1968,Z1968⟩,⟨Z2846,(R Z7573 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5312 u62 62) u63 63) u126 126) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1380,(R Z6468 u88 88),Z1380,Z1380⟩,⟨Z2231,Z7208,Z2231,Z2231⟩,⟨Z3319,Z7691,Z3319,Z3319⟩⟩,⟨⟨Z580,(R (R Z5704 u63 63) u127 127),Z580,Z580⟩,⟨(R u93 Z1492 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),Z7388,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3649,(R Z7795 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4838,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z999 20),Z6074,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1824,Z6853,Z1824,Z1824⟩,⟨(R u60 (R u20 Z2646 20) 60),(R (R Z7484 u16 16) u80 80),(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z295,Z5096,Z295,Z295⟩,⟨Z1210,(R (R Z6340 u16 16) u80 80),Z1210,Z1210⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z7013 u104 104),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2893,Z7612,Z2893,Z2893⟩⟩,⟨⟨Z488,(R (R Z5462 u62 62) u126 126),Z488,Z488⟩,⟨Z1407,Z6518,Z1407,Z1407⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z7265 u104 104),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3394,Z7712,Z3394,Z3394⟩⟩,⟨⟨Z611,Z5774,Z611,Z611⟩,⟨(R u93 Z1528 93),Z6770,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2456 u64 64),(R (R Z7412 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3756,(R (R Z7817 u64 64) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4874 u62 62) u126 126),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1083 93),(R Z6138 u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,Z6872,Z1847,Z1847⟩,⟨Z2750,(R Z7509 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z334,(R (R Z5163 u62 62) u126 126),Z334,Z334⟩,⟨(R u93 Z1287 93),Z6380,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2052 u39 39),(R (R Z7079 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2999,(R Z7647 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z531,Z5542,Z531,Z531⟩,⟨(R u60 Z1426 60),(R Z6566 u64 64),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7300 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3463,(R Z7741 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R (R Z5871 u62 62) u63 63) u126 126) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z6788 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4755,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z894 20),Z6004,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1735 u33 33),(R Z6819 u88 88),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2552 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4978 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u88 88),Z6238,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1924,(R (R Z6943 u16 16) u80 80),Z1924,Z1924⟩,⟨(R Z2810 u39 39),Z7547,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z369,(R (R Z5266 u62 62) u126 126),Z369,Z369⟩,⟨Z1348,Z6432,Z1348,Z1348⟩,⟨Z2199,(R (R Z7188 u16 16) u80 80),Z2199,Z2199⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7673 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z561,(R (R Z5646 u63 63) u127 127),Z561,Z561⟩,⟨(R u29 Z1470 29),Z6644,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),(R Z7352 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3617,(R Z7771 u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4807,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z6044 u16 16) u80 80),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u103 Z1798 103),(R Z6838 u64 64),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2603 113),(R (R Z7469 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z282,Z5047,Z282,Z282⟩,⟨(R Z1196 u88 88),(R (R Z6312 u16 16) u80 80),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1972 u104 104),Z6987,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2853,Z7579,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z446 65),Z5427,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,(R Z6480 u88 88),Z1389,Z1389⟩,⟨Z2238,(R Z7228 u88 88),Z2238,Z2238⟩,⟨Z3335,(R Z7697 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5716 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1496 93),Z6748,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,(R (R Z7400 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3689,(R (R Z7802 u64 64) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4850,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1003 20),Z6082,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1828,(R Z6857 u104 104),Z1828,Z1828⟩,⟨(R Z2675 u124 124),(R Z7489 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z299,(R (R Z5114 u63 63) u127 127),Z299,Z299⟩,⟨(R u20 Z1214 20),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u103 Z2029 103),Z7019,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2928 113),(R Z7622 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,Z5477,Z499,Z499⟩,⟨Z1411,Z6536,Z1411,Z1411⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z7277 u64 64),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨Z3413,Z7718,Z3413,Z3413⟩⟩,⟨⟨Z615,(R (R Z5785 u63 63) u127 127),Z615,Z615⟩,⟨(R u93 Z1534 93),Z6776,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7416 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3761,Z7821,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z172,(R (R Z4897 u63 63) u127 127),Z172,Z172⟩,⟨Z1108,Z6178,Z1108,Z1108⟩,⟨Z1854,(R (R Z6902 u16 16) u80 80),Z1854,Z1854⟩,⟨Z2764,Z7516,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z5189 u63 63) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1304 u81 81),Z6388,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2056,(R Z7113 u88 88),Z2056,Z2056⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7653 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z542,Z5555,Z542,Z542⟩,⟨(R u20 Z1430 20),Z6578,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2302 45),(R (R Z7305 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3496,(R Z7745 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5970 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1627 u16 16),(R Z6794 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2511 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4767 u63 63) u127 127),Z35,Z35⟩,⟨(R (R Z930 u81 81) u84 84),Z6016,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R Z1759 u97 97) u106 106),(R Z6823 u88 88),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2556 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,(R (R Z4990 u63 63) u127 127),Z247,Z247⟩,⟨Z1154,Z6276,Z1154,Z1154⟩,⟨Z1936,Z6950,Z1936,Z1936⟩,⟨Z2820,Z7553,Z2820,Z2820⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z5276 u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1355,(R Z6448 u64 64),Z1355,Z1355⟩,⟨Z2212,(R (R Z7193 u16 16) u80 80),Z2212,Z2212⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7677 u64 64) u88 88),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z565,(R (R Z5661 u62 62) u126 126),Z565,Z565⟩,⟨(R u93 Z1484 93),Z6660,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),Z7367,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3632,(R (R Z7775 u64 64) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4815,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z991 20),Z6052,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u103 Z1810 103),Z6843,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2613 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z287,Z5060,Z287,Z287⟩,⟨(R u20 Z1202 20),(R (R Z6322 u16 16) u80 80),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z1976 u104 104),Z6995,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2867,Z7591,Z2867,Z2867⟩⟩,⟨⟨Z459,(R (R Z5441 u62 62) u126 126),Z459,Z459⟩,⟨Z1393,(R (R Z6492 u64 64) u88 88),Z1393,Z1393⟩,⟨Z2242,(R Z7233 u88 88),Z2242,Z2242⟩,⟨Z3353,Z7703,Z3353,Z3353⟩⟩,⟨⟨Z594,(R (R Z5742 u63 63) u127 127),Z594,Z594⟩,⟨Z1500,Z6755,Z1500,Z1500⟩,⟨(R u109 Z2409 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3710,(R Z7806 u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4859,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u20 Z1007 20),Z6092,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1832,(R Z6861 u104 104),Z1832,Z1832⟩,⟨(R (R Z2679 u84 84) u124 124),Z7499,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z323 u39 39),Z5129,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u20 Z1218 20),Z6358,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2044,(R Z7030 u64 64),Z2044,Z2044⟩,⟨Z2942,(R Z7637 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z5498 u63 63) u127 127),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 Z1417 60),Z6544,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2275,Z7284,Z2275,Z2275⟩,⟨Z3437,Z7730,Z3437,Z3437⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5813 u63 63) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z6780 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2482 u104 104),(R (R (R Z7423 u16 16) u80 80) u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3765,Z7830,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z180,Z4904,Z180,Z180⟩,⟨Z1118,(R Z6186 u88 88),Z1118,Z1118⟩,⟨Z1864,Z6925,Z1864,Z1864⟩,⟨Z2776,Z7522,Z2776,Z2776⟩⟩,⟨⟨(R u103 Z345 103),Z5218,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1323,(R Z6404 u88 88),Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z7138,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3054 60),(R (R Z7660 u88 88) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z546,(R (R Z5582 u62 62) u126 126),Z546,Z546⟩,⟨Z1440,(R Z6606 u104 104),Z1440,Z1440⟩,⟨(R u45 Z2306 45),(R Z7324 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3506,Z7749,Z3506,Z3506⟩⟩,⟨⟨Z724,Z5978,Z724,Z724⟩,⟨(R (R Z1631 u16 16) u64 64),Z6803,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2522,(R (R Z7439 u16 16) u80 80),Z2522,Z2522⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4773,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z934 u81 81),(R Z6026 u64 64),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z6828 u64 64) u88 88),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u49 Z2576 49),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z262,(R (R Z5011 u63 63) u127 127),Z262,Z262⟩,⟨Z1186,(R (R Z6298 u16 16) u80 80),Z1186,Z1186⟩,⟨Z1948,(R (R Z6974 u88 88) u104 104),Z1948,Z1948⟩,⟨Z2840,(R Z7568 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5301 u62 62) u126 126),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1359,(R Z6458 u88 88),Z1359,Z1359⟩,⟨Z2222,(R (R Z7199 u16 16) u80 80),Z2222,Z2222⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7685 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z573,(R (R Z5671 u63 63) u127 127),Z573,Z573⟩,⟨(R u93 Z1488 93),Z6694,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2333 45),Z7381,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3642,Z7782,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4825 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u20 Z995 20),Z6062,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1820,(R Z6848 u104 104),Z1820,Z1820⟩,⟨(R u113 Z2617 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,Z5088,Z291,Z291⟩,⟨(R u20 Z1206 20),(R (R Z6330 u16 16) u80 80),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2021 103),Z7004,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7606 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z5452 u62 62) u126 126),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1400,(R Z6502 u104 104),Z1400,Z1400⟩,⟨(R u60 Z2248 60),Z7245,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3382,(R Z7707 u104 104),Z3382,Z3382⟩⟩,⟨⟨Z601,(R (R Z5749 u63 63) u127 127),Z601,Z601⟩,⟨(R u29 Z1505 29),(R (R Z6764 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3733,(R (R Z7811 u64 64) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4866 u62 62) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,(R Z6868 u64 64),Z1836,Z1836⟩,⟨(R u113 Z2713 113),(R Z7503 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z5146 u62 62) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1254,Z6366,Z1254,Z1254⟩,⟨Z2048,(R (R Z7072 u16 16) u80 80),Z2048,Z2048⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7643 u88 88),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z512,Z5537,Z512,Z512⟩,⟨(R u20 Z1421 20),Z6554,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2290 u106 106),(R (R Z7296 u16 16) u80 80),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3455,Z7736,Z3455,Z3455⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5859 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z6784 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R (R Z7427 u16 16) u80 80) u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3810,Z7840,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4936 u63 63) u127 127),Z189,Z189⟩,⟨Z1128,(R Z6202 u104 104),Z1128,Z1128⟩,⟨(R Z1869 u104 104),(R (R Z6935 u16 16) u80 80),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2783,(R Z7530 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z354,Z5226,Z354,Z354⟩,⟨Z1333,Z6412,Z1333,Z1333⟩,⟨(R u42 Z2151 42),Z7152,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u60 Z3061 60),(R (R Z7664 u88 88) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z551,(R (R Z5596 u62 62) u126 126),Z551,Z551⟩,⟨(R Z1460 u84 84),(R Z6618 u104 104),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2315 109),(R Z7338 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3566,Z7757,Z3566,Z3566⟩⟩,⟨⟨(R Z748 u16 16),Z5986,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6808,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2528 49),(R (R Z7444 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31024 ok31024)
