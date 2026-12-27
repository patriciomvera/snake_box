import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s28614 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100066498052150) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 711652309645639704) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 1008911876090347584) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449976939) (lf 9076861025044543668262) (lf 7449976939) (lf 7449976939))) (node (node (lf 1188989884648439812) (lf 1008893184392585246) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1433773) (lf 7527046288075924013086) (lf 1433773) (lf 1433773)) (node (lf 100949364581849158054887438) (lf 7231952413996934955016) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16577650871) (lf 1062968272603676742) (lf 16577650871) (lf 16577650871))) (node (node (lf 14026940559) (lf 109959484866627) (lf 14026940559) (lf 14026940559)) (node (lf 9076626847213796245654) (lf 7896017206044386557996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 7674674275065304383502) (lf 123709622509769) (lf 123709622509769)) (lf 3309863)) (node (node (lf 1677910037) (lf 94567664681004) (lf 1677910037) (lf 1677910037)) (node (lf 12819292335) (lf 7896125293534955274286) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 972885281718435862) (lf 843877) (lf 843877)) (lf 3391829))) (node (node (node (lf 1335443) (lf 117657408553027) (lf 1335443) (lf 1335443)) (node (lf 1368201) (lf 7379481339386699038744) (lf 1368201) (lf 1368201)) (node (lf 8560262138234951729288) (lf 963882476215320652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 130307833036972) (lf 9002947957855609290808) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7379382255801213173892) (lf 1008900880973979692) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16308936883) (lf 7379508364282998194206) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 972886380290555912) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249001711) (lf 8707908152260916215888) (lf 17249001711) (lf 17249001711))) (node (node (lf 1220629) (lf 123158389325902) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 900814488709169196) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007699) (lf 8707908115977032499214) (lf 1007699) (lf 1007699)) (lf 3359031)) (node (node (lf 119309428007063) (lf 98965710864436) (lf 119309428007063) (lf 119309428007063)) (node (lf 614467) (lf 7379562419573154644020) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 1098997066401480726) (lf 1990819) (lf 1990819)) (lf 3375457))) (node (node (node (lf 13221568645) (lf 819738699561877528) (lf 13221568645) (lf 13221568645)) (node (lf 11611234443) (lf 7379517368183718068248) (lf 11611234443) (lf 11611234443)) (node (lf 100344237589254090412032012) (lf 936849885817864248) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 202317522370640) (lf 972886384317087812) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 9731940485) (lf 98961684193332) (lf 9731940485) (lf 9731940485)) (node (lf 93091568025198314593222676) (lf 864777995511398430) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 46734814781461) (lf 1108004264716713992) (lf 46734814781461) (lf 46734814781461)) (node (lf 3482023) (lf 1108015265201700972) (lf 3482023) (lf 3482023))) (node (node (lf 47830836387863) (lf 810731505474502680) (lf 47830836387863) (lf 47830836387863)) (node (lf 1007667) (lf 1008900882853265452) (lf 1007667) (lf 1007667)) (node (lf 15101305037) (lf 7305793440084505690132) (lf 15101305037) (lf 15101305037)) (lf 3522881)) (node (node (lf 14765490316) (lf 963875883037933632) (lf 14765490316) (lf 14765490316)) (node (lf 1026932878448541828) (lf 963869282075787316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443613413) (lf 972886382169604132) (lf 16443613413) (lf 16443613413)) (lf 3359091))) (node (node (node (lf 2617434119) (lf 774706001822973982) (lf 2617434119) (lf 2617434119)) (node (lf 15906218125) (lf 918817892505059352) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 972858892499451912) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329169461) (lf 8707908145663846449220) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 96216999387275) (lf 105558351306816) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499191) (lf 963857187447930910) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 7674674273965792755724) (lf 119311441748119) (lf 119311441748119)) (lf 3490073)) (node (node (lf 118207768879239) (lf 918821195066474526) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953559221) (lf 8264961095818015064110) (lf 12953559221) (lf 12953559221)) (node (lf 1843297) (lf 1153049057888632852) (lf 1843297) (lf 1843297)) (lf 3539273)) (node (node (lf 158336117375000) (lf 123154966773838) (lf 158336117375000) (lf 158336117375000)) (node (lf 44535120453701) (lf 100063880265782) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 972878685722312742) (lf 16040927463) (lf 16040927463)) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 107215269789760) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 6420241640352802766872) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147913) (lf 105561438453824) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 8560172056890246201400) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122371432583) (lf 107212987924510) (lf 84122371432583) (lf 84122371432583)) (node (lf 1433745) (lf 8264916051025648255006) (lf 1433745) (lf 1433745)) (node (lf 1712209) (lf 8560117987306438590472) (lf 1712209) (lf 1712209)) (node (lf 7986815033) (lf 1153049061244076102) (lf 7986815033) (lf 7986815033))) (node (node (lf 14026940553) (lf 112155823800387) (lf 14026940553) (lf 14026940553)) (node (lf 35737953558581) (lf 7379517379178834346028) (lf 35737953558581) (lf 35737953558581)) (node (lf 123159866687688) (lf 1153022669206519822) (lf 123159866687688) (lf 123159866687688)) (lf 3457325)) (node (node (lf 3825410071) (lf 900815592649981998) (lf 3825410071) (lf 3825410071)) (node (lf 1564847) (lf 963865983540903982) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 1153029266813255702) (lf 1925349) (lf 1925349)) (lf 3359063))) (node (node (node (lf 872488965) (lf 123158389719136) (lf 872488965) (lf 872488965)) (node (lf 1515685) (lf 7895990173451506008088) (lf 1515685) (lf 1515685)) (node (lf 5302231115) (lf 963882478765523020) (lf 5302231115) (lf 5302231115)) (node (lf 7449960495) (lf 1062968271664152632) (lf 7449960495) (lf 7449960495))) (node (node (lf 11476770955) (lf 107213927448620) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 7896017198347805163550) (lf 1482805) (lf 1482805)) (node (lf 123159329734856) (lf 1153030365385375752) (lf 123159329734856) (lf 123159329734856)) (node (lf 140753998954686) (lf 9003074071839315427408) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 10182836929063844724740) (lf 123158389325908) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12953526453) (lf 900814491796176940) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 972859992816402452) (lf 1810635) (lf 1810635)) (lf 3522871)) (node (node (lf 119309428007049) (lf 864791193677463606) (lf 119309428007049) (lf 119309428007049)) (node (lf 1663171) (lf 7896071253637961613364) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 9003074039953478221846) (lf 7852597349) (lf 7852597349)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 878307490654584856) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 7527136356769936703512) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 1062963868517138459) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7986913395) (lf 1153030369411907652) (lf 7986913395) (lf 7986913395))) (node (node (lf 11610988677) (lf 98964368547892) (lf 11610988677) (lf 11610988677)) (node (lf 134702322573461) (lf 7527172388865490616350) (lf 134702322573461) (lf 134702322573461)) (node (lf 12544200348022960848916) (lf 1153049057083326472) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3211529) (lf 140753864687732) (lf 3211529) (lf 3211529))) (node (node (lf 47832447049751) (lf 918817896531591192) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 7527082325669036064814) (lf 1548459) (lf 1548459)) (node (lf 6510338135) (lf 1153029266679037972) (lf 6510338135) (lf 6510338135)) (lf 3227973)) (node (node (lf 105014031999119) (lf 109960827093064) (lf 105014031999119) (lf 105014031999119)) (node (lf 47833655336967) (lf 1008905280899776564) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443547813) (lf 8707800041680603316260) (lf 16443547813) (lf 16443547813)) (lf 3375481))) (node (node (node (lf 10134560903) (lf 864780749256523806) (lf 10134560903) (lf 10134560903)) (node (lf 34637770711055) (lf 83568521494552) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 7305586267904576503816) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 134706416615604) (lf 9076861041537218084932) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 96217938911371) (lf 963875879145463872) (lf 96217938911371) (lf 96217938911371)) (node (lf 30239992635415) (lf 1008893186271871006) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 972886380558991372) (lf 119311441649815) (lf 119311441649815)) (lf 3522847)) (node (node (lf 118209782145171) (lf 1008893187614048286) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548469) (lf 864786791201767470) (lf 1548469) (lf 1548469)) (node (lf 141302345490649) (lf 7674584207470803320854) (lf 141302345490649) (lf 141302345490649)) (lf 3457357)) (node (node (lf 1368227) (lf 9664692308) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 900825483825446976) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 972886382303821862) (lf 16577847527) (lf 16577847527)) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 112161125957708) (lf 1597573) (lf 1597573)) (node (lf 12282290311) (lf 7527046284777389129752) (lf 12282290311) (lf 12282290311)) (node (lf 119310502109321) (lf 8265060189303468556360) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742797) (lf 7674737348549831868472) (lf 7315742797) (lf 7315742797))) (node (node (lf 84122371432581) (lf 864785690951942188) (lf 84122371432581) (lf 84122371432581)) (node (lf 12953428113) (lf 7379481342685233922078) (lf 12953428113) (lf 12953428113)) (node (lf 53331750412361) (lf 7305793433487435923464) (lf 53331750412361) (lf 53331750412361)) (node (lf 206716105719864) (lf 1153051260267364422) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 3422724115) (lf 1008918479804039244) (lf 3422724115) (lf 3422724115)) (node (lf 4362543159) (lf 7379562415175108132908) (lf 4362543159) (lf 4362543159)) (node (lf 123159866572952) (lf 1153030365788028942) (lf 123159866572952) (lf 123159866572952)) (lf 3408175)) (node (node (lf 31337759285257) (lf 963865987433283630) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362575929) (lf 1008901980485746734) (lf 4362575929) (lf 4362575929)) (node (lf 1925351) (lf 972891878788300822) (lf 1925351) (lf 1925351)) (lf 3490135))) (node (node (node (lf 2483134469) (lf 734173610880778264) (lf 2483134469) (lf 2483134469)) (node (lf 1908921) (lf 7084360455804573614104) (lf 1908921) (lf 1908921)) (node (lf 1679437) (lf 117656066375758) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 9003056044246666379320) (lf 16040911023) (lf 16040911023))) (node (node (lf 909820592747806859) (lf 1008901984982138926) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 31339638464533) (lf 7379517371482252951582) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229187940496) (lf 8781587002582412951560) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248813248) (lf 1153052360450097232) (lf 17248813248) (lf 17248813248))) (node (node (lf 12147925139) (lf 1008923977362178134) (lf 12147925139) (lf 12147925139)) (node (lf 864792845495992472) (lf 8265060173910305767468) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 122060556353738) (lf 7674584206371291693076) (lf 122060556353738) (lf 122060556353738)) (lf 3506491)) (node (node (lf 972878684850667656) (lf 100065222492214) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 55531042086981) (lf 900818886755680308) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 1153055655092715542) (lf 7315693605) (lf 7315693605)) (lf 3195235))) (node (node (node (lf 1105927) (lf 83568521404440) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 8265006119719660945432) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871749) (lf 1071986461069115419) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880243) (lf 9002947964452679057476) (lf 16577880243) (lf 16577880243))) (node (node (lf 1171471) (lf 100063880175670) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 918821190637289502) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 1153051256106614792) (lf 1761367) (lf 1761367)) (node (lf 3326217) (lf 9076861061328427384936) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279848181766) (lf 1008889889079164952) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 104466222563498) (lf 8264952088618760306734) (lf 104466222563498) (lf 104466222563498)) (node (lf 6376054815) (lf 8560226080294565445652) (lf 6376054815) (lf 6376054815)) (lf 3211591)) (node (node (lf 122058542669974) (lf 109960827469896) (lf 122058542669974) (lf 122058542669974)) (node (lf 98531217821735768159698950) (lf 864791189650931766) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986815079) (lf 1153035864822644772) (lf 7986815079) (lf 7986815079)) (lf 3473785))) (node (node (node (lf 11208351879) (lf 918823944785068062) (lf 11208351879) (lf 11208351879)) (node (lf 11745452175) (lf 1008889885857841176) (lf 11745452175) (lf 11745452175)) (node (lf 61028331806791) (lf 1153003977105915912) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986896951) (lf 972891882009526342) (lf 7986896951) (lf 7986896951))) (node (node (lf 783705509597364358) (lf 105561438314560) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730989123407855638) (lf 7895990184446622285868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 1153049057351761932) (lf 135804653068487) (lf 135804653068487)) (lf 3178789)) (node (node (lf 118209782145159) (lf 819749699845537836) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362592303) (lf 864786794288775214) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474257) (lf 9002758787979561713686) (lf 141302345474257) (lf 141302345474257)) (lf 3408207)) (node (node (lf 29140078338053) (lf 6346391613663047041048) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259970569) (lf 900825486912454720) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 9002947947960004640806) (lf 16577781927) (lf 16577781927)) (lf 107212988088350)))) (node (node (node (node (lf 1597575) (lf 13087408206) (lf 1597575) (lf 1597575)) (node (lf 12416508069) (lf 8264916047727113371672) (lf 12416508069) (lf 12416508069)) (node (lf 128107668906121) (lf 109959484964936) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 972891881070002232) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268844169) (lf 918841537910636588) (lf 10268844169) (lf 10268844169)) (node (lf 3691421747) (lf 7895990176750040891422) (lf 3691421747) (lf 3691421747)) (node (lf 5436448841) (lf 8707745983091911983112) (lf 5436448841) (lf 5436448841)) (node (lf 14020088513050675347516) (lf 1062968273274765392) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14161191059) (lf 5637783619) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 7896071249239915102252) (lf 3825639449) (lf 3825639449)) (node (lf 761883) (lf 1153035863346249742) (lf 761883) (lf 761883)) (lf 3375413)) (node (node (lf 101715094462613) (lf 864790094165835828) (lf 101715094462613) (lf 101715094462613)) (node (lf 17248559289) (lf 7084369478396991160372) (lf 17248559289) (lf 17248559289)) (node (lf 1990891) (lf 1153035863883120662) (lf 1990891) (lf 1990891)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 774702703288090648) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 810731501447970840) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 1098959681194197012) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449944145) (lf 1153051259327840312) (lf 7449944145) (lf 7449944145))) (node (node (lf 9731940491) (lf 878307492533633076) (lf 9731940491) (lf 9731940491)) (node (lf 64324987297813) (lf 819742001921966110) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704933395) (lf 1044953869933412360) (lf 5704933395) (lf 5704933395)) (node (lf 3285391) (lf 1099005866923688040) (lf 3285391) (lf 3285391))) (node (node (lf 12147925125) (lf 123158389555296) (lf 12147925125) (lf 12147925125)) (node (lf 1007677) (lf 94566322126892) (lf 1007677) (lf 1007677)) (node (lf 8389402717) (lf 972878684514353172) (lf 8389402717) (lf 8389402717)) (lf 3408193)) (node (node (lf 14832279693) (lf 900825488254632000) (lf 14832279693) (lf 14832279693)) (node (lf 1026932878649893058) (lf 900818889842688052) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906709733) (lf 7674728330355460833316) (lf 15906709733) (lf 15906709733)) (lf 3375473))) (node (node (node (lf 4764803079) (lf 1008913529116033048) (lf 4764803079) (lf 4764803079)) (node (lf 90673421238057828838834188) (lf 900803493995544600) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 140753327054956) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389566549) (lf 1062968272469459012) (lf 8389566549) (lf 8389566549))) (node (node (lf 9961593097067773902854) (lf 918839888039215168) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9002857885867424759972) (lf 918821193724297246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248672278) (lf 9002686724887965515788) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195157) (lf 9076897092324469669996) (lf 3195157) (lf 3195157))) (node (node (lf 87421443301511) (lf 810734804009386014) (lf 87421443301511) (lf 87421443301511)) (node (lf 8389140541) (lf 7527091332868290822190) (lf 8389140541) (lf 8389140541)) (node (lf 15101321375) (lf 1098997066267262996) (lf 15101321375) (lf 15101321375)) (lf 3375433)) (node (node (lf 6510092319) (lf 1008918476381487180) (lf 6510092319) (lf 6510092319)) (node (lf 1035937878814244998) (lf 8265042165009354391606) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 1153049058962374692) (lf 7449927719) (lf 7449927719)) (lf 3219847))) (node (node (node (lf 13356032135) (lf 86866653634590) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 1008889887736987672) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232104501263) (lf 7305658325498614562824) (lf 52232104501263) (lf 52232104501263)) (node (lf 16577880279) (lf 9002947965552190685254) (lf 16577880279) (lf 16577880279))) (node (node (lf 79724190736521) (lf 109956397858883) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 7379508371979579588652) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 8559955861018387841038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162407)) (node (node (lf 7896026202252887867526) (lf 94567664304172) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228243487) (lf 8265042160611307880494) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564942040) (lf 8560117995003019984918) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3539279)) (node (node (lf 10773348927598900822020) (lf 7084261376612771282968) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 119310502125765) (lf 8265060184905422045248) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638257865) (lf 140751985229862) (lf 15638257865) (lf 15638257865)) (lf 95668451541038))))) (node (node (node (node (node (lf 90117) (lf 105562780467235) (lf 90117) (lf 90117)) (node (lf 10846928735012479320070) (lf 7895918115857467949080) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614601) (lf 105561438404672) (lf 114912455614601) (lf 114912455614601)) (node (lf 109412288176133265261412394) (lf 7305793459875714990136) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9740205143286557491204) (lf 1008913529518686238) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953444525) (lf 774706002561171486) (lf 12953444525) (lf 12953444525)) (node (lf 100949364644900102929465358) (lf 7305739390291907379208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1112522164304265398) (lf 1098997069622706246) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9731940489) (lf 109964250021960) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 8264952087519248678956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509721) (lf 972878684111699982) (lf 123709622509721) (lf 123709622509721)) (lf 3326247)) (node (node (lf 13745439023113) (lf 810743600102408238) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292319) (lf 8265060175009817395246) (lf 12819292319) (lf 12819292319)) (node (lf 843843) (lf 8560172038198548529174) (lf 843843) (lf 843843)) (lf 3424597))) (node (node (node (lf 1597587) (lf 117660831580246) (lf 1597587) (lf 1597587)) (node (lf 1908903) (lf 7527055291976643887128) (lf 1908903) (lf 1908903)) (node (lf 8560262142083443769480) (lf 112158508171340) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1067481769849749676) (lf 9076734934150581715000) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1138699) (lf 1008913530458210348) (lf 1138699) (lf 1138699)) (node (lf 12282388627) (lf 7527082316872943042590) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 8560181037701221892104) (lf 114912724066449) (lf 114912724066449)) (node (lf 17248936159) (lf 9003056057440805912656) (lf 17248936159) (lf 17248936159))) (node (node (lf 46732801122323) (lf 8322138179) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526455) (lf 900814489111822380) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 1153049057485979662) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3408183)) (node (node (lf 101715094446217) (lf 963869285968166964) (lf 101715094446217) (lf 101715094446217)) (node (lf 680003) (lf 7527136372163099492404) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 140751985098774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 864774695634100248) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 8264961083723387158552) (lf 15772000427) (lf 15772000427)) (node (lf 100344827885064449117683724) (lf 1071957873766367259) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 202317522337872) (lf 8560181070686570725444) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 112709673787525) (lf 1008905279020490804) (lf 112709673787525) (lf 112709673787525)) (node (lf 101716973740181) (lf 7896071241543333707806) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327672045637) (lf 140751984984072) (lf 64327672045637) (lf 64327672045637)) (node (lf 3547567) (lf 140753327816812) (lf 3547567) (lf 3547567))) (node (node (lf 47832447000599) (lf 819738704729260056) (lf 47832447000599) (lf 47832447000599)) (node (lf 94905178124558540946620442) (lf 6715425586424339398702) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1843421) (lf 7674728321559367811092) (lf 1843421) (lf 1843421)) (lf 3547567)) (node (node (lf 1302559) (lf 1008911879311720512) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 1008905279020580916) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 1153030367264423972) (lf 15906676933) (lf 15906676933)) (lf 3162487))) (node (node (node (lf 4764917767) (lf 878296495940796446) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 7896125281440327368728) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 8707529810309797806088) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443654372) (lf 1153049061109858372) (lf 16443654372) (lf 16443654372))) (node (node (lf 87420906365063) (lf 107215269249088) (lf 87420906365063) (lf 87420906365063)) (node (lf 34638441930791) (lf 1008893184392724510) (lf 34638441930791) (lf 34638441930791)) (node (lf 122610110881991) (lf 8707691942095406694412) (lf 122610110881991) (lf 122610110881991)) (lf 3359007)) (node (node (lf 118209782161559) (lf 86871082909726) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559213) (lf 819750798014988334) (lf 12953559213) (lf 12953559213)) (node (lf 6510321745) (lf 9003074038853966594068) (lf 6510321745) (lf 6510321745)) (lf 3375437)) (node (node (lf 303139) (lf 9664692302) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 1008906378532257846) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 7674728331454972461094) (lf 16577798375) (lf 16577798375)) (lf 3473789)))) (node (node (node (node (lf 1138821) (lf 109962102702152) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 6641602569237720039448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013061) (lf 8265105220901695832128) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 8707746009480191049784) (lf 16040943787) (lf 16040943787))) (node (node (lf 110510650499207) (lf 810742495423397932) (lf 110510650499207) (lf 110510650499207)) (node (lf 12953444497) (lf 774706005648179230) (lf 12953444497) (lf 12953444497)) (node (lf 44535523156041) (lf 8707691939896383438856) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852597305) (lf 8781713137456840015942) (lf 7852597305) (lf 7852597305))) (node (node (lf 936828446616682632) (lf 963882476215304259) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339772813337) (lf 7527091331768779194412) (lf 31339772813337) (lf 31339772813337)) (node (lf 123159866687640) (lf 972885281181564942) (lf 123159866687640) (lf 123159866687640)) (lf 3506477)) (node (node (lf 31337759301641) (lf 918829991159496750) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564831) (lf 1008901980485697582) (lf 1564831) (lf 1564831)) (node (lf 1990885) (lf 7674737329858134196246) (lf 1990885) (lf 1990885)) (lf 3408215))) (node (node (node (lf 1409359877) (lf 10939924604) (lf 1409359877) (lf 1409359877)) (node (lf 1351817) (lf 8264925054926368129048) (lf 1351817) (lf 1351817)) (node (lf 15772262603) (lf 1008918475039309900) (lf 15772262603) (lf 15772262603)) (node (lf 7449731119) (lf 1098997068683182136) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 864786796906020910) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 8264952079822667284510) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912656949392) (lf 972891877848776712) (lf 114912656949392) (lf 114912656949392)) (node (lf 140753462083774) (lf 9076861048134287851600) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 10182981059645284720644) (lf 10939760724) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 106115288703129) (lf 918828887218683948) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827027) (lf 8559964871516177481748) (lf 1827027) (lf 1827027)) (lf 3359035)) (node (node (lf 828746454143238280) (lf 900819990696493110) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1728707) (lf 8265006135112823734324) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 9076861016248450646038) (lf 7047258181) (lf 7047258181)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 918823944382414872) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 864774696573861912) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 1062963869524000848) (lf 114912724082885) (lf 114912724082885)) (node (lf 111830139851395719213236274) (lf 972891881875308612) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13758472325) (lf 918834384642531382) (lf 13758472325) (lf 13758472325)) (node (lf 103916265447573) (lf 900806792530427934) (lf 103916265447573) (lf 103916265447573)) (node (lf 12544308438262509879316) (lf 8781713103371979554824) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3227913) (lf 140753998905462) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 83572548026392) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564851) (lf 810743595673223214) (lf 1564851) (lf 1564851)) (node (lf 6510338127) (lf 8560181044298291658772) (lf 6510338127) (lf 6510338127)) (lf 3293509)) (node (node (lf 122606218043535) (lf 109960827142216) (lf 122606218043535) (lf 122606218043535)) (node (lf 47834057990151) (lf 7379562420672666271798) (lf 47834057990151) (lf 47834057990151)) (node (lf 15369543845) (lf 8781587017975575740452) (lf 15369543845) (lf 15369543845)) (lf 3408249))) (node (node (node (lf 11208302727) (lf 864777994370547742) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 963853888912998424) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 7674521149379438624776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 134706416615604) (lf 1153051260133146692) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 96217938911367) (lf 1008911876090257472) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424633258023) (lf 6641611587432091074604) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 8707800028486463782924) (lf 135804250415255) (lf 135804250415255)) (lf 3178785)) (node (node (lf 100615985488007) (lf 86871083286558) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548461) (lf 864786791604420654) (lf 1548461) (lf 1548461)) (node (lf 141302345490641) (lf 9002749780780306956310) (lf 141302345490641) (lf 141302345490641)) (lf 3490125)) (node (node (lf 1400995) (lf 1008923973939626070) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 900825484228100160) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1153030367398641702) (lf 16040911047) (lf 16040911047)) (lf 107212585435160)))) (node (node (node (node (lf 1138823) (lf 112159850332227) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 774702704026288152) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 918844283468480584) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501005) (lf 972886383511781432) (lf 8389501005) (lf 8389501005))) (node (node (lf 110510650499205) (lf 878307491996762156) (lf 110510650499205) (lf 110510650499205)) (node (lf 1581201) (lf 7527055295275178770462) (lf 1581201) (lf 1581201)) (node (lf 5436465225) (lf 7674728314962298044424) (lf 5436465225) (lf 5436465225)) (node (lf 206715971502136) (lf 1153055658313941062) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 5570207763) (lf 112161125793868) (lf 5570207763) (lf 5570207763)) (node (lf 3825655833) (lf 7527136367765052981292) (lf 3825655833) (lf 3825655833)) (node (lf 778333) (lf 8707800029585975410702) (lf 778333) (lf 778333)) (lf 3457327)) (node (node (lf 3825410057) (lf 1008901983707070510) (lf 3825410057) (lf 3825410057)) (node (lf 1441187619047702584) (lf 95665833803822) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 8560226081394077073430) (lf 1990887) (lf 1990887)) (lf 3539287))) (node (node (node (lf 4630618117) (lf 711652308504789016) (lf 4630618117) (lf 4630618117)) (node (lf 1908873) (lf 7379508360984463310872) (lf 1908873) (lf 1908873)) (node (lf 44535388921925) (lf 123153624596558) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344877742) (lf 1153049060304551992) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1155085) (lf 1008901980485607470) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 7527091324072197799966) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728595) (lf 9002947931467330224136) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 1153055658985029712) (lf 3187075) (lf 3187075))) (node (node (lf 10268876933) (lf 117656066375747) (lf 10268876933) (lf 10268876933)) (node (lf 516157) (lf 918828890305691692) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 8560027921910960783380) (lf 1810525) (lf 1810525)) (lf 3522875)) (node (node (lf 972878684850651272) (lf 963870385479794742) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 97926681079912863791333380) (lf 900818887158333492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 1153056754604359702) (lf 7852564549) (lf 7852564549)) (lf 3342691))) (node (node (node (lf 1006706695) (lf 963853888912908312) (lf 1006706695) (lf 1006706695)) (node (lf 11068316684945203691532) (lf 864774699660869656) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 112713566560397) (lf 1108015258624950299) (lf 112713566560397) (lf 112713566560397)) (node (lf 16309182643) (lf 9076734940747651481668) (lf 16309182643) (lf 16309182643))) (node (node (lf 25840603750411) (lf 900825489529700416) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859460757) (lf 918821191039942686) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426780905495) (lf 1153052355618258952) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195149) (lf 1153051262549065832) (lf 3195149) (lf 3195149))) (node (node (lf 87421443301523) (lf 83572548403224) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548349) (lf 810743598760230958) (lf 1548349) (lf 1548349)) (node (lf 6375989279) (lf 9002947938064399990804) (lf 6375989279) (lf 6375989279)) (lf 3227975)) (node (node (lf 122058542669966) (lf 112159850348620) (lf 122058542669966) (lf 122058542669966)) (node (lf 118210990497927) (lf 8265006136212335362102) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 1044953871812460580) (lf 7047274567) (lf 7047274567)) (lf 3506553))) (node (node (node (lf 13355835527) (lf 918821190502998046) (lf 13355835527) (lf 13355835527)) (node (lf 11745419407) (lf 83571205898264) (lf 11745419407) (lf 11745419407)) (node (lf 44535523106831) (lf 7674584199774221926408) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986798679) (lf 8560226107782356140102) (lf 7986798679) (lf 7986798679))) (node (node (lf 783713206245908618) (lf 107215269625920) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 101717107957911) (lf 8264925065921484406828) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 8781713105571002810380) (lf 135804116066455) (lf 135804116066455)) (lf 3195173)) (node (node (lf 6715326495144419672198) (lf 864785696119324716) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592287) (lf 7527172397661583638574) (lf 4362592287) (lf 4362592287)) (node (lf 141302345441489) (lf 1153012774138593302) (lf 141302345441489) (lf 141302345441489)) (lf 3440975)) (node (node (lf 55528894341157) (lf 6420178589958019465240) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 918839882334961728) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 9076734924254977064998) (lf 15503777959) (lf 15503777959)) (lf 94568939913260)))) (node (node (node (node (lf 1204363) (lf 10939924564) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 774702707113295896) (lf 11208532105) (lf 11208532105)) (node (lf 8560262142083443769540) (lf 963880279742267464) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307833233612) (lf 8560226100085774745656) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 110511187435657) (lf 94563235029036) (lf 110511187435657) (lf 110511187435657)) (node (lf 7717953587) (lf 8264925058224903012382) (lf 7717953587) (lf 7717953587)) (node (lf 6510223437) (lf 9002893888271801679880) (lf 6510223437) (lf 6510223437)) (node (lf 14020088513050675216444) (lf 1071975472529522768) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12013723795) (lf 117653516173379) (lf 12013723795) (lf 12013723795)) (node (lf 4362543129) (lf 8265006130714777223212) (lf 4362543129) (lf 4362543129)) (node (lf 778323) (lf 1044953870336065550) (lf 778323) (lf 778323)) (lf 3391797)) (node (node (lf 119307280507029) (lf 900818891184865332) (lf 119307280507029) (lf 119307280507029)) (node (lf 1153027620231151800) (lf 7379517383576880857140) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 1044953870872936470) (lf 1925315) (lf 1925315)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 783715955561054232) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 8264952076524132401176) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 1098960780705824790) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315726417) (lf 9003083065844430651448) (lf 7315726417) (lf 7315726417))) (node (node (lf 112709673787531) (lf 900818886352986164) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337380) (lf 7379562407478526738462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1062968268442927112) (lf 14430134419) (lf 14430134419)) (node (lf 3350935) (lf 1108013066178445416) (lf 3350935) (lf 3350935))) (node (node (lf 810731505810817156) (lf 711652313672171544) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516147) (lf 1008900880974118956) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 8560117993903508357140) (lf 6241820749) (lf 6241820749)) (lf 3440961)) (node (node (lf 12617678988) (lf 918839886764146752) (lf 12617678988) (lf 12617678988)) (node (lf 918844288368394372) (lf 918833285265195060) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16443580645) (lf 972885282657959972) (lf 16443580645) (lf 16443580645)) (lf 3408241))) (node (node (node (lf 1543626759) (lf 89620399226904) (lf 1543626759) (lf 1543626759)) (node (lf 11068532865973856010252) (lf 8265042148516679974936) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912724033677) (lf 972855593964519432) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566517) (lf 1098997069488488516) (lf 8389566517) (lf 8389566517))) (node (node (lf 9961593105863866925062) (lf 918839882200670272) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 9002857885867424759956) (lf 86867056377886) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12618104422856248573974) (lf 1153003977374351372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3277077) (lf 1153055660864077932) (lf 3277077) (lf 3277077))) (node (node (lf 100615985504407) (lf 819742003264143390) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094074925) (lf 819750794927980590) (lf 4094074925) (lf 4094074925)) (node (lf 1827031) (lf 1108004265522020372) (lf 1827031) (lf 1827031)) (lf 3408201)) (node (node (lf 6510092313) (lf 112159850725452) (lf 6510092313) (lf 6510092313)) (node (lf 8486466154191170060422) (lf 900819989354315830) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 8781713118765142343716) (lf 7986798663) (lf 7986798663)) (lf 3375485))) (node (node (node (lf 1122313) (lf 86867056287774) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 6641602572536254922782) (lf 131403384971407) (lf 131403384971407)) (node (lf 61028197523471) (lf 7674593206973476683784) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577880247) (lf 9076734941847163109446) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956877) (lf 109964249645128) (lf 9731956877) (lf 9731956877)) (node (lf 7010591510958326464662) (lf 7527082324569524437036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 7674521152677973508110) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211559)) (node (node (lf 7896026205551489900678) (lf 94567664353324) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953575607) (lf 900815591307804718) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 9002839852772854530070) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178833)) (node (node (lf 12148121765) (lf 7379409281792660979736) (lf 12148121765) (lf 12148121765)) (node (lf 128106595147973) (lf 918839885421969472) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241481) (lf 8707908129171172032550) (lf 15638241481) (lf 15638241481)) (lf 107214061830190))))) (node (node (node (node (node (lf 155653) (lf 105564056191040) (lf 155653) (lf 155653)) (node (lf 10847144912193109418018) (lf 8264852997332330070040) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128107668906183) (lf 963875879145603136) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 7674728341350577111096) (lf 16040960235) (lf 16040960235))) (node (node (lf 1188989885655097350) (lf 89620801880094) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 11745468561) (lf 774706002963824670) (lf 11745468561) (lf 11745468561)) (node (lf 100949364644900102929432590) (lf 7674674271766769500168) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986913385) (lf 140751985492038) (lf 7986913385) (lf 7986913385))) (node (node (lf 114908697043081) (lf 112155421147203) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 810742499248603180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441666201) (lf 8560117990604973473806) (lf 119311441666201) (lf 119311441666201)) (lf 3375405)) (node (node (lf 31337759301653) (lf 819750799357165614) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564855) (lf 918829989817319470) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 8707745990788493377558) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473749))) (node (node (node (lf 7158066364012550996100) (lf 123154966773795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637880999) (lf 783709903281045528) (lf 15637880999) (lf 15637880999)) (node (lf 8560262142083443753096) (lf 1008918473160163404) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307430383788) (lf 1153035866164822072) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1006739467) (lf 94568939749420) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 810734799580200990) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556881) (lf 8707754990291166740488) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248936127) (lf 1153049061915164752) (lf 17248936127) (lf 17248936127))) (node (node (lf 46732801155093) (lf 117653516222531) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115288719513) (lf 7896107278036934131756) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827037) (lf 8781713106670514438158) (lf 1827037) (lf 1827037)) (lf 3424567)) (node (node (lf 119307280490633) (lf 1008905282241953844) (lf 119307280490633) (lf 119307280490633)) (node (lf 1614019) (lf 864790089736650804) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 8707908120375079010326) (lf 1876069) (lf 1876069)) (lf 3440993))) (node (node (node (lf 11074117765) (lf 864780748853870616) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 819738703387082776) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 1071957874639224888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 202317388120144) (lf 8707755023276515573828) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 11611021453) (lf 1008913530995081268) (lf 11611021453) (lf 11611021453)) (node (lf 99517816152213) (lf 8265006123018195828766) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 8707908112678497615880) (lf 64327135043605) (lf 64327135043605)) (node (lf 3383707) (lf 140753462034542) (lf 3383707) (lf 3383707))) (node (node (lf 47830836371475) (lf 864774701003046936) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 7084360467899201519662) (lf 1564861) (lf 1564861)) (node (lf 1810637) (lf 8560172037099036901396) (lf 1810637) (lf 1810637)) (lf 3178821)) (node (node (lf 2080563215) (lf 105562780958784) (lf 2080563215) (lf 2080563215)) (node (lf 47834058006599) (lf 98964368638004) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676901) (lf 972891879727824932) (lf 15906676901) (lf 15906676901)) (lf 3252619))) (node (node (node (lf 4765048839) (lf 783715955963707422) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 8265060162915189489688) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 1153002877594271752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 134706416615604) (lf 8781713136357328388164) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 96216999387271) (lf 105558753960000) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339772698647) (lf 86869740781598) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881943) (lf 9002839847275296391180) (lf 122610110881943) (lf 122610110881943)) (lf 3473695)) (node (node (lf 100615985488019) (lf 86871082958878) (lf 100615985488019) (lf 100615985488019)) (node (lf 1581245) (lf 7379562416274619760686) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348688) (lf 9076861015148939018260) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391821)) (node (node (lf 319523) (lf 117657408553044) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 1008906380411404342) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 972885282792177702) (lf 15638257863) (lf 15638257863)) (lf 3506557)))) (node (node (node (node (lf 1204357) (lf 109960827043907) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 7084324427007554584600) (lf 12282355879) (lf 12282355879)) (node (lf 128107132035269) (lf 963875881695756352) (lf 128107132035269) (lf 128107132035269)) (node (lf 15772246187) (lf 9002893914660080746552) (lf 15772246187) (lf 15772246187))) (node (node (lf 10268778631) (lf 819749694678155308) (lf 10268778631) (lf 10268778631)) (node (lf 1581229) (lf 6641611579735509680158) (lf 1581229) (lf 1581229)) (node (lf 53331750412365) (lf 9002839845076273135624) (lf 53331750412365) (lf 53331750412365)) (node (lf 206716105818168) (lf 9003074066341757288518) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1204243) (lf 1008918477656555596) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 8264961094718503436332) (lf 3825655861) (lf 3825655861)) (node (lf 119311374549144) (lf 1153029266276384782) (lf 119311374549144) (lf 119311374549144)) (lf 3522861)) (node (node (lf 1677893641) (lf 95667175931950) (lf 1677893641) (lf 1677893641)) (node (lf 1581121) (lf 95665833754670) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 972886381230080022) (lf 1876163) (lf 1876163)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 9664692291) (lf 2483101701) (lf 2483101701)) (node (lf 1908901) (lf 783709906368053272) (lf 1908901) (lf 1908901)) (node (lf 13758980235) (lf 117653516222542) (lf 13758980235) (lf 13758980235)) (node (lf 61030076637231) (lf 1108004267937939512) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 11476787339) (lf 864786790463569966) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864371) (lf 810734802667208734) (lf 64325255864371) (lf 64325255864371)) (node (lf 123159329734800) (lf 8560226073697495678984) (lf 123159329734800) (lf 123159329734800)) (node (lf 135255903944894) (lf 1153051260938453072) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 10268876947) (lf 8322187331) (lf 10268876947) (lf 10268876947)) (node (lf 12416622745) (lf 918828887621337132) (lf 12416622745) (lf 12416622745)) (node (lf 1827019) (lf 9002686729286012026900) (lf 1827019) (lf 1827019)) (lf 3391803)) (node (node (lf 972861642219094152) (lf 918834389206007862) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1613893) (lf 864790092823658548) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1153051257046138902) (lf 7047258149) (lf 7047258149)) (lf 3539297))) (node (node (node (lf 13221798021) (lf 89620398850072) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964965) (lf 864774696976515096) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323595) (lf 1098992666072973339) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577896691) (lf 8560226106682844512324) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758734477) (lf 100061195821110) (lf 13758734477) (lf 13758734477)) (node (lf 101716973625493) (lf 8265042151815214858270) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 9003074032256896827400) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260681) (lf 8781713156148537688168) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 83572548075544) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564843) (lf 810743596075876398) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 1153030366190682132) (lf 6510338079) (lf 6510338079)) (lf 3342661)) (node (node (lf 104464276177038) (lf 963880281084444744) (lf 104464276177038) (lf 104464276177038)) (node (lf 98531217785703672605851654) (lf 7527136373262611120182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 9002947946860493013028) (lf 1892455) (lf 1892455)) (lf 3424633))) (node (node (node (lf 13355786375) (lf 878307491057238046) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 1008889885857792024) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854107422429315212) (lf 972859992011096072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443539636) (lf 1153055658179723332) (lf 16443539636) (lf 16443539636))) (node (node (lf 6420178585566483398790) (lf 1008913531800387648) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34638307581975) (lf 7084333445201925619756) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164807) (lf 140751985016844) (lf 135804116164807) (lf 135804116164807)) (lf 3244321)) (node (node (lf 118208171532423) (lf 783720902826508332) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564735) (lf 7896071250339426730030) (lf 1564735) (lf 1564735)) (node (lf 123709890961617) (lf 1153011674626949142) (lf 123709890961617) (lf 123709890961617)) (lf 3539277)) (node (node (lf 1466531) (lf 117657408864342) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 7896107289032050409536) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 972891879862042662) (lf 16040911015) (lf 16040911015)) (lf 89620802043934)))) (node (node (node (node (lf 1204359) (lf 112163273441356) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 774702704428941336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668971721) (lf 109959484915784) (lf 128107668971721) (lf 128107668971721)) (node (lf 8389500973) (lf 8560181064089500958776) (lf 8389500973) (lf 8389500973))) (node (node (lf 110511187370117) (lf 900814488306475052) (lf 110511187370117) (lf 110511187370117)) (node (lf 105564794618000) (lf 783713201815928862) (lf 105564794618000) (lf 105564794618000)) (node (lf 6510223439) (lf 972885280778911752) (lf 6510223439) (lf 6510223439)) (node (lf 1024123) (lf 1153056757825585222) (lf 1024123) (lf 1024123))) (node (node (lf 10134659219) (lf 112158508154947) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542169) (lf 864785691690139692) (lf 35737953542169) (lf 35737953542169)) (node (lf 761939) (lf 8781587005880947834894) (lf 761939) (lf 761939)) (lf 3506479)) (node (node (lf 10330428896601853558792) (lf 95667176308782) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559225) (lf 963865986091106350) (lf 12953559225) (lf 12953559225)) (node (lf 1892547) (lf 9002947939163911618582) (lf 1892547) (lf 1892547)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 878288798956634136) (lf 2483200005) (lf 2483200005)) (node (lf 15637880969) (lf 7527082313574408159256) (lf 15637880969) (lf 15637880969)) (node (lf 59928551710789) (lf 123153624596564) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976937) (lf 9003074058645175894072) (lf 7449976937) (lf 7449976937))) (node (node (lf 1206988890263601156) (lf 95665833664558) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 64325255864341) (lf 819741999237611550) (lf 64325255864341) (lf 64325255864341)) (node (lf 5839167571) (lf 9076734907762302648328) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 1153056758496673872) (lf 3195139) (lf 3195139))) (node (node (lf 12147957909) (lf 123156242071648) (lf 12147957909) (lf 12147957909)) (node (lf 499763) (lf 963864884029276204) (lf 499763) (lf 499763)) (node (lf 6510321749) (lf 8560036929110215540756) (lf 6510321749) (lf 6510321749)) (lf 3350935)) (node (node (lf 253979) (lf 1008906381753581622) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 7896107282434980642868) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 7674593222366639472676) (lf 7852564517) (lf 7852564517)) (lf 3359083))) (node (node (node (lf 1543577607) (lf 1008895936929988632) (lf 1543577607) (lf 1543577607)) (node (lf 11068532865973856059428) (lf 7527172385566955733016) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130305886871693) (lf 1108015258960576620) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 1153035866970128452) (lf 2007157) (lf 2007157))) (node (node (lf 43433863536651) (lf 900825483422752832) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702322458773) (lf 7896125284738862252062) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672326) (lf 1153055654153191432) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3244301) (lf 1153056760107286632) (lf 3244301) (lf 3244301))) (node (node (lf 100615582834835) (lf 774706006990356510) (lf 100615582834835) (lf 100615582834835)) (node (lf 4362575925) (lf 7084369475098456277038) (lf 4362575925) (lf 4362575925)) (node (lf 15101321431) (lf 1153035863748902932) (lf 15101321431) (lf 15101321431)) (lf 3293511)) (node (node (lf 4362330137) (lf 112159850397772) (lf 4362330137) (lf 4362330137)) (node (lf 1035945575462789314) (lf 864791192335286326) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 140751985213476) (lf 7047274535) (lf 7047274535)) (lf 3539321))) (node (node (node (lf 11208417415) (lf 918841536971112478) (lf 11208417415) (lf 11208417415)) (node (lf 16040452263) (lf 8265105198911463276568) (lf 16040452263) (lf 16040452263)) (node (lf 61028197556295) (lf 972867688592605192) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986667575) (lf 8707800060372300988486) (lf 7986667575) (lf 7986667575))) (node (node (lf 783713206245908614) (lf 918844280247222339) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135802102669463) (lf 783720901484331052) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061571270) (lf 9003074034455920082956) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3309861)) (node (node (lf 7895918115861830975622) (lf 900814493138354220) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309039) (lf 900815588623450158) (lf 4228309039) (lf 4228309039)) (node (lf 9445746397716005191888) (lf 7674674279463350894614) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457359)) (node (node (lf 10773348927599370608674) (lf 6641539518842936737816) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12101532530700077023300) (lf 918839882737614912) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1908841) (lf 1153035864956862502) (lf 1908841) (lf 1908841)) (lf 94567664214060)))) (node (node (node (node (lf 1335435) (lf 9664364611) (lf 1335435) (lf 1335435)) (node (lf 15637733541) (lf 6641611576436974796824) (lf 15637733541) (lf 15637733541)) (node (lf 7969930299079227113608) (lf 1008916276016054344) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 130307833233580) (lf 8707800052675719594040) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13490069641) (lf 94563637682220) (lf 13490069641) (lf 13490069641)) (node (lf 12282405043) (lf 783713204902936606) (lf 12282405043) (lf 12282405043)) (node (lf 6510223433) (lf 1153029265873731592) (lf 6510223433) (lf 6510223433)) (node (lf 14020088513050138345532) (lf 1098997070293794896) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14161207443) (lf 123156241842254) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 864785694777147436) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 1071975468100337678) (lf 778315) (lf 778315)) (lf 3424565)) (node (node (lf 101715094462601) (lf 918833289694380084) (lf 101715094462601) (lf 101715094462601)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 1062968269382451222) (lf 1925283) (lf 1925283)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 810737553325326360) (lf 10000343173) (lf 10000343173)) (node (lf 3154468875) (lf 810731504132325400) (lf 3154468875) (lf 3154468875)) (node (lf 59928551661581) (lf 140747554906134) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657385143260479568) (lf 1153055657374416952) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 11610988683) (lf 918833285130903604) (lf 11610988683) (lf 11610988683)) (node (lf 93091568025198314593337364) (lf 7527136360068471586846) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089988771729391762) (lf 1071975467697684488) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 3416479) (lf 140753059381352) (lf 3416479) (lf 3416479))) (node (node (lf 1237015) (lf 774702708455473176) (lf 1237015) (lf 1237015)) (node (lf 516139) (lf 94566322176044) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 8707691946493453205524) (lf 8389369941) (lf 8389369941)) (lf 3473729)) (node (node (lf 14765162636) (lf 105562780581952) (lf 14765162636) (lf 14765162636)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1153029267752779812) (lf 15638241477) (lf 15638241477)) (lf 3457393))) (node (node (node (lf 2617368583) (lf 83571205759000) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 900803496679899160) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323533) (lf 9002650693891923230728) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852564533) (lf 1108004268743245892) (lf 7852564533) (lf 7852564533))) (node (node (lf 81605370723245044522893318) (lf 918841539252813888) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 9002839869819446395028) (lf 963857187447881758) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748167) (lf 9002758782482003574796) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162391) (lf 1153056760375722092) (lf 3162391) (lf 3162391))) (node (node (lf 118208171548823) (lf 864777999537930270) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107765) (lf 819750795330633774) (lf 8389107765) (lf 8389107765)) (node (lf 14967038111) (lf 8707908119275567382548) (lf 14967038111) (lf 14967038111)) (lf 3424585)) (node (node (lf 158333969612824) (lf 9664364622) (lf 158333969612824) (lf 158333969612824)) (node (lf 1035945575395639430) (lf 8265060179407863906358) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 9076861023945032040484) (lf 7986798631) (lf 7986798631)) (lf 3391869))) (node (node (node (lf 1188963496369373188) (lf 107212987596830) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403384938639) (lf 7084324430306089467934) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644900102929465414) (lf 972868788104249352) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577781975) (lf 1153035867104346182) (lf 16577781975) (lf 16577781975))) (node (node (lf 114908697059469) (lf 109956800512067) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 810742496161595436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798002144061472918) (lf 1153003977508569102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227943)) (node (node (lf 7896026205551422750854) (lf 963864887921655852) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575583) (lf 918829986730311726) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564909264) (lf 1153022669743390742) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3244369)) (node (node (lf 12148056197) (lf 7526983234382605828120) (lf 12148056197) (lf 12148056197)) (node (lf 110514274869385) (lf 105558754050112) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 1153049059096592422) (lf 128108541542600) (lf 128108541542600)) (lf 98966986424372))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105562780491840) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 711652312329994264) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 1008911876090396736) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 972885284000137272) (lf 15906726091) (lf 15906726091))) (node (node (lf 1188989885655097348) (lf 86869740642334) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 1581231) (lf 7895981169550786134046) (lf 1581231) (lf 1581231)) (node (lf 100949364644899552838074382) (lf 972878683709046792) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7986913337) (lf 8707908146763358076998) (lf 7986913337) (lf 7986913337))) (node (node (lf 14026940557) (lf 112163272900684) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 7084369473998944649260) (lf 1515577) (lf 1515577)) (node (lf 123709622395033) (lf 9002839848374808018958) (lf 123709622395033) (lf 123709622395033)) (lf 3391789)) (node (node (lf 1677910025) (lf 864786795630952494) (lf 1677910025) (lf 1677910025)) (node (lf 12819226783) (lf 95663149400110) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 9002893895968383074326) (lf 1892581) (lf 1892581)) (lf 3539285))) (node (node (node (lf 1089541) (lf 123154966773827) (lf 1089541) (lf 1089541)) (node (lf 15637733513) (lf 783709903683698712) (lf 15637733513) (lf 15637733513)) (node (lf 1663051) (lf 112158508220492) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1044953873154637880) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 94566322036780) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 810734799982854174) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085524113) (lf 9002902895471056437256) (lf 123709085524113) (lf 123709085524113)) (node (lf 140753999085790) (lf 8781713142954398154832) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 46732801122309) (lf 123151745450051) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416639129) (lf 8265042159511796252716) (lf 12416639129) (lf 12416639129)) (node (lf 1810643) (lf 9076861011850404134926) (lf 1810643) (lf 1810643)) (lf 3506487)) (node (node (lf 119309428007061) (lf 98965711192116) (lf 119309428007061) (lf 119309428007061)) (node (lf 1630403) (lf 864790090139303988) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1153049058022850582) (lf 7315726437) (lf 7315726437)) (lf 3473761))) (node (node (node (lf 13221601413) (lf 864774695835664408) (lf 13221601413) (lf 13221601413)) (node (lf 8633859947400709554314) (lf 7379562404179991855128) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939107644646129676) (lf 1098987168514752539) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1990771) (lf 9002902928456405270596) (lf 1990771) (lf 1990771))) (node (node (lf 13758505101) (lf 98966986260532) (lf 13758505101) (lf 13758505101)) (node (lf 134702322573477) (lf 864777998195752990) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509879364) (lf 9003056017858387312648) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3178761) (lf 1108019663248212084) (lf 3178761) (lf 3178761))) (node (node (lf 30238650327047) (lf 900803498022076440) (lf 30238650327047) (lf 30238650327047)) (node (lf 1548467) (lf 7379508373079091216430) (lf 1548467) (lf 1548467)) (node (lf 1826911) (lf 9002893894868871446548) (lf 1826911) (lf 1826911)) (lf 3195205)) (node (node (lf 86441664369572064459407374) (lf 918844284810657864) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 56630687899719) (lf 1008905279020630068) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443547845) (lf 8560226089090658467876) (lf 16443547845) (lf 16443547845)) (lf 3277175))) (node (node (node (lf 9597689991) (lf 810734798842003486) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 918817895189413912) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 6124994647185017716744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443654324) (lf 9003074065242245660740) (lf 16443654324) (lf 16443654324))) (node (node (lf 96217938927759) (lf 107215269298240) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424767508519) (lf 963857189998084126) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 972885281047347212) (lf 135804250415303) (lf 135804250415303)) (lf 3490079)) (node (node (lf 118208171532435) (lf 963857191340261406) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685058221) (lf 7527136368864564609070) (lf 12685058221) (lf 12685058221)) (node (lf 123710025179345) (lf 1153055654958497812) (lf 123710025179345) (lf 123710025179345)) (lf 3440973)) (node (node (lf 1351843) (lf 123154966773844) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 7527172407557188288576) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 7674737338654227218470) (lf 15638257831) (lf 15638257831)) (lf 3539325)))) (node (node (node (node (lf 1335429) (lf 109964250185800) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 7379472332187444281368) (lf 11745419399) (lf 11745419399)) (node (lf 128107668906181) (lf 1008911877969543232) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 1153029269094957112) (lf 1941613) (lf 1941613))) (node (node (lf 110511187370119) (lf 864785697394393132) (lf 110511187370119) (lf 110511187370119)) (node (lf 1417361) (lf 7084333437505344225310) (lf 1417361) (lf 1417361)) (node (lf 5436465229) (lf 1153022668803866632) (lf 5436465229) (lf 5436465229)) (node (lf 1693418338862825528) (lf 9076861042636729712710) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1543675923) (lf 1008918473160097859) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558553) (lf 819749698503360556) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008925627905540248) (lf 972886380693209102) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3359023)) (node (node (lf 3825410069) (lf 95667175981102) (lf 3825410069) (lf 3825410069)) (node (lf 4362592313) (lf 963865983540953134) (lf 4362592313) (lf 4362592313)) (node (lf 1876131) (lf 1153030366324899862) (lf 1876131) (lf 1876131)) (lf 3473751))) (node (node (node (lf 4630585349) (lf 13087408252) (lf 4630585349) (lf 4630585349)) (node (lf 1515657) (lf 6715425574329711493144) (lf 1515657) (lf 1515657)) (node (lf 1053954476615417994) (lf 8322187342) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 61029808201775) (lf 140751985377336) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 13624270987) (lf 95663149309998) (lf 13624270987) (lf 13624270987)) (node (lf 64324987412517) (lf 7084369466302363254814) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159329702032) (lf 8707800026287440527368) (lf 123159329702032) (lf 123159329702032)) (node (lf 17248821441) (lf 9076870055333542608976) (lf 17248821441) (lf 17248821441))) (node (node (lf 99516071190675) (lf 1008923970718318659) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526425) (lf 7896125292435443646508) (lf 12953526425) (lf 12953526425)) (node (lf 1728715) (lf 1153003977911222292) (lf 1728715) (lf 1728715)) (lf 3473723)) (node (node (lf 972878684850667668) (lf 100065222443062) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 46734412161093) (lf 7527172400960118521908) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 1153052356557783062) (lf 7315693637) (lf 7315693637)) (lf 3162467))) (node (node (node (lf 7231862348606289805445) (lf 83568118751256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33538124849165) (lf 7896071238244798824472) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082829) (lf 1098992666543030352) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880275) (lf 8707800059272789360708) (lf 16577880275) (lf 16577880275))) (node (node (lf 7527046280383705464964) (lf 1008913531129298998) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025301) (lf 900806795214782494) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509764628) (lf 9076861008551869251592) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3293449) (lf 9003074085033454960744) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546404981246148614) (lf 963853892805378072) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466539) (lf 7896017207143898185774) (lf 1466539) (lf 1466539)) (node (lf 6376054863) (lf 972891878654083092) (lf 6376054863) (lf 6376054863)) (lf 3162439)) (node (node (lf 122056462221454) (lf 1008916277358231624) (lf 122056462221454) (lf 122056462221454)) (node (lf 98531217821732469624815622) (lf 864791189248278582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 9076734923155465437220) (lf 7449944167) (lf 7449944167)) (lf 3449251))) (node (node (node (lf 10134610055) (lf 900806791725080606) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594852366) (lf 83571205849112) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898083468) (lf 9002686722688942260232) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 1153056757691367492) (lf 2023543) (lf 2023543))) (node (node (lf 711647915559436422) (lf 105564056027200) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424633159703) (lf 7527055302971760164908) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 8707908114877520871436) (lf 135804116164759) (lf 135804116164759)) (lf 3277089)) (node (node (lf 118209782210711) (lf 810742500590780460) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362592311) (lf 8265006131814288850990) (lf 4362592311) (lf 4362592311)) (node (lf 141302345474265) (lf 7305658333195195957270) (lf 141302345474265) (lf 141302345474265)) (lf 3359055)) (node (node (lf 1351717) (lf 123154967003232) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 8265042170506912530496) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 8707800042780114944038) (lf 16577781959) (lf 16577781959)) (lf 86871082819614)))) (node (node (node (node (lf 1335431) (lf 9664315459) (lf 1335431) (lf 1335431)) (node (lf 1368229) (lf 7895981166252251250712) (lf 1368229) (lf 1368229)) (node (lf 119311039013001) (lf 1008916274136907848) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315497005) (lf 1153030368606601272) (lf 7315497005) (lf 7315497005))) (node (node (lf 13490004101) (lf 918828892922937388) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 783713202218582046) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 8560172030501967134728) (lf 53331750395977) (lf 53331750395977)) (node (lf 14020088513050675347548) (lf 1044953874765250640) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12013707411) (lf 112163273277516) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 864785692092792876) (lf 4362543157) (lf 4362543157)) (node (lf 761931) (lf 9002947934765865107470) (lf 761931) (lf 761931)) (lf 3522863)) (node (node (lf 84122774184073) (lf 819754097892048948) (lf 84122774184073) (lf 84122774184073)) (node (lf 17248559293) (lf 1008901982364893230) (lf 17248559293) (lf 17248559293)) (node (lf 1892515) (lf 9076734915458884042774) (lf 1892515) (lf 1892515)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 774708756306296856) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279761125512) (lf 810731501045317656) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59928820162629) (lf 1098953083653939208) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976913) (lf 9076861034940148318264) (lf 7449976913) (lf 7449976913))) (node (node (lf 1207006482449645572) (lf 864790088998453300) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 33538661720085) (lf 8264961087021922041886) (lf 33538661720085) (lf 33538661720085)) (node (lf 7718215763) (lf 1153035862943596552) (lf 7718215763) (lf 7718215763)) (node (lf 3219847) (lf 1062977069904658536) (lf 3219847) (lf 3219847))) (node (node (lf 99516071190661) (lf 123153624596547) (lf 99516071190661) (lf 99516071190661)) (node (lf 499739) (lf 1008900880974069804) (lf 499739) (lf 499739)) (node (lf 6510321741) (lf 7674674278363839266836) (lf 6510321741) (lf 6510321741)) (lf 3375425)) (node (node (lf 221203) (lf 100065222819894) (lf 221203) (lf 221203)) (node (lf 112713432342661) (lf 8265042163909842763828) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 7674674287159932289060) (lf 6778560549) (lf 6778560549)) (lf 3285391))) (node (node (node (lf 2617319431) (lf 1008889885857701912) (lf 2617319431) (lf 2617319431)) (node (lf 11068532865973856059404) (lf 900803493592891416) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 121510062301381) (lf 140753326931995) (lf 121510062301381) (lf 121510062301381)) (node (lf 7852679221) (lf 1044953873959944260) (lf 7852679221) (lf 7852679221))) (node (node (lf 43433863667727) (lf 900827140743299136) (lf 43433863667727) (lf 43433863667727)) (node (lf 6936804533563976614036) (lf 8265060166213724373022) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12617996332616565440534) (lf 1153056753664835592) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3244303) (lf 9076870070726705397868) (lf 3244303) (lf 3244303))) (node (node (lf 118207768879251) (lf 783713206245113886) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362575917) (lf 7379517380278345973806) (lf 4362575917) (lf 4362575917)) (node (lf 1843423) (lf 1044953870738718740) (lf 1843423) (lf 1843423)) (lf 3342663)) (node (node (lf 6509813785) (lf 963882480107700300) (lf 6509813785) (lf 6509813785)) (node (lf 963880284776317062) (lf 900819986267308086) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 8707908128071660404772) (lf 7449927751) (lf 7449927751)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 89620801503262) (lf 13355901063) (lf 13355901063)) (node (lf 16040452239) (lf 963853891463200792) (lf 16040452239) (lf 16040452239)) (node (lf 61029271330887) (lf 1153011673687425032) (lf 61029271330887) (lf 61029271330887)) (node (lf 13798700558169410289718) (lf 8781587036667273412678) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 783713206178758790) (lf 918844288233209928) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418967) (lf 7084360466799689891884) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 9076861010750892507148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326245)) (node (node (lf 7896026205551489900690) (lf 918828891647868972) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4228309023) (lf 7896107279136445759534) (lf 4228309023) (lf 4228309023)) (node (lf 1013431976714764496) (lf 972878684648570902) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490127)) (node (node (lf 10773348923200854310916) (lf 6715326495137909162008) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455614661) (lf 7896125303430559924288) (lf 114912455614661) (lf 114912455614661)) (node (lf 860233) (lf 1044953871946678310) (lf 860233) (lf 860233)) (lf 107213927612460)))) (node (node (node (node (lf 1597579) (lf 13087408212) (lf 1597579) (lf 1597579)) (node (lf 1515687) (lf 7084333434206809341976) (lf 1515687) (lf 1515687)) (node (lf 8560226109437932765320) (lf 112155823816780) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1067481769849749676) (lf 8781587028970692018232) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13490135177) (lf 1008900885470511148) (lf 13490135177) (lf 13490135177)) (node (lf 12148170899) (lf 7084360459103108497438) (lf 12148170899) (lf 12148170899)) (node (lf 12396644407632502292552) (lf 7674737322161552801800) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 114852565098911132447113276) (lf 140751985573968) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 945853788350218387) (lf 123151745400899) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12416639157) (lf 7527172396562072010796) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 1098997065864609806) (lf 680011) (lf 680011)) (lf 3522869)) (node (node (lf 119307280507017) (lf 98965710815284) (lf 119307280507017) (lf 119307280507017)) (node (lf 581699) (lf 819754096549871668) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1071975468637208598) (lf 1990851) (lf 1990851)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 810731500307120152) (lf 11074084997) (lf 11074084997)) (node (lf 11745468587) (lf 7084369463003828371480) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 140747555692566) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 202317522370664) (lf 7674737355146901635140) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 13758472331) (lf 98966985932852) (lf 13758472331) (lf 13758472331)) (node (lf 93091568025196665124454420) (lf 864777995108745246) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327135158341) (lf 1098997065461956616) (lf 64327135158341) (lf 64327135158341)) (node (lf 3449251) (lf 1099008065946943596) (lf 3449251) (lf 3449251))) (node (node (lf 30238650343447) (lf 783709907710230552) (lf 30238650343447) (lf 30238650343447)) (node (lf 417835) (lf 963864886579478572) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 1153022669609173012) (lf 8389369933) (lf 8389369933)) (lf 3506497)) (node (node (lf 14765490324) (lf 105562780631104) (lf 14765490324) (lf 14765490324)) (node (lf 1026930679425286276) (lf 918833288352202804) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241445) (lf 7674737337554715590692) (lf 15638241445) (lf 15638241445)) (lf 3482023))) (node (node (node (lf 4764852231) (lf 774708756708950046) (lf 4764852231) (lf 4764852231)) (node (lf 11611185293) (lf 918817892102406168) (lf 11611185293) (lf 11611185293)) (node (lf 130306960629957) (lf 1152999579059339272) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852433461) (lf 140751985475652) (lf 7852433461) (lf 7852433461))) (node (node (lf 87420906365067) (lf 105564055650368) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424645268) (lf 86869740732446) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415315) (lf 7231952416195958210572) (lf 135804250415315) (lf 135804250415315)) (lf 3277079)) (node (node (lf 100615582834823) (lf 900806796556959774) (lf 100615582834823) (lf 100615582834823)) (node (lf 8389107757) (lf 7896026214343152943150) (lf 8389107757) (lf 8389107757)) (node (lf 1826975) (lf 9003056024455457079316) (lf 1826975) (lf 1826975)) (lf 3457353)) (node (node (lf 158336117096472) (lf 117657408553038) (lf 158336117096472) (lf 158336117096472)) (node (lf 1646665) (lf 918834387863830582) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 7674674288259443916838) (lf 6912794663) (lf 6912794663)) (lf 3416479))) (node (node (node (lf 9740205143286557491204) (lf 1008895937332641822) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8781505959233624260750) (lf 7379472335485979164702) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 1153012773199069192) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577781943) (lf 1044953874094161990) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956873) (lf 1008916280780783688) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 810742496564248620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 7674584203072756809742) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260711)) (node (node (lf 1253401) (lf 1008900884195442732) (lf 1253401) (lf 1253401)) (node (lf 1581247) (lf 918829987132964910) (lf 1581247) (lf 1581247)) (node (lf 1153045214430691536) (lf 7674728322658879438870) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3375445)) (node (node (lf 8412526040113556504708) (lf 711652309242986520) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119311039013063) (lf 963875879145553984) (lf 119311039013063) (lf 119311039013063)) (node (lf 1925227) (lf 8781713119864653971494) (lf 1925227) (lf 1925227)) (lf 98965710725172))))))
set_option maxRecDepth 524288 in
private def p28614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb94104901d829e1bfc80dc7b70dbd0b7e03983d885bb0b7c1a382dca03315542bb501789ce0f5280ac40d0b7a17f2809d011175a0d7c57b501186b20d541ab8b048cdb14940bdc3850d5105de0bd801502ed199e336858b0ccd189600d80bf1e21188631285890c41403e250854108dd403612b900b8fc61c263df8708a013196c32f8c088e1b1d0c3865007847609ba3eec7dd0fbe1c42802c5431fc9400e1a290018ab2074a7ffc54303813ff62ab85769ff70e0417d4ff9822a05d27fbc38b03991bce0f28fd70ea21d543ec879f0de61c040fc830d041107de0f1803104a207da7fac11502753fce05380ce9fe3157c0e94fef8c9a19a279ecf3d0a6117c62af81d0842b17c410a4fed8d5e15f27f5c5571ebb150c2bb424181e2090405382628aff3d740e8457d8afe14942be473386861d0c39947258f9e1c927f4c3a50b8e0f027f3c3a50b960f027f2c5590aed3f8e05380ee9fc307ac12080249fbf3ee40424fbb80b23eea7eec2e704113f6e13286329fb3177c7ebc39f07993f561d283bd001610ba7e9cec70d1638b27e8c29d06a13f3e3438e269f9b1a941a846b98d721f1c33b4fcb83ca061c177807d1f9308247e3cf030d8d3f1608e84e109793f0e7e189a70cb226827e1c65b0cbe27a27e0c0811f7f1bcc7dec7d90d913ede7d68fb701011dee7cd877a9f770e7c1e680811f731d3c7dbc7d70d8d3ed600a801b01dd3ece2638fb18fc21e0e3e787829de31a547784faf874a104402083be9f5b0e7c0f286f90e9e082433a83ce9f57103c2fe4fa98b82186c774861c9f4f0d0c39b87e90e553e961b883929f471f843e6c68d0d7f1afc3e64fa186b21a627cfc5390d2d3e761ce83b29f371f5c3a74f9983c607da34cc6950d313e5e03480a08d2f1a5434b4f958d2a0d7434c4f938bc217f27c8c39d0b560fb41d94f8f8c6608fc1a84f8d856216b401a81f89f1710a429b84409f13157c1c586aa9e170e0c78546b78ab61a04354451786be186434e44498aae1ada221c4430a2e11227c3c5350ac93e1629f86131de11ade357837f0d551ad602583ba800f001c35b86b49f0718242174f818156113c06743dd80ee0e9c27985ef07b93dfe1c486ac9efb16f41dc4f6d8b5a07da7abc3a71ed903d67ab85f3074e03d40b783dc9ef70a7417e4f79809604ea7bbc11502f13dc61d38f708db31f6436c474b8f3e1d2a7bac7d90de53dce32686829ee313a41ff83d69edf17947b44f6d89d20ffc1ed46f7822e0d4235dc6bb0ded3dae1d383d69ed30e9c1ec4f63874e3d8a7b3cf550fb53d9610a85ed0be21ab27b1c5f307b13d8625085769ebf150c773476f8ede1fa43d04f5d82360d427adc3a707b93d661d385f307b93d5e0f485f304291b563e286d49eab1fa43b746db8f6e1b6a7a9c64d0cc51c7e2a084668d871b0c38f47898fb21d1a3bac7e90f111b0636087748e0f1f7c3834f519dda1e8a7a7c7890fd21f6a3c8c7ab0f213d3635f878c9e971e443d587269e9315147a3c36503813ba62a28ee89e8b196c1ae869a9e87181430e4f418e3a1f3c3f04f3f8bc617f23dec6c10f793cee1a7827e9e6b032c0e04f0183d607b41a8470f81a209fa35ecf01094a12842b9856b0a821abc35e870e8d8b1b1439082f09e270dbc7874efb9e2a0e4a35ec9b91e263bec77486bd1e6627444d5897513360dbc79346bd9dd23ccc1b481c1037e02cc22e86bc9e670d641ab8b288d7b1af44ba4f1b81d6074a35ec31b1e361af44e84f1b9e660e4a35ec6150e721af43838f2504720d441618e289df73bec4a38f3b037a113c06585311e363cd479ec11d03a13cee09681331e693ce639c871b8fbe1c6a79acf1b03a2074c0ac80e91e693cde1d483ab0a613cd6407880b00493cce1b789aa9e6314f45f54f2f896a132a796c4b509b13cae77786449df70d4c1ab8efa9e530d641b98f278c2a3c7a792c61504ad3c8e14e8f21847e0d9c1a84f13891226e47898f1b03a2074c785806f02ca03440748ee9101e202c4e489d112ea251c01289890636032c31381c10d5a0da433d82f51336199c32d8e2a9e373ba44e8895f12ea07541b98615128e3c6c78fc695062e196c1c986991e2b3bb439c470f8e1e26e24c4c69506be185432087b90f761b1435e876f0fba1a742898eea8e1f262438780d103a63c52387c9891e261c3a78ec31b062e28ca387c3710e1e0c6c18b89471e373c5c4cd4f1993f62a8478bc369026a06fa78ac9c901ae257a789c35913a11c3e1c987370d8a1c3c4e4862b1dd209bc11d89749e2307040de836902753c3e14c82f09e1b0c9c0d84f0b82b60742784c5bb0bf93c1e2e383be9e0b1bc4781c7d70df103ce079801301e93c0625284a10ae615043578f008f5f1cdc1c947418d861d0238bc6c30e2d1ace35987af0b093c064dc8f010716257a780c80b101e0db41a281d5128e3ba40e081bf026a25d405f80cb024204b44e5899b06ae009418b865f07261ce435e871b057a0a644d58eff864e3bf6046815f03613bee7748efb06ba2ca2389c7bf0e253bee77481bf141e04d457c4ef984de1ee477bc7e90e1d3bd608a80249de707f411b4ef18c821a74777c7bb1ddb1f7c3ee46e38fd21b8a373c7ab0dcd3bae28b84829dd30334773c36b03813b962cc859103a205740ad86829dc7027c0d94ee18c56190a76fc42b08c9) (ReplayFast.packedGroup 6 0x17fc3088dc90b82186a2d4c0771eee34c42c085ef1f6e3dcc1fc8dcd1b7216a4323c4c5076b0e741da462998e618a40c390588c5308541d385810d921b3c3ec879f0f621c046e88db503ca175481882072046373c17085ef1ee61a0c6e686470b5241346e5826b0c5233fc8208073073a42341ed4dd1843e1d3e1e68db68b67079410442cb83ca175416543cd8b021a2c3448dcd1ea6373a10acc731b7e016410a85810ba60e7c1e684d1079e1d3c3eb86c70b661d543cf87011f5a13ac82c8dcf0d0a37346e88399043e36d40f2820905c241bc1984fad9ad231cc6df83cd09a2061c2c085d3073e31cc02c8fde8b6705fc0d385b2879b36fc10a90451ad206841e68dcf18e601642c085d30bea1a146e6821f1b6a3eb43eb86c720b2063469882cf022a14347bc841ea08b0f346e78dbf042a31cc02c90450bb7087c6da43cd9b7e4244826821505ea31cc02c85810ba6372c10f8db5079a00042ed8cff00de41467bb906c8bb70794843826b20a10f3610a821f1b6a079463980590b02174c1cf86d10d9e1cd43cf87570e020f342ed8206a12336fc10a821f1b6a35a4639818720b2079463980590b02174c1cf86d10d9e1cd43cf87570e020f34103904d0bb541660008c728bb718ac6e542158b0217d411b8db718e601642ed82150e6a1b4417cc193000108562c087572126416403a81e905f208522edc5811b6e31cc02c8d690316176c041802f1b72424482c509384e609d467f90871b9542462c0868b1b9a19342e386628bb716046398059073e35a436887350eae176c6e78db70d1637347a9cdd10d42372c31a8dc90b823d4a847c07707ad1e36291878d0f9e1e62846c3f91b7141863428dcea0b31a246e750559a6200ac278c18d010513b627884eca03f0f7c7b44fcb80ee41827dbc3a700ee13cc1ed4dc780c2407a1ecc3a707b116067db8dc70bca16041ef83a71f960f6603683d89f9741646da8c7300ae3edc6e3908d00ee35a482a85bd1b7200bc8478dcf0bba3f2a847c5811b8e37147db85e5074e0f7c80b50559f6e371c2f290550b0142367db858107be3dbc6e350599b8e3edc2f283a70b020f7c82c5089874e416603c83d89f6f3edc1188dc6a03b01640c1810f05de134c80e905c9f6f37146e38fb7046631ca7dbcdbf0b02371c1f28db91f6e415e2de90569f6f36fc7db8db51b8e36dc82c80651a62064484485e31b9e021c845c6f90fae1b1c03e50899b7e371c2c083e51b7216f482ac3df0bf940962ab857a9f6f37146e38fb7044e31ca7dbcdc70bce3edc2c0472b8fd21cac1a14fb787ca36e47d5c5bd1f5516066e38581204a08c403b806d00f231cc0288db51b6e35a40c582e51f9217746e78fb71b7200bc04186cf0f3e1c0482a8dd09f6f17947db50259b8e16041188233204942060bb904f87163fc2812cdbf18e637146db8051209e01d40378db519fe41640c985df073e4094041826504d61b443678dcb0e6a1e7c2f087570e020f3c043905d09a2373c17086330b321a0a827d0591b6e01446b49081209e36d2840c18b2101413e6db8d69031641641cf805100e233fc03f86d10e6a1d5c2ed9087209e373a843c5d708f63f5a842c0d71f75420e2cc8632a103020c7e3907f85ca417283ec1a520f700f40504409874e179420483d88b03160463982331b8d41e61d283bea0ef1624319507586ca06ea36ec7d70db90b2e172820885870b2c1618350810f07940435069821e053a830c5e5074e1014814505384ca03c2822c39f05de176c82e8461a08a1d52229c46108a614c27dbc5bd20d113b627685308b67020c0158d308b03371c82990610b0236fc02c8fb71b7e16cc6e28dcf00b2416404086cf0f3e1c041118db520ba0b9c1188db68b6737142d290751b9a16cc7d58db8a0eb16947a94fb78bce178c6da8dcf1b8a41647db50738fb21ec42c247c38fae1f0a838c2cf0cd141be167906d831a34c2835c0a701f603c2829cdc720c2414a7eec1e500ae021e2ee8fdc810b0e241a84001810a0004043506987f617f2833c39d005e0ed2832c6050c653dde0cc8f76a0a7414c6e35057874a415a829cdbf00b20e7c6e2905901021b2436886cf0d8e1f6439a879f0fae1ec43ab8701044636d40f285df1fb2081c7d68dcf0bc6414c32385850c5a413a81ed03d0c3541868308dc4a0ab079410485d920a93ef67de8746a0c707942ee82ef041141862f283a7080a0f6282bc04b20ad417e2cc8668a0bb07942ef8208a0b70e2c2af86a8a0b3009c0178db9074a16f482bc40f077d3f260f2818b05ca3f2404250558d42372a829c39f03ca177c10483cf05c213443414fdf9fbe0f3a828c755208a081a827cdcb209b1a846e8504b871617c2824c00900323c1a823c2cf027541163cf8700a08714b423244e589ca13862708530a08307942ea8584a07f187481ec5990cc540ee2cc861c89fb0aa433444fb89f614ac27e503980f23d8a81bc5c71f5d40d61d28f06800b01540a78005010540ce0c38082a0630bbc81145db8bb6134c1e7502f8f3e1b3a181c5ef00da0f6a180c30106960c0a816c03b01f23fca02dc05b038a05327c6c1e31f1940ae33182a10ccd408e0f290228daf1f1436b502989d20f6a813c00d001205ca0bac00902e940960f282071f8e020a811c5d500c20822810c3a707a9407e0f2810f030a)) (q (ReplayFast.packedGroup 6 0x8bc0348233045638dc1808dab1da237743db85ad0df63dd452083e707c63aac73490351db20eec159845b03f200c467b4a4185ca062452050539d82104473484191da2105c755803f1a4e017c2e983df08e63f5c3a8875707ae3dd42d5822f045638dc6398ddd061a00e40fc505184463b42826cf7503f110260368408a08b18e476b4fe7827a08841178099013a38041808e3705ca290201fc0ff00ce08cc110822f1da2380471b904d202e39a4828803f07da0f8c7558ec11d1e41f46b28f6b0e9e1344791cdc71b5500fe82890171cd208ac6ee82331da23f9c67b80310b5a08bc71b80ff1e4600fc01e90451d55414680b8e6907be025c79150239e0a0b2a80bc22f1c6e08cc768903f1d813c8e79182331da13c8e80b839d01fe3f9c67b80331d8206940d4819f1aca38dc6d5810f0442380418081e500c20b2c37d80070146408c791504d8baa411e1108e00a02f03fc03380a1046608847688e011fce405c67b801b1d82408e0338417080e3aac7478dc90d9e1d1280bcfe719ee08ac6ee80310b5a08bc71b90171d5637243a686bb1f1a07e46b282a91d82069409d501781fe3f9c67b822f045637740188e3700ce405c2d69023208b35947c686f50e963e742188ec1096241062b98edca04741f47604fe7a0463f9c755503fa06e1a2c76c5031826a0da42a281bea047408c0848edd095e15cc760502984ee03c2811cfe71d56405e20b8ec09fcf019c31c8ed71fbf09dc835403f807e00f401d8ddd1aca33dc6e4874d0d763e347ecc22f1c6d3f3e1ff846f8c723aaa234c4690a5211ba367c5df00ca3c0c8298206830b04543678ff88297043c0c2814a9f8b04547bc4fb7853a0b5a7d6c77b1fad3ea62c8861a9f17182c7c2c0a9048d3e0e2f090649efb15147a947b18f621dec24f4f77870a0d427b9c34903810bce17981789ee301841654f6d8bd63d6a7b2c54108c937260198dc89eaf06244a549f7838a27da7a9c365037d3d1614f811e9e6b15140de4f258a5a15da791c2e5013226aa78dc559039d3c4e0368f6a9e0f16f483c4dd1885a02c26e7c4391f3937362ea820687b717ac1ed4dcb8b7217f26e4c4391f2137161c082fc9b7f02e40124db98a860da40e047e98a8606f23efc5e507b5034e06980068fb31a547c247cf809a3f9a3e3c6051f511f160f48f648f830d7c79243bd874a0ef23dfc1a7208d1ede032907e8f6b1a147e747b383c63db228bc6950a2d1eae2468f8a8f53151479a469f8d2a1a7a0fac1e303e907e60f181f88f3f0c2478941c7836a071a105c1e50415080e0f28202879f0e7c1e7420783ca081a102c1e504091e761c38f1a8e871a547a2469b8d2a1a6a1e8c39f07a11a7634a869c8e531d0c39446e98e861ba23cbc7ab0f2d1dde3d587a88ed71eac3bb47358f561daa370c7ab0dc11b4639a86d08eab1e7c3aa47698f7e1da23afc7bf0ebd1d763e7875c8e3b1f3c38e472f8fbe1cba396c7df0e591d963ef87648c971fa432546038fd2180a3cac7e90f291c863f487208f331edc3e346ef8f6e1bba3bec7c50ef91bb63e286ec8da71f64369464b8f82192a301c7b50c0516163d985848a471e64291479b8f36148a3cac7950a451e5e3ce85228e5f1e5c29143438e5e0d0a396c72d068536de2e0903e9b6b177c0328d6988e63f5a698c5eb204133fe02f908698e7019482e42df874e0b7a0fbc5b103ed1f5e1d58fc48f6301947ec478187523e0a35ac3a50d691d3e03b8f708e8f0e947be473180ee3d5a123c1eb048d10be1d4842e83ff079c0ff43bb874a0eea1e0c3a507810f6e1d383da854f07b415344bd875612f21dcc3a507711c0e2f78fb68d6f0e1435b43bd88b60ef237cc34f069a0bf236fc15300491b3e06f802485930b241a845818a460d0c2c0879c8c4b01b41e6c5eb1ed10c0e20383a709ce0c0a002c3cd1b6e08bc00245ff87023c8a2c0c7ab0e610f5e39a870287ab045401280c70a8a10b423543bf815e03c2104c00b01e1053e2a28624800b31cc2c0800507be0fc41f58db91b7e37141d2814f00a2015c02a8db51ad217cc814414f98e6160400283f11b720e946e283eb1b7e0f7c0a7804b077e161c2e38dcd07aa139c830414f98e6160400283f11b7237141f58dbf07be053c27483a5211d053e6398d31005617fc2c080051b8a0fac6df83df1ad2043c0c183d709a2139c6e78209029e1b7c3db86ff204640e46da43d78b0231cc0028dc507d636fc1f88db907be1b3c6e783d700f236d4845903087af1604639800507d636fc1ef83f11b720e941eb46cf874a19c62f790168bff36dc639800507be16041f88db907d636fc2ff8dc48c531e8c308c7df0f0117fe1d285810d161a246e68dcf2092139c2f783da800b00146e245db80ee3d622d4c0791eb1085608c853084130bbc2ed40058b0231cc10484d1042a139c6e784e91ad21a246db821f1b6a40c417786f90dfe1f5c3db86c70dbe061c002420998e61d3c10480570bb50ece0f2826b040d0826104874f18e616041d98dcf0d0a373482a82cf0ccd0ece10482150c5235a403b874f18e60bd48289058841308543148d6900ee1d3c0d08c730b021b243678dd10fb21e7c6da87b10e8e1c040f285d504120b847bb81791a62003401585a91b9e0e9c2c086710d0a37341d98db907f23c1a1d9c581073a16ac1d985850862) (ReplayFast.packedGroup 6 0x28c67b803f199e00a402a847508ef061c03e4475807e333c06d8ed107e239a476083eb1d1e0fcc75583df014633dc01486c90d8e3dd478181f900f211dc23a83f708963da42c385911fa911d622b83b90d6a171c6b282b91db101e606d8ed11dae01e4039847488ef00fc66780db1da20fac74783df1ed511d670084751a4d0fde27184dd0a61053622585308147036c768803f199e028c1ef83f307e23aac7348047202d028e01f8ccf0146014c69380571c020144139906a814711dc06d8ed1029a37742d683f701463a3c76b803f199e020c36486c70f123dd478187b303f2092431c8eab1dba041c23d8e01043e38dc15881cb1aca3b64760804321263f3c2b98e69096210c47ce447b9dae036c76885cf1b9a16cc132830d052a0e6471b447781b63b440a68ddd0b5a0fdc76b847b08ee1b243638f751e061ecc0fc82490c720c647558edd1c6e041c82e447b81463a3c01f8ccf00aa015c6d58e011d8213a42ed447787ee086601f8081199d05361fb803f199e053469380530102053423d8d26829b08646b2804503ce0fdc0518e8f074e036c768803f199e029c0398025021a13c47f181c3211a3d6404186c71e061b7423b84d102ce05346d54f59807e333c02a80571b5638040b38f58a11b00fc0c68cce8db71b6c36644f19dae036c8468ed084333b5c06d8ed109e2349c10c908d81fa11ba10cc03f199e01140518e8f074e079c2788d2700e6029c01281151b5601541fb80810d8e1b74781810d01b63b447f180f108ee070c13284d1029a37340c58e01043238da23bc07301e23d6c13285f308ed13c601f8ccf00a60fdc040847b807e333c02980db1da23b5c3638f03042e380423ac26b1b990fde0518e8f01b63b4476b803f199e00b40178ddd1cd2172c23783f70779028e76b80db1da2173c01f8ccf014611ec7dd802708e911ee23d84711a4e03f475540a38146009c0238045008639a46ee8d65007e333c02c908d205e13c2846c0db1da23b742d587010dea3f643d98e37049241761cc8295043e099423bcdcd1c0111d6846846e814700fc66780a31d5611d4016802f1bba39a422d87ce88eb3b5c06d8ed10b9e00fc6678059211e0f3c2688fd708ee11d40518eab0166314c62a90911d82424c734905d0e9a1b44041817f2082142a849c40b206941762d5905ca123028c7608eab01b63b4476c868b1dba38dc2b983990d61423e0518eab007e333c02c87570da20204846c03f199e00b40178ddd1cd2172c22d83c081473b5c06d80a2a11708a482c8e36881b16f420683bca10f02040148cf6877b011c1de505d876a3e7429d84b50f3711143b4879aa0ab00bc0158e691aca082682b8ec083970acc84640db9dae00fc667906d20ba33dc0148231044638dc70085d903960f7c1048d27014a09ac10386fd0e021b5c81780db00fa11ec0c58e8f1b563c8e03b8f6e84130f7c01f8ccf04123a3c03987df0802134475583ef1cd23b0482b8fcb1e463592104c3df007e333c014906d07d20f947558ec11cd204042de90571aca064403e86c71e06081c7d782651b5601bc104907883973b5c1118e01046238dc01f8ccf20ba33dc014906d20aa3aac7e38d270202072a837c5b71f39072e76b85d9007e333c0408fc90d8e36ac781820704ca03cc0e581c90d5910062f284009f8f17640148fc6a0ab3b5c1118e010bb208b46ee803f199e417467b802921164154843906ea11b16d40fc508b87be00fc667905d19ee00a48368ed701021b243c48dcf211639a26e7c5b71b9d422e1fd8e8f0bae421e01484711f7541fe14e82fea0df3a3c69385e505bd41b601f8ccf00ae41861118e00a0bb08c471b90591dae088c70085d9007e333c02b822d1bba08c471b9061040e3ebc132826b1b5641746935061807e333c016908aa0bb01bc8355059807e064c66750558bb2015c7e3c26b01023f1c103440188020b7a829cfcb1d81191e3238ed8a08f00fc66783e907ca3aac81fd0151cd1408e01f8187199d405e22d83ba9fcf067c7cb4fd9806e0ac40fc4faf80c20b942d94f918f06148a379c157023d101e295857687b716ac73443d5891a252a091c45b1d5500fe01f9046814718e4768405f87323b7201fcec107aa00fc693805d03ca017c6b283db0822101c20b84191cd23a3c7558ed1073a00dc2d58db50ea21e247ba8f911b920ed42188cf70076040c37980cf0146001c091822b148307e46ee46f38492097c3d98ddc87b73f6402f8d6507b6040c1ea818f045602646ee82b103760da451943db845e38dc1ea803f1a4e017402f8d65046608ac7688ddd0baa3e343788f03059616cc6d58313033e251a1eac03f1a4e017402f8d6507aa3aac760822f1c6e405c7348037045637742db82b103f21bc478182331da2175416583e3040e36ac747826b0e6217ac76b43d59d8208cc1178ed11c6e0fb481f8e6880bf00fc693803d1d82017c74783a700da101c83e8109020608cc110822f04563aac67b8ed11c0238dc6ee805d0b5a00c41ed83ed1cd240d476c8faf07760acc2c783d503f2408c6d543db80be3a3c0368ec1080e08bc71b82331da241f40848eab0c723b5c1ed84e91b5606247f3405fa08e177c01f8d27148204247558473020633dc02f8233045e08ac7688e371bba0f9c2d680310de5290676081a5007a0884700905320fa))) (q (q (ReplayFast.packedGroup 6 0x36605a80f51c0217541188ed0816b016c01f8ccf1a4e014c0018e69005e02043638f0301ea380406c82e1060216cc63980b481b3044409180d9021e074c2af810e81b3013406c81239c6e016c01f8ccf1a4e014c0018e69005e020436386dd1e0603d47008dab0f6e0b947e482cb1d1e173476881231c6e03d47008dab05ca00fc667818b0222349c0e689f6824705fc0e281b102a210142689020822301e43528edc821f013408a805b007e333c6938053000639a401780810d8e3e6c07a8e0102e605dc03b84d11d1e177c1e740d983363b0202dc079007e333c0018e6907e23b442f083e51d1e0f7c81084d11d823f2c6d580f51c02349c029805b0d8e1b740c381c502a20b941188e3680b7000c734803f199e0f947478ec107e23b447e58dab005e349c02984768007013407a8e01007e333c693805318a6315402d8cf71d82415c76880031bba00b406c808107be0fcc09186b481b316b401685d500a61b243638f751e061ecc0fc8dcd0b660a641ad826704d2034e395870504ad000e07a8e01009a012c76090571da2175402d8cf7007e333c69380530b961f3c2e790790862116c74783df1d5636d423987530eae3eec3d886d70da2000c06c81d70001016e0698ed1009a012c08780f51c02175401f8ccf1a4e0294029807920f20eec2c385890862016c37d8fdb040d016e01f8ccf0052016a087c0f51c0200fc6678d2707be1d3c3638f9b1d82102c1fc8eab1b6a3a3a06ac5932105034e104804c80b71b4c05b404d81ea380401f8ccf1a4e014c6b2802b00b638dc0c8807d01a636ac02685df016b175474790531da10136693803f199e014c07a8e011aca00ac02d8e37032201f40698dab0d8e3e6c36486d9009a3b4405a8e6901aa3aac1f78db520a63a3a06ac0790bc200fc66781910056035476c85bb0bfa105476040d5898a0ad409540b59aca00fc667802b1a4e016c71b8053032201f40268ed1045a37742de80790bc21b1c7cd811107f5013607a8e0100b638dc01f8ccf1a4e014c6b2802b032201f43638f9b0d923dd47c68ddd016a39a402685cb04be3aac1f98db505623a3a05ac0f51c0200fc667805b1c6e35940158d2700a6064403e86c71e0616cc10380d31b561b2c37683f1062202d4755847b1d1e42140ee40b580b638dc01f8ccf1aca00ac07a8e011a4e014c0c8807d07e216ac76e86c90f120ed42628ed90d8e3c0c7ba8f8d1bba191c103826500f2372405a8cf7008a3e2c0ff80d505a23f32069c6c70dba3c0c36481e51f5e0b9408785830406034c0a542b18b9e3b0212fc5cb009a3b04089c40b20f104463648f75007e333c015807905623e340fc8ed10b6e178481f40d59eea1e2401f8ccf00560fc42d58ed7076a07fc26282c71db102d601f8ccf1aca00ac02d8e371a4e014c0c8807d0d921b4c124825f19ee029405a405b9aca3b041188ed101ea38042ea803f199e0c1c01581e51a4e014c03c862718aa3f1c04086c90d8e1e247ba8f030dba37342d9826704d20354747805b1d56044417481131cd20fe415b85ad0c050ade18382b708f20ae4301c2291bb911e601f8ccf005607e42788ddc856f00fc667802b18a6315476c868d0b8e1f2483c872b009a377415b81f882270e742d583b51f3a131426084330d1a1f24301864b0d65044669382311da200fc667802b00a603d47008fc701021b1c7818dcd03ca0c1c2ea85b304d2035474780790bd636ac03b84e91eb50356015805301021b1c7cd86c9073e3eec1e7847901aa001c087811302220bc47a584d880b701e401f8ccf0bd60ffc39890211b561344087818300b53f1e01f8ccf0056014c03c83df07e60fac7558e8f0bd61cc48108dab09a2043c0c1807d0d8e1b7402d4f6387be3d6681780809ad315740e943fb9d5617f401f8ccf00a60f7c1fd8d691d1d3b5e3238fd91bb9191e2d285cb0b92191c7344cff87fe3b02334c78b09a9176e02383ba8b9f0fe483c447581561e02237cf5b09d23b021edc60b048d03d682880790bda349c01f8ccf01ea0f6c1ef83eb21123a3a1edc03f199e014c10b8ddd04eb00b404040f581ea09ce10b8ddc81eb01e413a803f199e17b42d6802d0d923dd40fc82a9043e38dc0e580a381463b6206dc0790c6616642c48662814701e431985990b1219a203cc46f1c0201e40518d2680f301e406d8ed11dae18e475585cf07b63b0203cc0791b563b5c06d8ed108de380403a86391d5600fc667805300b2349c7478273020203d2051c0db1da201e46d58475014633dc76b803f199e1d3c31c86c71d563e6c67f85db1d1d1d3e0148053010117ce10b8e0088df3b5c06d8ed10c723aac760846f08ea028c67b803f199e015c7e383db1a4d11be03c8dab1dae036c768803f199e173c02b80591c023a3c23785db8be61cc476045cf88ea00fc66780a3210d138e014808080f311d401f8ccf014633dc01480552066036c7688079208a3aaa03ccec10d8e3e6c781803f199e015423a80a319ee3b5c1ed8d2719fe3f1c7478e0100f20ffc7b143db8d921e24080904101b63b4425784e308160f6a271c475007e333c0518cf7005212b4257843108163e74734447581b63b442718dab0b9e37742d684748b9f00fc66783df01b63b441f88e6909e3172c026907889c7036c768803f199e0fcc75583eb1d1e11ee3a78ec088eb) (ReplayFast.packedGroup 6 0x41e238cc7970fc91a3e325836b1dd2333c3a7854305f2202c40789c7037e349c520812113960d5429d865f0d1e26ac14c83091b560af409e81610e3227346dac7210cea1e7a347c64b199e1d3c17c8d2706d6150c0df89cb0cbe3ba44e3853b1016203c52083550242057c6da8503034a273425a831709961e1c30886c30f960b040f78211060208dc33785f50d1d36d677e82f89b5702341aa8503139a12d432f831709960af43618786999f076414789ce982f0d6477d869a8f671d041c946dd84220bea325c343060e1b743d981d9199e192c52d836b038206ec60b8533183a048409a8bb71adf0a6433086d2999f1ecc667874f05f1333e36e8ccf0532349a6b2c53d0d1a082434d4d2786d61d3c2a181bf026a266a667c32d199d33fe3098cf787263c5434e4ccf8e9e0c1c4cd89cb0cbe27444cd836b1dd2150c0df89c71396048429d86d298f31a740eec1dd087d31a6214843e8f670a343d98beb0cb22fc23d9c28d0686291c3d9832d17411ec61b381350f61319e2a18a4098ab15440a486751e59314e309843e8f670a345f586dd05320a343d98bf094833d7c0df8043017a04b401247b38f660c1c29e86d293ef069c2bc47b382420dac3d8c1bb018a26e23abc2990da70d7436947318a8606fa36ec28d06861cc436e8a468e631cc417c832713551d3e1b5874e8ea70d643098f1e8e630dac14683430e621d3e2a181168e631cc452381d914b51cc6398832717b11cc60ec86dd864e2f2a36cc55301ae071a369c2bd0e3a1f8434d46d1865e023604681b08d9f3cac34b46b38cbe1a32352c0c50375192e06289ce8c8f04840df46038aaa140c2bc45f38852120a2f6cf2508d5172e27e8ebe81b3162c06c4583895615f227ec6590cb62eca23dc6970cb2296223cc7e507f71ddc2b2434382fe07540eb83fb05220d0a23bc53d0e8511be32c869686870d0c2a18bee87f7075414689b886870dac08b89b905f3257c0ea894685d3156478542e38c262b2216ad00b04a9097e1c3825e85a317bc81042cb8b2217f2163cf4105790ade7768742856b14f432c869a85630dfc1cd42738f06131a134c5431ea5099e14c872a84bf039c800424f8a860d9408381c084331c5c3bc42098d7e1f820eec7350fc906463f086bf0d25054632c8ebe8297346c0e28d9a825710bc29841238fc61da42224117818a070207ac5c10cca03662cc861a8147150c7a3407980ee3daa01fc03f00f201940318c6680f300fc63c806118d100fe02a805700b235ba015c1b90a61000e03c8003005603d40268e8f007e177c830403f807e36ac03c800301ea0134747802b044608c406c8e011c6e1b1c78187b6807f04ac08b803f00f2000c07a804d1d1e028c01580d10c4e314c62a806f01b21b243638f751e063e640fc835b044608c47ef8e011c6e33dc63982070556092c171805e81b3048c01f80d8825703d403c802b0bc216942fe412380f2000c07a804d1d1e00ac2f09046822f377403c80f5005616fc7c9403f805600fc82a8cce822301bc77a40f5805603d42078ec0821b177c10340f5805617ec1ef80790bc2000c01f8ccf1cd200bc13b8231045a38dc6ee85b70c66166407a86c91eea072c0fc84fd1db103d6051803f199e416404140d98432028e836802b80f200fc667802b00a2015402b80591b56380474785ed08dd00ae768800300f200fc66780d91d1e17ac039804d203e028c6b2802b04321b243c480f51d563f7c67b8dc91d820fe473440f580f2000c67f804c8147028c6ee8ed101ea38dc3458ed905aa199a07ac0a30c05036e08b82a681b300fc66780d9004e00bc01580291cd2359467b80a31bba172c07a82cd01b503d60518ddd0b963b4471b868b1db20b5406dc7cf019a07fa06cc0a31bba17cc768803f199e0fac0518ddd04321b1c06c8f030f6e043206cced10ba600fc66783eb0146377410c86c71f360f3c2688dab01b61b2436c86cb0dda036407a810d845238da07acf031c0231cc170800300de3b440518ddd0d163b642e480f502fa070c18881dc81eb000c037801b001a043408a86cf1aca0a3c0ff82a90251036e051827281b3028c8458ddc81473b4400180d100f2189c01f8ccf18a6315401680db1d1e01641f580a300e2380405a80d9010502d62d6802d0d921b1c7ba8f030f6607e46e6835b047602d206cc00300de408c6d540a3807e333c76880db1d1e0fac02c802d01ea33dc0518e011f820362051c03f199e0fac00180790bda09f410f8e3705f200fc66785ad005a1b247ba81f903960aa405140f580063f7c03c40db800601e403980db1fbe33da06dc0790bd6000c039901f007e333c01680db0dea40bc00080f51c6e087c700810f80ae020207ac00300e601e42f58f5b007e333c0c58ec109d236aa06dc079000617ac039901f007e333c01680d91c02087c71b81cb1db2000c03c82770bd6036a06cced1007e333c01687b30496093c2d681f900f2000c068862718a6315402b80b51eb21c0205ac5d500ae37342d9829906ea017e13787130685016e2ab86a8809b01cc1e64003816a013400181a71d81000e05a805b007e333c6938053000639a401780810d8e3c0c07a8e0101b216cc170810f1da216ac088805f0661044605a805b007e333c6938053000639a401780810d923dd402682a9059a2902087c2310169)) (q (ReplayFast.packedGroup 6 0x96c23d8391175e26ac2ab8431177202345888543036a15ec5f484890aa6185c5f886210d2a0d7c29f84751ffe0da45d0865b1db511d630b8be9085210c405984450ec61db43ca870d09662a442988b6508ea3caa5dcc47b04b60e444dc8baf1356150c046866706d23ffc0df8beb0166031c5f38bb917e1304e26f8530977314ec090865516220d7c53f86190fc21e0c265851f17662ed62478be8976714fc0918a7e975f075c0ec8a4693572fbc0ea8a5a872311ec12d808d072226aa58fc739072526ae4d581d9139e2c9c5d78b1f1e5230725d7cc1d164e031c608861701660d5c29f869d0fc61c24592828916f12c961ab8a90963f1a3c5db49ab96222fbc5f885391356153430a869d0fca1ddc5f48af9892a15924fbc5c120be18724d5c35f17e11a3e1b48e8e8ce714dc23c8516872311ec12d81b5011a150c792839116222e841ad89b917e21a547988beb0cc227dc5f68551096a2be43398be71356109c3cb87e50d1d19ce5f88ba117d619841ad8a7f0ce61f9257cc695094a2f9c5f48a7f08521c624fbcbf117422fac3308b110a063b6425286210c2a199c75f467397e22fac34a81b50aa212d466787968b9712d43ca44fd841a0c021c8c08d04b63c941b98391133625d41aa8b248723023412d85cb163e0e442a18ed906e63c940bf8f330132199c27e8af91652306460d89f71c4232341c980010e6e1cec14486c71dee1afc5bd8f030d661a4c11d86730cea18e4137826d00a616ca57ccf331e322c8c77d82b489fb3ccc57c8f1917710e462a18ed91e4a06d41c88667062e2be45da8bb9176618542a8869509fa14f425a82b50fb61f843ca8783084e131c4d58baf0c4210cc75445cb9eb2129412d8f25163e023468485730b96199c3108f8d16522ee4609861713ee3afa7c6c4fd1c55172e7928d090ae6199c25285ca9dbb1c6434e45cb8c420c5c5dc8edd0b953e06012859d085d2e6e18b8311173534262ab84a509123c942a185791a120e445d781070aae3ffc1a286ab0c4e0c5c3ec8bb8975f0c5c5d74d09820e04043f48d09033607146be4f599e4a266c2ab835504b60c5c1b9847b011a12ac35e83930e760a5435f89cb07121acc33786a89357150c06389ab0fd13d2e068810a9e8305840d849ab826626aa359c3170d653cae1c486aa9e4f0d5c1c94209841227ea58fc32d163d3c962a18f169dbb2be430b8bae963f0c9c23d825b011a3b741b99011163e266c4ba8b259e4e274258fd01106e6150c1838b251ffa12242528f251e322c2457c8b1f16420a6432d86130a7e10a47ca86d30fc604843b481bd01661112792d0111652304c60a861707261cf43de86410c560a245bd4b25a022150c1838503034e068433381bd018e18845928bb916522f6c60d8c1313ee052430b8da8964b0dcc78c8b0915f22c8c5928b1f0cbe05243098da89e3318541c987391dda13f434c4efd816604843f44ef5818e06f276ecb1117422f2c14c837717e2185434a835f036a196c7ca87db0e5608ec5b2828913713b662aa85030aed27de32d865f1831272629c874288f7096c046829308f627444e789751396153429c835f056a1f943bb8565092a272223dc47b0737150c1b281bf06fe1abc2ab89f707353b5e11d80d704dd34866d281c51a410d8e1b187e09da3155c2bc4ec185561caa755c6270fb13a3e09a81ba928f035c10cc26f0432120a23dc08d04b611ec0eb89469cd314fc34e40d38476034a4a3c365128e150c05181bf0086093c1bf86af0aae2b3c2bc86a91f0214c426f8e378232380632784bc849f150c1278ace928f0a4c4e7447b941e11ec52d854d128e2b2452a8617093614dc52e835f08f21a7223dca0f14ba251c30a835f014602cc5648a550a7e11ec3f1870915220a2c5104ddd8c4e1122567c6af2049257e059895e8e0b1cac38282548dcf1b9c38a4acb888a14742b24abb86ca257e09081ba84b7096c55d829312bd2b260638f48956302cc5484aa18242132a548c23b04ad096e12d895e94ff186429f869e85c714fc28b425b959e2b2c171817f011a29fc1ab82b50fc61f9c384874115222a8478c813506d215140dd8ac9016618641ab825b04ae07bc19e8393060e0c4416b829d15612a460468a7f06ae2b2c15a87e70e820c5c7d28289152137361ab87c1067a3c7a6d5c39306760af2693c42908892b3604c81aa93f7196434642e385c62b3a46bc5550af50b8e4fd81db159a023453f835706361854171869d0a7a2b2a171c3570fc21f8c3f3871d0e121d041c9833d0676095c0598fff0fd20da40908aa10cb60af2046c08d05c62b3a1b1c78309950d0e1098ffa85c702344af874f06c60d640468acd0a72257c1b58ee9018a2b241718acb0376126c34e865902420d0a3d8c6671d91192e32d875686c7023455d83631dd22b2432585330a862b345678acb12be03140dd812105c6126c32c83431f3d1a3e1ae86610d35192e0468363022e257a1a1c7e10fca1e0c3bb84cb0a361592046c343051a192c3478a471dd22f9c0468bef0f6215345d08beb17e219841ae853b0d361f943bb849b0ac902365f58ee906d6235c469854318ce06fc090813517422fc46938bed0a0605840464d2797ce06d42a884b50cc21a5429d84cb0efe1e54667c42917d1290625285410aed273621984c6935711ac233880b8b86) (ReplayFast.packedGroup 6 0x1cb234cc65b0d3144ae005801b027544a67768699055f1c1c39682af04a9449e30a835f1dda449c28c869ca24f08ec1af86950e0e1cb4155909281eb3ab407a8eb2a117422c61586171681422e309908aa24b430418d8a3aa24719d434651218036005407842f186160bc288fc65f1869099e1ba82668ca7194c25d82a6a22f447c88b8baaa23f0c5c1868bd2854b0a9417e42bb85320aea88ec4030141446e2138530a233198429e81250da544561ae8e6885ff0cfc14b911485470a8c17f50c1862e0c64528465d870a430232bc6570cba161288bc311173909e61a782789fb70a8c7ed43db84ee0a5213dc27b07b51f363f083190f99445617e9113840209b2760cf8920b63b9474747338e661f9c34c42539d82094a888c66f05e1432688590c9019d443e1ab8256a217004c00480cea197432c885510d87be405a865ca432195442e5218bd2849b093434c51098b7e16ec16e51078b32164434151058c2a1a7a2e0c5c10c391ca639487d484f31a8413c5103a0161a62880c55b0d5909e613c82fca1ff164430e50fd82d6059401240458086011416e50bd808642f287dc38b214143e600480f0a1ef157c82e43db815a0f6a828d051014143d61b49085827242f2812c20120491ea61b4854520621ea40a79084a1e7196434f5085a10a408a486c90d12220092878cf370a8a2442877ceed056943b63ed82b48b930b5c2e482daa1d726ac5e9451f8a3e131a34fc35f04ae402c34f46dd87061b7281ec29d207943a61af82b4a1cf0ebc7a1c4c70a3e10fa2e2c5c51e8505ce0378172a18b0a7486250e58c562622871c37d03a5438618d8858a1bf157c79b4bb98bc22ee286ec15f0685436e1f18c9ea1b30a7417d505180d2414286bc1d100de074a86ac367027203240dd50d39f621a5a868c66305b100ee01d80a0a19f12f429850cd897a2952865c31314a1432600681788dbb05ac36e50c7870e3c82862c16f05fd01c62af838b00e1430e1ac869aa1831a0435650bf8c623dfa85ec1fd05ad42ee09e81aaa173189c3379040a16f0e2c2af90a2a16b17dc32243d382c20f4c27d50b388520f143a250b18a4e14bc23650af83da4222856c43d1c0942ae2998f168487090c1a846df82b21b7a849c61504760952075c0eb212542a6358905aa14f13ac2854d658cb23592852c1ef05ad428e34790a183a6029c82e509f8abe3c2a84ec1d3015a417284dc66305b5426609881390049290e18d831114853fc61b8837315351f16216905c80e31f140388ff0a0ef161c83b509786a2090c31942059e06081284ac34f06920b62849c0e9004942460978024a11f074479e8178a11b227c45185a2a11718545985089853e009281fc67f207d421e2a283690f5206fc3ce814f210b04c4012508386e60dbc55b506986e241a2837c043019d41b61b4906b838206fc0218ff2a0d30dbc5b0506185420d4282fc58b0b0e1a0a82ec1d103a6416603780f0a0ab011c1e05053803605e20facf7503e941460338ff6a08f02b41235045a0b63a3c7c450418abe0e2c356503f8cf6168a81ec38306a140ce3848b249cd3184c73450258c4e09b2385c7350e15408e1b481be9b9b18546e64f8187523e0280fc5350995053e005814e9f93152479645b58b6a3f22684c0591a110a6e1ae829a9b9f00c46e742f382360bca80bc03920dd0436032810c94ff0d7c53f411786d6045a2e7c04b0b9d19c61d386709ff70df48004f1f86b23c7a7e9cefb1f293f367e986850d1238aa2e3c5c71f993f7e1be847a9fb708347fd417b8aae05ea633c36b18cd3f66062868e9fab1ac47c44fcf86b20ad222fc54503811146228845f0a611d162a784b50e8a135a7e6c04b07813f2e2e0903c9f930ae40fc4fc780123da27e0d0491ed13e7603780f69f1b0a2407b4f59807216dc7cc4f318b6e3f6278cc0f702153b760eb81d511d93a3e2f4863281030f7c0404dc79e0a3e62684c3e51fad333e28385032041323603880f690ef21dc46f81d91239306e384873c9833177c6e3429b824a0a6a5dcc5e30d590b2e2dc82cb0c3d2ed6364807c976701641e74baf9f7e01f252ecf9d1f7a020252cc055030641a2175c2eb04d91c96392873a94ab18242984a3382ce05b401249ab870615740b781d0906b109420e85e51eb51f0e1c1815b03991d1623f870d8d821e3a23dc55d02ba07421c8c38302d6073217cce4d195a0f94739425b83b220d20f8c3e107de320a046c39104b607c40ea847b05f21c3452a80c714ba2ebc4d58fff06d20234507835706e63c7478c470d8e8a096c0f881d5072229643868a568edb084418047458722023412d81f103aa185c507470d84b611ec1c88baf135607c40ea808d141e0dcc2148357091e297478f865914662ecc1b480b31ffd11d634a8edc83e311ec1c8825b175e26ac0468b11137211d40f845d188d6119c025880a853714f4330869f1f623cba0f8cbe7018e3ffc1b48ba117e21fa40908353148e196c18c8beb0a7a0ad436987e105360a6438e87830d7e0b0479784cf0d1a1a4c0f881f31f3a17443a287c30ced145e303842e88eb10c45dc847b04b60e440468b11175e26ac2a1847517e2188429f86190a2e1f843f187830ed21c341b48fff037e2fac05981210cb2132c28f8bb508891c365f886191742196c75f8bf10c3215cc5da8ea888eb)))) (q (q (q (ReplayFast.packedGroup 6 0x19ae3158ef08c4724e4154807f0b36163401180190022167c00f8829125219ac3308e03027639743778623121a46f46b14e03927224a4330853d05520e3403f83170da60a6470188ce9c13197c79746cd8d9a38246444e5d804600441b58e5c9d8f031c2334e5d818a04ec0dd4d27891e349a488c659125113fe2cd858d07520e942a280c708da045c30e407f80fe216427f88c5024a24a227fc8290242408c29290f1127224a432c85450b3e16343318369037601fc42c818d0b3603148de86231d7e333404e851085b70d8416d44c58c66410223dc5950b3e1a0c1d5c38b08f501fe03f8121098a20a4476858d074e167c1d586ef1272244429f8e5d119e0c4476388c50cca196c8c1866f0cea24c42ad8c81034213fa763c9391222166c2c6859f1fb246f431189290cc619641968e349cbb167c7018321053a0da42e44e0391da24e42c6859f118a199418b865b064e32063588e3c8ddf151477a46cd99020fac1f88e028887196460b407f82420d940df8545235e166c2c6861b0a4a43c449c9075016624a41d2807f11fe0ebc24c8e4f088612c43b480c50fc60b8c451407f82420d940df8545235e166c2c6861b127224a42cf838d02fe0e9c1d283df0cc619647468e67006e3974666805903c201fc37786cc9cbb026c41444c5824215c447f84c5013e0cbc0d944c58ae223fc1d28929098a220c0da83a711da20a449c809b0d2a14f41ac841d0912128c48891af124239a42a984290fc61f943cb8769098210fa6d0c38b20b9356e1ae8efb08ed1316090858d0b3e356c26288ed0656199472e8928898b0c1c090892912720e9c1d5857111fe3b1c498858d0b3e19647e786630fc21afc26289fb02b63a0c2698da09d8f15748aa4e5d864a3f7c2624d5b8ae223fc0908ee2898b233c2ca859f074a24c434186751d8e356c2628e5c85b70a7418e82daa37b24e430c88a2a377123433951b9894e17f28dac6131d3146ce3578ed09133184c30a8898a34f155427b4d6986fa35a28b4c5430af115c61d291b50ae2469c8d948238a4a06fa2b8d169021215c41ef84af104646d22b8c3df074a12bc2b88e5ea36f17647d751b5874e17dc8d38e7ea36746cc72583e31d2d46ce1f383e11cad46c674183e51cb545a61d283a722d2469c8b251af9222184c49c5169874a0e9c1ef85950b1a45a42fe8cb8a35b20bc30a87f6a357117413080ce904746ac41183c5103146ae2aa881f1e6e0ebc2a08814a3530e1c0e951a18a8646822b8c3a9075615ac2b885309e0b3c140e551a787be46962ca858d0bf9436e1f890daa347125424d8906a343155c79b519f86be185429c869ca33b010481a491d923a21fc06b88b0876b00e41da46bd8d7a15e28cdc4b51f223cba8ccc82f0c2620522c2d09b12a2270c0ea89688417079432482ef0b0a0f5c10550678b560fc48334b9b97362f2c1868ba0a32f04540cd8178a32b13a403c47cf89e212843e751938ada0fda8c8c6170c2a276a8c7c74f1e65425e2ac837d03a13c861b38f21212d46360638468a317019c0505189805201fa15cc2b91a6d461e12f86328a5714ac2ba49c7893a271a8c2c0051d660acc7124fd386aa18547e951839f46430a21ac6590a7e1a5425a85491f0e1e843d186111dda131c34d8697066e10d43ca5181870e157c82781d102a603aa8bfc7bd0f4d45f61848392a2f71e443e94fdb8bca40821b1c4770cc20d8a2dac3271fb500d601a85b4a2f300b4002447586b211d20c2c06f030945de0eb886ca2eb32541f68cb8a0ab0d7c34d4e1583b620c2422c1d910890a7e097829e99070b8c4b9446388c64152640cc8107c6320a704ce0907ca38528b3d165192a459c65c517386960d1416c517180360034067516f815a0d428b6c3f11c9545ae84c81bea2cb459472b83e51cfd45a68b28c9522cf0f8c650516587d60fc47204045808a3fca14fc4bb053d45868b083baa2c714e429a8c08a2c30da409c80470375457e1b490af05b60b640f3909888cb151423246f384761a7a061c0c300490a7e14f86f2a2bb14e429b89da8e0741041c5870303a142b68568e1ca123010c848515b9ce23a5c1f58caaa2b30e1435651578b860ee282ac5c320a90a961c2867b0549013e09b804e9eef0a747bb515582ba141427b51538a7214dc56c515186ae0d64452514f86d24226780908906a145362c985870cc543460f381ed21a1117e063845ea1a316842c790d0908b075c422514b86d21664823906090c721d443182e31111452629c85370a6a309a84dd09b03ae076c4ae509b927607644a2464d85b619342e4c5c92135451e1888942a28b152426a5143862626a2829c01320a545061af8d64a16b126485a513f847609b2396c2990e590a6e30a829a8c6318c4341511f82e638f2399c5f7011905ce0b9911f179105ce32d873281db03b40b95125819204cc0dd42f785ea0cc208dc2f7023543068609125175543e600590f8a27b002c00480ee81db006c00a80ec9e57156c795411b8236194632882a6a26b151409991349fb705547ed513b86b20c2423b8f159e2a3e92399c659178d092e1ad824b05660aac39946998c2a1a62892c38d224944e61aa82bca26f185478f45d58baa176431f5135819606f2899c261052944c61ac869ca25f12d41d784c68f8b14b43e2512d824a3cba396c23b06b6) (ReplayFast.packedGroup 6 0x14ec1d78446920f156430f80e3039d240e23b88fb9ea23e1a47bc9cd0f2923ce06b8d2491db037c00848dd86ca150c7ff88dd037d239e32f84ca91c719f433c818a91bb425c4368ffa919f155c357837f0d511e762ac879c918b0ebc21f48b98ab2400400881d09153196c18b91829133150c768489387de0a0a444c02d00ae371c2d9410f8bbe2ecc7dc810e90fb014c0c9807c811f0254047802490eb00bc1f7805714b921b605380430021218e0e98859868a07021dac5b701063ef41da482f80e63daa40cc38b1e7920561db80cb08cd203e25a854909ad20262a084a50af504467bb86828023004408847fb802246023fbc01122d51fae008915e8f53004485746f38022422236fc011229d1a8e00890908cc7004484c4623802243f230fc0110dbd168e00887a88b3f004484340eb802203aa2cdc011207d16560088c668b1b004451941858022061227fc0111fc1062e00885a2804b0044012405580aa062c03e44e39ed2164421744e186e21c4c39e83928953066c7e2441b896a0d8e29e8362810700b402a808287530ea430a861315f50ea65df861716090e9e2dc861c856f2b641af8a808507373c7de84e284eb015c13a41e1820a00ea0cbc03d00d2065c05041758a86401427081d081870dfc88040bb802202ec06140ef802203046df4023801a05d200cce1d0d0e3aa2008d1a1003200442cd858d0b3e008c0ec82b709fe03bc43e88cf118a1ac430d8663050503be0f080ee803300448d0802311c6125415b80ef0046004400c84ff10da237445c88f2874b1e0c3b342b781de00448d0802303c2106a141c6590c263b6a12dc55d08c905762ab86a681df00448d0802304b600660ae8018819b0e14355401f8ab613d200ccf890d6200460088291056e0044404802302ba006400f88ed103203bc14187fb0d4618ac68a84ad0a8a03347a342b78022006400f904f050603c211bc37b063a41fa008c23710120a4c0088545056d00461498809095a004215bc02321be1faa0f0c15d2082157c0f04237852600444048023050e12b47a49031016620bc29c87f70ff646b47e186f2802300442cd858d07520e9411b40119012008c00884a9056e166c2c6861f0b2a00441d383a51cea393c75083e30526203a15bd1a5002300442cd858d0c3e0adc2cf85950c463a8440a86631d51205634583991c39004600883a5074e08cc20e46238b36163430f86228023004400f8293019e10642cd858d0c3e0adc1ef8809004605741d383a50b2a39d47538e4f19d632bc2eb8033102a1fdc4178fbb103f152c33942b7856e20260ae84488fe30f9c1f98c908d471fec06b87f08ae314f425a812506c512a62548907092e23ea254c48d092223da232c0e7235105768d0815c856f468c011415d80460574244859b0b1a0adc30e84a90c350ade0ae848907520e9423291a282bb0ea41d2857111122024351815d2342008c20d82b71e6e151c40f80c708d9207e46285390aca1e8c77688cf10c619cc0ec8892856f231442c825b08361514467859511723b6c32c887c82bb1a8c0ae91a1056d1a8e444815d0d463cdc2b786b0901315c42cd858d0c39188e7568595913222a430b8916846f187423241ff83fe08da2b8c5710b36165414186328ae34684358815d056e4684011859b0b2a18cc1428570856f157c1c581d120b6157c15b90a68ae30a0c20d44a987520e942a280cd08cd106e311880882bb057425483a9074a106c25185451d8d106e20d91a10046166c2c6861b10b2207c43a81d9118a23742b888e69113166c2ca82870c6521d62cd815d0b2a0a2c319481f8b36163430d8875111221f42b8c61302a105760ae881f0b36163430d8859105e46640a8415d8b3616340ae8ee90d4618748d68ec28837157c0ae84a92342166c2ca841b0c6623fc256441b874e0e9420e8233083512a68d08023121a468c254857111ee166c2c689030c3646d2486c571011a157c0ae48ff81ce413a424c3591cd1096e47f825b109123fe0ed917691db125440c47eb8fe2075c3f548b98a6e15340ec85650ce6239c3d188931dda3f6423b88b8919f23740ec8874918b22240ec88f29147126c4e3488387d6324a414c3c508f9188e0ec87f088f71dbc2b242b7a0b60786785847a8373159415b87a282bb151479b407f86fe0d42011c8291272220c3f087830c4605fc0ae88ed03c21bb436589290022008c00f801906ca117c486853b00fe166c2c683a7074a216432c8f2f1262186c8d7855b1ac6399c7468f37075e06e447f8cf50136333402c9188910724a449c865902ba23b431189290022008c00f801906ca117c486859b0b2a16342cf8a7f211a3f6423b88c490b316342cf86628c4716342cf88590cc6188a42cc9390022008c00f801902ba23b41b2882908be243429f91af0382045c05988a312420b8c091c48f0852048a311c15d11da0d94414845f235e166c2c6861b0022008c00f8019121a24e442c807f074a188c49486591d7e358c7338511037233d421c8ea9082e33340c983291c69188e49c88c500fe166c2c680230022151430d91af125204ec3308d6282bb244431188c5071a01fc2c6859f02ba220c76e866310b204d43588d6682bb24e41ac90df0a66244434d87e10f06157c1c581d100fe24a4797893102ba26ac87088cf06de305a488c9111271)) (q (ReplayFast.packedGroup 6 0x196429e84c68e3314043c587ed0a261454492853b12161c6456488208fdb14043f685530aa2246a3f6c78b036a1454492852312651c660ea88e88a470e741d183a10d2a1964139c2730a4514561d1839f0282135a26ac1b507460e7c1d0885310a2154428a878b09aa19bc467884710ba1a547e7853d0e3114560da83a30742273442e44cd899a1454267478985de222236ec29d063e43d436e8024842b112c10a8f788de70e841d1872e8d930c44189830d14610ed60778f7301610bb609680ee839315642cb81d08107177c2db802f076a020c36486c70f123dd47818f9b202e3d640fc8c73021a2ecc684853b06b608ec14c82ed03911a8e22c915683db0d2c79d400f801e07b2332c00f10d9198e0078906811f003c0474623801e238a30fc00f122d17b600788b88b47003c46e40ef801e03ba05dc00f0175004600780108b43003c3fd459f801e1fda2cec00f0d45166e00786628b2f003c3114595801e187a2c7c00f0b451636007859e81d7003c0754491801e166a141c00f0b1909d60078594830b003c0c2418b801e062a012c00f004907ae030906283d306ec0de834503cf14940e840b58a72152c24881b880ff150c76c401d81fe413a00bc36908bd003e03f829300fe16742cb858f002e007400788df016a21a4477828f0512223c30e8633115603dc30a88f2816b01fc6e386b1001e01fc4778695209616742cb88ff0c6641041ee88df115618ac82780fb020203fc068858f03d2079c147888f0c3a18544c48cf31d1631446658ddb1bfe124c247806504ea0a0c46988d9016a39942f6840f1d99008630a87fc801f01fc2ce858f001e005c01085a1003a07ac37985571e4a20142a1861d0fda3e043328531075612f23f6c58f001e12940638f0f0dde463440090788ccb163c2ce861d001e005c010801d1f02244c298858f0b42199403f8597001e005c01088bf078212f476c85030212129c83f8ccd1ed2459404646f380fe16742c7880522a2187437988770fda1fe4144859d0b2e005c00e86330fe603dc3158d25123a1ff624a85391de11bce03f86b11b8d07ae03f859d0b2e07ac0ea81db0de621fc47f86331fa91bce0f581d500fe003c01085430de6413c07d8f108de701fc402915110be221430a831b0de602cc0638dcf10e11bce2a1800f00423c420f5c7fd109a01fc2ce8597001e07ac00b8021003a20142a18837125620441b486f31e223a3422f8389020e03ec418884b0c663e9c41d481190b60d6441e8cf5062e1a6413b8efd1b9d1ff6426807f10aa20143fe8495106e413c47f80d11076439476e48059e7a07ac0f380c52031200600780210a0e04ea3fec8451c291fb63fe88a50fda184c4478ac9112d1ff646386150ff22b2447747f9926a076444247f390ca076445847ed90be076444f43978c32403417142d586be0b8c30c82d4872b0d9c7bb42f58fae14c2163c3891f750ac63f087e70e3a1d046d54277862e0d6478f8f9506760b1a03fc2b104ee20141ca807e84ef0ac4183839706de0dc41b988010ff21fb4827904b0abe09dc17a8f7e872f20ac1ac83930e723bb441583591cd2204477487f30c2a44c429e881a85630ac41cb90d1100a3c043fe882b213244dc29f8fef0fe50e5e41582b1100a16742c7800f03d6005c00e834506d618743f982950c2a1b7c3fe839710020dbc78f43978ffa20144158dc51e3e0e3c6b38d391c690ac6158839700fd0ac685383610561429e415859d0b1e0a3430e87f30c2a163c2d086651a723b6a84cc82b0ffa34e484bc317182d40661b582629047140480c45818ba63422078c82303a103b603780f101d9072625a854f08521602078c0f1039245ba849c0091ed502ae055844f0f013e8e29c865b1f461d0a848c3190cb6064434c4859839e07342928858a11f00340048178a11b43bc3d14279870a09e240ac545102918961f690da8807100c31242af86b60aba125c2510495422686b908e816b015c05a42ff86760bfa2cfd0310b3d421e82990c88fef0da43fb469986b61a62476c35f21251c0e2af87028be31ac435b41ed8be223b4827407f83d607b403f507f8b2e163c8dc503f894e141c7f24ffb8b6e21d26e3c59d0b2e371a7f7cee910213f86184829922713f16234842e9f77155c3554fb9897a04aa7d3c0d70c56123c68a4f3d8b3a163c774861a9e030db47804f378c560862675c31f19d53c3e25285ec9df714f42214ef58a7a19648c14edd90b6076c49a4ed185324462763c53921853a9e11d8fa69d1b0e2c7804913918e22943098896918f185430b8912917f231c32d88be9cbb187471a4d399056196c3fe4c619a72321c0c78c609a73064c0c68d389a5339740c3818d1a513976630818118d9380e0c981871aed373e3f187e70e121d04887833d072521c673488708bdb15042f64dc583d207b46e24dc791fe18cc7c448f38c5623ca6dfc4a10ae93686250857c9acf163c00781eb002e007436f8fee99eb20f432d885a9257185442d48c7918e197c49548bf8cb222fa178c29905e117ce24785f299d708347bd4c91a32225dc309898098cf125424d8a5e94bb258c246896094670524186867506ee3c3a483c0130012241a4e6c6950a7a1cba4e3c559101124e61c3900092630f142424929870e039c0e649218abe368248bc3871171244629d90e6921b) (ReplayFast.packedGroup 6 0x1e0c3af42db83ba0b6c825904f00de1d8449b87830a7a217c32c87e111861a5c2c78613121d1d860ee8759126d1d7e26b818109910b6e29a81db0a9213441ce83a3073e412c827813d101e1e2c7a686110f4a132426385650242049432a875f20ea3d4c2a282db093622f216dc0a700de0b6c84783290fd51d7e470848d100e1bbc46d4515827a412a240c1250ec111d628a81dd03ae24da1d2c39d07460e841d241dd8ebe120447884811022211c3f68475073e07740da886b1e4a1c0c45b86610cce311a0eec7ed0a7a1a5424081dd11d220ac435904b027a20e43d9482b8fda077424088e90aa2148a408c82b0fda077424088e9073a0e8c1cf881110d6412c09e88f10a7a13243bf877509ae20e62a788e09057150c3f684810242049481188b690231fb40ee848111d2145447847ed89021d7c472466987460e7c334475f83ba11d4357839b0a1a2262127c4a51fc907760ee824f0fda1d7c24481dd102620362a08ace8fdb1d7c0ee84750a86028c7a980b302421fb424c88fc8fdb0e741d183a10a7613243c28769088e184c426475f8ebe07741ce83a30742150c0518f53016604843f6881d074b14ec22083a509911fb612781dc8ebf11d41ce839f0fda1e143af880d109623d2406c1dd08ea0e741cf8ac9109620323f6c1dd0fda2424564881c8fdb07742a18f5302420e741d184c90a7a1f4648a8ac910591d661ce83a30fd907760ee848108ea235424988e083bb120447084810fa221ac0ee847511aa0e2c381904b09d6416c2fb87588fa3120447281b50aa6148c47841dd8aaa150c2bc86af0aaa150c2bb84890fa2120446d88070e9e224430b88f1073a0e8429f81dd05c51f462aa85410af215dc25284810d5e201a3d9c3a3073e20423b0c65f099912064158481122a120441587f7121112062408ee9114e0d5c3d987610e821f4442e831b1f4a22d40ea888704be20b23e8c7b30ec21d042408ee9114e0d5c792913511920c5c7d28393116a0dcc2d088868f6712043e8886c89031ecc3fb886d0bee155c23a838b0e0612047c488390eb2124c48c4839873a0e7c73f8e410b7a206e5dc85fc8eb3155c1ce839f0ae638fc40d8e72890321b482780d10c4e12043fb891889030e7c1d0849310d212047aa87588e07413c026870290372ee47d547d190d2248a3d9c81b0fee1ecc18d8317118240c442847b38fee0dcc774886d0bee155c3d9865b0fa21a4433788390e7a1ef444e86150c7e189c356834508be216a41cc3731dd23c9c0ea888b206220e23e8cee910da1f443ea875f0e8221a4793889a8f670d642fb86930f661f52436c475011a413c825806f105623d4774858f112a240479988bb0cb6185434c831704ee373c09080b31e691af62a086bd0aed21a61ce839f0bee124c1fa486580ee3da230fc36b1ebe02f40df80c90c3d217e1ce83a308ee19847d946698de619a242dc81d0fee20b23adc6110eb520f67c884c8906f010403680a0905720dc41e882b125a17dc1ce839f0a7621341fa875d0ecd215621f83a5098d20de41b81c308ea0232415c39d074220aa425c5f707e920de41b884b109a14ec496484b906e212c23a890110a6229c30b87650f7642d2429c54306d63d7c05e81bf01920e2c2f6484d88ea240424c839d074210fc220861701663d7c453483788ea0e741d086130a7e0d6473487e30ed220dc21f484b88ea0e741d0886f093220ac4434845a1260eea41ec475106f126424788f88e7f0d6426ac48f107511d626a84750e7e206e44387918fee21ea39fc81b0aae11941c5904f2096435c06f813d106e20f4283881b09aa1d3c39f85430b3e211239fc3a3073e248c45a893310ba229c1b8854f06363c9c26b87910e7d21163fb88af113a23041b89136907b206c2539004907718ac3ec48379036129c280900490570d6429f882a9063150c1b58f5f0cca06fa40dc81b105920ae3098c78903713543fb881c90231bcc3c584d68fe70b8c30c87e30ed2111a26ac47509aa1fcc4358543200a23c44118507209e412c47488e5108e15c445b8369204619947ff47f38a862b3a26ac4a1091211d426a86af11320e741cf840b07fe392226ac557073a0e7c1d088f111b62384435853f0c260e2c21f87630ed23d543f1854321ae413c06884810c5622b407487430b3e22da23ac47509aa226228ac551036a0e8c1d089cd0f16145223ac6af0aae11d426a81d50e32201a23ec5411b7d11d63f9847509aa11f42ab87fa900b15047fe447d88fa129c26a8fea88fb201423e8547902e123c409447d836a0e8c1d0854711b6241423e881d139a1dc2402c553109e0e6c47045478d2a06d41ce83a3074214fc3ca876318a511d63f9835909aa0e741d084750a8e144c2a987fb120a39a430987e30ed210fc2448f5c88eb1fcc1ac84d5036a155c3fd880507460e84484853f0c2611d2402c69507460e8429e88018f2a43b23fdc5411ec11fce2ab87f28ff31a0427d447d873e0e846ee847c8fef0e741d186590a7a3ecc7e747f389aa20b438cc543094e15da26ac5010a0e1c6426a45238a7a148a38cc5010e3218443f9855103aa1fdc29987fb125a239429f87f912111fee29981b507460e844e6853b11e224543fcc4a1159d1fde2a881d50c2206d41ce83a30de61a5449688f10992048413447f3873a0e8c49289330fdb))) (q (q (ReplayFast.packedGroup 6 0x1c243bb8f870c2a126c4eb82871e922ac44c8477f92ce253c0ea81d7138227ac134c2690146150c2ab8449119e2b3c0558e370a611d9e2a18fff037e010c3b0c3830392029c8004759938227b4334c1d912ce076c4a7855f1e1626cc33489910a720d643ac897d04760e5c4d1913b13c91d662af8f0b136619a4825904f07160dac4f286f313461c2e330829906121b4c09090a103751bce86a868f014e16521cbc68f206202cc1cb89d68d4b157c78589b306de27b418886a48d8717dc2498ee08d4b3bec4f2466993da1684334855f1e1626cc188836f08862792334c9ed0a7e44d44eb43dd8bde0f7211bc681046d0f767ad83dd0c9701cc7fb4547848a165a291c3850cf61ab223ac62b06f23b5a1d1c37d0aba148c6b443a19e723f82065c0bf01960092007c38b001d073637780c70a8a44d409681cc873b04d414f868f01de058404481ac85b7151415fcf490cca3d4a0f3c36b0d4907760f381dd05b624dc0f382db057e14d449642bf88ea079c16d82bf11e207640ed88870756217215fc39d07460e8415f88870a9a20b45648915125a126c7c387a30eca184422084c901662aea15fc55b209e0344416892308ca152c15f862b1169148e33281d088eb079c49982db85b611d4474882103ba24bc29c839d07422b244858613093610fc3b387830eb2249223ac7f712490e7e2a591ba85b711d429c869505b606d42a681d90de61e8c1cf85650a461fac472439f8a9a06d4291881c85b711d4334839f0a720e741d0904b209e0b6c05980a70506032c06488130fe61fd216dc39f103a413c068839f0fee1d64403877f1e923d5440b854705b50e7e1d5904b02de05b40b3904f01de20fc29c839f20ea06ec1b4864b10a2076c472464b8fee217c45b439f873a0e7c090804b0272199c32586591cb613a4723464b90a2233446083190c9519a629c86690f2221aa334c7ef073a0e8456488730ec2184c21f87670f061d6443d451587161a0486245138cde42a2243d0a11e9111d60ee84750a7a249a23ac1dd124e07743ac86590f061f8482a86971142184c774890e86833c5417143398976059c0988f4485b70e7c1d0854b08fd0afe1cf83a1090e125423d41e788ea079c0ee8827105a20744098435091a205a139cacd03d305540af80ee83cf0b6c23a82bf03ba079c29985130a32452478b8273126d079e0f38133025a0ce40f488868673079c096813302420e741d1834109921dfc3ba8339026a077428a88111185145609a812d026604841cf880f027a20f41d2c83f10b10d0643d81e9907e413a0f3c1dd07460e7c0f38927125a21ec4848549067206ec0f4836b027a227426b8f4f05c5079e0ee8341126e243c4408515018202e41d281e711d514560ee839d07461a3c0dd88c306d6198445084c71f6229fa1d2c1dd073a0e8405980c1017203142ca88a11252186445984470e162c921a0c341110e24541d280c1017214521d2c39f074206f40dd81e90a4a0d1409e81d301a2248c2468744868315241d1839f06721a3c0dd836b06821e2c26b813d03d220444334341873a0e8c3088eed098e198445e82e311150ce605980c10172031428a839d074221843f9887283cf16540f342bf85b611d41ce83a3073e06d42a886690f661ffc3f6882b1066245415f907501660ce426b878b0eca1eac4914339a0ea04f40a488d1064a040c0d542bf873a0e8c1d08121026a13243cb88c90f0a1e1c19c83410ed21b0c3e8865f074a10fc12882be906711d416d8669125920ae3348291114d1ffe29a853712111fb616d84750f6619a441947d1891a248a3d9c66903ba24da334c551036a07741ce83a307421a543e88f170d1e3f6429980b30f2a19a43d987630fb619bc09e81490ffe20ac0ec88a10fda243a415c39d074222443f688da8fff08dc46582e311191f4634a8551036a0e8c1d0827322921e543bf87db0eb2230488a890884e707744938273118511d616d81dd0a8a1ffc56480c71e2e07043779135068a04b40e68475110224dc3e88927118606d41394475824220ac41e8838839b07041a2883f039a218c0ac84750b2920fe07180df004920f61d1887b06c6219a41cc00f110d20ae2a4882b10670764478482b836a076441547ff85b620b440e903110221ffa415c8e504e622da408c53d10bd1f460ee854f123d09ce34a839d07460e8429e866104e51e5e1ce83a3074214d441e45158b2a412a16dc2db03ba215c28a853510a114560ee8857073e0e8c28a866f228a3d343d285490aca1254427451590ba1a54268851510821e5c09e817707161f423cbc69503ba215c2a483a3073e20ac26b81491021145634a81dd10ae15241d183a1070a1f4409e8515106606d40ec8797108e1f9411b8743107d20ae1d183a10f161cbc0da8811a09620ca3e8c1dd10ae15241d1839f0742135c3d9878f036a1b04419855f2082074c31380d1090e213a1c8c0e307211d7e19b879485b71d7c16d81410a2a21ea3afc2db0ebe0e7c1d1854909ae3d343d281db0fa11fb630c84468fa323942a487d10aca20743f5cac91212123448c47d18a6e14e43e8475f85b6077449344758a5a0ed20f3c37d03ce3d4a16dc47503ba0e741d082db110215240ed85350fde21ac56488730ebe1d8421f8613110d1d860ee8881091a21e23afc39d07460e7c3b187670eea) (ReplayFast.packedGroup 6 0xb8c1a087e5144e28943bb84b68487412c0b3855d071605b44d5836b0d62090a419ca13087a2852407c6670ac228f4539865f19010d061ac8340887b3f3c7a884b6869b1d047d2433986be1f620b6c55d067205b406080b9107e0a0c0e7416d8aba0ce41d883a5050620fc1a6406390721584358806303ae203c21e8bcd157a2fec825831320b6413c0b3816d0cde20fc0778fa307622e8a21ec1d7087a2b1c55f854b0ce6133653e836b088a2b0221ec55d0716416c827904b21ae13ac06f8167050603bc1d8882b0cce20ca1d8c369027206ea031c80f09a2292450f8843147e292c29b83750852152c1d88a530d2a018c2a584290a6e3e24827862710e10ec62b086b080c727e406b8a4d0aca19cc32c87a10f4628343718f550c223bb4062836b038e11fc7cf81bb00c604841d8843d0999086611d821890e3034423d848290df075c55e481f92222d92407c84f0192203c4dd89bd12e6207c4e2480f8192076c4a9894b127a207c4a440ed81da26ea1a6c1d3069a203c431486d9f9a3ae21e7c651079d1e262ee8788896712cc1b1486b996e36640c18d5484871aa412186aa90d3025c1dbc3b7083d0f462ef83d090cf1a1475942b985660ae2430c65f15c91fe60b187f88cbb149482146538ab6197227cc3510ca6194427c485f8b0e3ea227ad0b109e9217629c853714cd194e32983508163009405e80b090b72f445e683af179521661b783711309215e2f284fa90a31a0418043cd89f213d40b083cc809b1a04026484f892a126c4e9484d8a9a152c4b14085847e0212423c9e3091a276a419c6c9066238aa33cd1471289188e18d9142848719e441982a70486188a420c54b0be520ce2c3858b0b120a9c7c7404d89f641040268ff6905b1824057842e8d9320cc364882c90671b24419483d82e205a401248398ac217c2419c31b062e28ba416ca3f06322e62415d009175a19645d343d587aa2522413c96512ba3f3c4b54821853a0c12265c65909950be617c8625110638fa407c52901611d460b08750817b02f440744f782c213dc03681ac903b01b488e4803869a435c27f40eb8aba0e1c0e981d102ce03aa1e9c50507a51eae3308ad28edf12544b1476793fa281c131c44514010326131828706d63ba406481d9137e26ec22289c481930dac77480c90a3b14744b0475f95822af42228ac68ea3055c012470b929a11144a9451d92ca25ac222c49b0a6e19643098f9f0fc21f8c3f287830ed21ddc2b2851d0a3611144af901e8da7255c0eb893e8c5f25240eb89608c5b075c4ac408f8a0a023a131c28d04c50f3e27f8350811f00940478f4084c7032484d8ee922ba1fb4131829f0d1e02cc05e8025079e07644b2896112d6196486187e50eee258c25bc54b091a3e1a1e7c05122ba13444c38803137626fc4ae89c50d2a26f41d8c54d036a035c24684291f0e1e843d18f550f2a1d94241847f096e1eac317862d07620ebc3b38751079d098e064826303b225944ac8ee912c225ac4b182c58a961234481426381923ba44ae854d133226fc4dd89c5120603b624689bc81b31dbc7c340c98aba26ac1b58ee901da0e1c11f81d303a203a414180c921aa06ec024826306a2036406d42418a360d8a076c28d07563ba41b589ab0aba1d7c0ed8949128614dc369838b2096435c4a9894d0e1625044a580ed2142152c24681bb058a090430788fb22611c2e1c5894d0e16254a369c9ab12860dac2ae81d3039e0d340b3816d129a207401280c921aa254c0dd89410cc2048414c83090da51d7e774836b135615744a289a9137614dc410838b2096435c4e289bf0d2a0c2c4cc90a101da26f40dd82c50a96123421482410aca183c3d087a30eca3bb421f8f9f0d3a12fc3af4821935626a42ae81d3039e0d344df881d050643544e2830b1331207605e80b10a523b9a185c30b1da1205e00a80090275204e32f8692902304847f0480f81920092403c62b200d193e327811d09791ffe31585f281e3054c09680f08ffb1fb42d047f78b1640ea3fac5070ff511061d784408fe70c447d247ef876e11a23f6c36b22491fae89a85a08fa3402c3e047b381963d223cbce010a611e4632884c58b26166426241af826a06ba3c3c6130c2a2cba3bfc179210e04543f4461f823e0092105c5430c3d07760ee820a8caf077432b476783ba41ca003c1dd000d1d661b9837115311d4e74c8fcb1d39176e2ed86b50fd11b3e1b48766855f3bb434a91311f42146415742f186ea0bc2352c54b14d500861af802087370c647d14111a0c2044216dc39b05b61a9442989ea8d4b1d6414682da8cd3196436742db93da0e6c4be835f05b6270414a866913d624e41ed86a52082253c337831b1aca27921ccc3111df50e5e32d909685b70e6c2d1897d13da0e6c4f5919f0fb63bdc390904b209e04f406882db213e26cc143899104760dd413783970c4e268c820830d053244421cbc23b06be0e5a16dc39b13d6413c825894f0a160b6c4f6897d0c2a467c4f286590ea60e643f0878313ae188424d8e290ce6063c28d901e8ea70e6c4f6897d06be18547c486270ffa277a1cdc77f12ce27b41cd8787138207641b989eb1e4a3ba44d1875313ad1e1e146839b93da1dfc4b3897d073627040ec837313d63c9489b89a2873727b44be835f0efe259c1cd89eb13ca153415a87e30fca)) (q (ReplayFast.packedGroup 6 0x12447ff8351026208447c28f8b054a183432990ce888f294c50d9011062e3e9439e87bd02de29ba19bc54f0852122c41442d78166111a145c55d101d07be4a881ef0522254416b828b03dd0b5e5328a19145629e416b8a05209e29b416cc0d1091e439216bca2b143229b416ac48f0aa6223a0f7c95105aa0a140f742d594a228ac5328a7906b2135453641ef92a20a245158a1914ca07bc5028a5106e208ec8278a6d01a218ac77c816e83df29940da8a2b1432294411d837106ae29e419b86b10d2a44dc29f82d506821f6c3f0872b147607bc1838a430f060a5c1b482d705b21adc53881210caa3cbc53a4547a27a462a248c369204604c407781c084d3124435640ab8a8e287a051c6af119e155c2248543014609a48b48acf0156304a2a3c31714390d3e0b78a4a866f29e44248a5081f3018c07c82db0a920cdc007862f209626b44ed89d5027a151a07cc337001e018c0ed8293069e2fec5fb8bcd01f219d41898bf522822c4a2a3c67506263cb48bd89fa848f151c12346df8cea3e8a28ec2471f16225219bc00f066e076c82780cf06d20a7481e8433015a26ec288831d2109033e0078063019e0b6c4ce89db0ae22752067c063001e076c1498bf717f62e8c2b88bf4815302a40674433a0960e44827816501de0ec441f434f83b621ba19bc00f03b6075c317829315790c161c286ad204a0c12088c111069e3c82178c43323350546330912c821f0c7c86c40fd95ba0e7c57340f986d60314450400f83b6003a072c55f0716427204bc1430cea0bc2007c063001e147404b80f90a92413c06885370ac221dc2b287a10f463d5477680e51082189c7ea40f9963230341cf8bfe812f018c2b080970c42142c07c8c91093615842568e9881f315842af850b0716435c82788ff01be03e42cd90750182144436f85471f0903e647f904f0936034407c861702023a6207cc3370a9214dc2b287a31dda10d488a8afe812f018c16d904f01be23fc031855f0716435c2b086210a16126c04b859b20ea03f407c8d4f031a32aa04bc49b0a6e199c04b85650a962cd46188c2d0c32054204bc7a30f4e3bb43de809701d6043c0b78b3e8a3b018c0eb800f0a3a2b0c2a4887b113914760eb887306c20a4c28e4885888a2a12439c06310e615240eb8885093615240eb85370aca19cc3d18aad0c22136457248858a6e2a2c4578a7a90e7075c1b288aa8a8f09ec44a4337910a2bd2007c28d1162003c4df89c500c621cc16d400f80c643541b381d70a6e03140dd800f15862b045638549096a126c2b287a31dda39a419b854691630a3445848b38ae226fa458c0630ac220ac333850b0d623b22457c49b115b11e488a48ab95ce111457048a1a096413c847818503752256883904090e703b421a4547939a10a455f45118b2e412a26cc65f2259091612284cc84fb151c81e410f821e2bc2131cfc30d19096e0a1867509b1043e1718b9481d72cd41718c3081cb300c1718b14812f0b8c4e48b0080c7009c0728949004e025c0728a4900c6076412d89fc81cb076c04b802700c6075c55e825b1375025e01388950ac645244ed884f13a6467c2a58478804f009c131884e804f039403180eb004e413c1c3855d03a2098c2b080c9095a13443108c911d32144427584e907be3dfc73a827d1bde043c04b8cae84c703942ae846500c5039613180e518ce21cc031856113f2281c35883591d563caa131c87301ca281c43980e506ca098a439c1d901ca22ac43981d914a615344508673141922ae2a680e5112a032449e849b114f19cc4a948a5875e3962450c36b088a2932072c0e503ae426c1b2851c913f320c4e244cd87023f42072c1db112a075c072853710f61332072c0e50f451336421856481cb3bb456382e30999038607080e500492276563867314f9225614580628cd7126c339406380c62254064898b0ac645744ed835f1922213c33589d28e171ddc38a40218c560082031c063112a0d94385889b932a11144c7470b80c62254064870b1ad203444d58365113608ec44e89b706ea278c24d854b08523cda44ec063112a03241b2889b073e11144ee489b9302225e222897a8e17018c44a836501921c2c0eb895512d60e7c4b1488596722cf43158885096d086624d83750a9610a43158218912b0a4c031489198d212fc7cf488f84760de4214888d8c56251a39ac5370eee1cd4565488b930225c44b7830b12f5222611d9104910f125456848858f423d5442048838c26185c50d48378c26185c54546418c26185c58741dd86ae0d64599416f891e1902058c4ff0161018603081dc809b05bc02641af865606ba0e4c38303910ff61fe883691030e04675424b8d2a092a43fc3571b9d05d62aa817483bb17740ee487986e20dcc549406390f2018c43f81db03b227f22b1c0c912ed018e43c806310fe158c0ed8a23129205b451a8371072e299a43fc49b00c521ee43981d709362af243cc06310ef125424d8bf290e729242468a4a90e3184c89848438a96153455f4839861e0d02320c62b0c2e1902407c28303a1090e1ab8fa480c7018c0ec81db048627f44ff8a07087a2802121c06303b626ac121880e9067199c71e865b0cb228e2407c0c9127e250c49e894912a60c441a0424380c6076c4d5856102da1b24198880f048620cc52f8a61146a152c48148339066) (ReplayFast.packedGroup 6 0x302a125c28f0512077c5628b6f06f22c6c6078bab036a185411d824b04db0d7434a912882ab0554151424b8e22095460041df851e092c47f81df17922c0c125835916a20dc45e18bc90c2a413c5e380d10a7a201c3ee869c84970a3c14481df17922aac581861506e60d645a88bc70a7a2f0c34e87dd04a9077e18b828f049623fc0ef8b4104960d545cb83711f4a1cdc77b84471865092e1d28ee903be2ba41b9835507261cdc77b824b168230cc12ac0d7100d092e1448b9683bf0a3c12a88ff04aa070c1d2824b06120c541c782ab0c2a07340ef8a2b14da1bac893823b0c563c0c38887bb04da09bc02e85d50b650aae50c909f1619092e1aa82ab06e23e946ad824b0e710aae0e68a2b05560cec88c8b908557356c5c84255851e0a2418b825481a708ec30a869501a509567f883551ab60e4c39c8b9104972cec30a823b055d034e12a82ab0496034a12ac6950e0a0ab412a47338a7a1cca12ad10304a92326006800902f9231e645818d1a792316080904e874b0a4c14783a4918745d465543a5a1160e940bf88c111861ac48608e389187422c1d2817f11821ac419886b70a163b0a045c09301160092460c28f0c4122fe07d904e8b3b12d43c68c5486971d94220411f8b2a149c29281d1039e0d2c071883f0b3a047a45ec0991e1922ee41a807708391b1619a86c49173026c251810a916f124c498404f9de607f45dc8fab009d22d606a8522888f18ac22348b1865a06aa457c32706011c963f98725146522ae2fb84930c89228624c88c484870d5c121472d88522e2a21fc0df013204bc0d543a5815610fc1d28ad70512223a1d2cc2b074a1cb47ec8bbc8e5b2fe41b981170a660e5a1d2cbf918560dcc84583a517ba1cb45de8bf906e630ac1ac8311215633da396c3091ab63092336c35906120abc58f43a597f230ac1b98b310d6244dc5de83210cd902c6062883f074a056405846ab826606f2260c0b31e9510fe39680ab051e1aac4508bd311fe2b140da8b1b181e0d7c29f86950c2e1a7460087db0fc610a424785530f2a1da4693843f01661a3c5d59117180e05cc2608756914323fc56281b5180210a458d8c0f06be14fc34a86170d621adc34e8c0b0fb60b64603489d865a3b8a355cb1b16de08ec4508bd306ea227456283ab209e302c06886ab1801227658d889d16dd228658d8b6f213e2b1444ec2d518011cb6147872c912b08e488986f8911f1ac44374883a0ca1ab2396c2890e5921ee04480248e5b422c310872d015521ce059868e8e5b1ac4396486f8abe0e2c760472d98b2315c437906910f6445c439872d15e644dc5cb487b865a38e443d831116c121ee1888be5161a1a3c29f823b016643cc5f1487397922c0c88b834116a11cb61aa8fa50e723bb47348b410e5a2f92437d09f064e38e418b886f0cda2aaa437c86f0cdb0a7478b813506d21934336486f96062d4416a8bc28fff035c3ff48298e82203e18b8f2690030c5c7d24137800e2ed2097c12f026e00920f7c6211b5902ae05580a303dd048e29f8122899712d42654733896a200228fc3af0a3e2432376c54f0d973f3c7a78f2c8c7b1864171860da0661f8a2e5c371072d0b662a785ca815707bc16c80aa867b20c482542d985b21d3c4a242d98e9e25243a78f5f0166254c1ac853f0c2639a43f187690c1905be24c85f70c7902ae0f780ab05b225140b7833d0a86284430a904f20d60da451a8699062e09de32d82771dfa21fa19ec16f127a412c827806f069e24fc07483591cd21f8c3b487090c2614fc2a1859f0d961f04693833d1e3e28da365c5430b3e02cc3f4894102423f0c13b434f84ca0a5216cc1ef015605bc1a78a49141a097c50f904f05b2292a1a7c1ef015605bc3658a1104be288c1b88615069d1b2e0f780ab02de18840f7825f0d96282439f8a128d97413c07181ef04be070c1ac8e690fc61ef4309854303be124437686cb0e66289485a848f14420004253809d195d1cce39f8341062e28da0b7c95314ce05bc52946ab8a9e10a42478f3682df097c50d8a2d06e229bc315816f0f723bdc223d04f01a2401a121c243152102ae0f78447015625244a2893b0a7e21c43f1876911060dcc78f894106d23ffc059860d9a4e252a055c44703de02ac5248a1113fa18541b9834f9e3e28d41b48fff14c202cc29e86590d3e08ec1448a22815707bc22380ab0c42150c50688830a7e0b8c3f187691496123c6938c69016607041b48a310cb60d3c253808d075e29321a7c6671d5102ae22381ef110602ac4f885430a7e21c43f187bd0e121f843c190b5011a129c4118a031402196479781210fd2408c0598dcd13e902ae441834f01560a2450440ab86e614fc43887e70e821f8c3de8f270156122425387330c8902ae2a1853f10e21f8c3de87e10f0642d40468823051202ac5138a292046196425a8aa0869f183450682e30fc61ef41a7460d8a7e0dc41ac88710fc61f9c38487bd0e823e9439f88830a8627fc0da8a13152223b40b780b3049607041b48a36888f254c22381ee888314ec214848b0881111e22382891459111e533844712a5090e60d824289ab1aac35480d50bd23a3c3068682888f13542238a5314362914441837106ae0c441c9873906d21c1c5588ffe8c1b137c52a44d584ca1354223c447147913561c28557053a0c7c2a183692046))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40c44f4897b0cd62752013c32b06c204d4013829d1eee3edc32682170df1009e818813520ea02cc6488361004e17a41af869d0fc61c2412b82a904760a1c06745e9888a25da013d0310a9a0aa44db89db09363e1c14387a1004e1dd462a45b5a2fe19120a4cc0d02922f52196c32d06d20a742da824521ba43d4012458f8f0e2cfa2b1c4451625039619080e485a71a3c8189171221605f20cfc19f20950b2616982c888f714e429a8a7284270e04109882088f300b40fc43dd8c26349a1e7c3e91cfd062e2fc85fb03150e3e03b812e801f079c027800e8577166c0dd40eb89360aea007c0eb001e0a4c1b08953129a11143178ee91e920f7449e42198c6a366a075c0eb03b2003c84d8017149229341b4844514a503ae00780eb052624ea075d09b002e0da43b3400f801e075c07c8ac912d63ba47a483dd12a9003e0ed81d72136005c0078abc804f009c10c81e7009e0b6c148838f03ae0b6c1e790310d1e02cc23c849b0d1e3c5c29981350656153408181ab027a15943d087a30dc63bb415580ea88f32cbc1d28c28879f285c5648a6305aa29aa1c7c2db079e2b541c7847905222a1a23cc68f07ba2b9a1e7cac905b5009e10c81e7009e0f3c14984790862009c1b0868f0166032423d83a5112d11ee064898105aa278a23cc2930862009c34780b301920d844b583a511090f3e10c81e7079e40c414989db0ac621cc1d243cf879e0864149821903ce032403181d7127a11e44a943cf8432079c02783cf052603248188a810d1e0f7456c4091812221ea23ccf4907bb02cc1d243cf8432079c02782930192018c1b08545038202cc4b58955074b08ec3e8919e871f003c50142598fb61f8c3958709052e429412c4273802e40c484d4219809e08641c781db03b209cc501903106d22b8456a844515cd0e3e1398ac303ae293c8188369180a2fdc2228c0c84e70da422f827300c50a9e07c8a4e84e70a7c09a868f018202e40778751011222c2123c495157d086616d80c90529079e067804f151a07645a2898315922d245a68365088a2d4a088c49b1315039609a82730d1d033e067811101c9056e29c919f093a11e2088c29306c240c444d898a81e3262c1c7896c81cb0394067804f01e207648188a97152610f454a40f1930e0da422f8fd916ce2bb41cf8b6881cb0394149899481cb013c54e81d916e1033e0678a1d009e075c54640cf809e033c14986d2819f013c0728017019e03e40ec89f281cb426c027c0e501e2412c088804f023e2d147ef8b4f213e2d0c33a813d1696152c24a8b530a7215943d087751e5a2d32078c04f0222039485b8b45051a044402780e5216e2d141b2837d01e22bac7ef8b4f213e412c13d8b4306a22d4c33a811b054e18543fb800281cb013c07281e7143a056c027811101ca079c5648b4483cf005c03180f9144628b45148c67086a289a0adc00f1691033e50f800f16cd013e088804f048e033c0ad83cf051a413c068909f03ce0e945df8b9f04322c121d2c4950a9614e401083a515f50f3e82780d1213e0eac5d48b99174a2e8c2a483750c5617cc3bc8717100e02c457b415b819e073412340cf809e413c068815b0d96018c29c80cf146e1a9451a8c67074b18ac23d884082b7091c564804f02220e94774815a874b28c40078ba2848f091c072804f0abe0e2c3f6836b01e23c2c86b90fb10060f3c0dd83512082035406d42478abe0e2c072804f02223c2c825815302b60d9413d83510f220a9a0adcaf7175a00845d240e5809e25041d280ce809f03940278246825f0f747b69040809f0cb40ad838b209e01c482580df0b2a157c86b812f012206cc45f804e84f7413c2af838b208e09ec7729040848f42dc072c0e5051e05b4123452992a624f4010894a81cb157c1c5904f2096435c07283690b1e44847bb806302f1111e3bb876b1dd6159221fc39f14950e8e2a28f5307460702088c447022210fc2f48b4b039a02c42948b488bd3044421f81db143914a65a9839f15d510fe1c68561111e044429480cf146a10fc36545298abe0444223838d0ac21bbc2a2904b0d6214a408a8f8920b617a406a90cd0c6514a61c685610d6214a230fc3110c3d14a61c689ab0d920cc40ed88331479079e1d58bbb178202c424d8549178a19cc57e40b183ce045c3f6812d0a5202c2365cbbf001e28f221fc73f146d0d9e06a882d219d0446223811f002e018c1c5838d0ac21ac47c4905b0bd2044400b8063048d04461b38110848f413c06f855f0716435c219859b0abe0e2c86b904b211e1ea482783692296091c2e4415b8f860c840ad8391087d02ee25180e3107e02ec3f746a58a921a9228ac31f0a29047e78b868f018202e408f4447888e260c223855f0716076c851893e888f111c4d382ad133e0eac16d84470a96427c8258997027a19d436589a08c3f19d477a4447a16e111a2ead0f91fe5111e1b884470a72076c4a5894d0cb210f460b89490622163c0a78943002a1b72223c1db12a50e960a78920871f0e7c4c642f3892a278a022d031008a1a3a15dc47910e10abe3139006855b076c4a0424785e6091c1a840d386b60de406942ab86f21b62126c29906b61ce4126871b05750a8e51987292245093634a87370e721cac776824c849702440d1861e83bf0a4c12581df17560e9460781cd14a2301c2b8830b21d6) (ReplayFast.packedGroup 6 0xde4290825286870d944ac843d12d6146c222836312c204847be41ed83da0d0a21ec15b12d50fee0ad89a68743379472b8f711b010d0646481aa85c7197c613417d85260002078c11502f90006171800101e22c4c06d8a7d162e15340138af70936240c58e42e3800203c4013856105c60d0430c866710560e821a0c2e3000203c401385611746196c31086b10c2a199c76d42a38cbe0c3415142e3804e03c40008bfb0ac2188435886170cce20ac76d42738cbe44ba07ec429180500de16a8bfe8003076400080db01e22a045458563150900060ec803701fa000406d802712b20c5c4b5834112ae0b8c139858d12b50b8e0b1895b04e70dbc89b40b582c63c3201bc1d901fa000406d8273006e0b8c3f0871d013210f41fd865b016a023428288bd035a204455a40b5816a2b6a1fdc0270cce03f401b861901e20fea21ec02701b6000407e8273006e0b8c3f387410c320d5c07881630cce0fec24a8ab487f7158432c83a18c421ac476d403781b609cc07e80f1004e15845728667006d09ce07e80db004e2ab4553843d154903f607880db004e07644b0828901f906de1d0849482530dc454e40fd90f2454c551839715b100060ec802701b603c426780fd01e2036c8a982730936009c06d80f10002199c2a485610ce62b9401bc65f0c421ac430b8eda8003199c2a4915302fe2ab4553869507f6196433984b50fb61f8424b8783011a132c47b84c7013600dc0db8c3702521b6c00044cf95462b4c56a854915b2221c481449586de45f21fdc2e31d8e1eac55140f181e2036c1fd897303b22552223c2b108ed0fee22380f107f626f44e2919f092a15343f287771f0e26fa1fdc0db07f5111e06d81d907f703c44b5919f0fca1ddc29c82558ede21342b240f1a26a1bbc09680c708be0d2406d844701e22c5c4218b1d004e2bdc23b87e50eee1aac32280e1162a125436c40f1851217e4223916301b6210c377812d024244d40638545004e1b2c12a80f107f61b4c33084770fc21e0c36c84cf075a4634233842d0856009430e808900e616e420f862e8db3111c07880db1086240a369c6d317490fee24484a3011a240c1fd46cb851217e422380db1086117c1a486ef025a44d406388b90c8a023424483fb04aa240c078c0f116d509568b18c0304aa2dc22fcc44701b6210c22f83490dde04b489a80c7004e2a7c53e8ac1158e2afc23b87e50eee1aac32280e100422a3a223c1d901b6009c2238a7b15062a2c542854b092a240a223c0db03b2117c1a483530dde04b40909135018e009c2fc80d101c2111c8cf86cb0db2198418b82b08db32a94369c02103cd1aae2448f86888f076456f8a9d0a9612541b8862b100e111c38a45f981b6076401388b90c8a023424482890bf2467c3f287770d561b2e56d8021152d17e656f8ae5153a152c2fc8f868d573e1c28d854b06c62a92322cdd110f6042a317c49d092a2fa22fcc7a70f7a1b0a12ac379091a1c2c12a448d8a962be2123c843048e15921fdc027175a056c57b439f9b6a1cda13dc3fb0e4d036e13d83ab02b20b6c2a485610bf2452406d89e9109e06e213dc15901b6009c4d04159a096054c827883f02660e2c2af90d701de41d40ac8561111d03c658b802117f9036e2b085f9213e0eac1cf827b091a0b6c825813d209e03441c5855f004e4284078836520ea0d4406d811b098912362b0839f2096054c827883f02660e2c2af90d701de41d444740f18a92013c29a848d01e218bc24189e3227626ba317c9db227626b2078c0f113290e7e2b085f9004e23fc3338561073e197c31084ad109e18a66488ea88bf3412c0a9838b0abe435c1d581cd0a8a1fac3e280cb0a623d1c70090a8873f009c4b7899f133a0e7c4d345e98aca18a4704415988ca24a407385250a5a05640a980ef076a1aac012458d8d02163215bc65f056d163619384fc8a6f3bdc403448d8a9226ec24189bc81db03b42b24483891a10a42b287a11eaa1dd424190b91f910d8624a899e856f0c3489140cf861a1b7a013c0270a6a14dc0678361056e005c4a681d712c90d8607c8a60856f033c1548361001d033e8558027819e0adc013858d01f2018c49e83d50d4a229c4a4458d8552003c84d83618abe1632013c2b7002e018c07c802706c227c450189fd093615243398a0686c30adc15488ff001d0ade15b8361055216d647f804e8ac710f454142b786c21a3c07290310c4202cc1b480cf004e10fc2b18abd15b20adc5598ad3056a0c4430a887e8ac7158435880b30ac60b8c30c87e509361cd22b1c5630c2e041c756456389362b6225bcac315aa03ac573443f887e2a2a139ca5d109a09ca1b0c0cf0ac240c43588621109e12b46488eac84e715943d18eed104d033e15485b5055209cc067434b892a25e2067c13520ea02cc818834b06c2009c1548287019e0e9421fca85088a2a021a5c2a904e60a4c013896a84e70a1c02740278386075c0ec8027069628345298273087e29221a5c1c30a9a0764013834b04e612dc58b866b17e912de0ec8027038609cc2a6834b06d2158c43b835f211a15921a5c02703b227140728bd503b2070c1398bfb138a30241a58c551e9a1e9425b8c02869709cc5fd8c090d1e02cc606839d1806141425b808d06961e8a013c2a9004e16d6143800e804f0a4c01342578b6a3e1a013c54d004e)) (q (ReplayFast.packedGroup 6 0x15143968b82818b031401040d980021d0c23b853f18490316000835d1386279c25a84770fc60d8c384812120ea3d4c0598545051a422c548897e8043265401080c912d60e340628f5f052903161aa8725136e0e1412b873b0d7e0e344f486b30cde031414a40c9800227ba010c0211389013e00089c2804f000460040218002028c4f7400f8c2a0ed2000c021001e1584000802701b2013c86388ff0bfe0a84064815e81b3000406c801702f903660008027001e032416d8ee901b227144df89bb109e10d206cc54903b22584075896a8003008400085b50002036401080f903b2076c4fa40f980020364010800f153e075c51840018042091c07c8001055a0084007899881f3413c068904b027a00840278ee901921ff407c82db0d4a044451a8a37090628e2123c021001e26640ec8958842b26dc42489ac82bf1ac485486311f11056625e911a82ab0d246e841298cea3cb48bd82b681db046409d40cf8cde0c12062c32702aa02f40af876c80430314010800f0ac20e6c33790a9018a27243f28777004214e40eb81db001e091a062c02103b605fc154800f0ac20a1482583190cce20ac358905b05ee38f2031c37302510086007802104a614e41ae80cf1dd2031403182db0a92196c34d87e50eee08542b240cf801e036401080c904a60b6c154835d01da07647748159019e297484f89b1135a0b144d740ed9dd2036406482db0a9214e4415869b0fca1ddc07642538042094c00780d9138a036406482db0a9207644b5904b213e3ba409e89b7108e457413d40218002094c153817d00421bbc32d89c9062e048405f4021854e0a240008253001e283450f802114950a9e00082530a72003c2b0909b054e42a433788a8854f003c000894484a7003c2b082530abe412c4a9846502fa0a9c2a286b114ee416c7c4904509de2952007c287001d09568278545057e412a007c3cd01f22b2400741598a720562007c00f0abe0f341bf848701f1003e12a83cd02fe003c3164255879a111429c89c90fca1ddc0eb8254888b0f340eb896a879b0a341e643d582420d2a1e6c001079a24fc0008528879b2b240be43b59dd225ca1cbc70d09090a9e2da817d01b20a9c2af8ee908ca1bbc090841b07690a9e0be80d90abe2b24774846514a6413c50d847b14de28b4068848d06e214dc3d0428583ae076c563425394a60764503417d852603160be854d01b203e40ec8a49018a0a14506866b14a5031606c80f902fa076452482a7001e287c51880c5141a0b5452540c581b2294c06c80c506d606ec52682418242106a0bec2930512036403180f904820f3406c806301f2413c82586a502fa034409e839701b203e40be825306ba15847558fd484a7018c07c86a50222094c53b43cd93fa280c4fc854901d6281a1daca2714d2008450a439781f229844818a6684a729bc2418a728483003c02789f483cf16547ce41b98d420f320acc5490371036606c828d000103661da815904a60e5c2a68001018a3f6414481170a660dac0dd81e702420f5424d8241115a126c2a68c03181203643ff424189362dc41208b6a87ab15342b08bfb17ea198420d83d517ee2f9c28283fb8d621ec21cbc3b502b200041b582530ebd079e5d18a9f175a2e9c0f38ba50c2615340da849b08521ffc3b887651dda22444e6425382b20ed400080c51fb20a241b581bb08ae076409081170a660e5c22285610d62126c2e58adf15ca152c1fd82530d6e12da222ca97088a2a721fdc49b07f6152c56f824115b50fee24d856501d61eb41fd8ab8872f2b6443c839688af07645518aad03ce1cfc552443f86b233fa13dc67504f61e7a1fdc74105610f5624e8902876b3ba400040eb8a7e03aa153c063054d0e9629d88a087470c6440943618a9e22da1a5c53d09950cbe29e8d6e81a7004c06942b186aa125212bc3551001054629e8150842b0f54055417d98ce02aa0adc3650745044642e80aa801f0aa400740f982fe03e2041c3e50105036e22b821481a7006c1da40bf86aa0ac2015c3c510950006015800102fa25ea000c17d0002153401580bf13020d2c48140bf805605f4013896e8003036c0158955000200ac06d8365159210fa015c17d01b600ac4b281b5004e2684000866713d23f0c30a832f050e263c1d280d3016638d47a48620805702fc12b815b004e00040be83fb0a9a044428286150cc2199c1b28ebf0c42156c2a28f49037e115409084b30055095e013817d07f6153405f90e90fca1ddc1b08f8682230d9416d82570836240c0908f5320ea151405983a5050e044212bc53521d211143f0899d0f06151432384ca817f009c333815b02fa00047e182570a0a02fc21ec62105e7324475f40bf86ca151489a8f49037e02fc09680250ea21b4212bc17d004e3f0c4d3866707f61534000815b05b60a8c4db832505e6188464889db1c6a3afc24d8f8704ae3aa412987a10d12105c090877521763cb2179c2db06ca15140df812105e6094a1fdc0db000205f41fd8365088a25847a4828701660e944ab43fb82fa036c4b543438c2a2b62120c2411205094e29a85490bd1056e06d808d004e199c0be800101b615841a1854d07f63f0c0ad84b10c42228c314415b86ca15140df81211e9202cc1ad854d036a14d424e815b0bee15943d087a30f4a0a1c38386110d7e265447388130476) (ReplayFast.packedGroup 6 0x1af4119815682470c5c104409f8236008416d85430246027c01240f981f22a9c32c8aac804b008416d811b0a0600942aa85430cce3b640388fc3087a1af4079838902ae10045dc9015236232fa07cc65b10c1009601082db0236140c0aa913501f200940b081b10462008416d811b0a0605542aa86bd02af199c7e185f71d7102d628180b4824f049c436415580420b6c038811b0a06199c3108fc305e5049e32a87b51f9a3aea091c4ab1db1046e01082db02360c1c03883ab024500962a280cb004a05540e0411b8d62046c093414782c6214209bc8c3026e3a5c1f78e56826f0fcc8b641278002199c88f41238002013c4d2897f12d227bc1b9865b1fa5046e00089a5062e270a07cc12d02ae06b2038c28d00e103d600089a513de0d8c4f34095800226944f789b5065e279a047c001134a03e44f74071811e08fc038802105b615542a1850304ea3ba476c836b00420b6c0b080150712025427c40d996ea2d1c5ab832f16f5025634083d30955023e038802105b6150c1b581bf024209d400a80131db21fb477484ab07a6023c3408307012a216409183551f862c7c38d8eed1fc2085204ac999138a26fc19789a880e301c43fe836b010a00044f089ef134a008416d85f112d2270c2ad83890d6203d425686a913b2194408d848f1f6a36640e28d1880e3000433381731dd2008416d817f134a20944c989c313ce27644f7835501b20c5c29e86950fb61b8c4f08429075625a407981b501ae154c1558d070f2a0c9c25c89b50eae099c0a38127047a04dc68f81a918b901161aa865f036d00860228287004101160228f25019200841968070808b0114051809482bf02a487441239ebe02cc4d3899d0c26048a04ac15f012a3ba480980451dd2155c3fa815f134e25bc4cf899b0c2a22ac3dd8eed056a268204ac1d7012a057c4cc83a9134e26744cd88491dde42d20ebc0450042082c0af825703ad02560af8999012a0972091c9a7133e26740918848812b0114283802109a21e742d0812f026602543f481b3008e08c4210425d82be095e4d3899f12b226744d083590852091a0ebcbad03ae2e8a129cbfb1812300c5f883c5075e39020e3cb1d0c2e2fea0afc15f014601120afc045038e094c12b815f04ba00844b289b10ffa0dbc89b897a84bb150c30f841b1f9e04843f187e9037e1c24059836b1b9a25c20afc15f06e6196c18b89b114663f4c391897b1dda3ba488a89d482bf0dcc0af4257838e094c4df835d056a1f8435f82b71351094e4e2825313d200844db896b056e0dbc3fe87d510522602129c9e9054626da126c2770d31091e2a881b50d2a1cca0e3c04505d2091c1268253038e255418b82558cb6090634c8615017f21fc77e80be838f094c0228247049a0dcc0e3817b0cde44dc4bd853d1151071e0228247049a094c794855106aa008418b824106920d1c1b981c70dc61eba120c543037e09044bd4253808a091c12682e912d6260418b83731e4e1cec35f825302f619bc1314253808a091c12682e912d60dcc4c083171e4e1cdc37185510042094c1a38349038f0e04106832705f60bf409e86a10e1e071a129c04505d225ac1b983171e4e1cec35f87390e360d542ab80210702150c0df8fc313d2048415e86b3052e19bc1a88f7f064e09e2126c02107020ba44e2895d12e61a642a887db0eea0834193824d068e0bf417d866f027a3cb44df424d8a8606fc12089be848f0a040104045800226940108287008908261ae8393182e14641264045809e0324010865b008a03d600087eb12d20dcc89b8ee912fd011600086b113b2184c4f084ad091e03d2010c045014600820edc0a91f9d075e29f8f250a860dac0df882b174e048479787830c261f8434b4021808a3c9401089a713320d6414a80451e4a00844d3854306d63ba40df899d1f862684090853f0d3602a67d8834a80e300044e181d713cd011601080a9213e412c827807104120d9412a8111026a1a3c19586f3205a3fcc02281db21790826054904f20960824818868f0de61752104c00101520824010909f173a445c5d586751dea2f1a104c001004202a42af838b21462f220edcef3221240aa054c0a9035d07660008c34835f00044f3417d8002301a054c02109a205f40548111026a03240eb82d3009e06bc1958509013e06aa054c17d004204441b481351eee0c847db90310d1e07f4054417d804203240be81d7051a013a0ebc0010c3e26d20bec36b022204d43478395064209747db411180022692062cf1b03a20d14835402189a200840888001018a264a07cc47713cd0316062817d06e203e20bec0c50042000484f89c3136a19d412a830d01b208244f34111a096054c1c5904f0a86156482e80af0a62380426284bc818b0314064802105d2412c4db813d073e0ac2062c0210192168c4e24021822203144ab83710042057c4b24111818a0dcc08885570a8600841ae817d0a0e1fd47fe848902be263c4ee883b13a905f61b9865b062e057c4e585f70d261afc4c7873b04ad057e18b8d5a8223000406280211fe203e600083171ab6279a075c6150c262c4a062c0c501d6028c4c340eb818a028c0628021137e14f42a1874308361f8c09087090fd206fc059836b12e608ec3e040c58002008434a80c516de2a6c0da8551172212d423b853d08361f6c3ca81211ea6))) (q (q (ReplayFast.packedGroup 6 0x45a0425780022a22129c001166d093e0008b30847f000458d423d80022cea114c0011865089600089e0843f00044a8421980022dba10ac00115d1084e0008c1c83e7000460841f18002273a0e4c001176d071e0008b78830b0004593416f9a0607146bb4155a29a3c220a4c41f0ae61082074c0e90391048e0ea8958812714342be405b801a2712015c5431e2e0092006c001181e05245b8825f158e0e24091802b181a140c5298c09001a2fc43a78093094a15cc5fd85db0c42071c35b805b075e2f54275813f1b0905260068bf102921ef43618c028293300c00086e5181e048c0158c0d0a06294c0068bf102922b1c155813f17aa1adc2b980928293000460781230056303482584eb20b615cc0c2402b800200345f88c0f02922b1c12f8b7102aa2fec601862b066e1dcc3ae802b075e30220aac001181e052456384a504be2dc42ac800d17e217dc1c5870318060f14249862b1ce639dc7c98bb90b12461a0a4c001001a2fc46078149180605545fd84a5012505560008c0f181200345f885f702aa3c945d64149829200040918c0f0ae600340498bf08293000452981410aa200345f88c0f18060f140a4878f0f261b0437482ab16e207c419b855710122fea0a4c001181e136c337867502f62f52091c001180600345f8849303e62b1c0918c0d078a303c0a48a53028205bc25282130e9e18840e38e80842701e4810885f0bd617946ce82191b3d05be73880791b21052600081f3158e048c6068c030a9e00345f883c5181e155c5208bfb02de084c19b87731e9a052426d4213980618ac1448b7082df00046078557180619bc0b786270c563dfc5b8416f8002303c2ab8a4117f6300c0068bf10246303419b8f550f7205bc14781c6829304f445e814883e70004607855914822fec6048123181a0034601842904be2dc45f8862b066e1dc43b283a50e9e071a0f8c001181e189c16341958cce396a091c001181e15543a78a41001a00045fd8bf1181e30242ed83af042903f633e90be801b0004607800d0a02048a03ac5010aaa1fea006c001001a04840ca8a53181a07c46078c0903e62b1c1098bfb0a76050425a84a70a861d3c03a81c70c420eb42e384c90f0a1da410f8369038203f416b421f905612a46d4400d800206545298c0f1812084c253800d0e9e01d40eb81c70c423fa45d6882b024a358a109c6ef0002303c0f981f1032a129c03a80c7029e005c20888171f1a042a0f9c001181e129c0c240bb81be0e3c45a81650b2e12f404580bb076e14c4303818a83e300040918c0e832b000460785070247150c091409380023024607874f163a00341ef819517f60eec1d78092832b00041ef8c0f0e9e00342a180c7002e300c2498195101627dc233842b074e20ac2fb8ea2832b00040638c0f0e9e2c740c28ac70aa6150c235842705122dc41bc823b1119024e24c86170c42393a03ac001181e150c7fe8001181e27142a18823181a141c5298093013a01d2049c001181206145638551181e06d40eb86ef175a20ac3338bfb024a354c61c81951a8d01d60008c0f138a150c41185070126205c00b807500022fec607874f038e1884625848f180501d60008c0f0a86005c5fd80fd181214ec1b48507001a00547888823181a12d40c28ac714a605042a8874f036a1cbc2ce878b17aa3cb426b81f10cde0f0c03a8385083e08c47bd41f1800212d46078f2d04b619bc5ea855704260e147bb8f8b0d59024e0008121030a2b1c6068a53028230242a88c0f138a06d42a184911ff22eb44158667063236546c38c3b1af6024c0638bfb032b14ec178409398de365466c822903e500360008185158e303c2a1800b001a00240ca8c0d03e22fc44e280ef0126167c3f48bad009601240998a530046050441586670632365466c8d871af631bc0f9cd6b08723fec10f8d7083e3271400081f107be0654004800d181e03bc3f481330a1907c600083df032a3034004800d181e150c4e280ef0aee3dac3f4852d0096119c12941958002303c2a185550aee000460781950272075a0cac001181e30242808bf10a06294c5d6882b0cce04940ca81f30002303c0f88bf10012012c01e81871966326c1f683e1198e3dbc65341f39a5a3654025803d1b0e0fbc6374195801606140ca803d0086271408582891f39065600081f1181d06160008c0f030a06540f8c7e9018227120cac001181e150c0c2800b0012167c80285590242012c01e81330086199c7af8fff163a0d141a981d1027a07c46048c0d14a62eb4601850d10560c64097841f032a08c47104195863212d42a785f507461f243e587d30eea1c6c30886e109ae0b048968481032a0f2c0f9853b112621d4672822519b907c60008c0f1356208c27483310d9220ac5f88e0d03e238820c2c001181e08f40c28c0d071640042f680af02e90616000823d181e40142ac854309a20e2c80081d10bda20c40cd8ff5030a053c836423d8002300c60785590a861fa40eb81bf0ec22eb41a2900317aa0744053813d050630342a78129181100ae249802a824700040918c0e842b071c3108e5884170e2402d42098a9e12d41e284d683af150c81141b796fa097c56841578a82093a0aac3c50a760ebc24582730eb60fd2091c4a71ff9009601082db0756009204fc36f0245009601082db0236140c0128555013e) (ReplayFast.packedGroup 6 0x55e09480d50292024406cc55904be0e2c4d5904f01be0a2c82581670e06435c2a1816d01de1b2419881bd0242012c01e80d90d9a2ee42fe88c50b1216e47e281748293129c0a48543104505262ac838b21ae412c048825f14520e3c5ca831b1dea3f3c32c866f0fc2416c04e87830d7e1a4c2fa81490a8612441d68481169d0356048825f01aa28945c6857106521b3c5a540d58a9e04a4048825f0ab20e2c827904b21ae037c09e81b701aa189c820866f02ae02ac796878b0c221bb45c285430b3e14ec26c8b5282af412c2ac838b21ae413c268825f0a8202ee0ab80bb04e1035609481b7209604f482780d10ab20e2c86b854f09a2024412f8209050e03542a08157017702ec8cb86ee81ab03442a780ab01aa17cc5c282990ae21b3c5a440d5827a153c3b98f4d1e5a19bc82080d5105a15642a182f520090a1e82780d10122097c1388286841308243868360850f2dec0f38b7284e314340ab41e78be63d9c42441b7a09604f482780d10a9e097c24484a7036e10a43a283c503ce189c2f987711dda21245bd41e7a08219bc3768b7a836f12942538489209604f482780d109a2097c2ac8b73036e08243a2878f084e1b041b086270a8620643cb90408253150c0948559070607440b289ab04be2db45b488b5097a400406f80910a62085c5b3842f105a181c7c4800d03ce15cc1644217870640042ac81d11356097c252815701761432094d04b001a097c09489c716ce184c7c4905b208a162430282170afa129c5b283b91149085e275910682530034094825f0ab20e2c5b490d703ce15bc24841e784be196429e815716ce184c24786970ea61f843f184a70f061da440f412984be2d545a2800d0122097c1858a1e812302442a1903e8123097c10b8b7504e2085c8258153209e037c048825f03ce04f41d5866305d20a1c5bd8b63171a129c28388350a9e04a4025889d16a50a1e12f886f0d5e09c410b83ab05d215641a184a70fea0a1c14c434396ca187c5ab4287865210c414382c886530ca45b442c98c2614f434a84b505921f6c23743298c3e2d6a164c54f091e10a4624879484e3085c8258153209e037c04883ab0cc60ba412f855917122e545bb84a70fea141c7f6883517022e3c5b683ad091e09c210bc3ab05d2097c10b82c9036e15042528acf05860ca45b68b5f172a0dbc1cc4329878a2da45ad861f171906de12f81c3036e0f145c042c9842e412c09e904f01a20eac12f81c30592271c7c481b717022dfc31384930a9e0e5c10442c9842e413c12f80df2096079c1d5838f05d21abc164849316d22d6c5c48b8d0c3e2e1a164c2e904be0b245b68b8116be12940ab831103423842164c2e904be44d414ccb59170a2d9c30f8b7e842f097c10b8b93042e1264218904b04be0eac1c782e90ab2184c437828705320b0e5c783c5170d0a6673a85731d010a1e1c5885f20ca4104772905f0c35085e12f83ab209e0344825813d0932085c30983af05d221bc357827116da2da432c84b508520d42138c6130a7621243f1876918d22d6c30f8b88842f2e548598b8c8323359436287c882f30a1c14980a305e505ae2c390fe82b7043c10b8fb6818320dc1a18a80815b0324056821f00e20974088835d0d2a0c1414c809505060ddc0da86990fb60a1c395823b05e502b61828111061606ba04ac0c10b4602540b681de812b0304146815b0c42168c1978fdf015615741be90d71ad226ac18280c9035e0c4c32c830b012a044483a8329205a0d9204ac121012a05ac2cd8e35015a0b220b9c1910d2d05ae2cd80ad058503061be801105b60084060816b2096414c87b416b8182004416d8021209e412c0378271073e05e2060d04b209e004416d802102ca05ac3d980ab0b46030483a80bd205a05ca1b2c8c70326063c63141738a16318418e81730cce32fc0c68d58818305ac00882db004205943d980ab0b460d9419180c10746166a060c50b1fea05cc333803d01810a460648613057d039e66681931c69030665f81931c5500461c8904f00220a4407380c1017220fc28e839e80230df41b281bb0382149487181d101be0044099908e8723168c1b28391074a06ec0e0852521c6037c2cd81de874b030405c8510873f0df41b2857f06fa0d9429286f71ea509ee3ed8ef7112909d6139827b062e09d408d832d802e02aa08dc273043e0c1c196821b02350cb602783110609086e14e8021026a0da416d8fb70c9a058c180821b035509ce0bf832d06360c64139839f0d621adc1d280270796027428783b687970a2410c862b0326334a1dbcec50c560ed61448218874b1ac435b800d02fe142c0be86591d920a3c1b4823f1eee185430585c11d850e8e056903c873f0c6c027424b88e60b120cec19d04950e6e000839586b233da1bfc109032d0d8e209804120f10d4629d8854866f155c404400180023fc20efc00103bd02ae00080aa82e700040b9432f8002422a196c00121950c360009082860b00044da42f38002264a178c00115e50b5e0008a9a85a700045cb42c58002127a160c00118550afe00089d8857b00045b042b780022f62158c00118490ab60008ae2854f00045c842a380022b5a150c001156d0a160008ac4850700044b4427b8002294213bc00117dd09d60008a3a84e700045d54267800229e2131c00114b50976000897e84b7)) (q (ReplayFast.packedGroup 6 0xfbc008425f87da004212ec3eb002109661f4801084830f9c008423987ca004211bc3e3002108a61f08010844b0f24008421f878e0042109c3f30021072604a81c88413084c104405387d2014a10dc40f0e8d080629f83dc83fb041c8d541fb86d20aea074c0e91271017602e825e8117022c07141f189de193a0f3c5bd06c5024604880e281fb156c07e41cd8a861fa401e8f1083673ba405541af8c2a33da0d6c6e70555026e253809b00fe04cc1e088ba833b128c250802482e331f40c98de082d314f4334415b85aa08a20abc31b1375051e0d98c61015504fe0d6821a826f17dc008401b8036005407b4135826e109400841258932004208dc43b215904461e2801081eb423c7cb40c98c4619e2061c423039a0042047c18519be10dc6704085883e055c0084071a2ce0042027c3af002100960388025033a0094027831f00e1013e0428585004a0da4038804f1f6e0e140fd80c3011e056a061c1fd0049023e012807106d2021413e8294809f032401281af024201c4042804f0a7a19647e787e10f063cbc16d85150b090216038802506d206bc7bb8239019214f432c808505b60a3412e90550c2a1a7c3f080b30f060f5483a4085812a0a0c0128071063a0a741b48f770d6e1a04329823704f20324313817102d20bcc87a84ff06f206bc12e827b21d101c60d780c900e2013c182853d0c3e19647e782db0fc21f8c3c18769011e030c042821e8187009409a90310d1e0afc059851f0022141444e408f80e2013c0648fcf0fc61da4182861f05b6156c0128085043e0a7c09a8f1720621a3c29382bf0166186412e80bd09ee1414008844104490216038804f0192046c1ac817f1aca144c2c24071835e0254141830500e2087c09f837701920644337867505b6030c31381b50d2a05e4146825d06be43a411d87db0e563bdc1754071860a02541418377036a032434a802506d20a341958135206206bc12e81790d1e0a441af90e9047602cc12c4025804a1ce4776808e804b01c40278111004a087c18a8355010a3e94179408580e206bc07a836b009e0444012821f062a021414b9119019103d6064825d0222196c038804f0222009410f83151fa60cec88c81ae815b02cc121407181ea0b6c0d78095050602b408886530d02032404786270fb63bdc092821f00e20c940a3825d02f208041bc913e824b0dec18c911906460bfc0bc40f5822206bc01084b5043e049407a41c985260a0a008c1f10021023634c865b0f990046008827101190046008808d0392079c08f899b0cb62742008c1c9011a413c0f38011067a047c78e899b13a209044ba4011811a00440f38287871a00aa13bc4df0a1909c600889b884df149c29542699ed6004c00a8fb8843734a40554191862619640c8868c83e3025404641e7811a00440f8406fa09601bc827419d8642086a044c089033907368ad81e7039a3282131c0e30429097e2ec83b28497060469f4213831a061c697420998ca060463841f38cce3f0c71040e3a09e038c06f81df06d203ec15d41839b4e33240c18d60839b0f9c65c405380a611cc7d681cc83cf0fcc1e741cd87d2092a0e4c0110119071e2938406836f0e141344195894a20120abc15705f218943f841859c16387421c8ce282db2dac1bc8ac082cf123c3ec415785f2055c1f783e11945055e64b83e91c85054e3388d3102b90526792832c825712ec09d41298d5e1ada08fc3691ffe075c82786652095045e19f833509c209ba077c16b1b95036602c807c81ab02ec08f81de8177073482780df0756097c2ac85432096054c827838b01760d9c82040bb9dca3804095401180221d3c008809501762fa406a83ab17da153c04882e917960dd4315904f01a22c4480387150ed617cc0e68be681ab004406a82710176025406a8bf1148e26ac5e58beb0616005c5d040d58022025405d8bf101222fa43158be7091e0ce43a78b1081770354008809106e2413c06885590716435c825809501b2150c3a784911e662e6c7d287371dee045c0a980bb01de1fa208bca57100e283a06cc0d500220ba44d5827101550356008817f01aa26ac28688c520090356008809106e2413c06880d517ae18ac5ed831b06b23e9439b8ef7200e1d3c58440d58022463c008809106e2413c06885590716435c3f987370e723bdc77685430e9e124406a880716520ad459140d59642305434c8bb08023004447f81c6816318541af836f01a900461098011056e0dd404a82770162061411d86150cda072408f801704c620e40f940b18426025413b835900220adc1ba81171dd202c429981f304c6184c06ac30f19ed004621982130392196c4d580110a120fea05dc6630ab2150c1768133107e218a048c0950117035412f809101162daa048c0d5012204a2045c0d504be2e4c06a80d904be2e3c18d8b8701762dfc214848f0a9e413c06f80d120960e3c29f88490c26055c0f387db0fc21f8c5ae86271eaa1afc3b48165208211fc634866f05860eb43488b750bea129c045841e8177036412f904b209e15641c590d70122150425280ba81b30354048825f135604a40a48b5d1726055c5bf8541094a208c06c415786b20dbc187853f19fd052612f80d516d504a612f8a2681ab035409480910292055c12f8b7704e22e041d785590716435c2868b950cb2150c24885db0329) (ReplayFast.packedGroup 6 0x150c2ab80990ae6039c04240d39d4209c4662408984be004465740198156006404481a703520004283801d02921fa408386670462230406980f101f23aa47678213199903c60698089015600042838019034e1fa411888c101f6068409b8d2081a7022405580010a0e140c00c81a7029206a43f481070bb603542a181bf06a60c1c00e828f037203041d4836f07261cdc3908a330b1e1e1c30b8c2881130064183800101560074147808901361224253810702021fa47ff81990d6a18841a9823102c206e407580c106de0e4c39e87bd049e18d40a540bb9a620b44356409b9fd60002041c1371d6d006600080ab0132034c00c84a70a0e3b8c0d880bb083a030c2de809a8033034c05580990032020c05d40dfa0be07240ff40d58cce0a3c310829301d620ac0ba40bb803a06c40a3807701e1020e04181530001020e08d8000808b41dc7c9403f99a23a4411c8e6a8033000402282890a86006408385670ae63ffc1a284d4803300040a4801d0156034c04c804501be0a4c1478085045a088c0e482cb02aa00640cd81d9000a01f405d80d501f200fc0da82b31aea31046428e111c0a020c6ef4019810a055414782cb0526076400281dd003206e407583a905720c2471041d9810a0b2c048882b024a059c0ec83a90c2a0b8a0ecc0030d0e0762022c001015602640a38121036204f4144801d051e09a407580c1029240441d48667008909a614786210266051a0dcc64117be185458540d381560a2404c82690002140c0d880d3028d058665d8e5900223ada099c6b5042d034e0b080010a06155404c828f0a8601fc09982ed1ffe180c25381010c420eec3a8834501a614bc0dc86ad09e6085a134c0010a06051c09081b102c204f400e828f073a0bb47ff8667075203ac0608353008b0114133c2670c2a184c0b3426786e60c5c1c98e2b0e6e197c37182ab172501161318c2f008a2f82131c6150c262caa10bccbb1cb208e474041fb84e239620eccc8b04e2382a0c5c12d0fd106160758ece82eb399c66682711d51046e2b4856f01cf40842c9859104d1037e1dd86b5068103562d885b71c9d01f600291790072324a01fc03f03f21bc437a8f03205e01f46358c7b193e1edc64240bb989e36546598e79189a37c40418e508123024472382591935024613881d881171fdc0b586831105007600088c5003a412c45f808b01aa1c0c82780df071601bc2ac900503f61fa4254850d010a13ac0ba8bb90d5a18248c3408f855e1ab2045c8c50002413c06f80d1117e412c00e806f01ce23fc0488559051e150c8028fff03f602ec3f4882306a612a4090812f232e021445a82170462062c3eb80ab0c422954045831b030a046c047408b815218ac1b8828f0636022c7938c451886045c75340a99842307c0548c2284b709e40928bf281cf00042ac88ff0526150c4629005023e00741c5904b117e02ec333882b0fd212a4073882309d213ac04286ad20ee206a073d04b003a0004037828f025e465c04282170462188407580e7015503ae149828f01d5095e75e82131d3d095672f8e9f04e2330a097c38f0c9604ba129ccb7047239f2127c1370c8508fe7008a54847b09e44a542199a16343c11b8d1a842b05548b941e399ce08dc674402180420b6a0efc573199107767298e7b047232d20eccca7045232ca0e4d05f1e7d07060f185d900ba180437d83d70cae41320ddc26f234d06be3bd827c835b002483c417d871a00ac05581d512c1059e4bb816705122bba0bcc4a70a0e3d720b3c24f06e2022c0a48afb16660c5c6ad8b2c8117022c18d81670fce07741a6408b871a022a0b3cb3303ba059a045c08b03aa2a020b3c2b51659056e0d6847481cb35dc70984d31c59038e2a7919a817f150c010860305b502b64b28027855a02b45428027154e02fc313844915820c5c12a8ae4817f02b45428027154e0ab407186af15ca03e456086150d320c5c05f40e3855a155c0138aa7015a2a141ad880915b62b4c0b38ae4815b1d3c1564027804e0a4c5604027802e2b941568ad30c260a3c542854306d2009c1448a96804f05240e0831b01590006071802702b600040ef821503aa0394133415b8002077c072802702fa076414780e3065e14f41c6827505120e6a013c28f05160764071802705820854006815b02f1009e11e80e3004e07241424027851e0764197817d0a7a0d7c34e87db1dee11d4149802680030a4c00081af01c60a120d7c00104c607640ef828f035e038c151825705420c3c14480ab05ae21cc31e41af851e0764000826302fa14f413180e301820c341ca4001851e077c0be81d9052608fc00081af0376056c16041bb86ae0cbc29e8283051906be310832f00b614f41af869d0fc61c2454880b30d1e02ac1398369076206ec09886590d623b6c76187bf1c71000611f81c3052605f414482d30432000415e853d06be0c440d7423f851e08fc14482f0847f0a4c147825b047e0764127873f04a50a36306869c815302a415a428b852608fa11ec1790769076600b81de82fb077c00b82930512077c14780e303b208f4153817d055a0ac431e828383aa02cc34780aa838f196402d41a39c9a0b2c72741058a7e10fa075c0eb001902260d18543037e0d1c3f481a9020a02e40e3808884fb0f7c162427b87be3f5a008c3f1002109e6249801084e3)))) (q (q (q (ReplayFast.packedGroup 6 0x5c006801b051e018c149801716320d7c60282b50fb63bdc01b80191aca19bc32c800102fe022c28684a70a7a00745618557051202745b68379111202cc7ff810b068a03440474017851e018c00d801d012e2a1c1ab802700be026c00b86ef155203e45738121088d026e00e801b00c6025c02f802715aa14ec00e801b00c62b9c22182890eb1025e0ea80188117022c04d80b50002018c00d829305122db404b8fea816b018c00d8019003a075456e828f00c6006c00e8001026e09e40ca8ae7018205a204dc0190036018c1498c05003a0754013408b8002129c04d40638002150c03180010aaa006400e828f1482022c05a81d5018102d6000855500c615dc253828f1482188405a408b800215540318577094e0a3c5208621011602d601b81371c5208c475b40638002140400c801d052600dc0318233046202d405c8747018e09e4092825b03aa2b42063cc851c0a061c11c8d7509d2384205cc0010a0200dc0318231016a02e41478001018e463438f8607074d02e682b86ee816b006400e828f000212942b982cb016a03ac71c40b583aa030471c40638002140409b8019016a12942b98063031a061c6b08da70d6a13a473182391d1102d60008501026e00dc00c80b51c3608bc65680cd0172033c35a40b58002140414480b5006e006400e828f024a033c43c81671e4e1ce477681d5004e3f3c56c40cf80020a2405a8501026e00dc00c817f003a005c06386ef029e205c33380f7021608bc0ea80f91c6102e60c681871aa234ac12c84e91a9502d60008501051202d405c807b026e00640bf801d019a176c00b80c70dde053c40b8f18819b01ec04284e9030e364c1388d8281730a4c09b828f000212940838db91056199c3108184816b0004280813700c600042808137006e02e470d8c8904f203fc6828103003205fc00080b5039a1fa40e281151af102e60008501052604dc1178cad04b60a4c00b882b0cce331a05ac01d05262afa031c0010212077a01bc019003a0a4c147831b06320a2401b8a9f15ee2d145d2818902b500de14480190636018c00b801b05262db41478b19003a00dc561409780360a3c1498b19003a2b0c00084a5006f00dc5fb406385120064189831b003a0a4c147800100c62abc5838b55012e12945e682d5179d025e00c8313063600042aa80970a023d7204bc293026e0a3c583801722c22f3442d81250c2e068a031c385053a0c1c000868105fa08442a1849080bf0c6c00c401b80be018c1ad801900360754000801d0526016c34c8615212202342b887db0fc604dc33786751dee1c242538bd10aae0e14144809d0d5a2dac0b68627200e130454840638032006c02f81d5028202d41498289168a056c5d2405f803602d400c8293051e017c0ea8af680bf006400d81d505260a3c58e801905260a3c0ea8571162d006e05a8019003a0a3c00d8a8b017229ea00dc0b500be007400d8aad00c60a2454640638c2a006418d801d06e20e5429e80268037000405a828f003a00642ab84d102fe018c30780c1094a031c3778a4108d23de4286841102160a2400d406380be02d414480010aae0334147901100320c6c268817f003a2a740318fa50476090c39b873b01663bdc39086bf1ffe1fa404b8347157202b440b86b31ff2033a066c019003a02e62b8802680bf007405a805f004d02d600e8001017202b425a80b51b72041c05981d70242005c1478621019a076c56c853b15be153c24784291892312c3cd40cd803a0a4c1478a7d02be003205cc0b5000236e405981d70242005c00c829303aa003405c8659069614f486940b985260a3c5fa8b1706be39a43f1876904022ff205ac017003a0a3c060801700320754075408b8002183c07580c71e1d017e00c801d05260a3c53e8a9f0536003200cc001016a017c28380190a82129476c801d051e02e42b48149226a117c37780c703160d1c1a281a5034e066c2e8810b085a038464682fb01be022c356918d20ee41e202fc2890526007402f89f9036a0a3c5068001143e0de411d800d0c2a292c23a871104da0524518405f8512017c51680e70002052406a405f81ce03341b9800100be29bc23a871302921cf44078a3c80bf03341b98001226e017c0a48a3680bf185434a823b06ae0dcc0da80d708ea18ac02f87111dee045c77687b91f421a2c31f40e7851e286c0668373051e00040a48a0b062e356c50a40d5819a0dcc89b828914390336147801d13e200045038615051227cc1b88f1f029227d205cc001066e006205ac001032a0062054c0a90452096464e40a9995209c47244091812239e465982391ca100660008149000202a444c80190002155c05480cd02f602ac04c80b5064e0a242a180f103563a3c096823e8153000400c80ab013202d414988c1015203ac05c85070ae6199c41580d51d52333410d82131d9d02e600080ab0032026405a80a901d623041c28557064e051c05c80bb026502e638c8000815300042ab80ab02f2000400c80ab0a860e142ab83270132039c111881b054a162405480f103560bec0968347097a3ffc29880b9085d03c60cd81e90fd102a607380ab0032199c147901111820c9c04c8289003a3bfc45e81470fbe04f4090813301820ea413382631672185c05440e7800202ac00c85db0132039c77f8f6b00e1039e00080ab0bb6) (ReplayFast.packedGroup 6 0x5e60e6802482eb1c7c012416f88fa009203fc07f0049054e0a9802482db235c0124129825200920b4c6cf0049059e3018024823f047c012416383ae0092074c0e90049024e049802482bb0574012415f8ff600920adc8230049055e467802482ab22640124149a32600920a3c7cf004904ce6678024825b2b3c01241259ffe009208dc5830049045e3f48024822b403c012410b8aaa0092084c5670049041e28080248207156401241018d5e009207fc57d004903ee2bd802481f315e401240f78aee0092078c575004903b62b9802481d715b401240e78ad60092070c5430049037e2a0802481b3155c01240d5804a155c0674019a21a3ef400c40a988e2175c05440cf871201f2066c0250a8217847c18edf0c65031e0768530818b1cc401240c1824a006a038c42100e102e67af80248147028c01240af98e2062464740a9835e09ea053c4bb234d0246048809b8a060096000802481231fe40b190390d0222ba002c0051e7d023e05480a6810f381c0c98c948037021c012801b02fa26ea043c087012a26ea043c025011e2584825811f209e20c44ce808712ed023e01281c302f9021e043838d004a0dbc4d682e90156055c0129191049a276a043d13713b5021620c8da080c7064c0c78189195235340cb8d8e808b01f400283891e7e0114353402b80360094015801b12e6018c16d802503aa255408f89ab111500ae015893c80c7018c00d897280fb001440d4063804a0e34031807d12a9018e0128063023e25ba03ec02b03aa24f2031c06313010196015802480c7006c012802b127a15c44bd40619c66383c11b8e1680bf01cc042404f809e3d0a00dc0a300490036006801a80bb150c2ac80c480af012c783405588c6021201bc5e1005b00142fe4019805a020200bce591d6e08dc7404005844600642df8017006e001411885bd0b7216ec2fd858700aa38747278ea91bde00e40e586f11e06015c1ec82df195e344c7ee805d0d42000a02bc017006e16e402a85bd0bf608cc00d4055803200dc11880170b7e16f42dd85fb00ae41dc350826500be0154030809a80ab3814708823300a90186119809103ba1bc417385dd0409017e02b907704ca006435085bf002e00dc00282310b7a16ec2fd85870b4a0f6416f8fdb1ed23c8c03e84d100a202e403086fb0dfe1c047ba8799205e07e402f8e211aea388c2ee864905de19da030c203040e177471182e51b2d015e2df8017006e001411885bd0b7617ec2c385a500ae0f6416f8f2300fa0184031805d1a0234548db8cfa80c7377c6f88ded0ce202ba02ec05d1962387c7ee8eaf0ce23a6a030c6fb1eea07e4380902f00be38846ef8e1f1a0235d4300826b00c238643388e2280bf0acc659887d1a2d015e2df8017046216f42dd85fb00ae1bec7ba82330121015e11880170b7a17ec119805f00ae023a02fc05f18f5015e0318065193e39dc02b8fdd0bb216cc0ee8faf05c203046c5406580c601943db8c73010e0b840ee905f09d631ac11c8d7e818313ac82f40b99bbe37c4057c6871be500660008017006e16f42fd80250032089c81c80a784a6395200cc0370462005c2fd80188137017c1198c7a8123001403e80910396023e7028e1100ab08e464240198b7e00142de85bb0b0e169472a8df5230a00e40fc86f11e06006402a907704ca043473e83d90ce2095202ac2c71f123ac4079805d1a3100de1198223046216fc2de85b90b7617ec00084af006e15cc02a84011fb63c8c82781b10d5e023c701809702de2144064408f98b631f40578cbe80ab08c42fd8001095e00dc2b984ab0b7e16f42dc85bb011e015463e809b015e316a02ac2310bf600042df85bd0b7216ec02a408f811e016402b8de8811f026c04e8193011e36ec11c8dc0811f00b45d781ca80ab15040538c950136033c063809c806f161c11885fb000212bc25585410b7e16f42dc85bb006e0b7c05380b500aa32746548c8f18ee31fc01c81cb0de23c0c3db810d018231c202ac0551c1e36f4724802d0396064c04786f480ab0334017823900ae385c6e181cb03262eba01bc2310bf616fc2de85bb00aa00dc05ac0b919a900de01b80d51c1e36f4686802d0169035601782391a22385c6e180b583963efc43e4037993a32a46478c7718be31fc01c81cb006e02d202ac5bb046217ec00084af0b7a3c8c2df80550ce2006202ace5f198638bc7648dd51b4600bc0e58fbf00a9033e6f4823918f903366f5823918fd031e63a8ca10072072c3788f030f6e043463680c184ca4162057c5a5190e325463a8cbb0d0e00e466081c10d4232f2053c0af014e11b205cce6d04723a4a05acc8f19a6335464e8c7700ba00e4782409d990e381c11c8e128137396c7418239197d025e05584a5127500de3788f03006d023e81780d8811701941e840639c9632ac11c8e708037006c727405f9bc608e46f34037821a099483b401d89da0b4200dce75047232ba00cc15d041641da00bc0010bf609e409289d30bf6009400b8279091216f42dc85bb0b0e197423485411eca109c00c89bd06b2006c11e801d004f07544b1401d80de1c0c01d80910cb2277200dc0250aee3b6466789dd05b619641238091033e258a00cc489101a009200bc5fb04f2278c2fd8279024a12242de85b9231a308a006c00d0452096464c400d9c8a09c465240018526)) (q (ReplayFast.packedGroup 6 0xeb4244827101121024638403580b2015421880a88067015401a8489022601442188da7075a336c0ba80331b9210b43a486390daa1df46d7827d0072017c67e80a5016d017e033805e807300047b68d8f08e640a467e40359b4e18ec6d686391b5e0004130862108aa122408980df086218142d580bf102a17042e28db11ada00e4886874d0d7600d40fc8d2f055203640634055800201fa029c48901fd012e0ae84110816012c0a080aa8097103c6d383f91b1e174c2058d9902ba31c4104804b01ea10c406f805301f633f408180dd00aa0004088cfb51e21037606e8d9881eb0f042e180dd8c7636b206dcc7101b600446d18d8901ba059c10481aa81b706741ff80db027d03761ff80290022362206dc0db01fe31c46cc8213020e03742d48d7281bb366410983f91b12366400085ab10ea10c403f40db98e2036c0088da30052362206dc3ff1b45034e3c085171b5e027631a8dac810f134c6d140518216041c0b740278466001a00fc0a30002038403280d901ee05540138233000e0144350801f09f612ec03481e102f10146051800100ca009c11980070ca600c611780c90139009e051800100ca01c4043802c8047116c092811706d2036a00bc0010529004e0cb800105b6001c35180170046004c1dd40238082012c0118d28802f03e4055401380023ba47428ec30222009c0694007831e00040cb807101460b6c117809d01ea08ac0388099000241ec035837f045e02740d48013000e3dc41d082371bd1004e6c682371b01001e37d8f75000201c4117809d06fe06a404c907b002600f400381e303fa005c018811100e202647ab40318b4e01c404c800120f639046e08039033d001e37d8f7500e2026483d8067043201ac02880071c8237042d58033033d001e05286fd0dae1bec7ba8237022237946dd81e50b5a00c40038f99028a09241a780dc835301c404c907b00d6374c73f8e571b3637dc2db80390f6e1bec7ba819f837607e207ac00105b6065c03881371aae39fc72b8225043e067c6e98f310de23c0c1108df70f6e16cc6cd82e10043008407a419f845601c20c7c18f032f0574286408b98e61184045418381b245620b0c5ad08f10576000815c813302640aec0a300c903e606f80f882b7026405f4151800a00dc0ae414181be036407d40f981b203e2099c00105b504ae74282411d79025674a8eb504b2335a03fc09500fe02aa04ac12b012a1224060812b0036123c4ee89e3032e21243f080e10f06056c16d811f02a2267a095c01b091e01fc0558963014607544de407f891201fc0104119993a084c731406380c6385a089cd9904be369a069cc030c2a2c5204dc1cf03a20e1c87c40898256363a041c14112c50036041819f001a096466440839d4a39f412e8cb6801b09040cf4003807e015c001800d1e0e011e023804b022d015e01f800300ae329465782411989015e02b821304b23a1a02bcea104ba39d201fc003000200fc0418183095600a422d8f34805303ac08486b50096116c22581130a62162c0148119013612f201fc00300ae00fc10b4057881a015c08b402980960464788400380060eb40cc8161005203b4668801101da3b4a014c199000602240694003835204dc0d881b3037240e46fd8eb7026646543388da500060bbc0f586fb0dfe3dd480d81af09a2042c26e8a5908a613c46ae8cef1bae173c01485a50b0e07e47b481bb8552205a0dcc1ad036704dc0cc8e60835304dc0d881b31cc23f6c79181b71c9e06a40fd41b7800212aa0d9c3bb00123da42c383b88353026c0d480aa836304dc64c8cc5035b16f40d68f6e803b037c225801c835f3dac0d790208267026c0998f6b035f161c0d641ab8156026c422416781d60424225853109ba059a0c1c1831cc2326412e8e448307060c0088237194906a66c28187193106961e18233044208ac1178d331aa234d469d81a50bbe355c81b80411fce0b746af918b1a560acc67c8faf08e61c043aa808b1fee2a940a08a36834f08dc1208d431a9e40dc1178d530d1634da0d2c1a50482097c6a041a59a9608a46a241a3889a138a0d0ce6f1d2a08e466b419f9d12084c654419b9d3e330c12c8e84807f03b401f41839d0e08e4662417199863af40088e5e827304e47448e49002232a20b3d0211ed6164c00a84bc827304e411b825d193904e666482391cc504ae6c482291b3101ee03d886b0426060a05ecff703a201cc4178387077e0fda04ec19b1c25021e2f085e3033e027404380e101b2410403e8177204e0d1400f812b037d02762f085910b0e03640db4087855208b411982310bce178c2e6800101c2058c09c813106d23c1c788816705c21be42668295226609240d980bd042e014404e8171010e16cc0c985af0df607d463a4167833e058c070813102723c4433290810216059c5dc419f8bc608c42f38301000213ec16d80e50d92036403e8167845a08c410a41018202059a0cdce27046e381a0b3c09b0132059c07f410182020264032416782ce037c25541998bca00b20cbc01b091e26f20cac02d000a215a0c7c18f1c9639041208e56831f063c73882371d2d063e114825f1cfd00964298024814f029c012418d850e0092042c0850049025e04b802480bb0174012418b8efe00920c2cdb9004902fe05f802482fb06ec012417ba366009203ac0750049) (ReplayFast.packedGroup 6 0x3c1c680c902ee0392016c15f003300040078019004a00ac08f904b0716057406f8fc3005a00e4215802f1286254c04f8940805f00040ae838d0662199c7e1904b209e0c6c71e80ed07b607cc8208e3b09d6417c31b8e5c805b000406c838b02ba053c82e802500de412c4d5816501d2065c09780cb005e011c019842b074e045200cc019003f003c7748034803300040ae800f071a3ba4015801906e607544a99137129a250477d81630192048401681db05b50066000815d001e3ba40158357127625ac18d80ad1aca14f477d866f01620cec4ad88812232048a008c1d512a5003e06c8001001e00441c2801f0ca6016c4de8043026e01f413c8019137e3ba40e3802b1d4618543e38ea08033010c0078011003e024435b80ed009a00f41e18018808701d400fc00101b20b6c007801101be05744a2801f137a26fc0e3805b0d2a14f42b88999053a0c7c0b4836912ba17240da812102620564071401f801e004400080d90b32016c33d85230b2605744a282db0c6622044598998802303640ab867f02520dec06f817b025a0674810807d0022001a007c0a3001d00760a68070801f00044d4803f128a003c16d81430cea016c4df83130039003e03a8001007e03240008137137e071c02d853d001e05ca00cc0d901be03dc00c838900fa004c00f403f8002019201ec00101b2257409b8019071203f401e807d027a39fc16f814a8033000409b89bd130e03cc00c862b1a3a00dc68d403d81b20e2407e807d1cfe21946cd403981b21394844403580020e3414a402d870200b2019c19d10d100be0ce8814805b08341b4810f063e0a7412290f5107900a60628125008604ea00ec1910666359200cc00112ba000406b898680270064011810b01ce004a00cc103004500360708f108017003404c800d0002054400c8137001600747fb918b0206026a00ec5471a46071449d4019801a08bc0bf8151003a000400c800d001600a401e881d03120182014c00b0312092a00ec00d0132007405580df02da024a00ec001001a026407f8019001606040c48029046a00b4036907d003900b600380e102d900a669f8e0f1c4a41ec114806d00c500766a48d5504be358200cc001001a056c006822f001a0104050806b07fa0064005801d005a13440f39035005200bc0d28dfd183238ca017c00d001609040d38e25183237d2016c50d003203fa00ec6b50032037c0b6801d001a0ff400c850d02563a7a00ec00d07fa037c00c800b20ae05f407881330206007474f40299c2e3a243458e92803b09e4041823c8033006407c811a8033003402080190775004622580eb0212057413b8530801b007400680110b0e00b41de80eb005206f2016c00d003a057401680eb021200040058151027202f401780731fc644f4088402d8022161c2c985cd001608240168035033200142f381a1030e02bc6548c7f20e2134c17781eb016a1bfc32486b8805b082400885870b26002c2fa8187027202bc2f790710066335a008c01d001a03ac000815d005a004409c84ab20423da40a480150012113c7884035830e3322017c1371a46071404b4011801a0074084815d0052082401180aa801b007401785f5001a00d40088cb704be32742fa800d02ba14342738cd71ed2412401940118022084c72a86711d6a1a147e08eb2806b00bc2fa800d0bde00d41098eb5229a219a01ac5f5001a17bc66b914d00671a1466a402f801600bc65b8cc9006600bc0168cc88067179c2f085e50bc631fc6698ca9012a0bbc23884d3011500be00e800b005e3a9401a90571aaa06b473e80051d6a3eac2f3901d1be900be0178033006b0664047403382ba00cc000823c8067007482b8208805f09c40ae8119005e02ac35a807a805f09c408c800d003a002c0a9800d0216139c26e845309e23b542288cf11bb240e40198056803b00740cd8255005e095c661402f9fb6042c07880df0e8d0076005802f02e2330c75e825d1d0a007476581b708b2116c81c803f19da37e40f586fb1eea07dc0a38dd4803b330c12e8e850002007425540339bfa16c41288788805f00bc000819505b6021c0028eca805f0664742401982ba0424011400b9b46002c6d3802f003236640ce81090089002e00c8d99005e06746d1815d0212002c6c7823700463622005cda302ba00646cc802f033a000406d840300da20747898daf001605240d1809c805f368c00c8d99006a00cc6d3815d021203ac20b80ab18e208240c98d7d005e35b416680492256034c063402f82ba02ac00c8d99006a105c104804b1b12000401c912b005e3d64124906f19b607dc0f7402f8032366401a841718e20ffc6c78059009636240178f630de900e601a80191b32105c63880331b4e041c099815d0156064c6be820907fe363c0258d89187e30f415482cf02c236c437886f50d0a3e6c3a5858120ce4434214854f097e3cb4261878c806b00640db8d98806700646cc8001095600646cc84151b45006600c8d89006600d401c8d8f04b2368c63890371b6208d40028d7d0d0e36ca01cc035006600640d68d88806b00cc00c8d891b4e084c1208c711b1e368c81b83031b621a146d9403380323624244804b01fd006624483ad006601542188039010a31c40178053080a363c02c8035003202046d78d6d0d8e08747818d73021a099406640398066))) (q (q (ReplayFast.packedGroup 4 0x5ac7e3400d8002002c00c8007000a06544a981371972061c6cd40098002002c7748007005600640028195001e0e3409a801701fa3da416f801500123fdc006845d00061854008896a801700040108001000e040400c8005071203f41ec80a709f60074278919d008202848c5820f00161a8413f8349045e425401440078002001400780070026010483c8033003e0634000801300823c4c050918b045e083c00580230d4207b482f402389fa00ba010c00f071a3ba414a40139e26009a003c0d91dd2003c1c6800701760e2400b400781b20004007838d00323ba400380c300e20194011400581b23ba4007838d000a033c00b40078002035414a400581b200640098079000a037c0618071089614c408e84bd0b16011c83c4005802601e400c802103e200c400280068063036406f8531089603da010c00100d2004c03c8021000e010404c80a08043000401b81830041004e00080d91dd20064007838d006a004c0808069014200ec020801d09ea03bc7748019045e36dc093401d8002003c00c838d000a1a04018401381b2003c1c680191dd200d406f8013000a13bc00e80c2802700040078019071a00e401b80c300e20634009403981b200040078ee9071a3dfc14a4035800201dc7b480fd052900ce000815d20a100be00082db0032) (ReplayFast.packedGroup 3 0x2cc05c86211d7e061433340078002000c00d853f0c26030402740058002000c00380ab0636006c00283591092002c3f0836d06e60dc435f80d90002000c00d807f0fb2189c356866f13f61a34056898f1f86074c14080e120d9002e0008003000e02ac18d8105003500160038004801302cc05c400780020632002c00301560754000896b00020014012802a800b000400180ab06360e3400d82490c2e0174310811f209e199c7e18e3507b60bdc0c183308007036401680010006063400740038002002c7748007005600640028195001201c40618459000618540064009800200240058ee90056003430a80031016)) (q (ReplayFast.packedGroup 2 0x1400d80252096047c827806f12e62664068818b011a17cc33786270305002600080030036001402d853f0c261d8c3ed8d270012227a005c001000a25740da8003137a001c16d801b00b614fc34a842905b226fa003c0010006006c002805b0a7e184c4de89bf038e1a5c3f087e30f061da40038d27020e) (ReplayFast.packedGroup 0 0x518001000a26f402d8007007e00247aa800b00020b6c00180ab0a9e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28614 : (runProg 6 (evenMask 217) (s28614,get4 s28614 0) p28614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [60] 0 0 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 57] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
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
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h56 h60 h64 h78 h80 h84 h88 h103 h106 h120 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28614 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4002 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,(R Z4930 u106 106),Z936,Z936⟩,⟨Z1850,(R Z5727 u103 103),Z1850,Z1850⟩,⟨(R u49 Z2682 49),Z7625,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4235,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z5213,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2000,Z6829,Z2000,Z2000⟩,⟨(R u127 Z3044 127),(R Z7777 u44 44),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u88 Z389 88),(R Z4583 u126 126),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1410,Z5437,Z1410,Z1410⟩,⟨Z2273,Z7120,Z2273,Z2273⟩,Z3505⟩,⟨⟨(R u16 Z566 16),(R (R Z4811 u8 8) u126 126),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1590 93),Z5553,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),(R Z7355 u44 44),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4027 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1021 84) 88),Z4969,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1868,(R Z5790 u103 103),Z1868,Z1868⟩,⟨(R (R Z2784 u120 120) u126 126),Z7709,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z189,Z4351,Z189,Z189⟩,⟨(R u93 Z1287 93),Z5237,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,(R Z6849 u44 44),Z2067,Z2067⟩,⟨(R u127 Z3242 127),Z7803,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z459,(R Z4632 u103 103),Z459,Z459⟩,⟨Z1442,(R Z5465 u103 103),Z1442,Z1442⟩,⟨(R u45 Z2307 45),Z7158,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3572⟩,⟨⟨Z601,(R (R Z4831 u8 8) u106 106),Z601,Z601⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5598,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7380 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4075,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z4992,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1946,Z6503,Z1946,Z1946⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z7734 u44 44),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4443 u106 106),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1333,(R Z5261 u106 106),Z1333,Z1333⟩,⟨Z2145,(R Z6867 u44 44),Z2145,Z2145⟩,⟨Z3335,(R Z7825 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z519,(R Z4738 u8 8),Z519,Z519⟩,⟨(R u29 Z1479 29),(R Z5501 u126 126),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2357 109),Z7248,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3619⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4853 u8 8),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R Z1763 u106 106),(R Z5626 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2553 113),(R Z7532 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4195,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1137 88),(R Z5022 u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1968,(R Z6757 u44 44),Z1968,Z1968⟩,⟨Z2965,Z7754,Z2965,Z2965⟩⟩,⟨⟨Z329,(R Z4523 u103 103),Z329,Z329⟩,⟨Z1360,(R Z5292 u106 106),Z1360,Z1360⟩,⟨Z2219,Z6984,Z2219,Z2219⟩,Z3437⟩,⟨⟨Z547,(R Z4775 u8 8),Z547,Z547⟩,⟨(R u93 Z1527 93),Z5527,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2435,(R Z7282 u64 64),Z2435,Z2435⟩,Z3660⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (R Z4878 u8 8) u103 103),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1819,(R (R Z5685 u103 103) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R Z7581 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4008 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),Z4952,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1854,(R (R Z5736 u106 106) u126 126),Z1854,Z1854⟩,⟨(R u113 Z2719 113),Z7691,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z172,(R Z4248 u126 126),Z172,Z172⟩,⟨(R u88 (R u84 Z1233 84) 88),Z5217,(R u88 (R u84 Z1233 84) 88),(R u88 (R u84 Z1233 84) 88)⟩,⟨Z2030,Z6833,Z2030,Z2030⟩,⟨(R u60 Z3061 60),(R Z7786 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u88 Z398 88),(R Z4595 u106 106),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1414,Z5444,Z1414,Z1414⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7127 u64 64),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3531⟩,⟨⟨(R u16 Z571 16),(R Z4816 u8 8),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5560 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2507 113),(R Z7361 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4032 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1026 84) 88),Z4973,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u45 Z1873 45),(R Z5805 u126 126),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2791 56),(R Z7713 u44 44),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4364 u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,Z5241,Z1307,Z1307⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z6855 u64 64),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u127 (R Z3260 u125 125) 127),Z7809,(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R Z480 u14 14),(R Z4656 u106 106),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u84 Z1450 84),(R Z5471 u126 126),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2315 109),(R Z7181 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3579⟩,⟨⟨Z611,(R Z4838 u8 8),Z611,Z611⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5602,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z7389,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4080,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z5003,Z1095,Z1095⟩,⟨Z1950,Z6609,Z1950,Z1950⟩,⟨(R u49 Z2895 49),(R Z7740 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4463 u126 126),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1343,Z5268,Z1343,Z1343⟩,⟨(R Z2158 u44 44),(R Z6873 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3352,(R (R Z7831 u44 44) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z531,(R Z4742 u8 8),Z531,Z531⟩,⟨(R u93 Z1486 93),Z5512,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2383 45),(R Z7256 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3635⟩,⟨⟨Z767,(R (R Z4860 u8 8) u103 103),Z767,Z767⟩,⟨Z1774,(R Z5645 u126 126),Z1774,Z1774⟩,⟨(R u113 Z2557 113),Z7541,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4210,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1165,(R (R Z5029 u103 103) u106 106),Z1165,Z1165⟩,⟨Z1973,Z6770,Z1973,Z1973⟩,⟨(R (R Z2996 u106 106) u124 124),Z7761,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z340,Z4531,Z340,Z340⟩,⟨Z1374,(R Z5305 u126 126),Z1374,Z1374⟩,⟨Z2224,(R Z7002 u44 44),Z2224,Z2224⟩,Z3467⟩,⟨⟨Z554,(R Z4779 u8 8),Z554,Z554⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5534 u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨Z2467,Z7312,Z2467,Z2467⟩,Z3675⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4887 u8 8) u106 106) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,(R Z5709 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2612 113),(R Z7598 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4014 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z970 84),Z4957,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1859,Z5756,Z1859,Z1859⟩,⟨(R u56 Z2737 56),Z7697,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z178,Z4327,Z178,Z178⟩,⟨(R u88 Z1241 88),Z5225,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2035,Z6839,Z2035,Z2035⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7790 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4604,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 Z1420 60),Z5454,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7144 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3538⟩,⟨⟨Z579,(R Z4820 u8 8),Z579,Z579⟩,⟨(R u16 Z1618 16),(R Z5567 u106 106),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2511 113),(R Z7370 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4054,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u84 Z1033 84) 88),Z4980,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1924,(R (R Z5826 u103 103) u126 126),Z1924,Z1924⟩,⟨(R u127 Z2831 127),Z7720,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z244 u77 77),Z4402,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1321,Z5248,Z1321,Z1321⟩,⟨(R Z2082 u120 120),Z6859,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R (R Z3316 u120 120) u124 124) u126 126),(R Z7814 u64 64),(R (R (R Z3316 u120 120) u124 124) u126 126),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩⟩,⟨⟨(R u78 Z491 78),Z4676,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R Z1462 u124 124),Z5476,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z7207,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3595⟩,⟨⟨(R Z616 u80 80),(R (R Z4842 u8 8) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1729,(R Z5609 u103 103),Z1729,Z1729⟩,⟨(R u49 Z2529 49),(R Z7396 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3767⟩⟩,⟨⟨⟨Z88,(R Z4095 u106 106),Z88,Z88⟩,⟨Z1114,Z5007,Z1114,Z1114⟩,⟨Z1956,Z6673,Z1956,Z1956⟩,⟨(R u113 Z2934 113),Z7745,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z300,(R Z4507 u126 126),Z300,Z300⟩,⟨Z1351,(R Z5277 u103 103),Z1351,Z1351⟩,⟨Z2189,(R Z6877 u64 64),Z2189,Z2189⟩,⟨Z3359,Z7835,Z3359,Z3359⟩⟩,⟨⟨Z537,(R Z4746 u8 8),Z537,Z537⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5516,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u45 Z2395 45),Z7266,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3644⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z4866 u8 8) u126 126),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1791,(R Z5656 u106 106),Z1791,Z1791⟩,⟨(R u49 Z2577 49),(R Z7545 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4218,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1177 88),(R Z5037 u106 106),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1983,(R Z6778 u64 64),Z1983,Z1983⟩,⟨(R u60 Z3003 60),(R Z7769 u44 44),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4547 u126 126),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1383,Z5425,Z1383,Z1383⟩,⟨Z2232,(R Z7026 u64 64),Z2232,Z2232⟩,Z3488⟩,⟨⟨Z558,(R Z4801 u8 8),Z558,Z558⟩,⟨(R u29 Z1555 29),(R Z5540 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2475,Z7329,Z2475,Z2475⟩,Z3682⟩,⟨⟨Z900,Z4922,Z900,Z900⟩,⟨Z1834,(R Z5715 u126 126),Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z7609,(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4020 u8 8) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1017 84),Z4961,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1864,(R (R Z5772 u106 106) u126 126),Z1864,Z1864⟩,⟨Z2754,(R Z7705 u44 44),Z2754,Z2754⟩⟩,⟨⟨(R u84 Z184 84),Z4336,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u29 Z1255 29),Z5229,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2042 56),Z6843,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3180 u64 64),(R Z7798 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4623 u103 103) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 Z1429 60),Z5458,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2301 45),(R Z7151 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3563⟩,⟨⟨Z594,(R Z4827 u8 8),Z594,Z594⟩,⟨(R u88 Z1650 88),Z5587,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2515 113),(R Z7376 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4063,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R Z4984 u106 106),Z1042,Z1042⟩,⟨Z1937,Z6223,Z1937,Z1937⟩,⟨(R u56 Z2846 56),(R Z7726 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u78 Z275 78),Z4428,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1327,(R Z5256 u126 126),Z1327,Z1327⟩,⟨(R u45 Z2090 45),(R Z6863 u44 44),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z3324,(R Z7820 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u78 Z502 78),(R Z4704 u126 126),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1472 29),(R (R Z5486 u103 103) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2332 45),(R Z7241 u44 44),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3615⟩,⟨⟨(R u78 Z715 78),(R Z4849 u8 8),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1759 u106 106),(R Z5615 u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2549 113),Z7523,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4104,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1120,(R Z5014 u106 106),Z1120,Z1120⟩,⟨Z1962,(R Z6687 u64 64),Z1962,Z1962⟩,⟨(R u60 Z2958 60),(R Z7749 u44 44),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z322 u8 8),Z4518,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1355,(R Z5283 u126 126),Z1355,Z1355⟩,⟨(R Z2212 u44 44),Z6929,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3413,Z7846,Z3413,Z3413⟩⟩,⟨⟨Z543,(R Z4771 u8 8),Z543,Z543⟩,⟨(R u29 Z1504 29),Z5523,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2412 109),(R Z7275 u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3652⟩,⟨⟨(R u16 Z787 16),(R Z4871 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1814 u103 103),Z5667,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),(R Z7556 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4223 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,(R Z5049 u126 126),Z1187,Z1187⟩,⟨Z1995,Z6809,Z1995,Z1995⟩,⟨(R u127 Z3037 127),Z7773,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z380,(R Z4559 u103 103),Z380,Z380⟩,⟨Z1406,Z5433,Z1406,Z1406⟩,⟨Z2238,Z7047,Z2238,Z2238⟩,Z3498⟩,⟨⟨Z562,(R (R Z4805 u8 8) u103 103),Z562,Z562⟩,⟨(R u29 Z1567 29),Z5546,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2484 u80 80),Z7347,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3688⟩,⟨⟨(R Z907 u20 20),Z4926,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1846,Z5720,Z1846,Z1846⟩,⟨(R u84 Z2664 84),(R (R Z7617 u44 44) u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,(R Z3994 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4005 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z957 u20 20),Z4931,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1851,(R (R Z5730 u103 103) u126 126),Z1851,Z1851⟩,⟨Z2705,Z7688,Z2705,Z2705⟩⟩,⟨⟨(R Z165 u20 20),Z4236,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1229 88),(R Z5214 u103 103),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2001,Z6830,Z2001,Z2001⟩,⟨(R Z3049 u124 124),(R Z7779 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4584 u126 126),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1411,Z5438,Z1411,Z1411⟩,⟨Z2275,(R Z7121 u44 44),Z2275,Z2275⟩,Z3506⟩,⟨⟨Z567,(R Z4813 u8 8),Z567,Z567⟩,⟨(R u93 Z1591 93),Z5554,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2497 49),Z7356,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4028 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1022 84) 88),Z4970,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1869,(R (R Z5794 u103 103) u126 126),Z1869,Z1869⟩,⟨(R Z2785 u126 126),Z7710,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z194,Z4352,Z194,Z194⟩,⟨(R u93 Z1292 93),Z5238,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2069,Z6850,Z2069,Z2069⟩,⟨(R u127 Z3245 127),Z7805,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z469,(R (R Z4643 u103 103) u126 126),Z469,Z469⟩,⟨(R u84 Z1444 84),(R Z5466 u106 106),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2312 45),(R Z7162 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3574⟩,⟨⟨Z605,(R Z4832 u8 8),Z605,Z605⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5599,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z7382 u44 44) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4077,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4997,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1947,Z6517,Z1947,Z1947⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),Z7735,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z286,Z4451,Z286,Z286⟩,⟨Z1336,Z5262,Z1336,Z1336⟩,⟨Z2153,(R (R Z6868 u44 44) u64 64),Z2153,Z2153⟩,⟨Z3339,(R (R Z7826 u44 44) u64 64),Z3339,Z3339⟩⟩,⟨⟨Z522,(R Z4739 u8 8),Z522,Z522⟩,⟨(R u29 Z1483 29),Z5509,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z7249,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3620⟩,⟨⟨Z724,(R Z4854 u8 8),Z724,Z724⟩,⟨Z1765,(R Z5627 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2554 113),(R Z7538 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4196,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,Z5023,Z1146,Z1146⟩,⟨Z1969,Z6759,Z1969,Z1969⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z7758 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z331,(R Z4524 u103 103),Z331,Z331⟩,⟨Z1365,(R Z5293 u106 106),Z1365,Z1365⟩,⟨Z2220,Z6987,Z2220,Z2220⟩,Z3460⟩,⟨⟨Z548,(R (R Z4776 u8 8) u103 103),Z548,Z548⟩,⟨(R u93 Z1528 93),(R Z5530 u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u16 Z2450 16),Z7284,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3671⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4881 u8 8) u103 103) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,(R Z5688 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z7589,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4010 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,Z4953,Z962,Z962⟩,⟨Z1855,Z5738,Z1855,Z1855⟩,⟨(R u113 Z2720 113),Z7692,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z174,Z4319,Z174,Z174⟩,⟨(R u88 Z1235 88),(R Z5220 u126 126),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2031,Z6834,Z2031,Z2031⟩,⟨(R u60 Z3067 60),Z7787,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z401 u80 80),Z4599,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1416,Z5445,Z1416,Z1416⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7130 u44 44),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3533⟩,⟨⟨Z573,(R Z4817 u8 8),Z573,Z573⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5561 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2508 113),Z7362,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4042 u8 8) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z4974,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u109 Z1905 109),(R Z5809 u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u56 Z2797 56),(R Z7715 u44 44),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4378,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,Z5242,Z1309,Z1309⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z6856 u44 44),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7810,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4666 u106 106) u126 126),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1451,(R Z5473 u103 103),Z1451,Z1451⟩,⟨(R u109 Z2318 109),Z7182,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3589⟩,⟨⟨(R Z612 u80 80),(R Z4839 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5603,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z7390,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1101,(R Z5004 u103 103),Z1101,Z1101⟩,⟨Z1951,Z6611,Z1951,Z1951⟩,⟨Z2916,(R Z7741 u44 44),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z291 78),Z4479,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1345,(R Z5270 u106 106),Z1345,Z1345⟩,⟨(R Z2159 u44 44),Z6874,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3353,(R (R Z7832 u44 44) u64 64),Z3353,Z3353⟩⟩,⟨⟨Z533,(R (R Z4743 u8 8) u103 103),Z533,Z533⟩,⟨(R u93 Z1489 93),(R Z5513 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2384 45),Z7259,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3639⟩,⟨⟨Z768,(R (R Z4861 u8 8) u106 106),Z768,Z768⟩,⟨Z1783,Z5653,Z1783,Z1783⟩,⟨(R u113 Z2558 113),Z7542,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4211,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R Z5030 u103 103),Z1167,Z1167⟩,⟨Z1974,Z6771,Z1974,Z1974⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7762 u64 64),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z343,Z4535,Z343,Z343⟩,⟨Z1375,Z5418,Z1375,Z1375⟩,⟨Z2225,Z7011,Z2225,Z2225⟩,Z3469⟩,⟨⟨Z555,(R (R Z4782 u8 8) u126 126),Z555,Z555⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5535 u106 106),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2469,Z7317,Z2469,Z2469⟩,Z3677⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4889 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R Z5710 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R Z7604 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4015 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R Z4958 u103 103),Z979,Z979⟩,⟨Z1860,(R Z5759 u126 126),Z1860,Z1860⟩,⟨(R u56 Z2748 56),(R Z7698 u44 44),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z180,Z4328,Z180,Z180⟩,⟨(R u88 (R u84 Z1244 84) 88),Z5226,(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨(R u56 Z2036 56),Z6840,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z7795 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4614 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u60 Z1423 60),Z5455,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2297 45),Z7147,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3540⟩,⟨⟨(R u16 Z582 16),(R Z4821 u8 8),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5570 u106 106) u126 126),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2512 113),Z7371,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4055,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z4981,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1925,(R (R Z5830 u103 103) u126 126),Z1925,Z1925⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7722 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z247,Z4403,Z247,Z247⟩,⟨Z1322,Z5249,Z1322,Z1322⟩,⟨Z2083,Z6860,Z2083,Z2083⟩,⟨Z3318,(R Z7816 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z496 78),(R Z4687 u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u29 Z1468 29),(R Z5479 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,Z7209,Z2329,Z2329⟩,Z3596⟩,⟨⟨(R Z617 u80 80),(R Z4843 u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1735,(R Z5610 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2530 49),(R Z7397 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4099,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1116 u24 24),(R Z5010 u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1957,Z6681,Z1957,Z1957⟩,⟨(R u113 Z2939 113),Z7746,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z314,Z4514,Z314,Z314⟩,⟨Z1352,(R Z5278 u106 106),Z1352,Z1352⟩,⟨Z2209,(R Z6880 u64 64),Z2209,Z2209⟩,⟨Z3373,(R Z7836 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z539,(R (R Z4749 u8 8) u126 126),Z539,Z539⟩,⟨Z1500,(R Z5519 u126 126),Z1500,Z1500⟩,⟨(R u45 Z2397 45),Z7269,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3645⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R Z4868 u8 8) u103 103),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1800,Z5658,Z1800,Z1800⟩,⟨(R u49 Z2578 49),(R Z7546 u44 44),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4219,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1180 88),(R (R Z5040 u106 106) u126 126),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1984,Z6798,Z1984,Z1984⟩,⟨(R u60 Z3007 60),Z7770,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4548 u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1389,Z5426,Z1389,Z1389⟩,⟨Z2235,Z7027,Z2235,Z2235⟩,Z3489⟩,⟨⟨Z559,(R Z4802 u8 8),Z559,Z559⟩,⟨(R u29 Z1556 29),Z5542,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2478,(R Z7331 u64 64),Z2478,Z2478⟩,Z3683⟩,⟨⟨Z901,Z4923,Z901,Z901⟩,⟨Z1837,(R Z5717 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z7610,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z3990 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4022 u8 8) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1018 84),(R Z4964 u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1865,(R Z5777 u126 126),Z1865,Z1865⟩,⟨(R (R Z2781 u120 120) u126 126),Z7706,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z185,(R Z4339 u103 103),Z185,Z185⟩,⟨(R u29 Z1261 29),Z5230,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u56 Z2044 56),Z6845,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z3181 u64 64),(R Z7799 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4627 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1432 60),Z5459,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2302 45),(R Z7152 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3564⟩,⟨⟨Z595,(R Z4828 u8 8),Z595,Z595⟩,⟨(R Z1655 u80 80),Z5588,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2516 113),(R Z7377 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4066,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z4986,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z6283,Z1940,Z1940⟩,⟨(R u56 Z2852 56),Z7727,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z277,Z4431,Z277,Z277⟩,⟨Z1329,Z5258,Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R Z6864 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3328,(R Z7821 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R Z509 u106 106),(R Z4734 u8 8),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u29 Z1473 29),(R Z5489 u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),Z7242,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3616⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4850 u8 8),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R Z1760 u106 106),(R Z5617 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2550 113),(R Z7524 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4114 u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1121 u24 24),Z5016,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1963,(R Z6741 u44 44),Z1963,Z1963⟩,⟨(R u60 Z2959 60),(R Z7751 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z323 u8 8),Z4519,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1356,(R (R Z5285 u103 103) u106 106),Z1356,Z1356⟩,⟨(R Z2214 u44 44),(R Z6931 u64 64),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3417,(R Z7847 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z544,(R Z4772 u8 8),Z544,Z544⟩,⟨(R u29 Z1505 29),(R Z5524 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7276 u44 44),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3653⟩,⟨⟨(R u16 Z796 16),(R (R Z4874 u8 8) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1815,(R Z5670 u126 126),Z1815,Z1815⟩,⟨(R u49 Z2589 49),Z7557,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3873⟩⟩,⟨⟨⟨Z141,(R Z4227 u106 106),Z141,Z141⟩,⟨Z1190,Z5209,Z1190,Z1190⟩,⟨Z1996,Z6810,Z1996,Z1996⟩,⟨(R u127 Z3038 127),Z7774,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4560 u103 103),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1407,Z5434,Z1407,Z1407⟩,⟨Z2239,Z7060,Z2239,Z2239⟩,Z3500⟩,⟨⟨Z563,(R (R Z4806 u8 8) u106 106),Z563,Z563⟩,⟨(R u93 Z1580 93),(R Z5549 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2485 u80 80),Z7350,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3689⟩,⟨⟨(R u84 Z920 84),Z4927,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1847,(R Z5723 u126 126),Z1847,Z1847⟩,⟨(R u84 Z2670 84),Z7618,(R u84 Z2670 84),(R u84 Z2670 84)⟩,(R Z3996 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4006 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z958 u20 20),Z4932,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1852,(R Z5732 u106 106),Z1852,Z1852⟩,⟨(R u113 Z2708 113),Z7689,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4246 u126 126),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u88 Z1230 88),(R Z5215 u106 106),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2002,Z6831,Z2002,Z2002⟩,⟨(R u60 Z3054 60),(R (R Z7781 u44 44) u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z392,(R Z4591 u103 103),Z392,Z392⟩,⟨Z1412,(R Z5441 u126 126),Z1412,Z1412⟩,⟨Z2277,Z7122,Z2277,Z2277⟩,Z3527⟩,⟨⟨Z568,(R Z4814 u8 8),Z568,Z568⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5557 u126 126),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2505 49),Z7357,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4029 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1024 84),(R Z4971 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1870,(R Z5797 u106 106),Z1870,Z1870⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z7711 u64 64),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4362 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R Z5239 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2071,Z6851,Z2071,Z2071⟩,⟨(R u127 Z3246 127),(R Z7807 u64 64),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z475,(R Z4651 u106 106),Z475,Z475⟩,⟨Z1445,Z5467,Z1445,Z1445⟩,⟨(R u109 Z2313 109),Z7163,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3575⟩,⟨⟨Z606,(R Z4833 u8 8),Z606,Z606⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5600 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,Z7383,Z2522,Z2522⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4078,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R Z5000 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,Z6519,Z1948,Z1948⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),Z7736,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u78 Z287 78),Z4452,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1341,Z5263,Z1341,Z1341⟩,⟨Z2156,Z6869,Z2156,Z2156⟩,⟨Z3341,(R (R Z7829 u44 44) u64 64),Z3341,Z3341⟩⟩,⟨⟨Z525,(R Z4740 u8 8),Z525,Z525⟩,⟨(R u93 Z1484 93),Z5510,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7251,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3632⟩,⟨⟨(R u16 Z729 16),(R (R Z4857 u8 8) u126 126),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1770,(R (R Z5630 u103 103) u126 126),Z1770,Z1770⟩,⟨(R u113 Z2555 113),(R Z7539 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4198,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z5024,Z1148,Z1148⟩,⟨Z1971,(R Z6763 u64 64),Z1971,Z1971⟩,⟨(R (R Z2994 u124 124) u126 126),Z7759,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z332,(R Z4527 u106 106),Z332,Z332⟩,⟨Z1368,(R (R Z5296 u106 106) u126 126),Z1368,Z1368⟩,⟨Z2222,Z6989,Z2222,Z2222⟩,Z3464⟩,⟨⟨Z550,(R (R Z4777 u8 8) u106 106),Z550,Z550⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5532,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7285,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3672⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4883 u8 8) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,(R Z5700 u126 126),Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z7590 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4011 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z967 84),Z4955,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1856,(R Z5741 u126 126),Z1856,Z1856⟩,⟨(R u113 Z2726 113),Z7694,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u84 Z175 84),Z4323,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z5222,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2032,Z6836,Z2032,Z2032⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7788,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z406,Z4602,Z406,Z406⟩,⟨(R u60 Z1417 60),Z5449,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7136 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3534⟩,⟨⟨(R u16 Z576 16),(R (R Z4818 u8 8) u103 103),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1606,(R (R Z5564 u103 103) u126 126),Z1606,Z1606⟩,⟨(R u113 Z2509 113),(R Z7363 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4043 u8 8) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),(R Z4977 u126 126),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u109 Z1906 109),(R (R Z5817 u103 103) u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2803,(R Z7716 u44 44),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z232 65),Z4379,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1311,(R Z5245 u126 126),Z1311,Z1311⟩,⟨(R (R Z2080 u103 103) u120 120),Z6857,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7811 u64 64),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4667 u106 106) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u84 Z1453 84),(R Z5474 u106 106),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2319 109),Z7185,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3591⟩,⟨⟨(R Z613 u80 80),(R Z4840 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1712,(R Z5606 u126 126),Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R Z7391 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4090 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1102,(R Z5005 u106 106),Z1102,Z1102⟩,⟨Z1953,Z6617,Z1953,Z1953⟩,⟨(R u113 Z2921 113),Z7742,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4487 u106 106),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1347,Z5272,Z1347,Z1347⟩,⟨(R Z2160 u44 44),Z6875,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3355,Z7833,Z3355,Z3355⟩⟩,⟨⟨Z534,(R (R Z4744 u8 8) u106 106),Z534,Z534⟩,⟨(R u93 Z1490 93),(R Z5514 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),(R Z7264 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3641⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4862 u8 8),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1788,Z5654,Z1788,Z1788⟩,⟨Z2575,Z7543,Z2575,Z2575⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4212,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1170 u24 24),(R Z5031 u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1975,(R Z6772 u44 44),Z1975,Z1975⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7767 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z347,Z4536,Z347,Z347⟩,⟨Z1377,Z5420,Z1377,Z1377⟩,⟨Z2229,(R (R Z7021 u44 44) u64 64),Z2229,Z2229⟩,Z3471⟩,⟨⟨Z556,(R Z4799 u8 8),Z556,Z556⟩,⟨Z1553,Z5536,Z1553,Z1553⟩,⟨Z2472,(R Z7319 u64 64),Z2472,Z2472⟩,Z3679⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4892 u8 8) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,Z5711,Z1830,Z1830⟩,⟨(R u113 Z2614 113),(R Z7605 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z3982 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4016 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,(R Z4959 u106 106),Z988,Z988⟩,⟨Z1861,(R (R Z5766 u103 103) u126 126),Z1861,Z1861⟩,⟨(R u56 Z2749 56),Z7699,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z182,Z4331,Z182,Z182⟩,⟨(R (R u88 Z1251 88) u120 120),(R Z5227 u103 103),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R u56 Z2038 56),(R Z6841 u44 44),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7796 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4615 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1425,(R Z5456 u103 103),Z1425,Z1425⟩,⟨(R u45 Z2298 45),Z7148,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3542⟩,⟨⟨(R Z589 u44 44),(R (R Z4824 u8 8) u126 126),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u88 Z1643 88),(R Z5575 u126 126),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2513 113),Z7374,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4056,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1035 84),Z4982,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1930,(R (R Z5845 u106 106) u126 126),Z1930,Z1930⟩,⟨(R u56 Z2841 56),Z7724,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4415 u126 126),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1323,(R Z5251 u106 106),Z1323,Z1323⟩,⟨(R u45 Z2084 45),Z6861,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3319,(R Z7817 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z497 78),(R Z4702 u126 126),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u29 Z1469 29),(R Z5482 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2330 45),Z7221,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3613⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4844 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,Z5611,Z1736,Z1736⟩,⟨(R u49 Z2531 49),Z7493,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4102,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1117 u24 24),Z5012,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1960,Z6683,Z1960,Z1960⟩,⟨Z2946,(R Z7747 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z316,Z4515,Z316,Z316⟩,⟨Z1353,Z5279,Z1353,Z1353⟩,⟨(R Z2210 u44 44),(R Z6882 u64 64),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3375,(R Z7842 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z541,(R Z4769 u8 8),Z541,Z541⟩,⟨(R u29 Z1501 29),Z5521,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2409 109),(R Z7271 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3649⟩,⟨⟨(R u16 Z783 16),(R (R Z4869 u8 8) u106 106),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1812 u103 103),(R Z5661 u126 126),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),(R (R Z7551 u44 44) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4220,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1181 88),Z5042,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1989,(R Z6799 u44 44),Z1989,Z1989⟩,⟨(R u60 Z3009 60),Z7771,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z351 u103 103),Z4555,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1396,(R Z5429 u126 126),Z1396,Z1396⟩,⟨Z2236,Z7028,Z2236,Z2236⟩,Z3495⟩,⟨⟨Z560,(R Z4803 u8 8),Z560,Z560⟩,⟨(R u29 Z1564 29),(R Z5544 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2482,Z7345,Z2482,Z2482⟩,Z3684⟩,⟨⟨(R Z905 u20 20),Z4924,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1839 u44 44),(R Z5718 u106 106),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2628,(R Z7611 u64 64),Z2628,Z2628⟩,(R Z3991 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4023 u8 8) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1019 84),Z4966,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1866,(R Z5781 u126 126),Z1866,Z1866⟩,⟨(R (R Z2782 u120 120) u126 126),Z7707,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4343 u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u93 Z1281 93),(R Z5233 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2047 56),(R Z6847 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3182 u64 64),(R Z7800 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4630 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1440,(R Z5462 u126 126),Z1440,Z1440⟩,⟨(R u45 Z2303 45),(R Z7154 u44 44),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3566⟩,⟨⟨Z599,(R Z4829 u8 8),Z599,Z599⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5593,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R Z7378 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4070,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1056 29),(R Z4989 u126 126),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1943,(R Z6289 u64 64),Z1943,Z1943⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7731 u64 64),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u78 Z281 78),Z4435,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1330,Z5259,Z1330,Z1330⟩,⟨(R Z2133 u106 106),(R Z6865 u44 44),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3331,(R (R Z7822 u44 44) u64 64),Z3331,Z3331⟩⟩,⟨⟨Z512,(R Z4736 u8 8),Z512,Z512⟩,⟨(R u29 Z1474 29),(R (R Z5492 u106 106) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z7243,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3617⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4851 u8 8) u103 103),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1761,Z5620,Z1761,Z1761⟩,⟨(R u113 Z2551 113),(R Z7530 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4115 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,(R Z5019 u126 126),Z1127,Z1127⟩,⟨Z1966,Z6745,Z1966,Z1966⟩,⟨(R u60 Z2961 60),(R Z7752 u44 44),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z326,Z4520,Z326,Z326⟩,⟨Z1357,(R Z5286 u103 103),Z1357,Z1357⟩,⟨Z2217,Z6968,Z2217,Z2217⟩,⟨Z3422,(R Z7848 u64 64),Z3422,Z3422⟩⟩,⟨⟨Z545,(R Z4773 u8 8),Z545,Z545⟩,⟨(R u29 Z1507 29),(R Z5525 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2421 109),Z7278,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3654⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (R (R Z4876 u8 8) u103 103) u106 106),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨(R Z1817 u103 103),Z5675,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),Z7559,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R Z4228 u106 106),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1193,Z5211,Z1193,Z1193⟩,⟨Z1998,(R Z6811 u44 44),Z1998,Z1998⟩,⟨(R u127 Z3042 127),(R Z7775 u64 64),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z383,(R Z4563 u106 106),Z383,Z383⟩,⟨Z1408,(R Z5435 u103 103),Z1408,Z1408⟩,⟨Z2240,(R Z7067 u64 64),Z2240,Z2240⟩,Z3501⟩,⟨⟨Z564,(R Z4807 u8 8),Z564,Z564⟩,⟨(R u93 Z1582 93),(R Z5551 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2486 u80 80),(R Z7352 u64 64),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3691⟩,⟨⟨(R u84 Z923 84),Z4928,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1848,(R (R Z5725 u103 103) u106 106),Z1848,Z1848⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7622 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,(R Z3998 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4007 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),(R Z4935 u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1853,(R Z5733 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R Z7690 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4247 u126 126),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z5216,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2003,(R Z6832 u44 44),Z2003,Z2003⟩,⟨(R u60 Z3056 60),Z7782,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u88 Z395 88),(R Z4592 u103 103),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1413,Z5443,Z1413,Z1413⟩,⟨Z2286,Z7125,Z2286,Z2286⟩,Z3528⟩,⟨⟨(R u16 Z570 16),(R Z4815 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1593 93),(R (R Z5559 u103 103) u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z7359,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3715⟩⟩,⟨⟨⟨Z35,(R Z4031 u8 8),Z35,Z35⟩,⟨(R u84 Z1025 84),(R Z4972 u106 106),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1871,(R (R Z5800 u106 106) u126 126),Z1871,Z1871⟩,⟨Z2787,(R Z7712 u44 44),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z221 65),(R Z4363 u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R Z5240 u106 106),Z1304,Z1304⟩,⟨Z2074,Z6853,Z2074,Z2074⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7808,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z479,(R Z4655 u106 106),Z479,Z479⟩,⟨(R u84 Z1447 84),Z5468,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2314 109),Z7165,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3578⟩,⟨⟨Z607,(R (R Z4836 u8 8) u126 126),Z607,Z607⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),(R Z7387 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4079,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1091,Z5002,Z1091,Z1091⟩,⟨Z1949,Z6589,Z1949,Z1949⟩,⟨Z2893,Z7738,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z288 78),(R Z4462 u126 126),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1342,(R Z5266 u126 126),Z1342,Z1342⟩,⟨(R Z2157 u44 44),Z6871,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3351,(R Z7830 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z529,(R Z4741 u8 8),Z529,Z529⟩,⟨(R u93 Z1485 93),Z5511,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2382,Z7254,Z2382,Z2382⟩,Z3633⟩,⟨⟨Z750,(R Z4859 u8 8),Z750,Z750⟩,⟨Z1773,(R Z5633 u106 106),Z1773,Z1773⟩,⟨(R u113 Z2556 113),Z7540,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4203,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1160,(R Z5027 u126 126),Z1160,Z1160⟩,⟨Z1972,Z6766,Z1972,Z1972⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7760,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z334,(R Z4528 u106 106),Z334,Z334⟩,⟨Z1369,(R Z5301 u126 126),Z1369,Z1369⟩,⟨Z2223,(R Z6994 u44 44),Z2223,Z2223⟩,Z3465⟩,⟨⟨Z551,(R Z4778 u8 8),Z551,Z551⟩,⟨(R u93 Z1531 93),Z5533,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2466,(R Z7291 u64 64),Z2466,Z2466⟩,Z3674⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4884 u8 8) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,Z5708,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z7597,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4012 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z968 84),Z4956,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1858,(R Z5745 u126 126),Z1858,Z1858⟩,⟨Z2734,(R Z7696 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z176,Z4326,Z176,Z176⟩,⟨(R u88 (R u84 Z1239 84) 88),Z5224,(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R u56 Z2033 56),(R Z6838 u64 64),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u60 (R Z3076 u44 44) 60),Z7789,(R u60 (R Z3076 u44 44) 60),(R u60 (R Z3076 u44 44) 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4603,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1419,(R Z5452 u126 126),Z1419,Z1419⟩,⟨(R Z2293 u124 124),(R Z7138 u44 44),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3536⟩,⟨⟨(R u16 Z577 16),(R (R Z4819 u8 8) u106 106),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u16 Z1612 16),(R Z5566 u106 106),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u113 Z2510 113),(R Z7369 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4044 u8 8) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),Z4979,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R Z1920 u103 103),(R (R (R Z5821 u103 103) u106 106) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2806,(R (R Z7717 u44 44) u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z233 65),(R Z4395 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1316,Z5247,Z1316,Z1316⟩,⟨(R (R Z2081 u103 103) u120 120),Z6858,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u127 Z3300 127),Z7813,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z488,Z4675,Z488,Z488⟩,⟨(R u84 Z1456 84),Z5475,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2322 109),(R Z7187 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3594⟩,⟨⟨(R Z614 u80 80),(R (R Z4841 u8 8) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1723,Z5608,Z1723,Z1723⟩,⟨(R u49 Z2528 49),(R Z7394 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3765⟩⟩,⟨⟨⟨Z87,(R Z4091 u103 103),Z87,Z87⟩,⟨Z1112,Z5006,Z1112,Z1112⟩,⟨Z1954,Z6619,Z1954,Z1954⟩,⟨(R u113 Z2933 113),Z7743,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z296,Z4496,Z296,Z296⟩,⟨Z1349,(R Z5275 u126 126),Z1349,Z1349⟩,⟨(R Z2162 u44 44),Z6876,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3357,Z7834,Z3357,Z3357⟩⟩,⟨⟨Z536,(R Z4745 u8 8),Z536,Z536⟩,⟨(R u93 Z1493 93),Z5515,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2393 45),(R Z7265 u44 44),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3642⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4863 u8 8),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1789,(R Z5655 u103 103),Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z7544,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4215,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1172 u24 24),(R (R Z5034 u103 103) u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1976,Z6776,Z1976,Z1976⟩,⟨Z2999,(R Z7768 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z348 u103 103),(R Z4546 u126 126),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1380,Z5422,Z1380,Z1380⟩,⟨Z2231,Z7022,Z2231,Z2231⟩,Z3472⟩,⟨⟨Z557,(R Z4800 u8 8),Z557,Z557⟩,⟨(R u29 Z1554 29),Z5537,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2473,Z7323,Z2473,Z2473⟩,Z3680⟩,⟨⟨Z883,(R (R Z4896 u8 8) u126 126),Z883,Z883⟩,⟨Z1831,Z5712,Z1831,Z1831⟩,⟨(R u113 Z2615 113),Z7607,(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z3983 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4019 u8 8) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1016 84) 88),Z4960,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1862,(R Z5769 u106 106),Z1862,Z1862⟩,⟨(R u56 Z2750 56),(R Z7704 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u84 Z183 84),Z4334,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1254,(R Z5228 u106 106),Z1254,Z1254⟩,⟨Z2041,Z6842,Z2041,Z2041⟩,⟨(R Z3179 u64 64),(R Z7797 u44 44),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4616 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1426 60),(R Z5457 u106 106),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2299 45),Z7149,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3543⟩,⟨⟨Z593,(R Z4826 u8 8),Z593,Z593⟩,⟨(R u88 Z1647 88),(R Z5579 u126 126),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2514 113),Z7375,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4062,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1039 84),(R Z4983 u103 103),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1936,Z6017,Z1936,Z1936⟩,⟨(R u56 Z2843 56),Z7725,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4427,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1324,Z5253,Z1324,Z1324⟩,⟨(R u45 Z2089 45),(R Z6862 u64 64),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z3320,(R Z7818 u44 44),Z3320,Z3320⟩⟩,⟨⟨Z499,(R Z4703 u126 126),Z499,Z499⟩,⟨(R u29 Z1471 29),(R Z5483 u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2331 45),Z7240,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3614⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4847 u8 8) u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1751,Z5612,Z1751,Z1751⟩,⟨(R u49 Z2532 49),Z7514,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4103,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1119 u24 24),(R Z5013 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1961,(R Z6685 u64 64),Z1961,Z1961⟩,⟨(R u60 Z2950 60),(R Z7748 u44 44),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z320,Z4516,Z320,Z320⟩,⟨Z1354,Z5280,Z1354,Z1354⟩,⟨(R Z2211 u44 44),(R Z6883 u64 64),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3385,Z7844,Z3385,Z3385⟩⟩,⟨⟨Z542,(R Z4770 u8 8),Z542,Z542⟩,⟨(R u29 Z1502 29),Z5522,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7272 u44 44),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3651⟩,⟨⟨(R u16 Z784 16),(R Z4870 u8 8),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R Z1813 u103 103),(R Z5664 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),Z7552,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4222 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1184 88),(R Z5045 u126 126),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1994,(R Z6805 u64 64),Z1994,Z1994⟩,⟨(R Z3025 u63 63),Z7772,(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z352 u103 103),Z4556,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1402,Z5432,Z1402,Z1402⟩,⟨Z2237,Z7029,Z2237,Z2237⟩,Z3496⟩,⟨⟨Z561,(R Z4804 u8 8),Z561,Z561⟩,⟨(R u29 Z1565 29),Z5545,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2483 u80 80),(R Z7346 u44 44),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3686⟩,⟨⟨(R Z906 u20 20),Z4925,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1845,Z5719,Z1845,Z1845⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7612 u44 44),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,(R Z3992 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4024 u8 8) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1020 84) 88),Z4968,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1867,(R (R Z5789 u103 103) u106 106),Z1867,Z1867⟩,⟨(R Z2783 u120 120),Z7708,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u84 Z187 84),Z4350,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u93 Z1286 93),Z5236,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2052 u8 8),Z6848,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3183,(R (R Z7802 u44 44) u64 64),Z3183,Z3183⟩⟩,⟨⟨(R Z455 u77 77),(R Z4631 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u84 Z1441 84),Z5464,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2306 45),(R Z7155 u44 44),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3570⟩,⟨⟨Z600,(R (R Z4830 u8 8) u103 103),Z600,Z600⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5596 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R Z7379 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4071,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z4991,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,(R Z6291 u64 64),Z1945,Z1945⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z7733,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4442 u106 106),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1332,(R Z5260 u103 103),Z1332,Z1332⟩,⟨Z2144,(R Z6866 u44 44),Z2144,Z2144⟩,⟨Z3333,(R Z7824 u44 44),Z3333,Z3333⟩⟩,⟨⟨Z518,(R Z4737 u8 8),Z518,Z518⟩,⟨(R u29 Z1477 29),(R Z5497 u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R Z7247 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3618⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4852 u8 8) u106 106),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R Z1762 u106 106),(R Z5623 u126 126),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2552 113),Z7531,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4194,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1133 88),(R Z5021 u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1967,(R Z6747 u64 64),Z1967,Z1967⟩,⟨(R u60 Z2962 60),(R (R Z7753 u44 44) u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z328,(R Z4522 u103 103),Z328,Z328⟩,⟨Z1359,(R (R Z5290 u103 103) u126 126),Z1359,Z1359⟩,⟨Z2218,Z6982,Z2218,Z2218⟩,Z3427⟩,⟨⟨Z546,(R Z4774 u8 8),Z546,Z546⟩,⟨(R u29 Z1509 29),Z5526,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7280,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3656⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R (R Z4877 u8 8) u103 103),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1818,(R Z5678 u126 126),Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z7580,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3875⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4234,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1200,Z5212,Z1200,Z1200⟩,⟨Z1999,(R Z6817 u64 64),Z1999,Z1999⟩,⟨(R u127 Z3043 127),(R Z7776 u44 44),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4572,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1409,(R Z5436 u106 106),Z1409,Z1409⟩,⟨Z2241,Z7087,Z2241,Z2241⟩,Z3503⟩,⟨⟨Z565,(R Z4808 u8 8),Z565,Z565⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5552 u106 106),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2487 u80 80),Z7354,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3707⟩,⟨⟨Z934,(R Z4929 u103 103),Z934,Z934⟩,⟨Z1849,(R Z5726 u103 103),Z1849,Z1849⟩,⟨Z2681,Z7623,Z2681,Z2681⟩,(R Z3999 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28614 ok28614)
