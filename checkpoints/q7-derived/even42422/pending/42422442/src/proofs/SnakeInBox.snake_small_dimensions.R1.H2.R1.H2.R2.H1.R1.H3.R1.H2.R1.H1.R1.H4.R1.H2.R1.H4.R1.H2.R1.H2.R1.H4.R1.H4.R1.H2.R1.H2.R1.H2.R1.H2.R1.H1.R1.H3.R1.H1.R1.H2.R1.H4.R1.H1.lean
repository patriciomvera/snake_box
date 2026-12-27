import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s37901 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 8707755005684329529380) (lf 57349)) (node (lf 1368103) (lf 864790088998453300) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 16107044948) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1130534360165761072) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13355901063) (lf 3506491) (lf 8781713125362212110384) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 1144052852273938499) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5167996939) (lf 9371756733043346669614) (lf 5167996939) (lf 5167996939)) (node (lf 59930564993069) (lf 9002686722688942260232) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 792713258540826760) (lf 3244399) (lf 9003074085033454960744) (lf 792713258540826760)) (node (lf 64325255864357) (lf 1008923973939626070) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995510293) (lf 9371954895824997842998) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419363505) (lf 9076590795872761413646) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31337759301641) (lf 10939990040) (lf 31337759301641) (lf 31337759301641)) (node (lf 11511056563710617616408) (lf 9371864807339775852568) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2056415) (lf 1130533257969762312) (lf 2056415) (lf 2056415)) (node (lf 1693418338862825560) (lf 8707691947592964833302) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1335431) (lf 3424531) (lf 9076770951952484466724) (lf 1335431)) (node (lf 11745468587) (lf 100061195821110) (lf 11745468587) (lf 11745468587)) (node (lf 581699) (lf 8855220876281263800364) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 1130531062973005892) (lf 16443613413) (lf 16443613413))) (node (node (lf 10268844169) (lf 3260743) (lf 1044936275599687736) (lf 10268844169)) (node (lf 131403384938639) (lf 12214992950) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 7527091336166825705524) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167084) (lf 140746615816200) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 945853788350218387) (lf 3219847) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 103915996881045) (lf 6420241640352802766872) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215052822) (lf 8855446067257749012544) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880275) (lf 6493992585651732906004) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094462601) (lf 963877532842246168) (lf 101715094462601) (lf 101715094462601)) (node (lf 417835) (lf 95669054717996) (lf 417835) (lf 417835)) (node (lf 1810637) (lf 1130538755796418572) (lf 1810637) (lf 1810637)) (node (lf 141304224719085) (lf 9076861016248450646038) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 140748629082150) (lf 2483200005)) (node (lf 90673421238057828838834188) (lf 1135014321366990912) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758931077) (lf 864785692092792876) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 138004682096720) (lf 6912794663) (lf 6912794663))) (node (node (lf 1207006482449645572) (lf 3490133) (lf 1153055657374416952) (lf 1207006482449645572)) (node (lf 97318524526737) (lf 918829991159496750) (lf 97318524526737) (lf 97318524526737)) (node (lf 1062970472097464460) (lf 1008905279020630068) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735783) (lf 7969732107153134878732) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12147925125) (lf 89620399390744) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730989123407855654) (lf 7895990173451506008088) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 9372026965513663807564) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138554908639412) (lf 9002893894868871446548) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14765490324) (lf 13691543628) (lf 14765490324) (lf 14765490324)) (node (lf 4362575917) (lf 138550143057966) (lf 4362575917) (lf 4362575917)) (node (lf 6510338137) (lf 1130537656821645332) (lf 6510338137) (lf 6510338137)) (node (lf 141304358887647) (lf 6789194542823244169252) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 1153030368069730352) (lf 2617319431)) (node (lf 6936768500368374268044) (lf 131948912214083) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13356277897) (lf 9298122878036193493036) (lf 13356277897) (lf 13356277897)) (node (lf 16175145189) (lf 1099008059705819244) (lf 16175145189) (lf 16175145189))) (node (node (lf 7527046280383705464964) (lf 3440993) (lf 1099005860212703312) (lf 7527046280383705464964)) (node (lf 3691421747) (lf 1135007171320184886) (lf 3691421747) (lf 3691421747)) (node (lf 184724396580940) (lf 8265006136212335362102) (lf 184724396580940) (lf 184724396580940)) (node (lf 62129856946225) (lf 1153055654421626892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118209782145171) (lf 107215269789760) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 7896026202248525037592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272217) (lf 9372026971011221946454) (lf 15101272217) (lf 15101272217)) (node (lf 1144050111280365782) (lf 9002749780780306956310) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1466531) (lf 878300894926897196) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 138550679928886) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 1130512369261789222) (lf 843843) (lf 843843)) (node (lf 141303419248833) (lf 8707691955289546227748) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 548869) (lf 3227913) (lf 1153030367264423972) (lf 548869)) (node (lf 88859811120685952352403462) (lf 107214463991860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744825) (lf 131955757547606) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047258181) (lf 1130512370469748792) (lf 7047258181) (lf 7047258181))) (node (node (lf 1188963496369373188) (lf 3408193) (lf 9003083061446384140336) (lf 1188963496369373188)) (node (lf 131403519221931) (lf 810731505474502680) (lf 131403519221931) (lf 131403519221931)) (node (lf 1925323) (lf 7527136368864564609070) (lf 1925323) (lf 1925323)) (node (lf 68726792233005) (lf 8560081958509419560968) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96766755192968) (lf 3457393) (lf 9076897092324469669996) (lf 96766755192968)) (node (lf 93091568025198314593337364) (lf 94568200896536) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 8265060184905422045248) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419314353) (lf 9002839848374808018958) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 3825410069) (lf 810731500307120152) (lf 3825410069) (lf 3825410069)) (node (lf 106115288703129) (lf 1134990677303263256) (lf 106115288703129) (lf 106115288703129)) (node (lf 1126021967398977738) (lf 1130484879725854732) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1024123) (lf 8560172038198548529174) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597579) (lf 3227927) (lf 9003056033251550101540) (lf 1597579)) (node (lf 15772016811) (lf 1135007172595253302) (lf 15772016811) (lf 15772016811)) (node (lf 1630403) (lf 810742496564248620) (lf 1630403) (lf 1630403)) (node (lf 16443547813) (lf 1130538759554515012) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 3391821) (lf 140749837041720) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 14362476630) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947084) (lf 9297978767246163886132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007367613317292) (lf 9003074032256896827400) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46732801122323) (lf 3441021) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 7527046284777389129752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 9372026958916594040896) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566579) (lf 738671708118220820) (lf 8389566579) (lf 8389566579))) (node (node (lf 119307280490633) (lf 1134990677303123992) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548467) (lf 11543412780) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 1130512367651176462) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345000124) (lf 6494001601647080685604) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 9003074048749571244070) (lf 10000343173)) (node (lf 130304007577771) (lf 112155823800387) (lf 130304007577771) (lf 130304007577771)) (node (lf 1468220762288046086) (lf 9298023798844391161900) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 15638257831) (lf 1130531064315183192) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787531) (lf 3424599) (lf 9003074065242245660740) (lf 112709673787531)) (node (lf 132503030849681) (lf 1144009972528431150) (lf 132503030849681) (lf 132503030849681)) (node (lf 16040681615) (lf 8265105214304626065460) (lf 16040681615) (lf 16040681615)) (node (lf 16175194287) (lf 9076536751577721241612) (lf 16175194287) (lf 16175194287))) (node (node (lf 3691192343) (lf 1179715) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957911) (lf 6715425574329711493144) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 1135024762163740756) (lf 48934106603545) (lf 48934106603545)) (node (lf 7986896951) (lf 9076861015148939018260) (lf 7986896951) (lf 7986896951))) (node (node (lf 4228046863) (lf 14362632278) (lf 4228046863) (lf 4228046863)) (node (lf 8389107757) (lf 12080283700) (lf 8389107757) (lf 8389107757)) (node (lf 141302345490649) (lf 882787998591647766) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445881521099733975230) (lf 7969786163542802956324) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4764852231) (lf 3391797) (lf 1098975073886928944) (lf 4764852231)) (node (lf 8707709974640019669132) (lf 139651063988308) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638143173) (lf 9371954890327439704108) (lf 15638143173) (lf 15638143173)) (node (lf 109412288176133265261412394) (lf 1130537662861443182) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 96216999387275) (lf 3162467) (lf 1108015258624950352) (lf 96216999387275)) (node (lf 16308936883) (lf 1008911879311720512) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 7896125297933001785398) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 6493992582353198022670) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870386017198226) (lf 9664364611) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9076653869361651826838) (lf 9371765728147973521432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 9372081019704308629600) (lf 761931) (lf 761931)) (node (lf 1144050110474928310) (lf 9076545764274534137878) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10773132750418740527108) (lf 918841537910636588) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516151) (lf 123158187999296) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 1130533259983028262) (lf 1990885) (lf 1990885)) (node (lf 9482770506746634698944) (lf 7305793448880598712356) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 548883) (lf 3522827) (lf 1071946878650286116) (lf 548883)) (node (lf 1035927981531652258) (lf 1008905279020490804) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 141300197695665) (lf 139653010145376) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693605) (lf 1130533261190987832) (lf 7315693605) (lf 7315693605))) (node (node (lf 145137145552902) (lf 3195205) (lf 1153056756349190192) (lf 145137145552902)) (node (lf 105015240155279) (lf 83572548075544) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928820162635) (lf 9298023799943902789678) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127639725) (lf 7231952413996934955016) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3422740499) (lf 3391859) (lf 1153056760912593012) (lf 3422740499)) (node (lf 134702591025331) (lf 105563317338136) (lf 134702591025331) (lf 134702591025331)) (node (lf 1761367) (lf 1008911876090396736) (lf 1761367) (lf 1761367)) (node (lf 1153054011731804336) (lf 9076770939857856561166) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 3825410057) (lf 864780748853870616) (lf 3825410057) (lf 3825410057)) (node (lf 105565532897432) (lf 9298122867041077215256) (lf 105565532897432) (lf 105565532897432)) (node (lf 8389402717) (lf 1130511268005314572) (lf 8389402717) (lf 8389402717)) (node (lf 2056435) (lf 8707836062781040951318) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1089541) (lf 3359007) (lf 9076897052742051069988) (lf 1089541)) (node (lf 24741897609229) (lf 918841539252813888) (lf 24741897609229) (lf 24741897609229)) (node (lf 55531042086981) (lf 9297969755648862617644) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986815079) (lf 1130533262130511942) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 3178833) (lf 8781695115361749106744) (lf 11476770955)) (node (lf 35737416622125) (lf 17046831230) (lf 35737416622125) (lf 35737416622125)) (node (lf 112713566560397) (lf 9371810779537410097204) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291503) (lf 6051198665889813790732) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182981044251920580612) (lf 3359103) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424645268) (lf 8855211858086892765208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164759) (lf 1080976068271833164) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852433461) (lf 7969786154746709934100) (lf 7852433461) (lf 7852433461))) (node (node (lf 972861642219094152) (lf 11544059948) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564843) (lf 138550008840236) (lf 1564843) (lf 1564843)) (node (lf 1040479) (lf 1130500273425743892) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529118) (lf 747687703466000420) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11074117765) (lf 3375405) (lf 7969822198936891752496) (lf 11074117765)) (node (lf 103915728511141) (lf 1080976073842098252) (lf 103915728511141) (lf 103915728511141)) (node (lf 1892551) (lf 8855355984270085161004) (lf 1892551) (lf 1892551)) (node (lf 16577781959) (lf 1130538760896692312) (lf 16577781959) (lf 16577781959))) (node (node (lf 95117487743109) (lf 3359067) (lf 140750776565830) (lf 95117487743109)) (node (lf 132504104607889) (lf 98965710864436) (lf 132504104607889) (lf 132504104607889)) (node (lf 130856783528134) (lf 8855446060660679245876) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114718439) (lf 8707691942095406694412) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838659591) (lf 107214061830190) (lf 5838659591) (lf 5838659591)) (node (lf 135802505339063) (lf 7896017195049270280216) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510288981) (lf 1144037459110920276) (lf 6510288981) (lf 6510288981)) (node (lf 7986667575) (lf 6789140491931134230550) (lf 7986667575) (lf 7986667575))) (node (node (lf 794689) (lf 16107462768) (lf 794689) (lf 794689)) (node (lf 16980123837) (lf 138550545711156) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942040) (lf 90168208523300) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 141304359002337) (lf 9002803831672416895012) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9002983982254581809200) (lf 9597689991)) (node (lf 26941189316623) (lf 1144031966183538774) (lf 26941189316623) (lf 26941189316623)) (node (lf 127557845958852) (lf 6715425586424339398702) (lf 127557845958852) (lf 127557845958852)) (node (lf 16040943819) (lf 140754334695542) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745239183) (lf 3211625) (lf 9003056061838852423768) (lf 11745239183)) (node (lf 8929043885775664726162) (lf 112159850397772) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 1008906378532257846) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488510992464) (lf 738668409583337486) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253401) (lf 123154966773827) (lf 1253401) (lf 1253401)) (node (lf 31339772813337) (lf 8265006119719660945432) (lf 31339772813337) (lf 31339772813337)) (node (lf 1007699) (lf 1130494775062216712) (lf 1007699) (lf 1007699)) (node (lf 7986913337) (lf 8707655918795945803798) (lf 7986913337) (lf 7986913337))) (node (node (lf 99517413499013) (lf 1008900885470511148) (lf 99517413499013) (lf 99517413499013)) (node (lf 1040447) (lf 13690896460) (lf 1040447) (lf 1040447)) (node (lf 1990887) (lf 140754334040102) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 8707745998485074772004) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 8560262117887677497380) (lf 1204357)) (node (lf 1400875) (lf 1135014320561684532) (lf 1400875) (lf 1400875)) (node (lf 1153027620231151792) (lf 7084333445201925619756) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15906709733) (lf 891820486613844036) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268778631) (lf 3342661) (lf 7969885253729721565240) (lf 10268778631)) (node (lf 131403384971431) (lf 1134990678645768216) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132727140421) (lf 8265105211006091182126) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104396091565) (lf 1153022668803866632) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013707411) (lf 3424633) (lf 12013707411) (lf 12013707411)) (node (lf 134702859493557) (lf 123155503644696) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 8265105220901695832128) (lf 65426780905495) (lf 65426780905495)) (node (lf 111830139851395719213236274) (lf 1153051256509267982) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 84628054252196339615170568) (lf 918841536568459288) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 499755) (lf 9371954879332323426328) (lf 499755) (lf 499755)) (node (lf 15101305037) (lf 1130531059214909452) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 1153040261929697302) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4630585349) (lf 3211553) (lf 8707691956389057855526) (lf 4630585349)) (node (lf 59926403915789) (lf 963877535526600768) (lf 59926403915789) (lf 59926403915789)) (node (lf 11953940561512599404548) (lf 8264961094718503436332) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 140754334302278) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3375445) (lf 1153051259327840312) (lf 1155085)) (node (lf 1369155862660497452) (lf 1080958478233501740) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 130305886822541) (lf 8855355988668131672116) (lf 130305886822541) (lf 130305886822541)) (node (lf 13503584177088541540398) (lf 6789140486433576091660) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 99516071190675) (lf 3473791) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 6715398552731947221016) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 9371909871923351961676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138554908754148) (lf 828743700665794580) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12684796045) (lf 12215148598) (lf 12684796045) (lf 12684796045)) (node (lf 2056363) (lf 112161863598126) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 137998642053140) (lf 1827031) (lf 1827031)) (node (lf 115457101795695841518534718) (lf 8781397866791225835556) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3506477) (lf 9002839867066505691184) (lf 13221798021)) (node (lf 130304812916909) (lf 117660831105108) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430036103) (lf 1080958476085788716) (lf 14430036103) (lf 14430036103)) (node (lf 1908841) (lf 1130534363923857512) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3490139) (lf 1153051260267364422) (lf 112711552868493)) (node (lf 8855301943827497320592) (lf 864791193677463606) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 130856783495310) (lf 9372026952319524274228) (lf 130856783495310) (lf 130856783495310)) (node (lf 9372026984762366017710) (lf 9002983962463372509196) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118207768879251) (lf 100066498052150) (lf 118207768879251) (lf 118207768879251)) (node (lf 100617327796375) (lf 9371756720948718764056) (lf 100617327796375) (lf 100617327796375)) (node (lf 12691792317210438565912) (lf 8855446079352376918102) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 140204310421687) (lf 7969732112650693017622) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 319523) (lf 17046986878) (lf 319523) (lf 319523)) (node (lf 1548461) (lf 12214501430) (lf 1548461) (lf 1548461)) (node (lf 843877) (lf 140754334023716) (lf 843877) (lf 843877)) (node (lf 141304358772929) (lf 7305739405685070168100) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 10134610055) (lf 3277113) (lf 8781695110963702595632) (lf 10134610055)) (node (lf 25841409253391) (lf 1144037459110920259) (lf 25841409253391) (lf 25841409253391)) (node (lf 127557845958792) (lf 7896017207143898185774) (lf 127557845958792) (lf 127557845958792)) (node (lf 1941613) (lf 9002677715489687502856) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 3359083) (lf 9076897081329353392216) (lf 79724190736521)) (node (lf 29140480991253) (lf 1144026465202847820) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 8265105215404137693238) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363565) (lf 8781388847497343172622) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 48929945346069) (lf 138551552508028) (lf 48929945346069) (lf 48929945346069)) (node (lf 35737953542169) (lf 918817892505059352) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 1130512367248523272) (lf 1810635) (lf 1810635)) (node (lf 7852597337) (lf 7305739397988488773654) (lf 7852597337) (lf 7852597337))) (node (node (lf 1026919682631049378) (lf 1135014320024813612) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292335) (lf 138552156323916) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 138000521101360) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 1153029267752779812) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 8781541981979301953572) (lf 90117)) (node (lf 10846928735012479320070) (lf 878307492533633076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4362543153) (lf 16912449620) (lf 4362543153) (lf 4362543153)) (node (lf 1876069) (lf 1130537658700693552) (lf 1876069) (lf 1876069))) (node (node (lf 13356032135) (lf 3522875) (lf 9003074054247129382960) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 10201727000) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679563) (lf 7896026214343152943150) (lf 1679563) (lf 1679563)) (node (lf 68727060930637) (lf 6493992579054663139336) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 79724123619464) (lf 3285391) (lf 9076861061328427384936) (lf 79724123619464)) (node (lf 64325255864341) (lf 1135039057157390448) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 9372080996614564446262) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347177) (lf 7969822180245194080270) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 48929945346057) (lf 13087473688) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288719541) (lf 963853888913047576) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 1130534357481406472) (lf 1728715) (lf 1728715)) (node (lf 1693418338862694456) (lf 8781478923887937257494) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1597575) (lf 3195157) (lf 1153040262869221412) (lf 1597575)) (node (lf 11611234443) (lf 963877534855512118) (lf 11611234443) (lf 11611234443)) (node (lf 614467) (lf 6715425585324827770924) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 1130533261996294212) (lf 15906676933) (lf 15906676933))) (node (node (lf 684626317392527492) (lf 3293511) (lf 1062950674377605176) (lf 684626317392527492)) (node (lf 7010555477762724118670) (lf 12886081600) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 819754093865517108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855504637150434525356) (lf 1153040260990173192) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 6641602569237720039448) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311441748167) (lf 9298167925027583557696) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880243) (lf 6789140490831622602772) (lf 16577880243) (lf 16577880243))) (node (node (lf 119307280507017) (lf 1008889885857701912) (lf 119307280507017) (lf 119307280507017)) (node (lf 1007667) (lf 98967589650476) (lf 1007667) (lf 1007667)) (node (lf 2072797) (lf 1130493675953225742) (lf 2072797) (lf 2072797)) (node (lf 141304224719069) (lf 1153051257046138902) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 8707836071577133973542) (lf 4630683653)) (node (lf 90673421238059478307602444) (lf 1144019866924638272) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1026932878448541828) (lf 7896071249239915102252) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040927463) (lf 138005084799056) (lf 16040927463) (lf 16040927463))) (node (node (lf 9887797121270128132100) (lf 3539285) (lf 1044942872669454404) (lf 9887797121270128132100)) (node (lf 132503030849709) (lf 95667175981102) (lf 132503030849709) (lf 132503030849709)) (node (lf 8707854107422429315212) (lf 1080962874132299828) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 8560027917512914272268) (lf 16175194343) (lf 16175194343))) (node (node (lf 810731505810817156) (lf 83572547936280) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 8855220865286147522584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 9372081008709192351820) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 9002983966861419020308) (lf 2023543) (lf 2023543))) (node (node (lf 14765490316) (lf 13691805772) (lf 14765490316) (lf 14765490316)) (node (lf 8389140541) (lf 139649654702126) (lf 8389140541) (lf 8389140541)) (node (lf 6510338129) (lf 1130538756333289492) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887615) (lf 7231916400593078714404) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4764803079) (lf 3309873) (lf 1044931877553176624) (lf 4764803079)) (node (lf 8707709976289488486564) (lf 138546787287107) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638143175) (lf 9371909854331165917228) (lf 15638143175) (lf 15638143175)) (node (lf 131957033582820) (lf 1130537662727225452) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1171471) (lf 3473761) (lf 140753058463824) (lf 1171471)) (node (lf 3557187603) (lf 1144014370574942262) (lf 3557187603) (lf 3557187603)) (node (lf 184725470322764) (lf 9298023804341949300790) (lf 184725470322764) (lf 184725470322764)) (node (lf 62129856913489) (lf 6051198666989325418510) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145159) (lf 112161125957708) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 8264961083723387158552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687640) (lf 9372081014206750490710) (lf 123159866687640) (lf 123159866687640)) (node (lf 1144050111280365750) (lf 9076536757075279380502) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1351717) (lf 819749694678155308) (lf 1351717) (lf 1351717)) (node (lf 532543) (lf 112163071557696) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 137999850012710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1157564759124345056) (lf 9002839860469435924516) (lf 1157564759124345056) (lf 1157564759124345056))))) (node (node (node (node (lf 286727) (lf 3260681) (lf 972867685371740196) (lf 286727)) (node (lf 100617059360903) (lf 963869282075697204) (lf 100617059360903) (lf 100617059360903)) (node (lf 141300197744817) (lf 138552827412566) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258149) (lf 138001057972280) (lf 7047258149) (lf 7047258149))) (node (node (lf 1188963496369373188) (lf 3522881) (lf 9076870037741356564528) (lf 1188963496369373188)) (node (lf 105015240155303) (lf 819738704729260056) (lf 105015240155303) (lf 105015240155303)) (node (lf 1663115) (lf 864786791604420654) (lf 1663115) (lf 1663115)) (node (lf 110016382146554406048989228) (lf 8707655911099364409352) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96766755176584) (lf 3482023) (lf 1153055660864077932) (lf 96766755176584)) (node (lf 93091568025196665124454420) (lf 95667712540696) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974708232082422267924) (lf 9298077853035035983936) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153054011731837160) (lf 9076626824669780443150) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5972893717) (lf 878300893584719896) (lf 5972893717) (lf 5972893717)) (node (lf 105565532897460) (lf 1143997876692221976) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810525) (lf 1130494775330652172) (lf 1810525) (lf 1810525)) (node (lf 1040507) (lf 1062931982679932950) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1335443) (lf 3277079) (lf 9076843009546522525732) (lf 1335443)) (node (lf 8633859947400709554314) (lf 1135007169977540662) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663171) (lf 7896017206044386557996) (lf 1663171) (lf 1663171)) (node (lf 15369543845) (lf 140754334285892) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033287691) (lf 3440973) (lf 9002983986652628320312) (lf 5033287691)) (node (lf 8781505959783715618958) (lf 15033565280) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939107644646129676) (lf 864790090139303988) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 9076861008551869251592) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 3473789) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 774702704428941336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 9372081002112122585152) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852679221) (lf 7969732111551181389844) (lf 7852679221) (lf 7852679221))) (node (node (lf 119309428007061) (lf 1135014318682636312) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548459) (lf 117659287601196) (lf 1548459) (lf 1548459)) (node (lf 794719) (lf 1130522263255973902) (lf 794719) (lf 794719)) (node (lf 9445872513899808129212) (lf 6789149506826970382372) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 9076861025044543668262) (lf 11074084997)) (node (lf 95119232770189) (lf 112163272949836) (lf 95119232770189) (lf 95119232770189)) (node (lf 1468229558381068294) (lf 9371810775139363586092) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16577847527) (lf 1130533263338471512) (lf 16577847527) (lf 16577847527))) (node (node (lf 11610988683) (lf 3490135) (lf 9076861041537218084932) (lf 11610988683)) (node (lf 106114751766673) (lf 819754097892048948) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966907023) (lf 8855401024664405458996) (lf 14966907023) (lf 14966907023)) (node (lf 17114718443) (lf 1153011673955860492) (lf 17114718443) (lf 17114718443))) (node (node (lf 5838675991) (lf 1597584) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669491) (lf 7084360455804573614104) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288983) (lf 1144031961552699476) (lf 6510288983) (lf 6510288983)) (node (lf 8523800663) (lf 1153051256911921172) (lf 8523800663) (lf 8523800663))) (node (node (lf 1288081174635397134) (lf 15033720928) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 12953559221) (lf 117659824472116) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 1130512368188047382) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099197104318) (lf 8560081973902582349860) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617434119) (lf 3424565) (lf 140749300170800) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 1135024762163740739) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564237449) (lf 9298239971626505338924) (lf 14564237449) (lf 14564237449)) (node (lf 16040960235) (lf 1130538762373087342) (lf 16040960235) (lf 16040960235))) (node (node (lf 9731956875) (lf 3195235) (lf 140753326932048) (lf 9731956875)) (node (lf 12282388627) (lf 1080969473349779520) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 8265060179407863906358) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695729) (lf 6789140487533087719438) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7896026202252887867526) (lf 13087408212) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 7527136356769936703512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 9372081028500401651824) (lf 778323) (lf 778323)) (node (lf 9372058511608756486326) (lf 6789194535126662774806) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10773348923200854310916) (lf 94563637682220) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341879) (lf 131954281152576) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 1130534359494672422) (lf 1876163) (lf 1876163)) (node (lf 1157564758318907584) (lf 882795692287361060) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 1098968476817162276) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1080962877555081268) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 869299194305118384) (lf 138554572243056) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7852564549) (lf 1130534360702631992) (lf 7852564549) (lf 7852564549))) (node (node (lf 145137145552900) (lf 3227973) (lf 882806687403638840) (lf 145137145552900)) (node (lf 131404458762415) (lf 963853892805378072) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535388921869) (lf 918829987132964910) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091621) (lf 8707691939896383438856) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5570224147) (lf 3252619) (lf 5570224147) (lf 5570224147)) (node (lf 134702322573461) (lf 112160387203096) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 1080969471202066496) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153054011597586608) (lf 1153040261392826382) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5972893705) (lf 864774695835664408) (lf 5972893705) (lf 5972893705)) (node (lf 105565532881048) (lf 9371909843336049639448) (lf 105565532881048) (lf 105565532881048)) (node (lf 6241820749) (lf 1130512367516958732) (lf 6241820749) (lf 6241820749)) (node (lf 2056427) (lf 8781623039076013375510) (lf 2056427) (lf 2056427)))) (node (node (node (lf 872488965) (lf 3408159) (lf 1153056755543883812) (lf 872488965)) (node (lf 26941055082509) (lf 105558753960000) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734412128261) (lf 9371756731943835041836) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274567) (lf 1130534361642156102) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3211601) (lf 9003056044246666379320) (lf 13624254603)) (node (lf 62125695688749) (lf 783720902826508332) (lf 62125695688749) (lf 62125695688749)) (node (lf 130305886871693) (lf 918833285667848244) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503584177088541573222) (lf 6051207673089068548108) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 83418980840614172431630340) (lf 3383707) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 9297933715856727310360) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 1135019264605585484) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 8560081965106489327636) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 972878684850667668) (lf 13087637548) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056383) (lf 139649520484396) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 1130504671472320532) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544902529086) (lf 7969741127546529169444) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 8560118009296671146032) (lf 13221601413)) (node (lf 97318390243469) (lf 1135019264605519939) (lf 97318390243469) (lf 97318390243469)) (node (lf 1630343) (lf 9371864818334892130348) (lf 1630343) (lf 1630343)) (node (lf 16577781927) (lf 140751984877656) (lf 16577781927) (lf 16577781927))) (node (node (lf 112709673787525) (lf 3391835) (lf 1153040265150922822) (lf 112709673787525)) (node (lf 864788446912544912) (lf 1080962876280012852) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122059348295822) (lf 9298167918430513791028) (lf 122059348295822) (lf 122059348295822)) (node (lf 140203773452463) (lf 9002839847275296391180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838921751) (lf 98966986424372) (lf 5838921751) (lf 5838921751)) (node (lf 101717107859607) (lf 8264952076524132401176) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332377) (lf 1135039055815114836) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826975260727) (lf 7231862349700968775702) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6510092313) (lf 16107724912) (lf 6510092313) (lf 6510092313)) (node (lf 12685058221) (lf 139650057355316) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 137999715794980) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002305) (lf 9076590807967389319204) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 9076770958549554233392) (lf 10134560903)) (node (lf 61026184060967) (lf 1080987063388209187) (lf 61026184060967) (lf 61026184060967)) (node (lf 118760544960648) (lf 7084360467899201519662) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040943787) (lf 6789068426640514777096) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3228009) (lf 9003074076237361938520) (lf 11745222795)) (node (lf 1482805) (lf 1008918476381487180) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 1080963973643927606) (lf 16309182611) (lf 16309182611)) (node (lf 13577312605488510992432) (lf 7969732108252646506510) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1677910037) (lf 131952335257712) (lf 1677910037) (lf 1677910037)) (node (lf 3825655861) (lf 8855301930079440338968) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844770111562) (lf 1130500272620437512) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 7986815065) (lf 9076590800270807924758) (lf 7986815065) (lf 7986815065))) (node (node (lf 125906229502117) (lf 1008900880973979692) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575607) (lf 117661435084876) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 1130504673351368752) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 8781532974780047196196) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 8707836070477622345764) (lf 1597573)) (node (lf 3154485291) (lf 1144013269854871604) (lf 3154485291) (lf 3154485291)) (node (lf 1153027620231119024) (lf 7527055302971760164908) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 1130512371275055172) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 3162439) (lf 8707755016679445807160) (lf 84122371432581)) (node (lf 131403384971407) (lf 1143997877900525592) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 9371909855430677545006) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057627309) (lf 8560172030501967134728) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 131951596797976) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 8855401031261475225664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577896691) (lf 6051207677487115059220) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122774184073) (lf 83568521404440) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007677) (lf 9298239960631389061144) (lf 1007677) (lf 1007677)) (node (lf 16980386013) (lf 1130533258238197772) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 8781695096670051434518) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1409392645) (lf 3244321) (lf 9002839861568947552294) (lf 1409392645)) (node (lf 90673421238059478307651620) (lf 1008911876090257472) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 11953940565910645915652) (lf 9297978762848117375020) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 138003205521488) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217674763) (lf 3391829) (lf 9003083065844430651448) (lf 42334217674763)) (node (lf 1369155863667154990) (lf 810743600102408238) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1062970472097464516) (lf 9298077846437966217268) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735787) (lf 7231862344203410636812) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12147925139) (lf 3506559) (lf 12147925139) (lf 12147925139)) (node (lf 30239992635415) (lf 7084333434206809341976) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 8855446073854818779212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 8707691946493453205524) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14832279693) (lf 12886237248) (lf 14832279693) (lf 14832279693)) (node (lf 1126004373065187498) (lf 117659421818926) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 17114587351) (lf 1130522263658627092) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953199) (lf 9002758795676143108132) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1105927) (lf 3359023) (lf 9076626843361478115376) (lf 1105927)) (node (lf 130304007577741) (lf 123156241842260) (lf 130304007577741) (lf 130304007577741)) (node (lf 15503777927) (lf 1144008871808499756) (lf 15503777927) (lf 15503777927)) (node (lf 7584161895) (lf 1130537662458789992) (lf 7584161895) (lf 7584161895))) (node (node (lf 11610988677) (lf 3318163) (lf 1098997064119550032) (lf 11610988677)) (node (lf 1080969475564880016) (lf 918834389206007862) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1071978770662473870) (lf 9372080995515052818484) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974385) (lf 9003074034455920082956) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834823) (lf 100065222352950) (lf 100615582834823) (lf 100615582834823)) (node (lf 135801968418983) (lf 7084369463003828371480) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272279) (lf 9298167937122211463254) (lf 15101272279) (lf 15101272279)) (node (lf 140204310323415) (lf 8560027923010472411158) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351843) (lf 17047249022) (lf 1351843) (lf 1351843)) (node (lf 16980091053) (lf 117659958689846) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 1130500274633703462) (lf 876645) (lf 876645)) (node (lf 141304224686305) (lf 828752496758816804) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 9003056039848619868208) (lf 11208351879)) (node (lf 34637770711055) (lf 1135039058432458864) (lf 34637770711055) (lf 34637770711055)) (node (lf 127557845942408) (lf 8264952088618760306734) (lf 127557845942408) (lf 127557845942408)) (node (lf 68727060930667) (lf 6789077433839769534472) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 97316511015053) (lf 3244397) (lf 1153055659521900632) (lf 97316511015053)) (node (lf 64324987412517) (lf 131951059927124) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 8855401025763917086774) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107185) (lf 9002749776382260445198) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1677910025) (lf 139648916652158) (lf 1677910025) (lf 1677910025)) (node (lf 4362543157) (lf 7896125281440327368728) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 137997836746760) (lf 2056413) (lf 2056413)) (node (lf 7852597305) (lf 828744800177422358) (lf 7852597305) (lf 7852597305))) (node (node (lf 1026915284114751620) (lf 1144008871808360492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 17114325175) (lf 139651667968076) (lf 17114325175) (lf 17114325175)) (node (lf 1925283) (lf 1130522265537675312) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 891802891542118436) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 9002902910864219226148) (lf 155653)) (node (lf 10847144907794593103878) (lf 918841538447507508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11806208975238779568176) (lf 17046683732) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315726437) (lf 1130538758212337712) (lf 7315726437) (lf 7315726437))) (node (node (lf 7305658333200028598407) (lf 3350935) (lf 9076861030542101807152) (lf 7305658333200028598407)) (node (lf 97318524510375) (lf 774702708455473176) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 8264961095818015064110) (lf 15772262603) (lf 15772262603)) (node (lf 68727060930605) (lf 738665111048454152) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 792713258540826760) (lf 3342703) (lf 1153051262549065832) (lf 792713258540826760)) (node (lf 64324987297813) (lf 1144046256412147824) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 918839882737614912) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 8560117990604973473806) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 48932092846103) (lf 878296495538143256) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107974297) (lf 1008889885857841176) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056403) (lf 1130537656016338952) (lf 2056403) (lf 2056403)) (node (lf 1693418338057388088) (lf 9002839852772854530070) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1204363) (lf 3277077) (lf 8707908128071660404772) (lf 1204363)) (node (lf 15772000427) (lf 1008906383028650038) (lf 15772000427) (lf 15772000427)) (node (lf 680003) (lf 7084360466799689891884) (lf 680003) (lf 680003)) (node (lf 15906676901) (lf 1130534361507938372) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 3342663) (lf 1071957873766563896) (lf 1138699)) (node (lf 8781505959783715651750) (lf 13691387980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 7896026217641687826484) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298240007368015970476) (lf 8707908112678497615880) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 29138736029715) (lf 3391869) (lf 29138736029715) (lf 29138736029715)) (node (lf 134702322458773) (lf 6715389545532692463640) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 9371954901322555981888) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056519836713138) (lf 7231862348601457147924) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 119309428007063) (lf 1080947480969371672) (lf 119309428007063) (lf 119309428007063)) (node (lf 11585104751533025017898) (lf 100067101294636) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826911) (lf 882783600545136654) (lf 1826911) (lf 1826911)) (node (lf 141304224719037) (lf 9076897045045469675542) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 9002983976757023670310) (lf 4630814725)) (node (lf 97318390292645) (lf 1144021520621748288) (lf 97318390292645) (lf 97318390292645)) (node (lf 1630279) (lf 8265006130714777223212) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 138005219033168) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731940491) (lf 3359063) (lf 1062957271447371844) (lf 9731940491)) (node (lf 106114751783057) (lf 1080959577745129518) (lf 106114751783057) (lf 106114751783057)) (node (lf 1062970472097415308) (lf 1135006070466052148) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114734831) (lf 8707601870102859120652) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 107212585435160) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 9297942723055982067736) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 1008923970718318676) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800691) (lf 8781695095570539806740) (lf 8523800691) (lf 8523800691))) (node (node (lf 120958896734348) (lf 1335380) (lf 120958896734348) (lf 120958896734348)) (node (lf 4094074925) (lf 105565196386356) (lf 4094074925) (lf 4094074925)) (node (lf 6510288977) (lf 140754333892628) (lf 6510288977) (lf 6510288977)) (node (lf 9445881521099734106334) (lf 7305703376888051138596) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1543626759) (lf 3326257) (lf 1062946276331094064) (lf 1543626759)) (node (lf 8707655931444491223180) (lf 138551552344148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564253833) (lf 8855446056262632734764) (lf 14564253833) (lf 14564253833)) (node (lf 1925227) (lf 1108015258960576620) (lf 1925227) (lf 1925227))) (node (node (lf 3154239499) (lf 3490145) (lf 1071986461069115472) (lf 3154239499)) (node (lf 12282405043) (lf 918839886764146752) (lf 12282405043) (lf 12282405043)) (node (lf 184725470445649) (lf 9371810780636921724982) (lf 184725470445649) (lf 184725470445649)) (node (lf 62129856913457) (lf 6051207674188580175886) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 819738705199775878) (lf 112163273441356) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653869361651925142) (lf 8855256894083166552088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 9298240000213807661152) (lf 778333) (lf 778333)) (node (lf 1144050111280234678) (lf 1153011674626949142) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 29140078338053) (lf 864785690951942188) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523358271) (lf 12885590080) (lf 8523358271) (lf 8523358271)) (node (lf 1892581) (lf 1130522264866586662) (lf 1892581) (lf 1892581)) (node (lf 1157564759124345024) (lf 9076626836764408348708) (lf 1157564759124345024) (lf 1157564759124345024))))) (node (node (node (node (lf 155659) (lf 3293449) (lf 1044925280483409956) (lf 155659)) (node (lf 127005875364007) (lf 963877534721294388) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728441) (lf 131956428636256) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 1130522266074546232) (lf 7852630117) (lf 7852630117))) (node (node (lf 145136138895364) (lf 3547567) (lf 1153052358302613552) (lf 145136138895364)) (node (lf 97318524477583) (lf 864774701003046936) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 7896071250339426730030) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 8781442887394336833544) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 3506545) (lf 1153056760375722092) (lf 1204243)) (node (lf 101716973740197) (lf 98966247473176) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 9371864829330008408128) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587504) (lf 8560262105793049591822) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 31337759285257) (lf 819738699561877528) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992472) (lf 8265105198911463276568) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 6510321749) (lf 1130500272888872972) (lf 6510321749) (lf 6510321749)) (node (lf 2072827) (lf 140747555340310) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597587) (lf 3408153) (lf 1153049058962374692) (lf 1597587)) (node (lf 1417261) (lf 1144021519950659638) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 8264952087519248678956) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 138001997496390) (lf 1892455) (lf 1892455))) (node (node (lf 9814001136676590682123) (lf 3457357) (lf 9076770962947600744504) (lf 9814001136676590682123)) (node (lf 8781505959233624260750) (lf 16107307120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114897932) (lf 8265006135112823734324) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129856929839) (lf 1153055654153191432) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801122309) (lf 3506557) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002839869819446395028) (lf 7895981166252251250712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 963882476215369804) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566549) (lf 8560027921910960783380) (lf 8389566549) (lf 8389566549))) (node (node (lf 119309428007049) (lf 1143997876692082712) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056381) (lf 123156845821996) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 1130533258372415502) (lf 8523604055) (lf 8523604055)) (node (lf 9335178535360133824700) (lf 7231871364596804927524) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 1153051258119880742) (lf 13221568645)) (node (lf 130303739125925) (lf 963882476215304259) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736550504384708614) (lf 7896125292435443646508) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 1130534362850115672) (lf 16040911047) (lf 16040911047))) (node (node (lf 13758472331) (lf 3211609) (lf 1153051260133146692) (lf 13758472331)) (node (lf 132504104607917) (lf 864790094165835828) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040648847) (lf 9298122882434240004148) (lf 16040648847) (lf 16040648847)) (node (lf 140203773485231) (lf 7231952416195958210572) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832447000599) (lf 94568939913260) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015777091751) (lf 7527082313574408159256) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348761) (lf 1080987063388209236) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800631) (lf 6125057705276382412822) (lf 8523800631) (lf 8523800631))) (node (node (lf 532505) (lf 15033172035) (lf 532505) (lf 532505)) (node (lf 12953559213) (lf 123157382692916) (lf 12953559213) (lf 12953559213)) (node (lf 1153045214564942040) (lf 1130533258909286422) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9408965512754617893054) (lf 8707655926492527198244) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 4764917767) (lf 3506485) (lf 8560262124484747264048) (lf 4764917767)) (node (lf 1433647) (lf 1135024766928781398) (lf 1433647) (lf 1433647)) (node (lf 15637979273) (lf 9372026947921477763116) (lf 15637979273) (lf 15637979273)) (node (lf 15906726091) (lf 1130538762775740532) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387271) (lf 3309923) (lf 140753863868496) (lf 96216999387271)) (node (lf 16308953267) (lf 1135012668878323776) (lf 16308953267) (lf 16308953267)) (node (lf 5839151123) (lf 9371864823832450269238) (lf 5839151123) (lf 5839151123)) (node (lf 62129722499121) (lf 7231862345302922264590) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 963870386017198214) (lf 117657408553027) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1515577) (lf 864774696976515096) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 1130480481410842632) (lf 778315) (lf 778315)) (node (lf 7986913385) (lf 7969786155846221561878) (lf 7986913385) (lf 7986913385))) (node (node (lf 10773348927598900822020) (lf 107213927120940) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 516143) (lf 138551351017536) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 1130537658029604902) (lf 1876131) (lf 1876131)) (node (lf 1157563658807279808) (lf 7969876235535350530084) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1106053) (lf 3195149) (lf 1107975676206120996) (lf 1106053)) (node (lf 1035927981061849222) (lf 1135006073083625524) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9445602264933595545776) (lf 139654083887216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7852564517) (lf 1130537659237564472) (lf 7852564517) (lf 7852564517))) (node (node (lf 84122371432583) (lf 3260741) (lf 8707746009480191049784) (lf 84122371432583)) (node (lf 131403519221903) (lf 1008889889079164952) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928551710789) (lf 7896125293534955274286) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057823917) (lf 8781478916191355863048) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10109185075051545919507) (lf 3375481) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 103916265447589) (lf 10201235480) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 1135012667535818816) (lf 48934106488855) (lf 48934106488855)) (node (lf 1990771) (lf 9003074035555431710734) (lf 1990771) (lf 1990771))) (node (node (lf 5973155865) (lf 878307490654584856) (lf 5973155865) (lf 5973155865)) (node (lf 516157) (lf 8855446045267516456984) (lf 516157) (lf 516157)) (node (lf 8389369941) (lf 137998105182220) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 9002983967960930648086) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 9076590809066900946982) (lf 1409359877)) (node (lf 59926672416805) (lf 107215269298240) (lf 59926672416805) (lf 59926672416805)) (node (lf 11953940565911115702338) (lf 7084369473998944649260) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274535) (lf 1130537660177088582) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3244369) (lf 9003074058645175894072) (lf 11476787339)) (node (lf 62126769446959) (lf 864785696119324716) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306960629957) (lf 7896125296833490157620) (lf 130306960629957) (lf 130306960629957)) (node (lf 110621361578709332567834670) (lf 6125057699778824273932) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10182981059645284720644) (lf 3408255) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772698647) (lf 9371720692151699734552) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 8265105227498765598796) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576181) (lf 8707655917696434176020) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 972878684850667656) (lf 11678277678) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466539) (lf 100067235512366) (lf 1466539) (lf 1466539)) (node (lf 1843423) (lf 1130511268542185492) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902398014) (lf 8560036937906308562980) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074183301) (lf 3440941) (lf 8707691961886615994416) (lf 11074183301)) (node (lf 130304007577765) (lf 1135019269370642508) (lf 130304007577765) (lf 130304007577765)) (node (lf 15503909063) (lf 963864884029325356) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 140754334449752) (lf 15503777959) (lf 15503777959))) (node (node (lf 11611021453) (lf 3440987) (lf 9003074066341757288518) (lf 11611021453)) (node (lf 1080969475564880044) (lf 1135006071808557108) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 130855441318030) (lf 9371954894725486215220) (lf 130855441318030) (lf 130855441318030)) (node (lf 16040911023) (lf 1044912086343876620) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517546404981246148614) (lf 98965710725172) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 8855247886883911794712) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 1144046255204073556) (lf 5973385241) (lf 5973385241)) (node (lf 65428660084791) (lf 7305649325995941199894) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 158336117375000) (lf 16912769148) (lf 158336117375000) (lf 158336117375000)) (node (lf 1548469) (lf 105565330604086) (lf 1548469) (lf 1548469)) (node (lf 140752589668568) (lf 1130531060825522212) (lf 140752589668568) (lf 140752589668568)) (node (lf 141304358904033) (lf 1153018272636338212) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 1153040263674527792) (lf 11208302727)) (node (lf 61027123601455) (lf 1080987063388209219) (lf 61027123601455) (lf 61027123601455)) (node (lf 127556637982856) (lf 7527082325669036064814) (lf 127556637982856) (lf 127556637982856)) (node (lf 15772246187) (lf 8559955857719852957704) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222791) (lf 3309929) (lf 9076861052532334362712) (lf 11745222791)) (node (lf 31339638579237) (lf 1080976070419546188) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771729391762) (lf 1135007169977679926) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577312605488510795824) (lf 8560027918612425900046) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13745439023113) (lf 131954482741360) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362543159) (lf 9298023787849274884120) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 1130504670667014152) (lf 1827037) (lf 1827037)) (node (lf 7986815033) (lf 1153018271696814102) (lf 7986815033) (lf 7986815033))) (node (node (lf 125906229436549) (lf 1080971124496269356) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 123158993305676) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 1130511270421233712) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 9002893903664964468772) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3244303) (lf 8781623046772594769956) (lf 1138823)) (node (lf 3020251147) (lf 1144021519816441908) (lf 3020251147) (lf 3020251147)) (node (lf 1153027620096901296) (lf 7895990184446622285868) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15638241477) (lf 138001863278660) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731907717) (lf 3211591) (lf 9002902921859335503928) (lf 9731907717)) (node (lf 105015105872015) (lf 11543904300) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 8855446057362144362542) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 1062924286098538504) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 3539321) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 138548666662936) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 9298122889031309770816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 6789077440436839301140) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462613) (lf 107212584943640) (lf 101715094462613) (lf 101715094462613)) (node (lf 516147) (lf 9372026936926361485336) (lf 516147) (lf 516147)) (node (lf 1843421) (lf 1130534357749841932) (lf 1843421) (lf 1843421)) (node (lf 14020088513050138345532) (lf 8781713111068560949270) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 1153022670817132582) (lf 2483134469)) (node (lf 90673421184014633310388236) (lf 1008913531800387648) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 97926681115943859833552900) (lf 9371765739143089799212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986798663) (lf 138004279394384) (lf 7986798663) (lf 7986798663))) (node (node (lf 42334217674757) (lf 3424597) (lf 1153052358839484472) (lf 42334217674757)) (node (lf 1369155863667154988) (lf 819750799357165614) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 990904631520952460) (lf 9371864822732938641460) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194347) (lf 7305649320498383061004) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268876933) (lf 3539327) (lf 10268876933) (lf 10268876933)) (node (lf 65424633258023) (lf 7527055291976643887128) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076770979996205891734) (lf 9298167931624653324364) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 138554908754100) (lf 9002839851673342902292) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 12617678988) (lf 13087801408) (lf 12617678988) (lf 12617678988)) (node (lf 1548349) (lf 123156980039726) (lf 1548349) (lf 1548349)) (node (lf 2089183) (lf 1130533258775068692) (lf 2089183) (lf 2089183)) (node (lf 141304358953183) (lf 9076545771971115532324) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 1153022671488221232) (lf 1006706695)) (node (lf 103915460010125) (lf 123151745450051) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564253893) (lf 8265105209906579554348) (lf 14564253893) (lf 14564253893)) (node (lf 1621357445551800420) (lf 1130538761970434152) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13758472325) (lf 3375457) (lf 1062977062656868432) (lf 13758472325)) (node (lf 1080969475564863632) (lf 100065222492214) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 62128917192781) (lf 7527136373262611120182) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 9076861010750892507148) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118207768879239) (lf 105564056191040) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802505322663) (lf 7527091320773662916632) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509721) (lf 9371954913417183887446) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204310323383) (lf 8707601875600417259542) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368227) (lf 878297596391964716) (lf 1368227) (lf 1368227)) (node (lf 2072765) (lf 123157516910646) (lf 2072765) (lf 2072765)) (node (lf 827459) (lf 1130504672680280102) (lf 827459) (lf 827459)) (node (lf 141304224686273) (lf 7969822192339821985828) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 9076843016143592292400) (lf 13355835527)) (node (lf 61026049777679) (lf 1135039055815114819) (lf 61026049777679) (lf 61026049777679)) (node (lf 1663051) (lf 8855247898978539700270) (lf 1663051) (lf 1663051)) (node (lf 62129722712141) (lf 675614716265152520) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 97316511015049) (lf 3309933) (lf 1153056759033544792) (lf 97316511015049)) (node (lf 33538930286629) (lf 138548129792084) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 9298122883533751631926) (lf 48933972254741) (lf 48933972254741)) (node (lf 141303419363561) (lf 9076536752677232869390) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410071) (lf 139647641436227) (lf 3825410071) (lf 3825410071)) (node (lf 3825639449) (lf 8855355973274968883224) (lf 3825639449) (lf 3825639449)) (node (lf 1827027) (lf 1130522262853320712) (lf 1827027) (lf 1827027)) (node (lf 7852466233) (lf 7969822184643240591382) (lf 7852466233) (lf 7852466233))) (node (node (lf 1026919682161262724) (lf 1144021519279570988) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325167) (lf 14362001492) (lf 17114325167) (lf 17114325167)) (node (lf 1990851) (lf 1130531061630828592) (lf 1990851) (lf 1990851)) (node (lf 3449251) (lf 7969885242734605287460) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 9076689887159191650340) (lf 286725)) (node (lf 10847144912192639614982) (lf 98961684193332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115691389105) (lf 123159664394326) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852597349) (lf 1130511270958104632) (lf 7852597349) (lf 7852597349))) (node (node (lf 1122313) (lf 3375425) (lf 1153051258790969392) (lf 1122313)) (node (lf 97318524510351) (lf 783709907710230552) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 9371765740242601426990) (lf 13758980235) (lf 13758980235)) (node (lf 62129722466349) (lf 792708306576998408) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96766755192972) (lf 3375473) (lf 9076870070726705397868) (lf 96766755192972)) (node (lf 93091568025198314593337380) (lf 1144052853481914492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762089264516544363790356) (lf 7896125303430559924288) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347121) (lf 8707691943194918322190) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1677893641) (lf 810731499300347928) (lf 1677893641) (lf 1677893641)) (node (lf 106115288719513) (lf 1080947480969510936) (lf 106115288719513) (lf 106115288719513)) (node (lf 2056395) (lf 1130538755527983112) (lf 2056395) (lf 2056395)) (node (lf 1693417238545760312) (lf 9076626829067826954262) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 1335435) (lf 3162391) (lf 8781695104366632828964) (lf 1335435)) (node (lf 11745452171) (lf 1080963977066709046) (lf 11745452171) (lf 11745452171)) (node (lf 1614019) (lf 7527082324569524437036) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 1130537660042870852) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 3375437) (lf 1098979471933440056) (lf 1006739467)) (node (lf 8781442908838841073806) (lf 1179732) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827885064449117683724) (lf 8264961099116549947444) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298226494919463764140) (lf 8781713103371979554824) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (node (lf 6936804533563976614036) (lf 7084324427007554584600) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653084887) (lf 9298239982621621616704) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007157) (lf 7305649324896429572116) (lf 2007157) (lf 2007157))) (node (node (lf 101715094446217) (lf 1080971123154092056) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 112161729380396) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 1130511268139532302) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131196) (lf 1153055655092715542) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 1153040263003439142) (lf 9463472261)) (node (lf 97318390292621) (lf 112155823800355) (lf 97318390292621) (lf 97318390292621)) (node (lf 1468229559387742274) (lf 8855301941074556616748) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 15638257863) (lf 17181925456) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743115) (lf 3408215) (lf 1153040265016705092) (lf 95117487743115)) (node (lf 132504104607919) (lf 1135002773273673774) (lf 132504104607919) (lf 132504104607919)) (node (lf 13624729743) (lf 1144013269855010868) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735727) (lf 8781388846397831544844) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47830433718291) (lf 1335440) (lf 47830433718291) (lf 47830433718291)) (node (lf 101717107957927) (lf 9371729699350954491928) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973401685) (lf 1080981565829988436) (lf 5973401685) (lf 5973401685)) (node (lf 7986896983) (lf 9003074038853966594068) (lf 7986896983) (lf 7986896983))) (node (node (lf 188431) (lf 1597524) (lf 188431) (lf 188431)) (node (lf 8389107765) (lf 112162266251316) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 1130494776001740822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099734106302) (lf 792723699739787300) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2617368583) (lf 3375413) (lf 1071953475720052784) (lf 2617368583)) (node (lf 8707709976289488486540) (lf 139646433132611) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15637995657) (lf 9298167914032467279916) (lf 15637995657) (lf 15637995657)) (node (lf 7449976939) (lf 1130538762238869612) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215997189164187654) (lf 3514795) (lf 1099008059235991632) (lf 1215997189164187654)) (node (lf 12148170899) (lf 105562780631104) (lf 12148170899) (lf 12148170899)) (node (lf 1513271053890756684) (lf 918834385179476022) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856716849) (lf 6125057700878335901710) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963853893275631750) (lf 10939924564) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9076626847213796245654) (lf 9297978751853001097240) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761939) (lf 9372026976508780085344) (lf 761939) (lf 761939)) (node (lf 1112522164304265398) (lf 8560036930209727168534) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 55528894341157) (lf 878307491996762156) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309039) (lf 117660629778496) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 1130531060959739942) (lf 1925349) (lf 1925349)) (node (lf 1157564759124213952) (lf 1153022670682914852) (lf 1157564759124213952) (lf 1157564759124213952))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 1062939679261327396) (lf 286739)) (node (lf 819750800901554310) (lf 1008905283517022260) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 141300197728433) (lf 138553498501216) (lf 141300197728433) (lf 141300197728433)) (node (lf 7315693637) (lf 1130531062167699512) (lf 7315693637) (lf 7315693637))) (node (node (lf 1188963496369373188) (lf 3178821) (lf 1153055656837546032) (lf 1188963496369373188)) (node (lf 131403519221927) (lf 918817896531591192) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921925) (lf 8265006131814288850990) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057873069) (lf 1153018270757289992) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675923) (lf 3359091) (lf 1153056760509939822) (lf 1543675923)) (node (lf 101716973740181) (lf 100065759117336) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400518164) (lf 963875879145603136) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731837104) (lf 9002983963562884136974) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 48929945329673) (lf 878301993096364056) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717040857240) (lf 8855401009271242670104) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510321741) (lf 1130504670935449612) (lf 6510321741) (lf 6510321741)) (node (lf 2089211) (lf 8560262110191096102934) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 9076861023945032040484) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 918839882200670272) (lf 26941055131685) (lf 26941055131685)) (node (lf 1613893) (lf 8855247897879028072492) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1130531063107223622) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3490125) (lf 8707908139066776682552) (lf 9597722763)) (node (lf 1450033) (lf 16912613500) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 9298023803242437673012) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574767) (lf 6051171644292049518604) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10182836929063844724740) (lf 3539325) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857884217955877012) (lf 8264916047727113371672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 1008918473160163404) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566517) (lf 8560036929110215540756) (lf 8389566517) (lf 8389566517))) (node (node (lf 828746454143238280) (lf 1144021517937393688) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 131952938975276) (lf 1564851) (lf 1564851)) (node (lf 778327) (lf 1130494775867523092) (lf 778327) (lf 778327)) (node (lf 2089087) (lf 7305658340891777351716) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 828759093828583472) (lf 10000375941)) (node (lf 130303739125901) (lf 1008918473160097859) (lf 130303739125901) (lf 130303739125901)) (node (lf 1761479) (lf 8265060173910305767468) (lf 1761479) (lf 1761479)) (node (lf 16040911015) (lf 1130537661385048152) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940485) (lf 3277145) (lf 1062958370958999622) (lf 9731940485)) (node (lf 132503030833297) (lf 918833289694380084) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040845455) (lf 9371909858729212428340) (lf 16040845455) (lf 16040845455)) (node (lf 16040943791) (lf 828739302619283468) (lf 16040943791) (lf 16040943791))) (node (node (lf 3691175943) (lf 95668451541038) (lf 3691175943) (lf 3691175943)) (node (lf 105015777091735) (lf 810731501447970840) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973401625) (lf 1135030259721961556) (lf 5973401625) (lf 5973401625)) (node (lf 7986798679) (lf 6493992586751244533782) (lf 7986798679) (lf 7986798679))) (node (node (lf 794649) (lf 15033983072) (lf 794649) (lf 794649)) (node (lf 1581245) (lf 131953475846196) (lf 1581245) (lf 1581245)) (node (lf 123709958095064) (lf 1130512369127571492) (lf 123709958095064) (lf 123709958095064)) (node (lf 141304359002353) (lf 8781442902787499622436) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 4765048839) (lf 3522869) (lf 8707836077074692112432) (lf 4765048839)) (node (lf 61026184060971) (lf 1144031961552699459) (lf 61026184060971) (lf 61026184060971)) (node (lf 15638143113) (lf 9372080991117006307372) (lf 15638143113) (lf 15638143113)) (node (lf 15906726059) (lf 140754334679156) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956871) (lf 3178857) (lf 140753998102608) (lf 9731956871)) (node (lf 16308920467) (lf 1144019868133081152) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 963870381587464246) (lf 16309215443) (lf 16309215443)) (node (lf 62129454063665) (lf 7305649321597894688782) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963870385950048390) (lf 123156242235488) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558581) (lf 7896071238244798824472) (lf 35737953558581) (lf 35737953558581)) (node (lf 680011) (lf 1130484879457419272) (lf 680011) (lf 680011)) (node (lf 7986913369) (lf 8560081966206000955414) (lf 7986913369) (lf 7986913369))) (node (node (lf 88255274414894044026257412) (lf 963864884029186092) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341871) (lf 139650862661696) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 1130538757541249062) (lf 1925351) (lf 1925351)) (node (lf 3162371) (lf 8560172045895129923620) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 140748494864420) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1135006070465912884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151800) (lf 139654889193596) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 140754334187576) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731907719) (lf 3293509) (lf 9002893914660080746552) (lf 9731907719)) (node (lf 96218744414351) (lf 1080947483117223960) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 8855355985369596788782) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091597) (lf 9002839845076273135624) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 117657945423896) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 1144019866924777536) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 9076861011850404134926) (lf 7986913395) (lf 7986913395))) (node (node (lf 48932092846089) (lf 918817891968114712) (lf 48932092846089) (lf 48932092846089)) (node (lf 499763) (lf 9298167903037351002136) (lf 499763) (lf 499763)) (node (lf 8389369933) (lf 1130522263121756172) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 9076770944255903072278) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 2483101701) (lf 3490079) (lf 1153018272770555942) (lf 2483101701)) (node (lf 59926672416781) (lf 963875879145463872) (lf 59926672416781) (lf 59926672416781)) (node (lf 11953868503918561476612) (lf 7896026213243641315372) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7986864231) (lf 1130538759688732742) (lf 7986864231) (lf 7986864231))) (node (node (lf 909820592747806859) (lf 3342673) (lf 9076861034940148318264) (lf 909820592747806859)) (node (lf 62126769446957) (lf 918828891647868972) (lf 62126769446957) (lf 62126769446957)) (node (lf 121509793800333) (lf 8265060178308352278580) (lf 121509793800333) (lf 121509793800333)) (node (lf 13503521126143666995246) (lf 6493992581253686394892) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10268876947) (lf 3441023) (lf 10268876947) (lf 10268876947)) (node (lf 65424767508519) (lf 6641611576436974796824) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 9298122895628379537484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664461493) (lf 7231952420594004721684) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 972878684850651272) (lf 12080930868) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056371) (lf 105564793733166) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 1130512368053829652) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544365527102) (lf 8707610890496253411364) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221666949) (lf 3457325) (lf 8781478938181588418608) (lf 13221666949)) (node (lf 103915728511117) (lf 117653516222531) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430036103) (lf 1008900880974118956) (lf 14430036103) (lf 14430036103)) (node (lf 9076870068535266164902) (lf 1130533264412213352) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758505101) (lf 3473755) (lf 9076861042636729712710) (lf 13758505101)) (node (lf 1080961229026328720) (lf 1144013271063314484) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 130856783528078) (lf 9298239976024551850036) (lf 130856783528078) (lf 130856783528078)) (node (lf 17114718383) (lf 1071933684510752780) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615582834835) (lf 107214464483380) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802102669463) (lf 9297969744653746339864) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288921) (lf 1144052852273938516) (lf 6510288921) (lf 6510288921)) (node (lf 69826975031351) (lf 738672807629848598) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (node (lf 16980091061) (lf 112162400469046) (lf 16980091061) (lf 16980091061)) (node (lf 140752589652184) (lf 1130537657895387172) (lf 140752589652184) (lf 140752589652184)) (node (lf 141304358904001) (lf 7231952429390097743908) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13355786375) (lf 3522871) (lf 8707908134668730171440) (lf 13355786375)) (node (lf 61026184060943) (lf 1135030259721961539) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874094915720) (lf 810743596075876398) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 9224444023324234301610) (lf 8707529810309797806088) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783705509597364358) (lf 3342697) (lf 1153051261475323992) (lf 783705509597364358)) (node (lf 64325255864371) (lf 1135019265948090444) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972369477) (lf 1144014369366638646) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192107241) (lf 8707601871202370748430) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301653) (lf 138548129792067) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655833) (lf 9371810764144247308312) (lf 3825655833) (lf 3825655833)) (node (lf 1810643) (lf 1130511267736879112) (lf 1810643) (lf 1810643)) (node (lf 7986683961) (lf 7231952421693516349462) (lf 7986683961) (lf 7986683961))) (node (node (lf 810742502000967812) (lf 1135001672419401772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114341567) (lf 131955086458956) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 1130512369932877872) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 9076680879959936892964) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3391763) (lf 9002983975657512042532) (lf 1204359)) (node (lf 7181017131) (lf 918834384642531382) (lf 7181017131) (lf 7181017131)) (node (lf 565315) (lf 8264925065921484406828) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1130522266879852612) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268778629) (lf 3227975) (lf 9076689898154307928120) (lf 10268778629)) (node (lf 131404458746023) (lf 12080775220) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162573) (lf 9371954891426951331886) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007368016167116) (lf 1071931485487497224) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 139648178307096) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 9371909865326282195008) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 6125057704176870785044) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280507029) (lf 963853888912908312) (lf 119307280507029) (lf 119307280507029)) (node (lf 516139) (lf 9372080980121890029592) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 1130537656284774412) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 9003074039953478221846) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 1062940778772955174) (lf 4630618117)) (node (lf 90673421238059478307651596) (lf 1135012667535679552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15369609413) (lf 7527136367765052981292) (lf 15369609413) (lf 15369609413)) (node (lf 7986798631) (lf 138004547862608) (lf 7986798631) (lf 7986798631))) (node (node (lf 1206988890263601156) (lf 3473749) (lf 9076897063737167347768) (lf 1206988890263601156)) (node (lf 106114751783085) (lf 864786795630952494) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062962225558880396) (lf 963869282075836468) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192090799) (lf 738667310071709708) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147957909) (lf 1597475) (lf 12147957909) (lf 12147957909)) (node (lf 65424633159703) (lf 783709903683698712) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 9371954907919625748556) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 134706416615604) (lf 8560172037099036901396) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14765162636) (lf 13690830883) (lf 14765162636) (lf 14765162636)) (node (lf 4362575925) (lf 131953073193006) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1130534358286712852) (lf 1843297) (lf 1843297)) (node (lf 141304358953151) (lf 1153012775078117412) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1543577607) (lf 3178801) (lf 1153029268558086192) (lf 1543577607)) (node (lf 130303739076749) (lf 123158389325908) (lf 130303739076749) (lf 130303739076749)) (node (lf 15637995717) (lf 8855401020266358947884) (lf 15637995717) (lf 15637995717)) (node (lf 16175145191) (lf 1130534364192292972) (lf 16175145191) (lf 16175145191))) (node (node (lf 13758734477) (lf 3408225) (lf 1071984262045827152) (lf 13758734477)) (node (lf 1466419) (lf 1080963975791640630) (lf 1466419) (lf 1466419)) (node (lf 1513271053890756684) (lf 7896071254737473241142) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 62129856946257) (lf 1153051256375050252) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782161559) (lf 105562780491840) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968320663) (lf 819738700702728216) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384921) (lf 9298239994716249522262) (lf 14564384921) (lf 14564384921)) (node (lf 140204310192311) (lf 8781388851895389683734) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1400995) (lf 810742501865848876) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 131953610063926) (lf 1564735) (lf 1564735)) (node (lf 827427) (lf 1130511269750145062) (lf 827427) (lf 827427)) (node (lf 141304224555201) (lf 8560118002699601379364) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 1153049059767681072) (lf 11208417415)) (node (lf 91276186993368266130636814) (lf 1135039060579942512) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7181279307) (lf 9297969756748374245422) (lf 7181279307) (lf 7181279307)) (node (lf 68726792478797) (lf 8781325793804024987656) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 97316510998665) (lf 3162479) (lf 8781713156148537688168) (lf 97316510998665)) (node (lf 31339638464533) (lf 139647641436244) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610133) (lf 8855446061760190873654) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192074417) (lf 1153011674090078222) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972893719) (lf 139651064135806) (lf 5972893719) (lf 5972893719)) (node (lf 4362543129) (lf 9298077831044803428376) (lf 4362543129) (lf 4362543129)) (node (lf 1827019) (lf 1130531058946473992) (lf 1827019) (lf 1827019)) (node (lf 7047159865) (lf 8560117995003019984918) (lf 7047159865) (lf 7047159865))) (node (node (lf 8412526040113556504708) (lf 819754099167117364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019871287656622) (lf 15033172052) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1990819) (lf 1130533260654116912) (lf 1990819) (lf 1990819)) (node (lf 3482023) (lf 8560181053094384680996) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p37901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a660aa8005011d4a5e19f9284a52b1dfc3bc8fdb063e404a949c03700663afa948c33111414a3e31e851908990da646d880c86cf0d9c1d78368a51b011c07c9254a397075c8e5528583b24a1240ec91310394a2e00a8166a51307641029287a42e023a942c63500d6081a198c90310550cb619883a906594a0e2dc844f0a6d45de0419176a50316d42e9527f8b7a1b143e2518987fa462293ed27d195e0f24612527d87860efc1e08c30a4f715ec2ba83fb0f9105b602380a3003a03820b4c16d003e05a293cc1db00a207da3a0c48309a51cf63a085e90e791aa601280cd225d1a9635485e70d4949de2cd87db0ba549d62cc84c4a4e724ac42bc90b10ad49c639787311a2949be0df8117225d49b631581fea4d719ac36c52698e361cea933c11702cd49962f292638bce1b62893c2810f16449a930c88511ed497e311915ca4bb1fc4477525b8e3648fa92cc1170285495e05780f6a4ab02bc07047698e361cfa3b2c7650be21da2929d06520ce1b7483152518972110a10bc653042d493e2cc91ce895b0fd4256524d8aea15e426845d7884e166422145d58bae15d42ea524b8b3a473a924c93d11070e944468882a48f0d0c922c93710eb246c43a52438ea249063a58b68a47f192c3dd8762a47b109c3138442a0e71b143f3506da0e641b291dc1df044600ba91cd2272406024291bc063240948d619b8206a4670fd4209523181de0422917c063006e4812916c8050fe31fc4915c89b244d48a632092278842112a912c2930f861b6285fd0bf0ef61de485650bfa17e1dfc87c522389ba2a92910c42100de113290fc2e5077548760ee864f0c01486e0ec817b067e022490cc207242f44ac4024525823e149427a52158c9e01d41095213900a1fc444d844aa423484456a872d15a14846397873115f920fe41f920f9242201a430c91310c1483632e8205241744ac4775209923e217a900d1ef24020232903d1e111614816210844b011a480e44d9201923e2012498c931126622e28ffce4323fb1db472251fb84420a8a8fcc72d1b8147de28291f5925222f648d88bca3e71b5c07b84d2a3e318043c887210b1147be21081d9108a226c1038751089947b63218662a3d71c7c39c41ef83ae459c0f751e987c2101248cc9290f061ff63fe8918a3cf16443cb51e5883e10e28f1c421088d478648f889a8ff71fec44c41eb83ae07aa3ccc7890f313c760c3817b03223c728efc45308e91e5e3c48796a3bb2a4c0a98a8aa3b71e241e38798a39b1e448e651d98c421be43d091d78d3e446c35041e983ae07a28eac41f0c1210e28e9c18b09fa2e128e8c7a10c421ce28e7c5b50b9d473638e8588a3970bfc305804103d947263c785bb0ebe1f228e3c3c90d121e723d5c78f07ee16dc3ec87c90c960f442cd87ab0cd646c28e2c5b7238912b611082bf0551129e2538569095947163c787d923870fdc3e551c1a2da20d28dfc59f0f5546c63c687a90f561c6c3108600801b00340028f0f893a030220ec1db009618a418e81fc883710741d3841a8feb004c3fa87f29e17448446e4f05857e4552417c91b105d3c0e32c86551e0a3c2c7888f030a6a0d7c3b3877b0e363c3a785c6550efe1de47858f0920fb14d48d8506da0da414c3bb907ca0e746fc828877520e546fe3bf877320b546f61fe87cca377233c40551b98c1607aa8dbc1dd06a608528dac3fb0f8d46ce0ee8649042546c61af9196a35f02d414b80f6a35b1c248d5c61b0cc546a632891a78e360d5c3b351a585da0eea8d1c2e506c5468602b81429e1b045c0b54f059e0a3c343ba8f029e0b1ddc3b98f048f9b1e3c3e6519f884e076c02c802ea33b23bc47fc91f11fd466e46d8896a333248441f51978e361d9a421c11907750a2e3fd8842850b0a2c14283ba919f240c46751958b32464e24184bca323194c10a518f83ba085a8c6c11d02c9462e08b8164a233167488c51898f1e16f436b87caa30f077432a8216a30b0f3c20c51839126205e4898816a3030f4420c4133904a04ca8bfc903104923ee48988faa2fb1c6c39c486f8b3212f2400c80110dd45ee3c687aaa2f3248444851778caa08528bac8fb1226224a8b9c8dd118b24cc4624853924e214a8b8c92511bd45be46289331245232e47388caa2db1ff4464516b8b4245a61e781c2a2cf225c46d8840919b224449088cca237168488d51658b4645823e3c78f0f8d458e448892111e145861ee81c2a2bf1cbc1e3879aa2bb19ac3504907920e1bd28adc86b123624a28acc9311266219a484c2210549241e4988933120d1ffe3ff8908a2af44844915155879a104a8a9c389223d45461da82aca29f077c0f083baa29b08841334803900621c41a1514ba2721012434c92710d14526215842d0b11451e38d873ca28b151c2758508a28713ac28f51418d0a08fa89fc2e5227b08841e983baa2771e241bd872f080a1e6489cc925111144de2748588a26b13d42c4513387aa44c609f81c0a25f070c0df83d5028544b61708342a257247c4225129927a1014445c801111523a63f888e90bc5449e3db893910bb242c42e485b9266216a892c117005d24964938924906324cc4185123927620de4738836a24324cc498511f8796104a88ec3d304c5446e06f911987b2070a88bc5f70bce0f742d181c10f5a04fc39f5115890a12ea889c48909a1) (ReplayFast.packedGroup 6 0x1c7c1dd435b86b60d741dd41138bb23fec0898645261a4ad2089cffb02264cbc95a41139ff6018c99686030bbe1764997900b25d23ec498b8fdb2532044c7f584270cc61b6c37b870520223f1c1399331040a49444228401123e217c15d53318bb248b2089c0630072184c046811320254a6619983571eae060c94c5317a65e402c03185d9032e48e2974c1dd262e07748058ffb00c64ba2997c5d926194cb6807860f1fd6117c2ec8ffb00c64cb432486451f62405495a92f724014cb6031900f0c1e3fac306901308d2402c979880f110a2294973901502271c6c08952f383260242089c5dd0bb2203c406888511b62294426844d25e6144428a81131f614cae0c1805f265549461c88171011600c49289292a65700e4994d2a9264f24440455325863e1cfa991c6630e12405a94cc06308421454226889b1142247c481880510564a62966d2cd07214c86448892125d94c7e18f931d830e3ca2976c89d245144d6976808a800b403400291350a67191c299531b8c32198a98cd011099a3bc2299c6190a6548d60ec8061012718fc91a40918122000404953179fb64c561aa8214a627107c01c843aa623144428a8f5725fb06747865135a01a44d400252e9832e02444078885114a0854973901508424ba289acffb0c3244d47d8920f25ee4ad43228532a5df1c0c331520f8c8248da89ac6190c9214ce29986628d031c6c2f0c7a10e7114ce381901682271d9c1af8f56800b403480792ef08c6402c0028fb100c2044c7ed8533100e248444885e108be3fac20f8039087610e495484fd064612848098f29202a3afc18f833f009e3d5c0ce92588647107c19145338a6602322f0c06103b2201c406892111b6224442682070bc218fc80a845f1fd60c8e01c843b255213f41919013063e3ca2089c463201601840cb8091100e2484448880d11b6213403087770efa405c80a90130e3600441998335241e14d47ab401183b2191c103863b2022003e3dd844f0ec1001680784632016191c0ee81131fb646dc7ab82150426017c0c1833306aa09b40489015100e203c40688050a2e248444288db123e23ac448890510c6209c0aa8011001e0014323876f2026405c30d930b0cc6117c7e386db0dfa3fac15c901108721a0431b92fd0d69044e0ee900f022644d48c3530f81e20422907c6470ece117c38d8feb0ed2404a89ac4632016191c2148dd30eee1df480b90152026186c38d923f0c0208a424486769223483c448476980724aa2191c0392552404c30d876882270ccc231900b032e077432384290eee1df480b901520260d7c1ad835d0c361c6c7ab930b0c02017c7e38091100e203c4028921110a247c4758891120a209c08985e106460554987853380724c02191c71b1ba604340878f292626244429785330b1219d41dd83230f4a1cea488c71b08521d843de84892269044e332901520261c6c30d90170c8e374c98885110a5e14cc0aa800f0226044498985890ce2404400886e11ba2178c38c8911124e24d435b86b304ea16c43da53138f461ce2988c7610f5e1eec80886e10d654c3e2a3843b2603117c7f552fd8e8a178a977d00d1ff64bbc806806325ee023440688db109a4c0419993071f6219244078885114a108497e8f57251e405498786392022405c3dd86fd0cc617a422485110ec14c3e806930da5ee48da97ec06325ee023440688db109a4c0419993071f624bf480a863d246d4c2e32487090cc54c1e0ec8641040d4c0603192f7011a203c44288a526024c1a984c649236d4c1e9148fb0a60b4044981c7bb202d4c0632492ff83ba085297ec64903ba0d7c10a52f7807211a47f5521983b2060419a921901214bbe7fd806320164bdc7ed92ef1f62077432491b7042a3d5c1aa8183202a024490192e6a5df402c9778ffaa5f71bf480b52f984e2081297bc0630842065c3bb877d0122405c80a9013101e2034322871b110a236c452884d25e63ec497a92e986be4ba47ab52f588421d9c91f8511202218e422652f3884207643208207089a0ccc2888766a5df018c0c992eea56b3fec8058063202a4b9c44d891f100a4ad2978c8a325920812977c09125db203c975c885114a48a2974c51508914b9e210863d0a261132972c28f23654b0629f92c0a5c70ccc1c852e18c6a060c0479017101e203444288db11ee213432e86db0dba4b04808424784ae091c1dd52dfa32e404a96ed17911394b6e13e9010a5b301cc03892d79eae4b560e38ef0a5a7082429fc53f109d4b4644288a4a59f0c7c0a152cd8822405a965c7650ece192c8e252c991b62132963c57f09754b1621c87f18fe2223a961c1d9083e197436d86dd2022405c9608847109e248444288eb1122229421c844d251e19f428890150bc6192c3dd87150ec14b060ec8207252e0814199901504da4afe32587bb247e4af62fb86d8a57700e421c52b980fe3ec40408ffb0c8201cc742805b032648e2004d1e111dd001e03f8fb101023fec32080791de20004003800904e208144278885114a1134288851302d24ade1ab9014a56b064c04852b384e60812958c1d90c6a178a957c7a1255b1a84955c5f70e714aa620f861309f610ea29fc885114a489a29ec53d0afa14fa953c71b0c4e1802952c4fd08754a8e02e8ef0a543107c0368519253f4a3c9488154a53b113c2b1529b80be)) (q (ReplayFast.packedGroup 6 0x4bde07392db923e206a480c91312014b6611b860f09424cea904d20905714b460d29344a01b07649a7487b8faa0c8e2db85d2802324cc43d83a4800f20ac481880a800b40340028007002201f477880771d0a02047ab80831f62191c02d846320160c8c7e3932b26450c8e231900b03064b34048833f100e203480a892111b6224442692f90bb20c8c9804011810201dc0418e8500b63ec47ed8f5703020cd490c863f202a118c805845f1fd600e40478807101a248446d8891109a4aa480990170e360042966c1d904e2024490b8202800f001496c8006a56f0fdc3eb8418a50f11ac7f54007a01a001495b8e8526c23ec47fd864126ae4dac0038fc7250e01e402d8015003e061c79492d125994b4e2f78662a5a30ccc1a7834925a20e0c0a152d18c8207649698ef11ba609b413e90110dfe0b6c16a82470205001e03c8ef100b64be4422891f100a023497b800720154a1e9b580791de24d5c7fd93611f62190474292b700b64bec80592871f8e4ccc44d891f100a402c7428ffb011600e47f5861d202e1044384839123da4b6c9685333a0163fec9738113202a404432286ff26654a1e03c8ef100b6001c94392f8a5f74bec7fd52f983b24be29b5ce851eae05ec9b08f571ff63ec4320842100b64dac8058515089a226c48f880526db0244742536b9d0a4bdc9b08ffb1f62016c89a53678e361d829abc1711ff63a1495b805b26ae06940ae815b033a402c79480350116203c44288a525ce044c80a901126061d929abcffb26c23ec4742805b1eae4d5c7428ffb0c8210848058515089a226c48f880526b705c4048535782e24bee97b9134a5734d5c08952b79ff64adc03a8fb10c823f6c0398f570842016c97d52b79fb63fec02d8e85256e402c9b08fb126b63d5c95c900aa6b714549ad536180fe4d8295bcfdb00b64adc03f8fb125ee064489a52b7a5ee3f6c02d8f57256e4d847d852b783024ada9b0d3611ead4d8e2ec922688931084224535b88424d6a94fc51906724a7a9b0c07b25a94d7e7948fdb20260cb4181850317914ade0479217256d4cae30e861b1fd64cac809535d8c8248629adc64126b64ade19a9306826b01bc95b9306800b0014742900d08ce04d299fc1dd22ed4c4602480a2a5d701bc99f52b7a5d6213a432c3cd04c104d67fd80051d0a4034432813502e24c447ab93091f6211bc236900b1fd64adc051804903163ca295bc64100de05c4210809d03163ca408b92b7089a2274490889126ba3afc01f92a9259e404a9aec06f01fe03e47e38ef104e24b440b2532180de4c1a988c46f02fe402a411c1731e5104d680680051d0a2194237846d20163fac09a88230342028c0248f2909fa2a4295bc5110a264adc0b54823a01600147428ffb08423d5c036851526221904226889d1242208c99080a3006201249b18f28a6431454210806d089a22744908823034e3ca4087804326c14c467fd900b1eae1454036900d000a3a142108fb126be07743248215034e0ccc1aa8f29202a043c94f4135a01a00147428ffb10ca11b47f5846f201602849ae8ebf007e4d9c9848fb10c8204d47e380fd26b2404432186ff0cc6186c8099321255104d69848fb10c8201bc75f803f08424dac1c782f3026a0c7c9889013089a4b7495441358c8201bc75f803f08423ca427e8135104a240c450844d0a2205a29b5c06f06ae4b4480a827325ce404444e892111224aa4809901726d3186c37e91eca6cf40340028e851ff621942368feb26ba3afc01f809d014211bc80584211eae01b428a935f0c82113444e88a11242240c448882310564aa480993651e520c7c1c7833302aa04340a15365807e4d8e087936189fa04c29afcffb20163d5c28a900d1f620774324821506aa14f458b535d9ff62194050846d1fd611bc80580ff01f23f1c778806926ba3ec43208271038e3d5c99092d1071e0bcc9af918b1e514d7e0348421008613f4954901326be113444e8921104604d29afc5110a2640543229196a5a319040ec833306ae082480a884f25a24b9a990cef100d24c829aecef10c9246dc0e38f56a6b74b24226535980de03fc07e8ebf1de2029c13e922726af039c40e889ea6ab1c249a9c61b26a3191433146bf8cc6180411486bf055121964328ffaa5db2244490806f25d921967ed88651f620764037864108de402c3bb877d202a405c80986450c36198c36d87090dfa3f1c808840304e64d3e10282bb24134824422530b87560a8a97dc335260e213c44288a5089a1454237900a90cb0774324821510ca3d5c1af901508de1ddc80548658c920774109826d00da11bc80585150efa405c809861b0cc64c2c7e3840308421b6c15d8865110a2294226863925f640429a6c0f925a94d2e48f8826a6930cd410353478b0614da18bc31707254d16296835702d14d0e14383baa6830c7c1c9430f862e0c3c1dd533fa5ce024e9648092a67b120c26b409383b2024a99dc6670d154ce689f82dca66f0d2c1a88246a66b08241369256a667198c30e8472a6631874331532f8a221d92996c04f22494c5e14691b2a61b108419f928f260e4b2696488a2a5d3023c01a8f28a56b1904210833306ae4c1c7ab884f0a2a2214452844ca5334044089c639244d00168068113000909261438249016a08aa928c59b239d14ce03192e682274cb4299811290bf) (q (ReplayFast.packedGroup 6 0x213412c8fb103b218d494b8205250a40541998651232e1d943b390130e2a181c32e930320221ab4958841f27050966407888511ee085c8d080931f8e00146e981dd010619548bb821308ba0d541a3828f050a3fac80a90110c1218c432e86db0dba1db480790172026188412c92ae842f00147ed937b01263f1c74291d100c2017c02e8fb11eae3bc41468216a3a34744742819126574684742808f00724e0a98fc1d9040d47468e891a0a5d3076431a9348a3a3203c44288f7000a1dec3ba9013202a405c328871b27024044317845d1fd6182432e86dd23a2403a8d0ce851ff6018c99580050c6610848d08511089a226c48f880525d2228c46d884d01263f1c9c3852d26da40543b69013202e10449c48fb103b2081c199931f07194e1e7ab8e851ff64684288817b270d09263378248a70f001431984211d0a018c999844ca5d305c40d592e8a4730f5c1dd51a19ff64cac9c38f57034a48e480a8e8500c6001431980931f8e19643b69017202610449c48fb123de247c402936d030e3ca418f8117234211d29c4c35307214e1e91c90151ff64cac742806308424a3c28c889b123e20140bd808f162e00d40d58f28a4733fec91c92d126554e162088390a63b4bf498e52f183b2044c13e92f0a4733fec91c8f56a45b18cc916532b9fb63a14031932aa70300143bd9013202e1c6c9bfc7bb0ec14cae4238885101e064404852df8f5e1d9210bc07f03ba0d7c10b52bb800a1dec96f52a38c421a02423c8a5000a1366319922681273a1404984d9108e4cac7ab80050a224a8c7fd853525754cae28892a326563fea9bed2bb0009209e4138004800f017c9b5800726014a8e00284210c66018c2268193266513660028e8501264a8c423886326563d5c04093791f621364422891f100a4dac79492fd06ae4aea9bcc1dd26fd4cae431818326e23ec426c932b10891366002863503b2081497a84d8a6e300140ee917706aa4aea9b5c035031e023a95dc77320294ace079802ea547001404985430cb211e26e8c5150899211e0028093104f1dfc7ed450183b24aca049ce850126211c79485011fb600d40c3882690c701849c081dd1f61209e049900b1d0a218c4c09381011e209c403880f26d64052413c827011d218e049900b1d0a06947ab805f0122201c4078921110a224447b882725764052413c8631f6207741aa91768a03063480585011eae0244407888511ee374480a882726f24a8a6e8c7750009209e4318fb1103707741af91768a0300149bd818d006a001402f808f100a247c413881b101e221447b8807124222440878445201637443a1865110c64de47d88ef103ba45dc04182130666117413681551fd616bc20f86090876039c275850101564b5e28d88c98ae6232448d88d4908f024c8058e8525ae3f6c423852b1eae017c0028529202a18c43b6845d2026405c7f5831f0c124dc439e865d0f421bac8074847a0164b5c7ed81ab01263a14002937d02f63d5c040811702d60ccc1a983571f6240540ec863500c2081c423884f26d72484442889111ee4aee002845d26d63fac246841f0c124aea9c1c45d1fd5218e0028635101e203444288db11ee21349bc8862a6fb402c96b8fdb0356024c742898126fa4e06030805f1f623d5c9bfc35322ed4df6742809320164b5c7ed81ab08ba3fac157937126f2042454152f58c6a4be296bc093201600149be937f01264b5c0409266a5af4dfc049900b1d0a3d5c02f818125ea3fac9b8937925ad4dfe049900b1d0a05c40cf809125ae203c44288f726f14df6294937b8eea40529bcc00508ba13347f5901126e7182431786e50cb9024e049900a90c74be4778409381263f6c4318fb11ff63a149b98f5726f64c749b98f5701263f6c7fd9379000a196408b847500ae050c18f901325a21db480a537b8122018c0028633100a247c8f792d120294dce7fd92399d0a05ec91c535d8e364a4e31393248127218c7d88e851ff6018c002863308424a4c7ab935d0a5a144480a809308994d767428ffb26f2001432c847503224bd6002877b0eea404c80a90170e36189c34087390ac6403c3ed86eb16354a4e031935c90c73fec9bc8e8500c60014319842103ba4bd47ed92930a22113445188db10c64dcc7ab807f06a608541c8820f0c9e100413690110dca0aea9b9c0051ff618cc2108e8500c64a4c288844d02f64cca98ac65326294a4e97a8fdb1ff63a1494993731ead4a4e742817b25ea3f6c7fd93791d0a018c00284210cb24ccc9478475202a194c1aa838f07221d948cb87670796404c2f487230e420cbc3039292a5eb3fec742937b1eae0644031800526661dec3ba9013202a405c38d865306be4bd29bdc063000a4dd6319842103024dd29bcce8500c60014319842102e24dd29bbcf29006a061c0475373a4720d4c0d2807f26e548e603180050c6648e29bad33308954dce0b5811726394dc601c88f526df236c406808ca6d7001422e8feb0c1218c432e876d0db61bac37290172026403c80893618c4219ac9abc7a10d3d4a4e002863308424ccc2268511084e374c0d580570ac6110c2db85d70b1212c42579293201e023c3759261901e498432e534fa4c2203a9a2c6d723794cce44d932b923e4c8e4028090a6331bac32e5301821e05e40aa52fb8996162226cc2732631135626a857f09b1) (ReplayFast.packedGroup 6 0xb6a906cf57000e468607e92d4a323001431987490cba404436d92c091ef2214427489b8f761d92415c4110725203600381a9009200140398117259e404c3b6901506ae14b497e4207842e001431984210ef61dd48099015202e1c6c951900f040e3d5c974884f110a229447b844d0cba144436e91772021081e10b8007035200143198073022e14b41039177123e4044477880c86bb001c09981a900923fec002807510563d5c1ae8fdb04b24054235876d1fd6404c18f838f02860ccc08692a086bb20ac7ab800700ea085c0028ffb0c661dec3ba9013202a405c42288a311b623d4951900f26320d747e34845800a1dd480a877b20261c6c80b8633084211342889177253120ae00291911fb61ad63ba90150ca614b41af92ba840f076421088451136081c22683330a2205aa148c215068e0eea10bc007000a18249434133800a3fec0038dd31e52085c4158fb102661dcc3bc90152026405c38d91a1247e241480881a10d6a3d5c7e381c708223bc41c5807101fa0c64188920d05224d0a906c0f705a6495c16d80b50e0e09a28d0c0050c66108419983571eae1454980929108992416002923f20221ad49c28fc68d6b076431984210dca09cc3a482050bb6213c44288a5120a113435a851125bd0c0e24184c08267001c10b900b035a20ac7d88f291ff604cc7ab8303202611ac7f58503162921e60038dd3091a128443c8ebea2ef192c9bf4303800e11ac7f5804306051d260ec920c86070014304930d202a18cc18191768267001c80581ad1e521084002807308d63fac30480430e92404c3b68503202a10ec1ab852d112a0e3c0b5890305e6043409947499e52001c805846b1fd6010c00281ad03b218cc21091a1089a2274451892111b623ac448884d11ea4c1c003846b1fd62c5c29690150e9248aa8d0c007201606b428891a106661d441c890150e364b2c2b151a183b2001431991a1040d483613986e524191c56905865c8ccb405c80786650c421e8438a8738a457199480b4303860600128d0c0050c6614fa415c217000a001c03a8259202a20ac0038217035a01d412c901503ba3ca40028ffb1ba61db4809846b1fd646447ab810f25420ccc107838f07220f2c18883f507760a5c96a5191800a001c03a8259202a1db480981ad03ba374c1a9820f042a0e3c1c8864f07960c441fa914787760a5c26a43038c66497210bc303042d3a163bf900a87030014319922a86073f6c0028ffb0c660c0c7ab83811fd618247428fb103b21dd480a925d0cba14fc1038333000a1dec809871b202e14b495d923f0bca404436e85e1201d3a1600383031eae00140398fdb08964dea43cc0ff048e05b2225c1dd06be46421c0c46b000d0c0e7ed8f291ff6001c0878381202a46847d8807506060d76329835c8703108494f435d83ba084c14692d486073ca40878fdb000e3f1c8d08fb103ba4a142358feb1d0a4054329844b042a240c199835d10f2100c588838108260f441e58303228e404a942cf291fb600147e391a11f62077400384030eea4054329821508d6157c1998feb26be112c38d89030ec221e41c082f30e7e1cf480b86210fa61f3c80786eb17d5484e004865ca34300143198007261a4ba43bd9015109e404c442846b11ee3fac304804322ef4b0c8b0d00f2546405a742c3392541112e0028633084222842254dd18b06150245dc35302d1218e1aa8390909707741aa8653042120ae3b9900a8d53120c268468183ba08541098347050919f62d086a884b3077498a418391be024e49388ba800f3a143408fb100c21a047d8867d04b2060c049900b1d0a144400287730ef2405480990170a6a1c6c7ab80071e524a549ae8feb0c1200e4970900f0c421e8439d46818cfa096404993712015001e38d8005006a4dac0038807101e0ccc4908885247e224447b90110c5e1e947f58681201e1814406c6dd0cb91a0631386808f4b107c30492a48cfb09640c185110126402c74280051ff610843198063089a227444d8921123e2244402877920264dac79480050ee640549ae8feb0c1200e404785550875060e12c809320163a1400287730ef2405480990170e3618c47d8863500c2060c7ab8357232e48fc32890111ff64bc42108ef100f24bf4794921326d5060e0028773202a1de480986311f6201840c1867d26d6023c794803926ba3faa33ec0050c623ec431a880f101a221446d88a5109a4a1419991970ca23fec2108dd08c63194c1aa919684b3024c10bc8272015024e0028e85042e14448d08529202a14ac7ab87751fb6024c7e38dd30eda405c80982591f624a5c19f88451096247c4818805105605ec94d425983ba020c32a917704260d1c14283190f4a1cf210bd1a11d0a085c43182590c623d5c10b8e85000a19f480a876d202e404c9bb81a5022e0c7c2b181430e7a172c02791608cfb09648d086311eae020410b8e8506ae4c749954259a34218c47ab8081042e3a140028807101e203412c8921110a236c7d888eb112223dc42681d90c6a081c19992fd1e5200d49579015000a1d243b6901720264e0c332c005083e182421c85e30cba123433286db0cfa403c958c62126ad4abe04092fd1e520014328919708ba404c7f5860723a3140c356c41f087518c6742863102f64caa318d1a1000a201c407880d1242221446d88eb11ee)))) (q (q (ReplayFast.packedGroup 6 0x1ee23dac78b0f691ec63c587b090ef1e248af479b8f121e6a3cec7890f391ede3c587b6815b22340564871911a21da3fdc8e70ff521ae47388e4909f239c460484791ce22ba3e4c8850f9120664428818901f221440747cb91b61f2a422c8db114520ee48588ac822b246c08a4827923621aa3fcc9270ff11fde49387f68fdf249c3f74825924e22a238cc9330e3119a64998668901b24cc4064823926621c2410c9131169207e489883a902b248440a4013923e004a38cc90f0e3119a647c86688bc723b42f1457391aa15ca408c8d70ae5203646885728ff723642b947f991a615ca1d2c87f07491fde43e83a4822b208408a47ef903e0452056c8110159004e3f780128f971fdc00947c98ff2004a3e2c7a10c424ab23d6c5f70d41044e03481128f53076c9364525885a14923d3c78f24fd1c9603792288d6b1e348df467787ea3c12339c78f2385199603f91b68a7f01ec8d745358f221c92115c1df045513d63c787c488971e3c3e444478f1e1f2a109c1dd042508460ee821083ff076c0ff41fd83b607f20fcc1db03f107ee0ed81fa841f07741074443884e110a21cc7930ced0d763c687a886a31e343d342f183c20bc21a7c42d09e907de0ed81f6862f1e343d6428980fe112a132c5bd2689092603f9308801f01ec98b400b87f64722004c083230d001e034806f1dcd001614482651ff600240378fb103ba01a47788007001e01cc1248005014603ac0788213041e17cc0b0802e800b00141328ffb084218cc1248511088e228c46d88f5001201bc7d88007001e01cc22590150eda404c44e8921112223ac000800b009a011c7f58ebf0c1210e4250866484930a241328ffb001201bc7d8800f02d20d4c124428984ca3fec004806f1f62003c00381a1049309247ed426b81fe028a132c00708ca402c00780050efe1dcc3bc8fdb202a404c099c5352351003e0038f57026601b40078ffa842b01d40ee828d0425081e13283ab04d505362bc84d682670024003800f801e1194805400f801e209a098c6c90e19003e0988007001e402c7ab806d08ca3fea098c007001e0854805400f800e003c1c0937c801f3d5c7d88133201605fc7ab8fb10266402c0358009000a18d400384611fd618240988fc70e92404432687730ef2405480990170e36003a098cf571f6205340988f29051204cc103900a862303f4051413180d6002400384611fd604cc8058005021e13f40938043112a240c4128130851300140358009000e11847f58133201601dc31a81a701423ca40938897112a236c481884d104a4d9475f81c71de2113c144806b03b24cd2144c133201601ac0048333067e40543288005232e1de480942178ae60e9444088d8842b1194004414d800a3f6c7428f571f6204ce035800908ca001a093c0430f490026004813302e23fec0038005062e3f6c093900b0ee61de480a9013202e0e041ab871b120a3ec2093c3171fb600240998171000a3fec3198421000e374c10b880d1e520c447e3846b1fd6010c96890150eda085480b90131f6210441c88393069e0d2418c83bb024e03fc07e93591d7e3bc480880a70e020a2433982d523b208b480780bf10f220643fd8438824f0c5c7ed8005026605c400483111f8e4b4480a876d2026001c80b841107260c641c88349069e08547d881d9101a3ca42358feb0086085c0398ffb0842374c0519215029a011c3808ef11d7e404408980a7113a2484093431180120c5c7ed880d1e52085c0028ffb0c6610840038351202a1db480b901308d63fac02182151f621d248f79011123e223c477843926321974246900f0db64d8210ac009062e3f6c00380050eda404c80b8073026605c46e981dd06a60e441c7820f042a102420683110c9e451a1a8c217062e3f6c00480051ff618cc00383810a5a0d5c7d887650e924c1218bc009026600147fd863306ee09247d8853f260d0926002877f0d6a402a004c1331eae0024411414d826605c40028ffb0c6610846e983bb229e0924807887925890026099817100123f1c103814d2015081e002877f252a3f6c4159016829b00247e3800700923d5c0998171000a3fec3198dd3029a3ec41038fdb261a405480b8411062e0e441c982e506a20eec1ae93592022192c38087bb0ce60a2436c435d800e374c051921500e21c0426a414d80123f1c00380491eae04cc0b880752342028a004cf571ff600140048fb1261a40540a686030c0e085c809900b0e364a5439f414d9ff6001409986330842211c442884f260e053422688a311b623d48c890168013001c0248f57026605c4002807500123f6c1c080a3202a1db480b9013062e0c7c39e85a3269a070a004c0051ff618cc3bf900b06ba002410b80050ef61dd498c901322c240521aecffb108a0d747ed47f38aea10ee2bc84d2824f010c44887f30876049c009521585b644f416e513f87f244fa440c8e711010a4603a81dd242a193c14c829f05210c5e2068316a41b0bcc0a1435d800e0e0480a813302e200147fd863308421134947851111763d5a099cffb000e0014099835d20161dfc3b987791fb640548099017034e0e0438d8fb1256a24121c0c07504b10d760998217000e06a40028ffb0c660d747d882071fb620347ab930d202a405c1c0891f11de46447e3841107220e4c1a880051ba6197436d920d2672) (ReplayFast.packedGroup 6 0x3f1c7d9846b1f593f1e0348445084201cc13581d90c821c9444e88a511ee1f247e3846b01c94b0e96192cb9f5e11947d952c3910a451c03981d900ce4b0c23292f11ffd4b0e03381d92032004c7604885a586119444252c39ffa11847f651478346068480c8fb31fba1dec31a80670eea407c8119021252e407445a827d0dc63ff4102846122564b0c7f64813a5ba4ab440991c3236e00142a1842f08e201dc13591471d67071c75951c381423b2e5548547154d204e2a192dd255a10bc2388077000a4b2c40991c31f69204e03381d904d610bc40c88130efe1dcc00992cf1d924c1476552cb8a864b74956842f08e202840d0819b25961dfc7d58067085e150c3bf8f04a5bb4c242a1844525ba155c2a7843b180d4b7600284450a86171496e52d98a864b642e28004a613001422285430142171496c53078efe3eaa956d2ad25a23d4e0e38f52a5a311847ff87730ef24b4480352ad828a4c1c2308fef0efe1dcc3bc92ad1fad4c1e7ff877f0ee63f64803900903424c161ab9384a53f1c9490384e09e5713f421b47c58f8a01cc8dc47c584d6028c7608049260a3caa052c19b1e56010c9828ec120461c243e2849b253e406c052825b01ce09b416b47c58e12479430786132036407c12d87c4a60b010c0538f0e903301cc40c5303a60609aa97ecef125f94c0e039921aa5fb3af424e803f1d7a029c06052a5a54a3aba792c3fb07753ac607f8f531eba475412d848d02d903968bc806703b2059c0b49267021a0ccc10480e50fea3c9475d80431d613c96742803b1e494bd6208870105b5457e20f806703b2457a978c0131d794b8625b84428f9301cc1358ec3014e059c933810d1e5a00ec3e452df9042139a7b0cf5f1eca4a5c7b052dd88762c6296cc43b1555470e13585c51f5a3ad48a091c2a5ab01ac97451479d0a127444988210b8a1382409c8131d85004e20f80a71d0a00fc009888e9033451c05140c189c2030440c88b69027127401f80a7083e004c40980c0a59f03fc2e28eb99d7240548e14013802604340b352cb9fde3cb427e8aa6a5774b2c7df52b580ce4ad47fe89051f914ad644d890b1fb21df43bb9005259e4ad244dcfc51f824bac3be92bb256922162358fe880cb01947e28885116a04d495a8fcf0666226c7ea52d1a00a4b3e80492cba52e1352962c5570a962a4a961c8ef1f614b067ea8fcd115e3f4295dc0671f8a3f447ea88b5252e3f3a95ac067200e24147e951a99e9a3ecc3b987791f7a46a47dd52af8c6a40447e48fed202f3fec3779016a02318d403387730ef24ab430492af0cba23c447791792256049c7fd931f1e4240447a752af8dc61bbc7e78fd31fa24a5c7ea52ad9ea63fdc8d48ff4a54f489c3719212a54b4bb474252a191de40068f087249e472134895884511de1c947f48fb10eea1ba4803877b2012400495190049e0b3f7c31a8fdd1fae3c8c78281270ca2223c3bc912b1fc64c7c38d83330ecd4a7e246849b01c2096c80d51778eea408431a931f0ef644ac80f902311de1c6c7d891770dc640727e3cffd1f8e3eca94dd29b1e560654791529b8312062c7ee515f814e00fc8af5299a40e138a742c03f1d094a5e38d9176a52b184c356529180d2241490a8fc0a51f3f2428b8fd2a50f15fc2e952858b3a44ba93fc6350c823ffa936d2151dd549763648212a4570f3c0e052299eb2144c7b14f559e9a019c7aa89051e9d48968c891a1066a46dc8d0863500ce4c7c42688450e4a486e0e38f54a42b0cd409a52018c8a4d9a8afd15f1d0947be01f86331d0a4b7422651d98afe173a3f8c03f1d0a18cc3f851c980ea23aa8e3ceb31eb63d547a9863300d200fc3f88e84a38b12748e1c03f1d0a13848dfc821112546e60e38f589de317147fe4dd39ba63bc28dbc1c71eb546be3ba8eeaa343071c7a65191838e3d428c3c49d23c945869b191e4a2bf004c44751478032059a8a0ceb5093a3eb288bd1631f61405e9058fb0a02b3f5c24e8eb8a0273ec4304804311e245e43564fdb9ffe3bbc7d78fc511b618d403382711fb60744806501186664bf2807c48b09ad3f6e7ed8ef51dde3b9c377900b9e521c927edcfdb09ca22c489591e120163ffc3928fb4a0173fec7d7800709b13fee03392f49fd718d41024fdb91b61bbc7da8fc791ae04d27d8c6090cb93d5e31986ef244e3ca690384e49e3f1bbc37390269e0b3f74778cfe50ee63f7a75fd2c926413a1624e91d49207240c3924dd38eee1dfc81549338dde1bb4812457d8afa160c2694927818a00ba490c0071e423b8c4828f1e923f09c4806491b8fc2106a489c59d07aa070a487c59d037d242e03489058e4a19041388903914a23dc10248f9a39e16d40a648ed89aa23ae14788e78c9e084a472c7751fa5236e7e286ef1ffd23662da874091af0ccc0b4443ba39e16d421d48d58eea4082469c63f2401234602f921a8e9318d43a448c18c0a4c6245ac63925e122be33591d8915b1e4c88b48a987924502135c04704d50c460388310914706ac967489780ba4bd244ac6e125b1224603092f8911b109c953488580de4c32440c421251d21fe380922490fb075c8dc48798f12471a3d5c7ab23891e7e3c4879e83db075c0f64435883e10d221bc41f086d10f620f843c84130764104420383b2080a226c421089908160ec82048f671e2c3d947b98f16)) (q (ReplayFast.packedGroup 6 0x11847618fef014e00fc24e80c0920b001c03a826b11d61354002800700ea23ac2e2865908c2241437184e5116645e43bf8773255a3ae474283811d9124167f991c51d8d2066371834b9d0a12743e44135891e2032052c0050b8a0284003807511d6150c47c8aaa80cb1dfc7e0400780ca3b9c0028007026a3bcc0528eef1dd211bc77a86ef08d63bb432092a11f6104d600280651dce001c77480a51dde04d42e2900a826b1bbc37686e71dea3bdc0728ef8814b3ba4232846708c23bcc77a8eed0c6a1bbc7d888f31042236a032c34b00d20014052800700ca3ea409a8fb508de11b47d98fad0b8a206427288b3116245e48f09227022611242ec8fb90a8e039421a849b1f6d206600286ed0dce3edc0728fb8826b01a431986ef244e227c41084e50b7e17142b18fb280cb0014003834b00d202943208725114a23dc032846f08da04d41388819237201a439288a511ee1904138889f1032208446bc8d711b7171427248d78dda1b9c46b81c701ca3d7246bc1c71ebd04d639288a511ee3f247e185c5253e126c7e681351137071c7a741358c8201a440c827d01ca3f3a032c34b12160d2c0028007088a02947e5889b1f9211ac7e180651eaa01cc39288a511ee227c410889d22f21904034881904fa3f3c09a8f6109c904d630486db0dd23f347ea81350cd6235c1998f0d1241235e02191e50d5a123428192b11fa1226e0038fcb06960014392889f104211142a185c508e24a7c272848d0db61ba43718fcd1f9e3f54311866b0d3e1e843bc8fd09027183c053803f046e030c8c191e486970d2c7d7846508ce3ed475981c723510d2e1a58467243602941a5846f08ce11b4039843ba4ce3fa47fe80051de23c9c21d91d28697001c002834b110a10bc409889b1ffe3f1446d927f1f62482c7fd489b88ca01dc80c81c7255d204e033881308ca3f647e288db24fe100c48f481380ce3f2480c8fdd04e21bbc31a840320190d2e00280070a860d2c40992d108e201dc8db81c72021204e1a58005000e02947ed8073000e029423081450a860014957926710263fba40cc8d70411204e796818b09fa2c521a5c0a51d96025c758834b0fe346443bf91b6869700142e28dd30a86019c230926725363c144098b190efa175447c9297205102960508005014a0d2c23784671f663ebc2e292c30a2a144c7a68fbd03423eac3be92bb1f750d2e00280a10696111496c91471e350d2e05291c32595039632186190dee198a052c0a5034206b48e191b8814b001c052846f08ce4ad2052c067000a02942229291120a3d5444d9146814b019c00280a11d9622148a380a5085e11947e2927f1fb23ffc79192f8814b1fc47ac4007814a3b9c00280e51de611bc232846b1dea49fc7778eed000e0d2c952826b00e620647724a5b8b4248aa40cc7251032229477588f725d1206639288a511ee4c7c77f833327091f163ba877b1dfa3bec94b8efe8697068c0d6926d1dc903960528ee7000a150c2e280e51dde001c1a58eeb0f8a2064772851502fe2e342ea841107262a4c07f891290331714039826b1d5e206477a846d1dda127494f481986963bac3b98efd260a3bfa3e2c64102e2027c0d081a71dca3b8c28a844d113e22844108331119e4c042ac8333067e13f427f8efd1dda3bec2368627232e3bd4221864b091a3be437184de86971dfc3be87771dea3bec77e93551dfd039600285c50a8610a4233807708c23bd43bf87730ef23bac77e8efb1dfe1044328871b252e465c3b088f906ae0d2c2de84d70b0615e424580e507260c7c18c81c081cb3bb404f81a71dc6048427e8a5b005d029600280e5014a11b47d6846f1f6617143e280ff22823ad4053803f01811f163e2800501ca11bc0528fb30b8a119c7d78819258614547a647c5800a039423780a51f6617142338faf01424b0c28a85131e9a3ef40d086451f561df47dd91ad1f7d0296072846d08de00147b28725113a20540528ebb1fda1f1407f8ec1014e00fc7874ebb814a00147b280e508da3b2c07f85c50e4a229447b889f104220743208067253e139424686db1f8e3aec24e849b1d8a18648f686631d8e17bc13e86a304120b2c9714ebb80ce3aec053849f01ce3fc413e861923da3fca7e3d1a1202a127424d8fc6814b00147b28725113e207444e881522f2019c072846d08de028404f91c31fda02948dc52c388762c028e3c61b23d946867eb85c50efa1ddc2728ff51fee45de36d93529f8f3b143bb861926a23b227b2c0e508da119c23780051fd23d9498192fc9ecb119c2378ffd1eca3f640d0921a9ecb1df43bb9005200e4d548044f618b7e158a7a9cf611ec53ace7da93071f653ac67ff877f1fb1204e033877f1fb2118478240e5800a204c0728fc71e3646848dc91b708d60014392889d22f23d4c7428eb101fe3aca758c0050e4a22748bc844500d2227c40e846b1ea645dc8c881c7238e3ac400180e704da09f47af92f51ec93ac67589225893647528bbc13506ee2a0a78dd1a1014211143208725113a47848bc88ef237211ac0d481ad0ac23d4c8db92251e36010c8ea8aab09ba3ec27e3c0e5102646e4232921a8fe340647ee833522ed1f268df84e281cb204c0028073228e09ac96180691f8e03947da87f11d6903962178069000a1084039826b03b21904392889d114a23dc07287c89f8f) (q (ReplayFast.packedGroup 6 0xec10a80fd00e20684051804d0096432c81784fd0c12049c80988990db60a2c8868eb183d6104411682dc9b4703f403880490146069c18890b7219628f623689218efe440a188c0fd062228f4881800f2096119c23790d721ea2484800888f1d623d240cd8fa10a7a14546d1836d06ce0cd45ed4eb1808613f421b86ad091a185c9468253205d2486874842f124128f651e82158c5a18d410a904a947b10fc51e90e89bab1dfc87a4a938ef6442221fd0e9152602bc07e8071087e40bc3058dd52196118486b86330cba23bc800904b1d5f0a3407b4dd5887e40bc03890e915262c046e7904b0c5a085221fc071008e03f487480af04a603840fd85e5087e08548658b012095374e09f83d50b4207026e7c0450c1619744789179233247940f5848d045a4a326d1c1a7216d2a4e377908500e22a4a580c635126628f407c80a316023ec43778a9321092c0647888ef22f244ac80090d708ca43d40938f49034e066c85b92d51f412a4e07c86e3220e0a5492b4a3d885e3b74198849d014a1bbc84280fd154924ce0258049008e40bc7a48edd1d0a029444c86e30dde0a2c883910d210a472c14a80fd25ea42da490cedd12070cc424e8aa4801b43a486590f51e2e235c842800d12031dfc85b48ed808a48340f6400d9e2e00340d088e5838e3e8246bc635202d003686590e904d63b748af8e851126205c00648d5883a22be3bc91089143117486590e90dc63ec23e2c807100a466489581ed03d6081498f83c505f2086c1f387f710e60d0a262c06126d512fe3f687e308121f32198c4bf0af21312148c64100de09cc481428980863caa12cc65501e2084a0c2c2a111cd029688b8e84800f029400382591dde22bc1448ee500da1f147798515030a0e0477e888111420cc426a8da300ea193c8e4829125fe0ccc9808ee30092028c0dc8106830b029412c8eef05123b943e28ef30a2a22bc7758185162d1f1600380a504b222bc6d1846f1dea1f1477583811dfa1db477d88d51dfd1f16052825909aa11bc3e28ef4851322bc05282591dde001c03a800505123bf446b8ef308de3bd4472864f25fe0d4c8d748e584b2135246bc2891dfa235c77a82490eee3baa46bc2891dfa144c2e2863d00ea235c32792ff06a63bac0ca8b1691af3be43718f2923c522be052825923863bcc23781ad1dea3bac3e284d491370e1c20942599136001c03a8655014a119c77a84651de600144578ee502fe084c12c91c90d923ba43778b1a84b33bcc0bf80050b8a23e412c8b8c915f4de4781489b800e01d432a8213014202942338ef508ca001444d8ee5115e47243648ee911771bbc55648af800a3bcc2e288f91602096628b8efd0efe0964775489b83423c0a442c5151ea1093e127866f103520661f984148fe3138c45988b122f247848b047718dde1b8c7e746b985ca0c9a060c2290c010296003877107020294034800500ea030423782490d724b9444d87f1113e489c224874f2452145481047f18492208446b87f0818300140038771014a01d406081ad10321ae432792ff06a6226c03481c71eb63d847ab40c18ee2001c06087f1838e3d6418cc1a11175030640c8005000e1dc41c080a500d211142e280c11baa40ac3f8876f0a260a4481492c3205a0c6420680a107251fc64428fca8ee30294003877108de1fc43a182890d721aac8dc91910efa071c7a947f1800e02943b8846f08da23b4324800500d2240407287f11fda40847e4901b0c7a126c3769299244d1fc607285c50fe23f947e08fd71fc24b9c24d86ed25be227a3f8c77d0eee40c4819861b0dfa198a3b8c0070fe220644728fdf1f961dc48158289236d1dc62358fef000a0294034863d0ee2489c814902d113e208448088af1266409424d84e292031ae405248e59032001c05287f108d60014490890111c9248614481c712023d3a472c8e51f811fc63f88fdd20321dd4810828923711fc66e982890fe1240603486330dde489c44f91e1120223bc7d8865d1ff23f5c2ed86070eea24147fa8ff7252e3fca060cf570181247e9039226920b09dc35b48ed888a1afa442d0271e3e3ca40894819814a111400386bf80ea23b235cc44509a910ee2f7869e814b001c00280a50876221440c842f0c12196435f8dcf08e21ae40d68381200e1db4802900911ab13541488319081a0e4a35cc6ef1fb21dd43bd9007200a4024329871b252e1d8435c9002903702c411546bf800a1bbc304800708ca195435f8fdd26f246e235fc7750ef6408480f90230e364a5c3b0901d0d731ebc31782770d72467432e443b800e10ec05280050b8a206c7ff864900ea4bfc10983f9055e077448288d50efa1ddc8029009200e186c900871b0cc61f5c35f87d51479241620188d59fb2092490d481b800e119c40d9379236d206e6e9881b236d10ee003865908763ac43b98381200d10ee00386590efe1dcc0e3843b26f20e047b1443b9ba6206c7a840a5814a10ec40cc8191ffe11bc7fe481988ca119c80c443b814a22140038075000a10ec46a8fc511d609ac80188191d79235603a84651f9223ac135901d10323b0221dc0a5000e01d421d88ed1f8910ee00384652372068414488d51fb9029600380a51f8a119c7e580c18efe1dcc7e083811fa5029600280070a8601d4052826b120a17140608fff08da10ec90d40c188ce) (ReplayFast.packedGroup 6 0x22f42b9403d8c5207f2006ce6721ea00f4817804b008201dc4819103001a412c99f809b0caa084c89f843e8137240c881803d205e012c87a809b03f9003602084611206440c03b88b50019240e233804091ab036419848af82b20482420c61f03f5010602090e8887f07ec04dc629115d010686b809b219601040508097007a40bc02590f5007642147338471086e187c82581fd087e42dc4858f1701f23b741988195093a2c4a21fc09b219600f481790f5083a0c6c8848f490c26010c499409b88da440c01e902f21ea1de4884877f083a42da01ec0410076421404d843f01f243a476e803d0466118486b846d2206182c377887d0c664664478865c887f43a47588fa11e2e026c87a85c521ea10fc03380692096435c9bc8a3d216d20e69bc90b6887f00ec842846108da435c7ab910281370104050809b1f4243d4874817f01363e84020803b087e03e4758443fa196078c8428edd040e0cc4119849d1651026e865804121ea00ec842809b087e3b7407c8f1721d2171442090b711aa20e435f428b808a185c75a82ff11320a2c0f648d5808a185c8bc91991d6a07b47a482f312424962420d0cb21d221048259379049211c2420c03b210a235c485910308ce435a35fc403032a075221fc03b210a011430b823303d621048cd91e5093a43a204dc1e3008243d401d90850092011c04d8f491dba081c119818b1611010687a803b210a240c81786bf21ea10fc48188d5220640bc02086171d8d010646a9103205e01cc020846d1602432c08b80451e92368c75a404191aa440c81782f31b9e066c7a4804103da21048cd8eb51d8f11b48654eb589fa1ab26e7c07301452c06039846d219601145808da391320a2c0f680a31243066c0d089209603011435684fd1e92066c0a14921a16e0bfc7a448d5a05e235401d90850d7f00c40268049008e1afc8654903887e43d40258903220623563bf88d5216d240e025843f1206435c03990f50076421473384370c3e235482590b721d2100c14885c5220e2aac55186430baa1f843314903a1ea00ec8428903006201340258049008e432c81786bf9e923b7427e82330d7d240e21f90f512063c5c214807300764214490904b08c2119c865910321d2182431a86ef0cba02944788edd22f202bc6e78127205e3d240ed912492434de485b84671241240e21f90f501c6119c881890320964de4480425d84ba07da481c0771b4510fe21f883d9d623e8221fc43f1dba3e8487a8071107a412c03588b521ae1454320844d114a23dc92b826d040922d6038846108ce432c8818b0121d120f6038843f1dba011c05180af21ea00ec84281dd030a441c41e90d7085211842338655267e00bc86591030e1a084c1fc82eb0dca0d940d38f4909fa2bea41ec071030a441c21f8edd008e02bc7d090f50076399c222806d0a2a18e4226853d113a45e441e910308da10dc32490cb205e084c30b804523ca0a5c24680e107b2098a41ed1070076421432c86e50e1a302235fc61703d6459c356443f817210fc86b84612196240c874443fa1ea3e84222843e886f192430f92ff042607f489f81fa842b18ac0fe41ad879a104c1d88266807706b410a803b0d7e412a0d6c03b2096085478b933f08ca119c87a91030efe42dc1a988e48077085478b843721d203fc76e81ad21ea22d47a4818b0b8a00ec41e8eb521ad20f605380670e4a227444f900b102a207440f86db017e039c0ea822d04da100416a4437835a43d445a8f49107a440c23690cb008613f423390e921ae1c9444e91790d5a10dc3018617093a40bc76e804b1d8b094c0fd48d580e60684051483d835a43d448082151e2e22d47a481ad107a40bc46a90f4907b18d487a80670082182c41e91cb10fa42dc1168ec511de44ac102826d04fa0b5c883870122193b1632e86db1d860b7241ec635107a466489588f1040a197413686db0efe0b6c85b8ec3882244320d6c8b51e9211ac232846f2196435c874910300861c9444e917923324754742848d1dba03fc75e816d035a068c760d0b7242a3e8275ec22d04a621f48174eb3809607da45aceb321ea22d475cc46521ad22d675990f5042a3c5c45a80ff21d23b7475e904b23923ae408991069d7b3acc87a88b521d203fc76e87251d7322748bc846b08de432c7429102916b3acc87a81a900923ae445a904a9d7301d405148b59d6643d42379103042a3c5c0348633244e229447b8eb900e63e8497490b700d218cc91388a511ee081445a826d220e4bd48864eb99d6643d40d493109d6701247598fa100e6066c05182151e2e01247598fa103363ae486b806900e603fc8748edd0b8a029c75e904b2392441c089889f103a208407384e504da1b8c8d991029d7b01a408b819b00e6190439288a511ee0594199931e9d7716e429b4eb980e6028c07f90e91dba171475ad0e908c2119c86591c522053ace10a8eb1838e3c5a6d1c461001924ce27e8311a5da1ab210ac215062211ac8654311842a0c44232846f21ae440c87486331265085687a8da31e920854881800f209611b4865804309fa0c44025902f0c2e119c35692ed21ad085687a80fd1baa42dc7598fa1042a432c23090d7087f14f428a8aa8842b368c7a4843f1dba00ec10a80fd09fa182409383112026226402586db05164434758902e9d67368c7a4843f1dba))))) (q (q (q (ReplayFast.packedGroup 6 0x440c87486e311b71c345564849a5c21402125c24b077500c68748003220600c40068eab006e40bc01c90cb006a3d2442491090c0e085c86b91070c5e1b8c32e88f31042139422e85c521e921263158325088603640ff4217a20e000c881862f001a3aac0319227246e227c01880370072208481790cb0c5643a43718216886f000c8818e6704a607ec1428629152642da10bc4e3091a110a007c62f254d000e883821721ae003c84280030522412a001c8492196441c10b90d70c72003475580031cce01ec21b922f205d10de02c84369093441c10b90d70c7200347558039246d085e001800f210a441c0068eab1cce01f487482170002017c0308fa120963b2c04888071012117c8bc882121962124817843700a23b9c76e4849a1d2077403e84291206212476e8f49015e4cb210bd107001e42140068eab042e3d2401a818f01122014895829d20962024410880722f2000c874807d1cce117c8658ee71dba21248178051086d21260068eab006a185c75a8ee4842f0034755821700720b7210bc00f210a441c00190e90dce01f4214800d1d560234402880922562184410829d209607744248edd015e013c10b802f022e3e82424c4e3093a0b7210bc145220e003c842829d2096000c03e8647042e084a280c4c725f50a7631d8500842f003c8429107000643a43738e6704da0aec2008403216e212414e8216909306e402780af00fa10a48a7802f023204dc09d83bb052e0dac1c64003801e4214883800d1d563c5c00190b7109244ac46d904b0492239251ec8211011212600190b710920034755805d100a0232424c00d1d5600c401b8035205e3d240cbc61f02270c6c0fe4003801a3aac0079085220e044c0018039219611a487a819726460034755827700ba4bda089c00d1d56441c02e8615100a4784089884921ad236e31d889081530c040544849801a3aac02e800f210a185488388091042118c87490f50dce236a30ac00d011a3aaa12bc61723c902a630a81ec801f095c81790e9001a3aac0548edd0066003c883808d100e45e448188492195240e30b918684af095c323890284af095c8744903a1ae441c31c800d1d5602a424c8edc84af240c86582570c3e02a476e849d06622a941678662920702a476e9107001a3aac424c45f21ae207631c8499806648da12bc61f001a3aac0548edd0066441c0fd801504ae3b1c825431185ca0d9212bc61f03f601547a48059219607e40068eab01523b740198257216e0c74771910921ae184c281831084af441c7a490cb01523b740068eab06da063487483311b9e127486b8b1308c606da007c00d1d56018402e904b001e3c5a10bd04b0c7608120f4c19321e9039e00681911d5502a6883800d1d5602a485b81e9209619240078f1700ba085c87a81970122201c402917923c24b6c08990d7010646cc13680e70006095c88492a905bb117c8654257893246aa10bc00d1d56003c78b805d220e11a48658039011a20148f08113120507a6883800d1d56018431d81e91e2e09f41028849103a039c00181c883d3441c31d80fb216e00347558191015e00347558061216e48640488fa1100a01e4895820504da03da054cec321d2441c0068eab1cce02a41298257205e00dc0f4904b0c92003c12482171e2e3e8486b8b01147907a60068eab21d202a4129902f006e08b488380610c7602340068eab00c200dc4038805233244ac0f4931f05e60ccc1c540a981520b747768da31d72412a776c00d1d5600c401b81fb205d3ae6883863b001a3aac03081c91e2e03ec169826d01551a069b7884c85bb02a4883800d1d56399c2f2861f205e00dc77690d7042e412c0e48f1701f60b7424cc7092219085e04186808153003475580a91d7240bc01b82172096003c17cc2491079085e77690d7220e003475580610c76072478b80fb03720b4c7a4826d031e4a220e4c63b00c209f4055c08d242e0812054c3bd074e0ea41b69107001a3aac73280150062014c028804f219640bc7a486171dda435c323818f0152412c030863b011e201c3e29199028a07b41b582f3071502a630b81d7083e00347558e65001e4bfc1248f1706663e8402e810f011e201c402917923321fd49a591e50d5a07b405580a902aa16bc0e4849909f20be410b4eeda20e00347558eeb8c7248da773c6e7093a138a771c18f001a3aac0308ee30115063e0068eab031e3b9623190f49dc7191c404882121d2127427186db0cc53b1e0068eab001e46cc78b826d00ba029c95c90d71d8e022c97b88049d8f00347558ec71d970034755824908c642dc0cb90f49d9347448844ec782f63e8275cc251062a07da758c6550425373e31c8063006624ce49992269b4709247d0800f0c92441c73386810106435c5808f17001a3aac51ec05d14792c06006817b1d550a1612e825303f649e42f285e7061a1a04142801d042208ac1a683ba947b044c499d2030115097618a825c92171bbc32e48b5893a3a1437787c8801b22d4881800d21d1068e9099226807747948b1865c801b003423590cb0076421448586ef1f6223bc23290d703462486800904a834700ec84286ef014a3b740238fb111de47840068075244e01b40348fa11e2e068c07c80a29217003445a91030c663ae2481c46321ad22d6237800c887f010c17f81ec813701ac19a931e8083) (ReplayFast.packedGroup 6 0x201c402917922563fac98f8279053e435c8748013067605ac22e90ca84df180c3058607205e09bc884416b883e182435691e50a0613e42478783122a19a438c88e880273c5c0c09103031e42140068eab006a0174018904b011a201489581d906da18d498f829f21ae43a41998807233245e47328fa101020694295816b0032117486580130c121ab476e87c50a063af481791090c5207ea0c7c0312096003475580351e2e01743408ffa8303003475580350062412c78b805d05fe063c86b864103020be48424181801a3aac01a8f1700ba060404642ff801a3aac01a8f1700ba023c402912b100e45e4018904b001a3aac01a8f1700ba060484292f90bb2190486b845f08c6432c75a90f48303000c37f880523c2201c8bc803120960604125c72521ad0606772800d1d5600d40c086030c3a092a17cc6811121092e75a90ca815301540cb40318932440c01882f9216d00c678b88e5001a3aac0c8807f0932440c0068eab00624214125902f006e3c5c02e8615100e466405491090c36177c0ee86b305fe3d2408b843f1dba081c1198105150910fe35b804f2196185c476424b8932440c125843f0005177e24c91030496177c865861d0301177e0b884992206092c0068eab1e2e017400180390f52442430985df216e10fc8178089100e45e48cc81ed060a3d240d592a921e9177e0068eab0072000c30a8807233202a42ef47a98932440c12591c700051c7e38f82f08d6f013c213802f019a110a359c00d1d5600dc02e8089100e466440291e103da176430b90cb042f0034755805d042d177e817843f8c3e47b210bc45f042d10de21b843f205d1266018824b001a42148748109117510de301862b0c523b24865432180aa0c841ec81f686b3231c28d434d88ba375214fc035246d0a6631580590885092e78b80030496440c12ec6fd2219092e001864f049649740068eab00ba020c03f90d726ea3e82125c00d1d561b6c001864f00ba399c85b824b04224cfc97f829f0532435c00f8015051e40bc12e83bb061a0bc42f481fc849742dc36d80030d92092a12ec00d1d560174147902f04ba0d6476e428f8c660a3a125c347069a000c327800d1d560174109801d002a020c86b8633049640bc147c0370c1602b2125ce67051e0d6476e825d04950d66319800d09323aaa147c1f703f60c542f3828584560eea0c0d1ed000500c6001828f0c9e3c5c01891030dfe08440c08807233247b400186ff001a3aac30185e70c3e186c36c902f221216f41fd803703d607b4180844b045a42dc20882d480633c5c0188181801a3aac02e85dd1dba0604817803701190606001828f0c9e00347558e6704a6014410981fb050a01fc31590b71f42432c0c08039011d00c60068eab1e2e0174018427582360d3a0f4c5f70bce1cfa018c80523c2000c147864f0426020c26c90d68007441c001910306b240bc018860b0c5e09d2018c0311dba441c00191030c5e003475588f506d207a40068eab00623b7447a8369086d177601985db80ba02322e1c1170636050a1acc35921ea170c1b488f500623b748838003220618bc0068eab0932228486b435986b2170e0188edd220e000c881862f001a3aac2e181e980c6024486b90e90dc60294865845d03d1170e0068eab00623b7421bc033011909be02c826e86b310dc1ac90ca886f201c8bc800d1d5600c476e80330006440c3048eb525523d24884803d80aa0c9401e43598006440c31580590efe1de485b910904df0c740fe4217a44e435a056d261011900c60068eab042e435c018805f00c23e848259379042e435c0068eab00620184825865500ba3c5c02f8fa100b6000c88180ad205e182c883862f1cce42dc13790850dca4cfc109865d07f20d6414b88f1077646648e581b91e9109be0068eab0062017478b80af00c2412c02d80fb1d5d00c61378003220602b4817860b0062441c317800d1d56023c1b488f504eb197437190e884df000c88180ad205e182c01891070c5e05c413a826f100e0da48cc88f503da197417986e506fa4214886882b216d09d610b90d7001a3aac02f80611f42412c0c8883884df00c430a40ad8062003475580ad1e2e017404680ad1e2e441c00191030c5e20141b4843711fe23d484286e50cba176c482412f801a061c75540ad815a014410b90d70852076c03e80af005e04344818f49006200347558e67098e09bc842825324aa168425d85010f52047c1798fa100be05d4047812f22fe202a137d1070006440c87486e3055e236a056c051042e435c21481db00fa02bc01780e312063d2401880b9220e000c881862f001a3aac73380fb21d24214371818701220da447a8fb10cba432c30180ad00be3e8408f8848815b441c00191030dc618bc0068eab1e92061c048836911ea19742ef85dd0bb62024410880511fe201c08687f50d6e138c27286b304ea09bc24085c30f6a02b449e490380a2085c86b842903b6240c78b807d015e00bc08d821721ae399c0dd8500920701440188da3120642126d1c00d1d5601748838003220618bc3728277011a20241b4886111ea0ae47d8865d045a432c30387a9064a4422481c00d1d560174018808d086f0034755805d00a2000c8819107100a44ac21b904b04fa3faa018c00d1d5600dc01c902f219618ac018890304a63bb2481d1070006)) (q (ReplayFast.packedGroup 6 0xa7e423892c852718a40fc428b92521ff43c342898e5a43ca13dc0d5038509e6130826f844a1a7a12ec3f30706447a125c05503ed080e30f81f883db16748b4419b8b3a070a0cbc3f3070e105a0c6c19b24cd061630f804b03f506060278142825f06ec2c4411580f2449205fc6410409004e39f873905ca48e2006c11905e1000e0098003099a435c05f902f0006004c018904b0c8200349178eaa817f000c00980bf099a435a05fc00d1d5602fc7a480350006004c018920f2095039e2819294817f04bc8818003017e003475580130062412c0308055032e42dc08a811703022014073818d011d0606001801300622482097c00d1d56000c009803120960184097818503023d2402a803d063644240fe86070c56432c01c808f100e1de48bc90f50d5a06ac3988b0c830304bc00180130062412c0068eab00c206020c2c12f0006004c018904b001a3aac03090b7030a00f4549418d807200cc8658edd015e467a097c00d1d5604bc0c890b6825f0034755812f0636061c7a4412f82e22c047d0818d025e3d220c6c0bf03b6004c02a8117064207f40fb85eb005e48ec05782671d860e4a05fc00d1d56004c03c8fa102f6004c03c807d21ae04540018031209602fc0068eab00c20c6c0c2cf49030300d489a40bf801a004c03e80bf002a07f43158474822b000c00980311d82412a05fc61f000609748f6403180f60612009c0131e2e00c4144819d11c900c60068eab1e2e017405f90cb00720234402912b100e46648bc841f0026048c018904b03b2000c7338e65216e0a2c0c0818d06660d9c1b182eb263e4c84101826f028a0b7c17285d90c6a435c136827104f209ec35691030852020484284630dfe0b6c0a190f50496015427b8edd205e029c0f682fd0229063641e829f002620f485b8171033e43d4137800d1d563c5c02e80bf219600e40468809103e201c8bc92a922120634356855106ea0752137c013001a3aac78b805d017e432c01c808d033e43d40b8811703020a2c85b8805225600c482580031cce4c8410192cd0efe435c1369085220610a404086ff05b6040c125c04f0372453c49341819e2e23940c0829f001a3aac0c08f1700ba02fc8658039011a201489580130062412c19983672642045c13741819e2e239414590b7001a3aac78b805d017e432c01c808d1012207c402912b100e45e400980312096000c0cf90f5255244240c0824b0d7e421488682930e020b743e18333263e1dfc31691030db2186c17cc5f70e7d0b7600186bf210a443414982fe853f004c08b800d1d563c5c02e80bf219600e4046880523c200c4825816502d2020428890d70c8211320c0c18d001a3aac78b805d017e432c01c808d100e466400982f303010a2e0068eab216e06442008f1700ba02fc8658039011a202440f801303aa071c7d08289033e092c87a428980263c5c0e38fa1022e0034755805d017e432c01c808d100a4784018904b0e4a09be86b8453089e059a125c5c521d1063605f90cb0026185c01e902e822b0e9408a87f4830307b4192902e817f00c4825800d1d563c5c02e8e65017e060487a8469220606348178037011a182c01b863500ba201c4029199225621f40f688971fd64c7c17083c504f209ec10bc01110a208fa0c6c0312096060487a800d1d560a6422e848d21ae43a439288a5253e203c0e780908303060400692f31d5506060c69103030209bc480418d900a478401882f9209506061b488f5100a44ac05f8edd0026015c018904b001a3aac78b805d000618d47f5865d04da1dfc3bc86db216e442488686272526110c2f885f7096e12c436c87c1239902fe018904b001a3aac78b85dd100a478405f90f508ba092a05fc0bf22061dfc85b8031209600347558f1700ba02fc88186350bba20148958891210a0814136836911ea02e4137865d0db64434208810305b502fe0068eab006600c4825845f241e435a009c031209600347558f1700ba3d2401a8013216e0634044880722f202fc2ec86410c6a435c881846321ea0b7401a8eb4817f3c5c0068eab00ba00c48258f49006a004c85b818d011220148f0912b100e45e497c90850302440c10b90cb21d21c9486b846321ea0a2c75a8289205e180c24e80bf02d63b7210bcf49001a3aac01a8f17002642dc02e818d01120604881880523c2085a0c0c0312096004c85b800d1d563c5c02e8f49006a0634044880523c2060414f90ca830343a400990b7001a3aac7a480350062412c78b805d031a02244039179100a44ac8cc91cb205e4be48428e85017e060476e42ff8f860ffa17cc72508be435a14fc725069a435a0c7c62b00b207ea0c0c807233245e40068eab006a05ac301843682d701440fd40bf801a3aac7a48035002642dc78b805d031a02244038815045a094c76e80a7017d004e0068eab1e9200d4018904b1e2e01740c091030c6a063c842801321ea1314403880506d245e489588f50f4a3fac865826d04de197436d910d08220b6c7a481812206063c84280312096004c87a800d1d5613141b488f50c6a00d440391790f4a432c137865d221a104436d8031209600347558f1700ba3d240c09103002643d4262880522563fac13688072332063c842803502063af416a40138a8606048818031209618d40068eab06da00d40ec8f1700ba000c3558e65011a) (q (ReplayFast.packedGroup 6 0x30a472c3d511c909660418258a41316c4904433b87d60cea8e1c5990605095e0228256817f01bc05f4ffd87a23ff2073c04301cd0636039818c9ea70f247a9427b87b209ea732c59b1cc922060368880a2770f0c89d50bfa17e1db43ba877321550c4e18991c2a373189c8dc4ff187a23fc2884c5a32211482e0e1914701c148261f887b4867716b419d52038b6e0fec22551d381aa3fda8e8c7ed2311365e6cb8588a3970ad48f451c98fba46028a1c54522851ade1f286af056a1ada43ec2a5055202bc43e45dd87a6177419451c7878617623e3c7c709ad47162d081c28f8f495c03e84d0896b0ff436387c6895f12bc25a858890230e6c40851c382321c7a8dcc057088546de037800ea36745e48ea42058e2a08128d6c62300a646b28d7c0610e9146b625c8442a33f01448cf51a98c324bba8d0c05911a1467e312825f03f503f607e84d29fe71c1430c86a291a309547f9463f8c7e23428cec0610119466e8df91e4a333181432e4eb181063ac214ec27324120a7224bc4971019464621484d0a21f04ac88746818d020a728c3c61925a61a8a8c1c6490cc545fe2fb86a6851f018c147516780de1d228b0c66b243920fe0f88260811320fc044417590c20af2061c05f02ea0222053c0a70185457e30787c923c9456e488808c9027128440948fd91fa466c8f2427784ee0ae226dc42909b519c63c986710b11451e8b2804f203d450611382a8a26b109c21584baa24b1a4c3468600a2471cd439b8600873317c42f2873e848703740e2423d84860e6411e4dd18b72374426d511f81de116426a511787aa02e40cd510f8b2a1ccc3cf91f5220d44363778786a2130f741ae510789d615242844f518b463d42444c8890809407e2d1901ea20747ac19350f58b7a112a1cfc37b073d43a609f832ca1af15d42bc8f2aa1970f0415890caa04f168c81342ab8ade123c28342a785560ec41534ff787aa3fda43cc58f105621e2865c21b047d42de05c8102a10b1a5c25d4ef18b5e0fc427585930e623bc2816c7d50d8e40b2825c15d036940ce3da84b111970dec465502f8e963c8a816c3fd088d40ae3638743237940a62ce9132a04f04fc80f502581ae4592810c59b0b6e1f442e9501f87ba0702787c59b1e1d407606b81bea0370044413822e92370b4448d4ff18b363fc280cc3f50549405e2d985d0a02b194c10850118b2221da16bc3f505ad402e22c8740a0130f448bd4fc78b620fc43ab8fc6a00f0f2c1c48416a00b01ec1075003a67e1352786cf0d125140063578fff87e216c43db4ffd87ee1f4c20b4ffb904a024c254856f1eb102de24580b69ff30fd416284129fef04fc0de4ff589ba1ada7f9c62503f53d6e1fa8f5a85f3188417c86a29fe31f7c8bd4fef8be24af27f6c5970f39085e10d82169fd71e2c3a682e124921ed27f4c59d06453f9615988489fbf1c8c0064fdb8b361f7c9404fd78f0612c43da4fc782a63efe3dc912303950c8e3ec83229f7b02e47d74fbb8022214411d41f98c4a07e27dcc59d25013ede2cc887a9f6b12a42b685c69f670f3c7d7c12303793eb635787b2860f0b841b983069f570f3c20b4fa18b1a15442e34f658c52189418b4f6381ae45aa7b0c3f5058e10627afc5550f053d76184801110cd3d6e16291529eb315442844f5584360acc11f4f538d12165c3cf4f5187ba45ea7a6c59710f13d2624184ba873f1cc41e08f17111210141cf839d047e0c2441388549e2f214c4348f16874303b4084422f874208bc1834f2d873a0c22795c6c901e2135a22dc45b09a93c9e2a3872d0f053c8e27585470a3d3c6e2d985d29e2f08fc1d083089e1f1f6c9404f0d917a1422771c48b1dc53c163ac875d1e071a543478600924316b44904eff87ca1ed244dc3f311353bf607882a29df71cbc6ea4ef98b520c9277bc2cd256d3bd61ec80d5037a04dc09e827b0af20254017923b120a03f405b4ef389d63bc62a3874b0a1224c43da4eef8d8a1c3a549c3db15253b962cc85ce81a303447724eed84420b0407886d707fa0aa2773c6af0f6d3b96063802e9dc703ac05b4edd8afe1302765c5d50b9e16dc3f24ec9901a22f4763c48f0a093b0e3fd892c9d83452c3cd4ebd85c21ccc4804eb98b620c9217ec5950f060bf43cd4eb5880a44e43ce4eaf853e128a755d2450f69399e3ea85d49ccb16dc3e885d09bab0b84480c3c712012a4e2cd8a929b9f193c1084da38b3a0702580c6c707fa0a9403d82a8864316c4190490787b2241a549c7db107124863a587b4920f167413d490581aa06f41338261027a240e31281fc92030c2441388ff92521e6a476d17123cd239609f832a886f0f3415f843691b703548b248cb8e621e0a45dc123038122862cd9280912f15dc8e748918aba473a43ec07b005d212635786b6907b167435948398d3245ea415c92d102b21ac2e347f5864a1cb43e2c935124a479a3d4c3770e9a0c943968555096d1e962ca88768e331cb43cb46bf863e1cf235bc9070f6d1ace3f092808cd349cc11d4615a39a1cfa305d15b0611177e49a892510ed17761da82628bb31654396879a89ef1d3488744c5a2ae1e6a25bc78309631ff449b4499917a141221fc2c5086f0fd420c43ff87ea0aa21d2c4eb0a350d362ce922a86771d5c3da432587d60c863a687b485ff192410842fd8ffa24a216ec8cb1275) (ReplayFast.packedGroup 6 0x4b7478b8c0ea803035416581bd230a0ec4130890384ce015448153ff871e106a1f3c3e70f162eb45de8bdd05c24f6c49a830c83f3063c0fc927906614ff69da8850a4c747b43219262a7f70f1c9fccee722ae3fb29fbd1570f394fd693c824b03790d1e1dd834705454fce9e68c0f22161a0c5fa53f1979a0df458c52a78e7a4f3484752a5a54e4a92973c5a325cd457630c915ca79f18a439d53cda79a4f3c66953cd8e5e4f3229fc53f06b54a9e0a492a6a7df036c9f6c13d037948e68a492390b114fae1d3835ca7d305140e553e78aee4a0a9f2c1bd0e66048c48053b7a76e3d320dfc5a1027a06fa89cd13923d11e16258878485af0b5c20b4883878a08c418082f511050a4e14981f906a14c163429304a7c70efc1844f17a2ca407c05c81231e2d4f86342913a837f03740df425b84b60b629efc3c30f3947c632891f0a7bb231428e53db84360f143fb53d98b2e21da982c72f0f310dc6170837126094e5680f914702854a7e42987f705f608ea69ed29f1a7a319c3438d64a53f4e54341929ea72b4e5463253d787b60eea9eac2610cd64f4e312869ea7a31d442a38782a79f1cc46a753cd8e5a33029e5c5bd0c02486436887cca76f455c75c45358a6a4edc656453586f60dcc670414d8aea0532279c4f30a6933e63a68cf8a7931f8c21b53c7878e3fb21b2c2eb06c94f163af8264a78724d449053c18e361d8a9dfc73117fd4bd61fd92f4a77b1cc418453bb8c8e18029dcc4eb0a0d232e2a388caa76f0dd465353b5a2423b9a642c71b07321d8a1f3c3e7190a0fac64f524787d61d5c923833a9107220c4978798a7670bac1dd53b1809607f29d7d15712414eb630d86630be21cea944c64925114eae80a8dcf0f99085602c8214a753006400f80a2a74f15fc25e53a587ae4d5420b53a3a74633e468053a38e9a1d446ae53a187ea0b1c8e446d3878208ea366c6cd0da54e7e3a684b6a73b0f0411f539b82923dd29b5c3d726d60c5a00ec01d002a03829ccc65f08a211d29cbc3d502d5129e9c4804b064d05ae09f816b1fed0a7e253829f1e994e563448d3aa727187c30d832ca5f3113c2dc92f8a007400c15353918bee17bc3b3491d8d0a1e7a438c87112394e3e3298766a71b077c0ee82a4a6df4acc9b746f38ffe1bca9c5d2730f314e26193937103f51b5631286a08d9f1b3c36a8600a70f186433193858bde1a829c1c6ab1ffd4d7e9af82a6a6df0a9c8a0820b005d49b63c8926c8f8f16f49b787c70af2122c93f5355a6aa44229c0c5551a894dfe39488e8848716841ea8242a6fb13c42c4416ba6e205ac193537b824610bc2875377924617629bac74d05f94dc6193862906554dbe2de86c509061f1a9b6c825012612942b785048f3f0f2411f92730f3d4dae194862525414d961e485d8a6af0fdc9ab536387ee1f5c80353618936095a140c3ef0d5e0a021f3c3e707de340228fc75109d6151c0a9851ea6bf194c3b1535987ee1f5c20a53578fae4b4a98bc643262d4d5618f901ea69b168c8b2825b062d4af695e8be8a69301c403a82a2a56b4ad45f44fad84be0712186c3e71f5909361e9830d04994d163ee841aa687114426a53398fc6106a156c6d705594cd62bd920e99f31d2c67c532d8dae09943298486849b09341dd532b87a6050406d81bc808f011c0515323a3ea1e5a98ec07302c94c668f68663262f19143e65315889e16e4268530d8e720cba345c66711f61a2a984c3ef124117760f985dc905b024c416530780ea4bfa982c14906854c0e3628710a60316e41fd875f25e54bf62cb849f0f39374603f8dd0a5f7168418152f98afa14e297bc3c30f354bd63af87cca5e71b143e64fad8e9a3eb2978c69b040d116e36a802f2566116a977c4890d9610e2974c44f08e54b9e8a491b0a5a71b1496946b58d2e1ad2972c5bd0d8a1f1a971c44f09a94b8622b853c8a5f1b1c29752df83c24a6a96ecc0d1fda2fd2472c3af11c9424e25090929dbb15d476e52db8f2608941dd52d98d0a086c11d52d580a20382969c5bd088d4ace07a92b2a27b0b9c89e52d18abe06d217ec72d0aaa0bf2121c1410485495e92b801524a94b3e39c8328a59b01fc10952cb8e720caa8bad1750d154b0e09d8141005d14be2de84830b4214bc26852bd86fe0dd45b152bb86ea2f7295cc6290e714ad61bf8b18a563140c80952af8172432a956c46509a54aa61da83ab01814a9e0a98b8c89b710ac26d52a596c6052c67c52a186520cac02a81faa53f1a14627529b85ce00ba94ac7511e4d3d7e3968f5ea4331d7490c4487854a4a241544485890a121c11551bd8ca21d9a297c78f237a162432887210a5e1d9a93fc1c124fe070a060d14f01820eea948c05110814a2603d92fea4ff013c0704f058d8a16f41fd8f050f9949b617483baa4c317a42f28766a32310ac8c8525d814611d2922c6c50e1548e63908600a45f02d41155229861a0eea90dc31b040d1b4e3698600a4331d64300521790ae432a762c0511d8948562c184ba9fdb1a0c7f6511d84424472909c18f03f6012c23d46c388a6135235ec6bd0d861802907c3d5038146662dc84d69fcb0fbc7f24ef5a3a63bd22b4c63523310aae2b482aa9eb316347ac422f878a08ba3fac5a90fe9242e319890a8cfb005c33e4ee787de3b9a8a1c5a7228548360319226a21f0f1c88740c3806a)))) (q (q (ReplayFast.packedGroup 6 0x10f2a21c687176151063ef835ca87f0f443ef8418a87b106ca1dc3f70fc54bde48c92f6a873154439685970f1213ac2d38fa111ba237c04989250a0a1e5c24a880c91c71ffc4715437856e1012a1ac3d10fba1ad2a19c5bd09a150c61f889209e1b1e943998f0ca85f0fc40e54fad8e961482126c24d0af63eb29a6c3db2699147e2d7851e9eaf01a47ab53f387d24fca279c61b23050bbe17784f290fb4e3443e4ef38b5a3bca7f5c3eb1fd524161ec8904a85b01e493348d380de234a819c3e520654cd6a16847a862b0c6c99a8314a85b4a7423a45dd8c361772a15c0fb22c947162dc91c4915f0f243cd4139827222ba03fc07f24cd50a62c0858709ad509e2dc8538a84b195430048898f3a24941f288889f5b0f4c18d8faca8470ebc1d38328a84304fc0db541f804a0064070541d8b460c5aa0dc5810b0e1342919c3cb246550660c88a82a82f10b42fe85f30ec614daa0ad2c303813aae1398eaaa82710b42fe85f30ec61502a07c58f0b1a3412a06c58f0b1a324aa05c6250d4d501e1ea92c325be5032457c4f1115d50162c7858d15e150062a88aa6a7f7168c8b280af24154aae31092ab0d4d4d1e95085f10e714cde30d861f065140362d488789d5718ec806434587d63aac1a24d0fa66e2db42a68d0ea66f154c2a28b6ea61b1d447cb52db839e2a6a96ac58f0b1a292a967c54b0aa2352a94dc1cf150545fe2f4917ea2bf126c8af52958b4212ea91dd39124c21a9a069c0d3005d2ede1f68bb6a45317b42fd86a6915f0b9c45751eb8b22163c57b4017802e005407b5093a126428a8e2d34709a146f608d8500a263155c2a59400862b0c549144f258f1e0b94792512fa4c245f2874cb0f06ea2c424c8c62f0cb904861738139024101ee3eb86c50b7a01ec26b857922661f1e0e881cf1621179e8a7929b0775090e2f885e50e7107ce0ed81e1048501ee03d87d703e60b3c16181310a5f0f547fb91310af24b920f9c7d700f607cc14341f58cc2110a0f9d32b07aa1b142de80d501de03ac8c881bd02764b0c91d81db04c103068f590e880f701ec1ea87cf0fae1b142de80c1075e0f7c0f981f50913035c8e242438bfe17b496741f5a32203ac07783d503ea04fc7fb9131019e15dc0b5836d048600bc090814502b2122226dc54b17cd122607181d10b56072c41a87fd252a2f52121c1db0bfe17b498641f5a32203ac07783d503ea4b0c0ed85ff0bda1ce41c8832883eb464407580ef01c60f5490781bd0aee033c0e885ab039e26449fd802f1246048441893e883e703041fe81f4818301ec1ea86c50b7a1e3c8a787cd048603c407780eb232207cc961920f0af20302143c1d11545090e2de86c500f60f543c7914f0f9a07d429780f501e60f5493f857901824644174871b25860cbc96a81bc83eb1f5c1ea86c50f8e3fdc09841f387aa17dc917926c83e3155c0fa40c1a62a46f426840b58b22163c2c68d3280f71b142de83fb07aa1e3c17283bb00f64cf405a80c109ae15e424481f1048e070a0f8c22b059249fa060c07b016a16f436284db0f9e0fec3e6940b01821d743ac83d50f1e453c17283bb0fae07cc09d936f048607c4115424380f616f4362848909ad07ce05a85bd0d8a136c1fd87cd28161d743ac83d50f1e453c17283bb28060d54153824325b607c6781921903e6081c06a8130816b122c0f8407b8f9e1b142de83fb0f9a502c060875907aa1e3c8a782e5077602d4a0282872322179c09d802f00f201f403d911309a20d849178579266e44ba2f3c2e507aa500c12193370379090e11585e7048550161ea878f07f60b941dd80b50f9e1b142de87cd281603048a787d7280a04eca0794070262504606a810aa81f1b142de8071232200baa02c3d50f1e0fec17283bb016a1b142de87cd28161d648a79403280a0d5ca078131839e04c2a07c6c50b7a03540779191281b071401785770241502e17283d5027e0e14a01540781821b142de83fb0f9a1d641ea878f229e0b941dd87cf280a04eca0380f126de50260e78944a80f1b142de83fb0f9a1d643e783d50f1e0b941dd914f0182501409d80b5045617e4017807d2225501617283d528060d5c12185eb0bce48bc9b781210aee483a121c1fb261903060a080c103e215e490741f18d8a16f426b40c18282006c36285bd07f61f343ae875907aa1e3c8a782e5077650140608f0303e2036c10340c187aa1e3c1fd82e507760504a02824301824a340de5405802a005c14380f7019e06f20fac55116d904c60e88a8c81830f5436285bd07f61f3417281410eb2006c3ae878f280a03040fa832f2546186c0985405802a005c07b80cf0215500e195871b259550062a88b82a5974dc496553fd8b4e146a648cc190792324294acbed17ca4a545f353fb964e2dd47a68b6aa7e716bc0a981caa2530f948948920a7e317f42f5873e9e2f4ff47aa46d387c216c43c582b7077e086c7738935127a214c9ed888b0da60bd420243e787ce16f433986cb0da22aac1fb844b0f1e30341e78f63230a453c16592e70d4a1cf49f943e787ce2f32379c6f312710f9e60883cf07ce500455543e79e2e30341e78aab087e0f9a78bc3f31e2e2aac16591849e2f0fcc60683cf15563d8c0cb9185087e0abc9f88f16a5bb16c49fd4f178f162eb45fa8bbd07e216c41e2868704363b9c49a8925253e) (q (ReplayFast.packedGroup 6 0x38fc312869f0db636fc71e86330df7404c281826b8e72390a12fc8c115d2371c12f826b1b82184c28189c70df6395c8fc8d888df71e4c3c8878d03b6467c3128d990c02197c34f426b893a2fc42818e631b72039472d425f95d2371c460863304be12740528bf10dde1b8c2818e031cd21bec731425f9182371c3198659024611141d6878d076e370407385030eda223c601901323c211d439786db0dde2f2412f8aa70e4a0caca4480a1012e362c1358ddaa8cb4874a0d531397f61d2c5f94e478c661ba47d84dc19cc6467c6cf4d899b82467c6c080630072456c9894d6f8cbe1f8a0b6c25301fe05b2460cd6f15d211146c488c11c8e365423a803d1c861e34a3294871c7d519630f87930f1a36fc34f4e47807a390c3c983b90f220ecc3c681db1c2a37e4a48861f0152391c4eb86010c92190c6f182a51c8209cc5e04e478f261e4472394650cbe180439689c6a923111423a4e15888a3b1430f8474918336246b7805515d223046fc8e151b2a094ca47c0ff03ee04fc0b64e159b122ba46b78e151c7e00f4721878d290f1284a2ccbf90e5a2fc2a29c3ad0af6521c07f81c29183015415788c10636069c12593a929052306574803d1c86382c460877d1c75230670a803d118211bc71e48c19c160abc71f83ad07661e3431988c10dd623cc43082bd8826100c5f68be30d120af29d4c14301aa4ea2643c03f190d385601e8e430f261e34312869f0226382c6df877b1c7936fe3818e469b1335bc01e8ae9088a1e4c3c68d89093612746df861f1c2a47e434f86f7283547e630f87930f22076c7318d9b1d8a37fc8fc86010c92190c6f493718522397a8fcc9c708de13ec7254e158c3e00f43c987910f1a076c6e0919f1cc6360430980630072023440391790d5a3bac72f86430c021cb44eb4dc18c3e1e4c3c68d6d1b3600e434f86f71dd636726dfc49d093600f46df8dc1007a467c70894591cad37066c78d9f0ef636626dfc44502260c6c312824b1b3611d406a94869b1335bc57484450af62fc46c480a9063611d4125827b290d3626574878d17f21cb46b78ae90f1a00f43c98d891cb618cc6df8e63233e189434f8d9f0db602926dfc6090c661ba432e88f111de45e48f094529b731114a0d4d899c2a270c3c9879107660edc0ed861f0c02192432283631bda39b419b8bd69adf2ba46dc8d891ade2fc43c68bf9279e47e26c4c49b093a36f48cf8d889adf2ba46dc8dc10f221e3439c84450f261e441d683b703b60cac0fe801b009601443008d6f08ea362440e86431b7d37061d6878d076e189431493711b7a370424d8bf117f21ccc5e3548d8ef21dfc70a548b8ef63832a44c7910f1e194c1aa8762a90f012c18d81a72752050a089c055022551dea3b8ddea90b197c600537fa6fe223a574c5870af612f48cf84ba952b04c454a81cd15d1520e1dc83ad03ee07f43128266a88b4eec2308e2099074eec0ed862b284a379c641818e9c3f161c2bd91a1288a130236ac7910f1e387ca4086d51c5152063ba876d1c0e4f3c71354618eda36125dacd831ae20ee41d982a5176a35ca9ddc1db0c3e4eea5dac27317691dae3c8878f0ca21daa958c6531c1251847174db39c1e381c70a8db30dd24ac2a3fc039244950963c9879108525092a3ed4591c2151ee7038e210ef6389a95cc6ef0dc638026e3c7910f1a4ae26d7c7910f1e194c3b045c38b8637949e78ded12161db46f7490b8f221e3c36a45c388521e4c2c385810af6076c3b98def23e218a42e148818b02109c0ed862b0af61e4c2c391f11bde4f3c3b68dec8b871de46f640599bc64f3c6f6860700c6517402c800f121637ac47788f50c9647841b48def110202340488dc7006a05c42e18dae8dab1944294876084bf1e4c3c680031b42097c36a5479a8ba18ac21387930b0e16042bd81db23fa181c71a8e4f23e21dcc736545f9c4e1de470f51fda3fa1974377945ea3fb1e4c2c385810af638b472191f123f94f3e3c8878d279d4d3e32e934f23394cbe40291e1265e23f29e7c31d279d320ea2e864d1cb208b40308dfd053a1b9c71e46fb8df6320aa3bc7910f1e1d843b1851106663afa738c74b1ce13afe75f88fca7771e4c3c88429277551d6028825324ab03ec92a54738f26161c2c0857b1c52386ca38c42923e151be01980351b1151b63bd8e42a8d71e443c68738a8d31dd40015467a8ba18ac21387930b0e16042bd81db23e219343ba8e6b0dba000a643c4a123c9320e3c9878d04aa1b523b5c5290ed528b6641874b190d288e516874b144551961d683b30f1a1e3c20987e4a8c739143ba8e0aa8c31dd471b545f8dc637dc3268e00a8bb1e4c3c881db084e18ac300460d8c1a13ec24d8434a8b7516c6ee8e070c6a3ec43778e0aa8b710a43c985870f2216042bd81db28b647c4300864d28ba1dd4714545da6e61dd4735545b8c4a18a446086350ef637b2460c8c128b31dec73154578c6618d46f054418eea37ba8cdc6090c0e389a273c49b0c1e466c273420587a251020f5c23503d5019e0338271040951561e781bca8a7126c307922700024792102c635040951462cc9280a89f0f34166841883df185c0f7544d850e2aaaa25c6e70539512606b8330a88f0ccc8959320a88b094c0c748fd8c82488244ac4a1007e23f444a542398b21a24698443d8796508c20a41ef83de) (ReplayFast.packedGroup 6 0x395c7108d7f233e18941258d99284a18046fe849d1bce193472c82a504e62b0423284550142392464a8b3d0a92324a11bc4290cfe2ba43c9879103b608dc31b82bd1c42396424d864d0c0218a472d84651c9213ec72485810af6173c2e28d2e857b0af4712846503b61e443c984290c9a1804314945e857b01dc15e8eb108ca138c31dc8eb051b0a34a1444e3857a19fc24d84e303b650943148e4f0cfe2ba42c0857b0b9e17145fa44e3857a19fc24d86e90cf22ba4271870d137e3932271c04b0b0e16042bd85850062138c28184fb1b7637ec6d588131b2e18ec0d3831b275249e231dcdfb075a0ecc706841308062f8a271ceb10d9234c215ec67f09361ba433c842915d21e4c3c881db0c760af432686010c52138c6f684650ef23792271c63509361ba4302865d11e62084271463b8cfe126c374863b08ca39343338e4d0cfe2ba42c0857b0b9e1714579466781fe367401f85c509cd18ee33f849b0dd2076c3c8879308521934300862915d216042bd878d17ee2fe423287010b9a2fc45fa872d0aa2393a31bc23708521e4c3c881db1afe360c32686010c52361421ac76d0ef2361c4858d7c846f19fc36f82371afe35dc31784351ae618dc0528d6c8c6f1aac5749475285110d633f82371aee126c36f86ab0cf22ba415782bd8e1a2fda11bc67f0dbe1aac33c8ae903b6012c15e8435055e1c3411b849b17ed08de157860500ee1b7c355842907720eb41d9857b046e028c1548da71d62019c6ef40a381f202bc051802f026e070211bc2af0cf20ee41d682671b22127c11b8c50886b0af431b862908ca517c33f8ae90c6e18a431d82bd0d5619e42c0857b0f1a1e3c23287290e1610d4a4684110b9e1f9a21ac67f0936107c31786050cce2ba43c68e4f11d210d4523937f1a6523a62818dbb28a6522a394c67f09361b7c5748bf68c771b7c35586791bea1c34701849b08ca26fc6fd463788521e4c3c881db08a2180215ec04b0cfe1b7c33386791c42183c24d893f1bfa18dc0fd8ec5045a0af46cc46378c52119472d867f1c42126c307841f0cce2ba472484fb0c1a291c447872911d218ec31b877d1bce39741c08e0e8e5313ec3c687291a6524fe71086ab15d20abc38684651c9224fc3148e5b137f13ec698493f95d20abc35583b303b650949098de7121209cc64b41d98c5a190c32286491c6638dc6f086670e2e076447440ab80c202aa477ce630eda242c0014755a90251ca33fc0431c5a4eec71e867f008638b49dd8e3d08521e4c2c385810af6076c31491f1279e518a3a2c7930f1a502a33fce430eda1de4722890b1c750af68ba8c8684d7161c2c0875482db094c0b6913303ed097e3c9878d27a5095632186d9052a134a125c7930f1a189412a86a680872ba40218e1d0cfe36d401e825f1c4218cc8cd826b1b22467c71186e90cba23bc47991e110c21d146fa82bd02260c6c2f2824b045a0ae4136872509b2377c02d8212857b37d41d683b30f1a0af470348c180d213623a2c04304d6364433f8db500aa2ba4129948f1c2909ae021825f1c4219fc6da80551c3a2ba4222826b1bea2344711849f0dd22fdc7158701283509ae05c825f008619fc6da803d00aa0abca41831b28f5097e0218ae90f261e3430f825f1c4609ac34f467f80862ba422287930f1a19fc71186250d3e506c37c8e2a8cff010c12f8e210c66387422284750e8a1794314867f1c5251dc7138e2102460e043bd8db28cff010c12f8e210c0a18cc70e86e90cba23bc57484450b0e16043c6878f0cfe36e46ef87558062134a3a2c25f008638843a294811c5119fe8f0912b0842076499088fd0eaa1d5c4748c170cfe2fea3a2c04304be38843028e1d0f261e440ed87450c02194c3258ddf236e38923a2c25f0086388430286331c3a1ba432e88ef15d210843c8878d13ae24fc4e1867f11d21ca439c8e2684bf010c57487930f221e340ed861f04d6097c71486450c02275c4e1868313a51bee321941a84bf076c021861f04d6387457484450f1e097c24f8d911d8a37d43768c1523061d343a58ebf1bbd09ae2228e2b0dfa506a12fc7430f261e442c0878d0f1e16144e193130c0214dc2ad8d6f1c55010e57484210f261e443c6878f03b62304021825f0c1e09ac30f86fb09362fe44e189bf17f64794300888f0c5a190c322865f17ee1b7c33d8e6b0e8a23a237dc26b0c3e097c4608ae903b651ac3c987910f1a390c28194591806271c34194850c0109ae12f88c100862ba43c6826b0c521bec31987531c86140c6018bf10d06404a3a9d22522c6391a37dce3d1cb6126c2818bf084d7097c30788c100862ba421087930f221e343c781db04d61bec71e849b17f2270c4df8bfb23ca2fdc33d8601111e1b7c316912b1cb223a490e864b1bce39743a993208df709ac12f8ae90df6126c3748bf68df718cc12f860f1182010c57484210f261e443c6878f03b61bec7628d891b2a1b742508c871c822fe44e189bf17f6223c33d860111d2192c3a28e448df718cc12f88c10f221e346fc86eb0df509ae12f860f1182010c3c8878d0db636fc319865d202623c42819179244a09aa6dfc6db04be183c460804315d211143c881db1c7a126c4e191e508ea224c02588fb03f608b499d86bd1cb1362630786330cba23c48bc9225190e365212fc8c115d21e4c3c8878d04be))) (q (ReplayFast.packedGroup 6 0x29c440804328ba085405581db0c561604213857b0f26161c8f880a7063a0164033862d00c208dc046836911ea1174a3c40ab80860854053831d00b235e46c293bb086a35fa053c0590086517431584270f26161c2c083b30af60edc0ed81c9014e35e46ba942523e219346b883631b0e0cdc5da40a780b2010ca2e80a70c92195495840a783920164021818f045a51740538c831c5e37dc6f0864300c2512c71940a783920164033804328ba18b4129919f014e364c6fb8e091bc200cc055877504e638dc3258e32814f1964021945d0c5a063c116862b084e1e4c2c385810af6076c8f8864d2572029c12a8df31c2607646ee4255a88201843ba8e05053a39aa129c043031e08b4a2e8e311bfe38446f4864d28ce018414e8e5e8393016403380430c56109c3c985870b0215ec0ed91a11c6238449dd91f1039101660518058839351a472b4059888a1e4c02184270f2218aca3280670086517402c8255039237fc6fe919f0c86363440e8e008393010ca2e805904aa019c31681c90c86192c72b919f014e48da0e4c1c900ce010ca2e82911cbe39648cf864504a639ac01988d284ab111437d8d7e80b3016412a8d731ae20a446c142558cb21114021945d0cae019c3c7806303920954046803304a6467c9b88dfe84ab2014a23932e84a736341488d9c8393019c6f48deb233e20746c540598086517432581c904a6376c6f780590eea3772129c04328ba192c033823700c648b48ce42378cb2010c3158035014e467c0018dbd0eea044c70840a7808618ac019946f0226029a0e4c04328ba192c10a8d870eea35d418e946082db4eec37d40a79b3236843ba8d8e8147010c041ce1f0531019e0218299031e161c2bd867901be1302021c0a700ce3ac4041863b03b6029c03394250c06010c9dd80a30cfe05b47108dfd0072126c8f286ed0f9105b60ed80a700ce50943148eb104da010c9dd80a3010e19fc0e4816d1c061db423d890b1c0905b6a3f8899101e224c43080390dd20aec04881d309cd019e02180a72776028c33f816d046e1ba430282531bea377c03380611b4e1d242668e2484a719fc02180a3014e4eec0b682370dd251fc8bc88f10ad2376c2e1945a82db010c05393bb014619fc0b682379c42379c01c860f093601848ad91e482db05b40e4c0a72776028c043847b0a861b520b6c0a3008619fc374947f22f223c42b4849b15d22fdc7d8862f1be21c046f54043814e4eec21480a30cfe1e4c3c881db02da010c7118e57007212743048d9b00a2072472f864d0c0218a473182371bd201841258dff04a607dc046880722f2039c3bd8dbd06363842125c6350dde4d3a11bc04303b61e443c980a70852072472f864d0c0218a473180a31c4600e49dd8e570cfe3ac404188eb006209b46ff8dad0dde01740468807101245e4430876901ce0aec3b68e4b1b7a1004001947d0356218a0e4c043014e4eec72b867f07720ecc35586e3039237a475882370e1a0aa40788aac846f010c05381c91bd23ac4355828c8393010c33f816d1c4612746cd80a72776395c30480a300722ba403081c90e9236b4a3a8dfe808705b405393bb0852028c33f8ae90f22076c8cf86250496097c3a28f03284a1934021849d1b3236746c68d8b0c1246ba021c1db014e18949dd80430eaa38820b6c0a715d20ee41d981db02da388c271862504961aaca128df5054a377c1398bb882db029c9dd842901462ba43c881db007205b472b86250496097c3a28f03284a37f4316864d1bce39640ecc273015505b60518039010e029c9dd847b15d21e3c30491d5111e45e489588f117f605b412f86370db626420b6c0a7014605b46f4863500c24c7c199874d0ed6000a0b6c0a703b6509431488ee814f028c04384750146010c70d80390cfe2ba40ed861f02da38c4307849b23ca224c47d80a7045a076471982370db647b20ecc6df2675029e0218e1b0cfe05b4718849b014600e430791e5111e44ac30f841f0f261e440ed82031082006c30086450c92076471b8de11c6a48d418e8e08814719fc574804303b6028c30f93bb1c36029c0b68e310936506c11bc7930f22190c3008a510dfa38e20b6c04327762ba412f87031c71029e02180a32776029c6fb867f15d21b6c376825f1c61029e0518043277635e40c2822d1c36187c33f8ae90f26161c2c0878f03b6092c7628e311b26183c24d8c87112623ec05386db0dbe095471940a78f261e4499d8e330c861bfc5288600814719fc02182371c3635e471780a71c62126c37480a31b261f2474240a38146012c574857b02d9028e33f80431c3638bc0538e310936012c57483ad0af6076c6fb82bd1b2609ac6f088d7138636a403880a284d709aca0d42bd8dd2182444a8813057a38cc0188da8814f010c70d867f15d2467c125825f0e8a364c6fb86db045a00fc24e8e85112645e440b88f1014e36a415e803126e638ca15ed457014908de33f8ae9046e0af422a8d811aee467c12f86371ada1b6c31780a48c6f10a433f8ae90f261e440ed919f0c4a097c30086db0c5a19340528d9c89c710a43c9879103b6388c71286250c9a180222ac46508522ba43c881db1b8e11543bc87731cc639b412f87450ca23c0a22ac4290f26161c2c0857b03b6392c72786250eda47c472842bd846e10a433f8ae90f260ee43c883b303b6) (q (ReplayFast.packedGroup 6 0x28433188f2852b17cc2f584290046006c21384ce841308242f985f90db210a42158427129603c43f986ac841317cc2fc86d90a0610a421582f1041216d4269829b052a03c4016801b0052158415080e1250914b6511874d0ea229c2150c5f90bd61a7c2ce83d9229200f4131420989ce273c2f985f90db2082447782a10a5a204e1fa82c52309176e05081088a5b273c21484270bb623a2150c2f10fc5082617885f90be61b6428184290fc6434487186330412204c87742098852434413685f3085617f43b087630a2216e4296833323c6134c7c688a5054201b447b82092081204e2f585fd0eda1ce487644cf8cc64972178c2bd0b6a16e42ba850305e20c3e2fc85eb07ba236c35183171026158a178c5f30bf21b6415e85750b6a273c267878d005a17f401483dd203e49fc11089650fd60fd415f8677068e0eec18782f092cb10dc48849618f820af43f6493f8856109c2d080df097924460e88960883b0afc20e490b8b72134a47ec59f0d4123be47789748513154414448fb879e104a479c429084e11d2477c4dd12c923ae1e18fec8cff17e401483bb0cfe08aa474c1cf03a2265246bc58f0b5607442e38879146a237c4f3892523a61e94501489983a228c244ac1d1148122062de8429004610ac01491f309a118ae1fe862a90c701ec96948618d2e3d42420c5910b1e295241cc5a12291206639790c0902f0e0c20b41eb885210ac2de81ea902744cc9f847c98aae152c4d0476b8fba44247a88699286a168c1ee85eb0bfa00a480f920b05a24c9420d47558e5e442a3a4c5931de518a624488db0c511d1606a81068df71cc48a246b58b460f747a886b50df51ca61ed883888ab167c22a46fb8d32482a33fc02d00360f6433f46d58856109c2d086ad81ae12f233fc0d50ccf050c0de4657a43606b2326c5bd0fd518ee3e983e68c6f1f7434c90088c571b1c15446298d463d42309c3dd038918461c188188bb7028423a45c38b4240722c2c72d06090ede1d792ca86c30f2c1c4900708360ebc1659388860b0f0c7604301878e452c3d242bd8f1a168c8a442058e5a081211bc2e507060fcc1b0405980b24522102c72f141101661db83ad007a081402c8237060200f46ec84271c560af46e24301807a37640d58e170602157c1824237865e06ac194405980b21cb43c689d680b3109c7158613007a0eb41db823714120ca42c28511084e38ac01e8dd9085238e42f9842d00b2223c8f088fd1be2522433285408b0b1e3c53485f30bfa29643b08e70860b1e3c50e85f30bfa1d847388a0c846f00f46ec802d00360bcc18281431b8908162138e2b053a395427d8a5f040a39543c7829d14be10a42168237282e057c29c4581885610b473785888ad3237c2e345279e16171a135c429084e09aa22ac42b084e421214ec50308aa0a742ea450388aa139e2f985eb0cc507662ce81d889c7138c528868913e9138e341868513d11156214842708e110d61c49232883b0fd48fd43b385a2106a19bc59b202d0c761e68ef683df01140f7431b94ca1cc450c42bd8a060c1450442bba73e0c9215cc5eb0bfa1ce214ec6fd05210a662cc9134852316d48c8428d8b6a162212fc52704bd09de162825c84d70284239425f8be617f43de876084ab172c2e4914884a70f2c20c424d8e5a292a11bc54b14b108162ab899c83d71b1426841d98f1e16dc8a441c98c1200e48f289110bb505b62f285ef0d45030e1e78f6081570f2434285910f39029e31087a124d1028e30881ea8107106c20983d10fc5019e976936080b3011435640438b36081201ec059007a38ec021945d042a020c705831d1c861de43b7806681071ddc3bf80679c8a191471e405980ce00f402c8e3c80cf11a4021405980b200f47058dc728d9016601e804328ba085418e80590ca647fc021945d00b219240334059807a010ca2e805902da38f202cc059007a010c7228215063a1db47214067807a38f202cc043042a0c74051804328ba192c3228651007a37e47168e431bc638f4720860722cd00f602c80430c56109c3c9879108c25194021805908c2506c02182991c3e016423584610106019ca2e818f0b021e3c2c2864b0a6e00f47258dfb1ca21a6c3778c090e96305201ec581008618ac02c846108d61614a2e864b0a6e0a6470f808300ce063c05381c9018600f4089948c814f010c315805908c2517432582991c3e020c033818f084e1e440ed80ab083a076435e80a683931604021862b00b2118423585850a6e0a6470f808300ce063c3c8878d09fe1ce40e441d99bee37cc6ed92eb1c09030e6db8db11b7a030c6e141c99c6a398c7018e6d01871a6c3778513181102ae3bc8e631c061a6c053c6ef1801020e02c8067008608540c783b308da395c1268059008611b40338e57234237f42358e49010638bca2e862b084e1e4c3c88e0f014e51946f340a7a5d60a4472e864b1cb1020e021842f2889016603380430c56016405381130156020c06193bb1906468472b40c3808651743168e311c5e36dc8d086430c9200d46fb8e3303b23782041c0ab008618ac0538113042a0c7402c806728ba18b40c7822d084e1e4c3c881db010638c471a8db72342181c01a8df70dde092c8fe8de111e623d490e886106d238cc15c8277018609b46d48dcb06a64012041c0430106076c021862b284a) (ReplayFast.packedGroup 6 0x14b44ca801b14721ebc15385f30bfa40a43b08a0327e228d43a587311cda0954888452d854e006c2ae89948a071cb42ca8ef289eb088416082a889cf149c77344e38b6e13d2267c7e52501130e0118429085650ca250c72d1de511561fd844685af0fcc16b442d8706468a1dbc5a91dcd0d261fa82bf121109f6780903504fa422a187c0d504c1006e00d894a84d7149c77c401b8036008c21480d504d50bc63e9867285af0e0c18842a780b2273c0e7898285331cb445742958a8a149a148cef91e163e8212fc2d7083507ae43b854b1055076607882a68037006c36a894a81c30fd4163841280530f3c44d401b8bd6006c0f582950bf217ac14886a305e23d441788429084e0a6423a829103d6008c00d80290fa6076418790c321be097c4fa89fd13d21abc25089dd1daa135407880e084bf006c0148239046a3b5412f9062861f07642148427053211d414881eb0046006c014830f0692419c4d9823904be3b5a1a4c2350dd627d2187c1d90dba0a444e9425f81fe03820ecc4270bf217ac14886a303d6431430b829921ba008c8728429219e0bc423a847103b20c3c87387a322920d24851877504be000a1a4c2f10f4617ac1e885fd264a0702178c42708520a6423a85f90bd60a4435181eb004617f427182f1219e439486290dd0c2e0c3c39c90e6861f1dec3b690a3000610441c0906522ce40fa178c5f90bd61a8c33f429b8d0e3f9214cc4e7052300a414883cf004610a4926927e852307ac02c89cf0ed6008c214842b09a24c542d28349099d07ae214802309aa49348b4801b24aa0a641e7842b09a216f498a829100b2273c2fc85f30bd617f414d876b0ec21a9c0e78983113614b40f58002853748ac02c89cf061e073c14d899909ba269a14dc1ab26710a662148023249a006c01480e122d10a46213842908e6008c26a928d004610a4135d24d22d1076601184292835039e01e8005046a37e202cc2910047039c01189cf0b3a1acc01189cf03b209ac522859d05e2452401e83b9075a0a6c07386ab00b21c0437c82630532279c5188fff0637455c7a640598046273c2ce82f105361e542f585fd0e720162135c1cd04d6008c4e781d90d5626bc7ff8935124a251414d826b0046273c48386d5130a3d344cc42f1804616d44e742bd8b2a13ac0958f0c853709ac14d8023139e16d415e429b948207344d5426b8046273c2b0829c80b301642c042098fc222820f5c9c313ae1a244d9402380460a6a016c5450b8d008e011826b11d1008e104831b108209ac0f582f10b52039c3558429005a008c213842d05a23ffc49d886b0b8e150c1a4942708e2059437e82a0863709ac073876b11d109ae10492d503d60bc42d486ab1ffe24ec43585c70a8609aa102c3870ced07ae17886ab1ffe24ec41b8935124a073c1db829b01ce07ac214802d00460814474899d05a21dac4d58f4d0f4a26144c580d504f609740838575131e059407193f328262682102c2f10d563ffc49b87fd126a24940e883b70b8a0a6c0738429084e0284135855f08ea196437e86f70dfe042c7a882051e9a035422a89ec840b29b444a874b0f020c6c10244559e9a1e944f3831b13c10ede14d82f10412039c35585fd11323ffc0e782d1126a2664492876b079e295452587a5140a0e248a9813f076d0d262a1826b0f910a6e17885a901ce1aac214802300521b244a883ef0f6e24d449280f70fe6502448891330ed60a6a18dc38907650bc607381eb13b50ae61e5861085430fcc8c2429b92ae25ac3d28978852b07ec002424d8c12011401d42098856109c94a80e70d3619e422a81eb0daa16844bf8979270624d449285910f3a0f1c1e489e1226650220ddd3f71ffd03f63e9918081cf08240ec820901ce16f415e40e78412273c14a878f0a0617e42f985eb085200b40118427085a00a407387c30f761f043f6824d10720f3c47786d7037608ac4b283bb0ac61504331816508ea0d2407e88fa849b17e42f5824c81cf273c2fc85eb01ce0936350893f0d3d039e14a82090f1e17cc2f5842b084e4a5415c88ef0b7a1b5c8a480e703760a6c47441bb87ee0bc2073c42b084e4a542fc85f30852008c01484e30456433486c910b040a0f54792918f209a1c9444e917901ce3d2c0dd8edf093a093214ac2090f1e140c2a1842b084e0a8414a86ad11fa07644e789111ea20c6c8a485a511ae035c26148d7912a226443c81d113cd0c6e7a8889511d224442d088d711310816102831a91fb0a5410485030f8223f42e5896091fb1e3c8a446ad854217e42f588fd0d4610ac21386ad052a0a842fc85eb0d4225d44cac911139d25d6810820891fb17e42f588fd0d4519fe87584e389c629fc4fc868714a90a5610482a10f1e140c2fc85eb0856109c0ec8295252a20e435085bb0f8244242b18dd327e10a5610483f703b20a544b285030be617ac21484270ac616ec331847501fa19fc47d40fd885210ac07e467f84121e3c21481d907ee0a544b285030ac616ec1e7802d004610b48c287bb0a82059412e83490dae19fa4b2c5f30bd60a6a14ac5030542006c01480e1079e17cc2f58429084e198c14a8475035206f2267c9b3138621e44eb42a184120a841fb878f0bf217ac2de8839057a1a7c44082f187b2035416581bd040e044c47d42a1841207644e781d1137909361268a548537)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xff4996476387aa210239fc3c526091bce15b93e08da30fec3e0445b8bea116a314c3c925b1177630c85dc86e30fa41b843b987721daa309c3f3239111062dd82f187a20fdc3e9844105e115fe1f18bb68a5b1f4436842d986e60b6227bc0d925e107860ef81e10f1e0fdc1dd43438f1a4f5a187c3d9061d0b661709246804305944dd83a7004217ec2f685a311b61224351831704b707440e689cb097226020b2c1650042255c20588db004d05961e880210bf617b4314402192e61e342fd85f50bfe255c010893f07ee0fd44ac897b129e1b64357816512de1f7c3b184f682cb05940e7894082cb255c1fa894f07ee25ec1db893b10d624d42d8878b0f1a24fc4ac83df204e259c4a982e127b6253488d896309ba3e82010c34312ba45944ab8973004200ac16c87d1033e0ff41fd8f510972253c12d895902ca250415a939a85b3257480f812312ae0f7c4bd85b1039a250481484b912a6259c39882d9129e0fe44ac874d0a5a45643da42d992f625744b985fb0bea09b415a86af0db20b64844452d86de0b849f144d9889e1362291c55b239d0b669a682d8897317b42ff90290e7d0d0e4b781d112b909a61d381df03b60d0c06a8268868717ec2f688db22361a7a193c6f31ffd0c86241802b0bfe46542da924f095e1344291834e84fb16dc81642738b2a1cb42a392f68413156c2ea41f3877e0f044ef419f8fa24422073c5a30c25027e29484d4804f039c1fb89d90bfe039c1fb83f30bea1d8c0f9802707ea0f7c0ee80210056027c1c48165033e16c44da89810e9a05247b4827104e63efa0cfc9810e9a05247b9409f8bfe039c1fb83f30bea1d8c0f98027074e07840ed8329064e08242fa85ed03ba1d3482d809f06ee3dcc4c0819f20da106c33187dd12c908260ed80e7074e009c0f0832907ea26d44d882b313a24d144b241f381ce0fcc4dc414f8dee3f3a013c0e707e626e407383f713b2009c07383f5136a26c44db85b1079207ca07bc78b0021009e07383f713b2082407383f312b217fc07383f707e617d43b185b104120c841fa8021004e03dc3c583df080207744a9894d0e9a0dcc17093db126a21cc18687b906860d04355814f1d5609f2190c0e707ea26d2104c0e707ea26d410480e7074e17b42ff83210a5a2852190c0e707e60f7c4dc878b05c24f6c4d8420981ce0fcc49a8321142a27fc77c830d141e0824509432181ce0fcc1ef85ed0bfe12e42bf8935064115fe514873f008512e649a85b10bda17fc25c8ef91dce28a451387dd0e7e4422296c5a30e7e14b418b44b993e212e4512452d8bf617b48848f630fba1a8a25cc21b049b0f147f541f384363faa073c5ed0bfe15fc3c7878d075a07cc39d89b101ce10643f186db12a21e342fd81dd03b6375c6f68e03046608d46cf8e63245214b424684b91cb6389c31a824c81cf15fc1d68419136207cc2f685ff0afe1e3439d85fb0fc21a844b5896114f6039c37689511c0525ae2f685ff0f1a1cec4a88e6292c317b42ff878d0e76076c34289611bae08d470141f38afe09741d6878d03e60e241b6878d0f1e27544e289d9136226044dc83c926e925962f685ff0e712586509872f14f5255e3c683dd229d25464db872f13a9252e1f0913a928b1c1c969493f87e615fe1e7914e88731a3449f84470aea15fc8bd83ab087124fe1d383b122f615e421c42a98e4a46d2079c3f904420aa41ec83bb05d60bb407980cb01b600ba493c6c70f99244603c80810fe51d062dc844f0e8123f60a983730ea20fa4896432b85ca0e1419548f38f1216543fc48ef856247a2474c7311de5235e3d291711f4122ae30d917c91433b1c40648998dae12b2220c44108952256398850889eb113ca1340f3844203ca12ac22109ea0b04079c2a3229a095413040b78442032c07980b6910316dc3ec83f7089520d63e883d706b91b462db859b0896110422346cb8e5e0dec97b4339917a20d219ac6d10d96180204fc339066a40d204cc09f013200ba26cc57d250512f626f920709b1006e057804f00351106325917b0cd6184206ec44101ba12f243ec5990ba51d9e3b38f250ec1045602991ad0886189c18b401b80360452420c01b282920e600d92de8f93006ca0345e78036179a3e1c01b25851f0600d93ca8f57006c9b746cf80361b3a366c01b0d991af600d86bc8f47006c959445b8036116a3b5c01b25511c9600d92188dfb006c78246d5803621f2359c01b1e051ab600d91248cff006c89140d180360342339c01b1de9185e00d87aa8c23006c8d8460180361802017c01b005d17f679488c08bf34ebc8e345f389d617ae2ca8f0c8b03455c904455d8aba16046138683185d160634486851971157665d8c310d0e335a2a9c1cd184914b630c852c8a9b1924983452d8e061a82073c0e71c7d034e2f287608193006c06480d28987006c067892682e73c7473981731cf510ae2148b1106f62c32214c37d06fe2f12153c2a7084f109c5ff854d17f9109e2a98549180d0a9e58a8b190a8a2c5a12ac01b0c4a458202cc0192515006e02c801a80471d2c819401b803607444e7401b8036008c2618a448047006c011842b04aa4c543a58a3884ab482449b87fd04aa0a9c050801b004610a421388f308e6493432c8543146a1e04899873114050a7645e88aa84ab006c4408a4504aa0a744ca42558036) (ReplayFast.packedGroup 6 0x142e0e685af0f7221fc46380931306010c20f81cf14f228ec53b901f0fa6048c88487270a15260e43f814b008625e40e7859314ee25c48128a4e853b107c21284230539260621284230f1616b44064359884a10841ac497f86fa1e0a2e8c5b50ba125ee3c584250842108c2d6874b25ad25e63c585ad11e50a762c984a5053a141a3e4c41f084a1f224bac41f0846165c7578f4c8ba3166c3ef85d091e7109421088f292e7374c4cd496f883e10943d2896b8e6647da1acc72506b12596020850692c71f947dc452d87fa14b24abc55b0a4617544a9c59b0fc925463fc93c2928f15dc27a48f38e4a231c28e40218582008243fc5af084a108c2a488f310fd224622791c4911b24543c1487f918e1ee2432c80d26ed217e06b8a48906b028408547c3a62a1eec94147a38142040a021c04324951c162ce85228ae7107c212872d0b2a47dc8e345658b3a173a191c87f0e09010e2a1855b0ac2010c3d142818b2a15ca021c55b0a86159404987c3039a0c8c42f888d00860a040e6841f084a067c39385050b262192021c41f1486010c39388350a1522362d787b910ff45b449b943090cb28bc812895e90bf0c8c2ad856501261f0c2a185af0f7207348b6893714660a0443f43238ab6159404987c30a8616bc3dc81cd22da24dc42f858b10ca28cc191887fa862299a432c425084623cc2c98a3f14a63d8c4bb485f8b5e0734049841f084a1c943c48a63147e141c41ac12306991f0e2a1841f084a295c3e18a6b0f931cb42ca85048f871f243e145658ab6150c46388350aca1ee452b87c98b2629343e48f6312d920d648b855b0a86107c21288350b6216bc5378a57204229ac3968505117a24a48e38a3711021f641fb87431ebe0db47d54835918e150c21284230f72295c2b98a6b0f8622e4406878b14de0a043e4c1cd146d1f0e2a1841f084a141c091901e8ae7107c21284230f121cb424cc4990ae51ee62128421029614723d1c4250842108c4cf899b0b5e1e8c463851b0a3e1d0c3a5898d135a480c44087d1132626a43c491c70b2a3b0a3d1c425084623cc4d487a30b26265c81289428f47108c21288f31352166c049841f0e4a14143c587270e6226b441a89888acf0f2c90f450b8a16159c28747638b7a4bca1d4c22107520bac131895300a200ba39dc6990f9e3d42392c423084a1fe2382c5670aca1d2c28d46fd8b360c5a368c13709851b3e1e094368bbf16442ef8ef88d9b167443d46bd87ba4fea28bc5170a263de219fd047067e3e62359c3af22a11ab61fe82c112111a862da86a884ab3de47c385131ef9011e07c80468043008412a42f180420bc2220c0210881006e010801a8553008415440998042026219ac021066914b6010852c81e7008407944c38042130a064c021019119fe01087628ce700843e44669804248e2326c0210f85185e01087b88c230084a38460b80421b42300c0210d9d17fe01086cc8bf7008435e45f580421e8a2f6c0210e49167e01086fc8aff008435944b980421ab2257c0210cfd034601080d086430084339430380422232140c0210c2d08d6010861083e70084300402f804200ba0efc85f06b9077623287f283b70fbc893402b8fda421a013c0d70215008601585f50bda077c2ff81db03ba009c4dd81cd07c616744c0894720520c3c4db81f313620dec01089d50e76254437989d110f622444ec89c90ec250c4894874b126a40c4492823523b500864ab802109721f6c8844027928e00ac01381df03b60c3a0eec02b03ba009c14080d5128d0a0601581df03b6219401342698e121c147a841e187aa12220b2c21b050100ae0b2802b0cd107764dd81d1139505962bf8947058a0b2c0b289d1136227544da83c91ec627047f689232242400430589d8805715fc0f0816503ba251c06b85f50bf609a443f81e103ba167c18191930f1a15fc1908483005617fc98a834f0c9a12ba134c95703c315fc4a381e10d4209a44b287e48d4307742bf89470bf617b4350825b81ae4bea0f0c1dd1ec6251a0eec57f128e077416282cb081e05944e889c1136227544da83c91fda248c0f09121200227620eec57f128e096c3f2878f12c6251c2bf825b0fca07742bf82d483bb03c40ee425b8afe25ac4a7825b137525ae4a385fb0bda1a7c351878d12c709a44b1457f928e15fc4b5870105a226ec0e881cd139626042b088f892d7251c168866992d626ea2bfc6690afe25ae0e88fb9139515fe334894701f60b4416782c9055e1c1c4d8857f22ca275497d81d1039a27044e589810d1240a489d89b68cd3251c16889ba855b0f247a686890cd107760ee81df07fa0ab24b3c72f216925963c7896387b2453a415c59110561e92262c4c52861182e1e781e0873b0dec1e1913b23b60e7430549618ac2473a4aec37b06091e163a589210a9e1e123d0d0450f42411a4acc5f70d450a7e344829e92a70b0c8a649198b221cbc48c8876929f0f74a0e42a3842a0cc212ac3f904420a8c105878d07b609549d980d084ab0f6c3c683f90442469412a494d8b5a3eb23d5c3f90f5524168e9890481bb168406e4629856618a227bc2cf09ed10e63e7843892831bdc8ae492787fa249a216c3f3085924fe30d9268910716c4a1743b987620ee2439c61f276121061e2929e8f8308e444147b98f1a4b9a1a3c3f9068d1eae9c687aa8ed7)) (q (ReplayFast.packedGroup 6 0x15ce2d585728e4b1544519457382e216443c48425084615445248973140e3b0c43b45078aa2299a24cc54b0931128e20f84250846128c41d892b10221e7224cc55114ad0c2e020855106151086091874327ce48aa1d1c13f02723fdc261815d012a06c2185c30b0b5216443c480410a86109421181d1146620344b48923014221dc503838928410c2e02081018aae0402140c7b50f6e1d0c355889083a71a244ba4101808215444cd404182020a04021830b03a6073c1d180410b8616442d4878b084a108c0e8880d124610841de83d9079e1e744f28689145d10862c88423084a16a43c587f9126a3ffc35581c10af24c52020c5a90f16048c210804112fd108609185910b521e2c21284231ec620343fc8041124624d4904899b027e1d344b841d388421e2c2d481d3149a16442128423039e20344cf896d1246474c7a689ee83a712644cf896d1ec6074a24ccdd30843282c4b28a5683a7074c51b430b86160a040218421093216a43c5841f084a108c8b280b9039e250c7b189970b1e055c40687dd114e269426e84a482af459405c841f084a108c7a8867902ad12661858043039e26a2210c04303a20c2c02181cf13250c2e1858281008616a43c58101084229ac80f812312b6295a210c421024616a43c5842508460fc44ad896914c628cc7b1916513021b443fc893508971edc355911e884316a43c584250846407c51f922b0af2162c1f887f9126a1edc3559314861707440214041884a108c2ca8041083e10942ca850685030a04021c04313990a0618582810842162c2c6844b12fe1104533444b8b1a298a210c28108422a044b7841f084a108c2d5897707363d8c53e8a5314c613747d088df104a024c252850701723eca210c30b0896168c2208421039e26b2210d01f024645942d18441083e299c2d5895b12fa3d8c21086d08897074418581cf203e048c8b2841f084a108c4c98a33026e141c45c85ab101a257c81284c30843015c0ae84991b910c2e080828114de29ac14e81d1146d0a762d1830a85030a7421085ab0502299a210c29d0b221e242d581d10e4a237c1d185c7050228cc1cd8f631492137453043a38b560a044b4439b87ee1f5c3dc435988961f3436287ec853b010c53c829d00860d649ab8a7486b3010c1ac859514b90d660218a5d00861f2439688bd125222bc3cb89f30d06446c5274339859e1d12191cf4d056244e2185c5bd05e104060808948853b15cc52e4157901a229c255411582ae056c2614101822a0c8c20f84250842108c2d7835911e626044bd810113060ce4529829d28aa02e4185851d12f2231c5408825094a13749ab8a7c861751540a28153145600a41c380ff035d0a7620f84250842108c091813f0a0e256c50b88b9117e230c3c5839b0746231441d880115024ff41fb874312aa1cc414e84a304720c2a19cc8f31302107c2129165203e015c09186d10a0e0ce445c498392f60c8c08a88f313020d6420f842314c629248b2901f00ae02e43688339114e129425584dd0cf229843ee8f50867316bc21284210846231440684990a3904061ac810114c6236c4f5410191e626041ac85af083e1094210810122ca407c02b81230da2141c4ad849927ba22e2080c41f084a27dc19082cb01aa00a408094551456038c09193f30672141a4bdc323022a23cc4bd89818b1a163c524497b822a0c8c479835912f622e44b7841f084a407c091850712ff0744519497b91e60d642d784250842108c4628981101a4ff428e874302a625fc4bd81d1145d25fe8b2896e92f725ec80f896e92f702e409186d10932015c5408a2b07f6255414e8a6292ab13743b18a7c8933107c210849891e70d642d78043083e1094210842314ee29745279165203e015c2c986d10246141c45c88c5101a147424cce19038e01f46d243598b5e010c20f842508461e2424c91331fee474c2c580b9101a0d6447988a712461d0c0a2815312aa25ec0e889f312fe293a4bdc41f084627944bf8a2e92ab0b5c50f8f4d13c512663ca87890b5e10942118499016a255440688f31172248c0a987c912e3281c52483c7144200a416882cb1fda508c3ce449980861262191c115008616841918f6301ae44cc8b2897114ee16bc24cca5d093228424b8c5a712aa25be0e88a3e92ab07444b84323822a0c8c4b789770b4e374c4b4849912a925c65198499140125be0218a770086374c5088a5d12cb16544b744998f12107c21284230b2a1ccc24c4323822a0c8c4bd495b883e1094211858d12c90c8e80f812312e2107c2128421064625a42c68507117223149fe875112fa256c1c38ffc92f725ec4b8c04312e125ee0e8895e86471084191897a822b045402189a3130616344cd49838086268c2d384250842260c3a193fd130a26a421184251312231a4c2c97b135a010c4d185a30b7a0bc44c249898f121fe24c1c0431346260c4d4897b135a26243e989849313010c4d190f507ee26160e889929307260c4c687890086268c2d38425084226140a9851c93071e2402189a30b4e10942118983028a07443fd8993125a0b5c43b8988930b109421188c89307010c4d185a711e504560e7811492ff1a24255450b8e9625fa08ac50b0086297202bc3dd0b46045407380572372110c311894e8307060c2e3487f8246170a3dcc2d1230915ce02185731475) (q (ReplayFast.packedGroup 6 0xf540a081bc92df0acc37a41ff83fe2d6a135c5a904d507fe2d48ef9127621ac0f885c681cf31b43418c6e80ab2a6454d8a85201a2a3a028c1ff00aa014407346158b72168c4a7841f0c2a160c263896f0a8118562dc8614862b088418a499ba17e43c21a9c3f3102d002600485b91d62212c1a985408ce315f43384999960a137457c46f789d217aa0efc78d1ea2168c0ef46918ada25da0efc1df0d211b6633586430dee1b624cbd265088510561f98387082926561f985e293070f344c182628753113c2a0431584160c541dd40f3857e107410580f2862b0bb410683a884c30c5413049938aea4b1a4c7c5bb25e9263622785b908f24ba498b93309317496480f4989889e1fca4c2ccbd0e9a32824c1c3b1083110ee2f2843a9303494c4bf90dd0dca43924bfc6e10dd6437a13cc279040d25f62c8858f16fd25ee8d6847a801300248028dcf041e40546e846718ce21b62312c11304cf099c312826092f3161c98a49778abe13d24bad13f15b125ce2a88d1692e315dc90a496f8c8a4f024b6c6510c8a11e238ec71d0a810bc623c84730c3a110a09ec3d9005e036c09e41c5889e4c5497482f108f104f609e81c492d315f42a0496583d2253a4acc5511915058e0b18161005d23b69388caf0e5a32aa446c37717a920462a8855715211d6e39685088e4714042a0456d82ba15b206dc0cb01b515ae2a88557171512b694e8540886f0bac1a142bb8d564662148c487152106ce94d81b30b7e0a4415d82bf086e081439184ac890f15442b542bb852223cc1ec911b03a216ac5758ae715ca13742a8856b1f422bb446f901f22ca409c0498123026e02e40658acd005e1cc424382bb0b762bba391c205086a19dc1fa88f30442407c8b28343026e06740d58fdf01964b8401744ad8e461f8a243c15d1eb213a44ac42bb8b1a16fc3d785a90fd63e847a888df0cf23fea148c1b305861d6c2d582870cee10d410284a506da0a4415d8b0715c2154490884870e9a223215dc1b3050e10d410284a50eb619dc1b6911b280a0aec5718ad724220b8448081230d92113c40842bb83660a1c21a8205058612943ad82910cee0db42d5848712461e94565855124220aea243c3f1040a19dc1fa8221106244849048fff0e861aac2568349090e038c32a81cb028a14f40d58811a49a48aa3adc2c3044216ec1fe86c7124e4bd43ad84868adb056401741b383664a6a2b5c4dd0b1e1cb434191e7125224ac49688bd107621ac2e3856d0ad612a47de8f5888af073c54b42e9839e2a3a0d9c28707b220440d99133204e04fc1c481391fee15dc2ba80cb005e05740d7807500ee08dc2a09403075e0ba4803923f249906ce88d82870366015c80f813722ca032c408802f0abe0264210c45708e506ce5538aaf036616ac88d8421159e2b4c26e8683242223b47d044218366446c2108aa509ba2ab2210c7a5125a21ac2d58fa083670a1c166831d00520a440d98ac715762b242ef8abc85232bfc57e8ad10bbe2b720d9c28707da0b34014831d0b56446ca0282910b8a06cc5838ad715c61ccc1708373123224042af842083671714143802903662b5457088d78e6212d677c874d06e612da0d9c5c5050e0fb401485ab102212d456592110fea0aec33c836d0abe06b40d98964896b1e9449191210abe0a02148c291160e235c56b429192d212d41488ae092d30a4456549658196257a0d9c159026e06ca4afc55f005e026482549598abe115c29c44b58b521e9441589230a864484140426f84c2081c30c826e801b0c4c006894f0bd22562142c5ed0969046600f8015028500960128119050921368989381171917ee39a84af0bf64e649a18451251a01c426880e7091619323e5c37f06f62d420f3c7cb1099036e06d802e83cb07940f388be8e43154462a44398aaa10e234ec721023e0d3a348c69d0d2207ca4aecd1f0e9a337a461cd610e9a33ea391c22111850d6e1ad8723271d1eb62f487ac92b7189c88149558b2a165c69649498b3a25824a1c72f0e5a32fa479c3d927dd231e93988a8886b0afc21a48c38dae1dac1a448bf8f960102128c3fd10c509161228251077522be64d874d1459229e69c874d19d1224609f81b290bf1a0c3428c4c902304f406d945490030ddc7c347f98b2a4f7a2f1c7912349010602085e28f9701043e547c9859a4d623b3c7d928a11d161fd87418faa4b4a392d3230a1118de936876685af500c16b45c188ca13522c0c72f12b915ce2c08f4c80ff0b5c03f842c8a1b407c00d91648a0f1d0c17e40fd87ee03f21d4c57f075112962d1863689474d5420d44998bb2455c77c443982562252212c7d923110d663f080c2866b130c9f6430b87f61d7c08042f18c3a0cd20e9c7cf27d64b4a0abc3fb0eb21f32021c6bb087101060208042820316f41ac40dd8b42120c2dc874101ba162407580ef09e200ba020c1d300820c2c17885a90f1601042a185a3020212640e8872522d248ac2a8896910be3d8c368858f02ae015c04a815d08ae1f7423b853d0c8a108e20f866285e30104283804103a60c2c2d185bd05e20744392441f8c3618644a7430b8aa2298a0e9c0410202010418585730b8a17042c88789083e109421181d309461a0c40688a7094a02e47fb850d0aa227ac530831d12fd14365338a1b13f60f647d7841f084a1ccc3d291f50a19) (ReplayFast.packedGroup 6 0x1b5c36143a5874a2db2414c2b715091c6634c83750e3113be29c853d09de48fc9af47198e322c3a21bc22107f210da40bc47b0c8e11ca3acc9250bb22de204fc6d704ca473c078809e8d831d4448c42a98f9e010c4cf85e505510d463ac85ed09720d42154c6c1055120463f188128fff0f2c40b47fb80b249623e4c3cd0f911eae4918ec912511a4e22287f283a70f742d187cf0d8a074c8bd87a70e3612e432286510e2250ac26a428580861f3c142869322f51c8e1c186b88c57111428d45e79d8e1fea074d4231aa50346160878f07fa44f411083d30c562c0407480d1107e179a1b2c37d15990d1e92c83650285020e1f9834701051a8e5ef83b7157919ce115824f12c915ae1f988db05961c8a26cd14713150a0e0778097020909ae07787fe844f073c0048b1283ff1a1c693405586ee0f14170812b2779004e2df93c8801307440e780130012110458840098ce616ac0e7800903662a144488a99102221e2004c0090d46004e33981d1039e163c02a822702622ddc45f80090b7e004c0ff422780aa19cc0e7858f00120f4414181b311224b6c2d1927f044e204420f826b15150a0e00480550f1a19cc2d581cf0b1e0b1446d85a322ca02e41418b35173a137434384d9104a12a423e80f10b724df43ff84c289b3237c2b585c6850719cc0e7828309ba2c6a141c00901e2459405c901f0ce6073c2c7882909b2015c14186870f56150c97c92e9022e4c723d5c50d12763ffc355861489b3073c3398829001203c48b280b9228e168c1e88ff9058a1e3458d86870f56150c97c835709b11eae2dc85ab0b1e171c28688df127620947ff84a90d5611f49be87aa9053236c584428396ca0a0c5c340558ce6073c2df80550fd207445ba8b730d0622fc4ce83d9090e2db202ac673039e20a40d9889110220152414c00907ea19cc2df82c50e4519ce339929a8fff025c08447c18e5a2caa257c4af26d51c8e3f191848e330fe490f426787b2088406a82668de308841874315859203c4801402181d203b4017401387f203c49e28021002500f601e83148d471b5c30a46738aae0022312c2c504420984422461581e24b8a130c0d504c1160e35581d88aaf03c436492e28537137443c4009839e00245894291851621da0fecac7158a121c56140098f8e00240fe8441079e073c54c93570522115a13cc8e30b8d07f600487c7088207f20e5c687039507f63e38009039e0e6c58e8b1b079e121c58a41cb89ba143442c8f5482c30f2424c4009839e002458940258cae19e438c4009804a00240e78b46801300941d88009004a072c26e81cf03fa459446d8b210d0e1f0405c83f10b52163c2df826b0a1a2ce449d816083fb073c0128b450f8e0f3c00481cb090e2cfa0e5c1cf1685009600481cf03962e7426e92db0f8e07f48b288db01722cd43438025121a15ac28641fd839e072c5cf8009173a1f1c1e784871715072e2d481cf0012072c0d98a850536115a0e5c5a90b1e072c46d81fd09ba0edc357893912761ffc43588ef0aae171a0fec1cf00122c6a0e5c5a9039e163c0e584dd076e1abc49a8939127624943ff886b11de171c0fe8b330d06479c3bc86f083fb00240fe87c683970fbc2d481cf00121f1c0fe81cb12fd07f622783cf059609ec06a810b13124934a2a8097009203ac932864d03fa09e2012c8ef0d560092286c58f10d6211c7da441fa03e1e341e783f30ace210c9ca40258b72113c8b280c511b6407c8a3878d079e447c971911300ae1934017850d01f211d4012841f07e61a8c30a429b89ba0a6a1d8c1cf150d002600481cf161500263e381e900110a0e2a8826a8013073c0048b1f163a0fbc2d48b091e9a072e4918831224205d67ff92090d561d0c4bc85b9089e4c54971924d0b05043620683ba80131f1c1e681b305960024a27841b07620354187862528a900263e381cf001206cc06a9455059619cc0d980d504f615e40d982cb262a1be41c781ac801306cc06a945504f615e42bb82cb079a08b436d84010a220ccc1f9825d082621141b6810704320ed407180090216012498a925902861aac1b584f5021a1d0c2a18175173e24645ac417587da16ac3db81db127224ec42e88370506072c035817502a9160e2c180e327d21c8a339d32b0276042c083931d00e203ac339417582ea20a23d8c5a90a4e1ec2481c6891ad521161e780d5061e240ca2a44418b461102020c8450081247605c821b056624722abc5570aa22caa4d1c5570f81268632792cc92ff2cc47a68b9a92d31a0c3438b3283d31f742d1922b228e07a2448c4dd152d1f062a88b3e866b006419a47298dda25fa38ec3891121059615981648d331004215456787e6159a15ec5490579011e038804684c319dc11083f5057e0f3413040f787de03da30bc7890f8100ee304803a87b70f6c34c83168bf706cc55b41e9889e16e41ee91091ea217ec1cc81e90972496430b871c8d1b16e44b445fb9ea21a3434985a30e5244242dc80570bf5267e1eb84af06b922fe5b584dd16e510ce34193de886310cc21888be92df338c7a68c348c430ac459840138f1a1fac7a891090c421a8c2fb866f00250d461eb873706a123be343896e86df0dbc17093e48a770f04477432387860c8a256c88b239505862dc87b70f6a1aac3a1911f0986058427884ad0a75267635290ea8283)))) (q (q (ReplayFast.packedGroup 6 0x2dec5948b7f079250c43ac8934833f026c22d8b191fb607b42ce8b1d069a033c2da87af06ea238c077826b012e21641628997033d0dd61ba8923224250c458b445b9632241c58c809b1fd22e045c98b35069a048c7f4859d1fb6473c5cf85430b2e3d3449488bd1716027e275875a81372c6404f809b017a1c145b586cd16ee116c2508aa8895b13ac43244a195262dd42cb859d07b20fc40e0812309422db222dcaa90d9a2ddc5b58b271e1e2dd4219c3f104fd02f604d809f017a2c6213fc31b124102f638286cd16ee0fc45b58f0f16ea2dbc4838b270792248449a89250179026e04f8b19013609fa1d2d2fd09263b0a1bac5971e9a21dc591427f8b3a3c3c43d8a9915362a442ce81110453148c554411187ca17e204dc09f1632026c5bc86cd170216c44838b29078216741f18f0f239e2dfc2ca872d238e13144918b7b224204443db8b3d0d560ac488f858111c62d3204dcb19120e026a0f3c6c512a1026e04f809b163102ee34480bb1e9902f62cb84ae813708a404d80bd0b3a473c08883e316422d1c2d88f4d12464484a1889191681044616486c901e223ba05ecf0f168a1674164890c8177485c495409b84522c7c1f0859d239e150c1d285970866038c07788e301360ac41ba409b8b2e0f0c3c583e108b62c8c4c3868904360c8c7a681bb124624ac358883110b6004442b888304fe432c04d811100d602f405d81e688670e942ce91cf0a863ee42da84ad11c610cc90744af9e9a1f043cd44ad8b2e08a458f83e1095a0dd659185b110ee1b2c491837512f112b634c832288b7165c1f08580874b16747dc8229163e3c3c2da8b33074a2d5c471920f01de10ce42c870104d50e962d882b107820f841bd853b2252221c5c88375a2422462114cf0f0faa21ec73387410d8a1e9c1fd924d0a52118c9c892610d4e1c2a04fcb19013e0dd42ce84cf04520dd45bb85b107e2241c5b5859d07b2070488c80cb0f1a16d45bb81230b3a473c22d895716962aa45b6867f027618842c9845308fa14242c484d101ea3fbc1a7437584522dac483859d07b207040918a9720422dd42cb868306ea473c554854316da13ac39687248453241c1148a8e8557248449888468453241c1558a990b3a133c54b859707863fb449488bd0b3a0f640e0812306ea2aa41148a908557241c81083e307b20aac33c86fd0e4e2a6c2ce83d90382048c54885931de6255c55442ab920e40843c6859d239e150c54b8a9b0b620f8c2ce83d90382048c4ab8aa9152250c43a58621126a24dc819809322da2a24155851f0d6e2a2c89f8a8686eb148c2ad85770af21f0c2ea43478b5e151c27585e682cb1cf485a409f9632059404f8a97151e2a342cb8433125e222c49488bd12464484414879512d216741f18a850d9e44ec1ba8a8915160f54907819b24fe048c54880b10e5a3c948a28a9b155216c448c409f813e2c4a0e1c6af0375027e58d8b1902ca0d1c0e18b3b164e1e547a68923118a16747dc80f1239e1f942a1809f04ca1b5c5b7874309aa16bc22283a4868f05943ca8b19068e1ebc4b143478b2e10cc49188c503860d1c59a8b210b3a473c13286d701e2027c2a1874309aa2cb422285af0a3613ac595434787c61e547dc87e50b2e10cc497888b0d9e167449488bd0a461a6490788e3024620fc59f82291681070e256859703862dcc59883e30d1216049ef8b5512560f5442b92af0335070e3ca8969068e2c9c2ce83c90b2e1e547a68929125622f442b8f550172070c487852307aa048c5b688ed228a2dba1a3c59d0b2e10cc49488bd07c21e544b483470b022c8c907852302462cac1148b2c868f16741e18597086624bc44591e91256215c49488bd07c23d5431480b90c2e070c48783d50246148c3e58b4f04531cb48a2416596262c640b2822915322a5c54684af150e16743c6916507ba49fc54280b10d7a1c641a344af87ba2a1c2968a9a84532c644ce87af12c62c644ce8165045212ba310c593117d12be2d88b7307ca2d0c2cd91cf01e2150c2da8523171e2e1c3a5892109d6164c2574229963208a458845098a8616d42918b6f16da1d2c49084eb095f22fc49b847d22da18ac269445b8a462dbc5b6859311d108a6584899d02ca2c2c078859b22ca031480f914707ba1e341a3836d0d3204ec22d8719076a08a425743478b6a407c15b83c107ca166c8948405110e44847ff92090d561d0c3a6852310b20d1c5b0419f90b2114c23a86430ce105965898165153245940cf80b9151a16c454b8a850d0e0f0478b419fa2ca16741ee927f016612b4546878d0b3a2a5c54d8a850b6e44dc10d8687203e048c8b280b9273a2a6c42a819f1cca22f43938a910a86164c2844165933a05945cd8b75166625a41e085b10da63c5c88b8b56895b12b43108b72895b0ad41598b2682cb262c2cd816516361a1c25641659316166c58d9001126a24e4429885d02ca12b6256899f84d6238a0b2c16501c6041c05c90cb162112b65988b27164640041df837b0959267658f90211639262e13682d4868f407c8a383f907260d1a4bfd121286112b6256893c92f31d2c59649658e962d024a8c71108c6493248cc55b050117b62f69202921b1b2407891cf11df1354232810891c70f54907813b0986070a45fc78b09d6254242cc4d709aa122c229864c908f151c9dc483f81da) (ReplayFast.packedGroup 6 0x2ef41578be907c20154607837b049b0c045ff423ba71608ea0b2c05502ca0b3c12682cb058a2eb46078bcd17ea2ef46068c1106df0f142d893f8849b2f340b28055059e0dbc15783eb058234f45d68c0f17d22fd4608824d078a0f5a1f5c2cf06de0594157805508420dbc12680550fd210b485c805507d50f5e2cb8888859f0b2416882ce86e3006400a816e855b3a4c0c38f3a82cb01541b882cb058a0b441eb82af1a7a1a946078bad179a2fd45de8c0d0f124f1c1e4821b07da1cbc49182ad00220bd40b243d786e20b44358437187ae0dbc0b8837100aa09343f683932172108621c84210d0607346844439839a3482126c24d17d110860e68d2287af0b24167c2cf055e01545d68bf5181e1a241eb437186e21084167842d86de05c41c9442180aa0dc4352838b07f625121b8c2af00aa0dc416083eb8cf20f5a1b8c0550d4a1c1c39e83eb07f60dc21f5c055128a1a921ebcc0f17d22f344a58bbc86e314d4184d3cd218109065f484cf1819015646d805483d313ac464851e817b02542af8420810702840d7405580aa0f5c2448083017a01540e9c2d10fba128a05ecbe9017a05c40e940f785921b240ec4055975a015404183dd203e048c0f482d10fba0ecc1cd8f6111360db45e68bbd078a2f74170853b10ce03dc60841e980aa05c481281d317d1015604183eb286a026c02a8c570aaa10b43ee839b0b4648ac884939518d2321408b81e880ab12dc04183eb085a50d404d87dd05a20e6c3dc85a32456204c8848c850836451c1ef81230e4e49641b68055048210e46604241878a0b84184886710461d341b840f7843603da02accd5193e354469f83c505c2086c02a8593048112de04183eb085a1f74a1a9109203e0b4407e8d01228e026c6428cf124b210e62aa81e983d2158c67c92a51f2d10b604183eb05a2184a1f5cbe907ba122405ec1cd01790d061588bbc849b0de45e64083981a020c5d642018c8a46a2041c4b7085a0f447fc836d058a03f4041889b07ea3d6c5ee8c110e9a482449b887517ba30441f5874d08720d04100824d04323bf2216c083204e2eb45de84b70c2a03f4041842d070e15c230ac4b70d6210b604184b707a23ff4216889b175a2ef42b8c21b182209365e68bdd0b62093221ccbcd05c22f72216c4b701063ff481286ca861b038c1df4083896e0c341628082861b0c34041c0830b46267a186d16501fe50ac04184b71ec6015c2d188e3053a1b0c931933482fb0c340c8817d1cfd0c3674a817b1f050bee1c182e5266e198c8c186450859020e25b8f63175a12dc18683d11ff2020c1c7424190da3d7442785710871020e25b830d058a03f458c80830d5630445e6901f024618545fa8bff1de2301a041c4b722ca02e41e88ff906da0b1407e878d01e2020c10c8c1117ea2f341e286870f163ffc1f8893510a6024c3fb823f04820bec5ff85930aaa10e42b786b6861b18ec58c84b70dfa4594062867306191bf631d86fd177a1abc60846fd8c76459405c8c111ffe24d45de8bcd10a60f147aa868717e90c366168c1f18d230e4186874d126e21d41b8463b8c7612da0edc21b0566076c07190b71e2d085e1598216896f12dc5f446d38a9e0d42253c4a7035d1b3e115824f11591b2e80f916500ae50ac36880ff08a6135493184748d6f24d449b88250ffa44342544673a2ca19cc20f46b188220f9a315c3971005112e2de80f1089518861bd8bcc8a774efc18444b7839a0f74200848906dd112e36b933c80a30f742d18f6500a10efe28f91c127e50e8605092d086a31d2c25b930883a7026c1b781d30592168c1ee81c122ca1b4404a83a083a72ef404d836f03a60d4404d902717990d465d685a307ba07048b286d106a20dec1f0853b110e448460885b108950d4615883bf06f618ac60842a980861f3c154927b0eba0d42294c3850bcd0dbe5fa8be906de14a404d86b1181a188411082c1120918863d787e90d4a34f4310908707ca303c1e1859703763ad435586b71fee0f0489946b78a6a03c478c81c71f4604543d146b186de14a460685b1181e0f0c9fc8bbc8ce303bc0174643822a06ba294c36f0136236c294462ba252301a310c2b7175914a63d787eb0a110be63f582f8878303ec0a6436f86de2fa21cfc22525dd0dbe04d839f07820dbc6068683181d0dbe60886211aca165c9ef89290ffa35942cb852919fe0f648e980d51a9a0dbc66845298fda002c6ac827b23a649ec6a6852919a1188677683e3099e303c1e185971d6a0dec8e98bcc8bf306f40918dd48a531d0c46543c187823042201c403210d0f061cf91d10a52319464e839f1aca34f404d821b05620f842cb878907820c8c9ef82ad124624ac008885705ea432c2968cd08807100c85c4529873e474429445e785ca4e5a294c39f1a7a1a94294452d81723fda294c7ed05aa133c843439f91b60e7a188c3fb23460c444d087cc873f3034294809b0a5a31a42d19165203e44cc34380b9024633546a882b7073d14b68b2901f107e1b42294c09b22ca407c368809501de0b5408445098b4644cc17ccf5105f24422267c2b51779088e1118ee28137026c54144af8b5a1d2c791916f0bb112861f88502833f1cbc1e384c481372c6404d883d033d116e2cd87df0ba50dd6227924d0a45067e0cf87051631067e58c890708b6026c58c8fdb033e)) (q (ReplayFast.packedGroup 6 0x1d941748b6716d22d7c5ae94310e5a22fca1c84910f890d7615483ed0a2244c496d8a91153215ac28183f30246296c210424f8a2244c42df8563039e08640e982a90fc607f40b487651f3243f40a9924083a7073c10c82a90a22074c3ee93a507e61d941ae41d38a2244c42df856307da073c10c82a9049e3d8c46d81d302d21d941748b6916ba2c941f58b6485d3054c986424fa03e048c8b285a307da169c22b92db15221abca18874b0b1a22fc15587b1126e123c217916d05d23d2428f824f083e2a2a154c5110b7e04c40f0856322620aa43f3897d1ca607445bb8b6b16da2dd4a18872d28720d4e49a84f712750aa680f81230262144489881e10b4e0fb40e88b77281e2dac5b69431055622fc49d848f102908660e782a907960fdc10c87d7256e105c1688383274a15aa10cc2a9039e12e41a985ef0796097416582af0a223d8c7929131043225f42d38b1d0f12195c5988b7d170e0f2443c868909d61cb41d2879e8caf2c4c243829b165517be1e5845715322a4424382e9223645ac3928a8486a7073c15484b90a2205a42b583f707963d8c28891310b7e158c1a9851102a61d447cc8f9724c24e443dd87bd0d3e3e4c98c8f911f1e1b7458d456b8a2205a42df92c523ba2a2c54c87510ac62a447cb85678e5a49848be8f9489730fdc3e993a4855307440e7813103c2503c5b584b90a2216fc2b18b6d0a960aa45ba872d00f6218c3d390fb07f644ba154c5110f9e0aa40b48b5b02a63e6225ccb6d07aa169c5b984dd090e3e845ba88dd11be459480f88c50126048c28f914516b61c9c792824f129d074e3c6838305ca15ac2d1856722ca407c9b5881b03a601fa1aec51102d20f2c2df87dd0b46158c898835d20123e6487e87350a3212e422890d286a72d945af8b67090e2d720fec3cb06a5074e2f7936680131bf400481fd03a6195c8e98aa88caf0b3412e831d07962aa425280d5039e2e440de8b9316c22e0c32b86790fe9074e0e9863b1551074e1e58aa905a24adc12e81d305af073c16b8b2d17222d840b08b8283a7074c55441fd80121bf41d881cf155207f48e983cb171e3d8c46d8b8316f6121c5c841fd839e2aa435c87190b7e04fc7fb80cf06c250ec7fb80cf018a44cc09f8389079607f238cc1cf1552409c35cc3ed0b5616fc5968b8f1ec62dec35c8b91109a0a6a35ccf6316f62e3c596829d07d62e4a2fdc48717050b5e0e78b9280131bf416b848d00120e242fd848d0ada00222fdc1b3091a002489986b91fed0b5e37e83b10e321d346e9936307120f2c813813f0ada2bc457c8af70bf60f2424c8adb05ca057c16b474d9ba60e24813856d15ea2bdc2fd852d0e151d063f183608adb04e409f8ff7018a033c261856d012a06ba38cc6fd0e324a6a392c0b90e151c667b182268e17086c15988c701551bf60e886b78d6e2f9a37ac1cf16dd1b0e0e78b7a8d6f1a4411383d5027e06f435b83d5044e04fc0de91330ce61ae692b89888d6f03540d946b18aa2316a34dc1cf171d1a460f08690853f13f414f46919ba604c20e1c6850792070a339c55f0745185606c820689a703ac26944a78b72402a220d02703c2089a1d8c3b103d207446398abb18ee110463c84a718fa0e6c1688c81005250c4638893722da147a253c1e903a231cc55d8f6318ea13742208c7918ee16aca1c8fa118fe237414e9121094d11060f481d118e62aec7b183b1088215c616881f5889e157c050883525d211e406781f4888307a40e88c7315763d8c63a8c7d09ba0ec463b83cf0b56121c7d08c7f11ba11048908c811df231c429dc6cb1135129ea188c80822b0b941ea813f1fee045425341e9876214ec2b881e923a607a430a863b85a2185e8a983af07120f2c0b5461583d20e241e587950b7e44cc09f9455018a033c1b087e307ee07f647d80ff02d606bc488883883d30e241e585910f2a1e248998dd3027e51542d58ac1158607f430a81b3048a1f245548abd159250e40f484910fe918563968551158216ac2c887891566495c7a68879125224b445e834713122aa2122d1330af604fc1c483cb07e60b9401482450d71184e2a58aa88ae314ec1d881d10f2a16443c485ab157e0f5409f81c1091206f48e98c8b12b215dc64480c5019e3064648872d0bb221e4494892d117a0d1c3488c8c8a770ec48138bc089ef024c1a343b18762073c59b43b189ee14ec0e783b105a216fc7b1839b04ba268c1138b4716722d044b2856302d21d940a98f968a7713dc1d881cf168616ac7b1853b1346089ca068b3d168e2d0426e85278a4e50c229dc3cb053a3d8c59f8b45090e2cf227bc1d1039e2cea267c1cf16a912de6178cb91e9a335a251c74b12b90fae15983ea887325bc66e442d8e4e3bca210c3ef15222a64547872d04fe50e41a88a8511220db416688fa87d716a435786871fe909e613c86f487c31d5c19d82dd22850f5e57f833b15b90a8e06c869b054613da10bc3c507da085a1a2c5b102a61d5c1a243b981ae041a17bc8fd10e24f42152c3b905490b3e1e793f4849b1f8c1f34165849a3d8c0b2424d97d218841268165059e446c61642cf855e09341f1805519a60f0c1678cd10d0a3ad42ca8cc0849b01541268c0e84773b8c3388102842f086c342878904760bd430b8216849b18841f182af049908ee3c48fbb05ee08ea167cbcd0592) (q (ReplayFast.packedGroup 6 0x76a0c1c1d103062ad414f81d10106060c6128c410e6212441288c3f0b1e09a46249011125222f4050855f05ee4dec974429f83a2060c2488c410b56094461f8083184a310c2758299189209a455a42998e62163c3c490110f5620aa134c269030607441288c3f188216ac0418c250922311c26e882b18923e8446f809303a209440c18c3f0b1e020c612901f156a048c37d80bd1885060e0e8829903060a162a88ae68307074414c818315da09445728f4d125222f449187890b1e020c2df873d15ce23b414f855f0b5643ec43c8acd0fce2284185823115b1060e12881d105321af48b285a307ba49fc059901f0246020c0c1844f1215060e5738ae50b1e2aa40c18acd0df60b6445c8ad9224250c4577828525c9060e26d85ab15522b9c2c78acd15d61bec26e81828533074412880830b7e0b1c3ca82e70d120be4050855f0e7a23b416b85c50532439c87687070e0625ec08542d791da1cf42af80a105ae43cc87d82f70e0e1c0c09b85db021611e403e84c285f3074426d808303a20b1c3ca859105ce16ac43c88ed17ca3d3449488bd125a1e241a38be6846315bc7a6892b107624a441389230d120f243c483e906e60b8475e8307002213e411884aa85ef157c05081b70362057c1c542e783a209445f142c783a20b1c1348bec85b31cc41b982f684d30284128901f22ca015c368826b08a609a423a42c7810609440e88be30b7e0b1c16bc6a50fda07fc39e88ed22150b1e041901f22ca1b4412885bf05f209ac41f82d485030fc4140429f8b562aa47a68929117a248c3c4858f0a8a13ac43c8acd0e6622820ffc68903fd0a6635287ed22150a1e4b58f4c817b407c8b286d100ae02f212fc6851a8509460df828684771ccc3d291f50a1d06fe24483ab0b8604dc0df80d71dc6026411d41e987f60daa0eeccb506360c920b0c16119cd06be16c8cf4831f024c37d416b99460cec66341618a960dcc36041158a8a17ca060c5451055020e03d858d0b1e020c06081e101db073c54840c1839e2de2041c07b0b1644ca03dc2f30b56073c0e880ed02c2020c03d81d3164e2dd41fe8691044e2dac687829b10c62dca03dc1d1010603b40b08ff7226615e4060816b031e19f434881150a221b1403d87a7078248ec387411583a2020c076811502c1063e2d581d101da05840418ff7226615e4060816b0d2219cc26d818f1882344c14d8d04831f074404185bf0d2216ac07681611fee44cc2bc80c102d61fb433986a50cfa02e409f83d505e6063c1e481af04a207a43858bdf0bb245bc28f418f987e121c623416b8d220f545738ae5090e2bac12892e48183020c0b080ed03a22bb433e8ce303a2345489980c1022a0efc07186c50299045612886b6818307443488d0b15da34542d58d270ce613742208d1c8107058407681cf0b560bcc2df83cb0106074c16380c104ee3d8c35282272262158c0b48b1d022a05ac5b28b7d0d361a240a98f9082d70a6c589411596522cc42438b2a81830f2c17981d3058e2a645428a9107921764496886b1f420bcc0e9824f074a16842de86d701ea2164915408382c20fdc1e580ed05e60e248a981dd1eb60024288813f28aa04540b58083031e033c07f82e702de0304040939308e907765538dd302c24d8c1e585ab03ba097ca008aad05362a9212fcab7090e2ae20eec0ed155d06be6838d1b0d120a6c26e829f1e9505860b0869101da07440e781af164e2dd45bb8b6d044e0f2437a872d098906be0b0869101da07442d582f3035e19f40ee83f104be00243a587b5126a249421c81f117c9097e0768161035e077435c867d0d220744352867309461d9412f80031a2631043428d1484bf1a941f885ab09461d943da8003126a249421c81f11a3a217c68d41dd81da05840d7867d226615e42ba869103a216ac1798d2b1896343468b829912e6339414d89231a522314795851f001106be0e88aed15ce2ad457783c9093214a456c416181da0582016c227049e00b45544161839e0bcc2df81af03a6077420b81611ec6089c898856305ae05a43b292431f2e054c5b38b2516d209fc5ae416195324b6c5428a9102c22a2a0eec3f507060cb43ff41af8b7e04fca2a81af0c76033c3a041af85e616fc12f80090a2204fca2a8dd322660e2492b848f09ee1c740ee81ae891f0e242f3425f87120f2c0708f5b065a097a076c1d1039e03b425c90271621110628f91731f4107c60a983e081db03b40e881cf0b561a4480f902722ca048c5b58b77044e2db40f880b90dea0aae1f888bf28620aac49d848f092a1432076c1cf05e616fc81381d30b461bf413b844111c605a43b291310ac603b458b92431f2e071c78846fda04e4a6a041c38901051ae686b913285330a64695469f98be217c63040e781ce314a33ec3850229195e2a587208bdf120c795456b8aa22f62196c7e70ad61f8a0c7c18f12b60cb2128c5bf04a247422b5c3cb01c103069c481fb018113de7fb8dd3283e00740b744918aa23102210cab11df22a8220fc4dd17390b1e16392b6862b1b2418a429998960a6468b441787e20fa45b443eb829647721d2c5a10cfa19fa1aed33725410aa62888765248616fc2b1913121f9093e4488a8e83a700240e983b0843319340de41d383a6073c10c824f05520fb428891310b7e158c2d3835d1ec60b444be825d02d2) (ReplayFast.packedGroup 6 0x3bcc06180bd0a7630da061d01f22ca1b4409b8f630a120a748a383cf058a3fe4014819d035608c461b40b38306407c091829d01623d8c00e8c530d6213740b580bd18c502c60c18f63079e16ac00e8083185e309c26e84871f4230c446e829d224230cca1880bd185500860b08ff8803b008400e8aa6810b16ac2a58526803b060c059855f003a020c39e80850042030c05887330f4a248c89085ab0aa243ec3eb82811561030e39e8ad50aa248449b283c921f6248c3eb912115ae12649048acb0e8600a41c38709133502ce0c183cf003a008455485450b4e020c04286db0b1a2abc05981151056048c91585a1058e04b416c8af915b61f5c0cb40b3879248449b284c512462b5c46287d70a3e065c565408580422ab405880b30106060c010801d0b5602142af85bf0d0a1544399873d079e393c87d90f30fc61a942dd85a122d6070425981230dee04ba059c0830306008400e85ab016202142af873d079e16fc56985512422121c3428e4f21f62b3c87987e30b4245ac3d684b30b7603349be8099038902161e78aa90c2602cc04281150536048c91585a1154902ce2c68ad326ca121c4948acf117a168445d809e8163008400e8aae810b16342a284eb022a20ac0918135010902be57c8ee715810076010818301060f4405787dd286a459406181970d7a00741078551153e1e348b287dd0d6a02c41e89109203e065c18983bb07ee1c9c06183c50166086c0c78407035641d482382711e25063e3c691650fba1ad405883d12212407c18983bb07ee3d4433c80b908360abc11f885122421082059cac9096a2af2057c021155a020c0c18021153e0a742a885ab22ca407c09b91470b1a063c5548731156212d45508029070e0abc4af80cd015e02cc55282bb03b9063e80f81230b1a1bec45c897f156105ae2c685a7031e15a205acb0703e22b82042ca5b15e900860c180b500420b447b1816b03ea152c5fe4021816a00842a88c008043020c0c18021070e0db47b180b50a860034352873d0aa22f24042841118061a143aa4085878a3d8c352873d180615ac3c490110d0a1cbc1f482e1124624a480d90828043060c7b18083016a150c00686a50e7a02840da80210aa2354c66194230e5e152c85a8d4706e6057c5ef4021816a150c0c180a1036a3d8c041800d0d4a1cf40b58bc90a962ff40af8c030d0a1cbc2b583732169003605083cf1ec61e3480f914722ca015c2848137018a130c11c8387033a102400683bb0d9e00842298477010a19242114239a03e04dc8b284c300ae02840da808108ee108c8c38399129d08c601085b908b213ba0b0c3ab02c105ae2a880b582d6060c9ab818302d60fdc05a80a10abe26320b5c1831ec602d42b8816a83970f247a685d9196505ae0b580b50306020c2df8f63079e204435287e3032e0b3c2d58269039608c45ef85df1829072e1e285bf0fc6157c87b902304722fe460981cb178109a62df87e30d4a020c2ae855f21ed08c6055829b12462fec9da8bb883bb1a1c26e827882d7060c05a8f630179058607883fe816b060c04180b50b1e058414382d10b560e6c014816b03ba21e41348943046233bc2ef8d4a846304d41188bda84d33d34491882322420b1c13441dd835e35246b188d719f906be0ee8d5719ea054c0d741dd8b56163c39882d9053e340a0b5c5ab0b1e123416b8f4d10f2248c494892d224222f40b58ccf03ba32920b5c29302d50b5e6628ccd19b607c465442c789d604d214fc78b286224d449d809310d60d1c2e3428782c202d42c782870b560a7c6098879180204d42758c08853f0584041873d0b560a1c05a829b058e0a7c60142c78536302a14fc5ab0b1e13742e388df0126237414d8687078a1234352818309d60a7c162873117823984282849703950a7e1e7889b05b22f82143c161016a163c24680830b560a1c66b84b7199621e4494892d117a330c149c7890e5a0d1a143c29b17a104d67a689230f1204d41434161816a12340c1808307a2058416893a10fba4adc44d83b305261d9480f80571ea244240d581a7033a1c9c1cc90c7204643f47518f990422011431f87a082c3060c05a848d01060a7480f91650b56048c05c8161053e0b5c6a38d610e6212d41638cfa85af060c80f8123053a163c24682ab1aaa50c449b887511fa0b1c67942ab8df622e4890943118290a7e2c7868709ba171c28688df1276209404984a90ade0a7c44a8bfc853f1beca188c0482c3163c0b08ccb19860aac66c41618d0e1374286893b179650c45e940b58306020c7b182d705ce1b6c1cd82d100520a7c05a8d371a72177c67440b5816a0bdc0b08d3285ef0b640968cec85cf060c7b182d717e6060c7b1808305ce2fc40c18f6305b22f5c014838717f20454091945501fe190a173cf63016a32e465d8cb30156248c49488c5117a028404f851f02463284a2a83870c850b5e0c18f63053a407c16b82d10fba00a41d987650356067487e8f99114e054c5eb42d78306407c091829d1ec60b5c1738d2d1a721cc425a82c719d10b9e7b18bf11ec6163437d88b9224250c45fd42d78106060c14e8f63053e0b1e01482c50d9504b627585a70e620fc4a18874b1de624d449b893b025a024c8b6886b0a0a40bc28d8fa102a21fc214fcca1196632d40f88cbc84d323f4a188cf684a30b1498741db8d5e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b9ca028ae51552151426e85c711ba44841db833b157e02ac56c40b3801203440598009160e2bbc252800d25b502ce00480b701a202ca05bc009016e030c04280b780122c1c05b92db203e048c2888009204e4b3c57f816b15ad02ce0048aa9016602c2068c085018708ec69540b780122664059c0df25b500f61ec80b70d920b0c11083f90bc608c4106803d0afe098a009c00d0012004a055c00d016e168c3c68221001216fc1fc8437015604f42f280f5038a03cc3f540ab816e168c11083d907f210dc2f18343027a180410580f50d6500b68128a9a80131e3c01680ab01060f4c00483fd01a208840d980b30775002605580c3005a00240c1852e805b02ac01681e100f500b6055802d03a2020c098902722360f4c5758aed15ce121c57240ab83a2045407780ab005a073c5a54115815600b40e88acc8183169c06040cd819a04545b7418f839e2dd206fd11b001902ae055808503a202ac1ee85a30382048c8b2802d02620a14573800d03661cec06f8aa915ca05ac26e8aea81fb046c0a140b1844e06cc00640ab839e00b43e3802d016202ac17983c703a2446c07781b31552169c2c8878909b623b43cd8923125224b445e886b0b8e2b9c57284eb114102ce1fe86c7046202cc13240ab8156074401680ef15d902c60e8802d001a02ac058807b0f1e03f406e8b6e81fb01ec00685c3024603f2058c00d005a04c2055c02d0161002e3f6800a805b00b4055844b00f502ae0558171253502ae01680ab001a2a0a055c221057e0f343c7889904ca1b5c1a4853f0ed500b614e81cf005a08ec0d98aa90156030c9ab8a992236063c2c885a703d62a22055c02d26ae02ac12780ef22360f345528487154d093e0778aac81db2f7c1228ad2815703bc557402d801a4d5c11d8a87001a08ec54c85910b562a1422b80ab0e1624b405c886b22d600b4076423b9ec601ea11ccafb077e2b7a118c2c3121106be16480f10bb5060e0e7807b03063d8c03d80ef03c207445a5407181ae0ee4038810a830701ec7b1807b0b86048c0778085016203f608a80cd83a22db2058c1d116e90216812807b81fa03bc11381cf00f62e440c18085171e08c411d407b81fa08ec0e780ef047202141e780b100f606bc5a6407b81de073c07e80cd00f608ea0d7cb57035e2d5211cc23b01fa03bc0e780c3010a02c45a68b5716aa0f3c0d7c487169d02c605880ef039e2c4a058c08501de073c07e80cd0b5606bc05881cf01de2c6a0d7c0ef039e03f458e4085810a4d5c11d408581fa08ec0778227039e06bc042818317222e3c118c3cf0bf502162df80fd035e1f8c07781cf019a08ec40980c304d208c45ac808516a908c607781cf0b7e03f43f1823b1026030c13481cf019a16ac58e819f083e07aa0d7c1af046101ee130807a846303bc11381cf162d06be07e823b039e03bc0d78625010609a4133823b035e189404180ef039e03f413480cd0b56152c12784eb05322c720d7c0fd039e03bc0618269047206bc5a48153046106be07781cf01fa030c134822724861d942df873d2262158c0d7872f21f109a60668b4d1702067c5bf423984760b441f988fb06da09a407780c301fa073c11c826796b22d5c2198b22847308ec16883f311f60db407781cf01fa03342d5854b0472093c27587310532099a134c0ef0186073c07e80cd0476089c06a913128aa048c1348b5916ae12845a742698472093c08a873104cf0d445cf424f9716067c5c44239968e067c5a240fd84760a740778227039e2c5c07781cf163e03bc07e88db203e073c589858f010a048c04180ef039e133c1558b8681fb08ec16880ef044e073c9d080c301fa08e45a840fd84760b443ee841b06da47241f983df01de4e8407e8227039e093c5a08b9316c2236c884901f0f160b84596872702460f1410d8f5c849f03bc11d82d123920fcc07e87dd039e0aa211dc0ef0f8d08e61cd80ef23921f741f982a88463089c0e78b4f16a22d641f08b4882af1b142de859f02ae0e7c38686610c15088e190941084234734177420f817a19c2077c00d11e603541ec81bd026e003405e802f01de1e8a0efc5950475008e2a3802283bb0f2c17d409f8b2a027a0e9c2cb108907161ec81de816736bc05941978e5e0e720c7c24f0135060e11386c282c316b4817415da3a619f20acc3cf1ff104d607784a6825f0b04133412d85821bc2066c97d0135031e1d88c7a81870bcc0e9400985e6002205ec0c7044502ce1da835a816313740f5408589ba021200ed43118d9003600e8ba9016215440c1800d01660b442c6801d1ec600a405e8731018612d461d819f03ea30da061c0bd03060034168801d00520e6c7b18c3d05b207d463140bd83060034168801d010600a41cd8f631866308c0f881f5185502ce0c1800d003a50d405980bd0cad02ce0c183d1010600343ee83b305a2105407e93a1003a407c88481ab033a0e64642821121fa0cfc5d2400d801a02c600e8a9c801b16ac00e818301063d8c058800d0e7a1a940598c6b18a21ccc2a88299105613a42758c5f0abe25dc144815902ba127c2618ed88167003400e81831ec60f3c5d88487174d003605881831ec6163400e901f053a048c0068c6d07e21cc477980bd18bd003604181830166150c00640b381660fc40c1901f02460a740588f63079e163400e8731096a) (ReplayFast.packedGroup 6 0x1bbc87f43cda3a605921e0c66323da4d0a1dfc70d20e61c4a1ddc72d00f5049e0938241919a0d12004c00904810d06004834082cb00240b240558012015204dc00901350ee600484bc876f00242fe43b380124a921d8c00927990eae0048d3c874b002429a439f80124af21cec00925690e5e00492ba86b700247ab435380122cba1a8c009183d0d3e00484e0869300245394347801235921a2c0090ab10d0e00484e4867f00246a2433b8012329a196c00919d50cae0048ce0864b0024697432180122e1218dc00919e10c4e0048d4e861700246a8430980123172183c0091a690bee0048d1885f300246ac42f78012356a17ac0091ab90bbe0048b7085db002469142e78012342216cc0091a410b5e0048c2c859f002465b42cd80122d4a163c00919910b0e0048cac8583002466a41d58012075215fc00917190aee0048b62855700245cc42a980122e5214fc009172d0a760048c388537002463342998012313a14ac00918890a4e0048c648513002462b428780122c62142c009180d0a060048bf484f3002460642718012137a134c0091931099e0048c9c84c700246474261801234ea127c0091a9909360048d24849700246b34247801234fa122c0091ad1007e00a801f0ccd01ce040807308e908ee7ee88851fb108e63f2834d0fc508c60e68bec844308849ea914c844f156c2d98ee4841b052c0b042058f221e4c0f941f18c3e198a0f5c0390c12092a0e8c59d241d073e06c810a8397002402a859b12c10716004873d061106ce004862117d1067e0cf8c030e5e2f220cfc72d0e622f420c7c0090499060e00492a682d703849b2415b95aa2b5c2508ad082a7072c614413da8a21a9209bc7310a8e43ec0d590c082630d3c14641158b5e1e242ca84ac81eb00245d640f38e960fc47eb40ef8a4a1402076c54701c347d404f40df8012344206dc0091981034640d8ff6819b00245e640cb84fe3412011c5ad0045030e00493a281831a143418c3e816b252404140b389d6151c2f540b180122f72057c547013d02ae00488770f4a165c697409380122ef2042c83d01070024555407b80122ffa03ac7db10c1014600483e6807b002460840138012303a006cbe900130744004800d04764a6a006c1cf001204c403d81e11696170c0918489075a014406e80cc801300f40288075001a081421a911b01de06cc55480090a96004c04980af01de00340d98aa90b4e164404180ab03e22b2a041c0ef001a06cc55484eb0b4e002414c8ad6802703bc3ca800d03662aa42a583cd002603841b68205086a446c2d385910012171c46e88df11c2448449287fd07ae1e94a1c89851e4d01d6006911b007a03bc02881b31552002403a8083059a00a40498085015f2be40f88ada8127171400680ef03662aa42d3859100122bfc1eb8add033e1d2c49b893b02a62b448b688371106148489980e30d25021603a803d001a014404182cd0b8a03bc3ca81b31552169c2c884eb010a02ac1d880af126a024c49280b10e4e48441c488e522a502c6282849b0f2d02be077800d03664c2455440ab89d60262042c0ef00122ac2041c00d223603bc0d98aa90b4e00244cc808315ea02bc57881f1126a2b6c49282450f4a2b3a041c00d2236002407789990b8a06cc55485a70b22137457d84eb03e202640764075801a446c01e80ef00a206cc55485a70b22002403a82cd0a9600a42e388dd22420f5c06083b128724c2457c4075801a446c077805103662aa42d38591001201d457a80af052a2bc203ac00d007a03bc02881b31552169c00480750762020c57d8aff15a21a0c9fc86af07de0914424839715ba0d141388fc68107014400680ef036650e4554407581de00340d98aa90b4e00241e380c115f62bfc9fc8ac2807b014403a800d01de020c57381b31552002457781f1007a2b62041c00d223603bc0d98aa90b2200245778ae715ca2afc1f781f115b2021404140998f121e9439987aa810b1e24490872d06a5020e077800d03662aa457384eb0a8a446c57283d90b4e16443c480c10b8e2b3446e88df027e3fdc4068925065602e4393936d092a1e5a03ac051001a446c07781b31552169c2c8800915de2bac5738ae50a8a137441585c7159a237489991210af63b9c19d8975157d0146059807500a2020c11d8009039e2a6400681b3059a2bf455480290169020e04c80518f1616fc04280ab094a50d49d087dd0106003402881cf016244245438a89150a2aa43938563258a0fbc1e2821b06a2408c98482f5249102de2858915122e44844348f2d0f6902ae80f81230b460214573813107e2163400681b307b610b45544075816601d4055823b016e073c54c40b784762c0c2d4800d01be004c0d991eb15ee2bf45638aa909ba151427340ab80ea026657680ef031d01d60558085253600348b2901f026e036c06f8057204e451c03a809907ea088415f867706861b549a481ab0e3e253c07285f5083a4cfc23b4099810a00340d98aa90a96459480f813701b6015ca0280cb0b52002405b893712761ff443585c70e96114c04c84750cb21e04393894f0db213540719223047102de19d86a280eb003404281b322ca407c09b80db01be015c813878d00120fcc1028029070e056c9a6824707320bb4211876106ce3ac403a847481570214098808515d616a4006911b0366)) (q (ReplayFast.packedGroup 6 0x35c2ce8523155216d4927854308b605ac1a6812315222a64281809f0e5a16541ca88bd11fd05ae04d911b03da035c1a681230b3a3fa459a85b5249e148c22d854315522e7c0b58b8a86ff0424041414387a226040a189810dc61ba4840436586fe0d92206d0b121421b9c82942a9855211ea203c5d100a90f4e20383d3209d101e37786e521490ff60a58d1a816702cc68943f5893e424a04ac09524610f4e3719056841f1a342a084f1041d000613883b9116600048d943879e7a061c74b43798b6a17ba130c26121d10dae1bc828686cf0714766849b1d9d02de4a78727016d0d8e2aa836a82cf16b43a5854f1fad03ce2d780f2816f0df42a7874b0b5a02da08ecfdb00a90206758836706c6020408e816686f300341bc80cc86d70ddc39684170f050b8e171866486b3225c29b42e385c61954329864f23890c66386827885c74de4124831908f1051e0e6800c824b051c171812509da1fba1aac22301050cde1e5872285bf1f6c19b418d831a2f3a152c3c307920a5214cc0550105071e0e38082852f0ff42ff82a4819f0df45e740218042109406740d38bd2034a13bc7711f9506363978298819f09dc1fa82c5019e1d0c7b1802911f6189404d836d052e06341e382fd180a48241e38935124a3fb439f8ba6831b0634010429780420fd416288fb06da00a47b1809b06b209dca1f80cf0e862fdc14b8c1285331cc46a94297878e1cbc2cb879b124624a489087fd0f06150c2a792090aca16cc6b0427784ee0fd41628021287e2f440108fe904ee033c3a18f630c4a2f4c5e385731745008601080cf07ea0b1447d835501ed099616b8f4d059d0086010827700aa063a010c813019e0b143dd802106aa0762010c0cf058a1eec01041f7819a0df414341c780aa004a067c1c700aa033c00941c7819e22040c6c3f5058a50fc13b8c1707e23d8c1a6859d17f2048c291819f18061d246054143a0ee1b7c83c40cf831a204c3f08407081a22043ca838706da09dc31281ed1ec608e42ce86a5019e026c09181f7179e2fdc1e3872f0b2e21dc480892905be20bc0a180e7098a09920a1c3f90e7a49640a18e631f3e0dac421817f02f60a5c0e390f284cb2fdc3ca86890a461a7a0fbcf630c4a0f4c0fb872f078e063440987e10f2a101c7b186250d4a0db413b82c50f3224a43fe924b0a861cf43c390830dde439a0e3c1230a861cf40cc81c71e2907de0c68f630f2a204c3f086250d4a220413b855d00062f4c3a5859d04ee148c5e5404b83ee49e4025810a831b204c3ca818d0db609943f1418d84f2101c1c3818d07ba155c142418d880e1e541c382770532038c7b1809b0aae06341d8873d084e158c7ca418d870e3d8c04d8277058a04240c683b10e7a109c2b18f43019a04ac03d4299880e103416292b704ee1e543128f63007a0ec44418833124a10c416b93d9053110c61408f53124620c4441442d8fb2305a203c2c507f223ea146c59909060a321a8c35107a6510c5fc43d38d0a1a0c5d3435197ee2ebc3448c1286931be435242ed839a0bb21a3d24d2501049e27e81268057015401542f985661cbc84142d984964552165cf33030e3a22145c55505150aa640b86628527017448f834e84cf0734476426186fe2232127c517213d092e483816502074cac1e980d5037a04ec1078102838b4254851849d1da1040e08183d3017a09ec0de864d00ee1fca059c0b31a8d05861f183ed04c505462bc928681c315e48ec407f8b324e9c772401d80fe00740708fb905f1038603f80e10b3a09e2070cf1b04f101fe00e81cd00fe346c0e682d90b3a148c16c407f955a05c413c87d90fbe01fc070870502d103860708171155a007413c87d90fbe01fc5ef8149069a0c7c38288c31abe1d946a3872d1f4903860b88aad003a09e43ec87df00fe2f7c0a4870502e2230c0b48765100101fe1e5838305ca097413b82cb0e0a0d340f680e100fe101c3b040e18bca4d1a00ecaad039a2fdc0a8827901c21f643ef801d1aa6241c6aa843318b100763ef87d90296152400e81611ad500761a689070246027c45c88bd224224a47a6801c81c3052c16c81d1120e344c0918c470a9207140708f4c838b0b645f687d102c234a20a8cfb904f104de0e6809a816702cc0e681368167073492580b2826f02cc09b90250ac2026a09bc0b3080204dc5cd85610b3a3b2a09bc0b30252241c5e7837b07c63004180811104e61d0c5d782b1182a09945df4129a052078404d40b387c6100415480550fda0d1c0598dd31fee474c13080b9052609fc05d824b2312099a059c055068e0f0c20087ed06922f3c1bd872f049e071439e84eb0a8e02cc1398595238e04a408a813721f61d1c3a789290b86069445e82611f4e1414240847f02a210c215ac42d052a0ad41a8442d85660adc1314423856603d2210c5d512a6173a20fc25327fd1076396859525ed105e17e862b12290b760a58161a8620b740b0441581260b1404144098a9e142a203c5f7103626521ffc5e527090fbe1f78c210d12325a1f7c6850d06306a0d3c1a72681039e073825f87de1a1c12f43ef92063502145c28b0f2d0f9e79a81871d150a6e396829a855b0ab40c881891ced0f861cb800c87bf05c41ce43dd82960a1a1edc0550fd90f3600680f5056e09e2111c3cd04450f5e3f683a503890f4639489810dce) (q (ReplayFast.packedGroup 6 0x47418005029e3f2c31a8061000e3adc01980a5011a3f0c404836908ba208447a8fc504e2197440e849f0c0e234c7e78fcd1fa23f4c3358436800f00047418061029e3f2c31a80071f8a11747e18609007202b2003c001029e3a0c0308fcb0c6a111423a91ad1f9a18140d14001829e3f2c2328fc50c6601a42ad800708d63f0c2b08005008e3adc24e8e85111e4784000803103d900fe0a78fcb020a11947e2863308d63f0c034855b000e3f042b08005008e3adc01f80a50ea609dc3bd92c0820b3f040348561020a3a0c0849418820b053c7e58e8300d2156c2b08005020a11d40c88a8302161dd43bd91ad1faa3f4c7e88fcd0dd24a5c3868b1a83771dc41dc4105829e3f2c0348561000a11742668fc30ee23f3c0dd80390c5e00ea034c1051f8601a47e284651d0600e40a78fcb03fa23c447a917906d24754246935b08ca3a0c10d8f4f0a56158a10dc17b0135083631784cd1f9d07f60fe80691f8a053c7e581051f86182400284cd0ee226447e741fd80d23f14232837e80d304147e18005029e111423a8069000e07f475b804701f206a4a26835514b64a320fec14f1f9612740fe803100031dc400041fd829e3f2c742888f23c218cc0f6cfa900de489a034c105029e111423a8fcb1f8600140f68ee9010601a43b883b680d304140a7844508ea14447e180051f9607b4774806923de3adc460889f104201541db834f0dd212347ea8fcd01aa0d220f6c55f0a22053c7e58633008e3adc742888f035747848f1410588d63a0c0d581051f8206441434105835611ac741845d1f8a018c0a78fcb0c6607b4288844d114a23dc0fe81051d0600c47d4828700f64c84199838f0532004c3968fd1063e061c7904105800a3ba404183b7020a1ba48d68fcc83fb11ac741845d1f8a018c0a78fcb0c661444226889f104200143b8834283db158c0d5c46b1d0611747e28063029e3f2c31981710abe07b40d58f21006a24ca0f6c0051f963f043ba877b1faa3f4c7e8929725461dc418c414f829e11bc741414f829e00120ddc48d0322026a0a7c1bb1d6e118c7e284691f8612740a781ed0cc618b49069207069d07b60dd8eb708d23f0c24e80390c0647940f1c1e3112506ee2318fc5037615840a784691f8607b40bd8191030e3d3c7e08f210492006c7d48ee90c820a4c24d8fcd0c320f020f6c03900c6022c04d8809091a078e410834e8377118c7e284691f8600e40318087010604240dd81e31265053e2318fc508d2053c7e141e38c7219047e780311f51053e36d842503c63f3431c814e83c71b6c1a19207241906ee74181090216061c0bd8f2100363d3a0a9c3d9016a09ec06a858b0bf104f62b08564810305047f4811d04960b447b18351037604f4040814103c607b41e481531ea907b64288857224224ac7a6900117f5078e12581bb02822ecc1a6924b0ab6048c5d584a1175106ee7b181bb023a04f4040814103c640042ce893722da2584291809b1816083460141e3823a10b40a041bb9f72050209ec13d05a20474609413d85a204f41578f6317ee020410d86891e9a24ac42b8141079208fc0a9c0b903d904f6168824b175d02060a0813d0fbe0b145e0813d010205043ec82c517850206162824b1742050409e840f033603ec16282d104963d8c1f787d90822102c5dc83c907e2165c7a6827f0376248c355912109aa4824227874312920204457413d8282514412382c517860b14168824b027a0fbc3ca86a503c6054c001874b1775054e16282d1048e078c09e879504961a941f787430eca034c90481fd126a49a4492910b0e5a1cbc0a941e383c6093e2ad8140848f3fa40a0413d82820b1409e8ff1178104f608e82d10282092c09e41e38baa05020e1c2550386426428c90ac83871454127408585a202120b5c485103613020b2c55b05bd05060b2814102ba05ac182813682d7092c07a8055002605940a0815d02d61054006416b82ca0f54125830500aa114c1d5807b0b2a0f243ce892b10ae09e431481e304da026c49488bd02820b940b58383066e0ca40918727220e0c4414241418872070c0a0830500f60594157800d038e091c1cf82810a5a02ea123c1c70b2a0fb42c241c383860b2404941c3828200340a0824b060a01540098055072e0b6a0a0c30500f60154125841505a209e40a080f500260cf42ca81c3048d0cf60098593038600f20a0c24b01ea10541f6807b0496015418282c505a209e41d586a5002616543c483f702ca0f2c15783c904361e74491892b0022215c45480b9016216f49d581bd1fee050409d809b06ee052439683630aaa0cf4821903911464122229c2d1001903b607685d88873092c07a430583c20592131c305052a098c10d843886a709e43428295039a0d4a188c16b02ca0e0c02a81fd0fc616ec3af83108883073406f4439852a0b9c344852d0f3d10de3258302886b251c8e744339312473a218c5b509a5103605080b487a70f4c20642779e3e09da00fc3d9003d08661ea8218884b00e48af41f18c9207c219ac24b0c29005600a8334861f092c18744178a621a720f2c1d703c9085e159821687a3081433443958faa138a16dc2a507c60b6c497888b079a10121a0d11b01350bb61a080f485b709e447583ab0ff20c9214fc2ed053d0b5682790550dd2414a0b5c2d504960b6a04fc1ed0136) (ReplayFast.packedGroup 6 0xde404d402d805a026a01dd19308d6042a01ac09f055500ce1d3930a80631bb4212400f823e4c72003c149016100162f686bb08a9000600380311d0600047e481930009001e0188e830002017c0308f4f1f52001c1718fc0800f00c474180611f52018c7e2865500be3d3c0008fc90efa1ddc7e8907d1fa500160188e8300023f2401a8fcb00763f4c3bb876f1f823f4402380051f86117c7e28533114a203c0194005800e123401a8fcb00023f2401d8fd30ede3f4430d80311d0610bc01c80050116202441082710db60aa2003c0470136020c01a8fcb00623a0c0038fc508be3f0c0348f4f0072011c0008fc900763f4c3b78fd10eee3f0400780550116202c467803f0d7e3c82023c0351f9600047e4803b1fa61dbc7e887771f82011c7e2845f1f86019404d806900d60c7c928873c80d7000401881b080d300c4741803900023f2401d8fd30eee3f04007819d1e4213f41a291bb0115019601a8fcb08be191c2cc80011faa46a407084ba808f00047e4803b1fa61dbc7e88fd5006a3f2c0188e83088a001c04d93690d4100ee0188e8300763f14003809b091a00d47e5800f008e18749a880050db64a64224404780620004239403b806a3f2c00780311d0600047e4845f1f8600ec7e8876909f6090201dc0351f9600049a9803b115639940b29200807700d47e5861b007500d60008fc90ef23f443b98fd30efe3f0402381331e9e194438d8659001e00c4741847b2526189c7908035021e023c402934b02aa0ccc9e087391cca00ea023c0010cb211e4018c06500023f240188069008e11b47e580011f921de43b98fd126ba3f4a034c06500023f240ca8fc080cb011c2368fcb00023f2403280691e9e011c2308fc508da3f2c00280011f921034171809b1f52123403781bb0ef23f547e887731fa60d5c92d4069808e11847e2846d1f96013400280011f9201b43bc8fd51fa21dcc7e992a3247a3f3424686e90771011e0008fc9008e119c7e587791fa21dcc7e9877f1f82003c7e181331e9e01a4790831f081a01dc0d39311080e1cf2034c179024d011e7e1800f000a00047e48fc508e201a48f1889d22f2011c7e8876f0c1a3f4c7ea82011f99011e7e2800108e201a40078005008e3f3c8f1889f1042186c03586db0dbe46ac7ea8fcd0be21782035c3430009011e7e2800108e201a47e1800f000a3f240728fcd008e3f443be876f0c1a3f047e9888f070247849108fa8808f0004023847080d300047e4863d0c7219047e98fcf1f520e047e0877d1fa2011e9b48fd4807f13f40bc83448063062c790400f807e00047e4854f0a8e003c023840d0641003e0008fc90a2201a4035800f1e9e14547e284671d0600c47e0877d1fa2480473288aa801f19140008fc9001e3a0c0d08fc10baa1df47e888ab0fb646aa035c06900023f242a78fd3251e144c3bb876f1e9e3f147e08fd1033a119c32382491e423a0c0028fa9006a0184045880910420d0c36d91aa80d300047e4854f249e026a023c0011f92153c2a38321007e3a0c0008fc90a9e001c7e2845f1f86001401c80471fa64a3c3bb8f4f1f823f541718fa900c2022c041880900aa042441084cd09960d0c36d84be808f000401f8e830a22003c01881b4807f00047e4854f0a8e3f2c3b98fd3162a00047e4803f1e9e14547e286511f9614443bc8fd50efe3f4494b8fc1232e18c47e78333070a3ea431780a700d63f3498f86050dba1c5201fc03f0ca23f14003840d1d0500fe2888fcb00023f243bc877f1fa2469c7e04031800e3f14018845f1f8500c60078f4f00be001c7e2864702e200047e4803900624ca47e840318e36465c900861b235607cc1c28043127d003e00780071f8a117c7e18039000a05c40008fc90062022c403880922f220843b4834322ee3f42018c11700b601847d4835f02dd003e0038fc508be3f0c01c8647010e05c40008fc9036e469c1248fd11f521da40309326800f05c40008fc9000e3d3c28a806326661122003c17100023f24003819d1f820244007877d1fa1001e018806302e200047e48f21006a023c402880b2256233c01f8007001e3f4427f83450a221d947ea87bb1dd63f3a01fc06302e23c8401a808f100a47840008fc91e9e1454224400f80620004043896d001e3f0c181880523c244ac031800727221444224400786660d7c003403b853245f2018c06302e200047e48fd30a6622943bb876f101e3f047e880310067020c02a808b0e7a00d418f8f208063003c7e18fd300023f243b98fcb000a144c299876f1fa2186c44f8821088a00c4554883500a6110c246834e806316cc1ac400f888a021c000842f08e5001e9908fa880030004741814f1f96001400386e91f9a003c23a91ad1d6e00cc7e280630c664812007c00500023a0c034814f1f96001c13b855b0ac211742668fc31dd20724246809b030e05ec7908f4f00e6499a003c0011d0600fc002814f1f96001c774805d076e3f1422e8fc30c1200e40078343116e203c9bc8f4f02f6022a007ce83029e3f2c7d486350159001e0008e83007e01a42b0814f1f96001c7d4800f1f8a11749bc820d1f863d3c01c821b091a00ea007c0471d6e001c7d480011d0600140a78fcb088a018c23a91ad1f9a18140078030808f001c7d480011d0600140a78fcb06963f0c22e8fc5103a00c60188fce800f)))) (q (q (ReplayFast.packedGroup 6 0x23436285bd003a00441ea80c51e4a01a4337822b245e403a062d39124c21a9c24186a90b42184205dc1c70f2a00fc2de801d00220fec3df939124c203dc77786a70c8a120c2d083d081334d5c00882fb01be00fc0e382a50d8a023404c82ef073a02ec19583fb0a0e1d8a05dc33301f502660ae913306560c340a6408d807e00740e38011073603fc06281af037e00343ca873d07620a941f1808d01760a2416b8ba70b5e1654275854706f6026485340bb8f2a1cf41d8810501b6031c06e82cf022a02ec2499068820b0dec04982b120b1023618482c704d20dec04640ff807e071c1cd82a500221e541d8873d0ac60a9c07681cd01be0bec161814b02563e543fd8f4281db0afc190809b10fe03b2062c1c7007e0e6c1b681af001a0f8c17680cd060201ea03cd1330b1615d47fb80c507aa06742e181a5034200441b8801d038e1e540848079107203fc330847b235a0efa07fc03f038e1e5400881fb065e1c9c1219197124e0584035826281f7071c3ca8011076605a42b182a71efa0e340f0809b039a0cac06f82fb0ace0ba207bc01d260500fe18e801104460a9c2b1803f02d20ecc1ce83911ef900fe00e81568023071c01f8083001a0f8c00880fb00220f542448137002200fc07b85bb074644cc2a1858b00f6161420e902b05d903ee1ea848923a604da07bc36d0ada0e7201fc01107ee021401f4011a6ae4c041c580f701f60e9405a800d078603341f180b100f60b843ca873d0762007482c81530f121e9449189290022209c11780f481f70e9404d8321059a0aec2ca8efb10fe2a5207bc79507621cf41ef817126020e3485385110db61b1422783432176427445886390355037606382b105ad032e00e80c902150306041902901362a9c060859d05ba08a2060c0831fd22ac200dc2ad1d26006c0bd8f8081730a3c85940b79d22061c79b40af850203d400983230125029e00e810a8147018434040898e1a050c13c4037806e0224051403381e200ca052cf8b02f63a7203bc72f0521015e2ce809f014a020436d805704f6007408e86a5014e01dc39e80af1936318c667825f05f2358a057c09f00ee029c08e8081014a167413d80af189a30ac63092dd183902be04f80a70102029408e8bf31796302c1b78bba814f492c2ce922b003a09440ac8021035209ac02e838e813f027c5f340a5813e3d8c5f3409f81021b6c02b859d003a100404f80d7204a042c3f28ecb02a211ac437409f8802020436d80571f721f940e5813681030204604883d17cd023e07c8f0881030734040408d92aa0ac419180a48103252458b405780ae3fa481085b701022fb404681cd027a026a046d02101023fa45f685b7003a035c2e18ee5021606a40e68b9081033fa42db859d04f6007404080d70b860784772810b024606a45f3808d039a2cb2046c685056e07340cb8b508103020403b859d04f61b3481086a50b3a09ec42f801d12861cf484182b7175502067f48be680ef0174039c01d04d5015e3668c08803b0074039808100ae2f9a039c24f028216cc2b2405d8b3a238a00ec057003a050404780810496052c3668fb91e1e1c045f6805d17ca0af4658927d095d01760a085b503a2244c07d885880af0734047401d811e153c0408141055e052c02b81cd003a0df41e2805d00e64594810901f017234a409183f112421e1405b8935126e19e4429882f22da08f40cc828f1299017600e82af011e015c0e68141010201cc81291652042407c05c812317de0df40e6814b0a9e1e2c1f8892102ce1e140538935126e24ec395865b10a60494420882f106e08f410e821f0332220c02e81e480e7007404781cd01022fb415e8be4803b020400e808f039a2f1202bc01d011e02041258553011e0df40e685af0282153c040824b00ae31248108c4b0e960fc47eb87311881015e04780810496073415e8c40803b00740a0891301720744091859d11c6078404780810496052c0e6805717da01cc03b872d015e165499140778102092c6828c411a2e344c1e48fed1256215c7aa883f191501ce1f884a1011a310202bc08f039a015c3a5808f029616bc0409431126e45b47918be480af023c0a081d1039a408404081e11a1a015c0a585af122603fc07d859d11c60f542a7851100e60c5c8ef824b028207843c681d1027616747f985f70cda04c2039cd170b2613ac09187270e6e451445c88c50a3a11141e08474803b050448980ff0b3a238c0f0808f0102092c33c81cd003a01dc8108057129e1c9c03980c1189501ce0a5854f07e203cc04f81910cb21ba40398e7c81831a1c686408f811e092c0a084890b8640941d680c101ba096c14687ad04e9030624181410b6a51443838701238603ec26b40ad9a3634a4689854701e5029e5f5868717c5027e3a5892109621e02047c09b013e023a052c5851a59027e2b08140811f492c0a0408d879212bc065408b838a0fd41b340778102092c036cbed0182311c34281ff17ed0196032827880d70bb4006406987f203c407b86c92282082c0a6867e80cb0eac35282b5210d018e35283ab210d017e39786d2808f1cb43978b4e807f1f5c1294035813e0a1a016c02d06822cd2016c02d173e00d45bb83e3055600fc5ce8a9b02521bcc5ac403f953600b45cf8b8b0b2a00d45bb83e3055600fc5a382b10b0204a45ac403f8556) (q (ReplayFast.packedGroup 6 0x24c211828700ea020c2dd875f02c614dc075857c804f003401b8033004d00de050808280670044041801d05720142013c01101060f6c00e8299053e018c1e68353210d00360068037004e024c0418f6306da196400882790532004c14080530d06165c0198389013601ec1dd828a80670a640098659002209e4041801d019a4eb439780771d52420c0c9842306aa0a1a013c0370022020c00e829900aa00cc0328083003a009a019c00d008e186404183d901aa00f40194047810600741ec80d5040e00f605481bc806f020c00e81d90dae003401b836d0cb2004413c8083007a01ac02f8047064e204c04040478532004c008827901061a0c03080470501017e00882990fc500de1b68659002209e4041801d053219e430c8037007a01ac193805f23ae02044a0866f203101ae041801d0b0500de30c8083006e039435640378022020c00e829907fe1eb414b400d801a020c00e8037233e042a01bc00d0c320044041801d053200cc01386a48067004414c808323ae0894187400d8022020c00e8299001a004c030803700d603d4019803d07ee01e420983cb019a4eb44b340338b620a64009801104f2020c00e83c903b6024c0198ff880f3020c00e841b0532004c008827900f21f8c07a83f708260f2c0668373042e02c4055c0210125018614c8013002209e404186830d0a0a0419a80f4806f020c006801107b6026401b839d02ba0f8201bc083003a42e482e8e991fce40f40a38061006d0266008808307b60a6400980cd03664eb440c400d8106007400681cf01060074948810a801b0044041801d0532003404c841b0fc60fdc20983cb04050266006801105320eac041801d07b60f34843400d802209e4041801d053201e41ed8281001a004c341840280f30044041801d053250f416c406b8106007406a81ac80c7004414c938680a7004414c843b2635011e00e810b01b24a4201fc01d021100961fb841e8023020c008803f00a6020c7b18063064a018c023803f038e014c01e806b004a05240418f4d1d7224ec41b888301c60ce41444063808e00fc0e38053007a01ac01285b10f5100960418f63003a0cb4031859727b2035419d9455004a0c6a035c03f0162248c8908eb90079011e01f805301063d8c04d803f00a601ac1aa80831ec6071c04c89232242011a035c3550106007430b4047807e014c01e80831ec6007490481f5018500fe041801d00d6097401f806b0106008404983f300f200747b188fb0052026c1b680ab1246448441883ed053200f402385b102e902ae0e3809981560992035c06b001901e6041801100f20236081808280f30d54041801d053201e415181f70136023412282c1078e09ec06a85770aea5154085830b0092496415e82fd05ea02563a183a8811b0d5404180790042024c1f6809901060a8c04681f7012600742d8827b01aa15dc2ba94550216048c024925905321cf404d80830da602542138563058e0c1c19f8ed921b612740ef409589ea113c2a180948133020c151809b011a07dc14c8093003a16c436982f704f603542ba945502160c4c02492590aaa113c04acfd70e86083a046c299076101e61aa806b05320e7417787e700d60a645f682c307b2020c06a872f0db609ec0de80df0e7a162c091855503be3b84876834b00ed01ae01f803d08021ebc035840d0106014c0ae817105321f9c36d83b10e7a3ab403c90ec80d701ac0e681c7078603b4041406b88021ebc0e383c305321f9c02983e501061b6c00e806b20d6023404a839d080a221c890851101060074227834320c222c48f091e30c7218f43d940958106057c1c283a0811b100414c87e7010600740c1406b8802020c2ab808d044601aa046c1cd050d0206041801d05321fa41e683d901aa446c02f82212179014e0298147050d018e14e8f4d0659014e03182990106088c00e805280c7018c14c87e70106088c00e831507c2020482e838b014204e40468135019502361f08299015e071c195824d05ce4edc14a406385321f9c0418223003a030c3b2909100c60206041831500d501e61a18a3d0121018e0618083003a0a643f387652122088c1e64053837e018a026c01d009a014a03ac0cd054e01ec92c812b1e61018e3f483cd00c50156a26805507b600443f3405380a6042a038c15f24b101a604284188087010c11a405f81aa0f64096812f022606f2023c0cd002600f402f82848047156c2b0809b008e008c36d8080808f158404d8fb70ab6011c2b080750135011e0168a91006a2aa41a09431126a249402381111531011e5ba9365164d008e7db85610a2200742a181e1204a3d8c06b85c300e2042c0919267072611ac93a867900d201e40118b6d17121a6402380f2804712845f6802316ad01e6214873d039a052c4768f8480d300b403481cd1a2d01a603c8069077a122203cc01103c2091488782c080d321bc23e81510fc20454118403f802202d49ab8a950023004400e9357038e1e5401f808d00d204041fd80990b7a249c176839701760ebc7fb9133012a4e5c261857700f2048205dc563054e0e448284069838e1e5400e86c5018a1c3445580bb0b7a4c5c01f808d26ae00441ea8637076a0d740349391062a03441c84069838e00fc046809926ae0a9400e801102ba01a42b182a701da0bb4838872d088103160e38795007e) (ReplayFast.packedGroup 6 0x432445a8eda81eb0074873908321aa44041ad8f1481db022439e805f003e029c076819f01e900ee00e8109014e00ec032804f24b2015c052814b1b9a3dc400886e709923e7207ac18702f63d1c7cf80f3809e4962076c0890e7a3aa40c68045003a04247458e9d0dde1b9c7528ea701e2498a056c17b1edd0146393805f00c61cf404d80891ea2033c02881cd015901b60e6806c813f09c48df82568003027c000405780ae000202ec05d0001008e011800081cb10d40004005800a0002071c43300010386218800081bf246c00040dd844e000206dc395000103663b3800081ab0a3400040d1868e0002066c565000101fe03f80008197082400040c782a20002062c8970001030e0708000817f108400040bd8e8a000205dc375000102d622d800081633fa400040af92920002055cee5000102a62918000814320f4000409984fa0002049c87d000102461a68000811b408400040899fe20002041c87b00010206549800080f7066c00040799f6e000203bce67000101d6483800080e723e40004071921e0002037c5d7000101ae8e7800080cf49dc00040658b920002031c55b000101862da800080bf1584000405b8fb6000202ac7d50001014e2db800080a31f4400040498fc20002023c7df000101163ec80008083174c000403f8b9e000201ec5cd000100ee2e58000806f167400040338b360002015c599000100a6215839307a5009e30882108027004c000401f8002026c009c599003a035c08591930026493a00ad24f0001004e0008599003a118446c80f90075004607e8588801f368c000400d8e7a05a490883eb1f09002e940800080133ee40004007a4960002001c7050003000400380030022009a003c147000d000600483fb0006000400381710106007414c80d50016008447d945503a6007c35f83b5001a1d7c4c788e703d201c4024810a801b0a6400183b1000e05c49338563084e3e541ee828480170024001800702e2004414c808307b6002c39e83b10ac6109c87d40098006001c0b88011053200241c683d68013000404183f705b2000c0038171071d000e00180830002035400e82828007020c00080d50432000405e80828003004414c8083000219e412d83aa8003000400882790106007414c80090fc6000c3529087220a1bbc87540038006020c078801d020e035c04140098006020c0008011003a0a6436b844b0d4a0222001c00901ea000400882790106007414c8f6307561a94006908720ee1f8c1fb88fb012602243dd80030eda420c39e831f00f60a0400994550b262472006c01104f20acc0494009802209e4041801d05320ad41ed80650106035c2d0801d0002004483f82790532096c8c9906b24be1b8c8464007850e020c0df808304460a6400886a50756001c041801d005600441e6800781063d8c04d83cf002a004400e8299000e454c09f83f704720d82003c2990022020c7b1809b06aa1a941d584010e7a0ec40ea881f101202840488ea88003004414c80010fc6020c003864900120bfc41f92fe8013001c32480090106008403982128003001c3248011263607c40048083003a260c00880070c92198c30e8603263607c4041801d05320034000908720be0eac022848d23ca078c835400d800e19240068009002207c48d5931b001e09e40418423005207741e5843f05fd00a604180ab071d003e00882790106007421e81f720ba42e437690a88013003400386490022020c00e800900520dac007866307b6417409783cc8053002400680070c920044041801d073a198c1ed905d0bba0f32004c00900520bcc008800709e6015414c800d053e1924041801d03e2198c98d861d006644741e64033802209e4041801d0532423c000908720be04b43418685053607ba004c0070c92199400884f300aa0a64006829f04f2020c00e82131d620024425805b20c2423c7ba909103e2198c98d863d0e2e14640008603210e11340eb867b008100a61c9800d81060034014802100660e14111801101060f6c00e8299079a060a019c00d01060574041800d0052008404c4029801a020c00e8029001f004404183db000e07c4324801d263600240309086801b001c2a69289007e020a003c00d001e21cc0468006801f003c003402780be0142007c0110106007414c83d901aa446c1374007804e003401b81850022020c00e829900c6119c2368097000e05a48c6918b001e0004019803d0fc60fdc2dd93190c36011c1c788fa808f0f2c197400f804e003401b800702d214440078011028a11bc2338063030a09e414c8423008e1f8c2dd85370e860a640098287016201ec1f48362808f018482690d90c8201bc05f92c90899001e006846f00c6009c01b8047000e00441e68f630105001e00882990756026c02980071f21014e04d855500f5011e006801108de11b42338063004e00dc041801d0532011c1d5809b20de05fc7b840478066020c00e899312e214e41d98035084e3db201ec083003a417c81b908720d6019c83040338022020c00e83db073a0e4482e4027801a00dc0088083003a0a64013806308ce11b4237803307b60f348439449075500ce00882790106007414c8021046e024c211828700660a1429e875f031d00ce0a5854f1ed9009e0418011004e0f6c01082990fc6003401b8279003a0774233809d08de))) (q (ReplayFast.packedGroup 6 0x238c10984290726000c008819f20b2429c74b81eb207500962bf86950d1e009a011c061000a00741358041007e003637c802c8017004c030801d04d601342218623006e00b401f4005801a002c0468004801b018c065844f0176039407180c50186008c75d80e101e202740b192be8017002400e800d021203c40158061017e004c135805d0fca236c005816d24d602bc04d801d230e00a4012400d80561f940198061017e02bc009809b003a09ac237802511c6011426c84290726052c006402d80ba002a015c047000b004c00e826b00c200dc03a80cd11c60012012cc1518020b746044023804611e4239861d004a01340374025804a02a4057805905e1009623c84730c3a25b4102841701a9008e0628eba8037007408485c100e50006057809b00c6150c04380010035007e0578034802f1d2c25784a102ee0bf2006cf7f1ef61bbc7b54007998a02c466d8037015e2d5c05482dd00890016352800a8007007c00380a700c6002c8d68475099a00143fd80031f1205ec74d4005814e002c8d680051d36061c79f4005814e002c8d68475099a000e217847b00c6029c07b847504b2002c03e803701ae01d42618003024602440e0901f072610ac1d6917f01de05ca001c0031afe46f473a40038072000c3fd8005001a028c056400d82f63e6a002c17b1ecd000e1658f2f01463d12000d165000600c40028001015e10ac00e810b004a1b6c39e800d08d61194133846f0075003639e81cd0a9e23b48554005815e00c400e810b013a000c0128005013600b4011800d00fe3b7434b82a303f2169423080af01360a8c015842b162e122493783bd0476070c1f88b110e863bfc49e888b080a005c39e8233033e3b4a018c0af0062026c011801480630d94057807122ca000c55480250e7a484408c926702963e12012c0af07250036057809b004602aa002c0af000a4d5c00680bd0719003636280af000a4d5c215802500aa014c04c845500620b4c0408069001900c602a8053088e0e9c22a80db015e00149ab842b004a1c4432f8069006200360068aa8806301540198042802f015c5994005804a01dc031804b009e015496983a7075e02f43629357000a014c04c80af0722031c04680d109ae45f4231801706522344388402580aa01dc00e81e70105001602a8005003a3bba002c05500a6016c3308005015e00949ab8260804b0154029805b0cc20014057806902d2026436d8065004a0e447c08f7b006e00f4234846f1eee39ec018860f0072126c7b591e50dfe0b4c4498f83045a1a2a012c05500a6016c3308005015e0092034c0550195019602a80cb155202bc0a5807901350096042802480b701549224057964e09cc59540518b2e164c57e404f81a602f4930404b80aa1e9a022c0571551008603084d08023067c84b400b803a017c005801108de00840228089072610ac16a86eb0dda4282022c01d0e7a067c02286e90dd641a2022c01d20f61bb48704021802211ac237846500be007407b80210e26016c024873d072610ac133803b803a416484b90a7216642741a5835b011e3b4a010c0f7179e0df42a1805f00c6004404380f7003602240c6873d08d6025c005803b071e008403a83f3003a4614074804501ce0b7402b402180420fcc015833111aa4a5488a89930192024c0b5858705d6043201dc01d212e429c01d849b1fc62fdc46a804a803710ac05981cd003616542c98bed204a2fda00dcbcf016604ac0e68d1b07fa066441686fa8023017c00d800b00c6007405381090022013c0dc807501ae01441a8807501ae019400f801d0112253c04f839308560e6437491ab20a5019600f86ed013e02241a8405180a250741a8404f80be006c00f80690015004602f801b003e002c034801d0212029c02f801b003e002c031804f037250b401b805701ae0044028941d031a052c7404011803a019437686df1ae63a3c0088e8c80cb00747438d7b0dc23a8474f801180ca132400840698122407c03a85c300d9006e02f801d0db6006c034845d08d21c4c02d80490e7a08541c9842b033e427405c8fe280d303dc00e810900361b6c005806300be022c212806901be10ac0bd80b7285a3dda034c0a707260e3c044804907e601a40dc81870e7a067c7a0408b803a0424045809f872610ac04f942d02f63dea04fc18703223ce200dc05f003a006c045c04901be0a841c7403b8936027a00dc0f7003a0424031805f003600eca1680570856052c73d403b8116006c01d408b80b63d4201dc0f70e7a099c1c381891cf1006e02f83928017017c045800b003e007407980a6801700dc00580fb01ea017c08c808b014e130c08d81b9003a042403a80370076019407687e50f1e162400d838d07f6210c33a80f11035006e02f80fb0116029c00e810900ca0464261811b006e03d401d80ed0fca1e3c2c484c901ee018ca1680a5003605f437380ce81eb017c045800900920e4c07a40fb81ee0244045805f07260ab201dd01f00be022c05380f700c63d4406b894f00b600ec02840f39d1605ec1f380f31ee103de02f801e81eb10ac00dc05f003a029c084801b003d022e02f801d08ca11bc23580f50112236c1c9842b1d66428c84d909520aa42bc7f086ef06b6027c78380f9011503d6237846b01ee119439e819f01e903de39e80f9033e007487390832202) (q (ReplayFast.packedGroup 3 0x2c4002400f8a8601aa001c01500be000c0008aa301b2018400080b501ba007c554800f2236000454e8001155e2a9c1e48016801f0004558400d801e060403d400b81420016057800300022a8a001c001039a2a0a000c03700c2001400e826b008200fc000870300590006030803f00060074135800100320274261810a8007018400e80eb09164ab40844001800a0184020803f003a09ac000800d00350006001800b01f20014030803f0082012436d8013003a09ac02e80008017002c00e8109098e11d2001c01d04d600bc00280610082012401f800b00ce02bc009809b1e56008c00d80210e1a119422880252556) (ReplayFast.packedGroup 2 0x200dc0074001801600040018aa5155a001c34180050012011c02880af013600443d780370122030409192110f2e24a43fe806b00c62aa4204815a800f000403080050012011c00180af0136004457e8091079e030400680072422045c08d837d07e216c416e8fd7012a2aa2008c0011562)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37901 : (runProg 6 (evenMask 217) (s37901,get4 s37901 0) p37901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6679 := (m.poolC false [53, 57] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h20 h60 h64 h78 h79 h80 h84 h100 h103 h104 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s37901 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,Z7534,(R u1 Z3 1)⟩,⟨Z936,Z4427,Z936,Z936⟩,⟨Z1606,(R (R (R Z5399 u20 20) u84 84) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2521 113),Z6480,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3595,Z7678,(R u65 Z129 65)⟩,⟨Z1172,Z4731,Z1172,Z1172⟩,⟨(R u45 Z1880 45),Z5520,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2744,Z6776,Z2744,Z2744⟩⟩,⟨⟨(R Z400 u80 80),Z3821,Z7834,(R Z400 u80 80)⟩,⟨Z1322,(R Z4889 u8 8),Z1322,Z1322⟩,⟨Z2154,Z5701,Z2154,Z2154⟩,⟨Z2875,Z7116,Z2875,Z2875⟩⟩,⟨⟨Z573,(R (R Z4058 u20 20) u84 84),Z573,Z573⟩,⟨(R Z1434 u20 20),Z5028,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2320 109),Z6012,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7348,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3405,Z7550,(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),(R Z4487 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5427,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2553 113),Z6548,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3647,(R Z7706 u104 104),(R u100 Z185 100)⟩,⟨Z1193,(R (R (R Z4787 u8 8) u20 20) u84 84),Z1193,Z1193⟩,⟨Z1943,Z5589,Z1943,Z1943⟩,⟨Z2782,(R (R Z6862 u64 64) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R Z455 u77 77),Z3868,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1350,Z4952,Z1350,Z1350⟩,⟨Z2214,Z5743,Z2214,Z2214⟩,⟨(R u113 Z2933 113),Z7203,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z599,Z4100,Z599,Z599⟩,⟨(R u29 Z1477 29),(R (R Z5313 u20 20) u84 84),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6096,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3195,Z7390,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,(R (R Z7611 u64 64) u104 104),(R u1 Z43 1)⟩,⟨Z1120,Z4548,Z1120,Z1120⟩,⟨(R u100 Z1751 100),(R Z5457 u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2591 49),(R Z6616 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3713,(R Z7731 u64 64),(R (R Z269 u8 8) u14 14)⟩,⟨Z1230,(R Z4817 u8 8),Z1230,Z1230⟩,⟨(R Z1974 u104 104),(R Z5633 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2818,Z6952,Z2818,Z2818⟩⟩,⟨⟨(R u78 Z502 78),(R Z3974 u8 8),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1382,Z4973,Z1382,Z1382⟩,⟨Z2241,Z5813,Z2241,Z2241⟩,⟨(R (R Z2998 u106 106) u124 124),Z7254,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4278 u20 20) u84 84),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z5338 u20 20) u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u16 Z2442 16),Z6224,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3245,Z7501,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,(R Z7659 u64 64),(R u1 Z91 1)⟩,⟨Z1142,(R Z4659 u106 106),Z1142,Z1142⟩,⟨(R u100 Z1848 100),Z5497,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2666 100),Z6679,(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z296,Z3760,(R Z7805 u104 104),Z296⟩,⟨(R u29 Z1255 29),(R Z4847 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u39 39),Z5658,(R (R (R Z2052 u8 8) u36 36) u39 39),(R (R (R Z2052 u8 8) u36 36) u39 39)⟩,⟨Z2844,(R Z7035 u64 64),Z2844,Z2844⟩⟩,⟨⟨Z554,(R Z4008 u8 8),Z554,Z554⟩,⟨Z1407,Z4996,Z1407,Z1407⟩,⟨(R u100 Z2286 100),Z5859,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3046 u124 124),Z7317,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4320,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5361 u20 20) u84 84),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),Z6416,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3310,Z7517,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3353,(R Z7538 u64 64),(R u1 Z7 1)⟩,⟨Z962,(R Z4444 u106 106),Z962,Z962⟩,⟨Z1639,(R (R Z5404 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u49 Z2525 49),Z6500,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),Z3615,Z7682,(R (R Z162 u8 8) u20 20)⟩,⟨Z1178,(R Z4738 u8 8),Z1178,Z1178⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5533,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2754,Z6823,Z2754,Z2754⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3829,Z7846,(R (R Z404 u80 80) u104 104)⟩,⟨Z1330,(R (R Z4937 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2159,Z5720,Z2159,Z2159⟩,⟨Z2884,Z7125,Z2884,Z2884⟩⟩,⟨⟨(R u16 Z577 16),Z4071,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1451,(R Z5040 u106 106),Z1451,Z1451⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6036,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7356,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3425,Z7554,(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z4506,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5436 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2557 113),Z6564,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3672,(R (R Z7711 u64 64) u104 104),(R u1 Z206 1)⟩,⟨Z1198,(R (R (R Z4793 u8 8) u20 20) u84 84),Z1198,Z1198⟩,⟨Z1948,Z5596,Z1948,Z1948⟩,⟨Z2786,Z6875,Z2786,Z2786⟩⟩,⟨⟨Z469,Z3876,Z469,Z469⟩,⟨Z1355,Z4957,Z1355,Z1355⟩,⟨Z2223,Z5749,Z2223,Z2223⟩,⟨(R u60 Z2947 60),(R Z7207 u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z606,Z4115,Z606,Z606⟩,⟨(R u93 Z1485 93),(R (R (R Z5320 u20 20) u84 84) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z6136,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3207,Z7489,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,Z7624,(R u65 Z63 65)⟩,⟨Z1125,(R Z4595 u106 106),Z1125,Z1125⟩,⟨(R (R Z1787 u36 36) u39 39),Z5462,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2605 113),Z6632,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z277,Z3719,Z7760,Z277⟩,⟨Z1237,(R Z4825 u8 8),Z1237,Z1237⟩,⟨(R u103 Z2019 103),Z5638,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2823 103),Z6957,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z3987 u8 8) u20 20) u84 84),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1389,Z4979,Z1389,Z1389⟩,⟨Z2246,(R Z5841 u106 106),Z2246,Z2246⟩,⟨(R u60 Z3003 60),Z7285,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4290 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u29 Z1509 29),(R (R (R Z5345 u20 20) u84 84) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2467,Z6255,Z2467,Z2467⟩,⟨Z3260,Z7505,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3564,(R Z7664 u104 104),(R u1 Z101 1)⟩,⟨Z1146,(R Z4672 u106 106),Z1146,Z1146⟩,⟨(R u100 Z1858 100),Z5502,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2705,Z6692,Z2705,Z2705⟩⟩,⟨⟨Z329,Z3765,(R Z7810 u104 104),Z329⟩,⟨(R u93 Z1287 93),(R Z4854 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,Z5674,Z2083,Z2083⟩,⟨Z2852,Z7083,Z2852,Z2852⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4023 u8 8) u106 106),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1411,Z5001,Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z5868,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3050 u124 124),Z7330,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z904 u20 20),Z4336,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5368 u20 20) u84 84),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2508 113),Z6432,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3314,Z7522,Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3370,(R Z7542 u104 104),(R u1 Z16 1)⟩,⟨(R Z984 u84 84),Z4451,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1650,(R (R Z5411 u20 20) u84 84),Z1650,Z1650⟩,⟨(R u49 Z2529 49),Z6516,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z3633,(R Z7687 u64 64),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z1182,(R (R Z4744 u8 8) u106 106),Z1182,Z1182⟩,⟨Z1927,Z5540,Z1927,Z1927⟩,⟨Z2769,Z6829,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z420 1),Z3835,(R Z7852 u64 64),(R u1 Z420 1)⟩,⟨Z1337,(R (R Z4941 u20 20) u84 84),Z1337,Z1337⟩,⟨Z2189,(R Z5733 u106 106),Z2189,Z2189⟩,⟨(R Z2891 u104 104),Z7156,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R u16 Z582 16),Z4078,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1464 u84 84) u124 124),Z5045,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u45 Z2332 45),Z6064,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7378,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z7564,Z35⟩,⟨Z1101,Z4520,Z1101,Z1101⟩,⟨Z1729,Z5441,Z1729,Z1729⟩,⟨(R u49 Z2577 49),Z6584,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3689,Z7719,(R u65 Z226 65)⟩,⟨Z1203,(R (R (R Z4798 u8 8) u20 20) u84 84),Z1203,Z1203⟩,⟨Z1957,Z5607,Z1957,Z1957⟩,⟨Z2805,Z6903,Z2805,Z2805⟩⟩,⟨⟨(R Z481 u14 14),Z3880,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1359,Z4962,Z1359,Z1359⟩,⟨Z2231,(R Z5798 u106 106),Z2231,Z2231⟩,⟨(R u60 Z2962 60),Z7231,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4254 u20 20) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1490 93),(R (R Z5325 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6188,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R Z3232 u64 64),(R Z7493 u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3527,Z7636,(R u65 Z67 65)⟩,⟨Z1132,Z4608,Z1132,Z1132⟩,⟨(R u103 (R u100 Z1797 100) 103),Z5477,(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u113 Z2615 113),Z6648,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z285,Z3733,(R (R Z7775 u64 64) u104 104),Z285⟩,⟨Z1247,(R (R Z4831 u8 8) u106 106),Z1247,Z1247⟩,⟨(R (R u103 Z2024 103) u104 104),Z5643,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2830 103),Z6987,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u15 Z530 15),(R Z3996 u8 8),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1393,Z4985,Z1393,Z1393⟩,⟨(R u60 Z2254 60),(R Z5846 u106 106),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3009 60),Z7309,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R (R Z4298 u20 20) u84 84),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1530 93),(R (R Z5350 u20 20) u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2484 u80 80),(R Z6371 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3293,Z7509,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,Z7670,(R u65 Z115 65)⟩,⟨Z1154,Z4692,Z1154,Z1154⟩,⟨(R (R u100 Z1865 100) u104 104),Z5509,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2719 113),(R Z6712 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3794,Z7820,(R u103 Z336 103)⟩,⟨Z1304,(R (R Z4869 u8 8) u106 106),Z1304,Z1304⟩,⟨(R u109 Z2122 109),(R Z5688 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2861 u64 64),(R Z7087 u104 104),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z565,(R Z4031 u8 8),Z565,Z565⟩,⟨Z1416,Z5007,Z1416,Z1416⟩,⟨(R u45 Z2307 45),Z5980,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u60 Z3056 60),Z7338,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z926,Z4350,Z926,Z926⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R (R Z5383 u20 20) u84 84) u106 106),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2512 113),(R Z6448 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,Z7526,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,Z7546,(R u65 Z21 65)⟩,⟨Z1042,Z4464,Z1042,Z1042⟩,⟨(R Z1656 u80 80),Z5420,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2549 113),Z6535,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u100 Z176 100),Z3641,Z7698,(R u100 Z176 100)⟩,⟨Z1187,(R Z4749 u8 8),Z1187,Z1187⟩,⟨Z1935,Z5572,Z1935,Z1935⟩,⟨Z2775,(R Z6838 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z440 65),Z3860,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1346,(R (R Z4947 u20 20) u84 84),Z1346,Z1346⟩,⟨Z2209,Z5738,Z2209,Z2209⟩,⟨Z2916,(R Z7166 u64 64),Z2916,Z2916⟩⟩,⟨⟨Z589,Z4088,Z589,Z589⟩,⟨(R u29 Z1470 29),Z5050,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2357 109),Z6080,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3180 u64 64),(R Z7382 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3470,Z7583,(R u1 Z39 1)⟩,⟨Z1114,Z4532,Z1114,Z1114⟩,⟨(R Z1735 u36 36),Z5449,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2587 49),(R Z6600 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z247,Z3707,(R Z7726 u64 64),Z247⟩,⟨(R (R Z1224 u8 8) u20 20),(R Z4809 u8 8),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1969,Z5621,Z1969,Z1969⟩,⟨(R Z2812 u39 39),Z6948,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z488,Z3884,Z488,Z488⟩,⟨Z1370,Z4967,Z1370,Z1370⟩,⟨Z2237,Z5806,Z2237,Z2237⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7240 u104 104),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4266 u20 20) u84 84),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1497 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6204 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3237,Z7497,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3533,Z7640,(R u65 Z71 65)⟩,⟨Z1136,(R Z4652 u106 106),Z1136,Z1136⟩,⟨(R u103 Z1809 103),(R Z5490 u106 106),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2628,Z6660,Z2628,Z2628⟩⟩,⟨⟨Z289,Z3739,(R Z7790 u64 64),Z289⟩,⟨Z1251,(R Z4838 u8 8),Z1251,Z1251⟩,⟨(R (R u103 Z2028 103) u104 104),Z5649,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2835,Z7019,Z2835,Z2835⟩⟩,⟨⟨Z542,(R Z4002 u8 8),Z542,Z542⟩,⟨Z1400,Z4990,Z1400,Z1400⟩,⟨(R Z2264 u36 36),Z5853,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3038,Z7313,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4310 u20 20) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R (R Z5356 u20 20) u84 84) u106 106),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2490 49),(R Z6400 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3300,Z7513,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3585,Z7674,(R u65 Z125 65)⟩,⟨Z1160,Z4707,Z1160,Z1160⟩,⟨(R (R u100 Z1869 100) u104 104),Z5515,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2734,Z6761,Z2734,Z2734⟩⟩,⟨⟨Z380,Z3801,Z7830,Z380⟩,⟨Z1315,(R Z4875 u8 8),Z1315,Z1315⟩,⟨Z2145,Z5693,Z2145,Z2145⟩,⟨Z2868,Z7091,Z2868,Z2868⟩⟩,⟨⟨Z569,(R Z4044 u8 8),Z569,Z569⟩,⟨Z1425,(R Z5022 u106 106),Z1425,Z1425⟩,⟨(R u109 Z2315 109),Z5996,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3066 60),Z7344,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z931 u84 84),Z4364,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z5388 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R Z6464 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3327,(R Z7530 u64 64),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3341,Z7535,(R u1 Z4 1)⟩,⟨(R Z957 u20 20),Z4428,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u16 Z1623 16),(R (R (R Z5401 u20 20) u84 84) u106 106),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2522,Z6484,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z130 65),Z3596,Z7679,(R u65 Z130 65)⟩,⟨Z1174,(R (R (R Z4735 u8 8) u20 20) u84 84),Z1174,Z1174⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5526,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2748,Z6794,Z2748,Z2748⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3823,Z7835,(R (R Z401 u80 80) u104 104)⟩,⟨Z1323,(R Z4899 u8 8),Z1323,Z1323⟩,⟨Z2156,Z5707,Z2156,Z2156⟩,⟨Z2877,Z7121,Z2877,Z2877⟩⟩,⟨⟨Z574,(R (R Z4060 u20 20) u84 84),Z574,Z574⟩,⟨Z1440,(R Z5036 u106 106),Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z6016,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7349,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,(R Z7551 u64 64),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),Z4492,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5431,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2554 113),Z6552,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3649,(R Z7707 u104 104),(R Z188 u84 84)⟩,⟨Z1195,(R (R (R Z4788 u8 8) u20 20) u84 84),Z1195,Z1195⟩,⟨Z1945,(R Z5591 u106 106),Z1945,Z1945⟩,⟨Z2783,(R Z6868 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z459,Z3873,Z459,Z459⟩,⟨Z1352,Z4953,Z1352,Z1352⟩,⟨Z2217,Z5745,Z2217,Z2217⟩,⟨(R u113 Z2934 113),Z7204,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z600,Z4103,Z600,Z600⟩,⟨(R u29 Z1479 29),(R (R Z5314 u20 20) u84 84),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6116,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3196,(R Z7391 u64 64),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,Z7613,(R u1 Z44 1)⟩,⟨Z1121,Z4551,Z1121,Z1121⟩,⟨(R Z1763 u106 106),Z5458,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2602 113),(R Z6620 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3715,(R Z7742 u104 104),(R Z270 u8 8)⟩,⟨Z1231,(R (R Z4819 u8 8) u106 106),Z1231,Z1231⟩,⟨Z1975,(R Z5634 u106 106),Z1975,Z1975⟩,⟨(R u103 Z2819 103),Z6953,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z509 u106 106),(R Z3975 u8 8),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1383,Z4975,Z1383,Z1383⟩,⟨Z2242,Z5816,Z2242,Z2242⟩,⟨Z2999,Z7275,Z2999,Z2999⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4280 u20 20) u84 84),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5339 u20 20) u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u16 Z2444 16),Z6228,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3246,Z7502,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3550,(R Z7661 u104 104),(R u1 Z92 1)⟩,⟨Z1143,(R Z4667 u106 106),Z1143,Z1143⟩,⟨(R u100 Z1852 100),Z5498,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6680,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z300,Z3761,(R (R Z7807 u64 64) u104 104),Z300⟩,⟨(R u29 Z1260 29),(R Z4848 u8 8),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),Z5661,(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,⟨Z2846,Z7039,Z2846,Z2846⟩⟩,⟨⟨Z558,(R Z4014 u8 8),Z558,Z558⟩,⟨Z1408,Z4997,Z1408,Z1408⟩,⟨(R (R Z2291 u106 106) u124 124),Z5862,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3047 u124 124),Z7318,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z883,Z4323,Z883,Z883⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5364 u20 20) u84 84),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2505 49),(R Z6420 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3311 u124 124),Z7519,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3355,(R Z7539 u104 104),(R u1 Z10 1)⟩,⟨Z979,Z4447,Z979,Z979⟩,⟨Z1641,(R (R Z5406 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u49 Z2526 49),(R Z6504 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3619,Z7683,(R (R Z163 u8 8) u36 36)⟩,⟨Z1179,(R Z4739 u8 8),Z1179,Z1179⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5535 u106 106),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2757,Z6824,Z2757,Z2757⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3830,(R Z7847 u64 64),(R (R Z405 u80 80) u104 104)⟩,⟨Z1332,(R (R Z4938 u20 20) u84 84),Z1332,Z1332⟩,⟨Z2160,Z5723,Z2160,Z2160⟩,⟨(R Z2887 u104 104),Z7126,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u16 Z578 16),Z4072,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5041 u106 106),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2329,Z6052,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7372 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3427,Z7555,(R u65 Z31 65)⟩,⟨Z1091,Z4507,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5437,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2558 113),(R Z6568 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3674,Z7715,(R u1 Z207 1)⟩,⟨Z1199,(R (R (R Z4794 u8 8) u20 20) u84 84),Z1199,Z1199⟩,⟨Z1949,(R Z5601 u106 106),Z1949,Z1949⟩,⟨Z2787,Z6876,Z2787,Z2787⟩⟩,⟨⟨Z475,Z3877,Z475,Z475⟩,⟨Z1356,(R Z4959 u106 106),Z1356,Z1356⟩,⟨Z2224,Z5752,Z2224,Z2224⟩,⟨(R u60 Z2950 60),Z7208,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z607,Z4116,Z607,Z607⟩,⟨(R u93 Z1486 93),(R (R Z5321 u20 20) u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6144,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3208,Z7490,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,Z7625,(R u65 Z64 65)⟩,⟨Z1127,(R Z4596 u106 106),Z1127,Z1127⟩,⟨(R (R Z1788 u36 36) u39 39),Z5463,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u113 Z2612 113),Z6636,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3722,Z7761,(R u78 Z281 78)⟩,⟨Z1241,(R Z4826 u8 8),Z1241,Z1241⟩,⟨(R u103 Z2021 103),Z5639,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2827 103),(R Z6958 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z3988 u8 8) u20 20) u84 84),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1390,Z4980,Z1390,Z1390⟩,⟨(R u60 Z2248 60),(R Z5842 u106 106),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3005 60),(R Z7286 u64 64),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R (R Z4294 u20 20) u84 84),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1527 93),(R (R Z5346 u20 20) u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,Z6260,Z2473,Z2473⟩,⟨Z3261,Z7506,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3566,(R (R Z7666 u64 64) u104 104),(R u1 Z102 1)⟩,⟨Z1147,Z4687,Z1147,Z1147⟩,⟨(R u100 Z1859 100),Z5504,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2708 113),Z6696,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3767,(R (R Z7811 u64 64) u104 104),(R u103 Z330 103)⟩,⟨(R u93 Z1292 93),(R Z4855 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),Z5675,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2853,Z7084,Z2853,Z2853⟩⟩,⟨⟨Z562,(R (R Z4024 u8 8) u106 106),Z562,Z562⟩,⟨Z1412,Z5003,Z1412,Z1412⟩,⟨(R u45 Z2302 45),Z5871,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3051,Z7332,Z3051,Z3051⟩⟩,⟨⟨(R Z906 u20 20),(R Z4343 u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1566 29),(R (R Z5369 u20 20) u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),Z6436,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3315 u124 124),(R Z7523 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R Z7543 u104 104),(R u1 Z18 1)⟩,⟨(R Z985 u84 84),Z4454,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1653 u80 80),(R (R Z5413 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),Z3635,(R Z7689 u104 104),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨Z1183,(R Z4745 u8 8),Z1183,Z1183⟩,⟨Z1928,(R Z5552 u106 106),Z1928,Z1928⟩,⟨Z2771,Z6834,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z421 1),Z3854,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1343,(R (R Z4943 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2197,(R Z5734 u106 106),Z2197,Z2197⟩,⟨(R Z2892 u104 104),(R Z7157 u64 64),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u16 Z583 16),Z4079,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R (R Z1465 u84 84) u124 124),Z5046,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u45 Z2334 45),Z6068,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7379,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,(R Z7566 u64 64),(R u1 Z36 1)⟩,⟨Z1107,(R Z4527 u106 106),Z1107,Z1107⟩,⟨Z1730,Z5442,Z1730,Z1730⟩,⟨(R u49 Z2578 49),Z6588,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,Z7720,(R u65 Z227 65)⟩,⟨Z1205,(R Z4799 u8 8),Z1205,Z1205⟩,⟨Z1960,(R Z5618 u106 106),Z1960,Z1960⟩,⟨(R Z2808 u39 39),Z6918,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z483,Z3881,Z483,Z483⟩,⟨Z1360,Z4964,Z1360,Z1360⟩,⟨Z2232,(R Z5800 u106 106),Z2232,Z2232⟩,⟨Z2965,Z7232,Z2965,Z2965⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4256 u20 20) u84 84),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5326 u20 20) u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z6192,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3233 u64 64),Z7494,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,Z7637,(R u65 Z68 65)⟩,⟨Z1133,Z4615,Z1133,Z1133⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5480,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u113 Z2616 113),(R Z6651 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z286,Z3735,(R Z7781 u64 64),Z286⟩,⟨(R Z1248 u84 84),(R Z4834 u8 8),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5645,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2831,Z6989,Z2831,Z2831⟩⟩,⟨⟨(R u15 Z531 15),(R Z3998 u8 8),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1394,Z4986,Z1394,Z1394⟩,⟨Z2255,(R Z5848 u106 106),Z2255,Z2255⟩,⟨Z3012,Z7310,Z3012,Z3012⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4300 u20 20) u84 84),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1531 93),(R (R Z5351 u20 20) u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6372 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3294,Z7510,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,Z7671,(R u65 Z116 65)⟩,⟨Z1155,Z4693,Z1155,Z1155⟩,⟨(R (R u100 Z1866 100) u104 104),Z5510,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2720 113),Z6753,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3795,Z7824,(R u103 Z342 103)⟩,⟨Z1307,(R Z4871 u8 8),Z1307,Z1307⟩,⟨(R u109 Z2128 109),(R Z5689 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2862 u64 64),Z7088,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4034 u8 8),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u60 Z1417 60),Z5008,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5984,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u60 Z3060 60),Z7341,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z927,Z4351,Z927,Z927⟩,⟨(R u93 Z1580 93),(R (R Z5384 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),Z6452,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3319,Z7527,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,Z7547,(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),Z4467,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1657 u80 80),Z5422,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2550 113),Z6536,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z178,Z3642,Z7700,Z178⟩,⟨Z1190,(R Z4750 u8 8),Z1190,Z1190⟩,⟨Z1936,Z5576,Z1936,Z1936⟩,⟨Z2776,Z6842,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1347,(R (R Z4948 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2210,Z5739,Z2210,Z2210⟩,⟨(R u113 Z2921 113),Z7174,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z593,(R Z4095 u106 106),Z593,Z593⟩,⟨(R u29 Z1472 29),Z5052,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2358 109),Z6084,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),Z7384,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3471,Z7585,(R u1 Z40 1)⟩,⟨Z1117,Z4535,Z1117,Z1117⟩,⟨(R Z1736 u36 36),Z5452,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2588 49),(R Z6604 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z257,Z3708,Z7727,Z257⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4813 u8 8),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z1971 u104 104),Z5623,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2815,Z6949,Z2815,Z2815⟩⟩,⟨⟨(R u78 Z491 78),Z3885,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1374,Z4968,Z1374,Z1374⟩,⟨Z2238,Z5807,Z2238,Z2238⟩,⟨(R Z2994 u124 124),Z7243,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4270 u20 20) u84 84),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5334 u20 20) u84 84),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2420 109),Z6208,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3242,Z7498,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z7641,Z88⟩,⟨Z1137,(R Z4654 u106 106),Z1137,Z1137⟩,⟨(R u103 Z1810 103),(R Z5493 u106 106),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u60 Z2633 60),Z6664,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u78 Z290 78),Z3756,(R Z7800 u104 104),(R u78 Z290 78)⟩,⟨(R Z1252 u84 84),(R Z4840 u8 8),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 Z2029 103),Z5652,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2840,Z7028,Z2840,Z2840⟩⟩,⟨⟨Z546,(R Z4003 u8 8),Z546,Z546⟩,⟨Z1401,Z4991,Z1401,Z1401⟩,⟨(R u100 Z2273 100),Z5855,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3042,Z7314,Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4312 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1535 93),(R (R Z5357 u20 20) u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),Z6404,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3304,(R Z7514 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,Z7675,(R u65 Z126 65)⟩,⟨Z1165,Z4714,Z1165,Z1165⟩,⟨(R (R u100 Z1870 100) u104 104),Z5516,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2736,Z6768,Z2736,Z2736⟩⟩,⟨⟨Z382,Z3813,(R Z7831 u64 64),Z382⟩,⟨Z1316,(R (R Z4885 u8 8) u106 106),Z1316,Z1316⟩,⟨Z2150,Z5694,Z2150,Z2150⟩,⟨Z2870,Z7092,Z2870,Z2870⟩⟩,⟨⟨(R u16 Z570 16),(R Z4046 u8 8),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u60 Z1426 60),Z5023,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),(R Z6000 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3067 60),(R Z7345 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z932 u84 84),Z4367,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1592 93),(R (R Z5389 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2517 113),Z6468,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,(R Z7531 u104 104),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,Z7536,(R u1 Z5 1)⟩,⟨(R Z959 u20 20),Z4436,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1628 u64 64),(R (R (R Z5402 u20 20) u84 84) u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2523 49),Z6488,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z139,Z3613,Z7680,Z139⟩,⟨Z1175,(R Z4736 u8 8),Z1175,Z1175⟩,⟨(R u109 Z1905 109),Z5527,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2749,(R Z6798 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R Z402 u104 104),Z3825,(R Z7836 u64 64),(R Z402 u104 104)⟩,⟨Z1327,(R Z4900 u8 8),Z1327,Z1327⟩,⟨Z2157,(R Z5718 u106 106),Z2157,Z2157⟩,⟨Z2879,Z7122,Z2879,Z2879⟩⟩,⟨⟨Z575,Z4064,Z575,Z575⟩,⟨Z1442,(R Z5037 u106 106),Z1442,Z1442⟩,⟨(R u109 Z2323 109),Z6020,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7350,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,Z7552,(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),Z4494,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5432,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2555 113),Z6556,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,Z3651,(R Z7708 u104 104),Z194⟩,⟨Z1196,(R (R (R Z4790 u8 8) u20 20) u84 84),Z1196,Z1196⟩,⟨Z1946,Z5592,Z1946,Z1946⟩,⟨Z2784,Z6869,Z2784,Z2784⟩⟩,⟨⟨Z462,Z3874,Z462,Z462⟩,⟨Z1353,Z4954,Z1353,Z1353⟩,⟨Z2219,Z5746,Z2219,Z2219⟩,⟨Z2942,Z7205,Z2942,Z2942⟩⟩,⟨⟨Z601,Z4107,Z601,Z601⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5315 u20 20) u84 84),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2382,Z6131,Z2382,Z2382⟩,⟨Z3197,Z7395,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,Z7615,(R u1 Z45 1)⟩,⟨Z1122,Z4552,Z1122,Z1122⟩,⟨Z1765,Z5459,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R Z6624 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3716,(R Z7743 u104 104),(R u78 Z275 78)⟩,⟨Z1235,(R Z4822 u8 8),Z1235,Z1235⟩,⟨(R Z1976 u104 104),(R Z5636 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2821 103),Z6954,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z512,(R Z3976 u8 8),Z512,Z512⟩,⟨Z1386,Z4977,Z1386,Z1386⟩,⟨Z2243,(R Z5838 u106 106),Z2243,Z2243⟩,⟨(R u60 Z3000 60),Z7279,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4286 u20 20) u84 84) u106 106),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u29 Z1505 29),(R (R Z5341 u20 20) u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u16 Z2453 16),(R Z6232 u64 64),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3258,Z7503,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3551,(R Z7662 u104 104),(R u1 Z99 1)⟩,⟨Z1144,(R Z4668 u106 106),Z1144,Z1144⟩,⟨(R u100 Z1853 100),Z5499,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2681,Z6683,Z2681,Z2681⟩⟩,⟨⟨(R u15 Z314 15),Z3762,(R Z7808 u104 104),(R u15 Z314 15)⟩,⟨(R u93 Z1281 93),(R Z4850 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u39 39),Z5662,(R (R (R Z2055 u8 8) u36 36) u39 39),(R (R (R Z2055 u8 8) u36 36) u39 39)⟩,⟨Z2847,Z7054,Z2847,Z2847⟩⟩,⟨⟨(R Z559 u79 79),(R Z4016 u8 8),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1409,Z4998,Z1409,Z1409⟩,⟨(R u45 Z2297 45),Z5864,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3048 u124 124),(R Z7319 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z900,Z4327,Z900,Z900⟩,⟨(R u29 Z1557 29),(R (R (R Z5366 u20 20) u84 84) u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2506 113),Z6424,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3312 u124 124),Z7520,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R Z7540 u104 104),(R u1 Z12 1)⟩,⟨Z980,Z4448,Z980,Z980⟩,⟨Z1645,(R (R Z5408 u20 20) u84 84),Z1645,Z1645⟩,⟨(R u49 Z2527 49),Z6508,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3620,(R Z7684 u64 64),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨Z1180,(R Z4740 u8 8),Z1180,Z1180⟩,⟨Z1924,Z5536,Z1924,Z1924⟩,⟨Z2762,Z6825,Z2762,Z2762⟩⟩,⟨⟨Z406,Z3831,(R Z7848 u64 64),Z406⟩,⟨Z1335,(R (R Z4939 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2161,Z5724,Z2161,Z2161⟩,⟨(R Z2889 u104 104),Z7152,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z579,Z4075,Z579,Z579⟩,⟨(R Z1462 u124 124),Z5042,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2330 45),Z6056,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7376 u64 64) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R Z7556 u64 64),(R u65 Z32 65)⟩,⟨Z1095,Z4512,Z1095,Z1095⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5438,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2575,(R Z6572 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R Z218 u13 13),Z3675,Z7716,(R Z218 u13 13)⟩,⟨Z1200,(R (R (R Z4795 u8 8) u20 20) u84 84),Z1200,Z1200⟩,⟨Z1950,Z5603,Z1950,Z1950⟩,⟨Z2791,(R Z6882 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z479,Z3878,Z479,Z479⟩,⟨Z1357,Z4960,Z1357,Z1357⟩,⟨Z2225,(R Z5796 u106 106),Z2225,Z2225⟩,⟨(R u60 Z2958 60),Z7209,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z611,Z4119,Z611,Z611⟩,⟨(R u93 Z1488 93),(R (R Z5322 u20 20) u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),Z6152,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3209,Z7491,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,(R Z7626 u64 64),(R u65 Z65 65)⟩,⟨Z1128,Z4599,Z1128,Z1128⟩,⟨(R Z1789 u36 36),Z5475,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2613 113),Z6640,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3726,(R Z7762 u64 64),(R u78 Z282 78)⟩,⟨Z1242,(R Z4827 u8 8),Z1242,Z1242⟩,⟨(R u103 Z2022 103),Z5641,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2828,Z6982,Z2828,Z2828⟩⟩,⟨⟨Z522,(R Z3990 u8 8),Z522,Z522⟩,⟨Z1391,Z4982,Z1391,Z1391⟩,⟨Z2249,(R Z5843 u106 106),Z2249,Z2249⟩,⟨(R u60 Z3006 60),Z7307,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),(R (R Z4295 u20 20) u84 84),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1528 93),(R (R Z5347 u20 20) u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2482 u104 104),Z6276,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3263,Z7507,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3569,Z7667,(R u1 Z103 1)⟩,⟨Z1148,Z4688,Z1148,Z1148⟩,⟨(R u100 Z1860 100),Z5505,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2713 113),Z6704,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z332,Z3773,(R (R Z7816 u64 64) u104 104),Z332⟩,⟨(R u93 Z1293 93),(R Z4857 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2096 45),Z5679,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2856,Z7085,Z2856,Z2856⟩⟩,⟨⟨(R Z563 u79 79),(R Z4027 u8 8),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1413,(R Z5005 u106 106),Z1413,Z1413⟩,⟨(R u45 Z2303 45),Z5956,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3054 60),Z7336,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4344 u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5371 u20 20) u84 84),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3316 u124 124),Z7524,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3373,(R Z7544 u104 104),(R u65 Z19 65)⟩,⟨(R Z986 u84 84),Z4462,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1654,(R (R Z5414 u20 20) u84 84),Z1654,Z1654⟩,⟨(R u49 Z2531 49),Z6524,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z172,Z3637,Z7692,Z172⟩,⟨Z1184,(R Z4746 u8 8),Z1184,Z1184⟩,⟨Z1930,Z5553,Z1930,Z1930⟩,⟨Z2773,Z6835,Z2773,Z2773⟩⟩,⟨⟨(R Z429 u13 13),Z3858,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1344,(R (R (R Z4945 u20 20) u84 84) u106 106),Z1344,Z1344⟩,⟨Z2198,(R Z5736 u106 106),Z2198,Z2198⟩,⟨Z2893,Z7164,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z584 16),Z4080,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1468 29),Z5047,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2335 45),(R Z6072 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3158,Z7380,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,Z7576,(R u1 Z37 1)⟩,⟨Z1108,(R Z4528 u106 106),Z1108,Z1108⟩,⟨(R Z1733 u36 36),Z5443,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2579 49),Z6592,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,Z7724,(R u65 Z232 65)⟩,⟨Z1210,(R Z4802 u8 8),Z1210,Z1210⟩,⟨Z1967,Z5619,Z1967,Z1967⟩,⟨Z2809,Z6946,Z2809,Z2809⟩⟩,⟨⟨(R Z485 u14 14),Z3882,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1368,Z4965,Z1368,Z1368⟩,⟨Z2235,Z5802,Z2235,Z2235⟩,⟨Z2979,Z7233,Z2979,Z2979⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4258 u20 20) u84 84),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1493 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6196,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R Z3234 u64 64),Z7495,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3530,Z7638,(R u65 Z69 65)⟩,⟨Z1134,Z4616,Z1134,Z1134⟩,⟨(R u100 Z1799 100),(R Z5488 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2617 113),(R Z6652 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z287 78),Z3737,Z7788,(R u78 Z287 78)⟩,⟨(R Z1249 u84 84),(R Z4836 u8 8),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5646,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u103 Z2832 103),(R Z7010 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z536,(R Z3999 u8 8),Z536,Z536⟩,⟨Z1395,Z4987,Z1395,Z1395⟩,⟨(R u60 Z2258 60),(R Z5849 u106 106),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3015,Z7311,Z3015,Z3015⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R (R Z4306 u20 20) u84 84),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5352 u20 20) u84 84),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6380,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3298,(R Z7511 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R Z7672 u64 64),(R u65 Z117 65)⟩,⟨Z1157,Z4695,Z1157,Z1157⟩,⟨(R (R u100 Z1867 100) u104 104),Z5512,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2726 113),Z6758,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3799,Z7825,(R u103 Z345 103)⟩,⟨Z1309,(R Z4872 u8 8),Z1309,Z1309⟩,⟨(R Z2133 u106 106),(R Z5691 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2864 u64 64),Z7089,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z567,(R Z4036 u8 8),Z567,Z567⟩,⟨(R u60 Z1420 60),Z5010,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2313 109),Z5988,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3061 60),(R Z7342 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z929,Z4356,Z929,Z929⟩,⟨(R u93 Z1581 93),(R (R Z5385 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),Z6456,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,Z7528,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3385,Z7548,(R u65 Z24 65)⟩,⟨(R u29 Z1050 29),Z4468,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1658 u80 80),Z5425,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2551 113),(R Z6540 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3644,Z7702,(R u100 Z180 100)⟩,⟨Z1191,(R (R (R Z4784 u8 8) u20 20) u84 84),Z1191,Z1191⟩,⟨Z1937,Z5577,Z1937,Z1937⟩,⟨Z2778,(R Z6858 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),Z3864,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,(R (R Z4950 u20 20) u84 84),Z1348,Z1348⟩,⟨Z2211,Z5741,Z2211,Z2211⟩,⟨(R u113 Z2927 113),Z7177,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z594,(R Z4096 u106 106),Z594,Z594⟩,⟨(R u29 Z1473 29),Z5053,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6088,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3182 u64 64),Z7388,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,(R Z7587 u64 64),(R u1 Z41 1)⟩,⟨Z1118,Z4536,Z1118,Z1118⟩,⟨Z1737,Z5453,Z1737,Z1737⟩,⟨(R u49 Z2589 49),(R Z6608 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z266,Z3710,(R Z7729 u64 64),Z266⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4814 u8 8),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z1972 u104 104),Z5624,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2816 103),Z6950,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u78 Z496 78),Z3886,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1375,Z4970,Z1375,Z1375⟩,⟨Z2239,Z5809,Z2239,Z2239⟩,⟨(R (R Z2995 u106 106) u124 124),Z7245,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4272 u20 20) u84 84),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1500,(R (R Z5335 u20 20) u84 84),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6216,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3243,Z7499,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R Z7642 u64 64),(R u1 Z89 1)⟩,⟨Z1138,(R Z4655 u106 106),Z1138,Z1138⟩,⟨(R u100 Z1846 100),Z5494,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2651 u20 20) u36 36),Z6668,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩⟩,⟨⟨(R u78 Z291 78),Z3758,(R Z7803 u104 104),(R u78 Z291 78)⟩,⟨(R Z1253 u84 84),(R (R Z4842 u8 8) u106 106),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2044,Z5654,Z2044,Z2044⟩,⟨Z2841,Z7029,Z2841,Z2841⟩⟩,⟨⟨Z547,(R Z4006 u8 8),Z547,Z547⟩,⟨Z1404,Z4993,Z1404,Z1404⟩,⟨Z2275,Z5856,Z2275,Z2275⟩,⟨Z3043,Z7315,Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4316,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5358 u20 20) u84 84),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2493 49),Z6408,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3305,Z7515,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,Z7676,(R u65 Z127 65)⟩,⟨Z1167,Z4715,Z1167,Z1167⟩,⟨Z1871,Z5517,Z1871,Z1871⟩,⟨Z2737,(R Z6771 u104 104),Z2737,Z2737⟩⟩,⟨⟨Z385,Z3816,(R Z7832 u64 64),Z385⟩,⟨Z1318,(R (R Z4887 u8 8) u106 106),Z1318,Z1318⟩,⟨Z2151,Z5696,Z2151,Z2151⟩,⟨Z2871,Z7093,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z571 16),(R Z4047 u8 8),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u60 Z1429 60),Z5025,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2318 109),Z6004,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u60 Z3068 60),Z7346,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z933 u84 84),Z4368,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1594 93),(R (R (R Z5397 u20 20) u84 84) u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2518 113),Z6472,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3333,Z7532,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,Z7537,(R u1 Z6 1)⟩,⟨(R Z960 u20 20),(R Z4443 u106 106),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1637,(R (R Z5403 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u49 Z2524 49),Z6496,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z141,Z3614,(R Z7681 u64 64),Z141⟩,⟨Z1177,(R Z4737 u8 8),Z1177,Z1177⟩,⟨(R u109 Z1906 109),Z5531,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2750,(R Z6821 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3826,Z7844,(R (R Z403 u80 80) u104 104)⟩,⟨Z1329,(R Z4903 u8 8),Z1329,Z1329⟩,⟨Z2158,Z5719,Z2158,Z2158⟩,⟨Z2881,Z7123,Z2881,Z2881⟩⟩,⟨⟨(R u16 Z576 16),Z4069,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1445,(R Z5038 u106 106),Z1445,Z1445⟩,⟨(R u109 Z2325 109),Z6024,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7351,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3422,Z7553,(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),Z4498,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5434,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2556 113),Z6560,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,(R Z7709 u104 104),(R u1 Z195 1)⟩,⟨Z1197,(R (R (R (R Z4792 u8 8) u20 20) u84 84) u106 106),Z1197,Z1197⟩,⟨Z1947,Z5593,Z1947,Z1947⟩,⟨Z2785,Z6874,Z2785,Z2785⟩⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,⟨Z1354,Z4955,Z1354,Z1354⟩,⟨Z2221,Z5748,Z2221,Z2221⟩,⟨Z2946,Z7206,Z2946,Z2946⟩⟩,⟨⟨Z605,Z4108,Z605,Z605⟩,⟨(R u93 Z1484 93),(R (R Z5318 u20 20) u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z6132,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3206,(R Z7396 u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R Z7617 u64 64),(R u65 Z62 65)⟩,⟨Z1124,(R Z4593 u106 106),Z1124,Z1124⟩,⟨(R (R Z1786 u36 36) u39 39),Z5460,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u113 Z2604 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z276,Z3718,(R Z7753 u64 64),Z276⟩,⟨Z1236,(R Z4824 u8 8),Z1236,Z1236⟩,⟨(R u103 Z2016 103),(R Z5637 u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2822,Z6955,Z2822,Z2822⟩⟩,⟨⟨Z516,(R (R (R Z3986 u8 8) u20 20) u84 84),Z516,Z516⟩,⟨Z1388,Z4978,Z1388,Z1388⟩,⟨(R u60 Z2245 60),(R Z5839 u106 106),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3002 60),Z7284,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),(R (R (R Z4288 u20 20) u84 84) u106 106),(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1507 29),(R (R Z5343 u20 20) u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u64 64),Z6244,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3259,(R Z7504 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3563,(R Z7663 u104 104),(R u1 Z100 1)⟩,⟨Z1145,(R Z4671 u106 106),Z1145,Z1145⟩,⟨(R u100 Z1854 100),Z5501,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2682 49),Z6684,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3763,(R Z7809 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1286 93),(R (R Z4852 u8 8) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2056 u8 8) u36 36),(R Z5673 u106 106),(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2850,Z7082,Z2850,Z2850⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4022 u8 8) u106 106),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1410,Z5000,Z1410,Z1410⟩,⟨(R u45 Z2298 45),Z5865,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3049 u124 124),Z7326,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z901,Z4328,Z901,Z901⟩,⟨(R u29 Z1564 29),(R (R Z5367 u20 20) u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),Z6428,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3313 u124 124),(R Z7521 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R Z7541 u104 104),(R u1 Z15 1)⟩,⟨(R Z983 u84 84),Z4450,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1647,(R (R Z5410 u20 20) u84 84),Z1647,Z1647⟩,⟨(R u49 Z2528 49),Z6512,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3632,(R Z7686 u64 64),(R (R Z165 u20 20) u36 36)⟩,⟨Z1181,(R Z4742 u8 8),Z1181,Z1181⟩,⟨Z1925,Z5537,Z1925,Z1925⟩,⟨Z2764,(R Z6828 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z408 1),Z3833,(R Z7851 u64 64),(R u1 Z408 1)⟩,⟨Z1336,(R (R Z4940 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2162,(R Z5732 u106 106),Z2162,Z2162⟩,⟨(R Z2890 u104 104),Z7155,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z580,Z4076,Z580,Z580⟩,⟨(R (R Z1463 u84 84) u124 124),Z5043,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u45 Z2331 45),Z6060,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7377,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,Z7559,(R u65 Z34 65)⟩,⟨Z1096,Z4519,Z1096,Z1096⟩,⟨Z1712,Z5439,Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z6580,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3677,Z7718,(R u65 Z221 65)⟩,⟨Z1201,(R (R (R Z4797 u8 8) u20 20) u84 84),Z1201,Z1201⟩,⟨Z1956,Z5606,Z1956,Z1956⟩,⟨Z2796,Z6887,Z2796,Z2796⟩⟩,⟨⟨(R Z480 u14 14),Z3879,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1358,Z4961,Z1358,Z1358⟩,⟨Z2229,(R Z5797 u106 106),Z2229,Z2229⟩,⟨(R u60 Z2959 60),Z7221,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4120,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),(R (R Z5323 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6184,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3211,Z7492,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,(R Z7635 u104 104),(R u65 Z66 65)⟩,⟨Z1131,Z4603,Z1131,Z1131⟩,⟨(R u103 (R u100 Z1796 100) 103),Z5476,(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2614 113),Z6644,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3729,(R Z7771 u104 104),(R u78 Z284 78)⟩,⟨Z1243,(R Z4829 u8 8),Z1243,Z1243⟩,⟨(R u103 Z2023 103),Z5642,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2829 103),(R Z6984 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u15 Z529 15),(R Z3994 u8 8),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1392,(R Z4984 u106 106),Z1392,Z1392⟩,⟨(R u60 Z2252 60),(R Z5845 u106 106),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3007 60),Z7308,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),(R (R Z4296 u20 20) u84 84),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 (R u78 Z1529 78) 93),(R (R Z5348 u20 20) u84 84),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6368,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3292,Z7508,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3570,Z7668,(R u1 Z104 1)⟩,⟨Z1152,Z4691,Z1152,Z1152⟩,⟨(R u100 Z1864 100),Z5508,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2714 113),(R Z6708 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3793,(R (R Z7817 u64 64) u104 104),(R u103 Z333 103)⟩,⟨(R u93 Z1299 93),(R Z4858 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),(R Z5687 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2859,Z7086,Z2859,Z2859⟩⟩,⟨⟨(R Z564 u79 79),(R Z4030 u8 8),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1414,Z5006,Z1414,Z1414⟩,⟨(R u45 Z2306 45),Z5964,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u60 Z3055 60),Z7337,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z908,Z4347,Z908,Z908⟩,⟨(R u29 Z1568 29),(R (R Z5372 u20 20) u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),Z6444,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3317,Z7525,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R (R Z7545 u64 64) u104 104),(R u65 Z20 65)⟩,⟨Z988,Z4463,Z988,Z988⟩,⟨(R Z1655 u80 80),(R (R Z5417 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),(R Z6532 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3639,Z7694,(R u100 Z174 100)⟩,⟨Z1186,(R Z4747 u8 8),Z1186,Z1186⟩,⟨Z1931,Z5555,Z1931,Z1931⟩,⟨Z2774,Z6836,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z434 65),Z3859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1345,(R (R Z4946 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2199,(R Z5737 u106 106),Z2199,Z2199⟩,⟨(R u49 Z2895 49),Z7165,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z585,Z4087,Z585,Z585⟩,⟨(R u29 Z1469 29),Z5049,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2337 45),Z6076,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),Z7381,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3465,(R Z7577 u64 64),(R u1 Z38 1)⟩,⟨Z1111,Z4531,Z1111,Z1111⟩,⟨(R Z1734 u36 36),Z5448,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2586 49),Z6596,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3696,Z7725,(R Z244 u77 77)⟩,⟨Z1216,(R Z4804 u8 8),Z1216,Z1216⟩,⟨Z1968,Z5620,Z1968,Z1968⟩,⟨(R Z2810 u39 39),Z6947,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u78 Z486 78),Z3883,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1369,Z4966,Z1369,Z1369⟩,⟨Z2236,Z5805,Z2236,Z2236⟩,⟨Z2990,Z7238,Z2990,Z2990⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4262 u20 20) u84 84),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),Z6200,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3235 u64 64),Z7496,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3531,Z7639,(R u65 Z70 65)⟩,⟨Z1135,(R Z4651 u106 106),Z1135,Z1135⟩,⟨(R u100 Z1800 100),(R Z5489 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2626,Z6656,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z288 78),Z3738,Z7789,(R u78 Z288 78)⟩,⟨(R Z1250 u84 84),(R Z4837 u8 8),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5648,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z7012 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z541,(R Z4000 u8 8),Z541,Z541⟩,⟨Z1396,Z4989,Z1396,Z1396⟩,⟨(R u60 Z2261 60),(R Z5852 u106 106),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3018,(R Z7312 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4308 u20 20) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1533 93),(R (R Z5354 u20 20) u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6392,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3299,Z7512,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,Z7673,(R u65 Z118 65)⟩,⟨Z1158,Z4703,Z1158,Z1158⟩,⟨(R u100 Z1868 100),(R Z5514 u106 106),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2731,Z6759,Z2731,Z2731⟩⟩,⟨⟨(R Z347 u79 79),Z3800,(R Z7826 u64 64),(R Z347 u79 79)⟩,⟨Z1311,(R Z4874 u8 8),Z1311,Z1311⟩,⟨Z2138,(R Z5692 u106 106),Z2138,Z2138⟩,⟨Z2867,Z7090,Z2867,Z2867⟩⟩,⟨⟨Z568,(R Z4043 u8 8),Z568,Z568⟩,⟨(R u60 Z1423 60),Z5011,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2314 109),Z5992,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3062 60),Z7343,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z930 u84 84),Z4363,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1583 93),(R (R Z5386 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),Z6460,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,Z7529,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3403,Z7549,(R u65 Z25 65)⟩,⟨(R u29 Z1051 29),Z4479,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5426,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2552 113),Z6544,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u100 Z182 100),Z3645,Z7703,(R u100 Z182 100)⟩,⟨Z1192,(R (R (R Z4786 u8 8) u20 20) u84 84),Z1192,Z1192⟩,⟨Z1940,Z5580,Z1940,Z1940⟩,⟨Z2781,(R Z6859 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),Z3866,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,(R (R Z4951 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2212,Z5742,Z2212,Z2212⟩,⟨(R u113 Z2928 113),Z7202,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z595,Z4099,Z595,Z595⟩,⟨(R u29 Z1474 29),Z5056,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),Z6092,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,Z7389,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R Z7607 u104 104),(R u1 Z42 1)⟩,⟨Z1119,Z4547,Z1119,Z1119⟩,⟨(R u100 Z1750 100),Z5455,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2590 49),(R Z6612 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3712,Z7730,(R (R Z268 u8 8) u14 14)⟩,⟨Z1229,(R Z4815 u8 8),Z1229,Z1229⟩,⟨(R Z1973 u104 104),(R Z5632 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2817,(R Z6951 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u78 Z497 78),(R (R Z3910 u20 20) u84 84),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1380,(R Z4972 u106 106),Z1380,Z1380⟩,⟨Z2240,Z5810,Z2240,Z2240⟩,⟨(R (R Z2996 u106 106) u124 124),Z7251,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4277 u20 20) u84 84),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5336 u20 20) u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z6220,Z2435,Z2435⟩,⟨Z3244,(R Z7500 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3545,(R Z7651 u64 64),(R u1 Z90 1)⟩,⟨Z1140,(R Z4656 u106 106),Z1140,Z1140⟩,⟨(R u100 Z1847 100),Z5495,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2660 100),Z6676,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨(R u78 Z293 78),Z3759,(R Z7804 u104 104),(R u78 Z293 78)⟩,⟨Z1254,(R Z4845 u8 8),Z1254,Z1254⟩,⟨(R (R Z2051 u36 36) u39 39),Z5657,(R (R Z2051 u36 36) u39 39),(R (R Z2051 u36 36) u39 39)⟩,⟨Z2843,(R Z7030 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z548,(R Z4007 u8 8),Z548,Z548⟩,⟨Z1406,(R Z4995 u106 106),Z1406,Z1406⟩,⟨(R u100 Z2277 100),Z5858,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3044,Z7316,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4318,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1553,(R (R Z5359 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u49 Z2494 49),Z6412,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3306,Z7516,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,(R Z7677 u64 64),(R u65 Z128 65)⟩,⟨Z1169,Z4716,Z1169,Z1169⟩,⟨(R u45 Z1879 45),Z5519,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2742,Z6775,Z2742,Z2742⟩⟩,⟨⟨Z391,Z3818,Z7833,Z391⟩,⟨Z1321,(R (R Z4888 u8 8) u106 106),Z1321,Z1321⟩,⟨Z2152,Z5698,Z2152,Z2152⟩,⟨Z2873,(R Z7094 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u16 Z572 16),(R Z4048 u8 8),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u60 Z1432 60),Z5027,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2319 109),Z6008,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3072 60),Z7347,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z934,Z4422,Z934,Z934⟩,⟨(R Z1604 u79 79),(R (R (R Z5398 u20 20) u84 84) u106 106),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2519 113),Z6476,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3335,Z7533,Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37901 ok37901)
